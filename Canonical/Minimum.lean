import Mathlib.SetTheory.Ordinal.Basic
import Mathlib.Order.Filter.CountableInter

/-! The ordinal calculation. An outcome of a condition is an order type
of a union in a generic through it. All comparisons below use just the
displayed local properties of the sets of possible outcomes. -/
open Set Filter
namespace Canonical
universe u v w
variable {L : Type u} {P : Type v} {I : Type w}

noncomputable def otp [LinearOrder L] [WellFoundedLT L] (s : Set L) :
    Ordinal.{u} := Ordinal.type ((· < ·) : s → s → Prop)

theorem otp_mono [LinearOrder L] [WellFoundedLT L] {s t : Set L}
    (h : s ⊆ t) : otp s ≤ otp t :=
  (RelEmbedding.ofMonotone (r := (· < ·)) (s := (· < ·))
     (Set.inclusion h) (fun _ _ hlt => hlt)).ordinal_type_le

theorem otp_image {M : Type u} [LinearOrder L] [WellFoundedLT L]
    [LinearOrder M] [WellFoundedLT M] (s : Set L) {f : L → M} (hf : StrictMono f) :
    otp (f '' s) = otp s := by
  let e : s ≃o (f '' s) :=
    { toEquiv := Equiv.Set.image f s hf.injective
      map_rel_iff' := fun {_ _} => hf.le_iff_le }
  exact e.toRelIsoLT.ordinal_type_eq.symm

/-- Realizable order types. No comparison is built into the definition. -/
structure Outcomes (P : Type v) where
  possible : P → Set Ordinal.{u}
  inhabited : ∀ p, (possible p).Nonempty

namespace Outcomes
variable (V : Outcomes.{u} P)

noncomputable def least (p : P) := wellFounded_lt.min (V.possible p) (V.inhabited p)
def Decides (p : P) (b : Ordinal.{u}) := ∀ a ∈ V.possible p, a = b

theorem realizes (p : P) : V.least p ∈ V.possible p :=
  wellFounded_lt.min_mem _ _

theorem lower {p : P} {a : Ordinal.{u}} (h : a ∈ V.possible p) : V.least p ≤ a :=
  le_of_not_gt (wellFounded_lt.not_lt_min _ _ h)

theorem of_decision {p : P} {a : Ordinal.{u}} (h : V.Decides p a) :
    V.least p = a := h _ (V.realizes p)

theorem monotone_of_subruns [LinearOrder L] [WellFoundedLT L]
    {x y : P} (h : ∀ b ∈ V.possible y, ∃ s t : Set L, s ⊆ t ∧
       otp s ∈ V.possible x ∧ otp t = b) : V.least x ≤ V.least y := by
  obtain ⟨s,t,sub,hs,he⟩ := h _ (V.realizes y)
  exact (V.lower hs).trans ((otp_mono sub).trans_eq he)

/-- With the actual extension relation. Containment and strengthening
are deliberately kept separate. -/
theorem decisions_of_amalgamation (D : Filter I) (x : P) (plus : I → P)
    (strong sub : P → P → Prop)
    (shrinks : ∀ p q, strong q p → V.possible q ⊆ V.possible p)
    (refine : ∀ p a, a ∈ V.possible p → ∃ q, strong q p ∧ V.Decides q a)
    (mon : ∀ p q, sub p q → V.least p ≤ V.least q)
    (amalg : ∀ y, strong y x → ∀ᶠ i in D, strong (plus i) x ∧
      ∀ z, strong z (plus i) → ∃ w, strong w y ∧ sub z w) :
    ∀ᶠ i in D, V.Decides (plus i) (V.least x) := by
  obtain ⟨y,sy,hy⟩ := refine x _ (V.realizes x)
  refine (amalg y sy).mono fun i h b hb => le_antisymm ?_ (V.lower (shrinks _ _ h.1 hb))
  obtain ⟨z,sz,hz⟩ := refine _ _ hb
  obtain ⟨w,sw,zw⟩ := h.2 z sz
  exact (V.of_decision hz).symm.trans_le
    ((mon _ _ zw).trans_eq (hy _ (shrinks _ _ sw (V.realizes w))))

/-- A ground support smaller than the completeness bound allows a single
old large set to work for all possible values of the representing function. -/
theorem old_support {A J : Type*} (D : Filter I) (p : A → I → Prop)
    (allLarge : ∀ a, ∀ᶠ i in D, p a i)
    (complete : ∀ q : A → I → Prop, (∀ a, ∀ᶠ i in D, q a i) →
       ∀ᶠ i in D, ∀ a, q a i)
    (f : I → J) (good : J → Prop)
    (test : ∀ i, (∀ a, p a i) → good (f i)) :
    ∀ᶠ i in D, good (f i) :=
  (complete p allLarge).mono test

/-- Compare the image forcing with the recomputed forcing. Only one
common sample is needed. In particular no ultrafilter in the collapse
is postulated. -/
theorem read_minimum {Q : Type*} (W : Outcomes.{u} Q)
    (x : P) (y : Q) (A : I → P) (B : I → Q)
    (point : V.possible x ⊆ W.possible y)
    (sample : ∃ i, V.possible (A i) ⊆ V.possible x ∧
      V.possible (A i) ⊆ W.possible (B i) ∧ W.Decides (B i) (W.least y)) :
    V.least x = W.least y := by
  obtain ⟨i,hx,hb,hy⟩ := sample
  have h := V.realizes (A i)
  exact le_antisymm ((V.lower (hx h)).trans_eq (hy _ (hb h))) (W.lower (point (V.realizes x)))

/-- Order types do not change when a run is mapped pointwise. -/
theorem pointwise {Q : Type*} (W : Outcomes.{u} Q)
    {M : Type u} [LinearOrder L] [WellFoundedLT L] [LinearOrder M] [WellFoundedLT M]
    {f : L → M} (hf : StrictMono f) {x : P} {y : Q}
    (liftRun : ∀ a ∈ V.possible x, ∃ s : Set L, otp s = a ∧ otp (f '' s) ∈ W.possible y) :
    V.possible x ⊆ W.possible y := by
  intro a ha
  obtain ⟨s,rfl,he⟩ := liftRun a ha
  rwa [otp_image s hf] at he
end Outcomes
end Canonical
