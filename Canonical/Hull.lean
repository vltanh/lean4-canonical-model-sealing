import Mathlib.Order.Filter.CountableInter
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Data.Set.Countable

/-! Finitary hulls and end-extension below an ordinal cut. The two
coordinates hold packed tuples. No elementarity of a hull is assumed. -/
open Set Filter
namespace Canonical
universe u v w
variable {L : Type u} {O : Type v} {I : Type w}

/-- Binary terms include the projections and substitutions into two pairs. -/
structure Terms (L : Type u) where
  t : ℕ → L → L → L
  pair : L → L → L
  pairing : ∃ n, ∀ x y, t n x y = pair x y
  fst : ∃ n, ∀ x y, t n x y = x
  snd : ∃ n, ∀ x y, t n x y = y
  subst : ∀ i j k, ∃ n, ∀ x x' y y',
    t n (pair x x') (pair y y') = t i (t j x y) (t k x' y')

namespace Terms
variable (A : Terms L)
def Closed (S : Set L) : Prop := ∀ n, ∀ x ∈ S, ∀ y ∈ S, A.t n x y ∈ S

/-- Least set containing a collection of generators and closed under all terms. -/
inductive Hull (s : Set L) : L → Prop where
  | gen {x} : x ∈ s → Hull s x
  | step (n : ℕ) {x y} : Hull s x → Hull s y → Hull s (A.t n x y)

def hull (s : Set L) : Set L := {x | A.Hull s x}

theorem extensive {S : Set L} : S ⊆ A.hull S := fun _ hx => Hull.gen hx
theorem closed_hull (S : Set L) : A.Closed (A.hull S) :=
  fun n _ x _ y => Hull.step n x y

theorem least {S T : Set L} (st : S ⊆ T) (ht : A.Closed T) : A.hull S ⊆ T := by
  intro x hx
  change A.Hull S x at hx
  induction hx with
  | gen h => exact st h
  | step n _ _ h k => exact ht n _ h _ k

theorem pair_mem {S : Set L} (hs : A.Closed S) {x y : L} (hx : x ∈ S) (hy : y ∈ S) :
    A.pair x y ∈ S := by
  obtain ⟨n, hn⟩ := A.pairing
  rw [← hn]
  exact hs n _ hx _ hy

/-- Only the second block needs closure to pack parameters from it.
For the mixed case, the first block need only be closed under pairing. -/
theorem split {Z Y : Set L} (nz : Z.Nonempty) (ny : Y.Nonempty)
    (pz : ∀ x ∈ Z, ∀ y ∈ Z, A.pair x y ∈ Z) (cy : A.Closed Y)
    {b : L} (hb : b ∈ A.hull (Z ∪ Y)) :
    ∃ n, ∃ z ∈ Z, ∃ y ∈ Y, A.t n z y = b := by
  change A.Hull (Z ∪ Y) b at hb
  induction hb with
  | @gen b h =>
    rcases h with h | h
    · obtain ⟨y, hy⟩ := ny
      obtain ⟨n, hn⟩ := A.fst
      exact ⟨n,b,h,y,hy,hn _ _⟩
    · obtain ⟨z, hz⟩ := nz
      obtain ⟨n, hn⟩ := A.snd
      exact ⟨n,z,hz,b,h,hn _ _⟩
  | step i _ _ a b =>
    obtain ⟨j,x,hx,y,hy,rfl⟩ := a
    obtain ⟨k,x',hx',y',hy',rfl⟩ := b
    obtain ⟨n,hn⟩ := A.subst i j k
    exact ⟨n,_,pz x hx x' hx',_,A.pair_mem cy hy hy',hn _ _ _ _⟩

theorem countable_join {Z Y : Set L} (nz : Z.Nonempty) (ny : Y.Nonempty)
    (pz : ∀ x ∈ Z, ∀ y ∈ Z, A.pair x y ∈ Z) (cy : A.Closed Y)
    (cz : Z.Countable) (cc : Y.Countable) : (A.hull (Z ∪ Y)).Countable := by
  have h := ((countable_univ (α := ℕ)).prod (cz.prod cc)).image
    (fun p : ℕ × L × L => A.t p.1 p.2.1 p.2.2)
  apply h.mono
  intro b hb
  obtain ⟨n,z,hz,y,hy,e⟩ := A.split nz ny pz cy hb
  exact ⟨(n,z,y),⟨mem_univ _,hz,hy⟩,e⟩
end Terms

variable [LinearOrder O]
/-- The cut is distinct from the label representing it. -/
def EndExt (pt : O → L) (cut : O) (S T : Set L) : Prop :=
  S ⊆ T ∧ ∀ β, pt β ∈ S → β < cut → ∀ γ, γ < β → pt γ ∈ T → pt γ ∈ S

theorem end_trans {pt : O → L} {cut : O} {A B C : Set L}
    (h : EndExt pt cut A B) (k : EndExt pt cut B C) : EndExt pt cut A C :=
  ⟨h.1.trans k.1, fun b hb bc c cb hc => h.2 b hb bc c cb (k.2 b (h.1 hb) bc c cb hc)⟩

/-- A small family of fibers, any positive union of which has a positive
fiber. For a δ-complete ultrafilter this is used for β < δ. -/
def Concentrates (D : Filter I) (cut : O) : Prop :=
  ∀ β < cut, ∀ R : I → O → Prop, (∃ᶠ i in D, ∃ γ < β, R i γ) →
    ∃ γ < β, ∀ᶠ i in D, R i γ
theorem concentrates_of_inter (D : Ultrafilter I) (cut : O)
    (complete : ∀ β < cut, ∀ P : O → I → Prop,
       (∀ γ < β, ∀ᶠ i in (D : Filter I), P γ i) →
       ∀ᶠ i in (D : Filter I), ∀ γ < β, P γ i) :
    Concentrates (D : Filter I) cut := by
  intro β hb R pos
  apply Classical.byContradiction
  intro h
  apply pos
  have hn : ∀ γ < β, ∀ᶠ i in (D : Filter I), ¬R i γ := by
    intro γ hg
    apply Classical.byContradiction
    intro hn
    exact h ⟨γ,hg,Ultrafilter.frequently_iff_eventually.mp hn⟩
  apply (complete β hb (fun γ i => ¬R i γ) hn).mono
  rintro i hi ⟨γ,hg,e⟩
  exact hi γ hg e


/-- A term may not take a new value below an old bound on a positive set.
The last hypothesis says that X is closed under the limit operations. -/
theorem end_often (D : Filter I) [CountableInterFilter D] (pt : O → L)
    (inj : Function.Injective pt) (cut : O) (con : Concentrates D cut)
    {X : Set L} (cx : X.Countable) (plus : I → Set L)
    (ext : ∀ i, X ⊆ plus i) (term : ℕ → L → I → L)
    (rep : ∀ i, ∀ b ∈ plus i, ∃ n, ∃ x ∈ X, term n x i = b)
    (lim : ∀ n, ∀ x ∈ X, ∀ β, pt β ∈ X → β < cut → ∀ γ < β,
      (∀ᶠ i in D, term n x i = pt γ) → pt γ ∈ X) :
    ∀ᶠ i in D, EndExt pt cut X (plus i) := by
  have cb : (pt ⁻¹' X).Countable := cx.preimage inj
  have good : ∀ᶠ i in D, ∀ n : ℕ, ∀ x ∈ X, ∀ β ∈ pt ⁻¹' X, β < cut →
      ∀ γ < β, term n x i = pt γ → pt γ ∈ X := by
    refine eventually_countable_forall.mpr fun n => ?_
    refine (eventually_countable_ball cx).mpr fun x hx => ?_
    refine (eventually_countable_ball cb).mpr fun β hβ => ?_
    by_cases h : β < cut
    · apply Classical.byContradiction
      intro bad
      have pos : ∃ᶠ i in D, ∃ γ < β, term n x i = pt γ ∧ pt γ ∉ X := by
        intro contra
        apply bad
        exact contra.mono fun i hi _ γ hγ e => Classical.byContradiction
          (fun hn => hi ⟨γ,hγ,e,hn⟩)
      obtain ⟨γ,hγ,he⟩ := con β h (fun i γ => term n x i = pt γ ∧ pt γ ∉ X) pos
      have hh := lim n x hx β hβ h γ hγ (he.mono fun _ hp => hp.1)
      exact bad (he.mono fun _ hp => (hp.2 hh).elim)
    · exact Eventually.of_forall fun _ hb => (h hb).elim
  refine good.mono fun i hi => ⟨ext i, ?_⟩
  intro β hβ hcut γ hγ e
  obtain ⟨n,x,hx,hv⟩ := rep i _ e
  exact hi n x hx β hβ hcut γ hγ hv
end Canonical
