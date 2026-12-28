import Canonical.Bridge

/-! A small old cover supplies a simultaneous bound for a new input.
Completeness is used on the family indexed in the old universe. -/
open Filter Set
namespace Canonical
universe u v w a
variable {L : Type u} {O : Type v} {I : Type w} [LinearOrder O]

/-- Pointwise limit requirements, with arguments in the old cover H. -/
def UniformLimits (pt : O → L) (δ : O) (H : Set L)
    (value : ℕ → L → I → L) (lim : ℕ → L → O → L) (i : I) :=
  ∀ n, ∀ x ∈ H, ∀ β, pt β ∈ H → β < δ →
    ∀ γ < β, value n x i = pt γ → lim n x β = pt γ

/-- On a good old sample, closure of the *new* X under limits suffices.
Merely end-extending H would not suffice. -/
theorem end_from_cover {X H : Set L} {pt : O → L} {δ : O}
    {value : ℕ → L → I → L} {lim : ℕ → L → O → L}
    {plus : I → Set L} (sub : X ⊆ H)
    (ext : ∀ i, X ⊆ plus i)
    (rep : ∀ i, ∀ b ∈ plus i, ∃ n, ∃ x ∈ X, value n x i = b)
    (cl : ∀ n, ∀ x ∈ X, ∀ β, pt β ∈ X → β < δ → lim n x β ∈ X)
    {i : I} (good : UniformLimits pt δ H value lim i) :
    EndExt pt δ X (plus i) := by
  refine ⟨ext i, ?_⟩
  intro β hb hδ γ hg hm
  obtain ⟨n,x,hx,hv⟩ := rep i _ hm
  rw [← good n x (sub hx) β (sub hb) hδ γ hg hv]
  exact cl n x hx β hb hδ

/-- In the ground, the family of requirements is indexed by terms,
packed tuples and ordinal bounds from H. -/
theorem simultaneous_limits (D : Filter I) (pt : O → L) (δ : O) (H : Set L)
    (value : ℕ → L → I → L) (lim : ℕ → L → O → L)
    (con : Concentrates D δ)
    (choice : ∀ n, ∀ x ∈ H, ∀ β, pt β ∈ H → β < δ → ∀ γ < β,
       (∀ᶠ i in D, value n x i = pt γ) → lim n x β = pt γ)
    (complete : ∀ p : ℕ → L → O → I → Prop,
       (∀ n, ∀ x ∈ H, ∀ β, pt β ∈ H → β < δ → ∀ᶠ i in D, p n x β i) →
       ∀ᶠ i in D, ∀ n, ∀ x ∈ H, ∀ β, pt β ∈ H → β < δ → p n x β i) :
    ∀ᶠ i in D, UniformLimits pt δ H value lim i := by
  apply complete (fun n x β i => ∀ γ < β, value n x i = pt γ → lim n x β = pt γ)
  intro n x hx β hb hδ
  apply Classical.byContradiction
  intro bad
  have pos : ∃ᶠ i in D, ∃ γ < β, value n x i = pt γ ∧ lim n x β ≠ pt γ := by
    intro contra
    apply bad
    exact contra.mono fun i hi γ hg he => Classical.byContradiction fun h =>
      hi ⟨γ,hg,he,h⟩
  obtain ⟨γ,hg,ev⟩ := con β hδ
    (fun i γ => value n x i = pt γ ∧ lim n x β ≠ pt γ) pos
  have hc := choice n x hx β hb hδ γ hg (ev.mono fun _ h => h.1)
  exact bad (ev.mono fun _ h => (h.2 hc).elim)

/-- Produce the sample field of a comparison from image-side
amalgamation and the small-support inclusion. No choice of a common
ordinal decision in the outer universe is required. -/
theorem image_samples {Q : Type*} {J : Type*} (V : Outcomes.{a} Q)
    (old : Filter I) (image : Filter J) (f : I → J)
    (support : ∀ p : J → Prop, (∀ᶠ j in image, p j) → ∀ᶠ i in old, p (f i))
    (x : Q) (plus : J → Q) (B : I → Q) (hulls : ∀ i, plus (f i) = B i)
    (strong sub : Q → Q → Prop)
    (shrinks : ∀ p q, strong q p → V.possible q ⊆ V.possible p)
    (refine : ∀ p a, a ∈ V.possible p → ∃ q, strong q p ∧ V.Decides q a)
    (mon : ∀ p q, sub p q → V.least p ≤ V.least q)
    (amalg : ∀ y, strong y x → ∀ᶠ i in image, strong (plus i) x ∧
      ∀ z, strong z (plus i) → ∃ w, strong w y ∧ sub z w) :
    ∀ᶠ i in old, V.Decides (B i) (V.least x) := by
  have h := V.decisions_of_amalgamation image x plus strong sub shrinks refine mon amalg
  exact (support _ h).mono fun i hi => (hulls i) ▸ hi

end Canonical
