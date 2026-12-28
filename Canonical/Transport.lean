import Canonical.Minimum

/-! Two projections on an arbitrary alphabet. "Available" streams model
restriction to the witnesses of one of the universes in a comparison.
The trees themselves are expressed by tests on finite nodes. -/
open Set
namespace Canonical
abbrev Stream (X : Type*) := ℕ → X
abbrev Tree (L Y : Type*) := ∀ n : ℕ, (Fin n → L) → (Fin n → Y) → Prop
variable {L Y M Z : Type*}

def initial (x : Stream L) (n : ℕ) : Fin n → L := fun j => x j.val
def Branch (T : Tree L Y) (x : Stream L) (y : Stream Y) :=
  ∀ n, T n (initial x n) (initial y n)
def Projects (T : Tree L Y) (allowed : Set (Stream Y)) (x : Stream L) :=
  ∃ y ∈ allowed, Branch T x y

theorem branch_map (T : Tree L Y) (U : Tree M Z) (i : L → M) (j : Y → Z)
    (nodes : ∀ n x y, T n x y → U n (i ∘ x) (j ∘ y))
    {x y} (h : Branch T x y) : Branch U (i ∘ x) (j ∘ y) :=
  fun n => nodes n _ _ (h n)

/-- A rank on pairs of compatible nodes rules out two contrary branches,
including those formed from newly available streams. -/
theorem separated {O : Type*} [LinearOrder O] [WellFoundedLT O]
    (T S : Tree L Y)
    (rank : ∀ n : ℕ, (Fin n → L) → (Fin n → Y) → (Fin n → Y) → O)
    (drops : ∀ n (x : Fin (n+1) → L) y z, T (n+1) x y → S (n+1) x z →
       rank (n+1) x y z < rank n (x ∘ Fin.castSucc) (y ∘ Fin.castSucc) (z ∘ Fin.castSucc))
    {a b x} (p : Projects T a x) (q : Projects S b x) : False := by
  obtain ⟨y,_,hy⟩ := p
  obtain ⟨z,_,hz⟩ := q
  let f := fun n => rank n (initial x n) (initial y n) (initial z n)
  have h : ∀ n, f (n+1) < f n := fun n => drops n _ _ _ (hy _) (hz _)
  obtain ⟨n,hn⟩ := wellFounded_lt.min_mem (range f) (range_nonempty f)
  have bad := wellFounded_lt.not_lt_min _ (range_nonempty f) (mem_range_self (f := f) (n+1))
  exact bad ((h n).trans_eq hn)

/-- A transferred old implication can be applied using a new branch.
The transfer hypothesis is for the given old predicate and tree only. -/
theorem branch_implication (T : Tree L Y) (U : Tree M Z)
    (i : L → M) (j : Y → Z)
    (nodes : ∀ n x y, T n x y → U n (i ∘ x) (j ∘ y))
    (allowed : Set (Stream Y)) (target : Set (Stream Z))
    (closed : ∀ y ∈ allowed, j ∘ y ∈ target)
    (P : Stream M → Prop) (valid : ∀ x, Projects U target x → P x)
    {x} (p : Projects T allowed x) : P (i ∘ x) := by
  obtain ⟨y,hy,h⟩ := p
  exact valid _ ⟨_,closed y hy,branch_map T U i j nodes h⟩

/-- Both implications are needed since a pointwise image need not
exhaust the lifted alphabet. -/
theorem two_signs (pos neg : Stream L → Prop) (P Q : Stream L → Prop)
    (cover : ∀ x, pos x ∨ neg x)
    (hp : ∀ x, pos x → P x ∧ Q x)
    (hn : ∀ x, neg x → ¬ P x ∧ ¬ Q x) :
    ∀ x, P x ↔ Q x := by
  intro x
  rcases cover x with p | n
  · exact iff_of_true (hp x p).1 (hp x p).2
  · exact iff_of_false (hn x n).1 (hn x n).2

/-- Membership in the image of a ground projection evaluated at a
pointwise sequence. The two universal statements are what elementarity
gives for the positive and negative tree in the target. -/
theorem lift_sign (T S : Tree L Y) (U V : Tree M Z)
    (i : L → M) (j : Y → Z)
    (yes : ∀ n x y, T n x y → U n (i ∘ x) (j ∘ y))
    (no : ∀ n x y, S n x y → V n (i ∘ x) (j ∘ y))
    (allowed : Set (Stream Y)) (target : Set (Stream Z))
    (closed : ∀ y ∈ allowed, j ∘ y ∈ target)
    (P : Stream M → Prop) (Q : Stream L → Prop)
    (pos : ∀ x, Projects U target x → P x) (neg : ∀ x, Projects V target x → ¬ P x)
    (cover : ∀ x, Projects T allowed x ∨ Projects S allowed x)
    (right : ∀ x, Projects T allowed x → Q x)
    (left : ∀ x, Projects S allowed x → ¬Q x) :
    ∀ x, P (i ∘ x) ↔ Q x :=
  two_signs _ _ _ _ cover
    (fun _ h => ⟨branch_implication T U i j yes allowed target closed P pos h, right _ h⟩)
    (fun _ h => ⟨branch_implication S V i j no allowed target closed
       (fun x => ¬P x) neg h, left _ h⟩)
end Canonical
