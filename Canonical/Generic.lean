import Canonical.Hull
import Canonical.Minimum

/-! Passing from mixed amalgamation to density at a pointwise seed.
All dense set arguments are local to a specified dense set. -/
open Set Filter
namespace Canonical
universe u v w
variable {P Q R L I : Type*}

/-- The local version avoids quantifying over dense sets external to the model. -/
def DenseBelow (le : Q → Q → Prop) (y : Q) (D : Q → Prop) :=
  ∀ q, le q y → ∃ r, le r q ∧ D r

def ContainsRefinement (le : P → P → Prop) (inside : P → Q → Prop)
    (x : P) (D : P → Prop) (q : Q) :=
  ∃ z, le z x ∧ D z ∧ inside z q

theorem dense_below_seed (le : P → P → Prop) (below : Q → Q → Prop)
    (trans : ∀ {x y z}, le x y → le y z → le x z)
    (inside : P → Q → Prop) (x : P) (y : Q) (D : P → Prop)
    (dense : ∀ p, ∃ z, le z p ∧ D z)
    (cover : ∀ q, below q y → inside x q)
    (amalg : ∀ q, inside x q → ∃ t, le t x ∧
       ∀ z, le z t → ∃ r, below r q ∧ inside z r) :
    DenseBelow below y (ContainsRefinement le inside x D) := by
  intro q hq
  obtain ⟨t,tx,ht⟩ := amalg q (cover q hq)
  obtain ⟨z,zt,hz⟩ := dense t
  obtain ⟨r,rq,zr⟩ := ht z zt
  exact ⟨r,rq,z,trans zt tx,hz,zr⟩

/-- The upper generic meets this particular internal dense set.
Every lower condition inside a member of the upper generic pulls back. -/
theorem pullback_dense (le : P → P → Prop) (below : Q → Q → Prop)
    (strong : R → R → Prop) (pt : R → P)
    (trans : ∀ {x y z}, le x y → le y z → le x z)
    (inside : P → Q → Prop) (D : P → Prop) (H : Q → Prop)
    (dense : ∀ p, ∃ z, le z p ∧ D z)
    (seed : ∀ x, ∃ y, H y ∧ ∀ q, below q y → inside (pt x) q)
    (amalg : ∀ x q, inside (pt x) q → ∃ t, le t (pt x) ∧
       ∀ z, le z t → ∃ r, below r q ∧ inside z r)
    (meets : ∀ x y, H y → DenseBelow below y (ContainsRefinement le inside (pt x) D) →
       ∃ r, H r ∧ ContainsRefinement le inside (pt x) D r)
    (pull : ∀ x z r, le z (pt x) → H r → inside z r → ∃ w, strong w x ∧ pt w = z) :
    ∀ x, ∃ w, strong w x ∧ D (pt w) := by
  intro x
  obtain ⟨y,hy,cover⟩ := seed x
  have dd := dense_below_seed le below trans inside (pt x) y D dense cover (amalg x)
  obtain ⟨r,hr,z,hz,dz,inc⟩ := meets x y hy dd
  obtain ⟨w,hw,rfl⟩ := pull x z r hz hr inc
  exact ⟨w,hw,dz⟩

/-- The union of the upward closure of pointwise conditions is exactly
the image of the union. -/
theorem image_union {M : Type*} (f : L → M) (K : Set (Set L))
    (H : Set (Set M)) (gens : ∀ p ∈ K, f '' p ∈ H)
    (cofinal : ∀ q ∈ H, ∃ p ∈ K, q ⊆ f '' p) :
    ⋃₀ H = f '' (⋃₀ K) := by
  apply Set.ext
  intro m
  constructor
  · intro h
    obtain ⟨q,hq,mq⟩ := mem_sUnion.mp h
    obtain ⟨p,hp,s⟩ := cofinal q hq
    obtain ⟨l,hl,rfl⟩ := s mq
    exact ⟨l,mem_sUnion.mpr ⟨p,hp,hl⟩,rfl⟩
  · rintro ⟨l,h,rfl⟩
    obtain ⟨p,hp,hl⟩ := mem_sUnion.mp h
    exact mem_sUnion.mpr ⟨_,gens p hp,⟨l,hl,rfl⟩⟩

/-- Finite term closure commutes with a pointwise homomorphism, even
for a set of generators that first appears in a larger universe. -/
theorem hull_image {M : Type*} (A : Terms L) (B : Terms M) (f : L → M)
    (hom : ∀ n x y, f (A.t n x y) = B.t n (f x) (f y)) (s : Set L) :
    B.hull (f '' s) = f '' (A.hull s) := by
  apply Subset.antisymm
  · apply B.least (image_mono A.extensive)
    rintro n _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    exact ⟨_, A.closed_hull s n x hx y hy, hom n x y⟩
  · rintro _ ⟨x,hx,rfl⟩
    change A.Hull s x at hx
    induction hx with
    | gen h => exact B.extensive ⟨_,h,rfl⟩
    | step n _ _ a b =>
      rw [hom]
      exact B.closed_hull _ n _ a _ b
end Canonical
