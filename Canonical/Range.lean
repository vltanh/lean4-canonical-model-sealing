import Canonical.Transport

/-! Range is proved by testing arbitrary target coordinates. In
particular, the ordinal map J is not assumed onto. -/
open Set
namespace Canonical

universe u v w r s
/-- One tower and one alphabet. Functions on old streams are used only
on the specified domain. Set actions are evaluated only on the indicated
tests and candidate subsets. -/
structure Reading (O : Type u) (L : Type v) (M : Type w) where
  old : Set (Stream L)
  pt : L → M
  localValue : Stream L → O
  outer : Stream L → O
  inner : Stream M → O
  up : Set (Stream L) → Set (Stream M)

namespace Reading
variable {O : Type u} {L : Type v} {M : Type w}
variable (R : Reading O L M)
def test (A : Set O) : Set (Stream L) :=
  {z | z ∈ R.old ∧ R.localValue z ∈ A}

/-- Elementarity applied to the inverse image expression defining test. -/
def ImageRule (k : Set O → Set O) (A : Set O) : Prop :=
  ∀ z, R.pt ∘ z ∈ R.up (R.test A) ↔ R.inner (R.pt ∘ z) ∈ k A

/-- The positive and negative trees after elementarity, including the
finite-node maps and closure for *new* streams of witnesses. -/
structure Certificates (Y : Type r) (Z : Type s) (D : Set (Stream L)) (T : Set O) where
  pos : Tree L Y
  neg : Tree L Y
  pos' : Tree M Z
  neg' : Tree M Z
  allow : Set (Stream Y)
  allow' : Set (Stream Z)
  label : Y → Z
  treeP : ∀ n x y, pos n x y → pos' n (R.pt ∘ x) (label ∘ y)
  treeN : ∀ n x y, neg n x y → neg' n (R.pt ∘ x) (label ∘ y)
  closure : ∀ y ∈ allow, label ∘ y ∈ allow'
  imageP : ∀ x, Projects pos' allow' x → x ∈ R.up D
  imageN : ∀ x, Projects neg' allow' x → x ∉ R.up D
  cover : ∀ x, Projects pos allow x ∨ Projects neg allow x
  agreesP : ∀ x, Projects pos allow x → R.outer x ∈ T
  agreesN : ∀ x, Projects neg allow x → R.outer x ∉ T

variable {Y : Type r} {Z : Type s} {D : Set (Stream L)} {T A : Set O}

theorem transport (C : R.Certificates Y Z D T) :
    ∀ z, R.pt ∘ z ∈ R.up D ↔ R.outer z ∈ T :=
  lift_sign C.pos C.neg C.pos' C.neg' R.pt C.label C.treeP C.treeN C.allow C.allow'
    C.closure (· ∈ R.up D) (fun z => R.outer z ∈ T) C.imageP C.imageN
    C.cover C.agreesP C.agreesN

/-- The intermediate calculation tests just old sequences. -/
theorem intermediate (J : O → O)
    (oldValue : ∀ z ∈ R.old, R.outer z = J (R.localValue z))
    (sign : ∀ z, z ∈ D ↔ z ∈ R.old ∧ R.outer z ∈ T) :
    R.test (J ⁻¹' T) = D := by
  apply Set.ext
  intro z
  rw [sign]
  exact ⟨fun ⟨hz,h⟩ => ⟨hz,(oldValue z hz).symm ▸ (show J (R.localValue z) ∈ T from h)⟩,
    fun ⟨hz,h⟩ => ⟨hz,show J (R.localValue z) ∈ T from (oldValue z hz) ▸ h⟩⟩

/-- Exact tests for an arbitrary target ordinal, with no assumption
that the image set itself lies in the companion. -/
theorem exact_bit (k : Set O → Set O) (ξ : O)
    (C : R.Certificates Y Z D T)
    (tests : R.test A = D) (elem : R.ImageRule k A)
    (read : ∀ z, R.inner (R.pt ∘ z) = R.outer z)
    (exactInput : ∃ z, R.outer z = ξ) : ξ ∈ k A ↔ ξ ∈ T := by
  obtain ⟨z,hz⟩ := exactInput
  have h := elem z
  rw [tests, read z, hz] at h
  have p := R.transport C z
  rw [hz] at p
  exact h.symm.trans p

/-- Exactness for another candidate follows from agreement of the
lower tower on the *whole* intermediate alphabet. -/
theorem lower_tests {B : Type*} (lowerPt : L → B) (upOld : Set (Stream B))
    (lo : ∀ z ∈ R.old, lowerPt ∘ z ∈ upOld ↔ R.localValue z ∈ A)
    (tree : ∀ z, z ∈ D ↔ z ∈ R.old ∧ lowerPt ∘ z ∈ upOld) :
    R.test A = D := by
  apply Set.ext
  intro z
  rw [tree]
  exact ⟨fun ⟨hz,h⟩ => ⟨hz,(lo z hz).mpr h⟩,fun ⟨hz,h⟩ => ⟨hz,(lo z hz).mp h⟩⟩

/-- A separate witness is allowed for each bit and each generic.
This models changing the auxiliary inaccessible and the support. -/
structure Witness (k : Set O → Set O) (A T : Set O) (ξ : O) where
  data : Reading O L M
  projection : Set (Stream L)
  trees : data.Certificates Y Z projection T
  elem : data.ImageRule k A
  read : ∀ z, data.inner (data.pt ∘ z) = data.outer z
  realizes : ∃ z, data.outer z = ξ

theorem full_range {G : Type*} (k : G → Set O → Set O) (J : O → O)
    (T : Set O)
    (witness : ∀ g ξ, ∃ w : Witness (L := L) (M := M) (Y := Y) (Z := Z)
          (k g) (J ⁻¹' T) T ξ,
       (∀ z ∈ w.data.old, w.data.outer z = J (w.data.localValue z)) ∧
       (∀ z, z ∈ w.projection ↔ z ∈ w.data.old ∧ w.data.outer z ∈ T)) :
    ∀ g, k g (J ⁻¹' T) = T := by
  intro g
  apply Set.ext
  intro ξ
  obtain ⟨w,h,s⟩ := witness g ξ
  exact w.data.exact_bit (k g) ξ w.trees (w.data.intermediate J h s)
    w.elem w.read w.realizes

theorem lower_range (k : Set O → Set O) (A T : Set O) {B : Type*}
    (witness : ∀ ξ, ∃ w : Witness (L := L) (M := M) (Y := Y) (Z := Z) k A T ξ,
        ∃ i : L → B, ∃ U : Set (Stream B),
         (∀ z ∈ w.data.old, i ∘ z ∈ U ↔ w.data.localValue z ∈ A) ∧
         (∀ z, z ∈ w.projection ↔ z ∈ w.data.old ∧ i ∘ z ∈ U)) :
    k A = T := by
  apply Set.ext
  intro ξ
  obtain ⟨w,i,U,h,s⟩ := witness ξ
  exact w.data.exact_bit k ξ w.trees (w.data.lower_tests i U h s)
    w.elem w.read w.realizes
end Reading
end Canonical
