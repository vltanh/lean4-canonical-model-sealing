import Canonical.Range
import Mathlib.ModelTheory.ElementaryMaps

/-! From equality of complete tower images to coherence.
An action is on sets of coordinates, not on individual coordinates alone. -/
open Set
namespace Canonical
variable {O : Type*}

structure Action (O : Type*) where
  good : Set (Set O)
  ord : O → O
  act : Set O → Set O
  mem : ∀ A ∈ good, ∀ x, ord x ∈ act A ↔ x ∈ A

namespace Action
variable (E W F U R H K : Action O)
def trace (A : Set O) := W.ord ⁻¹' E.act A

def Includes : Prop := ∀ A ∈ E.good, ∃ B ∈ W.good, W.act B = E.act A

theorem cancel {A B : Set O} (ha : A ∈ E.good) (hb : B ∈ E.good)
    (he : E.act A = E.act B) : A = B := by
  apply Set.ext
  intro x
  rw [← E.mem _ ha x, ← E.mem _ hb x, he]

theorem unique {A B : Set O} (hb : B ∈ W.good) (he : W.act B = E.act A) :
    E.trace W A = B := by
  apply Set.ext
  intro x
  change W.ord x ∈ E.act A ↔ _
  rw [← he]
  exact W.mem _ hb _

theorem factor (h : E.Includes W) {A : Set O} (ha : A ∈ E.good) :
    E.trace W A ∈ W.good ∧ W.act (E.trace W A) = E.act A := by
  obtain ⟨B,hb,he⟩ := h A ha
  rw [E.unique W hb he]
  exact ⟨hb,he⟩

theorem identity {A : Set O} (ha : A ∈ E.good) : E.trace E A = A :=
  E.unique E ha rfl

theorem triangle (h : E.Includes W) {A : Set O} (ha : A ∈ E.good) :
    W.trace R (E.trace W A) = E.trace R A := by
  change R.ord ⁻¹' W.act (E.trace W A) = R.ord ⁻¹' E.act A
  rw [(E.factor W h ha).2]

/-- A lower tower F and its collapse U sit in a common extension R
which leaves the two high actions unchanged on their respective domains. -/
theorem companion {A B : Set O} (hb : B ∈ F.good)
    (low : F.act B = E.act A) (same : F.good = U.good)
    (left : ∀ C ∈ F.good, R.act C = F.act C)
    (right : ∀ C ∈ U.good, R.act C = U.act C) :
    E.trace U A = B := by
  have hu : B ∈ U.good := same ▸ hb
  apply E.unique U hu
  exact (right B hu).symm.trans ((left B hb).trans low)

/-- H,K denote the lower actions, E,W,U the higher actions.
Comparing to a common higher cut suffices for any pair of heights. -/
theorem height (h : E.Includes W) (hw : W.good = K.good)
    (source : ∀ A ∈ E.good, E.trace U A = H.act A)
    (target : ∀ A ∈ W.good, W.trace U A = K.act A)
    {A : Set O} (ha : A ∈ E.good) :
    H.trace K A = E.trace W A := by
  have hb := (E.factor W h ha).1
  apply H.unique K (hw ▸ hb)
  rw [← target _ hb, E.triangle W U h ha, source _ ha]

/-- Convert a uniform calculation over all generics into domain
membership and an equality of canonical actions. -/
theorem from_generics {G : Type*} (k : G → Set O → Set O)
    (invariance : ∀ B T, (∀ g, k g B = T) → B ∈ W.good ∧ W.act B = T)
    (all : ∀ A ∈ E.good, ∀ g, k g (E.trace W A) = E.act A) : E.Includes W := by
  intro A ha
  exact ⟨E.trace W A, invariance _ _ (all A ha)⟩
end Action

open FirstOrder FirstOrder.Language
namespace Model
variable {L : Language} {X Y Z V : Type*}
variable [L.Structure X] [L.Structure Y] [L.Structure Z] [L.Structure V]

/-- Only the two ambient arrows are assumed elementary. Formula
preservation of their factor is derived, in any first-order language. -/
def descend (e : X ↪ₑ[L] Z) (f : Y ↪ₑ[L] Z) (d : X → Y)
    (triangle : ∀ x, f (d x) = e x) : X ↪ₑ[L] Y where
  toFun := d
  map_formula' := by
    intro n φ x
    have he : f ∘ (d ∘ x) = e ∘ x := funext fun i => triangle (x i)
    rw [← f.map_formula φ (d ∘ x), he, e.map_formula]

theorem composition (e : X ↪ₑ[L] V) (f : Y ↪ₑ[L] V) (g : Z ↪ₑ[L] V)
    (a : X → Y) (b : Y → Z) (c : X → Z)
    (p : ∀ x, f (a x) = e x) (q : ∀ y, g (b y) = f y)
    (r : ∀ x, g (c x) = e x) : b ∘ a = c := by
  funext x
  exact g.injective ((q _).trans ((p _).trans (r _).symm))
end Model
end Canonical
