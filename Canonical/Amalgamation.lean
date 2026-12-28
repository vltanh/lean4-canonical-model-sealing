import Canonical.Hull

/-! Mixed amalgamation with two independent cuts. The lower conditions live
on the old alphabet. A query is a name for a unary graph after the
parameters from Y have been fixed. -/
open Set Filter
namespace Canonical
universe u v w r
variable {L : Type u} {O : Type v} {I : Type w} {P : Type r} [LinearOrder O]

/-- The small table actually used in the proof. The forcing relation
is indexed by the old name, the old argument, the condition and the answer. -/
structure Tables (L : Type u) (O : Type v) (I : Type w) (P : Type r) [LinearOrder O] where
  stage : ℕ → Set L
  old : Set L
  cover : ∀ z ∈ old, ∃ n, z ∈ stage n
  frag : I → ℕ → Set L
  d : I → O
  g : Set P
  forces : L → L → P → O → Prop
  bound : I → ℕ → ℕ → O
  encode : I → ℕ → ℕ → Set (L × P × O) → O

namespace Tables
variable (T : Tables L O I P)
def table (i : I) (m : ℕ) (z : L) : Set (L × P × O) :=
  {r | r.1 ∈ T.frag i m ∧ r.2.2 < T.d i ∧ T.forces r.1 z r.2.1 r.2.2}

def code (i : I) (n m : ℕ) (z : L) : O := T.encode i n m (T.table i m z)

/-- Closure under the old bound and least-representative operations.
The selected old argument need not be a parameter of the original term. -/
structure SmallHull (pt : O → L) (δ : O) (i : I) (A : Set L) : Prop where
  bound_mem : ∀ n m, pt (T.bound i n m) ∈ A
  bound_lt : ∀ n m, T.bound i n m < δ
  below : ∀ n m, ∀ z ∈ T.stage n, T.code i n m z < T.bound i n m
  faithful : ∀ n m, InjOn (T.encode i n m) (T.table i m '' T.stage n)
  select : ∀ n m c, pt c ∈ A → (∃ z ∈ T.stage n, T.code i n m z = c) →
    ∃ z ∈ T.stage n, z ∈ A ∧ T.code i n m z = c

/-- Closure of Z holds for every old fragment that Z contains. -/
def CodeClosed (pt : O → L) (i : I) (Z : Set L) :=
  ∀ n m, ∀ z ∈ T.stage n, z ∈ Z → pt (T.code i n m z) ∈ Z

/-- End-extension at δ gives a representative agreeing on the whole
table, even for z outside the starting hull. -/
theorem copy {pt : O → L} {δ : O} {i : I} {A Z : Set L}
    (hs : T.SmallHull pt δ i A) (ext : EndExt pt δ A Z)
    (cl : T.CodeClosed pt i Z) (n m : ℕ) {z : L} (hz : z ∈ Z)
    (st : z ∈ T.stage n) :
    ∃ z' ∈ T.stage n, z' ∈ A ∧ T.table i m z' = T.table i m z := by
  have inA := ext.2 _ (hs.bound_mem n m) (hs.bound_lt n m)
    _ (hs.below n m z st) (cl n m z st hz)
  obtain ⟨z',st',hz',e⟩ := hs.select n m _ inA ⟨z,st,rfl⟩
  exact ⟨z',st',hz',hs.faithful n m ⟨z',st',rfl⟩ ⟨z,st,rfl⟩ e⟩

/-- This uses the truth lemma only for graph names coming from Y. -/
def Presents (B : Terms L) (pt : O → L) (a : O) (Y : Set L) :=
  ∀ j n, ∀ y ∈ Y, ∃ u ∈ Y ∩ T.old,
    ∀ z ∈ T.stage n, ∀ γ < a, B.t j z y = pt γ ↔ ∃ p ∈ T.g, T.forces u z p γ

/-- Once all old labels of Y are covered the argument is uniform in Z. -/
theorem amalgamate (B : Terms L) {pt : O → L} {a δ : O}
    {i : I} {Y A U Z : Set L}
    (pres : T.Presents B pt a Y)
    (names : ∀ u ∈ Y ∩ T.old, ∃ m, u ∈ T.frag i m)
    (cut : ∀ β, pt β ∈ Y → β < a → β ≤ T.d i)
    (hs : T.SmallHull pt δ i A) (sub : A ⊆ U) (cu : B.Closed U)
    (ey : EndExt pt a Y U) (cy : B.Closed Y) (ny : Y.Nonempty) (cc : Y.Countable)
    (ez : EndExt pt δ A Z) (cl : T.CodeClosed pt i Z)
    (oz : Z ⊆ T.old) (nz : Z.Nonempty) (cz : Z.Countable)
    (pz : ∀ x ∈ Z, ∀ y ∈ Z, B.pair x y ∈ Z) :
    ∃ Y', B.Closed Y' ∧ Y'.Countable ∧ EndExt pt a Y Y' ∧ Z ⊆ Y' := by
  refine ⟨B.hull (Z ∪ Y), B.closed_hull _, B.countable_join nz ny pz cy cz cc,
    ⟨subset_union_right.trans B.extensive, ?_⟩, subset_union_left.trans B.extensive⟩
  intro β hb ha γ hg ht
  obtain ⟨j,z,hz,y,hy,eq⟩ := B.split nz ny pz cy ht
  obtain ⟨n,st⟩ := T.cover z (oz hz)
  obtain ⟨u,hu,sound⟩ := pres j n y hy
  obtain ⟨m,hm⟩ := names u hu
  obtain ⟨z',st',hz',same⟩ := T.copy hs ez cl n m hz st
  have low := hg.trans ha
  obtain ⟨p,hp,force⟩ := (sound z st γ low).mp eq
  have mem : (u,p,γ) ∈ T.table i m z' := by
    rw [same]
    exact ⟨hm, lt_of_lt_of_le hg (cut β hb ha), force⟩
  have eq' := (sound z' st' γ low).mpr ⟨p,hp,mem.2.2⟩
  apply ey.2 β hb ha γ hg
  rw [← eq']
  exact cu j _ (sub hz') _ (ey.1 hy)

/-- The countable intersection is taken before quantifying over all
extensions Z. In particular Z need not be included in the sample. -/
theorem mixed (D : Filter I) [CountableInterFilter D]
    (B : Terms L) (pt : O → L) (inj : Function.Injective pt)
    (a δ : O) (X Y : Set L) (A U : I → Set L)
    (pres : T.Presents B pt a Y) (cy : B.Closed Y) (ny : Y.Nonempty) (cc : Y.Countable)
    (fine : ∀ u ∈ T.old, ∀ᶠ i in D, ∃ m, u ∈ T.frag i m)
    (cof : ∀ β < a, ∀ᶠ i in D, β ≤ T.d i)
    (small : ∀ i, T.SmallHull pt δ i (A i)) (sub : ∀ i, A i ⊆ U i)
    (cu : ∀ i, B.Closed (U i)) (ex : ∀ᶠ i in D, EndExt pt δ X (A i))
    (ey : ∀ᶠ i in D, EndExt pt a Y (U i)) :
    ∀ᶠ i in D, EndExt pt δ X (A i) ∧ ∀ Z, EndExt pt δ (A i) Z →
      T.CodeClosed pt i Z → Z ⊆ T.old → Z.Nonempty → Z.Countable →
      (∀ x ∈ Z, ∀ y ∈ Z, B.pair x y ∈ Z) →
      ∃ Y', B.Closed Y' ∧ Y'.Countable ∧ EndExt pt a Y Y' ∧ Z ⊆ Y' := by
  have names : ∀ᶠ i in D, ∀ u ∈ Y ∩ T.old, ∃ m, u ∈ T.frag i m :=
    (eventually_countable_ball (cc.mono inter_subset_left)).mpr fun u hu => fine u hu.2
  have low : ∀ᶠ i in D, ∀ β ∈ pt ⁻¹' Y, β < a → β ≤ T.d i := by
    refine (eventually_countable_ball (cc.preimage inj)).mpr fun β _ => ?_
    by_cases h : β < a
    · exact (cof β h).mono fun _ he _ => he
    · exact Eventually.of_forall fun _ he => (h he).elim
  exact ((names.and low).and (ex.and ey)).mono fun i h =>
    ⟨h.2.1,fun _ => T.amalgamate B pres h.1.1 h.1.2 (small i) (sub i) (cu i) h.2.2 cy ny cc⟩
end Tables
end Canonical
