import GeneralDeltaIP.Paper3.SparsePin

/-!
# Relative potentials on a switchable border strip
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

namespace Sparse

open Binary Function Matrix Replication
open Module (finrank)
open scoped Classical

variable {K E V I J W M F R : Type} [Field K] {m n p q k c r t s L h : ℕ}
variable {U X : Code K E} {Y : Code K I} {Z : Code K J} {C : Finset K}

open Finset
variable {a b z : E → V} {A : I → V → K} {q' : V → W} {T X' Y' : Set V}

open Switch (PairIndex StripLabels foot tip fold)
open Subdivision (diff)


open Relations (Bits)

private def relative (o : W) (p : Word K W) (y : Word K (PairIndex J)) : Word K (W ⊕ PairIndex J) :=
  (p ∘ fold J o) + Sum.elim (0 : Word K W) y

private theorem relative_diff (l r : F → W) (o : W) (p : Word K W) (y : Word K (PairIndex J)) :
    diff K (foot J l o) (tip J r) (relative o p y) =
      Sum.elim (diff K l r p) (Sum.elim y (fun j ↦ y (j,true) - y (j,false))) := by
  funext e
  rcases e with e | (i | j)
  · change p (r e) + 0 - (p (l e) + 0) = p (r e) - p (l e)
    simp
  · change p o + y i - (p o + 0) = y i
    simp
  change p o + y (j,true) - (p o + y (j,false)) = y (j,true) - y (j,false)
  rw [add_sub_add_left_eq_sub]

private theorem relative_rows [Fintype W] [Fintype J] (A : PairIndex J → Word K (W ⊕ PairIndex J))
    (o : W) (p : Word K W) (y : Word K (PairIndex J)) :
    readings A (relative o p y) =
      readings (collect A (fold J o)) p + readings (fun i ↦ A i ∘ Sum.inr) y := by
  rw [relative,map_add,(collectRows A (fold J o)).1]
  congr 1
  funext i
  change A i ⬝ᵥ Sum.elim (0 : Word K W) y = (A i ∘ Sum.inr) ⬝ᵥ y
  simp [dotProduct,Fintype.sum_sum_type]

/-- Splitting off the relative potentials yields the strip coordinates and
the additional row readings without imposing any restriction on the potentials. -/
theorem borderSpace [Fintype W] [Fintype J]
    (A : PairIndex J → Word K (W ⊕ PairIndex J)) (l r : F → W) (o : W) :
    system (foot J l o) (tip J r) A =
      strip l r (collect A (fold J o)) (readings (fun i ↦ A i ∘ Sum.inr)) := by
  have calcRead (p : Word K W) (y : Word K (PairIndex J)) :=
    congrArg₂ Sum.elim (relative_diff l r o p y) (relative_rows A o p y)
  ext x
  constructor
  · rintro ⟨v,rfl⟩
    let p := v ∘ Sum.inl
    let y : Word K (PairIndex J) := fun i ↦ v (.inr i) - p o
    have recov : relative o p y = v := by
      funext i
      rcases i with w | j
      · exact add_zero (v (.inl w))
      · exact add_sub_cancel (p o) (v (.inr j))
    refine ⟨(p,y),?_⟩
    have eq := calcRead p y
    rw [recov] at eq
    exact eq.symm
  rintro ⟨⟨p,y⟩,rfl⟩
  exact ⟨relative o p y,calcRead p y⟩

theorem collect_comp {I V W Z : Type} [Fintype V] [Fintype W] [Fintype Z]
    (A : I → Word K V) (f : V → W) (g : W → Z) :
    collect (collect A f) g = collect A (g ∘ f) := by
  have eq (x : Word K Z) :
      readings (collect (collect A f) g) x = readings (collect A (g ∘ f)) x := by
    rw [(collectRows _ g).1,(collectRows _ f).1,(collectRows _ (g ∘ f)).1]
    rfl
  funext i z
  have h : collect (collect A f) g i ⬝ᵥ Pi.single z 1 = collect A (g ∘ f) i ⬝ᵥ Pi.single z 1 :=
    congrFun (eq (Pi.single z 1)) i
  simpa only [dotProduct_single,mul_one] using h


def stripMap [Fintype V] [Fintype J] (A : PairIndex J → Word K V)
    (u : Bits (PairIndex J) → V → W ⊕ PairIndex J) (b : Bits (PairIndex J)) :=
  readings (fun i ↦ collect A (u b) i ∘ Sum.inr)

theorem allStrips [Fintype V] [Fintype J] [Fintype W] (a z : E → V) (l r : F → W)
    (o : W) (q : V → W) (x : PairIndex J → V)
    (u : Bits (PairIndex J) → V → W ⊕ PairIndex J) (scheme : Switch.scheme a z l r o q x u)
    (A : PairIndex J → Word K V) (b : Bits (PairIndex J)) :
    sMinor (system a z A) (strip l r (collect A q) (stripMap A u b)) := by
  have minor := contract A a z _ _ _ (scheme.1 b)
  rw [borderSpace _ l r o,collect_comp,scheme.2.1 b] at minor
  exact minor


theorem changes [Fintype V] [Fintype J] (a z : E → V) (l r : F → W)
    (o : W) (q : V → W) (x : PairIndex J → V)
    (u : Bits (PairIndex J) → V → W ⊕ PairIndex J) (inj : Injective x)
    (scheme : Switch.scheme a z l r o q x u) (A : PairIndex J → Word K V) (b i j) :
    stripMap A u b (Pi.single j 1) i =
      stripMap A u 0 (Pi.single j 1) i + if b j = 0 then 0 else A i (x j) := by
  obtain ⟨_,_,fixed,chosen⟩ := scheme
  change (collect A (u b) i ∘ Sum.inr) ⬝ᵥ Pi.single j 1 =
    (collect A (u 0) i ∘ Sum.inr) ⬝ᵥ Pi.single j 1 + _
  rw [dotProduct_single,dotProduct_single,mul_one,mul_one,Function.comp_apply,
    Function.comp_apply,add_comm,← sub_eq_iff_eq_add]
  let changeAt (v : V) :=
    (if u b v = Sum.inr j then A i v else 0) - (if u 0 v = Sum.inr j then A i v else 0)
  have restrict : (∑ k, changeAt (x k)) =
      collect A (u b) i (.inr j) - collect A (u 0) i (.inr j) := by
    rw [collect,collect,← sum_sub_distrib]
    refine Fintype.sum_of_injective x inj _ _ ?_ ?_
    · intro v off
      rw [fixed b v off,sub_self]
    intro k
    by_cases h : b k = 0 <;> simp [changeAt,chosen,h]
  rw [← restrict,Fintype.sum_eq_single j]
  · by_cases bit : b j = 0 <;> simp [changeAt,chosen,bit]
  intro k ne
  by_cases bit : b k = 0 <;> simp [changeAt,chosen,bit,ne]


theorem pickSquare [Fintype I] (A : I → Word K V) (x : I → V)
    (f : Bits I → (Word K I →ₗ[K] Word K I)) (ind : Independent A x)
    (toggle : ∀ b i j, f b (Pi.single j 1) i =
      f 0 (Pi.single j 1) i + if b j = 0 then 0 else A i (x j)) :
    ∃ b, Bijective (f b) := by
  let c (b : Bits I) (j : I) := f b (Pi.single j 1)
  have diff : (fun j ↦ c 1 j - c 0 j) = (fun j i ↦ A i (x j)) := by
    funext j i
    simp only [c,Pi.sub_apply,toggle 1,Pi.one_apply,one_ne_zero,ite_false,add_sub_cancel_left]
  obtain ⟨b,chosen⟩ := alternatives (K := K) (c 1) (c 0) (by rw [diff]; exact ind)
  let s : Bits I := fun i ↦ if b i then 1 else 0
  have eq : c s = (fun j ↦ if b j then c 1 j else c 0 j) := by
    funext j i
    cases h : b j <;> simp [c,toggle s,toggle 1,s,h]
  rw [← eq] at chosen
  have inj : Injective (f s) := by
    intro u v same
    have van : ∑ i, (u-v) i • c s i = 0 := by
      have units : ∑ i, (u-v) i • (Pi.single i 1 : Word K I) = u-v := by
        funext j
        simp [Finset.sum_apply,Pi.single_apply]
      simpa only [map_sum,map_smul,c,map_sub,same,sub_self] using congrArg (f s) units
    exact sub_eq_zero.mp (funext (Fintype.linearIndependent_iff.mp chosen (u-v) van))
  exact ⟨s,inj,LinearMap.surjective_of_injective inj⟩

end Sparse

end GroupOptimization.GeneralDeltaIP.Paper.S3
