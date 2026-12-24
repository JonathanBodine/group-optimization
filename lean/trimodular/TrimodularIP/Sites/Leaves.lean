import TrimodularIP.Sites.Anchors

/-! # A positive-height direction at an anchor vertex

If no cover contains the anchors and all the leaves U, a direction of
height exactly one suffices. We need no maximization of the cover score.
The parameter k bounds the size of a hit set on U. We only use the two
extremes k = |U| and k = 0.
-/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Sites

open Circuits Representatives Matrix Finset Function
open scoped Classical

variable {ι : Type} [Fintype ι] {V : Submodule ℝ (ι → ℝ)}

namespace Projection

variable {κ : Type} {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ f H Y : Fin n → ℤ} {I J : Finset ι}
  {M η : ℝ}

variable {S U : Finset ι} {i j : ι} {r : Fin n → ℤ} {x y : Fin n → ℝ}

variable [Fintype κ] {q t : Index ι κ → ℤ} {P : Form n}

open GroupOptimization.TrimodularIP.Positive

variable {v d : Fin n → ℝ} {p l : ι} {a : ι ⊕ κ} {z : ι ⊕ κ → ℤ}

variable {h : LocalData D F γ I} {u w : ι → ℝ}

def anchors (p l : ι) (U : Finset ι) : Finset ι := insert p (insert l U)

structure Leaves (I : Finset ι) (p l : ι) (U : Finset ι) : Prop where
  sub : U ⊆ I
  left : p ∉ U
  right : l ∉ U

def Misses (h : LocalData D F γ I) (p : ι) (U : Finset ι) :=
  ∀ i ∈ U, ¬ Hit h {p,i}

def movement (p l : ι) (U : Finset ι) (k : ℝ) : ι → ℝ :=
  (1/3-k) • Pi.single p (1:ℝ) + (2/3-U.card+k) • Pi.single l (1:ℝ) + bit U

theorem bit_dot (u : ι → ℝ) (U : Finset ι) : u ⬝ᵥ bit U = ∑ i ∈ U, u i := by
  simp [dotProduct,bit]

theorem movement_dot (u : ι → ℝ) (p l : ι) (U : Finset ι) (k : ℝ) :
    u ⬝ᵥ movement p l U k =
    (1/3-k) * u p + (2/3-U.card+k) * u l + ∑ i ∈ U, u i := by
  simp [movement,dotProduct_add,dotProduct_smul,bit_dot]

omit [Fintype ι] in
theorem movement_leaf (k : ℝ) (hp : i ≠ p) (hl : i ≠ l) : movement p l U k i = bit U i := by
  simp [movement,hp,hl]

theorem movement_sum (A : Anchors h p l) (hs : U ⊆ I) (k : ℝ) :
    ∑ i ∈ I, movement p l U k i = 1 := by
  have he : I ∩ U = U := inter_eq_right.mpr hs
  simp only [movement,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.single_apply,bit,
    sum_add_distrib,mul_ite,mul_one,mul_zero]
  simp [A.left,A.right,he]
  ring

omit [Fintype ι] in
theorem Leaves.subset (L : Leaves I p l U) (hS : S ⊆ U) : Leaves I p l S :=
  ⟨hS.trans L.sub,fun h ↦ L.left (hS h),fun h ↦ L.right (hS h)⟩

theorem anchors_sub (A : Anchors h p l) (hs : U ⊆ I) : anchors p l U ⊆ I :=
  insert_subset A.left (insert_subset A.right hs)

theorem score_lt (A : Anchors h p l) (hs : U ⊆ I) (hf : ¬ Covered h (anchors p l U))
    (hq : Cancellation D F I q) (hb : beta q = 1)
    (hp : normal h q p = 1) (hl : normal h q l = 1) :
    ∑ i ∈ U, normal h q i ≤ (U.card:ℝ) - 1 := by
  have hex : ∃ i ∈ U, normal h q i ≠ 1 := by
    by_contra! he
    apply hf
    rw [covered_def]
    refine ⟨anchors_sub A hs,q,hq,hb,?_⟩
    intro i hi
    simp only [anchors,mem_insert] at hi
    rcases hi with rfl|rfl|hi
    · exact hp
    · exact hl
    exact he _ hi
  obtain ⟨i,hi,he⟩ := hex
  have h0 : normal h q i ≤ 0 := by
    rcases (normal_cover h hq hb (hs hi)).resolve_left he with e|e <;> linarith
  have hc : ∑ j ∈ U.erase i, normal h q j ≤ ∑ _j ∈ U.erase i, (1:ℝ) :=
    sum_le_sum fun j _ ↦ (abs_le.mp (normal_bound h hq j)).2
  have hp := card_pos.mpr ⟨i,hi⟩
  rw [sum_const,nsmul_eq_mul,mul_one,card_erase_of_mem hi,Nat.cast_sub hp,Nat.cast_one] at hc
  rw [← add_sum_erase _ _ hi]
  exact add_le_of_nonpos_of_le h0 hc

theorem misses_value (A : Anchors h p l) (hs : U ⊆ I) (hm : Misses h p U)
    (hq : Cancellation D F I q) (hb : beta q = 1/3)
    (hp : normal h q p = 2/3) (hi : i ∈ U) : normal h q i = -1/3 := by
  exact (normal_hit h hq hb (hs hi)).resolve_left fun he ↦ hm i hi
    (both_hit h (i := ⟨p,A.left⟩) (j := ⟨i,hs hi⟩) hq hb
      ((normal_in h _ A.left).symm.trans hp) ((normal_in h _ (hs hi)).symm.trans he))

theorem movement_admitted (A : Anchors h p l) (hs : U ⊆ I)
    (hf : ¬ Covered h (anchors p l U)) {k : ℝ}
    (hk : k = U.card ∨ (k = 0 ∧ Misses h p U)) :
    Admitted h (Positive.pair p l) (movement p l U k) := by
  intro q hq he
  rw [movement_dot]
  rcases A.tight hq he with ⟨hb,hp,hl⟩|⟨hb,hp,hl⟩|⟨hb,hp,hl⟩
  · simp only [hp,hl,mul_zero,zero_add]
    exact sum_nonpos fun i _ ↦ normal_zero h hq hb i
  · rw [hp,hl]
    rcases hk with rfl|⟨rfl,hm⟩
    · have hu : ∑ i ∈ U, normal h q i ≤ ∑ _i ∈ U, (2/3:ℝ) := by
        apply sum_le_sum
        intro i hi
        rcases normal_hit h hq hb (hs hi) with e|e <;> linarith
      rw [sum_const,nsmul_eq_mul] at hu
      linarith
    rw [sum_congr rfl (fun _ hi ↦ misses_value A hs hm hq hb hp hi),sum_const,nsmul_eq_mul]
    linarith
  rw [hp,hl]
  linarith [score_lt A hs hf hq hb hp hl]

end Projection
end GroupOptimization.TrimodularIP.Sites
