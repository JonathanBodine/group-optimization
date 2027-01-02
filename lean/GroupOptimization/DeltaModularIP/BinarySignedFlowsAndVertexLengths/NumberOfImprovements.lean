import GroupOptimization.DeltaModularIP.BinarySignedFlowsAndVertexLengths.NumberOfImprovementsHelpers

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Matrix GroupSFM.Machine GainGraphs
open scoped Classical

variable {n m : ℕ}

open SignedFlows
open Filter Topology Finset
open Shared.Flow

section

attribute [local instance] Matrix.seminormedAddCommGroup

/-- Among m+1 ternary differences there is a short integer relation. -/
private theorem numberOfImprovements_aux_relation (hm : 2 ≤ m)
    (d : Fin (m+1) → Fin m → ℤ) (hd : ∀ i j, |d i j| ≤ 1) :
    ∃ t : Fin (m+1) → ℤ, t ≠ 0 ∧ (∀ i, |t i| ≤ ((m : ℤ) + 1)^m) ∧
      ∀ j, (∑ i, t i * d i j) = 0 := by
  let A := Matrix.of fun j i ↦ d i j
  have hA : ‖A‖ ≤ 1 := by
    rw [Matrix.norm_le_iff zero_le_one]
    intro i j
    simpa [A,Int.norm_eq_abs] using (Int.cast_le (R := ℝ)).mpr (hd j i)
  obtain ⟨t,ne,eq,ht⟩ := Int.Matrix.exists_ne_zero_int_vec_norm_le A (by simp) (by simp; omega)
  simp only [Fintype.card_fin,Nat.cast_add,Nat.cast_one,max_eq_left hA,
    mul_one,add_sub_cancel_left,div_one,Real.rpow_natCast] at ht
  refine ⟨t,ne,fun i ↦ ?_,fun j ↦ ?_⟩
  · have h := (norm_le_pi_norm t i).trans ht
    rw [Int.norm_eq_abs] at h
    exact_mod_cast h
  · simpa [A,mulVec,dotProduct,mul_comm] using congrFun eq j

/-- A large enough decay between sample times makes a short relation impossible. -/
private theorem numberOfImprovements_aux_rank (hm : 2 ≤ m)
    (d : Fin (m+1) → Fin m → ℤ) (hd : ∀ i j, |d i j| ≤ 1)
    (c : Fin m → ℤ) (pos : ∀ i, 0 < c ⬝ᵥ d i)
    (drop : ∀ i j, i < j → (2 : ℤ)^(2*m^2) * (c ⬝ᵥ d j) ≤ c ⬝ᵥ d i) : False := by
  obtain ⟨t,ne,bd,eq⟩ := numberOfImprovements_aux_relation hm d hd
  let g i := c ⬝ᵥ d i
  have zero : (∑ i, t i * g i) = 0 := by
    simp only [g,dotProduct,mul_sum]
    rw [sum_comm]
    apply sum_eq_zero
    intro j _
    simp_rw [mul_left_comm (t _) (c j)]
    rw [← mul_sum,eq,mul_zero]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
  let S := univ.filter fun i ↦ t i ≠ 0
  have hn : S.Nonempty := ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  let a := S.min' hn
  have ha : t a ≠ 0 := (mem_filter.mp (min'_mem S hn)).2
  have hbound : (m : ℤ) * ((m : ℤ)+1)^m < 2^(2*m^2) := by
    have hlt : (m : ℤ) < 2^m := by exact_mod_cast (Nat.lt_two_pow_self (n := m))
    have hle : ((m : ℤ)+1)^m ≤ (2:ℤ)^(m^2) := by
      rw [sq,pow_mul]; gcongr; omega
    rw [two_mul,pow_add]
    apply mul_lt_mul_of_lt_of_le_of_nonneg_of_pos _ hle (by positivity) (by positivity)
    exact hlt.trans_le (pow_le_pow_right₀ (by decide) (by nlinarith))
  have total : (∑ i ∈ univ.erase a, t i * g i) = -(t a * g a) := by
    rw [sum_erase_eq_sub (mem_univ a),zero,zero_sub]
  let D := (2 : ℤ)^(2*m^2)
  let B := ((m : ℤ)+1)^m
  have hD : 0 < D := by unfold D; positivity
  have hB : 0 < B := by unfold B; positivity
  have hs : ∑ j ∈ univ.erase a, D * |t j * g j| ≤ ∑ _j ∈ univ.erase a, B * g a := by
    refine sum_le_sum fun j hj ↦ ?_
    rw [abs_mul,abs_of_pos (pos j),mul_left_comm]
    by_cases ht : t j = 0
    · simpa [ht] using mul_nonneg hB.le (pos a).le
    have aj : a < j := lt_of_le_of_ne (min'_le _ j (mem_filter.mpr ⟨mem_univ _,ht⟩))
      (mem_erase.mp hj).1.symm
    exact mul_le_mul (bd j) (drop _ _ aj) (mul_nonneg hD.le (pos j).le) hB.le
  rw [← mul_sum,sum_const,card_erase_of_mem (mem_univ a),card_univ,Fintype.card_fin,
    Nat.add_sub_cancel,nsmul_eq_mul] at hs
  have h := (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) hD.le).trans hs
  rw [total,abs_neg,abs_mul,abs_of_pos (pos a)] at h
  have lo : 1 ≤ |t a| := abs_pos.mpr ha
  have l := mul_le_mul_of_nonneg_right lo (pos a).le
  rw [one_mul] at l
  have h' := (mul_le_mul_of_nonneg_left l hD.le).trans h
  rw [← mul_assoc] at h'
  exact (not_lt_of_ge h') (mul_lt_mul_of_pos_right hbound (pos a))

end

private theorem numberOfImprovements_aux_decay {g : ℕ → ℤ} {T : ℕ} (hm : 2 ≤ m)
    (pos : ∀ i ≤ T, 0 < g i) (dec : ∀ i < T, g i ≤ m * (g i - g (i+1)))
    (i j : ℕ) (hij : i + 2*m^3 ≤ j) (hj : j ≤ T) :
    (2 : ℤ)^(2*m^2) * g j ≤ g i := by
  have anti (a b : ℕ) (h : a ≤ b) (hb : b ≤ T) : g b ≤ g a := by
    induction b, h using Nat.le_induction with
    | base => exact le_rfl
    | succ b hb' ih =>
      have step := dec b (by omega)
      have d : g (b+1) ≤ g b := by
        by_contra! bad
        have := mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg m)
          (sub_nonpos.mpr bad.le)
        linarith [pos b (by omega)]
      exact d.trans (ih (by omega))
  have half (a : ℕ) (ha : a+m ≤ T) : 2 * g (a+m) ≤ g a := by
    have h (l : ℕ) (hl : l ≤ m) : l * g (a+m) ≤ (m : ℤ) * (g a - g (a+l)) := by
      induction l with
      | zero => simp
      | succ l ih =>
        rw [Nat.cast_succ,add_mul,one_mul,← Nat.add_assoc]
        linarith [ih (by omega),(anti (a+l) (a+m) (by omega) ha).trans (dec (a+l) (by omega))]
    have := le_of_mul_le_mul_left (h m le_rfl) (by omega : (0 : ℤ) < m)
    linarith
  have h (l : ℕ) (hl : i+l*m ≤ T) : (2 : ℤ)^l * g (i+l*m) ≤ g i := by
    induction l with
    | zero => simp
    | succ l ih =>
      rw [Nat.succ_mul,← Nat.add_assoc] at hl ⊢
      rw [pow_succ,mul_assoc]
      exact (mul_le_mul_of_nonneg_left (half _ hl) (by positivity)).trans (ih (by omega))
  rw [show 2*m^3 = 2*m^2*m by ring] at hij
  exact (mul_le_mul_of_nonneg_left (anti _ _ hij hj) (by positivity)).trans (h _ (hij.trans hj))

/-- Lemma M.4 (Number of improvements). From feasible y₀, flip any improvement
from Lemma M.3 until the first optimum. This takes at most 2m⁴ flips for
m ≥ 2 and at most one for m = 1. The sequence after stopping is immaterial. -/
theorem numberOfImprovements {n m : ℕ} (H : SignedGraph (Fin n) (Fin m)) (hH : Loopless H)
    (b : Fin n → ℤ) (c : Fin m → ℤ) (y : ℕ → Fin m → ℤ) (h₀ : Feasible H b (y 0))
    (step : ∀ t, (∀ j ≤ t, ¬ Optimal H b c (y j)) →
      ∃ F, Improvement H c (y t) F ∧ y (t + 1) = flip (y t) (indicator F)) :
    ∃ T : ℕ, Optimal H b c (y T) ∧ (∀ t < T, ¬ Optimal H b c (y t)) ∧
      (2 ≤ m → T < 2 * m^4 + 1) ∧ (m = 1 → T ≤ 1) := by
  have fin : Set.Finite {x | Feasible H b x} := by
    refine (Set.finite_range (indicator (m := m))).subset fun z hz ↦ ?_
    refine ⟨univ.filter fun i ↦ z i = 1, ?_⟩
    funext i
    rcases hz.1 i with h|h <;> simp [indicator,h]
  obtain ⟨x,hx,least⟩ := exists_min_image fin.toFinset (fun v ↦ c ⬝ᵥ v)
    ⟨y 0,fin.mem_toFinset.mpr h₀⟩
  have fx : Feasible H b x := fin.mem_toFinset.mp hx
  let T := 2*m^4
  let L := if m = 1 then 1 else T
  let g i := c ⬝ᵥ y i - c ⬝ᵥ x
  have existsBest : ∃ t, t ≤ L ∧ Optimal H b c (y t) := by
    by_contra! no
    have improve (t) (ht : t < L) (hy : Feasible H b (y t)) :
        Feasible H b (y (t+1)) ∧ g t ≤ m * (g t - g (t+1)) := by
      obtain ⟨F,hF,eq⟩ := step t fun j hj ↦ no j (by omega)
      simp only [g,eq,sub_sub_sub_cancel_right]
      exact numberOfImprovements_aux_step H b c _ x hy fx F hF
    have feas (t) (ht : t ≤ L) : Feasible H b (y t) := by
      induction t with
      | zero => exact h₀
      | succ t ih => exact (improve t ht (ih (by omega))).1
    have pos (t) (ht : t ≤ L) : 0 < g t := by
      by_contra! h
      exact no t ht ⟨feas t ht,fun z hz ↦
        (sub_nonpos.mp h).trans (least z (fin.mem_toFinset.mpr hz))⟩
    have drop (t) (ht : t < L) := (improve t ht (feas t ht.le)).2
    rcases m with _|m
    · exact no 0 (Nat.zero_le _) ⟨h₀,fun z _ ↦ by simp [dotProduct]⟩
    by_cases one : m + 1 = 1
    · have le : 1 ≤ L := by simp [L,one]
      have h := drop 0 le
      rw [one,Nat.cast_one] at h
      linarith [pos 1 le]
    have hm : 2 ≤ m + 1 := by omega
    let sample (j : Fin (m+1+1)) := j.val * (2*(m+1)^3)
    have le (j) : sample j ≤ L := by
      simp only [L,one,ite_false,T,sample]
      calc
        _ ≤ (m+1)*(2*(m+1)^3) := Nat.mul_le_mul_right _ (Nat.le_of_lt_succ j.isLt)
        _ = _ := by ring
    let d j := y (sample j) - x
    refine numberOfImprovements_aux_rank hm d (fun i j ↦ ?_) c (fun i ↦ ?_) (fun i j hij ↦ ?_)
    · have := (feas _ (le i)).1 j
      have := fx.1 j
      simp only [d,Pi.sub_apply,abs_le]
      omega
    · rw [show d i = _ from rfl,dotProduct_sub]; exact pos _ (le i)
    · simp only [d,dotProduct_sub]
      apply numberOfImprovements_aux_decay hm pos drop (sample i) (sample j) _ (le j)
      exact (Nat.succ_mul i.val _).symm.le.trans (Nat.mul_le_mul_right _ hij)
  let t := Nat.find existsBest
  obtain ⟨hL,hopt⟩ := Nat.find_spec existsBest
  change t ≤ L at hL
  refine ⟨t,hopt,fun j hj ho ↦ Nat.find_min existsBest hj ⟨hj.le.trans hL,ho⟩,?_,?_⟩
  · intro hm
    simp only [L,show m ≠ 1 by omega,ite_false,T] at hL
    exact Nat.lt_succ_of_le hL
  · intro h
    simpa [L,h] using hL

end GroupOptimization.DeltaModularIP
end
