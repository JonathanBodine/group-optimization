import GeneralDeltaIP.Paper6.PotentialOutput

/-! # Bounding the strong input size independently of the price and bound registers -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Potential

open Finset Matrix Stable Stable.Box
open Stable.Clause (Literal)
open GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

open Certificates FlowPrivate

theorem site_words {n} (p : Site n) : (site p).words ≤ n+4 := by
  cases p <;> simp only [site,Value.words] <;> omega

theorem menu_words (T : Rows) : T.input.words ≤ T.m * (T.m+13) + 1 := by
  rw [Rows.input,Menu.input,Value.words]
  have step (j) : (Value.pair (.integerVector (T.menu.q j))
      (.pair (.groupIndex (Equiv.refl _) (T.menu.h j)) (.rat (T.menu.c j)))).words ≤ T.m + 12 := by
    have h := ((Equiv.refl _).symm (T.menu.h j)).isLt
    simp only [Value.integerVector,Value.words,Value.rats_words,Value.groupIndex]
    omega
  have cost := sum_le_sum (s := univ) fun j _ ↦ step j
  simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at cost
  have e : T.menu.size = T.m := rfl
  rw [Nat.mul_add] at cost ⊢
  nlinarith

namespace Component

theorem words (J : Component) (M : ℕ) (h : J.size ≤ M) : J.data.words ≤ 100*(M+1)^2 := by
  unfold size at h
  have entry (i) : (J.T i).input.words ≤ (J.T i).m*(M+13) + 1 := by
    have le : (J.T i).m ≤ ∑ j, (J.T j).m :=
      single_le_sum (f := fun i ↦ (J.T i).m) (fun _ _ ↦ Nat.zero_le _) (mem_univ i)
    exact (menu_words _).trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) _)
  have m := sum_le_sum (s := univ) fun i _ ↦ entry i
  rw [sum_add_distrib,← sum_mul] at m
  have sp (i) : (Value.vec 3 fun a ↦ site (J.p i a)).words ≤ 3*(J.n+4)+3+1 := by
    have t := sum_le_sum (s := univ) fun a _ ↦ site_words (J.p i a)
    simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at t
    rw [Value.words]
    omega
  have p := sum_le_sum (s := univ) fun i _ ↦ sp i
  simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at m p
  have src : (raw J.C).words ≤ 50*(M+1)^2 := by
    simp only [raw,Numbering.weights,Numbering.loads,Value.words,Value.integerMatrix,
      Value.integerVector,Value.rats_words,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,
      Numbering.node,Numbering.prod,Numbering.fin,Numbering.binary]
    have b : J.n ≤ M := by omega
    nlinarith [Nat.mul_le_mul b b]
  have tables : (Value.vec J.s fun i ↦ (J.T i).input).words ≤ 20*(M+1)^2 := by
    rw [Value.words]
    nlinarith
  have places : (Value.vec J.s fun i ↦ .vec 3 fun a ↦ site (J.p i a)).words ≤ 20*(M+1)^2 := by
    rw [Value.words]
    have b : J.s ≤ M := by omega
    have a : J.n ≤ M := by omega
    refine (Nat.add_le_add_right (Nat.add_le_add p b) 1).trans ?_
    nlinarith [Nat.mul_le_mul b a]
  simp only [data,Value.words,Value.integerVector,Value.rats_words] at tables places ⊢
  nlinarith

end Component

theorem Cluster.words {Ω : Type} {P : Ω → Cluster} :
    Time (fun i ↦ (P i).size) (fun i ↦ (P i).input.words) := by
  have a : Time (fun i ↦ (P i).size) (fun i ↦ (P i).size) := Small.base
  refine (((a.mul ((Small.const 100).mul ((a.add (.const 1)).pow 2))).add a).add (.const 10)).mono
    fun i ↦ ?_
  have v (j) : ((P i).part j).size ≤ (P i).size := by
    exact le_trans (single_le_sum (f := fun j ↦ ((P i).part j).size)
      (fun _ _ ↦ Nat.zero_le _) (mem_univ j)) (Nat.le_add_left _ _)
  have h := sum_le_sum (s := univ) fun j _ ↦ ((P i).part j).words _ (v j)
  simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at h
  simp only [input,Value.words]
  have le : (P i).q ≤ (P i).size := Nat.le_add_right _ _
  have z := h.trans (Nat.mul_le_mul_right (100 * ((P i).size + 1)^2) le)
  omega

end GroupOptimization.GeneralDeltaIP.Paper.S6.Potential
