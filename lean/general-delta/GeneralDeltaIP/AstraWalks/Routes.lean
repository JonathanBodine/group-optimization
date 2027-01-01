import GeneralDeltaIP.AstraWalks.Coarea

/-! # Construct both directed routings by separation, and recover every cut -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks

open Finset Matrix GeneralDeltaIP.Flow Flow.Cone
open scoped Classical

variable {V I : Type} [Fintype I] [Fintype V] (f : I → Dart V)

private theorem routing {z : I → ℝ} (h : RealCuts f z) (e : I) :
    ∃ a : I → Bool → ℝ, (∀ i b, 0 ≤ a i b ∧ a i b ≤ capAt z e i) ∧
    ∀ v, (∑ i, (axis (f i) v : ℝ) * (a i true - a i false)) =
      (axis (f e) v : ℝ) * z e := by
  let col (i : I) (d : ℝ) : V ⊕ I → ℝ := Sum.elim
    (fun v ↦ d * axis (f i) v) (fun j ↦ if i = j then 1 else 0)
  let A : I ⊕ I ⊕ I → V ⊕ I → ℝ := Sum.elim (fun i ↦ col i 1)
    (Sum.elim (fun i ↦ col i (-1)) (fun i ↦ col i 0))
  let rhs : V ⊕ I → ℝ := Sum.elim (fun v ↦ (axis (f e) v : ℝ) * z e) (capAt z e)
  have dual (y : V ⊕ I → ℝ) (hy : ∀ j, 0 ≤ A j ⬝ᵥ y) : 0 ≤ rhs ⬝ᵥ y := by
    let p (v : V) := y (.inl v)
    have bound (i : I) : |dropAt p (f i)| ≤ y (.inr i) := by
      rw [← axis_sum]
      have a := hy (.inl i)
      have b := hy (.inr (.inl i))
      simp [A,col,dotProduct,Fintype.sum_sum_type,ite_mul,mul_comm] at a b
      unfold p
      rw [abs_le]
      constructor <;> linarith
    have le : |dropAt p (f e)| * z e ≤ ∑ i, y (.inr i) * capAt z e i :=
      (priceCut f h e p).trans (sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_right (bound i) (by unfold capAt; split; exact le_rfl; exact h.1 i))
    rw [dotProduct_comm]
    simp only [rhs,dotProduct,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,← mul_assoc,← sum_mul]
    rw [show (∑ v, y (.inl v) * (axis (f e) v : ℝ)) = dropAt p (f e) from axis_sum p (f e)]
    linarith [mul_le_mul_of_nonneg_right (neg_le_abs (dropAt p (f e))) (show 0 ≤ z e from h.1 e)]
  obtain ⟨w,hw,eq⟩ := conical A rhs dual
  refine ⟨fun i b ↦ if b then w (.inl i) else w (.inr (.inl i)),?_,?_⟩
  · intro i b
    have a := eq (.inr i)
    simp [rhs,A,col,Fintype.sum_sum_type,mul_ite] at a
    cases b <;> simp only [Bool.false_eq_true,↓reduceIte] <;>
      exact ⟨hw _,by linarith [hw (.inl i),hw (.inr (.inl i)),hw (.inr (.inr i))]⟩
  intro v
  have a := eq (.inl v)
  simp [rhs,A,col,Fintype.sum_sum_type,mul_comm] at a
  simp [sub_mul,sum_sub_distrib,mul_comm]
  linarith

private theorem cut_back {z : I → ℝ} {a} (h : Lifts f z a) :
    RealCuts f z := by
  refine ⟨h.1,h.2.1,?_⟩
  intro S e he
  let p (v : V) : ℝ := if v ∈ S then 1 else 0
  have val (i : I) : |dropAt p (f i)| = if crosses S (f i) then 1 else 0 := by
    by_cases l : (f i).tail.1 ∈ S <;> by_cases r : (f i).head.1 ∈ S <;>
      simp [dropAt,p,crosses,l,r]
  have eq : dropAt p (f e) * z e = ∑ i, dropAt p (f i) * (a e i true - a e i false) := by
    simp_rw [← axis_sum,sum_mul,mul_assoc,← h.2.2.2,mul_sum]
    rw [sum_comm]
  have le (i : I) : |dropAt p (f i) * (a e i true - a e i false)| ≤
      (if crosses S (f i) then z i else 0) - (if i = e then z e else 0) := by
    have lt := h.2.2.1 e i true
    have lf := h.2.2.1 e i false
    rw [abs_mul,val]
    by_cases same : i = e
    · subst i
      simp [capAt] at lt lf
      simp [he,le_antisymm lt.2 lt.1,le_antisymm lf.2 lf.1]
    simp [capAt,Ne.symm same] at lt lf
    by_cases c : crosses S (f i)
    · simp [c,same,abs_le]
      constructor <;> linarith
    simp [c,same]
  have b := (abs_sum_le_sum_abs _ univ).trans (sum_le_sum (s := univ) fun i _ ↦ le i)
  rw [← eq,abs_mul,val,ite_eq_left he,one_mul,abs_of_nonneg (show 0 ≤ z e from h.1 e),
    sum_sub_distrib] at b
  simp only [sum_ite_eq',mem_univ,↓reduceIte] at b
  linarith

theorem lift_iff (z : I → ℝ) : RealCuts f z ↔ ∃ a, Lifts f z a := by
  constructor
  · intro h
    choose a cap flow using routing f h
    exact ⟨a,h.1,h.2.1,cap,flow⟩
  rintro ⟨a,h⟩
  exact cut_back f h

end GroupOptimization.GeneralDeltaIP.AstraWalks
