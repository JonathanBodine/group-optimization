import GeneralDeltaIP.FlowMoves.Double

/-! # A unit penalty larger than the objective diameter pins the links -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Cone.Moves

open Finset Matrix
open scoped Classical

variable {n m : ℕ} (f : Fin m → Dart (Fin n)) (d : Fin n → ℤ) (c x : Fin m → ℤ)

def target (u : Fin n × Fin m) : ℤ := if (u.2.val : ℤ) < |d u.1| then 1 else 0

def liftWord : Edge n m → ℤ := Sum.elim x (Sum.elim x (target d))

theorem lift_bits (hx : bits x) : bits (liftWord d x) := by
  rintro (i|i|u)
  · exact hx i
  · exact hx i
  simp only [liftWord,Sum.elim_inr,target]
  split <;> simp

theorem demand_bound (hx : bits x) (j : Fin n) : |flux f x j| ≤ m := by
  rw [flux_apply]
  refine (abs_sum_le_sum_abs ..).trans ?_
  calc
    _ ≤ ∑ _ : Fin m, (1 : ℤ) := by
      refine sum_le_sum fun i _ ↦ ?_
      rcases hx i with h|h
      · simp [h]
      by_cases a : j = (f i).tail.1
      · simp [h,Values,Dart.val,atom,a,(f i).diff,sgn_abs]
      by_cases b : j = (f i).head.1 <;> simp [h,Values,Dart.val,atom,a,b,Ne.symm (f i).diff,sgn_abs]
    _ = _ := by simp

theorem target_sum (j : Fin n) (h : |d j| ≤ m) :
    (∑ k : Fin m, target d (j,k)) * sign (d j) = -d j := by
  have e : (range m).filter (fun k : ℕ ↦ (k : ℤ) < |d j|) = range |d j|.toNat := by
    ext k
    simp only [mem_filter,mem_range]
    omega
  unfold target
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ if (k : ℤ) < |d j| then (1 : ℤ) else 0),
    sum_boole,e,card_range,Int.toNat_of_nonneg (abs_nonneg _)]
  unfold sign
  split <;> simp <;> omega

theorem lift_flux (hx : bits x) (h : flux f x = d) : flux (double f d) (liftWord d x) = 0 := by
  have aux (j) : flux f x j + (∑ k : Fin m, target d (j,k)) * sign (d j) = 0 := by
    rw [h,target_sum d j (by rw [← h]; exact demand_bound f x hx j),add_neg_cancel]
  ext (j|j)
  · rw [left]
    exact aux j
  rw [right]
  exact aux j

def fee := 2 * Gain.norm c + 1

def toll (u : Fin n × Fin m) := if (u.2.val : ℤ) < |d u.1| then -fee c else fee c

def weights : Edge n m → ℤ := Sum.elim c (Sum.elim 0 (toll d c))

theorem total (z : Edge n m → ℤ) :
    weights d c ⬝ᵥ z = c ⬝ᵥ first z + toll d c ⬝ᵥ both z := by
  simp [dotProduct,Fintype.sum_sum_type,weights,first,both]

theorem violation {z : Fin n × Fin m → ℤ} (hz : bits z) (bad : z ≠ target d) :
    fee c ≤ toll d c ⬝ᵥ z - toll d c ⬝ᵥ target d := by
  obtain ⟨u,hu⟩ := Function.ne_iff.mp bad
  rw [← dotProduct_sub]
  have bound (i) :
      toll d c i * (z - target (m := m) d) i = if z i = target d i then 0 else fee c := by
    rcases hz i with h|h <;> simp only [Pi.sub_apply,h,toll,target] <;> split <;> simp
  have pos : 0 ≤ fee c := by unfold fee; have := Gain.norm_nonneg c; omega
  refine le_trans ?_ (single_le_sum (s := univ) (f := fun i ↦ toll d c i * (z - target (m := m) d) i)
    (fun i _ ↦ by rw [bound]; split <;> simp [pos]) (mem_univ u))
  rw [bound,ite_eq_right hu]

theorem project (z : Edge n m → ℤ) (hz : bits z) (hf : flux (double f d) z = 0)
    (opt : ∀ w, bits w → flux (double f d) w = 0 → weights d c ⬝ᵥ z ≤ weights d c ⬝ᵥ w) :
    Optimal f d c (first z) (flux f (first z) = d) := by
  have bx : bits (first z) := fun j ↦ hz (.inl j)
  refine ⟨fun h ↦ ⟨bx,h⟩,?_⟩
  intro y by' hy
  have cmp := opt _ (lift_bits d y by') (lift_flux f d y by' hy)
  rw [total,total] at cmp
  change c ⬝ᵥ first z + toll d c ⬝ᵥ both z ≤ c ⬝ᵥ y + toll d c ⬝ᵥ target d at cmp
  have eq : both z = target d := by
    by_contra bad
    have hn := violation d c (z := both z) (fun u ↦ hz (.inr (.inr u))) bad
    unfold fee at hn
    have := abs_le.mp (cost_bound c _ bx)
    have := abs_le.mp (cost_bound c _ by')
    omega
  rw [eq] at cmp
  refine ⟨?_,by omega⟩
  ext j
  have he := congrFun hf (.inl j)
  have hd : |d j| ≤ m := by rw [← hy]; exact demand_bound f y by' j
  rw [left,eq,target_sum d j hd,Pi.zero_apply] at he
  omega

end GroupOptimization.GeneralDeltaIP.Flow.Cone.Moves
