import GeneralDeltaIP.FlowTariff.Density
import GeneralDeltaIP.GridDigits.Results

/-! # Exposing a binary direction through each positive dual component -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Cone.Tariff

open Finset Matrix
open scoped Classical

open Stable.Box

variable {V : Type} {m : ℕ} {p a : ℤ} {z x y w : Fin m → ℤ} {D : Fin m → Dart V}

def extract (z : Fin m → ℤ) (a : ℤ) : Fin m → ℤ :=
  fun i ↦ if a < 0 ∧ 0 < z i then 1 else 0

theorem marked [Fintype V] (h : Density D w z p a) {i : Fin m} (pos : 0 < z i) :
    ∃ x, within z x ∧ bits x ∧ flux D x = 0 ∧ x i = 1 ∧ p * (w ⬝ᵥ x) = a * gain x := by
  by_contra no
  let v : Fin m → ℤ := fun j ↦ if j = i then 1 else 0
  let r := p • w - a • ((fun _ ↦ (1:ℤ)) : Fin m → ℤ) - v
  have cost (x : Fin m → ℤ) : r ⬝ᵥ x = p * (w ⬝ᵥ x) - a * gain x - x i := by
    unfold r
    rw [sub_dotProduct,sub_dotProduct,smul_dotProduct,smul_dotProduct,smul_eq_mul,smul_eq_mul]
    simp [dotProduct,v,gain,ite_mul]
  have cert : localPrice D z r := by
    intro x sub hx flow
    rw [cost]
    have le := h.compare x hx flow
    rcases hx i with u|u
    · omega
    have ne : p * (w ⬝ᵥ x) ≠ a * gain x := fun eq ↦ no ⟨x,sub,hx,flow,u,eq⟩
    omega
  have b := cutCone _ _ _ h.feasible cert
  rw [cost,h.tight] at b
  omega

theorem mass_bound (hx : bits x) : 0 ≤ gain x ∧ gain x ≤ m := by
  have lo (i) : 0 ≤ x i := by rcases hx i with h|h <;> omega
  have hi (i) : x i ≤ 1 := by rcases hx i with h|h <;> omega
  exact ⟨sum_nonneg fun i _ ↦ lo i,(sum_le_sum fun i _ ↦ hi i).trans (by simp)⟩

theorem mass_pos (hx : bits x) {i} (h : x i = 1) : 0 < gain x := by
  have lo (i) : 0 ≤ x i := by rcases hx i with h'|h' <;> omega
  exact lt_of_lt_of_le (by omega : 0 < x i) (single_le_sum (fun j _ ↦ lo j) (mem_univ i))

theorem scaled_bits (hx : bits x) (hy : bits y) : restricts m (gain x • y) := by
  have mg := mass_bound hx
  intro i
  rcases hy i with h|h <;> simp [h,abs_of_nonneg mg.1]
  omega

theorem unique (hx : bits x) (hy : bits y) (hp : 0 < p)
    (u : p * (tilt m w ⬝ᵥ x) = a * gain x) (v : p * (tilt m w ⬝ᵥ y) = a * gain y)
    (px : 0 < gain x) (py : 0 < gain y) : x = y := by
  have eq : gain y • x = gain x • y := by
    refine (gridDigits m w).1 _ _ (scaled_bits hy hx) (scaled_bits hx hy) ?_
    rw [dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul]
    apply mul_left_cancel₀ hp.ne'
    rw [mul_left_comm, u, mul_left_comm p, v]
    ring
  funext i
  have t := congrFun eq i
  rcases hx i with u|u <;> rcases hy i with v|v <;> simp [u,v] at t ⊢ <;> omega

theorem choose [Fintype V] (h : Density D (tilt m w) z p a) (neg : a < 0) :
    let x := extract z a
    bits x ∧ flux D x = 0 ∧ 0 < gain x ∧ p * (tilt m w ⬝ᵥ x) = a * gain x := by
  obtain ⟨i,pos⟩ : ∃ i, 0 < z i := by
    by_contra! no
    exact (h.detects neg).not_ge (sum_nonpos fun j _ ↦ no j)
  obtain ⟨x,sub,hx,flow,ix,eq⟩ := marked h pos
  have px := mass_pos hx ix
  suffices extract z a = x by simpa only [this] using And.intro hx (And.intro flow (And.intro px eq))
  funext j
  rcases (h.feasible.nonneg j).eq_or_lt with g|g
  · simp [extract,sub j g.symm,← g]
  obtain ⟨y,_,hy,_,jy,eq'⟩ := marked h g
  have xy := unique hx hy h.scale eq eq' px (mass_pos hy jy)
  simp [extract,neg,g,xy,jy]

theorem unit_bound (h : bits x) : restricts m x := by
  intro i
  have := i.isLt
  rcases h i with u|u <;> simp [u]
  omega

theorem restore (h : restricts m x) (k : restricts m y)
    (le : tilt m w ⬝ᵥ x ≤ tilt m w ⬝ᵥ y) : w ⬝ᵥ x ≤ w ⬝ᵥ y :=
  le_of_not_gt fun gt ↦ le.not_gt ((gridDigits m w).2 y x k h gt)

theorem average [Fintype V] (h : Density D (tilt m w) z p a) (hx : bits x)
    (eq : p * (tilt m w ⬝ᵥ x) = a * gain x)
    (hy : bits y) (flow : flux D y = 0) :
    gain y * (w ⬝ᵥ x) ≤ gain x * (w ⬝ᵥ y) := by
  have hi := mul_le_mul_of_nonneg_left (h.compare y hy flow) (mass_bound hx).1
  rw [← smul_eq_mul,← smul_eq_mul,← dotProduct_smul,← dotProduct_smul]
  apply restore (scaled_bits hy hx) (scaled_bits hx hy)
  rw [dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul]
  apply le_of_mul_le_mul_left _ h.scale
  rw [mul_left_comm p,eq,mul_left_comm p]
  simpa only [mul_assoc,mul_left_comm,mul_comm] using hi

theorem improving [Fintype V] (h : Density D (tilt m w) z p a) :
    bits (extract z a) ∧ flux D (extract z a) = 0 ∧ w ⬝ᵥ extract z a ≤ 0 ∧
      ∀ y, bits y → flux D y = 0 → (m:ℤ) * (w ⬝ᵥ extract z a) ≤ w ⬝ᵥ y := by
  have zero : restricts m (0 : Fin m → ℤ) := by intro i; simp
  rcases h.sign.eq_or_lt with ha|ha
  · have eq : extract z a = 0 := by funext; simp [extract,ha]
    rw [eq,dotProduct_zero,mul_zero]
    refine ⟨fun _ ↦ .inl rfl,by simp [flux],le_rfl,?_⟩
    intro y hy flow
    rw [← dotProduct_zero w]
    refine restore zero (unit_bound hy) ?_
    rw [dotProduct_zero]
    apply le_of_mul_le_mul_left _ h.scale
    rw [mul_zero]
    simpa [ha] using h.compare y hy flow
  obtain ⟨b,f,pos,eq⟩ := choose h ha
  have nonpos : w ⬝ᵥ extract z a ≤ 0 := by
    rw [← dotProduct_zero w]
    refine restore (unit_bound b) zero ?_
    apply le_of_mul_le_mul_left _ h.scale
    rw [eq,dotProduct_zero,mul_zero]
    exact mul_nonpos_of_nonpos_of_nonneg ha.le pos.le
  refine ⟨b,f,nonpos,?_⟩
  intro y hy flow
  rcases le_total 0 (w ⬝ᵥ y) with lo|lo
  · exact (mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg _) nonpos).trans lo
  calc
    _ ≤ gain y * (w ⬝ᵥ extract z a) :=
      mul_le_mul_of_nonpos_right (mass_bound hy).2 nonpos
    _ ≤ gain (extract z a) * (w ⬝ᵥ y) := average h b eq hy flow
    _ ≤ _ := by simpa using mul_le_mul_of_nonpos_right (show 1 ≤ gain (extract z a) by omega) lo

end GroupOptimization.GeneralDeltaIP.Flow.Cone.Tariff
