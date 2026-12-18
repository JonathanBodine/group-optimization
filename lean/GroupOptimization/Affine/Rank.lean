import GroupOptimization.Affine.Ternary

/-!
# Recovering an integral rank-one change

Paper II, Proposition 15.4. For any nonzero pivot of an integral matrix
of rank at most one it suffices to try a positive divisor of the pivot.
The test of a guess is a full matrix equality. In particular, no
unbounded gcd computation is needed when differences have bounded entries.
-/

namespace GroupOptimization.Affine

open Matrix Polyhedra Finset

variable {ι κ : Type} {D : Matrix ι κ ℤ}

/-- Vanishing of the two by two minors, with arbitrary indexing. -/
def Cross (D : Matrix ι κ ℤ) : Prop :=
  ∀ i j r c, D i j * D r c = D i c * D r j

theorem Cross.outer (u : ι → ℤ) (v : κ → ℤ) : Cross (vecMulVec u v) := by
  intro i j r c
  simp only [vecMulVec_apply]
  ring

theorem Cross.of_rank [Fintype κ] (h : (D.map (Int.castRingHom ℚ)).rank ≤ 1) :
    Cross D := by
  intro i j r c
  let B := (D.map (Int.castRingHom ℚ)).submatrix ![i,r] ![j,c]
  have hr : B.rank ≤ 1 := (rank_submatrix_le _ _ _).trans h
  have he : B.det = 0 := by
    by_contra hn
    rw [rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).mpr
      (isUnit_iff_ne_zero.mpr hn)), Fintype.card_fin] at hr
    omega
  rw [det_fin_two, sub_eq_zero] at he
  simp [B] at he
  exact_mod_cast he

/-- Candidate integral row from the guessed content of row i. -/
def part (D : Matrix ι κ ℤ) (i : ι) (d : ℕ) (j : κ) : ℤ := D i j / d

/-- Candidate multipliers from the pivot and the guessed content. -/
def factors (D : Matrix ι κ ℤ) (i : ι) (j : κ) (d : ℕ) (x : ι) : ℤ :=
  D x j / part D i d j

/-- Recover the rank-one factorization by a bounded divisor search. -/
theorem Cross.recover [Fintype κ] (h : Cross D) {i : ι} {j : κ} (hp : D i j ≠ 0) :
    ∃ d : ℕ, 0 < d ∧ d ≤ (D i j).natAbs ∧ part D i d j ≠ 0 ∧
      D = vecMulVec (factors D i j d) (part D i d) := by
  obtain ⟨d, v, hd, he, hv⟩ := Circuits.primitiveFactor (w := D i)
    (fun hx ↦ hp (congrFun hx j))
  have hd' : (d : ℤ) ≠ 0 := by exact_mod_cast hd.ne'
  have hle : d ≤ (D i j).natAbs := by
    simpa using Int.natAbs_le_of_dvd_ne_zero (show (d : ℤ) ∣ D i j from ⟨_, he j⟩) hp
  have hj : v j ≠ 0 := fun hz ↦ hp ((he j).trans (by rw [hz, mul_zero]))
  have hs : part D i d = v := funext fun y ↦ by
    rw [part, he y, Int.mul_ediv_cancel_left _ hd']
  refine ⟨d, hd, hle, hs.symm ▸ hj, ?_⟩
  ext x y
  have hh (k : κ) : D x j * v k = D x k * v j := by
    have ht := h x j i k
    rw [he k, he j, mul_left_comm, mul_left_comm (D x k)] at ht
    exact mul_left_cancel₀ hd' ht
  have dvd : (v j).natAbs ∣ univ.gcd (fun k ↦ (D x j).natAbs * (v k).natAbs) := by
    refine dvd_gcd fun k _ ↦ ?_
    rw [← Int.natAbs_mul, Int.natAbs_dvd_natAbs, hh k]
    exact dvd_mul_left _ _
  have hu : v j ∣ D x j := by
    simpa only [Finset.gcd_mul_left, hv, mul_one, normalize_eq, Int.natAbs_dvd_natAbs] using dvd
  rw [vecMulVec_apply, factors, hs]
  apply mul_right_cancel₀ hj
  rw [← hh y, mul_right_comm, Int.ediv_mul_cancel hu]

theorem Cross.integral [Fintype κ] (h : Cross D) :
    ∃ (u : ι → ℤ) (v : κ → ℤ), D = vecMulVec u v := by
  by_cases hz : ∀ i j, D i j = 0
  · refine ⟨0, 0, ?_⟩
    ext i j
    simp [hz]
  push Not at hz
  obtain ⟨i, j, hne⟩ := hz
  obtain ⟨d, _, _, _, he⟩ := h.recover hne
  exact ⟨_, _, he⟩

theorem Cross.rank [Fintype κ] (h : Cross D) :
    (D.map (Int.castRingHom ℚ)).rank ≤ 1 := by
  obtain ⟨u,v,rfl⟩ := h.integral
  have he : (vecMulVec u v).map (Int.castRingHom ℚ) =
      vecMulVec (fun i ↦ (u i : ℚ)) (fun j ↦ (v j : ℚ)) := by
    ext i j
    simp [vecMulVec]
  rw [he]
  exact rank_vecMulVec_le _ _

theorem Cross.sub (h : Cross D) {α β : Type} (f : α → ι) (g : β → κ) :
    Cross (D.submatrix f g) := fun _ _ _ _ ↦ h _ _ _ _

theorem Cross.det [Fintype κ] {k : ℕ} (h : Cross D) (T : Matrix ι κ ℤ)
    (f : Fin k → ι) (g : Fin k → κ) (a : ℤ) :
    ((T + a • D).submatrix f g).det =
      (T.submatrix f g).det + a * slope (T.submatrix f g) (D.submatrix f g) := by
  obtain ⟨u,v,rfl⟩ := h.integral
  rw [sub_outer, det_outer]
  rfl

end GroupOptimization.Affine
