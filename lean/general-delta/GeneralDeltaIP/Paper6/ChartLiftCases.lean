import GeneralDeltaIP.Paper6.ChartLiftRows

/-! # Determining the number and order of active differences -/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Charts

open Matrix Function Polyhedra Binary PortMap PortMinor PortSign
open scoped Classical

variable {n p k d : ℕ} {V : Type} {T : Mat ℤ p n} {a b : Fin n → ℤ} {I : Fin p → Fin n}

variable {u v : Fin 3 → V}

theorem private_rows {m : ℕ} {s t : Fin m → ℚ} (given : Given T a b s t) :
    T.IsTotallyUnimodular ∧ LinearIndependent ℚ (rat T).row := by
  cases given with
  | none tu full => exact ⟨tu, full⟩
  | edge a s tu full =>
    exact ⟨tu.submatrix Fin.succ id, full.comp Fin.succ (Fin.succ_injective _)⟩
  | pair a b s t tu full =>
    exact ⟨tu.submatrix (fun i : Fin p ↦ i.succ.succ) Sum.inl,
      full.comp (fun i : Fin p ↦ i.succ.succ)
        ((Fin.succ_injective _).comp (Fin.succ_injective _))⟩

theorem nonzero_row {x : Fin n → ℚ} (h : rval a ⬝ᵥ x = 1) : a ≠ 0 := by
  intro eq
  simp [eq,rval,dotProduct] at h

theorem replace_none [Nonempty V] (u v : Fin 3 → V)
    (hi : IsUnit (T.submatrix id I).det)
    (conn : linked (dual (Cap.rowSpace T))) (tu : T.IsTotallyUnimodular)
    (full : LinearIndependent ℚ (rat T).row) : Replaces T 0 0 u v := by
  obtain ⟨k,e,eq⟩ := complete hi
  refine ⟨k,0,normT T I,0,e,fun _ ↦ Classical.choice ‹Nonempty V›,by decide,
    by intro i j _; omega,⟨?_,rfl,.none (factor_tu tu I hi.ne_zero (mul_norm hi))
    (factor_full full (mul_norm hi)).2,?_⟩,?_⟩
  · rw [eq,columns hi]
  · rwa [private_space hi]
  · intro x w
    have z : rval (0 : Fin n → ℤ) = 0 := by ext; simp [rval]
    simp [z,private_space hi,rat]

theorem replace_edge (hi : IsUnit (T.submatrix id I).det)
    (conn : linked (dual (Cap.rowSpace T))) (tu : (PortSign.append T a).IsTotallyUnimodular)
    (full : LinearIndependent ℚ (rat (PortSign.append T a)).row)
    (ne : u 0 ≠ v 0) : Replaces T a 0 u v := by
  obtain ⟨k,e,eq⟩ := complete hi
  obtain ⟨tu',full'⟩ := edge_normal hi tu full
  refine ⟨k,1,normT T I,Matrix.of ![wipe T I a],e,![u 0,v 0],by decide,?_,
    ⟨?_,?_,.one _ tu' full',?_⟩,?_⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [Ne.symm ne]
  · rw [eq,columns hi]
  · rw [eq]
    ext i j
    fin_cases i
    exact wiped hi a j
  · rwa [private_space hi]
  · intro x w
    rw [single_read]
    change _ ↔ w - diff u v x 0 • rval (wipe T I a) ∈ Cap.rowSpace (normT T I)
    have z : rval (0 : Fin n → ℤ) = 0 := by ext; simp [rval]
    simpa only [z,wipe_zero,smul_zero,add_zero] using
      fixed_values hi a 0 (diff u v x 0) (diff u v x 1) w

theorem replace_pair (hi : IsUnit (T.submatrix id I).det)
    (conn : linked (dual (Cap.rowSpace T))) (tu : (layout T a b).IsTotallyUnimodular)
    (full : LinearIndependent ℚ (rat (twin T a b)).row)
    (ab : u 0 ≠ v 0) (bc : u 1 ≠ v 1) (ac : u 0 ≠ v 1)
    (joint : v 0 = u 1) : Replaces T a b u v := by
  obtain ⟨k,e,eq⟩ := complete hi
  obtain ⟨tu',full'⟩ := pair_normal hi tu full
  refine ⟨k,2,normT T I,Matrix.of ![wipe T I a,wipe T I b],e,![u 0,v 0,v 1],by decide,
    three_sites _ _ _ ab (joint.trans_ne bc) ac,⟨?_,?_,.two _ _ tu' full',?_⟩,?_⟩
  · rw [eq,columns hi]
  · rw [eq]
    ext i j
    fin_cases i
    · exact wiped hi a j
    · exact wiped hi b j
  · rwa [private_space hi]
  · intro x w
    rw [pair_read]
    change _ ↔ w - (diff u v x 0 • rval (wipe T I a) +
      (x (v 0) - x (v 1)) • rval (wipe T I b)) ∈ _
    rw [joint]
    exact fixed_values hi a b (diff u v x 0) (diff u v x 1) w

theorem reverse_pair (rev : Replaces T b a ![u 1,u 0,u 2] ![v 1,v 0,v 2]) :
    Replaces T a b u v := by
  obtain ⟨k,d,T',A,e,f,r,inj,ready,h⟩ := rev
  refine ⟨k,d,T',A,e,f,r,inj,ready,fun x w ↦ ?_⟩
  rw [add_comm]
  exact h x w

end GroupOptimization.GeneralDeltaIP.Paper.S6.Charts
