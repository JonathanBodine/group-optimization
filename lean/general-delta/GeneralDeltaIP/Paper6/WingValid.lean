import GeneralDeltaIP.Paper6.WingChart

/-! # Reading the explicit matrices and ordered sites back as valid charts -/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local.Wing

open Matrix Function Polyhedra Binary PortMap PortMinor PortSign Charts
open GroupSFM GroupSFM.Machine GroupConstrainedIP
open PathTest (points)
open scoped Classical

variable {n p v : ℕ} {T : Mat ℤ p n} {a b : Fin n → ℤ} {I : Fin p → Fin n}
  {u w : Fin 3 → Fin (v+1)}

variable {z : Fin 3 → Fin (v+1)}

theorem issue_none (u z : Fin 3 → Fin (v+1))
    (hi : IsUnit (T.submatrix id I).det)
    (conn : linked (dual (Cap.rowSpace T))) (tu : T.IsTotallyUnimodular)
    (full : LinearIndependent ℚ (rat T).row) :
    ∃ U : Wing v n, U.data = output T I 0 0 u z ∧ exactAt T 0 0 u z U := by
  obtain ⟨k,e,eq⟩ := complete hi
  refine ⟨⟨p,k,0,normT T I,0,e,![u 0]⟩,?_,⟨by simp,
    by change Injective ![u 0]; intro i j _; exact Subsingleton.elim i j,⟨?_,rfl,.none (factor_tu tu I hi.ne_zero (mul_norm hi))
    (factor_full full (mul_norm hi)).2,?_⟩⟩,?_⟩
  · simp only [data,output,ite_true,payload]
  · rw [eq,columns hi]
  · rwa [private_space hi]
  · intro x w
    dsimp only [realizes]
    symm
    have zer : rval (0 : Fin n → ℤ) = 0 := by ext; simp [rval]
    simp [zer,private_space hi,rat]

theorem issue_edge (hi : IsUnit (T.submatrix id I).det)
    (conn : linked (dual (Cap.rowSpace T))) (tu : (PortSign.append T a).IsTotallyUnimodular)
    (full : LinearIndependent ℚ (rat (PortSign.append T a)).row)
    (na : a ≠ 0) (ne : u 0 ≠ z 0) :
    ∃ U : Wing v n, U.data = output T I a 0 u z ∧ exactAt T a 0 u z U := by
  obtain ⟨k,e,eq⟩ := complete hi
  obtain ⟨tu',full'⟩ := edge_normal hi tu full
  refine ⟨⟨p,k,1,normT T I,Matrix.of ![wipe T I a],e,![u 0,z 0]⟩,?_,⟨by simp,?_,
    ⟨?_,?_,.one _ tu' full',?_⟩⟩,?_⟩
  · simp only [data,output,ite_eq_right na,ite_true,payload]
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [Ne.symm ne]
  · rw [eq,columns hi]
  · rw [eq]
    ext i j
    fin_cases i
    exact wiped hi a j
  · rwa [private_space hi]
  · intro x w
    dsimp only [realizes]
    symm
    rw [single_read]
    change _ ↔ w - diff u z x 0 • rval (wipe T I a) ∈ Cap.rowSpace (normT T I)
    have zer : rval (0 : Fin n → ℤ) = 0 := by ext; simp [rval]
    simpa only [zer,wipe_zero,smul_zero,add_zero] using
      fixed_values hi a 0 (diff u z x 0) (diff u z x 1) w

theorem issue_pair (hi : IsUnit (T.submatrix id I).det)
    (conn : linked (dual (Cap.rowSpace T))) (tu : (layout T a b).IsTotallyUnimodular)
    (full : LinearIndependent ℚ (rat (twin T a b)).row)
    (na : a ≠ 0) (nb : b ≠ 0) (ab : u 0 ≠ z 0) (bc : u 1 ≠ z 1) (ac : u 0 ≠ z 1)
    (joint : z 0 = u 1) :
    ∃ U : Wing v n, U.data = output T I a b u z ∧ exactAt T a b u z U := by
  obtain ⟨k,e,eq⟩ := complete hi
  obtain ⟨tu',full'⟩ := pair_normal hi tu full
  refine ⟨⟨p,k,2,normT T I,Matrix.of ![wipe T I a,wipe T I b],e,![u 0,z 0,z 1]⟩,?_,⟨by simp,
    three_sites _ _ _ ab (joint.trans_ne bc) ac,⟨?_,?_,.two _ _ tu' full',?_⟩⟩,?_⟩
  · simp only [data,output,ite_eq_right na,ite_eq_right nb,ite_eq_left joint,payload]
  · rw [eq,columns hi]
  · rw [eq]
    ext i j
    fin_cases i
    · exact wiped hi a j
    · exact wiped hi b j
  · rwa [private_space hi]
  · intro x w
    dsimp only [realizes]
    symm
    rw [pair_read]
    change _ ↔ w - (diff u z x 0 • rval (wipe T I a) +
      (x (z 0) - x (z 1)) • rval (wipe T I b)) ∈ _
    rw [joint]
    exact fixed_values hi a b (diff u z x 0) (diff u z x 1) w


theorem issue {m : ℕ} {s t : Fin m → ℚ}
    (given : Given T a b s t) (conn : linked (dual (Cap.rowSpace T)))
    (hi : IsUnit (T.submatrix id I).det) (u w : Fin 3 → Fin (v+1))
    (sum : ∀ x : Fin (v+1) → ℚ, diff u w x 2 = diff u w x 0 + diff u w x 1)
    (onto : ∀ s t : ℚ, (a = 0 → s = 0) → (b = 0 → t = 0) →
      ∃ x, diff u w x 0 = s ∧ diff u w x 1 = t) :
    ∃ U : Wing v n, U.data = output T I a b u w ∧ exactAt T a b u w U := by
  cases given with
  | none tu full => exact issue_none u w hi conn tu full
  | edge a s tu full =>
    obtain ⟨x,hx⟩ := full.mulVec_surjective (1 : Fin (p+1) → ℚ)
    have ne := nonzero_row (a := a) (x := x) (congrFun hx 0)
    obtain ⟨w,hw,_⟩ := onto 1 0 (fun h ↦ (ne h).elim) (fun _ ↦ rfl)
    refine issue_edge hi conn tu full ne ?_
    intro eq
    simp [diff,eq] at hw
  | pair a b s t tu full =>
    obtain ⟨x,hx⟩ := full.mulVec_surjective (1 : Fin (p+2) → ℚ)
    have na := nonzero_row (a := a) (x := x) (congrFun hx 0)
    have nb := nonzero_row (a := b) (x := x) (congrFun hx (Fin.succ 0))
    obtain ⟨ab,bc,joint⟩ := chain sum fun s t ↦
      onto s t (fun h ↦ (na h).elim) (fun h ↦ (nb h).elim)
    rcases joint with ⟨eq,ac⟩ | ⟨eq,ac⟩
    · exact issue_pair hi conn tu full na nb ab bc ac eq
    obtain ⟨tu',full'⟩ := swap_layout tu full
    obtain ⟨U,e,g,h⟩ := issue_pair (u := ![u 1,u 0,u 2]) (z := ![w 1,w 0,w 2])
      hi conn tu' full' nb na bc ab ac eq
    refine ⟨U,e.trans ?_,g,fun x y ↦ ?_⟩
    · simp only [output,ite_eq_right na,ite_eq_right nb,Matrix.cons_val_zero,Matrix.cons_val_one,
        eq,ite_true,ite_eq_right (Ne.symm ac)]
    rw [add_comm]
    exact h x y

end GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local.Wing
