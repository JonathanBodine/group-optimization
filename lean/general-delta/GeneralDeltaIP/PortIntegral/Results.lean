import GeneralDeltaChallenges.PortIntegral
import GeneralDeltaIP.PortTriangle.Results

/-! # Integral private blocks with up to two independent readings -/

namespace GroupOptimization.GeneralDeltaIP.PortMinor

open Matrix Binary Schur PortSign

variable {E : Type} {p t : ℕ} {T : Matrix (Fin p) E ℤ} {a b : E → ℤ}

private theorem unit_of_tu (tu : T.IsTotallyUnimodular) : unitFull (rat T) := by
  intro I nz
  have eq : (rat T).submatrix id I = (T.submatrix id I).map fun z ↦ (z : ℚ) := rfl
  obtain ⟨s,hs⟩ := (isTotallyUnimodular_iff_fintype _).mp tu (Fin p) id I
  rw [eq,← Int.cast_det,← hs] at nz ⊢
  cases s <;> norm_num
  norm_num at nz

private theorem tailFull (full : LinearIndependent ℚ (rat (PortSign.append T a)).row) :
    LinearIndependent ℚ (rat T).row :=
  full.comp Fin.succ (Fin.succ_injective _)

variable [Fintype E]

private theorem output (a b : E → ℤ) (u v : Fin t → ℚ) :
    sends (dependencies (rat T)) (inject a b u v) (observe a) (observe b) u v := by
  intro x _
  funext i
  simp only [mulVec,dotProduct,inject,Matrix.of_apply,observe,LinearMap.coe_mk,
    AddHom.coe_mk,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,Finset.sum_add_distrib,
    mul_assoc,← Finset.mul_sum]
  ring

private theorem observation_zero : observe (0 : E → ℤ) = 0 := by
  ext x
  simp [observe,dotProduct]

/-- Full row rank allows either reading to be prescribed while the
private rows vanish. -/
private theorem prescribe (full : LinearIndependent ℚ (rat (twin T a b)).row) (s t : ℚ) :
    ∃ x ∈ dependencies (rat T), observe a x = s ∧ observe b x = t := by
  obtain ⟨x,hx⟩ := full.mulVec_surjective (Fin.cons s (Fin.cons t (0 : Fin p → ℚ)))
  refine ⟨x,?_,congrFun hx 0,congrFun hx (Fin.succ 0)⟩
  exact funext fun i ↦ congrFun hx i.succ.succ

theorem integral : Integral := by
  intro E _ p t T a b u v given conn
  have ker : dual (Cap.rowSpace T) = dependencies (rat T) := Cap.dual_rowSpace T
  rw [ker] at conn
  have zero : channel (dependencies (rat T)) 0 := fun _ _ _ _ ↦ .inl rfl
  cases given with
  | none tu full =>
    refine ⟨full,unit_of_tu tu,conn,?_,.inl ⟨rfl,rfl⟩,output 0 0 0 0⟩
    rw [observation_zero,triangle,sub_zero]
    exact ⟨zero,zero,zero⟩
  | edge a u tu full =>
    have ch := channelTU T a tu
    rw [ker] at ch
    refine ⟨tailFull full,unit_of_tu (tu.submatrix Fin.succ id),conn,?_,?_,output a 0 u 0⟩
    · rw [observation_zero,triangle,sub_zero]
      exact ⟨ch,zero,ch⟩
    obtain ⟨x,hx⟩ := full.mulVec_surjective (Fin.cons 1 (0 : Fin p → ℚ))
    have mem : x ∈ dependencies (rat T) := funext fun i ↦ congrFun hx i.succ
    have eq : observe a x = 1 := congrFun hx 0
    rw [observation_zero]
    exact .inr (.inl ⟨rfl,⟨x,mem,eq.trans_ne one_ne_zero⟩,fun ⟨_,_,ne⟩ ↦ ne rfl⟩)
  | pair a b u v tu full =>
    have tri := readTriangle T a b tu
    rw [ker] at tri
    have privateTU : T.IsTotallyUnimodular :=
      tu.submatrix (fun i : Fin p ↦ i.succ.succ) Sum.inl
    refine ⟨tailFull (tailFull full),unit_of_tu privateTU,conn,tri,.inr (.inr ?_),output a b u v⟩
    obtain ⟨x,hx,xa,xb⟩ := prescribe full 1 0
    obtain ⟨y,hy,_,yb⟩ := prescribe full 0 1
    exact ⟨⟨x,hx,xa.trans_ne one_ne_zero⟩,⟨y,hy,yb.trans_ne one_ne_zero⟩,
      ⟨x,hx,by simp [xa,xb]⟩⟩

end GroupOptimization.GeneralDeltaIP.PortMinor
