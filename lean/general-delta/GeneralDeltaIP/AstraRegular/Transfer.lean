import GeneralDeltaIP.AstraRegular.Corrections
import GeneralDeltaIP.GridRead.Results

/-! # Linear injections preserving the linking pairing -/

set_option autoImplicit false
namespace GroupOptimization.GeneralDeltaIP.Astra.Regular.Link

open Matrix Binary Function Grid

theorem transfer : Transfer := by
  intro p r _ E F _ _ A U V h minor
  obtain ⟨C,f,inj,off,rfl⟩ := (Grid.readMinor _ _).mp minor
  have restricted : Restriction A C f (pinRead U C f) := by
    intro y
    rw [mem_pinRead,← h.2]
    constructor
    · rintro ⟨z,hz,zero,rfl⟩
      obtain ⟨t,rfl⟩ := mem_rowSpace_iff.mp hz
      exact ⟨t,zero,rfl⟩
    rintro ⟨t,zero,rfl⟩
    exact ⟨_,cocycle_mem _ _,zero,rfl⟩
  obtain ⟨H,ch,diag⟩ := restricted.exists_cycleMap off
  obtain ⟨s,P,hl,pin⟩ := ch.exists_parameters restricted
  let X := (H.map (Int.castRingHom (ZMod p))).mulVecLin
  let T := (P.map (Int.castRingHom (ZMod p)))ᵀ.mulVecLin
  have applyT (t) : T t = t ᵥ* P.map (Int.castRingHom (ZMod p)) := by
    unfold T
    rw [mulVecLin_apply,mulVec_transpose]
  have recover (x) (i : F) : X x (f i) = x i := by
    change ∑ j, (H.map (Int.castRingHom (ZMod p))) (f i) j * x j = _
    rw [Finset.sum_eq_single i]
    · simp [diag]
    · intro j _ ne
      simp [ch.support _ (off i) j (inj.ne ne)]
    simp
  have read (t) : cocycle A (T t) ∘ f = cocycle (P * A * H) t := by
    rw [applyT]
    symm
    rw [cocycle, Matrix.map_mul, Matrix.map_mul, ← vecMul_vecMul, ← vecMul_vecMul]
    exact ch.read _ (pin t)
  have ci : Injective (cocycle A ∘ T) := by
    intro t u eq
    apply hl.cocycle_injective
    rw [← read,← read]
    exact congrArg (fun z ↦ z ∘ f) eq
  refine ⟨s,_,X,T,hl,fun x y eq ↦ ?_,Injective.of_comp ci,ci,?_⟩
  · exact funext fun i ↦ (recover x i).symm.trans ((congrFun eq (f i)).trans (recover y i))
  intro x hx
  refine ⟨?_,?_⟩
  · rw [← h.2]
    exact ch.cycle _ hx
  intro t hd
  rw [applyT]
  exact ch.transfer hl hx (pin t) hd

end GroupOptimization.GeneralDeltaIP.Astra.Regular.Link
