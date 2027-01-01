import GeneralDeltaChallenges.AstraRegularSharp
import GeneralDeltaIP.AstraRegular.Reduction
import GeneralDeltaIP.DisjointCap.Results

/-! # Repeating the example and forcing equality -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Regular

open Binary Saturation Cap Paper.S3 GroupOptimization.GeneralDeltaIP.Flag Replication

theorem reduction_sum {E I : Type} (L : Submodule ℚ (E → ℚ)) (M : Submodule ℚ (I → ℚ)) :
    modTwo (directSum L M) = directSum (modTwo L) (modTwo M) := by
  ext x
  rw [mem_modTwo,mem_directSum]
  constructor
  · rintro ⟨z,hz,rfl⟩
    obtain ⟨l,r⟩ := mem_directSum.mp hz
    exact ⟨mem_modTwo.mpr ⟨z ∘ Sum.inl,l,rfl⟩,mem_modTwo.mpr ⟨z ∘ Sum.inr,r,rfl⟩⟩
  rintro ⟨hl,hr⟩
  obtain ⟨y,hy,ey⟩ := mem_modTwo.mp hl
  obtain ⟨z,hz,ez⟩ := mem_modTwo.mp hr
  refine ⟨Sum.elim y z,mem_directSum.mpr ⟨hy,hz⟩,?_⟩
  exact funext (Sum.rec (fun i ↦ congrFun ey i) (fun j ↦ congrFun ez j))

theorem repeatSample (t : ℕ) :
    ∃ L : Submodule ℚ (Fin (14*t) → ℚ), rho L ≤ 2^t ∧ 2*t ≤ nonregularity (modTwo L) := by
  induction t with
  | zero => exact ⟨⊥,by simp,by simp⟩
  | succ n ih =>
    obtain ⟨L,cap,layers⟩ := ih
    let e : Fin (14*(n+1)) ≃ Fin (14*n) ⊕ Sample.X :=
      Fintype.equivOfCardEq (by simp [Sample.X,Nat.mul_succ])
    let H := directSum L Sample.L
    refine ⟨copies H e,?_,?_⟩
    · rw [rho_copies e.surjective,pow_succ]
      exact (DisjointCap.upper L Sample.L).trans (Nat.mul_le_mul cap Sample.cap)
    rw [modTwo_copies e.surjective,Nat.mul_succ]
    apply le_trans _ (Device.Reading.relabel _ e.symm)
    rw [copies_leftInverse _ e.apply_symm_apply]
    unfold H
    rw [reduction_sum]
    exact (Nat.add_le_add layers Sample.layers).trans (flag_sum _ _)

theorem sharpLayers : SharpLayers := by
  refine ⟨valuationBounds,fun t ↦ ?_⟩
  obtain ⟨L,cap,layers⟩ := repeatSample t
  obtain ⟨h,k,_⟩ := valuationBounds L
  have log := Nat.log_mono_right (b := 2) cap
  rw [Nat.log_pow (by decide : 1 < 2)] at log
  have eq : Nat.log 2 (rho L) = t := by omega
  refine ⟨L,cap.antisymm ?_,by omega,by omega⟩
  have le := Nat.pow_log_le_self 2 (rho_pos L).ne'
  rwa [eq] at le

theorem sharpDistance : SharpDistance := by
  intro D pos
  obtain ⟨L,cap,_,layers⟩ := sharpLayers.2 (Nat.log 2 D)
  have le : rho L ≤ D := cap.trans_le (Nat.pow_log_le_self _ (by omega))
  have distance : Nat.log 2 D ≤ regularDistance (modTwo L) := by
    have := lowerBound (modTwo L)
    omega
  exact ⟨⟨L,le,distance⟩,fun _ bound ↦ (Int.ofNat_le.mpr distance).trans (bound _ le)⟩

end GroupOptimization.GeneralDeltaIP.Astra.Regular
