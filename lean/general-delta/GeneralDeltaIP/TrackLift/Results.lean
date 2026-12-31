import GeneralDeltaChallenges.TrackPull

/-! # Pulling connected sets and meshes through a graph contraction -/

namespace GroupOptimization.GeneralDeltaIP.Tracks

open BoxGrid Relations

theorem liftParts : LiftParts := by
  rintro V E W I a z l r p ⟨onto,cells,edges⟩
  have crossing (i : I) : ∃ e, (p (a e) = l i ∧ p (z e) = r i) ∨
      (p (a e) = r i ∧ p (z e) = l i) := edges i
  constructor
  · intro S tied x along u hu v hv
    choose rep back using onto
    let y : Bits W := x ∘ rep
    have value (s : W) (hs : s ∈ S) (b : V) (eq : p b = s) : x b = y s := by
      refine cells s x ?_ b eq _ (back s)
      intro e ha hz
      exact along e ((show p (a e) = s from ha).symm ▸ hs : p (a e) ∈ S)
        ((show p (z e) = s from hz).symm ▸ hs : p (z e) ∈ S)
    rw [value _ hu u rfl,value _ hv v rfl]
    refine tied y ?_ _ hu _ hv
    intro i hl hr
    obtain ⟨e,⟨h,k⟩|⟨h,k⟩⟩ := crossing i
    · rw [← value _ hl _ h,← value _ hr _ k]
      exact along e (show p (a e) ∈ S by rwa [h]) (show p (z e) ∈ S by rwa [k])
    rw [← value _ hr _ h,← value _ hl _ k]
    exact (along e (show p (a e) ∈ S by rwa [h]) (show p (z e) ∈ S by rwa [k])).symm
  rintro S T ⟨i,h⟩
  obtain ⟨e,⟨u,v⟩|⟨u,v⟩⟩ := crossing i
  · exact ⟨e,by simp only [Set.mem_preimage,u,v]; exact h⟩
  refine ⟨e,?_⟩
  simp only [Set.mem_preimage,u,v]
  exact h.elim (fun a ↦ .inr a.symm) (fun b ↦ .inl b.symm)

theorem liftMesh : LiftMesh := by
  intro V E W I a z l r p m n X Y collapse mesh
  obtain ⟨tied,bridge⟩ := liftParts a z l r p collapse
  refine ⟨fun v ↦ mesh.bound (p v),?_,fun i hi j hj ↦ tied _ (mesh.tied i hi j hj),
    fun i hi j hj ↦ bridge _ _ (mesh.across i hi j hj),
    fun i hi j hj ↦ bridge _ _ (mesh.along i hi j hj)⟩
  intro i hi j hj
  obtain ⟨w,hw⟩ := mesh.full i hi j hj
  obtain ⟨v,rfl⟩ := collapse.1 w
  exact ⟨v,hw⟩

end GroupOptimization.GeneralDeltaIP.Tracks
