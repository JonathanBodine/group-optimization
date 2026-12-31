import GeneralDeltaChallenges.WallRegionFactor
import GeneralDeltaIP.PatchworkTable.Results
import GeneralDeltaIP.TableRecovery.Results
import GeneralDeltaIP.DeviceWords.Basic

/-! # Detecting a shore on a connected physical summand -/

namespace GroupOptimization.GeneralDeltaIP.WallRegion

open Binary Relations PotentialTable TableRegion Block
open scoped Classical

variable {F V : Type} [Fintype F] [Fintype V]

private theorem detect {A : Space F} {x : Bits F} (bad : x ∉ A) :
    ∃ w ∈ dual A, x ⬝ᵥ w = 1 := by
  have h : x ∉ dual (dual A) := by rwa [dual_dual]
  rw [mem_dual] at h
  push Not at h
  obtain ⟨w,hw,nz⟩ := h
  exact ⟨w,hw,(dotProduct_comm x w).trans
    ((by decide : ∀ a : ZMod 2, a ≠ 0 → a = 1) _ nz)⟩

theorem factor : Factor := by
  intro F V _ _ T q S e v faith parts conn he hit
  let A := fiber q (q e)
  by_cases whole : A ⊆ S
  · obtain ⟨z,hz,localZ,nz⟩ := hit
    have full : Pi.single v 1 ∈ (dual T).map (marks F V) := by
      rw [(faithful_iff_full T).mp faith]
      exact Submodule.mem_top
    obtain ⟨x,hx,val⟩ := full
    refine ⟨z,hz,localZ,x,hx,?_,?_⟩
    · intro w ne
      exact (congrFun val w).trans (Pi.single_eq_of_ne ne _)
    have mask : S.indicator (phys F V z) = phys F V z := by
      funext i
      by_cases hi : i ∈ S
      · exact Set.indicator_of_mem hi _
      exact (Set.indicator_of_notMem hi _).trans (localZ i (fun h ↦ hi (whole h))).symm
    have duality : Sum.elim (phys F V x) (marks F V x) ∈ dual T := by
      rwa [show Sum.elim (phys F V x) (marks F V x) = x by ext (i|i) <;> rfl]
    rw [Device.Words.dot,mask,elim_dual.mp duality z hz,val,dotProduct_single,mul_one]
    exact (by decide : ∀ a : ZMod 2, a ≠ 0 → a = 1) _ nz
  have split : ¬ Clique.ClosedOn (T.map (phys F V)) (A ∩ S) := by
    intro closed
    have eq := (conn e).2.2 _ Set.inter_subset_left ⟨e,rfl,he⟩ closed
    exact whole (eq.symm.subset.trans Set.inter_subset_right)
  unfold Clique.ClosedOn at split
  push Not at split
  obtain ⟨_,⟨u,hu,rfl⟩,bad⟩ := split
  obtain ⟨z,hz,eq⟩ := parts (q e) u hu
  change phys F V z = A.indicator (phys F V u) at eq
  have localZ : Local q (q e) z :=
    fun i ne ↦ (congrFun eq i).trans (Set.indicator_of_notMem (show i ∉ A from ne) _)
  have mask : S.indicator (phys F V z) = (A ∩ S).indicator (phys F V u) := by
    rw [eq]
    funext i
    by_cases hi : i ∈ S <;> simp [Set.indicator,hi]
  obtain ⟨w,hw,test⟩ := detect bad
  have mem : Sum.elim w (0 : Bits V) ∈ dual T := by
    apply elim_dual.mpr
    intro y hy
    rw [dotProduct_zero]
    exact mem_dual.mp hw _ ⟨y,hy,rfl⟩
  refine ⟨z,hz,localZ,_,mem,fun _ _ ↦ rfl,?_⟩
  rw [Device.Words.dot,mask]
  exact test

theorem isolate : Isolate := by
  intro F V _ _ T q h v x faith parts hx off
  let w : Bits F := fun i ↦ if q i = h ∨ meets T q (q i) v then x (.inl i) else 0
  refine ⟨Sum.elim w (marks F V x),Patchwork.paste T q faith parts w _ ?_,?_,?_⟩
  · intro j
    by_cases use : j = h ∨ meets T q j v
    · exact ⟨x,hx,fun i hi ↦ by simp [w,hi,use],fun _ _ ↦ rfl⟩
    refine ⟨0,(dual T).zero_mem,fun i hi ↦ by simp [w,hi,use],?_⟩
    intro a hit
    exact (off a (fun eq ↦ use (.inr (eq ▸ hit)))).symm
  · intro i hi
    change w i = _
    simp [w,hi]
  intro i ne miss
  change w i = _
  simp [w,ne,miss]

end GroupOptimization.GeneralDeltaIP.WallRegion
