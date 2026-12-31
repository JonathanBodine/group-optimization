import GeneralDeltaChallenges.CylinderGraph
import GeneralDeltaIP.InteriorStars.Basic
import GeneralDeltaIP.ReadoutMinor.Results

/-! # Identifications and grounding the apex of a graph test -/

namespace GroupOptimization.GeneralDeltaIP.Cylinder

open Relations PairRepair Exterior LinkedTest Grid Interior Readout

theorem identify : Identify := by
  intro E M N I V _ _ T a b u v k small
  have mem (z : Bits E) (x : Bits V) :
      Sum.elim z (x ∘ u) ∈ restrictTo v T ↔ Sum.elim z (x ∘ (u ∘ v)) ∈ T := by
    have eq : boundaryMap E (Replication.read (ZMod 2) v) (Sum.elim z (x ∘ u)) =
        Sum.elim z (x ∘ (u ∘ v)) := by
      funext i
      cases i <;> rfl
    rw [restrictTo,Submodule.mem_comap,eq]
  refine inheritFlags _ _ ?_ k small
  refine ⟨∅,id,?_,?_⟩
  · rintro ⟨⟨z,x⟩,good⟩ _
    exact ⟨⟨(z,x),(mem z x).mpr good⟩,rfl⟩
  · rintro ⟨⟨z,x⟩,good⟩
    exact ⟨⟨(z,x),(mem z x).mp good⟩,fun _ h ↦ h.elim,rfl⟩

private theorem fanCuts {n : ℕ} (x : Bits (Option (Vertex n))) :
    Clique.cuts src dst x = spokeGrid (fun v ↦ x none + x (some v)) := by
  funext e
  rcases e with i | e
  · rfl
  · change x (some (left e)) + x (some (right e)) =
      difference n (fun v ↦ x none + x (some v)) e
    rw [Interior.value,add_add_add_comm (x none),CharTwo.add_self_eq_zero,zero_add]

theorem fanTest : FanTest := by
  intro E M _ n k T j trans small
  refine inheritFlags _ _ ?_ k small
  refine ⟨∅,id,?_,?_⟩
  · rintro ⟨⟨z,x⟩,good⟩ _
    let y : Bits (Vertex n) := fun v ↦ x none + x (some v)
    have mem : Sum.elim z (axle j y) ∈ T := by
      have eq : Sum.elim z (axle j y) =
          x none • Sum.elim (0 : Bits E) (1 : Bits M) + Sum.elim z (x ∘ (post ∘ j)) := by
        funext i
        rcases i with e | m
        · simp
        · cases h : j m <;> simp [axle,zeroAtApex,post,h,y,CharTwo.add_self_eq_zero]
      rw [eq]
      exact T.add_mem (T.smul_mem _ trans) good
    refine ⟨⟨(z,y),mem⟩,?_⟩
    exact congrArg (Sum.elim z) (fanCuts x)
  · rintro ⟨⟨z,y⟩,good⟩
    let x : Bits (Option (Vertex n)) := fun v ↦ v.elim 0 y
    have marks : x ∘ (post ∘ j) = axle j y := by
      funext m
      cases h : j m <;> simp [x,post,axle,zeroAtApex,h]
    have mem : Sum.elim z (x ∘ (post ∘ j)) ∈ T := marks.symm ▸ good
    have eq : Clique.cuts src dst x = spokeGrid y := by
      rw [fanCuts]
      simp [x]
    exact ⟨⟨(z,x),mem⟩,fun _ h ↦ h.elim,congrArg (Sum.elim z) eq⟩

theorem flatTest : FlatTest := by
  intro E _ m k T small
  have eq : Clique.cuts (left (n := m+1)) right = difference (m+1) := by
    apply LinearMap.ext
    intro x
    funext e
    exact (Interior.value x e).symm
  unfold graphTest at small
  rw [eq] at small
  exact small

end GroupOptimization.GeneralDeltaIP.Cylinder
