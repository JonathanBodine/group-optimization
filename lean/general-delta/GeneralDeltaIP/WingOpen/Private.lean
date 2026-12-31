import GeneralDeltaChallenges.WingPorts
import GeneralDeltaIP.BlockGood.Splice

/-! # Clearing private slots after modifying the ambient space

The projection containment supplies a word of the original space with
the same local readings. The opposite containment of sections lets us
apply an original private correction in the modified space.
-/

namespace GroupOptimization.GeneralDeltaIP.Wing.OpenPorts

open Binary Block Function

variable {ι : Type} {B W : Submodule (ZMod 2) (ι → ZMod 2)}
    {D I K : Set ι} {g : Ports ι}

theorem lift (bw : Between B W D) {x : ι → ZMod 2} (hx : x ∈ W) :
    ∃ a ∈ B, ∀ i ∈ D, a i = x i := by
  obtain ⟨a,ha,agree⟩ := mem_project.mp (bw.1 (mem_project.mpr ⟨x,hx,rfl⟩))
  exact ⟨a,ha,fun i hi ↦ congrFun agree ⟨i,hi⟩⟩

private theorem transfer (bw : Between B W D) {z : ι → ZMod 2}
    (hz : z ∈ B) (sub : support z ⊆ D) :
    z ∈ W ∧ restrictCoords (ZMod 2) D z ∈ sectionSpace B D := by
  have out (i : ι) (hi : i ∉ D) : z i = 0 := by_contra fun hn ↦ hi (sub hn)
  have sec : restrictCoords (ZMod 2) D z ∈ sectionSpace B D :=
    mem_sectionSpace.mpr ⟨z,hz,funext fun i ↦ out i i.property,rfl⟩
  obtain ⟨w,hw,zero,eq⟩ := mem_sectionSpace.mp (bw.2 sec)
  have same : w = z := by
    funext i
    by_cases hi : i ∈ D
    · exact congrFun eq ⟨i,hi⟩
    exact (congrFun zero ⟨i,hi⟩).trans (out i hi).symm
  exact ⟨same ▸ hw,sec⟩

theorem prepare (hp : Private B D I) (bw : Between B W D) (good : GoodPorts B D g)
    (dis : Disjoint D K) {x : ι → ZMod 2} (hx : x ∈ center W K) :
    ∃ y ∈ center W (K ∪ (D ∩ I)), (∀ i ∉ D, y i = x i) ∧ ∀ j, g j y = g j x := by
  obtain ⟨z,⟨hz,sub,agree⟩,_⟩ := hp x
  obtain ⟨hw,sec⟩ := transfer bw hz sub
  have out (i : ι) (hi : i ∉ D) : z i = 0 := by_contra fun hn ↦ hi (sub hn)
  refine ⟨x - z,⟨W.sub_mem hx.1 hw,LinearMap.mem_ker.mpr ?_⟩,?_,?_⟩
  · funext i
    change x i - z i = 0
    apply sub_eq_zero.mpr
    rcases i.property with hi | hi
    · exact (congrFun (LinearMap.mem_ker.mp hx.2) ⟨i,hi⟩).trans
        (out i (fun hd ↦ Set.disjoint_left.mp dis hd hi)).symm
    exact (agree i hi).symm
  · exact fun i hi ↦ by simp [out i hi]
  intro j
  rw [map_sub,(good.1.kernel _ hz).mpr sec j,sub_zero]

theorem difference (bw : Between B W D) (good : GoodPorts B D g)
    {a y : ι → ZMod 2} (ha : a ∈ B) (hy : y ∈ W) (eq : ∀ j, g j a = g j y) :
    restrictCoords (ZMod 2) D (a - y) ∈ sectionSpace W D := by
  obtain ⟨b,hb,agree⟩ := lift bw hy
  have same : restrictCoords (ZMod 2) D y = restrictCoords (ZMod 2) D b :=
    funext fun i ↦ (agree i i.property).symm
  rw [map_sub,same,← map_sub]
  apply bw.2
  apply (good.1.kernel _ (B.sub_mem ha hb)).mp
  intro j
  rw [map_sub,eq j,good.2.1 b y agree j,sub_eq_zero]

end GroupOptimization.GeneralDeltaIP.Wing.OpenPorts
