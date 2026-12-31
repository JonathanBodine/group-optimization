import GeneralDeltaChallenges.WallRegionAttach
import GeneralDeltaIP.WallRegionLocal.Results
import GeneralDeltaIP.TrackWall.Results

/-! # Every retained part links to the full translated wall -/

namespace GroupOptimization.GeneralDeltaIP.WallRegion

open Tracks Wall PortCut

variable {a m t : ℕ}

theorem panelSize (P : Panel a m t) : P.x + 24*t ≤ 2*P.r ∧ P.y + 12*t ≤ P.r := by
  have point : Point (12*t) (24*t) (12*t) := by
    have size := P.high
    unfold Point
    split_ifs <;> omega
  obtain ⟨v,x,y⟩ := (wallPoints _).2.1 _ _ point
  have valid := (wallPoints _).1 (P.p v)
  rw [P.shift.column,P.shift.level,x,y] at valid
  exact ⟨valid.2.1,valid.2.2.2.1⟩

private theorem distant (P : Panel a m t) (size : 4*(a+m+10) ≤ t) (w : Site P.r) :
    ∃ i j, room P.r i j m ∧ square P.r i j m ⊆ P.interior ∧
      ∀ v ∈ square P.r i j m, ¬ far a v w := by
  obtain ⟨width,height⟩ := panelSize P
  let i := if col w ≤ P.x+12*t then P.x+13*t else P.x+10*t
  refine ⟨i,P.y+5*t,?_,?_,?_⟩
  · unfold room i
    split_ifs <;> omega
  · intro v hv
    simp only [Panel.interior,middleBox,square,Set.mem_ofPred_eq,i] at hv ⊢
    split_ifs at hv <;> omega
  intro v hv near
  simp only [square,Set.mem_ofPred_eq,i] at hv
  unfold far within close at near
  split_ifs at hv <;> omega

theorem allLink : AllLink := by
  intro a m t P size h used
  have sees (g) (hg : g ∈ P.partsUsed) : P.all.sees g :=
    ⟨hg,fun v ne meet ↦ (locality a m t P g hg v ne meet).1⟩
  refine ⟨sees h used,?_⟩
  obtain ⟨w,hw,v,own,hit⟩ := used
  have ne : v ≠ .inl P.o := by
    rintro rfl
    exact P.outside ((show P.o = w from own).symm ▸ hw)
  refine ⟨v,ne,hit,?_⟩
  intro odd
  have mode := P.mode
  unfold Mode at mode
  split at mode
  · exact (Set.disjoint_left.mp mode hw ⟨h,⟨v,own,hit⟩,odd⟩).elim
  obtain ⟨i,j,space,sub,away⟩ := distant P size w
  obtain ⟨u,hu,g,⟨z,uz,live⟩,remote⟩ := mode i j space sub
  have active : g ∈ P.partsUsed := ⟨u,sub hu,z,uz,live⟩
  have nz : z ≠ .inl P.o := by
    rintro rfl
    exact P.outside ((show P.o = u from uz).symm ▸ sub hu)
  refine ⟨g,sees g active,remote,fun meet ↦ away u hu ?_⟩
  exact P.patch g active u w ⟨z,nz,uz,live⟩ ⟨v,ne,own,meet⟩

end GroupOptimization.GeneralDeltaIP.WallRegion
