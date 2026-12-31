import GeneralDeltaChallenges.OrientedRun
import GeneralDeltaIP.OrientedActive.Results
import GeneralDeltaIP.OrientedView.Results

/-! # Detecting an active cut and transporting its orientation -/

namespace GroupOptimization.GeneralDeltaIP.Oriented

open Filter Roles Sample

variable {X : Type} {h k : ℕ} {A : Study X h k}

private theorem three (G : Series X) (b : Bool) {p : X × X → Prop}
    (good : ∀ᶠ z in view G b, p z) : ∃ x y z, p (x,y) ∧ p (y,z) := by
  obtain ⟨f,all⟩ := realize G b good 3
  exact ⟨f 0,f 1,f 2,all 0 1 (by decide),all 1 2 (by decide)⟩

theorem enabledOf (mt : MatchTracks) : Enabled := by
  intro X h k A i c b d br
  by_contra bad
  have off := bothView A.G b (Ultrafilter.eventually_not.mpr bad)
  obtain ⟨x,y,z,⟨⟨world,xy,_⟩,first,_,absent⟩,⟨⟨_,yz,_⟩,last,_⟩⟩ :=
    three A.G b ((mt i b).and (br.and off))
  have low := (first false).1
  have high := (last false).2
  dsimp only at world xy yz low high absent
  rw [world] at xy low
  rw [← xy] at high absent
  exact absent (activeAt _ d _ _ _ false false (xy.trans yz) low high)

-- In a three-term sample both outer cuts are active in the middle world,
-- with the middle position strictly between them.
private def compares (i c : Role A) (d : Bool) (x y : X) :=
  let F := A.world x
  let a := track F (i.idx x)
  A.world x = A.world y ∧ a = track F (i.idx y) ∧
    active F a (c.idx x) ∧ active F a (c.idx y) ∧
    pos F d (i.idx x) false < cut F d a (c.idx y) ∧
    cut F d a (c.idx x) < pos F d (i.idx y) false

private theorem tests (mt : MatchTracks) (en : Enabled) {i c : Role A} {b d : Bool}
    (br : brace i c b d) : ∀ᶠ z : X × X in view A.G b, compares i c d z.1 z.2 := by
  filter_upwards [mt i b, bothView A.G b (en i c b d br), br] with z eq hit test
  refine ⟨eq.1,eq.2.1,hit.1,?_,test false⟩
  rw [eq.2.1, eq.1]
  exact hit.2

private theorem straddle {i c : Role A} {d : Bool} {x y z : X}
    (first : compares i c d x y) (last : compares i c d y z) :
    let F := A.world y
    let a := track F (i.idx y)
    active F a (c.idx x) ∧ active F a (c.idx z) ∧ cut F d a (c.idx x) < cut F d a (c.idx z) := by
  obtain ⟨world, same, left, _, _, low⟩ := first
  rw [same, world] at left low
  exact ⟨left,last.2.2.2.1,low.trans last.2.2.2.2.1⟩

theorem transferOf (mt : MatchTracks) (en : Enabled) : Transfer := by
  intro X h k A i j c b d e f brI brJ follow
  obtain ⟨x,y,z,⟨xyI,xyJ,_,mid⟩,⟨yzI,yzJ,_⟩⟩ :=
    three A.G b ((tests mt en brI).and ((tests mt en brJ).and (bothView A.G b follow)))
  obtain ⟨ix,iz,inc⟩ := straddle xyI yzI
  obtain ⟨jx,jz,strict⟩ := straddle xyJ yzJ
  have weak := mid _ _ ix iz jx jz inc
  dsimp only at weak strict
  cases f <;> cases e <;> simp [cut,sign] at strict weak ⊢ <;> omega

end GroupOptimization.GeneralDeltaIP.Oriented
