import GeneralDeltaChallenges.WallRegionSupports
import GeneralDeltaIP.WallRegionBand.Results
import GeneralDeltaIP.WallRegionCentral.Results
import GeneralDeltaIP.WallRegionJoins.Results

/-! # Connected mark supports on disks and square annuli -/

namespace GroupOptimization.GeneralDeltaIP.WallRegion

open Binary Block Tracks
open scoped Classical

theorem markedDisk : MarkedDisk := by
  intro a m t P M _ L z s f c b w d model mid broad size room
  unfold base at size
  have deep := (clearance a m t P c mid).1 c (by simp [far,within,close])
  have core := (disk a m t P L c d (z ⁻¹' P.blocks z (ball c (80*d)))
    (show start a m ≤ d by omega) (deep.mono (by omega)) model.polarity
    (fun e he ↦ ⟨e,he,rfl⟩)).1
  obtain ⟨X,inner,outer,joined⟩ := components L z s f model.clean model.shows _ _
    (coherent L z _ _ core)
  obtain ⟨free,bounds⟩ := central a m t P L z s f model c mid (80*d) (by omega) _ Set.Subset.rfl
  have safe := outer.trans free
  refine ⟨X,⟨inner,outer⟩,safe,?_,joined,?_⟩
  · intro v hv
    have near : far (80*d + reach a m) c v := bounds (sites_mono (Set.preimage_mono outer) hv)
    change far (81*d) c v
    unfold far within close at near ⊢
    omega
  let k := start a m + Brick.height (b + 3*w + 1)
  have fits : 80*k ≤ d := by unfold k; omega
  have sub : P.touches (ball c (80*k)) ⊆ z ⁻¹' X := by
    rintro e ⟨v,hv,near⟩
    apply inner
    refine ⟨e,⟨v,hv,?_⟩,rfl⟩
    simp only [ball,Set.mem_ofPred_eq,far,within,close] at near ⊢
    omega
  have lower := (disk a m t P L c k _ (show start a m ≤ k from Nat.le_add_right _ _)
    (deep.mono (by omega)) model.polarity sub).2 (b+3*w+1) (by omega) (by unfold k; omega)
  have upper := broad X safe
  omega

theorem markedBand : MarkedBand := by
  intro a m t P M _ L z s f c u model mid size room
  have clear := (clearance a m t P c mid).1
  have deep := clear c (by simp [far,within,close])
  let A := ring c u (128*u)
  have core := band a m t P L c u (z ⁻¹' P.blocks z A) (by omega)
    (deep.mono (by omega)) model.polarity (fun e he ↦ ⟨e,he,rfl⟩)
  obtain ⟨X,inner,outer,joined⟩ := components L z s f model.clean model.shows _ _
    (coherent L z _ _ core)
  have free := (central a m t P L z s f model c mid (128*u) (by omega) A
    (fun _ h ↦ h.1)).1
  refine ⟨X,⟨inner,outer⟩,outer.trans free,?_,joined⟩
  rw [sites]
  intro v hv
  obtain ⟨e,he,loc⟩ := Set.mem_iUnion₂.mp hv
  obtain ⟨i,⟨w,hw,mem⟩,eq⟩ := outer (show z e ∈ X from he)
  have near := mem.1
  have away := mem.2
  have inside := clear w (by unfold far within close at near ⊢; omega)
  have dist := diameter a m t P L z s f model (z e) w
    (loc_le_sites (show i ∈ fiber z (z e) from eq) hw) (inside.mono (by omega))
    v (loc_le_sites (show e ∈ fiber z (z e) from rfl) loc)
  simp only [ring,Set.mem_ofPred_eq,far,within,close] at near away dist ⊢
  omega

end GroupOptimization.GeneralDeltaIP.WallRegion
