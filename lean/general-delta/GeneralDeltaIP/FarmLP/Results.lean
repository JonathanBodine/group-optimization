import GeneralDeltaIP.FarmLP.Encode
import GeneralDeltaIP.FarmLP.Transfer
import GeneralDeltaIP.BitPrograms.Results

/-! # Exact optimization of an unlabelled trial box -/

namespace GroupOptimization.GeneralDeltaIP.Terrain.Sorted

theorem farmLP : FarmLP := by
  intro Ω src n s F lo hi w m seed a b c d e ok pos sep
  rw [bitData_iff] at seed a b c d e
  let P := fun i ↦ (F i).trial (lo i) (hi i) (w i) (m i)
  have arg := Farm.encodeLP (F := F) (lo := lo) (hi := hi) (w := w) (m := m) seed a b c d e
  obtain ⟨tag,p,x,spec,code⟩ := flagLP (P := P) seed arg
    (fun i ↦ Band.small _ _ _ ((F i).small (ok i))) (fun i ↦ Band.noRay _ _ _)
  have y := Farm.takeHeight (F := F) (z := fun i j ↦ 2 * x i j / (p i : ℤ)) seed a code.snd
  refine ⟨tag,_,bitData_iff.mpr (code.fst.pair y),fun i ↦ ?_⟩
  obtain ⟨pp,iff,reply⟩ := spec i
  have opt := fun h ↦ (F i).decode_lp (lo i) (hi i) (w i) (m i) (F i).rows (F i).cols
    (ok i) (pos i) (sep i) pp (reply h)
  exact ⟨⟨fun h ↦ ⟨_,(opt h).1⟩,fun h ↦ iff.mpr
    ((F i).feasible_lp (lo i) (hi i) (w i) (m i) (F i).rows (F i).cols (ok i) h)⟩,opt⟩

end GroupOptimization.GeneralDeltaIP.Terrain.Sorted
