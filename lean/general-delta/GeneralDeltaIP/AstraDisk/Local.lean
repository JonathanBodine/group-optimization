import GeneralDeltaChallenges.AstraDiskLocal
import GeneralDeltaIP.AstraDisk.Access

/-! # Polygonal graphs are locally finite fans -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Metric
open scoped Classical

variable {x y z d w : Plane} {S : Set (Plane × Plane)} {A B C D : Set Plane}
    {r t : ℝ} {U V : Set Sphere}

lemma directions_finite (hs : S.Finite) (x : Plane) : (directions (carrier S) x).Finite :=
  Schoenflies.localDirs_finite finite_empty (carrier_cover hs) x

lemma directions_eq (hs : S.Finite) (x : Plane) :
    directions (carrier S) x = pieceDirections S x := by
  obtain ⟨r,hr,good,pts⟩ := Schoenflies.exists_pos_goodRadius finite_empty hs.toFinset.toList x
  have e : directions (carrier S) x = Schoenflies.pieceDirs hs.toFinset.toList x :=
    Subset.antisymm (Schoenflies.localDirs_subset_pieceDirs (carrier_cover hs) hr good pts)
      (Schoenflies.pieceDirs_subset_localDirs (carrier_cover hs) hr good)
  rw [e]
  simp only [pieceDirections,Schoenflies.pieceDirs,Finset.mem_toList,Set.Finite.mem_toFinset,
    Schoenflies.Piece.seg,seg,unitDir,Schoenflies.Plane.dir]

lemma radial.iff (hx : x ∈ A) : radial A x r ↔ Schoenflies.IsLocalRadius A x r := by
  simp only [radial,hx,and_true]
  rfl

lemma radial.center (hr : radial A x r) (hx : x ∈ A) : Schoenflies.IsLocalRadius A x r :=
  (radial.iff hx).mp hr

lemma radial.none (hx : x ∉ A) : directions A x = ∅ :=
  eq_empty_of_forall_notMem fun _ hd ↦ hx (Schoenflies.mem_of_mem_localDirs hd)

lemma radial.empty (hr : radial A x r) (hx : x ∉ A) : closedBall x r ∩ A = ∅ := by
  ext y
  simp only [mem_inter_iff,mem_closedBall,notMem_empty,iff_false]
  rintro ⟨hy,h⟩
  simpa [hx, radial.none hx] using (hr.2 y hy).mp h

lemma radial.fan (hr : radial A x r) : closedBall x r ∩ A =
    ({x} ∩ A) ∪ ⋃ d ∈ directions A x, seg x (x + r • d) := by
  by_cases hx : x ∈ A
  · rw [(hr.center hx).closedBall_inter hx, inter_eq_left.mpr (singleton_subset_iff.mpr hx),
        singleton_union]
    rfl
  simp [hr.empty hx,radial.none hx,hx]

lemma sector.component (hf : (directions A x).Finite) (hr : radial A x r)
    (hx : x ∈ A) (hw : sector A x r B) : B ∈ Schoenflies.localSectors A x r := by
  rcases hw with ⟨h,rfl⟩|⟨d,w,h,rfl⟩
  · rw [Schoenflies.localSectors_eq_of_subsingleton (hr.center hx) hf h]
    exact rfl
  exact Schoenflies.cone_mem_localSectors (hr.center hx) hf ⟨_,h.1,_,h.2.1,h.2.2.1⟩ h

lemma radial.data (hr : radial A x r) (hf : (directions A x).Finite) : sectorData A x r := by
  by_cases hx : x ∈ A
  · have h := hr.center hx
    have sub : {B | sector A x r B} ⊆ Schoenflies.localSectors A x r :=
      fun _ hb ↦ sector.component hf hr hx hb
    refine ⟨(Schoenflies.localSectors_finite h hf).subset sub, fun W hw ↦
      ⟨Schoenflies.isOpen_of_mem_localSectors h hf (sub hw),
        Schoenflies.isConnected_of_mem_localSectors (sub hw),
        Schoenflies.subset_ball_diff_of_mem_localSectors (sub hw)⟩,
      fun _ _ hb hc ne ↦ Schoenflies.localSectors_pairwiseDisjoint (sub hb) (sub hc) ne, ?_⟩
    intro y hy
    by_cases ha : (directions A x).Subsingleton
    · exact ⟨_,.inl ⟨ha,rfl⟩,hy⟩
    rw [Set.not_subsingleton_iff] at ha
    rw [h.ball_diff_eq_iUnion_cone hf ha] at hy
    obtain ⟨⟨u,v⟩,huv,hy⟩ := mem_iUnion₂.mp hy
    exact ⟨_,.inr ⟨u,v,huv,rfl⟩,hy⟩
  have eq : ball x r \ A = ball x r := Subset.antisymm sdiff_subset fun _ hy ↦
    ⟨hy,fun h ↦ (Set.disjoint_iff_inter_eq_empty.mpr (hr.empty hx)).le_bot
      ⟨ball_subset_closedBall hy,h⟩⟩
  have uniq : ∀ W, sector A x r W ↔ W = ball x r := by
    simp [sector,radial.none hx,consecutive,eq]
  simp only [sectorData,uniq,eq]
  refine ⟨finite_singleton _, ?_, ?_, fun _ h ↦ ⟨_,rfl,h⟩⟩
  · rintro _ rfl
    exact ⟨isOpen_ball,(convex_ball x r).isConnected ⟨_,mem_ball_self hr.1⟩,Subset.rfl⟩
  rintro _ _ rfl rfl ne
  exact (ne rfl).elim

lemma radial.exists (hs : S.Finite) (x : Plane) :
    ∃ r₀ > 0, ∀ r : ℝ, 0 < r → r ≤ r₀ → radial (carrier S) x r := by
  by_cases hx : x ∈ carrier S
  · obtain ⟨r,hr⟩ := local_radius hs hx
    exact ⟨r,hr.pos,fun _ ht le ↦ (radial.iff hx).mpr (hr.mono ht le)⟩
  have hc : IsCompact (carrier S) := hs.isCompact_biUnion fun _ _ ↦ Schoenflies.isCompact_segment ..
  obtain ⟨r,hr,sub⟩ := Metric.isOpen_iff.mp hc.isClosed.isOpen_compl x hx
  refine ⟨r/2,half_pos hr,fun t ht le ↦ ⟨ht,fun y hy ↦ ?_⟩⟩
  have no : y ∉ carrier S := sub (mem_ball.mpr (hy.trans_lt (le.trans_lt (half_lt_self hr))))
  simp [no,hx,radial.none hx]

theorem smallSectors : SmallSectors := by
  intro S hs x
  obtain ⟨r,hr,h⟩ := radial.exists hs x
  have hf := directions_finite hs x
  exact ⟨directions_eq hs x,hf,r,hr,fun t ht le ↦
    ⟨h _ ht le,(h _ ht le).fan,(h _ ht le).data hf⟩⟩

end GroupOptimization.GeneralDeltaIP.Astra.Disk
