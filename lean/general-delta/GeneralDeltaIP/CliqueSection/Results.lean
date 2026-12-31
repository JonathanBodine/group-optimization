import GeneralDeltaIP.CliqueSection.Basic
import GeneralDeltaIP.CliqueGrow.Results
import GeneralDeltaIP.CliqueWordPlane.Results

/-! # Keeping a prescribed elementary word in a faithful public section -/

namespace GroupOptimization.GeneralDeltaIP.Clique

open Module Binary Function Relations Block
open scoped Classical

theorem findSection_of_growth (grow : GrowWord) (plane : WordPlane) : FindSection := by
  intro E M _ _ A S comp X f dim w hw nz
  let L := Submodule.span (ZMod 2) {f w}
  have rank : finrank (ZMod 2) L = 1 := finrank_span_singleton nz
  have inside (Y : Space E) (keep : w ∈ Y) : L ≤ Y.map f :=
    Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ⟨w,keep,rfl⟩)
  have ws := (Section.mem.mp (show w ∈ center A Sᶜ from hw.1)).2
  by_cases one : X.map f ≤ L
  · let Y := center X (support w)ᶜ
    have kept : w ∈ Y := Section.mem.mpr ⟨hw.1,Set.Subset.rfl⟩
    have unique (x) (hx : x ∈ Y) (ne : x ≠ 0) : x = w := by
      have sub := (Section.mem.mp hx).2
      exact bits_equal (Set.Subset.antisymm sub (hw.2.2 x hx.1 ne sub))
    have le : Y ≤ Submodule.span (ZMod 2) {w} := by
      intro x hx
      by_cases zero : x = 0
      · rw [zero]
        exact Submodule.zero_mem _
      rw [unique x hx zero]
      exact Submodule.subset_span (Set.mem_singleton w)
    have low := (Submodule.finrank_mono le).trans_eq (finrank_span_singleton hw.2.1)
    have lower := Submodule.finrank_mono (inside Y kept)
    refine ⟨support w,ws,Section.section_of_rank kept ?_ (low.trans (by decide))
      (low.trans (rank.symm.le.trans lower)) ((Submodule.finrank_mono one).trans lower)⟩
    exact fun x hx ne ↦ (unique x hx ne).symm ▸ hw
  -- A reading annihilating the first word forces a second independent image.
  obtain ⟨y,hy,out⟩ := Set.not_subset.mp
    (show ¬ (X.map f : Set (Bits M)) ⊆ (L : Set (Bits M)) from one)
  obtain ⟨g,live,ker⟩ := Submodule.exists_le_ker_of_notMem (show y ∉ L from out)
  obtain ⟨u,hu,rfl⟩ := hy
  have zero : (g.comp f) w = 0 :=
    LinearMap.mem_ker.mp (ker (Submodule.subset_span (Set.mem_singleton (f w))))
  obtain ⟨z,hz,away⟩ := grow A S comp w hw (g.comp f) zero ⟨u,hu,live⟩
  let D := support w ∪ support z
  let Y := center X Dᶜ
  have kept : w ∈ Y := Section.mem.mpr ⟨hw.1,Set.subset_union_left⟩
  have other : z ∈ Y := Section.mem.mpr ⟨hz.1,Set.subset_union_right⟩
  have lower : 2 ≤ finrank (ZMod 2) (Y.map f) := by
    by_contra! small
    have eq := Submodule.eq_of_le_of_finrank_le (inside Y kept) (by omega)
    have mem : f z ∈ L := eq.symm ▸ (show f z ∈ Y.map f from ⟨z,other,rfl⟩)
    exact away (LinearMap.mem_ker.mp (ker mem))
  obtain ⟨rankY,minimal⟩ := plane X w z hw hz
  have zs := (Section.mem.mp (show z ∈ center A Sᶜ from hz.1)).2
  exact ⟨D,Set.union_subset ws zs,Section.section_of_rank kept minimal rankY.le
    (rankY.le.trans lower) (dim.trans lower)⟩

theorem findSection : FindSection := findSection_of_growth growWord wordPlane

end GroupOptimization.GeneralDeltaIP.Clique
