import GeneralDeltaChallenges.InterpolationCoordinates
import GeneralDeltaIP.RepairEdge.Results
import GeneralDeltaIP.RepairCorrection.Results

/-! # Pinned readings of a boundary relation in gap coordinates -/

namespace GroupOptimization.GeneralDeltaIP.Interpolation

open Relations PairRepair Binary Block

variable {E M J : Type}

theorem attainable_gaps (Q : Relations.Rel E M) (d : Bits M →ₗ[ZMod 2] Bits J) (S : Set E) :
    attainable (gaps Q d) S = (attainable Q S).map d := by
  ext z
  constructor
  · rintro ⟨w,hw,rfl⟩
    obtain ⟨⟨x,hx,rfl⟩,pin⟩ := mem_cut.mp hw
    refine ⟨marks E M x,⟨x,mem_cut.mpr ⟨hx,?_⟩,rfl⟩,rfl⟩
    rintro _ ⟨e,he,rfl⟩
    exact pin _ ⟨e,he,rfl⟩
  rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
  obtain ⟨mem,pin⟩ := mem_cut.mp hx
  refine ⟨boundaryMap E d x,mem_cut.mpr ⟨⟨x,mem,rfl⟩,?_⟩,rfl⟩
  rintro _ ⟨e,he,rfl⟩
  exact pin _ ⟨e,he,rfl⟩

theorem attainable_display (W : Space E) (Y : Bits E →ₗ[ZMod 2] Bits M) (S : Set E) :
    attainable (display W Y) S = (center W S).map Y := by
  have spec := (displaySpec W Y).2.2.2
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨mem,pin⟩ := mem_cut.mp hx
    obtain ⟨inside,eq⟩ := (spec x).mp mem
    exact ⟨_,mem_cut.mpr ⟨inside,fun i hi ↦ pin _ ⟨i,hi,rfl⟩⟩,eq.symm⟩
  rintro ⟨x,hx,rfl⟩
  obtain ⟨mem,pin⟩ := mem_cut.mp hx
  refine ⟨Sum.elim x (Y x),mem_cut.mpr ⟨(spec _).mpr ⟨mem,rfl⟩,?_⟩,rfl⟩
  rintro _ ⟨e,he,rfl⟩
  exact pin e he

private theorem parity_image [Fintype M] (V : Space M) (d δ : Bits M →ₗ[ZMod 2] Bits M)
    (full : fullEven d) (tr : transposes d δ) :
    (dual (V.map δ)).map d = parity V := by
  rw [parity,dual_sup]
  ext z
  constructor
  · rintro ⟨y,hy,rfl⟩
    refine ⟨mem_dual.mpr (fun x hx ↦ (tr x y).symm.trans
      (mem_dual.mp hy _ ⟨x,hx,rfl⟩)),mem_dual.mpr ?_⟩
    intro w hw
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hw
    have zero := (full (d y)).mp ⟨y,rfl⟩
    rw [smul_dotProduct]
    simp [dotProduct,zero]
  rintro ⟨orth,even⟩
  have zero := mem_dual.mp even _ (Submodule.subset_span (Set.mem_singleton _))
  obtain ⟨y,rfl⟩ := (full z).mpr (by simpa [dotProduct] using zero)
  refine ⟨y,mem_dual.mpr ?_,rfl⟩
  rintro _ ⟨x,hx,rfl⟩
  exact (tr x y).trans (mem_dual.mp orth x hx)

theorem gapPins : GapPins := by
  rintro E M _ _ Q W H d δ ⟨full,tr,eq⟩ S
  have pins := coeffImage Q Set.univ Sᶜ
  rw [coeff,Set.compl_univ,Set.image_empty,cut_empty,show Set.univ \ Sᶜ = S by ext; simp] at pins
  rw [attainable_gaps,← pins,eq,attainable_display,Submodule.map_comp]
  exact parity_image _ _ _ full tr

end GroupOptimization.GeneralDeltaIP.Interpolation
