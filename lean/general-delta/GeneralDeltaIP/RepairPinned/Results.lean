import GeneralDeltaChallenges.RepairPinned
import GeneralDeltaIP.RepairBasics.Results
import GeneralDeltaIP.PairGeneration.Pin
import GeneralDeltaIP.Binary.Metric

/-! # Output-space comparison on sections with three detecting lists -/

namespace GroupOptimization.GeneralDeltaIP.PairRepair

open Relations Binary Block Module

/-- The same output pins can be imposed on the pair-generated approximation. -/
theorem closePins : ClosePins := by
  rintro M _ U k ⟨W, gen, bound⟩ A
  exact ⟨center W A, pinOutputs W A gen,
    (distance_inf_le U W (LinearMap.ker (restrictCoords (ZMod 2) A))).trans bound⟩

/-- Split the pins of a section into physical pins before the output map
and output pins after it. -/
theorem pinSection : PinSection := by
  rintro E M _ _ T _ k near ⟨S, rfl⟩
  let D := Sum.inl ⁻¹' S
  let A := Sum.inr ⁻¹' S
  have eq : (center T S).map (marks E M) = center (attainable T D) A := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨mem, zero⟩ := mem_cut.mp hx
      refine mem_cut.mpr ⟨⟨x, mem_cut.mpr ⟨mem, ?_⟩, rfl⟩, fun i hi ↦ zero (.inr i) hi⟩
      rintro _ ⟨i, hi, rfl⟩
      exact zero (.inl i) hi
    intro hy
    obtain ⟨⟨x, hx, rfl⟩, out⟩ := mem_cut.mp hy
    obtain ⟨mem, physZero⟩ := mem_cut.mp hx
    refine ⟨x, mem_cut.mpr ⟨mem, ?_⟩, rfl⟩
    rintro (i|j) h
    · exact physZero _ ⟨i, h, rfl⟩
    exact out j h
  rw [eq]
  exact closePins _ k (near D) A

/-- Detecting lists on the output shore descend along the projection,
and any one of the lists rules out a hidden kernel. -/
theorem readWitness : ReadWitness := by
  rintro E M _ _ T ⟨B, dis, info⟩
  have detect (i : Fin 3) (x) (hx : x ∈ T)
      (zero : zeroOn (Sum.inr ⁻¹' B i) (marks E M x)) : x = 0 := by
    apply (info i).2 x hx
    intro j hj
    obtain ⟨a, rfl⟩ := (info i).1 hj
    exact zero a hj
  constructor
  · refine ⟨fun i ↦ Sum.inr ⁻¹' B i, ?_, fun i ↦ ⟨Set.subset_univ _, ?_⟩⟩
    · exact fun _ _ ne ↦ (dis ne).preimage Sum.inr
    rintro _ ⟨x, hx, rfl⟩ zero
    rw [detect i x hx zero, map_zero]
  have trivialKer : T ⊓ LinearMap.ker (marks E M) = ⊥ := by
    apply eq_bot_iff.mpr
    rintro x ⟨hx, ker⟩
    exact detect 0 x hx (fun a _ ↦ congrFun (LinearMap.mem_ker.mp ker) a)
  have eq := finrank_map_add_finrank_inf_ker T (marks E M)
  rwa [trivialKer, finrank_bot, add_zero] at eq

theorem boundPinned_of_witness (h : WitnessBound) : BoundPinned := by
  intro E M _ _ T k near L sectionL three
  obtain ⟨reads, rank⟩ := readWitness L three
  rw [← rank]
  exact h _ k reads (pinSection T L k near sectionL)

end GroupOptimization.GeneralDeltaIP.PairRepair
