import GeneralDeltaChallenges.TransportMinor
import GeneralDeltaIP.MarkDualPanel.Results
import GeneralDeltaIP.RepairBasics.Results
import GeneralDeltaIP.Binary.Metric

/-! # Physical minors of relations and their boundary repairs -/

namespace GroupOptimization.GeneralDeltaIP.Transport

open Binary Function Relations Block PairRepair Replication

variable {E F M N : Type}

private theorem dual_retain [Fintype E] [Fintype F] [Fintype M]
    (p : F → E) (T : Relations.Rel E M) (inj : Injective p) :
    dual (retain p T) = contract p (dual T) := by
  let q := Sum.map p (id : M → M)
  have one : Injective q := by
    rintro (i|i) (j|j) <;> simp [q,inj.eq_iff]
  have rest : (∅ ∪ Set.range q)ᶜ = Sum.inl '' (Set.range p)ᶜ := by
    ext i
    cases i <;> simp [q,Set.mem_range,Sum.exists]
  have eq := Mark.PanelDuality.dual_copies (V := T) (H := ∅) one (by simp)
  rw [cut_empty,rest] at eq
  exact eq

theorem minorDual : MinorDual := by
  intro E F M _ _ _ p T inj
  refine ⟨dual_retain p T inj,?_⟩
  have eq := dual_retain p (dual T) inj
  rw [dual_dual] at eq
  rw [← eq,dual_dual]

private theorem gaps_retain (p : F → E) (T : Relations.Rel E M)
    (d : Bits M →ₗ[ZMod 2] Bits N) :
    gaps (retain p T) d = retain p (gaps T d) := by
  unfold retain gaps
  rw [← Submodule.map_comp,← Submodule.map_comp]
  congr 1
  ext x i
  cases i <;> rfl

private theorem gaps_cut (S : Set E) (T : Relations.Rel E M)
    (d : Bits M →ₗ[ZMod 2] Bits N) :
    gaps (center T (Sum.inl '' S)) d = center (gaps T d) (Sum.inl '' S) := by
  ext z
  rw [mem_cut]
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨mem,pin⟩ := mem_cut.mp hx
    refine ⟨⟨x,mem,rfl⟩,?_⟩
    rintro _ ⟨i,hi,rfl⟩
    exact pin _ ⟨i,hi,rfl⟩
  rintro ⟨⟨x,hx,rfl⟩,pin⟩
  refine ⟨x,mem_cut.mpr ⟨hx,?_⟩,rfl⟩
  rintro _ ⟨i,hi,rfl⟩
  exact pin _ ⟨i,hi,rfl⟩

theorem minorGap : MinorGap := by
  intro E F M N p T d
  refine ⟨gaps_retain p T d,?_⟩
  rw [contract,contract,gaps_retain,gaps_cut]

private theorem attain_retain (p : F → E) (T : Relations.Rel E M) (D : Set F) :
    attainable (retain p T) D = attainable T (p '' D) := by
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨⟨y,hy,rfl⟩,pin⟩ := mem_cut.mp hx
    refine ⟨y,mem_cut.mpr ⟨hy,?_⟩,rfl⟩
    rintro _ ⟨_,⟨i,hi,rfl⟩,rfl⟩
    exact pin _ ⟨i,hi,rfl⟩
  rintro ⟨y,hy,rfl⟩
  obtain ⟨mem,pin⟩ := mem_cut.mp hy
  refine ⟨_,mem_cut.mpr ⟨⟨y,mem,rfl⟩,?_⟩,rfl⟩
  rintro _ ⟨i,hi,rfl⟩
  exact pin _ ⟨_,⟨i,hi,rfl⟩,rfl⟩

private theorem repair_retain [Fintype E] [Fintype F] [Fintype M]
    (p : F → E) (T : Relations.Rel E M) (k : ℕ) (h : repair T k) :
    repair (retain p T) k := by
  obtain ⟨R,even,gen,cost⟩ := h
  refine ⟨retain p R,?_,?_,(distance_map_le T R _).trans cost⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact even x hx
  intro D
  rw [attain_retain]
  exact gen _

theorem minorRepair : MinorRepair := by
  intro E F M _ _ _ p T k h
  refine ⟨repair_retain p T k h,repair_retain p _ k ?_⟩
  obtain ⟨R,even,gen,cost⟩ := h
  refine ⟨center R (Sum.inl '' (Set.range p)ᶜ),fun x hx ↦ even x (mem_cut.mp hx).1,
    ?_,(distance_inf_le T R _).trans cost⟩
  intro D
  have h := gen ((Set.range p)ᶜ ∪ D)
  rw [attainable,Set.image_union,cut_union] at h
  exact h

theorem minorBounds : MinorBounds := by
  intro E F M N _ _ _ _ p T d k inj
  rw [(minorDual p T inj).1,(minorDual p T inj).2,(minorGap p T d).1,(minorGap p T d).2]
  exact ⟨fun h ↦ (minorRepair p (dual T) k h).symm,minorRepair p (gaps T d) k⟩

end GroupOptimization.GeneralDeltaIP.Transport
