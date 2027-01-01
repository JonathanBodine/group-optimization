import GeneralDeltaIP.AstraRegular.Operations
import GeneralDeltaIP.Paper3.Repair
import GeneralDeltaIP.PairGeneration.Results

/-! # Graphic readouts with simultaneous extension control -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Regular.Readout

open Binary Relations PairRepair Module Function Block Replication
open scoped Classical

variable {E I M N : Type}

open Wing

variable [Fintype E] [Fintype M] {U : Space E} {f : Bits E →ₗ[ZMod 2] Bits M}

theorem criterion : PairBound U f ↔ PairGen (display U f) := by
  have spec := (displaySpec U f).2.2.2
  constructor
  · intro bound D
    have eq : attainable (display U f) D = (center U D).map f := by
      ext z
      constructor
      · rintro ⟨x,hx,rfl⟩
        obtain ⟨m,zero⟩ := mem_center_iff.mp hx
        obtain ⟨u,v⟩ := (spec x).mp m
        exact ⟨_,mem_center_iff.mpr ⟨u,fun i hi ↦ zero _ ⟨i,hi,rfl⟩⟩,v.symm⟩
      rintro ⟨x,hx,rfl⟩
      obtain ⟨u,zero⟩ := mem_center_iff.mp hx
      refine ⟨Sum.elim x (f x),mem_center_iff.mpr ⟨(spec _).mpr ⟨u,rfl⟩,?_⟩,rfl⟩
      rintro _ ⟨i,hi,rfl⟩
      exact zero i hi
    rw [eq]
    apply Submodule.map_le_iff_le_comap.mpr
    refine (span_elementary _).trans (Submodule.span_le.mpr ?_)
    intro x hx
    exact Submodule.subset_span ⟨⟨x,hx.1,rfl⟩,bound _ (Generation.unpin hx)⟩
  intro gen x elem
  let z := Sum.elim x (f x)
  have hz : Pair.Elementary (display U f) z := by
    refine ⟨(spec _).mpr ⟨elem.1,rfl⟩,fun eq ↦ elem.2.1 (congrArg (phys E M) eq),?_⟩
    intro y hy ne sub
    obtain ⟨mem,read⟩ := (spec _).mp hy
    have nz : phys E M y ≠ 0 := by
      intro e
      rw [e,map_zero] at read
      refine ne (funext ?_)
      rintro (i|i)
      · exact congrFun e i
      exact congrFun read i
    have sub' : support (phys E M y) ⊆ support x := fun i ↦ @sub (.inl i)
    have eq := bits_equal (Set.Subset.antisymm sub' (elem.2.2 _ mem nz sub'))
    rw [eq] at read
    have same : y = z := by
      funext i
      cases i with
      | inl i => exact congrFun eq i
      | inr i => exact congrFun read i
    rw [same]
  exact Generation.small gen hz

theorem calculus : Calculus := by
  refine ⟨operations,?_⟩
  intro E M _ _ U f
  refine ⟨criterion,?_⟩
  intro R b gen near
  obtain ⟨faith,dom,ker,_⟩ := displaySpec U f
  obtain ⟨Q,sub,inj,pairs,proj,vanish,_⟩ := clearVertical _ _ _ faith near gen
  obtain ⟨g,eq,_⟩ := mapCorrection _ _ _ _ _ near sub inj
  refine ⟨domain Q,g,criterion.mpr (eq ▸ pairs),?_,?_⟩
  · rw [proj,← dom]
    exact (distance_map_le _ _ (phys E M)).trans near
  have kg := (displaySpec (domain Q) g).2.2.1
  rw [← eq,vanish] at kg
  rw [← kg,← ker]
  exact (distance_map_le _ _ (phys E M)).trans
    ((distance_inf_le _ _ (LinearMap.ker (marks E M))).trans near)

theorem graphicReadout : GraphicReadout := by
  refine ⟨threeCharts,matrixTables,tableBound,fun n ↦ 1 + repairCost n,?_⟩
  intro E M _ _ S k
  refine ⟨?_,generalRepair S k,?_⟩
  · intro even lim
    obtain ⟨R,e,g,d⟩ := evenRepair S k even lim
    exact ⟨R,e,g,d.trans (Nat.le_add_left _ _)⟩
  intro faithful tables h
  let b := 1 + repairCost (3*k)
  have le : b ≤ h := Nat.le_mul_of_pos_left _ (by decide : 0 < 2)
  obtain ⟨R,even,gen,near⟩ := generalRepair S k (tablePinned S k faithful tables)
  obtain ⟨Q,sub,inj,pairs,proj,vanish,spent⟩ := clearVertical S R b faithful near gen
  refine ⟨Q,inj,pairs,fun _ hx ↦ even _ (sub hx),?_,?_,?_,?_⟩
  · rw [show h = b+b from two_mul _]
    exact (distance_triangle _ R _).trans (Nat.add_le_add near spent)
  · rw [proj]
    exact (distance_map_le _ _ (phys E M)).trans (near.trans le)
  · rw [vanish]
    exact (distance_map_le _ _ (phys E M)).trans
      ((distance_inf_le _ _ (LinearMap.ker (marks E M))).trans (near.trans le))
  intro f eq
  obtain ⟨g,hg,rank⟩ := mapCorrection (domain S) f R Q b (by rwa [← eq]) sub inj
  exact ⟨g,hg,criterion.mpr (hg ▸ pairs),rank.trans le⟩

end GroupOptimization.GeneralDeltaIP.Astra.Regular.Readout
