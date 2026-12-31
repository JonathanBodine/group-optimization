import GeneralDeltaChallenges.Block
import GeneralDeltaIP.RankError.Reindex
import GeneralDeltaIP.RankError.Results
import GeneralDeltaIP.Pair.Restrict
import GeneralDeltaIP.Binary.Projection

/-! # Private coordinates in each block

Apply an identity chart to the space of words supported on the block.
Every pivot coordinate lies in that block, since a supported word can
read one there. The union of the choices thus works simultaneously.
-/

namespace GroupOptimization.GeneralDeltaIP.Block

open Function Module Binary Replication RankError
open scoped Classical

variable {ι : Type} [Fintype ι]

private theorem coordinates (U : Submodule (ZMod 2) (ι → ZMod 2)) :
    ∃ I : Set ι, ∀ x : ι → ZMod 2, ∃! z, z ∈ U ∧ ∀ i ∈ I, z i = x i := by
  obtain ⟨r,s,e,M,he⟩ := reindex U
  let j : Fin r → ι := e ∘ Sum.inl
  refine ⟨Set.range j,fun x ↦ ?_⟩
  obtain ⟨y,hy⟩ := (graph_bijective M).2 (x ∘ j)
  have mem : y.val ∈ copies U e := he.symm ▸ y.property
  obtain ⟨z,hz,eq⟩ := mem_copies.mp mem
  refine ⟨z,⟨hz,?_⟩,?_⟩
  · rintro _ ⟨i,rfl⟩
    exact (congrFun eq (.inl i)).trans (congrFun hy i)
  rintro w ⟨hw,hwj⟩
  have hw' : read (ZMod 2) e w ∈ RankError.graph M := by
    rw [← he]
    exact mem_copies.mpr ⟨w,hw,rfl⟩
  have same : (⟨_,hw'⟩ : RankError.graph M) = y := by
    apply (graph_bijective M).1
    exact funext fun i ↦ (hwj _ ⟨i,rfl⟩).trans (congrFun hy i).symm
  exact read_injective e.surjective ((congrArg Subtype.val same).trans eq.symm)

theorem choose_eq : Choose := by
  intro ι _ U D
  obtain ⟨I,h⟩ := coordinates (Pair.onSet U D)
  have sub : I ⊆ D := by
    obtain ⟨z,hz,readOne⟩ := (h (fun _ ↦ 1)).exists
    exact fun i hi ↦ (Pair.mem_onSet.mp hz).2 (show z i ≠ 0 from (readOne i hi).symm ▸ one_ne_zero)
  refine ⟨I,sub,fun x ↦ ?_⟩
  simpa only [Pair.mem_onSet,Set.inter_eq_self_of_subset_right sub,and_assoc] using h x

theorem Private.card {U : Submodule (ZMod 2) (ι → ZMod 2)} {D I : Set ι}
    (h : Private U D I) :
    Nat.card ↥(D ∩ I) = finrank (ZMod 2) (sectionSpace U D) := by
  let P := Pair.onSet U D
  let f := (restrictCoords (ZMod 2) (D ∩ I)).comp P.subtype
  have bij : Bijective f := by
    constructor
    · intro x y eq
      obtain ⟨hx,sx⟩ := Pair.mem_onSet.mp x.property
      obtain ⟨hy,sy⟩ := Pair.mem_onSet.mp y.property
      exact Subtype.ext ((h y.val).unique ⟨hx,sx,fun i hi ↦ congrFun eq ⟨i,hi⟩⟩
        ⟨hy,sy,fun _ _ ↦ rfl⟩)
    intro y
    obtain ⟨x,_,eq⟩ := exists_zero_extension (D ∩ I) y
    obtain ⟨z,hz,sz,readZ⟩ := (h x).exists
    refine ⟨⟨z,Pair.mem_onSet.mpr ⟨hz,sz⟩⟩,?_⟩
    exact funext fun i ↦ (readZ _ i.property).trans (congrFun eq i)
  rw [finrank_sectionSpace_eq_finrank_inf_ker]
  change Nat.card ↥(D ∩ I) = finrank (ZMod 2) P
  rw [(LinearEquiv.ofBijective f bij).finrank_eq,finrank_pi,Nat.card_eq_fintype_card]

theorem pivots_exists {C : Type} (U : Submodule (ZMod 2) (ι → ZMod 2)) (p : ι → C) :
    ∃ I, Pivots U p I := by
  choose J sub ok using fun c ↦ choose_eq U (fiber p c)
  refine ⟨⋃ c, J c,fun c x ↦ ?_⟩
  have eq : fiber p c ∩ (⋃ d, J d) = fiber p c ∩ J c := by
    ext i
    constructor
    · rintro ⟨hi,hu⟩
      obtain ⟨d,hd⟩ := Set.mem_iUnion.mp hu
      have same : d = c := (show p i = d from sub d hd).symm.trans hi
      exact ⟨hi,same ▸ hd⟩
    exact fun hi ↦ ⟨hi.1,Set.mem_iUnion.mpr ⟨c,hi.2⟩⟩
  rw [eq]
  exact ok c x

end GroupOptimization.GeneralDeltaIP.Block
