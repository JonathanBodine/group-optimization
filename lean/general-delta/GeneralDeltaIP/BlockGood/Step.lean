import GeneralDeltaIP.BlockGood.Splice
import GeneralDeltaIP.Restore.Basic

/-! # One good block is one expansion

Read the new block on the left and all other coordinates on the right.
A zero-order block is independent. At order one, equality with the
surviving label on the right is precisely the test for splicing.
-/

namespace GroupOptimization.GeneralDeltaIP.Block.GoodExpansion

open Binary Replication
open scoped Classical

variable {ι : Type} [Fintype ι] {B C : Submodule (ZMod 2) (ι → ZMod 2)}
    {D I K : Set ι}

private theorem independent (hp : Private B D I) (dis : Disjoint D K)
    (reg : Regular (project B D)) (zero : cutOrder B D = 0)
    (prev : Expansion C (center B (K ∪ (D ∩ I)))) : Expansion C (center B K) := by
  let select : ι → D ⊕ ι := fun i ↦ if hi : i ∈ D then .inl ⟨i,hi⟩ else .inr i
  suffices eq : center B K = copies (directSum (project B D) (center B (K ∪ (D ∩ I)))) select by
    rw [eq]
    exact (prev.independent reg).read select
  ext x
  constructor
  · intro hx
    obtain ⟨y,hy,out,_⟩ := prepare hp dis hx
    refine mem_copies.mpr ⟨Sum.elim (restrictCoords (ZMod 2) D x) y,
      mem_directSum.mpr ⟨mem_project.mpr ⟨x,hx.1,rfl⟩,hy⟩,?_⟩
    funext i
    by_cases hi : i ∈ D
    · simp [select,hi]
    simpa [select,hi] using out i hi
  intro hx
  obtain ⟨z,hz,rfl⟩ := mem_copies.mp hx
  obtain ⟨left,right⟩ := mem_directSum.mp hz
  obtain ⟨a,ha,eq⟩ := mem_project.mp left
  refine splice (x := a) dis right ?_ ?_ ?_
  · rw [(cutOrder_eq_zero_iff B D).mp zero]
    exact mem_project.mpr ⟨_,B.sub_mem ha right.1,rfl⟩
  · intro i hi
    simpa [select,hi] using (congrFun eq ⟨i,hi⟩).symm
  intro i hi
  simp [select,hi]

private theorem edge (hp : Private B D I) (dis : Disjoint D K)
    (good : Good B D) (one : cutOrder B D = 1)
    (prev : Expansion C (center B (K ∪ (D ∩ I)))) : Expansion C (center B K) := by
  obtain ⟨f,bit⟩ := bitExists B D one
  have reg : Regular (B.map (label D f)) :=
    by_contra fun bad ↦ good.2.2 ⟨one,f,bit,bad⟩
  obtain ⟨j,_,mark⟩ := marker hp one bit
  have value (y) (hy : y ∈ center B (K ∪ (D ∩ I))) : f y = y j :=
    mark y hy.1 fun i hi ↦ congrFun (LinearMap.mem_ker.mp hy.2) ⟨i,Or.inr hi⟩
  let select : ι → (D ⊕ Unit) ⊕ ι :=
    fun i ↦ if hi : i ∈ D then .inl (.inl ⟨i,hi⟩) else .inr i
  suffices eq : center B K = copies
      (matching (B.map (label D f)) (center B (K ∪ (D ∩ I)))
        (fun _ : Unit ↦ Sum.inr ()) (fun _ ↦ j)) select by
    rw [eq]
    exact (prev.edge reg (nonloop one bit) j).read select
  ext x
  constructor
  · intro hx
    obtain ⟨y,hy,out,diff⟩ := prepare hp dis hx
    have same := (bit _ (B.sub_mem hx.1 hy.1)).mpr diff
    rw [map_sub,sub_eq_zero] at same
    refine mem_copies.mpr ⟨Sum.elim (label D f x) y,
      mem_matching_elim.mpr ⟨⟨x,hx.1,rfl⟩,hy,fun _ ↦ same.trans (value y hy)⟩,?_⟩
    funext i
    by_cases hi : i ∈ D
    · simp [select,hi,label]
    simpa [select,hi] using out i hi
  intro hx
  obtain ⟨z,hz,rfl⟩ := mem_copies.mp hx
  obtain ⟨leftRight,matchJ⟩ := mem_matching.mp hz
  obtain ⟨⟨a,ha,eq⟩,right⟩ := mem_directSum.mp leftRight
  refine splice (x := a) dis right ?_ ?_ ?_
  · apply (bit _ (B.sub_mem ha right.1)).mp
    rw [map_sub,sub_eq_zero,value _ right]
    exact (congrFun eq (.inr ())).trans (matchJ ())
  · intro i hi
    simpa [select,hi,label] using (congrFun eq (.inl ⟨i,hi⟩)).symm
  intro i hi
  simp [select,hi]

theorem step (hp : Private B D I) (dis : Disjoint D K) (good : Good B D)
    (prev : Expansion C (center B (K ∪ (D ∩ I)))) : Expansion C (center B K) := by
  rcases good.1.eq_or_lt with one | zero
  · exact edge hp dis good one prev
  exact independent hp dis good.2.1 (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ zero)) prev

end GroupOptimization.GeneralDeltaIP.Block.GoodExpansion
