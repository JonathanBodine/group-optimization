import GeneralDeltaChallenges.WallGraphModel
import GeneralDeltaIP.InteriorContract.Results
import GeneralDeltaIP.InteriorDraw.Results
import GeneralDeltaIP.GridMain.Results

/-! # Lifting grid and wall models through a graphical contraction -/

namespace GroupOptimization.GeneralDeltaIP.WallGraph

open Binary Relations Interior Grid Wall Function
open scoped Classical

theorem classes : Classes := by
  intro M V a b X w p flat u hu v hv
  let q := signatures a b X
  let A := {i | q i = w}
  have pinned : ∀ e ∈ X, Clique.cuts a b (A.indicator p) e = 0 := by
    intro e he
    have eq : q (a e) = q (b e) := (Interior.contract a b X id).2 e he
    have same : a e ∈ A ↔ b e ∈ A := by
      change q (a e) = w ↔ q (b e) = w
      rw [eq]
    change A.indicator p (a e) + A.indicator p (b e) = 0
    by_cases h : a e ∈ A
    · have h' := same.mp h
      rw [Set.indicator_of_mem h,Set.indicator_of_mem h',
        flat _ h _ h' ⟨e,he,.inl ⟨rfl,rfl⟩⟩,CharTwo.add_self_eq_zero]
    rw [Set.indicator_of_notMem h,Set.indicator_of_notMem (mt same.mpr h),zero_add]
  have eq : q u = q v := (show q u = w from hu).trans (show q v = w from hv).symm
  have read : A.indicator p u = A.indicator p v := congrFun eq ⟨_,pinned⟩
  rwa [Set.indicator_of_mem (show u ∈ A from hu),Set.indicator_of_mem
    (show v ∈ A from hv)] at read

variable {M V W : Type}

/-- Discard unused potential coordinates before extracting the inner grid.
Every vertex of the resulting realization has an original representative. -/
private theorem restrict_range (q : V → W) (a b : M → V) :
    graph (Set.rangeFactorization q ∘ a) (Set.rangeFactorization q ∘ b) =
      graph (q ∘ a) (q ∘ b) := by
  ext x
  constructor
  · rintro ⟨p,rfl⟩
    refine ⟨extend Subtype.val p 0,?_⟩
    funext e
    exact congrArg₂ (· + ·)
      (Subtype.val_injective.extend_apply p 0 (Set.rangeFactorization q (a e)))
      (Subtype.val_injective.extend_apply p 0 (Set.rangeFactorization q (b e)))
  rintro ⟨p,rfl⟩
  exact ⟨p ∘ Subtype.val,rfl⟩

private theorem project_graph (a b : M → V) (X : Set M) :
    project (graph a b) X = graph (a ∘ (Subtype.val : X → M)) (b ∘ Subtype.val) := by
  rw [project,graph,← LinearMap.range_comp]
  rfl

theorem gridModel : GridModel := by
  intro M V _ _ a b X n minor
  rw [project_graph] at minor
  obtain ⟨P,f,_,_,_,read⟩ := independent_pins minor
  let a' := a ∘ (Subtype.val : X → M)
  let b' := b ∘ (Subtype.val : X → M)
  let q := signatures a' b' P
  let d := Set.rangeFactorization q
  have image : graph (d ∘ a' ∘ f) (d ∘ b' ∘ f) = Grid.gradient (n+4) :=
    (restrict_range q (a' ∘ f) (b' ∘ f)).trans
      ((Interior.contract a' b' P f).1.symm.trans read)
  obtain ⟨l,t,_,inj,drawn⟩ := Interior.draw (d ∘ a' ∘ f) (d ∘ b' ∘ f) image
  let R := fun i ↦ {v | q v = (t i).val}
  refine ⟨R,fun i ↦ (t i).property,?_,?_,?_⟩
  · intro i j v hi hj
    exact inj (Subtype.ext ((show q v = (t i).val from hi).symm.trans hj))
  · intro i w flat
    apply classes a' b' P (t i).val w
    rintro x hx y hy ⟨e,_,adj⟩
    exact flat x hx y hy ⟨e.val,e.property,adj⟩
  intro e
  let k := f (l e)
  rcases drawn e with ⟨left,right⟩|⟨right,left⟩
  · exact ⟨a' k,congrArg Subtype.val left,b' k,congrArg Subtype.val right,
      k.val,k.property,.inl ⟨rfl,rfl⟩⟩
  exact ⟨b' k,congrArg Subtype.val left,a' k,congrArg Subtype.val right,
    k.val,k.property,.inr ⟨rfl,rfl⟩⟩

theorem wallModel : WallModel := by
  intro s
  obtain ⟨w,bound⟩ := binaryGrid (2*s+4) (by omega)
  refine ⟨w,?_⟩
  intro M V _ _ a b X wide
  obtain ⟨R,model⟩ := gridModel a b X (2*s) (by_contra fun miss ↦
    (not_le.mpr wide) (bound _ miss))
  exact ⟨R ∘ Subtype.val,fun i ↦ model.live i.val,
    fun _ _ v hi hj ↦ Subtype.ext (model.apart _ _ v hi hj),
    fun i ↦ model.tied i.val,fun e ↦ model.crosses e.val⟩

end GroupOptimization.GeneralDeltaIP.WallGraph
