import GeneralDeltaChallenges.Rings
import GeneralDeltaIP.TerraceInduced.Results
import GeneralDeltaIP.TerraceDock.Results

/-! # Reaching a given ring using only the edges on its outer side -/

namespace GroupOptimization.GeneralDeltaIP.Rings

open WallGraph Traversal

private theorem step_out {E V : Type} {a b : E → V} {H : Set E} {f : V → ℕ}
    {x y : V} {i : ℕ} (graded : Graded a b H f) (low : f x < 2*i)
    (edge : Adj a b H x y) :
    f y ≤ 2*i ∧ Adj a b (outerEdges a b H f i) x y := by
  obtain ⟨e,he,link⟩ := edge
  rcases link with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨(graded e he i).1 low,e,⟨he,.inl low⟩,.inl ⟨rfl,rfl⟩⟩
  exact ⟨(graded e he i).2 low,e,⟨he,.inr low⟩,.inr ⟨rfl,rfl⟩⟩

theorem intermediate : Rings.Intermediate := by
  intro E V a b H f graded A tied x hx y hy i lo hi
  by_contra miss
  have below (v) (hv : v ∈ A) (le : f v ≤ 2*i) : f v < 2*i :=
    lt_of_le_of_ne le fun eq ↦ miss ⟨v,eq,hv⟩
  have all : A ⊆ {v | f v < 2*i} := by
    apply tied.closed _ hx (below x hx lo)
    exact fun _ _ low v hv edge ↦ below v hv (step_out graded low edge).1
  exact hi.not_gt (all hy)

theorem prefixHit : Rings.Prefix := by
  rintro E V a b H f graded i T tied x hx lo ⟨y,hy,mem⟩
  let Z := outerEdges a b H f i
  have seed : Tied a b Z {x} := by
    rintro w _ u (rfl : u = x) v (rfl : v = u)
    rfl
  let B := sector a b Z T {x}
  have comp := makeComponent a b Z T {x} (Set.singleton_subset_iff.mpr hx) seed
  have start : x ∈ B := comp.contains (Set.mem_singleton _)
  refine ⟨B,comp.within,comp.tied,start,?_⟩
  by_contra miss
  have all : T ⊆ {v | v ∈ B ∧ f v < 2*i} := by
    apply tied.closed {v | v ∈ B ∧ f v < 2*i} hx ⟨start,lo⟩
    rintro u _ ⟨hu,lt⟩ v hv edge
    obtain ⟨le,adj⟩ := step_out graded lt edge
    have hit := comp.extend u hu v hv adj
    exact ⟨hit,lt_of_le_of_ne le fun eq ↦ miss ⟨v,eq,hit⟩⟩
  exact miss ⟨y,hy,(all mem).1⟩

theorem inRing : InRing := by
  intro E V a b H f U i tied
  exact Terrace.lift a b H (ring f i) _ Set.inter_subset_left tied

end GroupOptimization.GeneralDeltaIP.Rings
