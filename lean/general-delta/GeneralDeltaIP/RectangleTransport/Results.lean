import GeneralDeltaChallenges.RectangleClean
import GeneralDeltaIP.WallGraphSector.Results

/-! # Carrying layouts and access to a boundary through graph agreement -/

namespace GroupOptimization.GeneralDeltaIP.Rectangle

open Rooms Carve WallGraph

private theorem carry {E I V : Type} {a b : E → V} {H : Set E}
    {l r : I → V} {L : Set I} {A U : Set V} {x y : V}
    (sub : A ⊆ U) (agree : Torso.Agrees l r L U a b H)
    (hx : x ∈ A) (ne : x ≠ y) (edge : Adj a b H x y) :
    Adj l r (fringe l r L A) x y := by
  obtain ⟨i,hi,join⟩ := (agree x (sub hx) y ne).mpr edge
  refine ⟨i,⟨hi,?_⟩,join⟩
  rcases join with ⟨eq,_⟩|⟨_,eq⟩
  · exact Or.inl (eq.symm ▸ hx)
  exact Or.inr (eq.symm ▸ hx)

theorem transport : Transport := by
  intro E I V n a b H P l r L A U layout inside sub agree
  have inc (i j) (hi : i ≤ n) (hj : j ≤ n) : P i j ⊆ A :=
    fun _ h ↦ inside ⟨i,j,Nat.zero_le _,hi,Nat.zero_le _,hj,h⟩
  refine ⟨layout.live,?_,layout.apart,?_,?_⟩
  · intro i j hi hj w flat
    apply layout.tied i j hi hj w
    intro x hx y hy edge
    by_cases eq : x = y
    · exact congrArg w eq
    exact flat x hx y hy (carry sub agree (inc _ _ hi hj hx) eq edge)
  · intro i j hi hj
    obtain ⟨x,hx,y,hy,edge⟩ := layout.across i j hi hj
    refine ⟨x,hx,y,hy,carry sub agree (inc i j hi.le hj hx) ?_ edge⟩
    rintro rfl
    exact (Nat.ne_of_lt (Nat.lt_succ_self i))
      (layout.apart _ _ _ _ hi.le hj hi hj _ hx hy).1
  intro i j hi hj
  obtain ⟨x,hx,y,hy,edge⟩ := layout.along i j hi hj
  refine ⟨x,hx,y,hy,carry sub agree (inc i j hi hj.le hx) ?_ edge⟩
  rintro rfl
  exact (Nat.ne_of_lt (Nat.lt_succ_self j))
    (layout.apart _ _ _ _ hi hj.le hi hj _ hx hy).2

theorem enter : Enter := by
  rintro E I V a b H l r L A U R sub agree tied ⟨z,hz⟩ v hv
  have seed : Tied l r (fringe l r L A) {v} := by
    rintro _ _ _ rfl _ rfl
    rfl
  have comp := makeComponent l r _ (A ∪ R) {v} (Set.singleton_subset_iff.mpr hv) seed
  have start := comp.contains (Set.mem_singleton _)
  refine ⟨_,comp.within,comp.tied,start,?_⟩
  by_contra miss
  have all : A ∪ R ⊆ sector l r (fringe l r L A) (A ∪ R) {v} := by
    apply tied.closed _ hv start
    intro x hx xc y hy edge
    by_cases eq : x = y
    · exact eq ▸ xc
    have xa := hx.resolve_right (fun xr ↦ miss ⟨x,xc,xr⟩)
    exact comp.extend x xc y hy (carry sub agree xa eq edge)
  exact miss ⟨z,all (Or.inr hz),hz⟩

end GroupOptimization.GeneralDeltaIP.Rectangle
