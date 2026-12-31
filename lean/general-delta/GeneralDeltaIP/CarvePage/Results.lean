import GeneralDeltaChallenges.CarvePage
import GeneralDeltaIP.CarvePaint.Results
import GeneralDeltaIP.CarveCover.Results
import GeneralDeltaIP.CarveAttach.Results

/-! # Choosing interiors and separating nested loops -/

namespace GroupOptimization.GeneralDeltaIP.Carve

open Relations WallGraph Angular

theorem choose : Choose := by
  intro E V F _ m n a b H p c d q y e Z wit inside loop sep
  obtain ⟨t,col⟩ := paint wit loop
  obtain ⟨f,zero,edge,_⟩ := cover wit.around loop col
  let A := {v ∈ Z | v ∉ Set.range y ∧ f v = 1}
  refine ⟨t,A,⟨loop,sep,col,⟨?_,?_⟩,?_⟩,fun _ h ↦ h.1⟩
  · exact Set.disjoint_left.mpr fun _ h ↦ h.2.1
  · intro v hv i hi hit
    have vz : v ∈ Z := by
      apply inside
      rcases hit with rfl|rfl
      · exact .inl ⟨i,hi,rfl⟩
      exact .inr ⟨i,hi,rfl⟩
    obtain ⟨l,r⟩ := edge v hv i hi hit
    exact ⟨⟨fun h ↦ l.trans h.2.2,fun h ↦ ⟨vz,hv,l.symm.trans h⟩⟩,l.trans r.symm⟩
  exact Set.disjoint_left.mpr fun v hp ha ↦ zero_ne_one
    ((zero v hp ha.2.1).symm.trans ha.2.2)

theorem nested : Nested := by
  intro E V F m n k a b H p c d q y e t A B v g s outer inner tied sub off
  obtain ⟨fr,_,retain,_⟩ := attach outer.row outer.col outer.reg
  have dis : Disjoint (closed v B) (Set.range y) :=
    Set.disjoint_union_left.mpr ⟨off.symm,outer.reg.dis.mono_left sub⟩
  have inc := retain _ tied dis ⟨v 0,.inr (Set.mem_range_self _),sub (Set.mem_range_self _)⟩
  refine ⟨inc,fun i ↦ t i + 1,?_,?_,?_⟩
  · funext i
    change t (q i) + 1 = 1
    rw [show t (q i) = 0 from congrFun outer.col.base i,zero_add]
  · funext i
    have hit : g i ∈ fringe a b H A := by
      refine ⟨inner.row.sub (Set.mem_range_self i),?_⟩
      rcases inner.row.join i with ⟨eq,_⟩|⟨_,eq⟩
      · exact .inl (eq.symm ▸ sub (Set.mem_range_self i))
      exact .inr (eq.symm ▸ sub (Set.mem_range_self i))
    obtain ⟨_,l,r⟩ := fr hit
    change t (lip c d s g 0 i) + 1 = 0
    unfold lip
    split
    · rw [l,CharTwo.add_self_eq_zero]
    rw [r,CharTwo.add_self_eq_zero]
  intro i hi miss
  have same : t (c i) = t (d i) := by
    by_contra ne
    exact miss ((outer.col.cross i hi.1).mp ne)
  exact congrArg (fun z ↦ z+1) same

end GroupOptimization.GeneralDeltaIP.Carve
