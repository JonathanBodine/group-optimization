import GeneralDeltaIP.AstraWalks.Stabbing
import GeneralDeltaIP.AstraWalks.Compatible

/-! # A bounded partition into tracks with orderly contacts -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Trails
open GeneralDeltaIP.Flow Finset
open scoped Classical

variable {V I U E : Type} {f : I → Dart V} {g : E → Dart U} {a b q : ℕ}


namespace Tour

variable {S : Finset I} {T : Tour f S} {L : Tracks}

theorem simple_tracks (w : FewWords f a) (h : FewCycles f q) (T : Tour f S) :
    ∃ L, Layout S.card L ∧ T.Simple L ∧ L.card ≤ 2*witnessBudget a q + 1 := by
  obtain ⟨Z,size,hit⟩ := single_hits w h T
  let R := range S.card
  by_cases pos : 0 < S.card
  case neg =>
    exact ⟨∅,⟨by simp,by simp,fun i hi ↦ (pos (Nat.zero_lt_of_lt hi)).elim⟩,
      fun _ m ↦ (notMem_empty _ m).elim,by simp⟩
  have base : Layout S.card {R} := by
    refine ⟨?_,?_,fun i hi ↦ ⟨R,mem_singleton_self _,mem_range.mpr hi⟩⟩
    · intro A m
      obtain rfl := mem_singleton.mp m
      exact ⟨⟨0,mem_range.mpr pos⟩,Subset.rfl,fun _ _ _ hj _ _ le ↦
        mem_range.mpr (le.trans_lt (mem_range.mp hj))⟩
    simp
  obtain ⟨M,l,_,isolate,bound⟩ := subdivide base Z
  have no {X} (x : X ∈ M) {i j} (u : i ∈ X) (v : j ∈ X) (lt : i < j)
      (eq : T.Contact i j) : False := by
    obtain ⟨_,inside,lin⟩ := l.ok _ x
    have jn := mem_range.mp (inside v)
    obtain ⟨k,hk,z⟩ := hit i j lt.le jn (repetition eq lt jn)
    have same := isolate _ x _ (lin.encloses u v hk) z
    exact lt.ne ((same i u).symm.trans (same j v))
  refine ⟨M,l,?_,by rw [card_singleton] at bound; omega⟩
  intro X x i u j v e
  exact le_antisymm (le_of_not_gt fun t ↦ no x v u t (Eq.symm e))
    (le_of_not_gt fun t ↦ no x u v t e)

theorem orderly_tracks (w : FewWords f a) (h : FewCycles f q) (l : Layout S.card L)
    (s : T.Simple L) :
    ∃ M, Refines M L ∧ T.Orderly M ∧ M.card ≤ cutBound L.card (witnessBudget a q) := by
  obtain ⟨Z,size,hit⟩ := all_hits w h T l
  obtain ⟨M,m,r,iso,bound⟩ := subdivide l Z
  refine ⟨M,r,Sorted.orderly ?_ m (s.refine r),?_⟩
  · intro A u B v ne i hi j hj k hk t ht bad
    obtain ⟨X,x,p⟩ := r A u
    obtain ⟨Y,y,q⟩ := r B v
    have diff := s.separate m u v ne x p q hi hk bad.2.2.1
    obtain ⟨_,ax,ix⟩ := m.ok A u
    obtain ⟨_,ay,iy⟩ := m.ok B v
    have sub := ix.encloses hi hj
    have sub' := iy.span hk ht
    have d := (m.sep A u B v ne).mono sub sub'
    have wit := offendingWitness T _ _ _ _ (mem_range.mp (ax hj))
      (mem_range.mp (ay hk)) (mem_range.mp (ay ht)) d bad
    obtain ⟨z,hz,mem⟩ := hit X x Y y diff _ _
      ⟨⟨i,mem_Icc.mpr ⟨le_rfl,bad.1.le⟩⟩,interval_Icc _ _,sub.trans p⟩
      ⟨⟨k,(in_span _ _).1⟩,interval_span _ _,sub'.trans q⟩ wit
    rcases mem_union.mp hz with first|second
    · have same := iso A u z (sub first) mem
      exact bad.1.ne ((same i hi).symm.trans (same j hj))
    have same := iso B v z (sub' second) mem
    exact bad.2.1 ((same k hk).symm.trans (same t ht))
  apply bound.trans
  unfold cutBound
  exact (Nat.add_le_add_left (Nat.mul_le_mul_left 2 size) _).trans (by ring_nf; exact le_rfl)

theorem orderlyContacts : OrderlyContacts := by
  refine ⟨offendingWitness,?_⟩
  intro V I f S T a q w h
  refine ⟨?_,fun _ l s ↦ orderly_tracks w h l s, fun _ _ o l r ↦ o.refine l r⟩
  obtain ⟨L,l,s,k⟩ := simple_tracks w h T
  obtain ⟨M,_,o,b⟩ := orderly_tracks w h l s
  exact ⟨M,o,b.trans (Nat.add_le_add k (Nat.mul_le_mul_left _ (Nat.choose_le_choose _ k)))⟩

end Tour
end GroupOptimization.GeneralDeltaIP.AstraWalks.Trails
