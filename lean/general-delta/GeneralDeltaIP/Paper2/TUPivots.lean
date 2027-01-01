import GeneralDeltaIP.Paper2.TUPivotReach
import GeneralDeltaIP.Paper2.TUPivotCost
import GeneralDeltaIP.Paper2.TUMinorCode

/-! # Complete pivot search and constructive TU testing -/

namespace GroupOptimization.GeneralDeltaIP.Paper.S2

namespace PivotSearch

variable {K : Type} [Field K] [DecidableEq K] {r n : ℕ}
    {P : Chart K r n} {S : Family n} {t : ℕ}
    {A B X : Set (Fin n)} {Q : Query n}

theorem generated :
    Q ∈ (reduce P S t).val ↔
      ∃ (p : Plan r n) (U V : Chart K r n), p.length ≤ t ∧
        (run P (side p true)).val = some U ∧ (run P (side p false)).val = some V ∧
        Q = graph P S p U V := by
  constructor
  · intro h
    obtain ⟨job,hj,e⟩ := List.mem_filterMap.mp h
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hj
    unfold trial at e
    dsimp only at e
    split at e
    · rename_i U V u v
      exact ⟨p,U,V,mem_plans.mp hp,u,v,(Option.some.inj e).symm⟩
    contradiction
  rintro ⟨p,U,V,hp,u,v,rfl⟩
  refine List.mem_filterMap.mpr ⟨_,List.mem_map.mpr ⟨p,mem_plans.mpr hp,rfl⟩,?_⟩
  simp only [trial,u,v]
  rfl

/-- Every accepted reachability query gives the actual left shore. -/
theorem sound (std : Standard P) (made : Q ∈ (reduce P S t).val) (ok : Q.accepts A B) :
    Feasible P S t A B (Q.reached A) := by
  obtain ⟨p,U,V,hp,u,v,rfl⟩ := generated.mp made
  let Q := graph P S p U V
  let X := Q.reached A
  obtain ⟨ha,hb⟩ := Query.subset ok
  obtain ⟨cU,cV,whole⟩ := graph_iff.mp (reached_closed (graph P S p U V) A)
  refine ⟨ha,hb,whole,?_⟩
  obtain ⟨_,ru,cu,_⟩ := std.success u
  obtain ⟨_,rv,cv,_⟩ := std.success v
  have left : shoreRank P X ≤ (positions P X).card + (side p false).length := by
    rw [← rv]
    exact cV.upper.trans (cv X)
  have right : shoreRank P Xᶜ ≤ (positions P Xᶜ).card + (side p true).length := by
    rw [← ru]
    exact cU.upper.trans (cu Xᶜ)
  change shoreRank P X + shoreRank P Xᶜ - P.table.rank ≤ t
  have := std.full
  have := total P X
  have := side_lengths p
  omega

/-- Eliminate the two off-diagonal blocks independently. Their combined
exchange count is bounded by the connectivity of the proposed shore. -/
theorem complete (std : Standard P) (feasible : Feasible P S t A B X) :
    ∃ Q ∈ (reduce P S t).val, Q.accepts A B := by
  obtain ⟨ha,hb,whole,small⟩ := feasible
  obtain ⟨p,U,pl,u,cU,l⟩ := eliminate P Xᶜ std
  obtain ⟨q,V,qr,v,cV,r⟩ := eliminate P X std
  have length : (combine p q).length ≤ t := by
    simp only [combine,List.length_append,List.length_map]
    have := total P X
    have := std.full
    omega
  have data := combine_anchors pl qr S U V
  have sides := combine_side p q
  refine ⟨graph P S (combine p q) U V,generated.mpr
    ⟨_,U,V,length,by rwa [sides.1],by rwa [sides.2],rfl⟩,?_⟩
  exact Query.of_closed (graph_iff.mpr ⟨cU,cV,whole⟩) ha hb data.1 data.2

theorem decide_cut (std : Standard P) :
    (∃ X, Feasible P S t A B X) ↔ ∃ Q ∈ (reduce P S t).val, Q.accepts A B :=
  ⟨fun ⟨_,h⟩ ↦ complete std h,fun ⟨_,made,ok⟩ ↦ ⟨_,sound std made ok⟩⟩

theorem decide_proper (std : Standard P) :
    (∃ X, Feasible P S t A B X ∧ X.Nonempty ∧ Xᶜ.Nonempty) ↔
      ∃ Q ∈ (reduce P S t).val, ∃ x y, Q.accepts (insert x A) (insert y B) := by
  constructor
  · rintro ⟨X,⟨ha,hb,whole,small⟩,⟨x,hx⟩,⟨y,hy⟩⟩
    have ok : Feasible P S t (insert x A) (insert y B) X :=
      ⟨Set.insert_subset hx ha,Set.insert_subset hy hb,whole,small⟩
    obtain ⟨Q,made,hit⟩ := complete std ok
    exact ⟨Q,made,x,y,hit⟩
  rintro ⟨Q,made,x,y,ok⟩
  obtain ⟨ha,hb,whole,small⟩ := sound std made ok
  exact ⟨_,⟨(Set.subset_insert _ _).trans ha,(Set.subset_insert _ _).trans hb,whole,small⟩,
    ⟨x,ha (Set.mem_insert ..)⟩,⟨y,hb (Set.mem_insert ..)⟩⟩

theorem pivotClosure : PivotClosure := by
  intro K _ _ r n P std S t
  obtain ⟨count,work⟩ := budget P S t
  exact ⟨std.full,count,work,polynomial P S t std.size,
    fun _ _ ↦ ⟨decide_cut std,decide_proper std⟩,
    fun tu _ _ ok ↦ (std.success ok).2.2.2 tu⟩

end PivotSearch

theorem pivotClosureAndTU : PivotClosureAndTU := ⟨PivotSearch.pivotClosure,tuWithMinor⟩

end GroupOptimization.GeneralDeltaIP.Paper.S2
