import GeneralDeltaChallenges.TiersStack
import GeneralDeltaIP.TiersEdge.Results
import GeneralDeltaIP.TiersBand.Results
import GeneralDeltaIP.CarvePage.Results

/-! # Annular caps from the earlier pages of a stack -/

namespace GroupOptimization.GeneralDeltaIP.Tiers

open Carve Rings

theorem caps_of : Before → Intermediate → Caps := by
  intro before intermediate E V F _ _ m l a b H p c d q R A f S wit stack height cut n j hn nj jl
  have hj := hn.trans_le nj
  have bound : j ≤ l+1 := by omega
  obtain ⟨k,y,e,t,ry,page⟩ := stack.pages j hj bound
  refine ⟨k,y,ry.trans (height.equal j hj bound).symm,band wit page ?_ ?_⟩
  · obtain ⟨division,eq⟩ := divide page
    rw [← eq]
    have inc := division.2.2
    rw [ry] at inc
    intro x hx
    obtain ⟨mem,off⟩ := before height Set.sdiff_subset j hj jl hx
    exact ⟨mem,fun h ↦ off (inc h)⟩
  rintro _ ⟨i,ni,ij,rfl⟩
  have hi := hn.trans_le ni
  have il : i ≤ l := by omega
  have ib : i ≤ l+1 := by omega
  have prior := (intermediate stack height cut i hi il).2.2 j ij jl
  have same : belt a b (H \ S) f i = complete a b H (R i) := by
    unfold belt
    rw [height.equal i hi ib]
    exact Set.Subset.antisymm (fun _ h ↦ ⟨h.1.1,h.2⟩) (fun _ h ↦ ⟨(prior h).1,h.2⟩)
  rw [same]
  refine ⟨?_,prior⟩
  obtain ⟨r,v,g,s,rv,old⟩ := stack.pages i hi ib
  have sub := stack.chain.before i j hi ij bound
  have tied := stack.conn j hj bound
  rw [← ry] at sub tied
  have off : Disjoint (Set.range v) (A j) := by
    rw [rv]
    exact (stack.chain.apart i hi ib).mono_right (Set.subset_union_right.trans sub)
  obtain ⟨u,left,right,flat⟩ :=
    (nested old page tied (Set.subset_union_left.trans sub) off).2
  refine ⟨u,left,right,fun x hx miss ↦ flat x hx ?_⟩
  rintro ⟨z,rfl⟩
  apply miss
  rw [← rv]
  refine ⟨old.row.sub (Set.mem_range_self z),?_⟩
  rcases old.row.join z with ⟨lft,rgt⟩|⟨lft,rgt⟩ <;>
    rw [lft,rgt] <;> exact ⟨Set.mem_range_self _,Set.mem_range_self _⟩

end GroupOptimization.GeneralDeltaIP.Tiers
