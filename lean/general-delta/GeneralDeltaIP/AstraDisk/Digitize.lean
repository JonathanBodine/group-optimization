import GeneralDeltaIP.AstraDisk.Rounding
import GeneralDeltaIP.AstraDisk.Raster

/-! # Fine enough square frames and simultaneous routing of marked clusters -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Function Filter Topology Metric Grid
open scoped Classical

namespace Clusters

variable {n c v e : ℕ} {M : Marking c v e} {a b : Fin e → Fin v}
    {S : Fin v → Set XY} {o : Directions e} {r h : ℝ} {x y z : XY}
    {p q : Vertex n} {A B : Set XY} {i : Bool × Bool}
    {s : Fin c → Fin (n+1)} {P : Fin v → Vertex n} {w : Fin e → Vertex n}
    {R t : ℕ}

set_option maxHeartbeats 250000 in
lemma Scene.frame (k : Scene a b M o S) (pos : 0 < t) :
    ∃ n r s P w, Frame (n:=n) M S r (t:ℝ)⁻¹ s P w := by
  let Y := (⋃ u, S u) ∪ range (node M) ∪ range (mark M) ∪ range (corner (c:=c))
  have cy : IsCompact Y := (((isCompact_iUnion k.compact).union (finite_range _).isCompact).union
    (finite_range _).isCompact).union (finite_range _).isCompact
  obtain ⟨D,l⟩ := cy.isBounded.subset_closedBall 0
  obtain ⟨R,d⟩ := exists_nat_gt D
  have u {x} (m : x ∈ Y) : dist x 0 < R := (mem_closedBall.mp (l m)).trans_lt d
  have a (i) : dist (node M i) 0 < R := u (.inl (.inl (.inr (mem_range_self _))))
  have b (j) : dist (mark M j) 0 < R := u (.inl (.inr (mem_range_self _)))
  have f (i : GroupPair c) : dist (corner i) 0 < R := u (.inr (mem_range_self _))
  have sub (i : Fin c) : i.val < R := (bounds (R:=R) (z:=unfin (i,i)) (f (i,i))).1
  refine ⟨size R t,(R:ℝ),(fun i ↦ place R t i.val),
    (fun i ↦ site R t (loc M (.inl i))), (fun j ↦ site R t (loc M (.inr j))),
    ?_,(fun i ↦ site_eq (R:=R) (z:=loc M (.inl i)) pos (a i)),(fun j ↦ site_eq (R:=R) (z:=loc M (.inr j)) pos (b j)),(fun i ↦ site_eq (R:=R) (z:=unfin i) pos (f i)),
    (fun j ↦ site_core (R:=R) (z:=loc M (.inr j)) pos (b j)),?_⟩
  · intro i j lt
    change (place R t i.val).val < (place R t j.val).val
    rw [place_val (sub i),place_val (sub j)]
    exact Nat.mul_lt_mul_of_pos_right (Nat.add_lt_add_left (show i.val < j.val from lt) R) pos
  intro i x m
  exact round (R:=R) (x:=x) pos (u (.inl (.inl (.inl (mem_iUnion.mpr ⟨_,m⟩)))))

lemma Scene.digitize (k : Scene a b M o S) :
    ∃ n s U w, Scaled (m:=n) a b M o s U w := by
  have lim : Tendsto (fun t : ℕ ↦ (t:ℝ)⁻¹) atTop (𝓝[>] (0:ℝ)) :=
    tendsto_inv_atTop_nhdsGT_zero.comp tendsto_natCast_atTop_atTop
  obtain ⟨t,test,pos⟩ := ((lim.eventually k.raster).and (eventually_gt_atTop 0)).exists
  obtain ⟨n,r,s,P,w,f⟩ := k.frame pos
  exact ⟨n,s,_,w,test n r s P w f⟩

end Clusters

theorem markedClusters : MarkedClusters := by
  apply Clusters.uniform
  intro c v e _ _ _ a b h M k o
  obtain ⟨S,t⟩ := Clusters.scene h k o
  exact t.digitize

end GroupOptimization.GeneralDeltaIP.Astra.Disk
