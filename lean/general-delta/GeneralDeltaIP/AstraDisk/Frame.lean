import GeneralDeltaIP.AstraDisk.PairGap
import GeneralDeltaIP.AstraDisk.RayContacts

/-! # Properties of any sufficiently fine frame containing the prescribed centers -/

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

structure Frame (M : Marking c v e) (S : Fin v → Set XY) (r h : ℝ)
    (s : Fin c → Fin (n+1)) (P : Fin v → Vertex n) (w : Fin e → Vertex n) : Prop where
  strict : StrictMono s
  node : ∀ u, view r h (P u) = Clusters.node M u
  edge : ∀ j, view r h (w j) = mark M j
  corner : ∀ i, view r h (center s i) = Clusters.corner i
  inside : ∀ j, core (w j)
  cover : ∀ u, covers n r h (S u)

lemma Frame.range_iff (f : Frame M S r h s P w) (pos : 0 < h) :
    p ∈ range w ↔ view r h p ∈ range (mark M) := by
  constructor
  · rintro ⟨j,rfl⟩
    exact ⟨_,(f.edge j).symm⟩
  rintro ⟨j,k⟩
  exact ⟨j,view.unique pos (by rw [f.edge,k,dist_self]; exact pos)⟩

lemma Frame.assign (f : Frame M S r h s P w) (pos : 0 < h) (i j) :
    center s i = w j ↔ M (.inr j) = some i := by
  rw [← corner.mark,← f.corner,← f.edge]
  exact ⟨congrArg _,fun e ↦ view.unique pos (by rw [e,dist_self]; exact pos)⟩

lemma avoidsNeighbors (k : Unique M) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ (n : ℕ) (r : ℝ) (w : Fin e → Vertex n),
      (∀ j, view r h (w j) = mark M j) → ∀ j q, bridge {q} {w j} → q ∉ range w := by
  have small : ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ i j, i ≠ j → h < dist (mark M i) (mark M j) := by
    refine eventually_all.mpr fun i ↦ eventually_all.mpr fun j ↦ ?_
    by_cases e : i = j
    · exact Eventually.of_forall fun _ n ↦ (n e).elim
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (dist_pos.mpr
      (fun v ↦ e (mark.inj k v))))] with h l _
    exact l
  filter_upwards [small,self_mem_nhdsWithin] with h l pos n r w eq j q b m
  obtain ⟨i,rfl⟩ := m
  have ne : i ≠ j := fun e ↦ b.ne (congrArg w e)
  have a := b.dist (r:=r) (show 0 < h from pos)
  rw [eq,eq] at a
  exact (l i j ne).not_ge a

lemma Scene.pair (t : Scene a b M o S) (u v) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ n r (w : Fin e → Vertex n), (∀ j, view r h (w j) = mark M j) →
      ∀ p ∈ pixels n r h (S u), p ∈ pixels n r h (S v) → p ∉ range w → u = v := by
  by_cases eq : u = v
  · exact Eventually.of_forall fun _ _ _ _ _ _ _ _ _ ↦ eq
  have cap (x) (hx : x ∈ S u ∩ S v) :
      ∀ᶠ z : XY × XY in 𝓝 (x,x), z ∈ S u ×ˢ S v → capture (range (mark M)) z := by
    obtain ⟨j,rfl⟩ := t.meet _ _ eq hx
    have k := t.right j
    have l := t.left j
    rw [delta_turn] at k
    rcases t.inc j u hx.1 with rfl|rfl <;> rcases t.inc j v hx.2 with rfl|rfl
    · exact (eq rfl).elim
    · exact l.cross k (mem_range_self _)
    · apply k.cross _ (mem_range_self _)
      rwa [neg_neg]
    exact (eq rfl).elim
  filter_upwards [pairGap (t.compact u) (t.compact v) cap,self_mem_nhdsWithin]
    with h test pos n r w pin p m l off
  obtain ⟨_,⟨j,rfl⟩,d⟩ := test _ m l
  have e : w j = p := view.unique (show 0 < h from pos) (by
    rw [pin]; exact (mem_closedBall.mp d).trans_lt (half_lt_self pos))
  exact (off ⟨j,e⟩).elim

end Clusters

end GroupOptimization.GeneralDeltaIP.Astra.Disk
