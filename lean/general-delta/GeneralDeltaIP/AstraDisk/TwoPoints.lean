import GeneralDeltaChallenges.AstraDiskTwo
import GeneralDeltaIP.AstraDisk.Digitize

/-! # Choosing the cut and the two sides of each edge -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Function Filter Topology Metric Grid
open scoped Classical

namespace Clusters

variable {n c v e : ℕ} {M : Marking c v e} {a b : Fin e → Fin v}
    {S : Fin v → Set XY} {o : Directions e} {r h : ℝ} {x y z : XY}
    {p q : Vertex n} {A B : Set XY} {i : Bool × Bool}

lemma cutPair (p q : Vertex n) : ∃ z : Bool × Bool, ∃ t : ℕ, p ≠ q →
    low z t p ∧ ¬ low z t q := by
  by_cases e : p = q
  · exact ⟨(false,false),0,fun k ↦ (k e).elim⟩
  obtain ⟨i,w⟩ := not_forall.mp (fun u ↦ e (coord_ext u))
  rcases lt_or_gt_of_ne w with a|a
  · exact ⟨(i,true),coord i p,fun _ ↦ ⟨by simp [low],by simp [low,a]⟩⟩
  exact ⟨(i,false),coord i q,fun _ ↦ ⟨by simp [low,a],by simp [low]⟩⟩

end Clusters

open Clusters

theorem twoPointClusters : TwoPointClusters := by
  intro c hc
  obtain ⟨k,hk,route⟩ := markedClusters c hc
  refine ⟨k,hk,?_⟩
  intro n hn X hx g hg v e hv he a b h M k l r t
  choose d cut s using fun j ↦ cutPair (l j) (r j)
  obtain ⟨A,u,w,z,m⟩ := route n hn X hx g hg v e hv he a b h M k d cut
  refine ⟨A,u,w,z,?_⟩
  intro p hp i
  rw [m p hp,prescribed]
  refine or_congr_right (exists_congr fun j ↦ and_congr_right fun eq ↦ ?_)
  obtain ⟨ne,f⟩ := t j _ eq
  obtain ⟨a',b'⟩ := s j ne
  have hit : p ∈ ({l j,r j} : Set _) := f.le ⟨hp,rfl⟩
  change (low (d j) (cut j) p ∧ i = a j) ∨ (¬low (d j) (cut j) p ∧ i = b j) ↔ _
  rcases mem_insert_iff.mp hit with e|e
  · rw [e]
    simp [a',ne]
  rw [mem_singleton_iff.mp e]
  simp [b',Ne.symm ne]

end GroupOptimization.GeneralDeltaIP.Astra.Disk
