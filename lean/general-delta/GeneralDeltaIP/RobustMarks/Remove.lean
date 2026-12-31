import GeneralDeltaChallenges.RobustMarks
import GeneralDeltaIP.CriticalLift.Sites
import GeneralDeltaIP.Mirror.Packing

/-! # Removing all cluster members met on a physical path -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow

open Finset Matrix Module Cap
open scoped Classical

open Packing BrambleWall DirectedPaths

variable {I V : Type} {f : I → Dart V}
    {R H X : Finset V} {S T : Finset (State V)} {x y : State V} {k t : ℕ}
variable {L : List (State V)} {B : Finset (Finset (State V))}

theorem mate_cases (e : x.1 = y.1) : x = y ∨ x = mate y := by
  obtain ⟨u,a⟩ := x
  obtain ⟨v,b⟩ := y
  change u = v at e
  subst v
  cases a <;> cases b <;> simp [mate]

theorem stable_full (stable : ∀ x ∈ S, mate x ∈ S) (hx : x.1 ∈ sites S) : x ∈ S := by
  obtain ⟨y,hy,eq⟩ := mem_image.mp hx
  rcases mate_cases eq.symm with rfl|rfl
  · exact hy
  exact stable y hy

theorem Trail.used_sub (h : Trail f R L) : used L ⊆ R := by
  intro v hv
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
  exact h.2.2 _ hx

theorem Trail.enlarge (h : Trail f H L) (le : H ⊆ R) : Trail f R L :=
  ⟨h.1,h.2.1,fun x hx ↦ le (h.2.2 x hx)⟩

theorem Cluster.avoid (cluster : Cluster f R B) (L : List (State V)) :
    Cluster f (R \ used L) (B \ touched B L) := by
  refine ⟨fun S h ↦ cluster.strong S (mem_sdiff.mp h).1,?_,
    fun S h ↦ cluster.stable S (mem_sdiff.mp h).1⟩
  intro S h v hv
  obtain ⟨mem,out⟩ := mem_sdiff.mp h
  refine mem_sdiff.mpr ⟨cluster.inside S mem hv,?_⟩
  intro seen
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp seen)
  exact out (mem_filter.mpr ⟨mem,x,hx,stable_full (cluster.stable S mem) hv⟩)

theorem Eludes.rest {A : Finset (Finset (State V))} (h : Eludes B (t+k))
    (small : ¬ Eludes A t) : Eludes (B \ A) k := by
  unfold Eludes at small
  push Not at small
  obtain ⟨X,hx,hit⟩ := small
  intro Y hy
  obtain ⟨S,hs,free⟩ := h (X ∪ Y) ((card_union_le ..).trans (Nat.add_le_add hx hy))
  obtain ⟨dx,dy⟩ := disjoint_union_right.mp free
  exact ⟨S,mem_sdiff.mpr ⟨hs,fun a ↦ hit S a dx⟩,dy⟩

end GroupOptimization.GeneralDeltaIP.Flow
