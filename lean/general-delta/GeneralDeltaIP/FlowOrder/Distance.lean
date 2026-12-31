import GeneralDeltaIP.FlowOrder.Space
import GroupOptimization.GroupConstrainedIP.Lemmas.FlowsWithThreeTerminalTables
import GeneralDeltaIP.BitPrograms.Results

/-! # Truncated shortest distances and gains from Paper II -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Orders

open Finset GainGraphs GroupSFM GroupSFM.Machine
open scoped Classical
open GroupConstrainedIP NetworkOpt WallAccess
open private coverByPairsOfBalls_aux_dist coverByPairsOfBalls_aux_distRun
  coverByPairsOfBalls_aux_attain coverByPairsOfBalls_aux_shorten coverByPairsOfBalls_aux_le
  partitionSubroutine_aux_forget cellSubroutine_aux_tag cellSubroutine_aux_route
  cellSubroutine_aux_tagRun from GroupOptimization.GroupConstrainedIP.Lemmas.FlowsWithThreeTerminalTables

variable {n e : ℕ} {G : Type} [AddCommGroup G] (D : Digraph G n e)
    (w : Fin e → ℚ) (h : 0 ≤ w)

def distance (x y : Fin n) :=
  coverByPairsOfBalls_aux_dist (partitionSubroutine_aux_forget D) w y n x

def gain (x y : Fin n) := cellSubroutine_aux_tag D w y n x

include h

omit [AddCommGroup G] in
theorem distance_le (x y) {l : List (Fin e)} (walk : Follows D x l y) :
    distance D w x y ≤ (l.map w).sum := by
  have f : Follows (partitionSubroutine_aux_forget D) x l y := by
    clear h
    induction l generalizing x with
    | nil => exact walk
    | cons i l ih => exact ⟨walk.1,ih _ walk.2⟩
  obtain ⟨r,hr,hn,hc⟩ := coverByPairsOfBalls_aux_shorten h f
  exact (coverByPairsOfBalls_aux_le hr _ (by simpa using hn.length_le_card)).trans hc

omit [AddCommGroup G] in
theorem distance_cap (x y) : distance D w x y ≤ 1 :=
  (coverByPairsOfBalls_aux_attain (D := partitionSubroutine_aux_forget D) h y n x).1

theorem route (x y) (lt : distance D w x y < 1) :
    ∃ p : Walk D, p.start = x ∧ p.finish = y ∧ (p.arcs.map w).sum ≤ distance D w x y ∧
      p.gain = gain D w x y := by
  obtain ⟨l,hf,hc,hg⟩ := cellSubroutine_aux_route D w y h n x lt
  exact ⟨⟨x,y,l,hf⟩,rfl,rfl,hc,hg⟩

theorem distance_nn (x y) : 0 ≤ distance D w x y := by
  by_cases b : distance D w x y < 1
  · obtain ⟨p,_,_,le,_⟩ := route D w h x y b
    exact (Toll.sum_nonneg (fun i ↦ h i) _).trans le
  linarith

def metric (h : 0 ≤ w) : Space n where
  dist := distance D w
  self x := le_antisymm (distance_le D w h x x (l := []) rfl) (distance_nn D w h x x)
  nn := distance_nn D w h
  tri x y z := by
    by_cases b : distance D w x y + distance D w y z < 1
    · have h₁ : distance D w x y < 1 := by linarith [distance_nn D w h y z]
      have h₂ : distance D w y z < 1 := by linarith [distance_nn D w h x y]
      obtain ⟨l,f,le,_⟩ := cellSubroutine_aux_route D w y h n x h₁
      obtain ⟨r,g,le',_⟩ := cellSubroutine_aux_route D w z h n y h₂
      refine (distance_le D w h _ _ (l := l ++ r)
        ((follows_append ..).mpr ⟨_,f,g⟩)).trans ?_
      rw [List.map_append,List.sum_append]
      exact add_le_add le le'
    exact (distance_cap D w h x z).trans (not_lt.mp b)
end GroupOptimization.GeneralDeltaIP.Flow.Orders
