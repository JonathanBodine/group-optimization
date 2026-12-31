import GeneralDeltaChallenges.BlocksTable
import GeneralDeltaIP.BlocksTile.Results

/-! # Tiling by consecutive blocks with a private spoke contact in each -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Blocks

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Scenery Rooms Rectangle LiftGrid

variable {E V : Type} {G : Scene E V} {o : V} {P Q : ℕ → ℕ → Set V}
  {h n m k r i j l w x y u v : ℕ} {L A B X Y S T : Set V}

variable {b : ℕ}

theorem gap (b w i : ℕ) : last b w i + 1 = pos b w (i+1) := by
  simp only [last,pos,Nat.mul_succ]
  omega

theorem before (b w : ℕ) {i j : ℕ} (h : i < j) : last b w i < pos b w j := by
  rw [← Nat.succ_le_iff,Nat.succ_eq_add_one,gap]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ h) _

theorem tableExists : TableExists := by
  intro E V G o L P r w ground n b hb big
  have endAt (i) (hi : i ≤ n) : last b w i < r := by
    unfold last pos at big ⊢
    have le := Nat.mul_le_mul_left (w+5) hi
    omega
  have all (i j : ℕ) : ∃ B, i ≤ n → j ≤ n →
      Tile G o P r (pos b w i) (pos b w j) (last b w i) (last b w j) B := by
    by_cases h : i ≤ n ∧ j ≤ n
    · have fit : Fits r (pos b w i) (pos b w j) (last b w i) (last b w j) := by
        refine ⟨?_,?_,?_,?_,endAt _ h.1,endAt _ h.2⟩ <;> simp only [last,pos] <;> omega
      obtain ⟨B,ok⟩ := make ground fit le_rfl le_rfl
      exact ⟨B,fun _ _ ↦ ok⟩
    exact ⟨∅,fun hi hj ↦ (h ⟨hi,hj⟩).elim⟩
  choose Q hQ using all
  exact ⟨Q,⟨hQ⟩⟩

theorem tableLayout : TableLayout := by
  intro E V G o L P r w ground n b Q tab
  have contain (i j) (hi : i ≤ n) (hj : j ≤ n) {x y : ℕ} (hx : pos b w i ≤ x)
      (hx' : x ≤ last b w i) (hy : pos b w j ≤ y) (hy' : y ≤ last b w j) : P x y ⊆ Q i j :=
    fun _ hw ↦ (tab.tile i j hi hj).contain ⟨x,y,hx,hx',hy,hy',hw⟩
  have le (i) : pos b w i ≤ last b w i := by unfold last; omega
  refine ⟨?_,fun i j hi hj ↦ (tab.tile i j hi hj).tied,?_,?_,?_⟩
  · intro i j hi hj
    obtain ⟨x,hx,_⟩ := (tab.tile i j hi hj).spoke
    exact ⟨x,hx⟩
  · intro i j s t hi hj hs ht x hx hy
    have good : ¬ Rectangle.apart (pos b w i) (pos b w j) (last b w i) (last b w j)
        (pos b w s) (pos b w t) (last b w s) (last b w t) :=
      fun h ↦ Set.disjoint_left.mp
        (apart_ok ground (tab.tile i j hi hj) (tab.tile s t hs ht) h) hx hy
    exact ⟨le_antisymm (le_of_not_gt fun h ↦ good (.inr (.inr (.inl (before b w h)))))
      (le_of_not_gt fun h ↦ good (.inl (before b w h))),
      le_antisymm (le_of_not_gt fun h ↦ good (.inr (.inr (.inr (before b w h)))))
        (le_of_not_gt fun h ↦ good (.inr (.inl (before b w h))))⟩
  · intro i j hi hj
    obtain ⟨_,_,_,_,hx,hy⟩ := (tab.tile i j hi.le hj).fits
    have step := ground.layout.across _ _ hx ((le j).trans hy.le)
    rw [gap] at step
    obtain ⟨x,hx',y,hy',adj⟩ := step
    exact ⟨x,contain i j hi.le hj (le i) le_rfl le_rfl (le j) hx',
      y,contain (i+1) j hi hj le_rfl (le _) le_rfl (le _) hy',adj⟩
  intro i j hi hj
  obtain ⟨_,_,_,_,hx,hy⟩ := (tab.tile i j hi hj.le).fits
  have step := ground.layout.along _ _ ((le i).trans hx.le) hy
  rw [gap] at step
  obtain ⟨x,hx',y,hy',adj⟩ := step
  exact ⟨x,contain i j hi hj.le le_rfl (le i) (le j) le_rfl hx',
    y,contain i (j+1) hi hj le_rfl (le _) le_rfl (le _) hy',adj⟩

end GroupOptimization.GeneralDeltaIP.Blocks
