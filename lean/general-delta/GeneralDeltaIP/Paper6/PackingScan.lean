import GeneralDeltaIP.Paper6.PackingThin
import GeneralDeltaIP.PeelCode.Path

/-! # A deletion scan for one odd cycle inside a parity path -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.OddPacking

open Finset Stable GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical


section

variable {W : Type} (L : Stable.Numbering W) (P : Finset (W × W) → Prop)
    (D : Finset (W × W))

def scan : ℕ → Finset (W × W)
  | 0 => D
  | k+1 =>
    let F := scan k
    if h : k < (L.prod L).n then
      let B := F.erase ((L.prod L).e ⟨k,h⟩)
      if P B then B else F
    else F

theorem decreasing : Antitone (scan L P D) := by
  apply antitone_nat_of_succ_le
  intro k
  rw [scan]
  dsimp only
  split
  · split
    · exact erase_subset _ _
    exact le_rfl
  exact le_rfl

theorem retained (path : P D) (k : ℕ) : P (scan L P D k) := by
  induction k with
  | zero => exact path
  | succ k ih =>
    rw [scan]
    dsimp only
    split
    · split
      · assumption
      exact ih
    exact ih

theorem necessary (mono : Monotone P) (F : Finset (W × W))
    (sub : F ⊆ scan L P D (L.prod L).n) (h : P F) : scan L P D (L.prod L).n ⊆ F := by
  intro e mem
  by_contra bad
  obtain ⟨i, rfl⟩ := (L.prod L).e.surjective e
  have next := decreasing L P D i.isLt mem
  have early : P ((scan L P D i.val).erase ((L.prod L).e i)) := by
    apply mono _ h
    intro a ha
    exact mem_erase.mpr ⟨fun eq ↦ bad (eq ▸ ha), decreasing L P D i.isLt.le (sub ha)⟩
  change (L.prod L).e i ∈ scan L P D (i.val + 1) at next
  rw [scan] at next
  simp [i.isLt, early] at next

end

variable {V : Type} (L : Stable.Numbering V) (D : Arcs V)

def extract := scan L.node conflict D (L.node.prod L.node).n

theorem extract_sub : extract L D ⊆ D := decreasing L.node conflict D (Nat.zero_le _)

theorem extract_min (h : conflict D) : minimal (extract L D) := by
  refine ⟨retained L.node conflict D h _,necessary L.node conflict D ?_⟩
  rintro A B sub ⟨x,b,q⟩
  exact ⟨x,b,q.mono sub⟩

theorem extract_ok [Fintype V] (G : Stable.Graph V) (h : conflict D)
    (live : ∀ e ∈ D, arc G univ e.1 e.2) : (Item.mk true (extract L D)).valid G := by
  have a := extract_min L D h
  exact ⟨fun e he ↦ live e (extract_sub L D he),a.thin,a.unique⟩

end GroupOptimization.GeneralDeltaIP.Paper.S6.OddPacking
