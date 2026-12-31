import GeneralDeltaChallenges.SlotList
import GeneralDeltaIP.SlotRoster.Results
import GroupOptimization.Tape.Tables

/-! # Splitting advice into fixed data, slot indices and mark indices -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PathSlots

open GroupSFM GroupSFM.Machine Graphic.Grid
open scoped Classical

namespace RosterData

variable {s m k : ℕ}

abbrev Mode (k : ℕ) := Finset (Fin k) → (Fin k → Fin k) ×
  (Fin k → Finset (Pair k)) × (Fin k → Bool) × (Fin k → Finset (Pair k)) × (Fin k → Bool)

abbrev Row (k : ℕ) := Finset (Fin k) × Option (Fin k)

abbrev Mark (k : ℕ) := Finset (Fin k) × Option
  ((Fin k × Option Bool) ⊕ (Option (Fin k) × Pair k × Bool))

def build (w : Mode k) (x : Row k → Fin s) (y : Mark k → Fin m) : Guide s k m :=
  fun A ↦
    { lone := x (A,none)
      ties :=
        { cls := (w A).1
          root := fun u ↦ y (A,some (.inl (u,none)))
          used := (w A).2.1
          first := fun e ↦ y (A,some (.inr (none,e,false)))
          last := fun e ↦ y (A,some (.inr (none,e,true))) }
      o := y (A,none)
      base := fun u ↦ y (A,some (.inl (u,some false)))
      hint := fun u ↦
        { ref := x (A,some u)
          side := (w A).2.2.1 u
          pairs :=
            { meet := (w A).2.2.2.1 u
              a := fun e ↦ y (A,some (.inr (some u,e,false)))
              b := fun e ↦ y (A,some (.inr (some u,e,true))) }
          guess := y (A,some (.inl (u,some true)))
          fixed := (w A).2.2.2.2 u } }

theorem complete (G : Guide s k m) : ∃ w x y, build w x y = G := by
  let w : Mode k := fun A ↦ ((G A).ties.cls,(G A).ties.used,
    fun u ↦ ((G A).hint u).side,fun u ↦ ((G A).hint u).pairs.meet,fun u ↦ ((G A).hint u).fixed)
  let x : Row k → Fin s
    | (A,none) => (G A).lone
    | (A,some u) => ((G A).hint u).ref
  let y : Mark k → Fin m
    | (A,none) => (G A).o
    | (A,some (.inl (u,none))) => (G A).ties.root u
    | (A,some (.inl (u,some false))) => (G A).base u
    | (A,some (.inl (u,some true))) => ((G A).hint u).guess
    | (A,some (.inr (none,e,false))) => (G A).ties.first e
    | (A,some (.inr (none,e,true))) => (G A).ties.last e
    | (A,some (.inr (some u,e,false))) => ((G A).hint u).pairs.a e
    | (A,some (.inr (some u,e,true))) => ((G A).hint u).pairs.b e
  exact ⟨w,x,y,rfl⟩

private theorem bit {Ω : Type} (E : Env Ω) (b : Bool) : SP E (fun _ ↦ .bit b) := by
  cases b
  · exact Run.no E
  exact Run.yes E

theorem available {Ω : Type} {E : Env Ω} {s m : Ω → ℕ}
    (w : Mode k) {x : ∀ i, Row k → Fin (s i)} {y : ∀ i, Mark k → Fin (m i)}
    (hx : ∀ u, SP E (fun i ↦ .idx (x i u).val))
    (hy : ∀ u, SP E (fun i ↦ .idx (y i u).val)) (A : Finset (Fin k)) :
    Available E (fun i ↦ build w (x i) (y i) A) where
  lone := hx (A,none)
  cls u := Run.const E ((w A).1 u).val
  root u := hy (A,some (.inl (u,none)))
  used u e := bit E (decide (e ∈ (w A).2.1 u))
  first e := hy (A,some (.inr (none,e,false)))
  last e := hy (A,some (.inr (none,e,true)))
  origin := hy (A,none)
  base u := hy (A,some (.inl (u,some false)))
  ref u := hx (A,some u)
  side u := bit E ((w A).2.2.1 u)
  meet u e := bit E (decide (e ∈ (w A).2.2.2.1 u))
  left u e := hy (A,some (.inr (some u,e,false)))
  right u e := hy (A,some (.inr (some u,e,true)))
  guess u := hy (A,some (.inl (u,some true)))
  fixed u := bit E ((w A).2.2.2.2 u)

end RosterData

end GroupOptimization.GeneralDeltaIP.PathSlots
