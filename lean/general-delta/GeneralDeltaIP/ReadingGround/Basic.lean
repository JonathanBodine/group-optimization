import GeneralDeltaChallenges.ReadingWire
import GeneralDeltaIP.ReadingBox.Results

/-! # Signed differences and paths to fixed literals -/

namespace GroupOptimization.GeneralDeltaIP.Gain.Reading

open Matrix
open Stable.Box (act atLit)
open scoped Classical

theorem integralRead : IntegralRead := by
  intro N m A P x e
  change A e ⬝ᵥ x = readAt x (P.first e) - readAt x (rev (P.second e))
  have form := P.row e
  generalize P.first e = u, P.second e = v, A e = a at form ⊢
  cases form with
  | zero => simp [readAt, rev]
  | one i => simp [unit_dot, readAt, rev]
  | two i j _ =>
    rw [add_dotProduct, unit_dot, unit_dot]
    cases h : j.2 <;> simp [readAt, rev, flip, atLit, act, h, sub_eq_add_neg]

namespace Paths

variable {V : Type} {N : ℕ} {D : Wiring V N} {u v : V} {k : ℕ}

private theorem reverse_link {i : Fin N} (edge : D.Link i u v) :
    D.Link i (D.rev u) (D.rev v) := by
  rcases edge with (⟨rfl,rfl⟩|⟨rfl,rfl⟩)|(⟨rfl,rfl⟩|⟨rfl,rfl⟩)
  · exact .inr (.inr ⟨rfl,rfl⟩)
  · exact .inr (.inl ⟨(D.inv _).symm,(D.inv _).symm⟩)
  · exact .inl (.inr ⟨rfl,rfl⟩)
  · exact .inl (.inl ⟨(D.inv _).symm,(D.inv _).symm⟩)

theorem reverse_path (p : D.Rooted k v) : D.Rooted k (D.rev v) := by
  induction p with
  | root fixed => exact .root (congrArg D.rev fixed)
  | step edge _ ih => exact .step (reverse_link edge) ih

def anchored (D : Wiring V N) (v : V) := ∃ k, D.Rooted k v

theorem reverse (D : Wiring V N) (v : V) : anchored D (D.rev v) ↔ anchored D v := by
  constructor
  · rintro ⟨k,p⟩
    exact ⟨k, by simpa only [D.inv v] using reverse_path p⟩
  rintro ⟨k,p⟩
  exact ⟨k, reverse_path p⟩

theorem along (D : Wiring V N) (i : Fin N) :
    anchored D (D.dst i) ↔ anchored D (D.src i) := by
  have link : D.Link i (D.src i) (D.dst i) := .inl (.inl ⟨rfl,rfl⟩)
  constructor
  · rintro ⟨k,p⟩
    exact ⟨k + 1, .step link p⟩
  rintro ⟨k,p⟩
  exact ⟨k + 1, .step (Or.symm link) p⟩

end Paths

end GroupOptimization.GeneralDeltaIP.Gain.Reading
