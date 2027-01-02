import TrimodularIP.Compression.Instruction

/-!
# Padding a trace and bounding storage during the simulation
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.PriceReduction

open OAI.Optimization.LinearProgramming OracleSpec GroupSFM GroupSFM.Machine
open scoped Classical



variable {p : BitProgram} {o : Word → Word} {c d : p.Config} {k : ℕ}

def orbit (p : BitProgram) (o : Word → Word) (c : p.Config) : ℕ → p.Config
  | 0 => c
  | k+1 => advance p o (orbit p o c k)

theorem tick_first : orbit p o c (k+1) = orbit p o (advance p o c) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [orbit,ih]; rfl

theorem padded (h : p.Run (fun _ ↦ o) c k d) (hd : d.pc = none)
    {t : ℕ} (ht : k ≤ t) : orbit p o c t = d := by
  induction h generalizing t with
  | refl d =>
    induction t with
    | zero => rfl
    | succ t ih => rw [orbit,ih (Nat.zero_le _)]; simp [advance,hd,execute]
  | @step c c' c'' n j htick _ ih =>
    obtain ⟨hpos,heq⟩ := advance_tick htick
    cases t with
    | zero => omega
    | succ t => rw [tick_first,heq]; exact ih hd (by omega)

def Fits (c : p.Config) (b : ℕ) :=
  c.bufferRev.length ≤ b ∧ ∀ s, (c.store s).length ≤ b

theorem update_bound {b : ℕ} {s : Fin p.stackCount} {w : Word} (hc : Fits c b)
    (hw : w.length ≤ b+1) (t : Fin p.stackCount) :
    (Function.update c.store s w t).length ≤ b+1 := by
  by_cases h : t = s
  · simpa [h] using hw
  simpa [h] using (hc.2 t).trans (Nat.le_succ b)

theorem fits_step {b : ℕ} (hc : Fits c b) (hb : 1 ≤ b) (ho : ∀ w, (o w).length ≤ 2) :
    Fits (advance p o c) (b+1) := by
  have hh := hc.1.trans (Nat.le_succ b)
  have hs (s) := (hc.2 s).trans (Nat.le_succ b)
  unfold advance
  cases c.pc with
  | none => exact ⟨hh,hs⟩
  | some q =>
    rw [execute]
    cases p.instruction q (c.store (p.scan q)).head? with
    | jump | halt => exact ⟨hh,hs⟩
    | emit => exact ⟨Nat.succ_le_succ hc.1,hs⟩
    | push s t j => exact ⟨hh,update_bound hc (Nat.succ_le_succ (hc.2 s))⟩
    | pop s j => exact ⟨hh,update_bound hc (by simp; have := hc.2 s; omega)⟩
    | ask => exact ⟨Nat.zero_le _,update_bound hc ((ho _).trans (by omega))⟩

theorem fits_start (w : Word) (ho : ∀ w, (o w).length ≤ 2) (p : BitProgram) (j : ℕ) :
    Fits (orbit p o (p.initial w) j) (w.length+1+j) := by
  induction j with
  | zero =>
    refine ⟨Nat.zero_le _,fun s ↦ ?_⟩
    simp [orbit,BitProgram.initial]
    split <;> simp
  | succ j ih => exact fits_step (b := w.length+1+j) ih (by omega) ho

end GroupOptimization.TrimodularIP.PriceReduction
