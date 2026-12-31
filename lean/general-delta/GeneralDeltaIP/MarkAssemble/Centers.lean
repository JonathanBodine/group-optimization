import GeneralDeltaChallenges.MarkRoom
import GeneralDeltaIP.MarkTrack.Line

/-! # Isolation of the marked star centers in the fan -/

namespace GroupOptimization.GeneralDeltaIP.Mark.Assembling

open Finset Function
open scoped Classical

variable {ι C V : Type} [Fintype ι] [Fintype C]
    {G : Ends ι V} {cog : Bool} {e : C → Fin 3 → ι} {a : C → Fin 3 → V}
    {s d m n : ℕ} {q : Fin s → C} {π : Fin s → Equiv.Perm (Fin 3)}
    {l : Fin m → V} {W : Set V} {K : Fin s → Fin 3 → Set V} {f : Fin s → Fin 3 → ℕ}
    {r : Fin n → Fin 3 → Fin s} {Z : Fin n → Fin 3 → Set ℕ}
    {i k : Fin n} {t : Fin s} {u : V}

omit [Fintype ι] [Fintype C] in
theorem no_edge (star : IsStar G (e (q t)) u (a (q t))) {v : V} :
    ¬ Near G (off e q) v u := by
  rintro ⟨b,hb,meet⟩
  obtain ⟨j,eq⟩ := star.2.2.2 b meet.incident.2
  exact hb t j eq.symm

omit [Fintype ι] [Fintype C] in
theorem no_line (fan : Fan G e a s d m q π l W K f)
    (star : IsStar G (e (q t)) u (a (q t))) : u ∉ Set.range l := by
  have deg := fan.pos.degree
  have top := fan.pos.onLine t 1 (by omega)
  have lt := fan.pos.sorted t (by decide : (0 : Fin 3) < 1)
  have many : 2 ≤ m := by omega
  rintro ⟨i,rfl⟩
  by_cases h : i.val + 1 < m
  · exact no_edge star (fan.line.2 i ⟨_,h⟩ rfl).symm
  exact no_edge star (fan.line.2 ⟨i.val-1,by omega⟩ i (by simp; omega))

theorem different (net : Network G cog e a) (fan : Fan G e a s d m q π l W K f)
    (star : IsStar G (e (q t)) u (a (q t))) {b : Fin s} (ne : t ≠ b)
    (j : Fin 3) : ¬ Incident G (e (q b) j) u := by
  intro hit
  obtain ⟨k,eq⟩ := star.2.2.2 _ hit
  exact net.separate _ (mem_univ _) _ (mem_univ _) (fan.inj.ne ne) k j eq

theorem no_arm (net : Network G cog e a) (fan : Fan G e a s d m q π l W K f)
    (star : IsStar G (e (q t)) u (a (q t))) (b : Fin s) (j : Fin 3) : u ∉ K b j := by
  have ne : a (q b) (π b j) ≠ u := by
    by_cases eq : t = b
    · subst b
      exact star.2.1 _
    obtain ⟨_,⟨k,rfl⟩,hit⟩ :=
      (net.form (q b)).corner (Set.Subset.rfl : Set.range (e (q b)) ⊆ _) (π b j)
    intro same
    exact different net fan star eq k (same ▸ hit)
  intro hu
  exact fan.joined b j (· ≠ u) (fun _ _ _ _ edge _ h ↦ no_edge star (h ▸ edge))
    _ (fan.corner b j) ne u hu rfl

end GroupOptimization.GeneralDeltaIP.Mark.Assembling
