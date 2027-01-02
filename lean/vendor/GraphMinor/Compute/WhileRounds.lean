-- Trimmed from upstream commit 6b9cb9dd for this release.
module

public import GraphMinor.Compute.Basic

/-!
# Loops run round by round, and a loop rule with a potential

A program whose main part is one `while` loop is often proved correct one stretch of rounds at a
time: a recursive algorithm run with an explicit stack is such a program, and the stretch of rounds
that solves one recursive call is proved by induction on the calls. `Rounds w cond body s s' t`
says that some number of rounds of the loop `while cond do body`, each one starting in a state
where `cond` holds, lead from `s` to `s'` in `t` steps in all. Stretches compose (`Rounds.trans`),
and a stretch followed by a run of the loop is a run of the loop (`Exec.while_of_rounds`).

`Exec.while_pot` is the loop rule with a potential on ghost data: if each round costs at most the
drop of the potential, the whole loop costs at most the potential at the start.

`Exec.arrs_lt` says that a run keeps every entry of an array below `2 ^ w`, if it was so at the
start: the machine writes only words.
-/

@[expose] public section

namespace GraphMinor.Compute


/-- **A loop rule with a potential.** The invariant `I g s` and the potential `Φ g` depend on
ghost data `g`. If, from every state of the invariant where `cond` holds, the body leads to a state
of the invariant and the round (the test and the body) costs at most the drop of the potential,
then the loop stops in a state of the invariant where `cond` fails, and it costs at most the
potential at the start plus one last test. -/
theorem Exec.while_pot {w : ℕ} {α : Type*} {cond : Expr} {body : Cmd} (I : α → State → Prop)
    (Φ : α → ℕ)
    (hround : ∀ g s, I g s → ∃ v, cond.eval w s = some v ∧ (v ≠ 0 →
      ∃ g' s' t, Exec w body s s' t ∧ I g' s' ∧ cond.cost + t + Φ g' ≤ Φ g)) :
    ∀ g s, I g s → ∃ g' s' t, Exec w (.while cond body) s s' t ∧ I g' s' ∧
      cond.eval w s' = some 0 ∧ t + Φ g' ≤ Φ g + cond.cost := by
  intro g
  induction hk : Φ g using Nat.strong_induction_on generalizing g with
  | _ k ih =>
    intro s hs
    obtain ⟨v, hv, hstep⟩ := hround g s hs
    by_cases hv0 : v = 0
    · subst hv0
      exact ⟨g, s, _, .while_false hv, hs, hv, by omega⟩
    · obtain ⟨g', s', t, hex, hI', hle⟩ := hstep hv0
      have ht := hex.time_pos
      obtain ⟨g'', s'', t', hex', hI'', hc'', hle'⟩ := ih (Φ g') (by omega) g' rfl s' hI'
      exact ⟨g'', s'', _, .while_true hv hv0 hex hex', hI'', hc'', by omega⟩

end GraphMinor.Compute
