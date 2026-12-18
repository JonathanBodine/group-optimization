module

public import GroupOptimization.Local.PrimeMenus

/-!
# Local labels relative to an optimal choice

On the pattern of the optimum retain its chosen label, even when that
choice was paid. Use the free default on every other pattern. After the
paid patterns have been pinned, these choices are always available at the
original prices. Reverting any subset of the paid choices can only lower
their total cost. No uncrossing is used.
-/

@[expose] public section

noncomputable section

namespace GroupOptimization.Positive.Local.Menu

open Finset GroupOptimization.Positive.Local.Prime
open scoped Classical

variable {V G ι : Type*} [DecidableEq V] [AddCommGroup G]
variable {d p N : ℕ} {L D : Finset (Finset V)} {M : Menu V G ι d} {J B : Finset ι}
variable {f F : Finset V → ℝ} {X S : Finset V} {a : ι → G} {q : ι → ℝ} {r : G}

/-- Retain the chosen option when the table pattern stays unchanged. -/
def anchored (M : Menu V G ι d) (S : Finset V) (a : ι → G) (j : ι) (X : Finset V) :=
  if M.Same j X S then a j else M.defaultLabel j X

/-- Total label measured relative to the target. -/
def relative (M : Menu V G ι d) (J : Finset ι) (S : Finset V) (a : ι → G) (r : G)
    (X : Finset V) := M.base X - r + ∑ j ∈ J, M.anchored S a j X

theorem Minimum.relative_zero (hs : M.Minimum L J f r S a q) : M.relative J S a r S = 0 := by
  have he (j : ι) : M.anchored S a j S = a j := ite_eq_left (fun _ ↦ rfl)
  rw [relative, sub_add_eq_add_sub, ← hs.label, value]
  simp only [he, sub_self]

variable [Fact p.Prime]

/-- Relative labels on the additions or deletions family obey the same
filtered degree bound in either orientation. -/
theorem Admissible.relative_degree (h : M.Admissible L J) (H : Filtration p G N)
    (hd : 1 ≤ d) (hD : UnionInterClosed D) (h0 : ∅ ∈ D)
    {u : Finset V → Finset V} (hp : Pullback L D (-f) F u) :
    Budget H D d (fun X ↦ M.relative J S a r (u X)) := by
  have hm : Modular D (fun X ↦ M.base (u X) - r) := by
    intro X Y hx hy
    have hh := h.modular (hp.maps hx) (hp.maps hy)
    rw [sub_add_sub_comm, sub_add_sub_comm (M.base (u X))]
    rcases hp.pairs hx hy with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · rw [h₁, h₂, hh]
    rw [h₁, h₂, add_comm, hh]
  refine (Budget.modular hD h0 hd hm).add_sum (g := fun j X ↦ M.anchored S a j (u X)) ?_
  intro j hj
  refine ⟨M.chain j, fun i ↦ hp.ordered _ (h.ordered _ hj i), ?_⟩
  intro X hx Y hy he
  have hs : M.Same j (u X) (u Y) := fun i ↦ hp.traces hx hy _ (he i)
  have hr : M.Same j (u X) S ↔ M.Same j (u Y) S := ⟨hs.symm.trans, hs.trans⟩
  simp only [anchored, hr, (h.depends _ hj (hp.maps hx) (hp.maps hy) hs).1]

end GroupOptimization.Positive.Local.Menu
