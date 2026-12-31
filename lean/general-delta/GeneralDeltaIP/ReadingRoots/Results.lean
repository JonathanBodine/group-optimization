import GeneralDeltaChallenges.ReadingBuild

/-! # Propagation from grounded literals

If no row is usable, a row with one endpoint reached also has its other
endpoint reached. This property is insensitive to reversal of literals
and hence propagates along every rooted path.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain.Reading

open Matrix Finset
open Stable.Clause (Literal)
open Stable.Box (act)

variable {N m : ℕ}

private def covered (S : Finset (Fin m)) : Site m → Prop
  | none => True
  | some i => i.1 ∈ S

private theorem covered_rev (S : Finset (Fin m)) (u : Site m) :
    covered S (rev u) ↔ covered S u := by
  cases u <;> rfl

private theorem covered_ends (S : Finset (Fin m)) {u v : Site m} {a : Fin m → ℤ}
    (form : Form u v a)
    (closed : ∀ i, a i ≠ 0 → (∀ j, j ≠ i → a j ≠ 0 → j ∈ S) → i ∈ S) :
    covered S u ↔ covered S v := by
  cases form with
  | zero => rfl
  | one i =>
    refine ⟨fun _ ↦ trivial, fun _ ↦ closed i.1 ?_ ?_⟩
    · cases h : i.2 <;> simp [unit, act, h]
    intro j ne nz
    exact (nz (by simp [unit, ne])).elim
  | two i j ne =>
    constructor
    · intro hi
      apply closed j.1
      · cases h : j.2 <;> simp [unit, ne.symm, act, h]
      intro k kj nz
      by_cases ki : k = i.1
      · exact ki.symm ▸ (show i.1 ∈ S from hi)
      exact (nz (by simp [unit, kj, ki])).elim
    intro hj
    apply closed i.1
    · cases h : i.2 <;> simp [unit, ne, act, h]
    intro k ki nz
    by_cases kj : k = j.1
    · exact kj.symm ▸ (show j.1 ∈ S from hj)
    exact (nz (by simp [unit, ki, kj])).elim

theorem fromRoots : FromRoots := by
  intro m N A P r paths S proper
  by_contra stuck
  have ends (e : Fin N) : covered S (P.first e) ↔ covered S (P.second e) := by
    apply covered_ends S (P.row e)
    intro i nz rest
    by_contra out
    exact stuck ⟨i,e,out,nz,rest⟩
  have link {e : Fin N} {u v : Site m} (h : P.wire.Link e u v) :
      covered S u ↔ covered S v := by
    rcases h with (⟨rfl,rfl⟩|⟨rfl,rfl⟩)|(⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;>
      simp only [Drawing.wire, covered_rev] <;> first | exact ends e | exact (ends e).symm
  have reaches {k : ℕ} {u : Site m} (path : P.wire.Rooted k u) : covered S u := by
    induction path with
    | @root u fixed =>
      rcases u with _ | ⟨i,b⟩
      · trivial
      cases b <;> simp [Drawing.wire, rev, flip] at fixed
    | step edge _ ih => exact (link edge).mpr ih
  apply proper
  refine eq_univ_of_forall fun i ↦ ?_
  obtain ⟨_,_,path⟩ := paths (some (i,true))
  exact reaches path

private theorem simple_negate {v : Fin m → ℤ} (h : Simple v) : Simple (-v) := by
  have neg (i : Literal (Fin m)) : -unit i = unit (flip i) := by
    funext j
    by_cases eq : j = i.1 <;> cases b : i.2 <;> simp [unit, flip, act, b, eq]
  rcases h with rfl | ⟨i,rfl⟩ | ⟨i,j,ne,rfl⟩
  · exact .inl neg_zero
  · exact .inr (.inl ⟨flip i, neg i⟩)
  exact .inr (.inr ⟨flip i, flip j, ne, by rw [neg_add, neg, neg]⟩)

theorem simple_signs (A : Matrix (Fin N) (Fin m) ℤ) (h : ∀ e, Simple (A e)) :
    ∀ e, Simple (row A e) := by
  rintro ⟨e, _ | _⟩
  · exact simple_negate (h e)
  exact h e

end GroupOptimization.GeneralDeltaIP.Gain.Reading
