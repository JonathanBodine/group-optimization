import GeneralDeltaIP.Triangular.Pairing

/-!
# Attainment of the maximum and minimum triangular lengths

The cycles at distinct positions must differ by the two tests against the
later cocycle. This bounds all lengths on a finite ground set. Conversely,
a binary basis always has an integral representative, so the minimum over
lifts is nonempty as well.
-/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Triangular

open Matrix Module Submodule

variable {ι : Type} [Fintype ι] {r k : ℕ} {A : Matrix (Fin r) ι ℤ}
  {U : Submodule (ZMod 2) (ι → ZMod 2)} {x : Fin k → ι → ZMod 2} {t : Fin k → Fin r → ZMod 2}

theorem IsList.injective (h : IsList A x t) : Function.Injective x := by
  intro i j he
  rcases lt_trichotomy i j with hij | hij | hij
  · exact False.elim (h.diagonal j (he ▸ h.upper i j hij))
  · exact hij
  · exact False.elim (h.diagonal i (he.symm ▸ h.upper j i hij))

private theorem lengths_bdd (A : Matrix (Fin r) ι ℤ) :
    BddAbove {k : ℕ | ∃ x : Fin k → ι → ZMod 2, ∃ t, IsList A x t} := by
  classical
  refine ⟨Fintype.card (ι → ZMod 2), ?_⟩
  rintro k ⟨x, t, h⟩
  simpa using Fintype.card_le_of_injective x h.injective

theorem IsList.le_maxLength (h : IsList A x t) : k ≤ maxLength A :=
  le_csSup (lengths_bdd A) ⟨x, t, h⟩

theorem exists_longest (A : Matrix (Fin r) ι ℤ) :
    ∃ x : Fin (maxLength A) → ι → ZMod 2, ∃ t, IsList A x t := by
  have hn : {k : ℕ | ∃ x : Fin k → ι → ZMod 2, ∃ t, IsList A x t}.Nonempty :=
    ⟨0, Fin.elim0, Fin.elim0, by constructor <;> intro i <;> exact i.elim0⟩
  exact Nat.sSup_mem hn (lengths_bdd A)

theorem exists_lift (U : Submodule (ZMod 2) (ι → ZMod 2)) :
    ∃ (r : ℕ) (A : Matrix (Fin r) ι ℤ), Lifts A U := by
  let b := finBasis (ZMod 2) U
  let A := Matrix.of fun i => digits (b i).val
  have he : (A.map (Int.castRingHom (ZMod 2))).row = U.subtype ∘ b := by
    funext i e
    exact cast_digits (b i).val e
  refine ⟨_, A, ?_, ?_⟩
  · rw [he]
    exact b.linearIndependent.map' _ (LinearMap.ker_eq_bot.mpr U.subtype_injective)
  · rw [Binary.rowSpace, he, Set.range_comp, ← map_span, Basis.span_eq, map_subtype_top]

theorem exists_optimal (U : Submodule (ZMod 2) (ι → ZMod 2)) :
    ∃ (r : ℕ) (A : Matrix (Fin r) ι ℤ), Lifts A U ∧ maxLength A = tau U := by
  obtain ⟨r, A, hA⟩ := exists_lift U
  have hn : {m : ℕ | ∃ (r : ℕ) (A : Matrix (Fin r) ι ℤ), Lifts A U ∧ maxLength A = m}.Nonempty :=
    ⟨_, r, A, hA, rfl⟩
  exact Nat.sInf_mem hn

theorem Lifts.tau_le (h : Lifts A U) : tau U ≤ maxLength A :=
  Nat.sInf_le (s := {m : ℕ | ∃ (r : ℕ) (A : Matrix (Fin r) ι ℤ), Lifts A U ∧ maxLength A = m})
    ⟨r, A, h, rfl⟩

theorem tau_le_iff {m : ℕ} : tau U ≤ m ↔
    ∃ (r : ℕ) (A : Matrix (Fin r) ι ℤ), Lifts A U ∧ maxLength A ≤ m := by
  obtain ⟨r, A, hA, he⟩ := exists_optimal U
  exact ⟨fun h => ⟨r, A, hA, he.trans_le h⟩, fun ⟨_, _, hB, hb⟩ => hB.tau_le.trans hb⟩

/-- Vanishing of the pairing throughout its domain is the zero-length case. -/
theorem maxLength_eq_zero_iff : maxLength A = 0 ↔
    ∀ u ∈ Binary.dual (Binary.rowSpace A), ∀ s, Apart u (cocycle A s) → pairing A u s = 0 := by
  constructor
  · intro hz u hu s hd
    by_contra hn
    have h : IsList A (fun _ : Fin 1 => u) (fun _ => s) :=
      ⟨fun _ => hu, fun _ _ _ => hd, fun _ => hn, fun i j hij => by omega⟩
    have := h.le_maxLength
    omega
  · intro h
    obtain ⟨x, t, hl⟩ := exists_longest A
    by_contra hn
    let i : Fin (maxLength A) := ⟨0, Nat.pos_of_ne_zero hn⟩
    exact hl.diagonal i (h _ (hl.cycle i) _ (hl.apart i i le_rfl))

end GroupOptimization.GeneralDeltaIP.Triangular
