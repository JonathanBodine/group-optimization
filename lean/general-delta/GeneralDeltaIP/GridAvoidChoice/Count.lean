import GeneralDeltaChallenges.GridCells

/-! # Avoiding forbidden entries in finite tuples

If every tuple fails, it can be recorded by a failing position, the
remaining tuple, and the index of one forbidden entry. Under the
cardinality hypothesis there are fewer records than tuples.
-/

namespace GroupOptimization.GeneralDeltaIP.Grid.Choice

open Function
open scoped Classical

variable {T : Type} [Fintype T] {n d : ℕ} {P : Set T}

def values (x : Fin n → P) : Set T := Set.range fun i ↦ (x i).val

omit [Fintype T] in
theorem count (x : Fin n → P) : (values x).ncard ≤ n := by
  unfold values
  rw [← Nat.card_coe_set_eq]
  exact (Nat.card_le_card_of_surjective (Set.rangeFactorization _)
    Set.rangeFactorization_surjective).trans_eq (Nat.card_fin _)

theorem avoid (bad : (Fin n → P) → Set T) (bound : ∀ y, (bad y).ncard ≤ d)
    (large : (n+1)*d < P.ncard) :
    ∃ x : Fin (n+1) → P, ∀ i, (x i).val ∉ bad (x ∘ i.succAbove) := by
  by_contra! no
  choose atPos fails using no
  have index (y : Fin n → P) : Nonempty (bad y ↪ Fin d) := by
    apply Embedding.nonempty_of_card_le
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    exact bound y
  let idx := fun y ↦ (index y).some
  have compat {u v : Fin n → P} (eq : u = v) (t : T) (hu : t ∈ bad u) (hv : t ∈ bad v) :
      idx u ⟨t,hu⟩ = idx v ⟨t,hv⟩ := by subst v; rfl
  let tag (i : Fin (n+1)) (x : Fin (n+1) → P) (h : (x i).val ∈ bad (x ∘ i.succAbove)) :=
    idx (x ∘ i.succAbove) ⟨(x i).val,h⟩
  have decode (i : Fin (n+1)) (x y : Fin (n+1) → P)
      (hx : (x i).val ∈ bad (x ∘ i.succAbove))
      (hy : (y i).val ∈ bad (y ∘ i.succAbove))
      (rest : x ∘ i.succAbove = y ∘ i.succAbove) (same : tag i x hx = tag i y hy) : x = y := by
    funext j
    by_cases eq : j = i
    · subst j
      have mem : (x i).val ∈ bad (y ∘ i.succAbove) := rest ▸ hx
      unfold tag at same
      rw [compat rest _ hx mem] at same
      have base := Subtype.ext_iff.mp ((idx _).injective same)
      exact Subtype.ext base
    obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq eq
    exact congrFun rest k
  let code (x : Fin (n+1) → P) :=
    (atPos x, x ∘ (atPos x).succAbove, tag (atPos x) x (fails x))
  have inj : Injective code := by
    intro x y eq
    have same : atPos x = atPos y := congrArg Prod.fst eq
    have mem : (x (atPos y)).val ∈ bad (x ∘ (atPos y).succAbove) := same ▸ fails x
    have reform : code x = (atPos y,x ∘ (atPos y).succAbove,tag (atPos y) x mem) := by
      simp only [code,same]
    rw [reform] at eq
    exact decode _ _ _ mem (fails y) (congrArg (fun v ↦ v.2.1) eq)
      (congrArg (fun v ↦ v.2.2) eq)
  have le := Fintype.card_le_of_injective code inj
  simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_prod, pow_succ] at le
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card] at large
  have pos : 0 < Fintype.card P := by omega
  exact (Nat.mul_lt_mul_of_pos_left large (pow_pos pos n)).not_ge
    (le.trans_eq (by ring))

end GroupOptimization.GeneralDeltaIP.Grid.Choice
