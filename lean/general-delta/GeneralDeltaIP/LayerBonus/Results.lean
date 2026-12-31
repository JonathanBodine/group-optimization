import GeneralDeltaIP.LayerBonus.Code

/-! # Reading signed literals and preserving balanced regions -/

namespace GroupOptimization.GeneralDeltaIP.Terrain.Sorted

open Finset Stable Gain.Reading
open scoped Classical

variable {n s : ℕ}

theorem place_roundAt (A : Placement n) (y : Fin n → ℤ) (b : Fin n → Bool) :
    place A (roundAt y b) = choice A y (localBits A b) := by
  funext j
  cases h : A j with
  | none => simp [choice, place, localBits, h]
  | some a =>
    obtain ⟨v, sign⟩ := a
    cases sign <;> cases hb : b v <;>
      simp [choice, place, localBits, roundAt, Box.act, h, hb] <;> omega

private theorem earned (A : Placement n) (j : Fin Cubic.h) (b : Fin n → Bool) :
    Cubic.earns (localBits A b) j ↔ ¬ dead A j ∧ ∀ v, ¬ conflict A j (v, b v) := by
  have sign : ∀ a d g : Bool, (d == a) = g ↔ a ≠ (if g then !d else d) := by decide
  constructor
  · intro earn
    constructor
    · rintro ⟨pos, k, used, ground⟩
      have := earn k used
      simp [localBits, ground, pos] at this
    · rintro v ⟨k, used, bad⟩
      have ok := earn k used
      rw [localBits, bad] at ok
      exact (sign _ _ _).mp ok rfl
  · rintro ⟨live, paid⟩ k used
    cases h : A k with
    | none =>
      have : Cubic.goal j ≠ true := fun yes ↦ live ⟨yes, k, used, h⟩
      simp [localBits, h, this]
    | some a =>
      obtain ⟨v, s⟩ := a
      rw [localBits, h]
      apply (sign s (b v) _).mpr
      exact fun eq ↦ paid v ⟨k, used, by simpa [eq] using h⟩

private theorem scheme_score (A : Fin s → Placement n) (w : Fin s → Fin Cubic.h → ℤ)
    (b : Fin n → Bool) : Bonus.score (layerScheme A w) b =
      ∑ i, ∑ j, if Cubic.earns (localBits (A i) b) j then w i j else 0 := by
  unfold Bonus.score
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  refine sum_congr rfl (fun i _ ↦ sum_congr rfl (fun j _ ↦ ?_))
  simp only [Bonus.paid, layerScheme, Equiv.symm_apply_apply, earned]
  split_ifs <;> tauto

private theorem opposite (v : Fin n) (a : Bool) : -unit (v,a) = unit (v,!a) := by
  funext i
  cases a <;> by_cases h : i = v <;> simp [unit, Box.act, h]

/-- Distinct literal positions in a placed triple have a physical row
for their signed difference. The physical ban uses the opposite sign
at its second endpoint. -/
private theorem local_color {M : Matrix (Fin (s * 3)) (Fin n) ℤ}
    {A : Placement n} {i : Fin s} (placed : Terminals.Placed (Terminals.rows M i) A)
    {S : Finset (Fin n)} {c : Fin n → Bool}
    (bal : ∀ x y : Clause.Literal (Fin n), x.1 ∈ S → y.1 ∈ S →
      (physical M).ban x y → (c x.1 == x.2) ≠ (c y.1 == y.2))
    {x y : Clause.Literal (Fin n)} (hx : x.1 ∈ S) (hy : y.1 ∈ S)
    {j : Fin Cubic.h} (p : conflict A j x) (q : conflict A j y) :
    (c x.1 == x.2) = (c y.1 == y.2) := by
  obtain ⟨k, _, left⟩ := p
  obtain ⟨l, _, right⟩ := q
  by_cases same : x.1 = y.1
  · rw [same] at left ⊢
    have eq := placed.same left right
    cases h : Cubic.goal j <;> simp [h] at eq <;> rw [eq]
  let a := if Cubic.goal j then !x.2 else x.2
  let b := if Cubic.goal j then !y.2 else y.2
  obtain ⟨u, row⟩ := placed.physical left right same
  have ban : (physical M).ban (x.1,a) (y.1,!b) := by
    refine ⟨same, ?_⟩
    rw [← opposite, ← sub_eq_add_neg]
    let r := (Shore.ports s).symm (.inl (i,u))
    rcases row with h | h
    · exact ⟨(r,true), h.symm⟩
    · exact ⟨(r,false), h.symm⟩
  have test : ∀ d e v w g : Bool,
      (d == (if g then !v else v)) ≠ (e == !(if g then !w else w)) →
        (d == v) = (e == w) := by decide
  exact test _ _ _ _ (Cubic.goal j) (bal (x.1,a) (y.1,!b) hx hy ban)

theorem layerBonus : LayerBonus := by
  rintro n s r A w ⟨M, pack, placed⟩ nn
  refine ⟨?_, ?_, scheme_score A w⟩
  · intro u
    simp only [layerScheme]
    split
    · exact le_rfl
    exact nn _ _
  intro k B apart bad
  apply pack B apart
  intro i balanced
  obtain ⟨c, bal⟩ := balanced
  apply bad i
  refine ⟨c, ?_⟩
  intro u x y hx hy p q
  obtain ⟨⟨v, j⟩, rfl⟩ := finProdFinEquiv.surjective u
  simp only [layerScheme, Equiv.symm_apply_apply] at p q
  exact local_color (placed v) bal hx hy p q

end GroupOptimization.GeneralDeltaIP.Terrain.Sorted
