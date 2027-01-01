import GeneralDeltaIP.Paper3.CliqueTests
import GeneralDeltaIP.Paper3.CliqueBase

/-!
# Packing and covering after a matching contraction
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

open Binary Relations Block Clique Function GroupOptimization.GeneralDeltaIP.Flag
open Module (finrank)
open scoped Classical


namespace Kp

def Bound (k d : ℕ) : Prop :=
  ∀ {M E : Type} [Fintype M] [DecidableEq M] [Fintype E] (U : Space E) (A : Mat M E),
    Shows U A → Complete A → nonregularity U ≤ k → Covered A (fun _ ↦ True) d

variable {M E : Type} [Fintype M] [DecidableEq M] [Fintype E]
    {A : Mat M E} {U : Space E} {k d p : ℕ}

theorem packing (ih : Bound k d) (hp : p = 2^d)
    (shows : Shows U A) (full : Complete A)
    (budget : nonregularity U ≤ k+1) (c : E) (hc : radius p < wt (A.col c))
    (x : Fin (p+1) → E)
    (sep : ∀ i j, i ≠ j → radius p < wt (A.col (x i) + A.col (x j)) ∧
      radius p < wt (A.col (x i) + A.col (x j) + A.col c)) : False := by
  obtain ⟨m,big,far⟩ := match_tests _ hc (fun i ↦ A.col (x i)) sep
  obtain ⟨S,h1,h2⟩ := m.contract shows full
  have hb := center_flag U S
  have drop := step h1 h2 c big
  obtain ⟨h3,h4⟩ := erase_block h1 h2 (support (m.merge (A.col c)))
  obtain ⟨W,hr,hw⟩ := ih _ _ h3 h4 (by rw [colMap_col] at drop; omega)
  have cover (i : Fin (p+1)) :
      ∃ w : W, wt (m.read (A.col c) (A.col (x i)) + w.val) ≤ 2 := by
    obtain ⟨w,hw',hw''⟩ := hw (x i) trivial
    exact ⟨⟨w,hw'⟩,hw''⟩
  choose f close using cover
  have inj : Injective f := by
    intro i j h
    by_contra ne
    have b := far i j ne
    rw [map_add] at b
    have a := close i
    rw [h] at a
    have t := (through _ _ _).trans (Nat.add_le_add a (close j))
    omega
  have le := Fintype.card_le_of_injective f inj
  rw [Fintype.card_fin, Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card] at le
  have too := le.trans (Nat.pow_le_pow_right (by decide : 0 < 2) hr)
  omega

omit [Fintype M] [DecidableEq M] in
theorem cover_by_balls (c : E) (avoid : ∀ x : Fin (p+1) → E,
    (∀ i j, i ≠ j → radius p < wt (A.col (x i) + A.col (x j)) ∧
      radius p < wt (A.col (x i) + A.col (x j) + A.col c)) → False) :
    ∃ D : Finset E, D.card ≤ p ∧ ∀ e, ∃ d ∈ D, wt (A.col e + A.col d) ≤ radius p ∨
      wt (A.col e + (A.col d + A.col c)) ≤ radius p := by
  let far (i j : E) := radius p < wt (A.col i + A.col j) ∧
    radius p < wt (A.col i + A.col j + A.col c)
  let good (D : Finset E) := ∀ i ∈ D, ∀ j ∈ D, i ≠ j → far i j
  let T := Finset.univ.filter good
  have mem (D : Finset E) : D ∈ T ↔ good D := by simp [T]
  obtain ⟨D,hD,hm⟩ := Finset.exists_max_image T Finset.card ⟨∅,(mem _).mpr (by simp [good])⟩
  have gd := (mem D).mp hD
  refine ⟨D,?_,?_⟩
  · by_contra! many
    obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card (Fin (p+1)) ≤ Fintype.card D by
        rw [Fintype.card_fin,Fintype.card_coe]; exact many)
    apply avoid (fun i ↦ (f i).val)
    intro i j ne
    exact gd _ (f i).property _ (f j).property
      fun h ↦ ne (f.injective (Subtype.ext h))
  intro e
  by_contra! none
  have notin : e ∉ D := by
    intro he
    have := (none e he).1
    simp [wt] at this
  have outside (d) (hd : d ∈ D) : far e d := by
    simpa [far,add_assoc] using none d hd
  have extra : good (insert e D) := by
    intro i hi j hj ne
    rcases Finset.mem_insert.mp hi with rfl|hi'
    · rcases Finset.mem_insert.mp hj with rfl|hj'
      · exact (ne rfl).elim
      exact outside j hj'
    rcases Finset.mem_insert.mp hj with rfl|hj'
    · simpa [far,add_comm (A.col i)] using outside i hi'
    exact gd i hi' j hj' ne
  have too := hm _ ((mem _).mpr extra)
  rw [Finset.card_insert_of_notMem notin] at too
  omega

end Kp

end GroupOptimization.GeneralDeltaIP.Paper.S3
