module

public import GroupOptimization.Statements.DirectedPaths
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Powerset

public section

namespace GroupOptimization.DirectedPaths

universe u

private def ramseyBound (c : ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => c * ramseyBound c m + 1

/-- Thin the set successively until each edge color depends only on its first vertex. -/
private theorem first_color_subset {n c : ℕ} (hc : 0 < c) (color : Fin n → Fin n → Fin c)
    (m : ℕ) (A : Finset (Fin n)) (hA : ramseyBound c m ≤ A.card) :
    ∃ S ⊆ A, S.card = m ∧ ∃ label : Fin n → Fin c,
      ∀ i ∈ S, ∀ j ∈ S, i < j → color i j = label i := by
  classical
  let zero : Fin c := ⟨0, hc⟩
  induction m generalizing A with
  | zero => exact ⟨∅, by simp, rfl, fun _ => zero, by simp⟩
  | succ m ih =>
    change c * ramseyBound c m + 1 ≤ A.card at hA
    have hne : A.Nonempty := Finset.card_pos.mp (by omega)
    let a := A.min' hne
    have ha : a ∈ A := Finset.min'_mem A hne
    have hsize : (Finset.univ : Finset (Fin c)).card * ramseyBound c m ≤ (A.erase a).card := by
      simp only [Finset.card_univ, Fintype.card_fin, Finset.card_erase_of_mem ha]
      omega
    obtain ⟨k, _, hk⟩ := Finset.exists_le_card_fiber_of_mul_le_card_of_maps_to
      (fun j (_ : j ∈ A.erase a) => Finset.mem_univ (color a j))
      ⟨zero, Finset.mem_univ _⟩ hsize
    obtain ⟨T, hT, hcard, label, hl⟩ := ih _ hk
    have memT {i} (hi : i ∈ T) : i ∈ A.erase a ∧ color a i = k := Finset.mem_filter.mp (hT hi)
    have haT : a ∉ T := fun ha' => (Finset.mem_erase.mp (memT ha').1).1 rfl
    refine ⟨insert a T, Finset.insert_subset ha (fun i hi => (Finset.mem_erase.mp (memT hi).1).2),
      by rw [Finset.card_insert_of_notMem haT, hcard], fun i => if i = a then k else label i, ?_⟩
    intro i hi j hj hij
    rcases Finset.mem_insert.mp hi with rfl | hi
    · rcases Finset.mem_insert.mp hj with rfl | hj
      · exact (lt_irrefl _ hij).elim
      · simpa using (memT hj).2
    · have hia := (Finset.mem_erase.mp (memT hi).1).1
      rcases Finset.mem_insert.mp hj with rfl | hj
      · have hai : a ≤ i := Finset.min'_le A _ (Finset.mem_erase.mp (memT hi).1).2
        exact (not_lt_of_ge hai hij).elim
      · simpa [hia] using hl i hi j hj hij

theorem pairRamsey : PairRamsey := by
  classical
  intro c h hc
  let m := c * h + 1
  refine ⟨ramseyBound c m, ?_⟩
  intro n hn color
  let base : Fin c := ⟨0, hc⟩
  let color' (i j : Fin n) := if h : i < j then color i j h else base
  obtain ⟨T, _, ht, label, hl⟩ := first_color_subset hc color' m Finset.univ (by simpa using hn)
  obtain ⟨k, _, hk⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (fun i (_ : i ∈ T) => Finset.mem_univ (label i))
    (show (Finset.univ : Finset (Fin c)).card * h < T.card by simp [ht, m])
  obtain ⟨S, hS, hcard⟩ := Finset.exists_subset_card_eq hk.le
  refine ⟨S, hcard, k, ?_⟩
  intro i hi j hj hij
  obtain ⟨hiT, hlabel⟩ := Finset.mem_filter.mp (hS hi)
  simpa [color', hij] using (hl i hiT j (Finset.mem_filter.mp (hS hj)).1 hij).trans hlabel

/-- A longest-chain rank partitions a finite strict order into antichains. -/
private theorem chain_or_antichain {n p q : ℕ} (R : Fin n → Fin n → Prop)
    (hirr : ∀ i, ¬ R i i) (htrans : ∀ {i j k}, R i j → R j k → R i k)
    (hn : p * q < n) :
    (∃ S : Finset (Fin n), p < S.card ∧
      (S : Set (Fin n)).Pairwise (fun i j => R i j ∨ R j i)) ∨
    (∃ S : Finset (Fin n), q < S.card ∧
      ∀ i ∈ S, ∀ j ∈ S, ¬ R i j) := by
  classical
  let chain (S : Finset (Fin n)) := (S : Set _).Pairwise (fun i j => R i j ∨ R j i)
  let before (i : Fin n) := Finset.univ.filter (fun S : Finset (Fin n) =>
    chain S ∧ ∀ j ∈ S, R j i)
  have hb i : (before i).Nonempty := ⟨∅, by simp [before, chain]⟩
  choose C hC hmax using fun i => (before i).exists_max_image Finset.card (hb i)
  have hc i : chain (C i) ∧ ∀ j ∈ C i, R j i := (Finset.mem_filter.mp (hC i)).2
  have extChain i : chain (insert i (C i)) := by
    dsimp [chain]
    rw [Finset.coe_insert]
    apply (hc i).1.insert
    intro j hj _
    exact ⟨Or.inr ((hc i).2 j hj), Or.inl ((hc i).2 j hj)⟩
  have cardExt i : (insert i (C i)).card = (C i).card + 1 :=
    Finset.card_insert_of_notMem fun h => hirr i ((hc i).2 i h)
  by_cases h : ∃ i, p ≤ (C i).card
  · obtain ⟨i, hi⟩ := h
    exact Or.inl ⟨insert i (C i), by rw [cardExt]; omega, extChain i⟩
  · push Not at h
    let rank (i : Fin n) : Fin p := ⟨(C i).card, h i⟩
    obtain ⟨k, hk⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card (f := rank) (n := q)
      (by simpa using hn)
    refine Or.inr ⟨_, hk, ?_⟩
    intro i hi j hj hij
    have hm : insert i (C i) ∈ before j := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, extChain i, ?_⟩
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact hij
      · exact htrans ((hc i).2 y hy) hij
    have hle := hmax j (insert i (C i)) hm
    have he : (C i).card = (C j).card := congrArg Fin.val
      ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm : rank i = rank j)
    rw [cardExt] at hle
    omega

theorem erdosSzekeres : ErdosSzekeres.{u} := by
  intro α _ n p q f hf hn
  let R (i j : Fin n) := i < j ∧ f i < f j
  obtain ⟨S, hs, hc⟩ | ⟨S, hs, ha⟩ :=
    chain_or_antichain R (fun i h => (lt_irrefl _ h.1))
      (fun h h' => ⟨h.1.trans h'.1, h.2.trans h'.2⟩) hn
  · refine Or.inl ⟨S, hs, ?_⟩
    intro i hi j hj hij
    rcases hc hi hj hij.ne with h | h
    · exact h.2
    · exact False.elim (hij.asymm h.1)
  · refine Or.inr ⟨S, hs, ?_⟩
    intro i hi j hj hij
    exact lt_of_le_of_ne (le_of_not_gt fun h => ha i hi j hj ⟨hij, h⟩) (hf.ne hij.ne')

theorem intervalDichotomy : IntervalDichotomy := by
  classical
  intro n p q lo hi hnon hn
  let R (i j : Fin n) := hi i < lo j
  obtain ⟨S, hs, hc⟩ | ⟨S, hs, ha⟩ :=
    chain_or_antichain R (fun i => not_lt_of_ge (hnon i))
      (fun {_ j _} h h' => h.trans_le (hnon j) |>.trans h') hn
  · refine Or.inl ⟨S, hs, ?_⟩
    intro i hi' j hj' hij
    apply Set.disjoint_left.mpr
    intro x hx hy
    rcases hc hi' hj' hij with h | h
    · exact (not_lt_of_ge (hy.1.trans hx.2)) h
    · exact (not_lt_of_ge (hx.1.trans hy.2)) h
  · obtain ⟨z, hz, hmin⟩ := S.exists_min_image hi (Finset.card_pos.mp (by omega))
    refine Or.inr ⟨hi z, hs.trans_le (Finset.card_le_card ?_)⟩
    intro i hi'
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_not_gt (ha z hz i hi'), hmin i hi'⟩

end GroupOptimization.DirectedPaths
