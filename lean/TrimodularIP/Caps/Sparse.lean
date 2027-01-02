import TrimodularIP.Sites.Independent

/-! # Greedy independent sets from bounded outdegree (Claim 7.G) -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Caps

open Finset Function
open scoped Classical

variable {ι α : Type} {S T : Finset ι} {m k D : ℕ}


theorem indegree {E : ι → ι → Prop} (hn : S.Nonempty)
    (hd : ∀ x ∈ S, (S.filter (E x)).card ≤ D) :
    ∃ y ∈ S, (S.filter fun x ↦ E x y).card ≤ D := by
  by_contra! hh
  have hlo := sum_lt_sum_of_nonempty hn hh
  have hhi := sum_le_sum hd
  have eq : (∑ x ∈ S, (S.filter (E x)).card) =
      ∑ y ∈ S, (S.filter fun x ↦ E x y).card := by
    simp only [card_filter]
    rw [sum_comm]
  exact hlo.not_ge (eq ▸ hhi)

/-- Every induced digraph still has outdegree at most D, hence we can
delete one vertex and its in- and outneighbors at a cost of 2D+1. -/
theorem sparse (E : ι → ι → Prop) (hd : ∀ x ∈ S, (S.filter (E x)).card ≤ D)
    (hs : (2*D+1)*m < S.card) :
    ∃ T ⊆ S, m < T.card ∧ ∀ x ∈ T, ∀ y ∈ T, x ≠ y → ¬ E x y := by
  induction m generalizing S with
  | zero =>
    obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < S.card)
    exact ⟨{x},singleton_subset_iff.mpr hx,by simp,by simp⟩
  | succ m ih =>
    obtain ⟨x,hx,hi⟩ := indegree (card_pos.mp (show 0 < S.card by omega)) hd
    let B := insert x (S.filter (E x) ∪ S.filter (fun y ↦ E y x))
    have hb : B.card ≤ 2*D+1 := (card_insert_le _ _).trans
      (Nat.succ_le_succ (le_trans (card_union_le _ _) (by have := hd x hx;omega)))
    have hn : (2*D+1)*m < (S \ B).card := by
      rw [card_sdiff]
      have := card_le_card (inter_subset_left : B ∩ S ⊆ B)
      rw [Nat.mul_succ] at hs
      omega
    have hd' (y) (hy : y ∈ S \ B) : ((S \ B).filter (E y)).card ≤ D :=
      (card_le_card (filter_subset_filter _ sdiff_subset)).trans (hd y (mem_sdiff.mp hy).1)
    obtain ⟨T,ht,hc,he⟩ := ih hd' hn
    have hx' : x ∉ T := fun h ↦ (mem_sdiff.mp (ht h)).2 (mem_insert_self _ _)
    have hoff (y) (hy : y ∈ T) : ¬ E x y ∧ ¬ E y x := by
      obtain ⟨hs,hn⟩ := mem_sdiff.mp (ht hy)
      simp [B,hs] at hn
      exact hn.2
    refine ⟨insert x T,insert_subset hx (ht.trans sdiff_subset),by rw [card_insert_of_notMem hx'];omega,?_⟩
    intro y hy₀ z hz₀ hyz
    rcases mem_insert.mp hy₀ with rfl|hy <;> rcases mem_insert.mp hz₀ with rfl|hz
    · contradiction
    · exact (hoff _ hz).1
    · exact (hoff _ hy).2
    exact he _ hy _ hz hyz

end GroupOptimization.TrimodularIP.Caps
