import GeneralDeltaChallenges.AstraWalksCells

/-! # Correctness of the compressed private-chain representation -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Cells

open Finset GroupSFM GroupSFM.Machine GainGraphs GroupConstrainedIP
open Paper.S6.Orders
open scoped Classical

variable {n e C K : ℕ}

namespace Diagram

variable {P : Diagram n} {A B Y : Mask n} {c : Fin n}

theorem Emits.bound {L} (h : P.Emits A L B) : L.length + B.card ≤ A.card := by
  induction h with
  | nil => simp
  | cons _ _ t _ ih =>
    have l := card_lt_card t
    rw [List.length_cons]
    omega

theorem singles (p : ∀ v, v ∈ P.close v) (L : List (Fin n)) (h : L.Nodup)
    (d : ∀ v ∈ L, v ∉ B) :
    P.Emits (B ∪ L.toFinset) (L.map (fun v ↦ ({v},v))) B := by
  induction L with
  | nil => simpa using Emits.nil (P := P) B
  | cons v L ih =>
    obtain ⟨m,g⟩ := List.nodup_cons.mp h
    have s := d v (List.mem_cons_self ..)
    have u : {v} ⊆ B ∪ (v :: L).toFinset := by simp
    rw [List.map_cons]
    refine .cons (singleton_subset_iff.mpr (p v)) u (sdiff_ssubset u (singleton_nonempty _)) ?_
    have e : (B ∪ (v :: L).toFinset) \ {v} = B ∪ L.toFinset := by
      ext y
      by_cases a : y = v <;> simp [a,s,m]
    rw [e]
    exact ih g fun x mx ↦ d x (List.mem_cons_of_mem _ mx)

theorem correct (p : ∀ v, v ∈ P.close v) (h : P.Chain A B Y c) :
    (pieces A B Y c).length ≤ n ∧ P.Emits A (pieces A B Y c) B := by
  obtain ⟨_,_,_,s,t⟩ := h
  let Q := (A \ B) ∩ Y
  let X := A \ (B ∪ Q)
  have d : Disjoint B Q := disjoint_left.mpr fun x m p ↦
    (mem_sdiff.mp (mem_inter.mp p).1).2 m
  have eq : B ∪ X = A \ Q := by
    have a := s.1
    ext x
    simp only [X,mem_union,mem_sdiff]
    exact ⟨fun h ↦ h.elim (fun m ↦ ⟨a m,disjoint_left.mp d m⟩)
      (fun m ↦ ⟨m.1,(not_or.mp m.2).2⟩),fun h ↦ or_iff_not_imp_left.mpr fun p ↦
        ⟨h.1,not_or.mpr ⟨p,h.2⟩⟩⟩
  have z := singles (B := B) p (X.sort (· ≤ ·)) (sort_nodup ..) (by
    simp [X]; grind)
  rw [sort_toFinset,eq] at z
  have claim : P.Emits A (pieces A B Y c) B := by
    unfold pieces
    dsimp only
    split
    next e =>
      have a : Q = ∅ := e
      rw [show A \ Q = A by simp [a]] at z
      exact z
    next e =>
      have u : Q ⊆ A := (inter_subset_left).trans sdiff_subset
      exact .cons t u (sdiff_ssubset u (nonempty_iff_ne_empty.mpr e)) z
  have l := card_le_univ A
  rw [Fintype.card_fin] at l
  exact ⟨(Nat.le_add_right _ _).trans (claim.bound.trans l),claim⟩

end Diagram
end GroupOptimization.GeneralDeltaIP.AstraWalks.Cells
