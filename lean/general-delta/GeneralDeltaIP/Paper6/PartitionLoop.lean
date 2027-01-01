import GeneralDeltaIP.Paper6.PartitionMove

/-! # Termination after at most one pass per column -/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Partitions

open Finset Matrix Function Binary Block
open GroupSFM GroupSFM.Machine BinaryCode RecoverRegular
open scoped Classical

variable {n m d : ℕ} {U : Space n} {K S X : Finset (Fin n)} {p q : Fin n → Fin n}
  {B C : Mat n} {b : Bool}

variable {L : Roster (limit b)}

theorem run (ls : Lists L) (shown : Shown U B)
    (K : Finset (Fin n)) (q p : Fin n → Fin n) (P : (Fin n → Fin n) → Prop)
    (preserve : ∀ {p D x}, Move U K b q p D x → P p → P (merge p D x))
    (init : P p) :
    let out := loop L B K q p n
    P out ∧ ∀ D, Whole out D → cutOrder U D ≤ limit b →
      (b = false → One (↑K) D) → (b = true → Disjoint (↑K : Set (Fin n)) D ∧ Triple q D) →
        Uniform out D := by
  let out := loop L B K q p
  have inv (i : ℕ) : P (out i) ∧ (possible L B K q (out i) → Move.size (out i) + i ≤ n) := by
    induction i with
    | zero =>
      refine ⟨init,fun _ ↦ ?_⟩
      rw [Nat.add_zero]
      exact (card_le_univ _).trans (Fintype.card_fin _).le
    | succ i ih =>
      have advance : out (i+1) = step L B K q (out i) := rfl
      rw [advance]
      by_cases h : possible L B K q (out i)
      · obtain ⟨S,x,move,eq⟩ := takes ls shown h
        rw [eq]
        exact ⟨preserve move ih.1, fun _ ↦ by have := move.decrease; have := ih.2 h; omega⟩
      unfold possible at h
      rw [step,dite_eq_right h]
      exact ⟨ih.1,fun bad ↦ (h bad).elim⟩
  obtain ⟨ok,last⟩ := inv n
  refine ⟨ok,?_⟩
  intro D w bound low high x hx y hy
  by_contra ne
  have move : Move U K b q (out n) D x := ⟨hx,⟨y,hy,ne⟩,w,bound,low,high⟩
  have := last (covers ls shown move)
  have := move.decrease
  omega

theorem lowerRound {L : Roster (limit false)} (ls : Lists L) (shown : Shown U B)
    (K : Finset (Fin n)) : Lower U K (loop L B K id id n) := by
  let R := fun D ↦ cutOrder U D ≤ 1 ∧ One (↑K : Set (Fin n)) D
  have small (S : Set (Fin n)) (sub : S.Subsingleton) : R S := by
    refine ⟨(cutOrder_le_card _ _).trans ?_,fun _ hi _ hj ↦ sub hi.2 hj.2⟩
    exact (Fintype.card_le_one_iff.mpr fun i j : S ↦ Subtype.ext (sub i.property j.property))
  obtain ⟨result,done⟩ := run ls shown K id id (fun p ↦ ∀ j, R (fiber p j))
    (fun h holds ↦ h.preserves holds (small _ Set.subsingleton_empty) ⟨h.thin,h.lower rfl⟩)
    (fun j ↦ small _ (show ({j} : Set (Fin n)).Subsingleton from Set.subsingleton_singleton))
  exact ⟨fun j ↦ (result j).1,fun j ↦ (result j).2,
    fun D w bound low ↦ done D w bound (fun _ ↦ low) (by simp)⟩

theorem upperRound {L : Roster (limit true)} (ls : Lists L) (shown : Shown U B)
    (base : Lower U K q) : Upper U K q (loop L B K q q n) := by
  let R := fun D ↦ cutOrder U D ≤ 2 ∧ (Uniform q D ∨ Disjoint (↑K : Set (Fin n)) D ∧ Triple q D)
  let P := fun (p : Fin n → Fin n) ↦ (∀ ⦃x y⦄, q x = q y → p x = p y) ∧ ∀ j, R (fiber p j)
  have start : P q := by
    refine ⟨fun _ _ h ↦ h,fun j ↦ ⟨(base.thin j).trans (by decide),Or.inl ?_⟩⟩
    intro i hi k hk
    exact (show q i = j from hi).trans (show q k = j from hk).symm
  have empty : R ∅ := by
    refine ⟨(cutOrder_le_card _ _).trans (by simp),Or.inl ?_⟩
    intro i hi
    contradiction
  obtain ⟨⟨coarse,result⟩,done⟩ := run ls shown K q q P
    (fun h holds ↦ ⟨fun _ _ eq ↦ h.join (holds.1 eq),
      h.preserves holds.2 empty ⟨h.thin,Or.inr (h.upper rfl)⟩⟩) start
  exact ⟨base,coarse,fun j ↦ (result j).1,fun j ↦ (result j).2,
    fun D w bound out tri ↦ done D w bound (by simp) (fun _ ↦ ⟨out,tri⟩)⟩

end GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Partitions
