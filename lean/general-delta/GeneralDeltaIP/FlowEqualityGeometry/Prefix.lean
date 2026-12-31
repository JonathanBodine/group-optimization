import GeneralDeltaIP.FlowEqualityGeometry.Deck

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Equality.Geometry

open Finset GainGraphs DirectedPaths
open scoped Classical

variable {V I G : Type} [AddCommGroup G] {f : I → Dart V} {γ : I → G}
    {R X : Finset V} {x y z : State V} {a b : G} {A B : Set V} {E F : Set I}
    {w h p l t n : ℕ}

private theorem line (u : Fin n → State V) (cell : Fin n → Set V)
    (uniq : ∀ ⦃i j v⦄, v ∈ cell i → v ∈ cell j → i = j)
    (atRoot : ∀ i, (u i).1 ∈ cell i)
    (step : ∀ i j : Fin n, i.val + 1 = j.val → ∃ g, Track f γ (cell j) (u i) (u j) g) :
    ∃ F : Fin n → G, ∀ i j, i < j → ∀ A : Set V,
      (∀ k, i < k → k ≤ j → cell k ⊆ A) → Track f γ A (u i) (u j) (F j-F i) := by
  choose! g ok using step
  let cost (i : ℕ) : G := if h : i+1 < n then g ⟨i,by omega⟩ ⟨i+1,h⟩ else 0
  let F (i : Fin n) := ∑ j ∈ range i.val, cost j
  have next (i j : Fin n) (eq : i.val + 1 = j.val) :
      Track f γ (cell j) (u i) (u j) (F j - F i) := by
    have he : cost i.val = g i j := by
      have h : i.val+1 < n := by omega
      dsimp only [cost]
      rw [dite_eq_left h,show (⟨i.val+1,h⟩ : Fin n) = j from Fin.ext eq]
    have price : F j - F i = g i j := by
      unfold F
      rw [← eq,sum_range_succ,he,add_sub_cancel_left]
    rw [price]; exact ok i j eq
  refine ⟨F,fun i j hij ↦ ?_⟩
  obtain ⟨j,hj⟩ := j
  induction j with
  | zero => change i.val < 0 at hij; omega
  | succ j ih =>
    intro A inside
    let k : Fin n := ⟨j,by omega⟩
    let r : Fin n := ⟨j+1,hj⟩
    have endStep := next k r rfl
    have le : i ≤ k := by change i.val < j+1 at hij; exact Nat.le_of_lt_succ hij
    rcases le.eq_or_lt with eq|lt
    · have h := endStep.mono (inside r hij le_rfl)
      rwa [← eq] at h
    let B := {v | ∃ z, i < z ∧ z ≤ k ∧ v ∈ cell z}
    have first : Track f γ B (u i) (u k) (F k - F i) :=
      ih k.isLt lt B (fun z hz h _ hv ↦ ⟨z,hz,h,hv⟩)
    have cost : F r - F i = F k - F i + (F r - F k) := by abel
    rw [cost]
    refine first.trans endStep ?_ ?_ (inside r hij le_rfl)
    · rintro v (eq|⟨z,_,hle,hz⟩) h
      · have := uniq (atRoot i) (eq ▸ h)
        exact (ne_of_lt hij) this
      have := uniq hz h
      exact (ne_of_lt (hle.trans_lt (show k < r by exact Nat.lt_succ_self _))) this
    rintro v ⟨z,h₁,h₂,hz⟩
    exact inside z h₁ (h₂.trans (by exact Nat.le_succ _)) hz

variable {s : ℕ} {wrap : Bool}
namespace Deck

variable (M : Deck f γ R l s wrap)

def cell (i : Fin (2*s)) (j : Fin s) := {v | v ∈ R ∧ M.row v = i.val ∧ M.col v = j.val}

theorem cell_mem (i j) : (M.root (i,j)).1 ∈ M.cell i j :=
  ⟨M.mem _,M.row_root _,M.col_root _⟩

theorem vertical (j : Fin s) :
    ∃ F : Fin (2*s) → G, ∀ i k, i < k →
      Track f γ {v | v ∈ R ∧ i.val < M.row v ∧ M.row v ≤ k.val ∧ M.col v = j.val}
        (M.root (i,j)) (M.root (k,j)) (F k-F i) := by
  obtain ⟨F,path⟩ := line (fun i ↦ M.root (i,j)) (fun i ↦ M.cell i j)
    (fun _ _ _ a b ↦ Fin.ext (a.2.1.symm.trans b.2.1)) (fun i ↦ M.cell_mem i j)
    (fun i k h ↦ M.step (i,j) (k,j) (.inl ⟨rfl,h⟩))
  refine ⟨F,fun i k h ↦ path i k h _ ?_⟩
  intro z hl hu v hv
  exact ⟨hv.1,by rw [hv.2.1];exact hl,by rw [hv.2.1];exact hu,hv.2.2⟩

theorem right (i : Fin (2*s)) (even : i.val % 2 = 0) :
    ∃ F : Fin s → G, ∀ j k, j < k →
      Track f γ {v | v ∈ R ∧ M.row v = i.val ∧ j.val < M.col v ∧ M.col v ≤ k.val}
        (M.root (i,j)) (M.root (i,k)) (F k-F j) := by
  obtain ⟨F,path⟩ := line (fun j ↦ M.root (i,j)) (M.cell i)
    (fun _ _ _ a b ↦ Fin.ext (a.2.2.symm.trans b.2.2)) (fun j ↦ M.cell_mem i j)
    (fun j k h ↦ M.step (i,j) (i,k) (.inr (.inl ⟨rfl,trivial,.inl ⟨even,h⟩⟩)))
  refine ⟨F,fun j k h ↦ path j k h _ ?_⟩
  intro z hl hu v hv
  exact ⟨hv.1,hv.2.1,by rw [hv.2.2];exact hl,by rw [hv.2.2];exact hu⟩

theorem left (i : Fin (2*s)) (odd : i.val % 2 = 1) :
    ∃ F : Fin s → G, ∀ j k, k < j →
      Track f γ {v | v ∈ R ∧ M.row v = i.val ∧ k.val ≤ M.col v ∧ M.col v < j.val}
        (M.root (i,j)) (M.root (i,k)) (F k-F j) := by
  obtain ⟨F,path⟩ := line (fun j : Fin s ↦ M.root (i,j.rev)) (fun j ↦ M.cell i j.rev)
    (fun _ _ _ a b ↦ Fin.rev_injective (Fin.ext (a.2.2.symm.trans b.2.2))) (fun j ↦ M.cell_mem i j.rev)
    (fun j k h ↦ M.step (i,j.rev) (i,k.rev) (.inr (.inl ⟨rfl,trivial,
      .inr ⟨odd,by simp only [Fin.val_rev];omega⟩⟩)))
  refine ⟨fun j ↦ F j.rev,fun j k h ↦ ?_⟩
  have lt : j.rev < k.rev := by simpa
  have step := path j.rev k.rev lt
  rw [Fin.rev_rev,Fin.rev_rev] at step
  apply step
  intro z hl hu v hv
  exact ⟨hv.1,hv.2.1,by rw [hv.2.2,Fin.val_rev];simp only [Fin.lt_def,Fin.le_def,Fin.val_rev] at *;omega,
    by rw [hv.2.2,Fin.val_rev];simp only [Fin.lt_def,Fin.le_def,Fin.val_rev] at *;omega⟩

end Deck

end GroupOptimization.GeneralDeltaIP.Flow.Equality.Geometry
