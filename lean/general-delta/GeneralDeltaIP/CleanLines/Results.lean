import GeneralDeltaChallenges.Buffers
import GeneralDeltaIP.PanelBasics.Results

/-! # Clean rows and columns in a mesh

Every line meeting the deletion set owns a distinct deleted site.
Within a block of consecutive row pairs, choosing the same offset
in each pair gives one candidate per pair of the prescribed parity.
-/

namespace GroupOptimization.GeneralDeltaIP.Flow

open Finset
open scoped Classical

theorem dirty_bound {J V : Type} [Fintype J] (A : J → Set V)
    (sep : Pairwise fun i j ↦ Disjoint (A i) (A j)) (Y : Finset V) :
    (univ.filter fun j ↦ ¬ Disjoint (A j) (Y : Set V)).card ≤ Y.card := by
  let dirty := univ.filter fun j ↦ ¬ Disjoint (A j) (Y : Set V)
  have hit (j : dirty) : ∃ x : Y, x.val ∈ A j := by
    obtain ⟨x, hx, hy⟩ := Set.not_disjoint_iff.mp (mem_filter.mp j.property).2
    exact ⟨⟨x, hy⟩, hx⟩
  choose site mem using hit
  have inj : Function.Injective site := by
    intro i j eq
    by_contra ne
    exact Set.disjoint_left.mp (sep (fun h ↦ ne (Subtype.ext h))) (mem i) (eq.symm ▸ mem j)
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective site inj

variable {I V : Type} {f : I → Dart V} {h w m n : ℕ}

private theorem clear_line (A : Fin n → Set V)
    (sep : Pairwise fun i j ↦ Disjoint (A i) (A j)) (Y : Finset V) (small : Y.card < n) :
    ∃ j, Disjoint (A j) (Y : Set V) := by
  by_contra! hit
  have bound := dirty_bound A sep Y
  exact small.not_ge (by simpa [hit] using bound)

theorem Mesh.column_disjoint (M : Mesh f h w) :
    Pairwise fun i j ↦ Disjoint (M.line i) (M.line j) := by
  intro i j ne
  apply Set.disjoint_left.mpr
  rintro x ⟨u, left⟩ ⟨v, right⟩
  exact ne (congrArg Prod.snd (M.separate left right))

theorem Mesh.clearRow (M : Mesh f h w) {Y : Finset V} {l : ℕ} (cost : Y.card ≤ l)
    (o : ℕ) (endok : o + 2*(l+1) ≤ h) (d : ℕ) (hd : d ≤ 1) :
    ∃ r : Fin h, o ≤ r.val ∧ r.val < o + 2*(l+1) ∧ r.val % 2 = d ∧
      Disjoint (M.level r) (Y : Set V) := by
  let a := if o % 2 = d then 0 else 1
  have ha : a ≤ 1 := by unfold a; split <;> omega
  let row (i : Fin (l+1)) : Fin h := ⟨o + 2*i.val + a, by omega⟩
  have sep : Pairwise fun i j ↦ Disjoint (M.level (row i)) (M.level (row j)) := by
    intro i j ne
    apply Set.disjoint_left.mpr
    rintro x ⟨u, left⟩ ⟨v, right⟩
    have eq : (row i).val = (row j).val := congrArg Fin.val (congrArg Prod.fst (M.separate left right))
    simp only [row] at eq
    omega
  obtain ⟨i, clean⟩ := clear_line (fun i ↦ M.level (row i)) sep Y (by omega)
  refine ⟨row i, ?_, ?_, ?_, clean⟩ <;> simp only [row, a] <;> split <;> omega

theorem Panel.clearColumn (P : Panel h w m n) (M : Mesh f h w)
    {Y : Finset V} {l : ℕ} (cost : Y.card ≤ l) (wide : l < n) :
    ∃ j : Fin n, Disjoint (M.line (P.atCol j)) (Y : Set V) :=
  clear_line (fun j ↦ M.line (P.atCol j))
    (fun _ _ ne ↦ M.column_disjoint (P.atCol_inj.ne ne)) Y (cost.trans_lt wide)

end GroupOptimization.GeneralDeltaIP.Flow
