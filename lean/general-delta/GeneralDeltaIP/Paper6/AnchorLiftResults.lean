import GeneralDeltaIP.Paper6.AnchorLiftStars

/-! # Reading all directed differences from the anchor star -/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local

open Function

variable {m v : ℕ} {u w : Link m → Fin (v+1)}

def anchorMap (a b : Fin m) (u w : Link m → Fin (v+1)) : Site m → Fin (v+1) :=
  if w (star a) = w (star b) then Fin.lastCases (w (star a)) (u ∘ star)
  else Fin.lastCases (u (star a)) (w ∘ star)

def anchorSign (a b : Fin m) (w : Link m → Fin (v+1)) : ℚ :=
  if w (star a) = w (star b) then 1 else -1

theorem anchor_edges
    (complete : ∀ q : Site m → ℚ, ∃ x : Fin (v+1) → ℚ, ∀ i,
      x (u i) - x (w i) = q i.val.1 - q i.val.2)
    (only : ∀ x : Fin (v+1) → ℚ, ∃ q : Site m → ℚ, ∀ i,
      x (u i) - x (w i) = q i.val.1 - q i.val.2) (a b : Fin m) (ne : a ≠ b)
    (x : Fin (v+1) → ℚ) (i : Fin m) :
    x (u (star i)) - x (w (star i)) =
      anchorSign a b w * (x (anchorMap a b u w i.castSucc) -
        x (anchorMap a b u w (Fin.last m))) := by
  have center := anchor_center complete only a b ne
  by_cases eq : w (star a) = w (star b)
  · rw [if_pos eq] at center
    simp [anchorMap,anchorSign,eq,center i]
  rw [if_neg eq] at center
  simp [anchorMap,anchorSign,eq,center i]

theorem anchor_readout
    (complete : ∀ q : Site m → ℚ, ∃ x : Fin (v+1) → ℚ, ∀ i,
      x (u i) - x (w i) = q i.val.1 - q i.val.2)
    (only : ∀ x : Fin (v+1) → ℚ, ∃ q : Site m → ℚ, ∀ i,
      x (u i) - x (w i) = q i.val.1 - q i.val.2) (a b : Fin m) (ne : a ≠ b)
    (x : Fin (v+1) → ℚ) (i : Link m) :
    x (u i) - x (w i) = anchorSign a b w *
      (x (anchorMap a b u w i.val.1) - x (anchorMap a b u w i.val.2)) := by
  obtain ⟨q,h⟩ := only x
  let s := anchorSign a b w
  let f := anchorMap a b u w
  have site (j : Site m) : q j - q (Fin.last m) = s * (x (f j) - x (f (Fin.last m))) := by
    cases j using Fin.lastCases with
    | last => simp
    | cast i => exact (h (star i)).symm.trans (anchor_edges complete only a b ne x i)
  rw [h]
  change _ = s * (x (f i.val.1) - x (f i.val.2))
  linear_combination site i.val.1 - site i.val.2

theorem orientAnchors (large : 3 ≤ m) (u w : Link m → Fin (v+1))
    (complete : ∀ q : Site m → ℚ, ∃ x : Fin (v+1) → ℚ, ∀ i,
      x (u i) - x (w i) = q i.val.1 - q i.val.2)
    (only : ∀ x : Fin (v+1) → ℚ, ∃ q : Site m → ℚ, ∀ i,
      x (u i) - x (w i) = q i.val.1 - q i.val.2) :
    ∃ (f : Site m → Fin (v+1)) (s : ℚ), Injective f ∧ (s = 1 ∨ s = -1) ∧
      ∀ (x : Fin (v+1) → ℚ) (i : Link m),
        x (u i) - x (w i) = s * (x (f i.val.1) - x (f i.val.2)) := by
  let a : Fin m := ⟨0,by omega⟩
  let b : Fin m := ⟨1,by omega⟩
  have ne : a ≠ b := by simp [a,b]
  have readout := anchor_readout complete only a b ne
  refine ⟨anchorMap a b u w,anchorSign a b w,?_,by unfold anchorSign; split <;> simp,readout⟩
  have sep (i j : Site m) (lt : i < j) : anchorMap a b u w i ≠ anchorMap a b u w j := by
    intro eq
    let e : Link m := ⟨(i,j),lt⟩
    obtain ⟨x,h⟩ := complete fun z ↦ if z = i then 1 else 0
    have bad := (h e).symm.trans (readout x e)
    simp [e,eq,lt.ne'] at bad
  intro i j eq
  exact le_antisymm (le_of_not_gt fun h ↦ sep j i h eq.symm) (le_of_not_gt fun h ↦ sep i j h eq)

end GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local
