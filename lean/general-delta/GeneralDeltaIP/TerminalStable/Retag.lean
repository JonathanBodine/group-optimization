import GeneralDeltaIP.TerminalLoad.Basic
import GeneralDeltaIP.TerminalStable.Results

/-! # Retaining whole pieces and grouping the remaining coordinates by parent -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terminal

open Clique Relations
open scoped Classical

variable {E C J : Type} {X Y : Space E} {c : E → J} {p : E → C}

def retag (X Y : Space E) (c : E → J) (p : E → C) (i : E) : J ⊕ C :=
  if piece X c (c i) ≤ Y then .inl (c i) else .inr (p i)

theorem retag_refines (h : Refines c p) : Refines (retag X Y c p) p := by
  intro i j eq
  unfold retag at eq
  split_ifs at eq <;> simp only [Sum.inl.injEq, Sum.inr.injEq] at eq
  · exact h i j eq
  · exact eq

private theorem keep [Fintype J] (split : Clique.Independent X c) (le : Y ≤ X)
    (S : Set J) (hs : ∀ j ∈ S, piece X c j ≤ Y) (x : Bits E) (hx : x ∈ Y) :
    (c ⁻¹' S).indicator x ∈ Y := by
  have eq : c ⁻¹' S = Block.region c S.toFinset := by simp [Block.region]
  rw [eq]
  apply Block.Table.on_union
  intro j
  exact hs j.val (Set.mem_toFinset.mp j.property) (mem_piece.mpr
    ⟨split {j.val} x (le hx), Set.support_indicator_subset ..⟩)

theorem retag_split [Fintype J] (split : Clique.Independent X c) (le : Y ≤ X)
    (stable : Clique.Independent Y p) : Clique.Independent Y (retag X Y c p) := by
  intro S x hx
  let K := {j | piece X c j ≤ Y}
  let L := K ∩ (Sum.inl ⁻¹' S)
  let v := (p ⁻¹' (Sum.inr ⁻¹' S)).indicator x
  have hv : v ∈ Y := stable _ x hx
  have eq : (retag X Y c p ⁻¹' S).indicator x =
      (c ⁻¹' L).indicator x + (v - (c ⁻¹' K).indicator v) := by
    funext i
    by_cases hi : piece X c (c i) ≤ Y <;>
      simp [Set.indicator, retag, hi, K, L, v]
  rw [eq]
  exact Y.add_mem (keep split le L (fun _ h ↦ h.1) x hx)
    (Y.sub_mem hv (keep split le K (fun _ h ↦ h) v hv))

end GroupOptimization.GeneralDeltaIP.Terminal
