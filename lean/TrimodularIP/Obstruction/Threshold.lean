import TrimodularIP.Obstruction.Family
import TrimodularIP.Caps.Sparse
import TrimodularIP.Caps.Bound

/-! # An explicit complete linkage threshold in Theorem 6.12 -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Obstruction

open Circuits Representatives Sites Sites.Projection Linkage Matrix Finset Function
open scoped Classical

variable {ι κ τ : Type} [Fintype ι] {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ r e u : Fin n → ℤ} {I J S T U : Finset ι}
  {x y z d : Fin n → ℝ} {i j a b : ι} {k : κ} {P Q : Form n}
  {h : LocalData D F γ I}

variable [Fintype κ] {q : Index ι κ → ℤ} {p l : ι} {w : ι → ℝ}

variable {B : ℕ}

def partnerThreshold (B : ℕ) :=
  (2 * (6 * B) + 1) * ramseyBound (ramseyBound 5 + B + 2)

def linkageThreshold (B : ℕ) :=
  (90 * B + 1)^3 + 1 + 6 * B + partnerThreshold B

theorem CoverBound.nonpartners (hb : CoverBound h B) (hex : Excludes D F γ)
    (hp : p ∈ I) (hs : S ⊆ I) (hh : ∀ i ∈ S, Hit h {i})
    (hm : ∀ i ∈ S, i ≠ p ∧ ¬ Hit h {p,i}) : S.card ≤ partnerThreshold B := by
  by_contra! hbig
  have degree : ∀ i ∈ S, (S.filter (linkedTo h i)).card ≤ 6 * B := by
    intro i hi
    refine hb.degree hex (hs hi) hp (hm i hi).1 ?_ hs
    rw [pair_comm]
    exact (hm i hi).2
  obtain ⟨T,ht,hT,he⟩ := Caps.sparse (linkedTo h) degree
    (m := ramseyBound (ramseyBound 5 + B + 2)) hbig
  exact hT.not_ge (hb.family hex (ht.trans hs) (fun i hi ↦ hh i (ht hi))
    (fun i hi j hj hij ht ↦ he i hi j hj hij ⟨hij.symm,ht⟩))

theorem CoverBound.complete (hb : CoverBound h B) (hex : Excludes D F γ)
    (hbig : linkageThreshold B < I.card) : Caps.Complete h := by
  intro p hp l hl hne
  by_contra hn
  let L := I.filter (linkedTo h p)
  let S := I.filter fun i ↦ Hit h {i} ∧ i ≠ p ∧ ¬ Hit h {p,i}
  have hL : L.card ≤ 6 * B := hb.degree hex hp hl hne hn (Subset.refl _)
  have hS : S.card ≤ partnerThreshold B := hb.nonpartners hex hp (filter_subset _ _)
    (fun _ hi ↦ (mem_filter.mp hi).2.1) (fun _ hi ↦ (mem_filter.mp hi).2.2)
  have hsub : I ⊆ Projection.unhit h ∪ {p} ∪ L ∪ S := by
    intro i hi
    by_cases eq : i = p
    · simp [eq]
    by_cases hh : Hit h {i}
    · by_cases he : Hit h {p,i}
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hi,eq,he⟩))
      exact mem_union_right _ (mem_filter.mpr ⟨hi,hh,eq,he⟩)
    exact mem_union_left _ (mem_union_left _
      (mem_union_left _ (mem_filter.mpr ⟨hi,hh⟩)))
  apply hbig.not_ge
  apply (card_le_card hsub).trans
  apply (card_union_le _ _).trans
  apply Nat.add_le_add _ hS
  apply (card_union_le _ _).trans
  apply Nat.add_le_add _ hL
  exact (card_union_le _ _).trans (Nat.add_le_add (hb.unhit hex) (card_singleton _).le)

end GroupOptimization.TrimodularIP.Obstruction
