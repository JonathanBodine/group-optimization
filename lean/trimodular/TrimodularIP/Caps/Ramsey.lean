import TrimodularIP.Caps.Sparse

/-! # Ordered pair Ramsey bound for Claim 7.G, Step 2 -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Caps

open Finset Function
open scoped Classical

variable {ι α : Type} {S T : Finset ι} {m k D : ℕ}

variable [Fintype α]

theorem largeColor (f : ι → α) (hs : Fintype.card α * m < S.card) :
    ∃ a : α, m < (S.filter fun i ↦ f i = a).card := by
  by_contra! hn
  let g := fun a ↦ S.filter fun i ↦ f i = a
  have hsub : S ⊆ univ.biUnion g := fun i hi ↦
    mem_biUnion.mpr ⟨f i,mem_univ _,mem_filter.mpr ⟨hi,rfl⟩⟩
  have hc := (card_le_card hsub).trans (card_biUnion_le.trans
    (sum_le_sum (s := univ) (f := fun a ↦ (g a).card) (g := fun _ ↦ m) (fun a _ ↦ hn a)))
  simp only [sum_const,card_univ,smul_eq_mul] at hc
  exact hs.not_ge hc

def fanSize (q : ℕ) : ℕ → ℕ
  | 0 => 0
  | m+1 => q * fanSize q m + 1

theorem fan (f : ι → ι → α) (hs : fanSize (Fintype.card α) m < S.card) :
    ∃ (p : Fin m → ι) (c : Fin m → α), Injective p ∧ (∀ i, p i ∈ S) ∧
      ∀ i j, i < j → f (p i) (p j) = c i := by
  induction m generalizing S with
  | zero =>
    exact ⟨Fin.elim0,Fin.elim0,fun i ↦ Fin.elim0 i,fun i ↦ Fin.elim0 i,fun i ↦ Fin.elim0 i⟩
  | succ m ih =>
    rw [fanSize] at hs
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < S.card by omega)
    obtain ⟨a,ha⟩ := largeColor (f x)
      (show Fintype.card α * fanSize (Fintype.card α) m < (S.erase x).card by
        rw [card_erase_of_mem hx];omega)
    obtain ⟨p,c,hp,hm,hc⟩ := ih ha
    have hn (i) := mem_erase.mp (mem_filter.mp (hm i)).1
    refine ⟨Fin.cons x p,Fin.cons a c,?_,?_,?_⟩
    · intro i j h
      cases i using Fin.cases <;> cases j using Fin.cases <;> simp at h ⊢
      · exact ((hn _).1 h.symm).elim
      · exact ((hn _).1 h).elim
      exact hp h
    · intro i
      cases i using Fin.cases
      · exact hx
      exact (hn _).2
    intro i j h
    cases i using Fin.cases <;> cases j using Fin.cases <;> simp at h ⊢
    · exact (mem_filter.mp (hm _)).2
    exact hc _ _ h

theorem homogeneous (f : ι → ι → α)
    (hs : fanSize (Fintype.card α) (Fintype.card α * m + 1) < S.card) :
    ∃ (p : Fin m → ι) (a : α), Injective p ∧ (∀ i, p i ∈ S) ∧
      ∀ i j, i < j → f (p i) (p j) = a := by
  obtain ⟨p,c,hp,hm,hc⟩ := fan f hs
  obtain ⟨a,ha⟩ := largeColor c (m := m) (S := univ) (by simp)
  obtain ⟨T,ht,he⟩ := exists_subset_card_eq ha.le
  let e := T.orderEmbOfFin he
  refine ⟨p ∘ e,a,hp.comp e.injective,fun _ ↦ hm _,fun i j hij ↦ ?_⟩
  exact (hc _ _ (e.strictMono hij)).trans
    (mem_filter.mp (ht (T.orderEmbOfFin_mem he i))).2

end GroupOptimization.TrimodularIP.Caps
