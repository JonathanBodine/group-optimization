import TrimodularIP.Sites.UnhitSelect

/-! # Large jointly covered subsets through an unhit site -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Sites

open Circuits Representatives Matrix Finset Function
open scoped Classical

variable {ι : Type} [Fintype ι] {V : Submodule ℝ (ι → ℝ)}

namespace Projection

variable {κ : Type} {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ f H Y : Fin n → ℤ} {I J : Finset ι}
  {M η : ℝ}

variable {S U : Finset ι} {i j : ι} {r : Fin n → ℤ} {x y : Fin n → ℝ}

variable [Fintype κ] {q t : Index ι κ → ℤ} {P : Form n}

open GroupOptimization.TrimodularIP.Positive

variable {v d : Fin n → ℝ} {p l : ι} {a : ι ⊕ κ} {z : ι ⊕ κ → ℤ}

variable {h : LocalData D F γ I} {u w : ι → ℝ}

open Selection

def unhit (h : LocalData D F γ I) := I.filter fun p ↦ ¬ Hit h {p}

theorem unhit_select (h : LocalData D F γ I) (hex : Excludes D F γ)
    (hp : p ∈ I) (hn : ¬ Hit h {p}) (hs : S ⊆ I.erase p) :
    ∃ P ⊆ S, cubeRoot S.card ≤ 90 * P.card ∧ Covered h (insert p P) := by
  have A := one_anchor hp hn
  obtain ⟨v,hv,he,_,hc⟩ := A.vertex hex
  obtain ⟨P,hP,hsize,hg⟩ := select_unhit h hex hc hp (by rw [← point_self];exact he) hs
  refine ⟨P,hP,hsize,?_⟩
  by_contra hf
  have hsub := hP.trans hs
  have hf' : ¬ Covered h (anchors p p P) := by simpa [anchors] using hf
  have hm := movement_admitted A (hsub.trans (erase_subset _ _)) hf' (Or.inl rfl)
  obtain ⟨d,hd,hu⟩ := lift_direction h hv.1 he hm
  have hw : wt D I d = 1 := (over_wt hu).trans
    (movement_sum A (hsub.trans (erase_subset _ _)) _)
  have hz (i) (hi : i ∈ I.erase p) : T D F v d (.inl i) = bit P i := by
    obtain ⟨hi',hi⟩ := mem_erase.mp hi
    rw [T_old (by rw [he i hi,point_at p p hi' hi']),hu _ hi,movement_leaf _ hi' hi']
  have heq : ∑ i ∈ P, T D F v d (.inl i) = ∑ i ∈ I.erase p, T D F v d (.inl i) :=
    sum_subset hsub (fun i hi hni ↦ by rw [hz i hi];simp [bit,hni])
  rw [point_self] at he
  have hb := hg d hd
  rw [leaf_height hp he,hw,heq] at hb
  linarith

theorem unhit_cover (h : LocalData D F γ I) (hex : Excludes D F γ) (hp : p ∈ unhit h) :
    ∃ P ⊆ (unhit h).erase p, cubeRoot ((unhit h).card - 1 : ℕ) ≤ 90 * P.card ∧
      Covered h (insert p P) := by
  obtain ⟨P,hP,hb,hc⟩ := unhit_select h hex (mem_filter.mp hp).1 (mem_filter.mp hp).2
    (show (unhit h).erase p ⊆ I.erase p from erase_subset_erase _ (filter_subset _ _))
  rw [card_erase_of_mem hp] at hb
  exact ⟨P,hP,hb,hc⟩

end Projection
end GroupOptimization.TrimodularIP.Sites
