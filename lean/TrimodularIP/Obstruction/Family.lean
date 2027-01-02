import TrimodularIP.Obstruction.Degree
import TrimodularIP.Obstruction.Finite
import TrimodularIP.Sites.Partners

/-! # Pairwise unlinked hit families in Theorem 6.12 -/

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

theorem allThree_covered (hex : Excludes D F γ)
    (hs : S ⊆ I) (hh : ∀ i ∈ S, Hit h {i})
    (hu : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ¬ Hit h {i,j})
    (hc : AllThree (Covered h) S) (hp : p ∈ S) : Covered h S := by
  have hm : Misses h p (S.erase p) := by
    intro i hi
    exact hu p hp i (mem_erase.mp hi).2 (mem_erase.mp hi).1.symm
  rw [← insert_erase hp]
  apply partners h hex (hh p hp) ((erase_subset _ _).trans hs) hm
  intro i hi j hj hij
  obtain ⟨hip,hi⟩ := mem_erase.mp hi
  obtain ⟨hjp,hj⟩ := mem_erase.mp hj
  exact hc _ (insert_subset hp (insert_subset hi (singleton_subset_iff.mpr hj)))
    (card_eq_three.mpr ⟨p,i,j,hip.symm,hjp.symm,hij,rfl⟩)

theorem CoverBound.family (hb : CoverBound h B) (hex : Excludes D F γ)
    (hs : S ⊆ I) (hh : ∀ i ∈ S, Hit h {i})
    (hu : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ¬ Hit h {i,j}) :
    S.card ≤ ramseyBound (ramseyBound 5 + B + 2) := by
  by_contra! hbig
  obtain ⟨T,ht,hT,hc⟩ := homogeneous (Covered h) hbig
  have hsub := ht.trans hs
  have hhit := fun i hi ↦ hh i (ht hi)
  have hun := fun i hi j hj ↦ hu i (ht hi) j (ht hj)
  rcases hc with hc|hc
  · obtain ⟨p,hp,l,hl,hne⟩ := one_lt_card.mp (show 1 < T.card by omega)
    have := hb T (allThree_covered hex hsub hhit hun hc hp)
      ⟨p,hp,l,hl,hne,hun p hp l hl hne⟩
    omega
  · have ha : Isolated h T := by
      refine ⟨hsub,hhit,hun,?_⟩
      intro i hi j hj l hl hij hil hjl
      exact hc _ (insert_subset hi (insert_subset hj (singleton_subset_iff.mpr hl)))
        (card_eq_three.mpr ⟨i,j,l,hij,hil,hjl,rfl⟩)
    have := ha.bound hex
    omega

end GroupOptimization.TrimodularIP.Obstruction
