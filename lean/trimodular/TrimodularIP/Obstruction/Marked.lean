import TrimodularIP.Obstruction.LeafStep
import TrimodularIP.Linkage.Triple

/-! # Lemma 6.11, the all-marked case -/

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

def Complete (D : Matrix ι (Fin n) ℤ) (I S : Finset ι) :=
  ∀ T ⊆ S, T.card = 3 → Marked D I T

theorem Complete.pos_pair (hm : Complete D I S) (h : LocalData D F γ I)
    (hex : Excludes D F γ) (hs : S ⊆ I) (hc : S.card = 5)
    (hi : i ∈ S) (hj : j ∈ S) (hne : i ≠ j) : PosPair D I i j := by
  have h3 (a) (ha : a ∈ S) (hai : a ≠ i) (haj : a ≠ j) : Marked D I {i,j,a} :=
    hm _ (insert_subset hi (insert_subset hj (singleton_subset_iff.mpr ha))) (by
      simp [hne,hai.symm,haj.symm])
  have hh : ¬ CenteredCertificate D F I i j := by
    intro ha
    have hs' : ¬ S ⊆ ({i,j} : Finset ι) := by
      intro hp
      have := card_le_card hp
      simp [hne,hc] at this
    obtain ⟨a,ha',hn⟩ := not_subset.mp hs'
    simp only [mem_insert,mem_singleton,not_or] at hn
    obtain ⟨k,hk⟩ := triple_forward h (no_two h hex) (h3 a ha' hn.1 hn.2) ha
    have hu (l) (hl : l ∈ S) : Universal D I (centered F k) l := by
      by_cases hli : l = i
      · exact hli.symm ▸ hk.1
      by_cases hlj : l = j
      · exact hlj.symm ▸ hk.2.1
      exact hk.2.2 _ (h3 _ hl hli hlj)
    obtain ⟨T,hT,hc',hm'⟩ := (five h hex hs hu).1 S Subset.rfl hc
    exact hm' (hm T hT hc')
  rcases certificates h hex (hs hi) (hs hj) hne with hh'|⟨P,hp,hf,he⟩
  · exact (hh (.inl hh')).elim
  have hu := he i (by simp)
  have hv := he j (by simp)
  rcases hp with ⟨a,rfl⟩|hp
  · exact ⟨a,hu,hv⟩
  exact (hh (.inr ⟨P,hp,hf,hu,hv⟩)).elim

theorem Isolated.marked (H : Isolated h S) (hex : Excludes D F γ)
    (hc : S.card = 5) (hm : Complete D I S) : False := by
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < S.card by omega)
  obtain ⟨k,w,W⟩ := witness h (H.subset hp) (no_two h hex) (H.hit p hp)
  obtain ⟨r,hr⟩ := lift_exists h (H.subset hp)
  have hx : realVec r ∈ Lifts D I p := ⟨r,hr,rfl⟩
  let L := S.erase p
  have hl : L ⊆ I := (erase_subset _ _).trans H.subset
  have hn : p ∉ L := notMem_erase _ _
  have hp' (i) (hi : i ∈ L) : PosPair D I p i :=
    hm.pos_pair h hex H.subset hc hp (mem_erase.mp hi).2 (mem_erase.mp hi).1.symm
  have h4 : Fintype.card L = 4 := by rw [Fintype.card_coe,card_erase_of_mem hp,hc]
  let m := (Fintype.equivFinOfCardEq h4).symm
  refine four_mutually_adjacent (tangentBox_unit h.rows I L w (realVec r)) L ?_
    ⟨Subtype.val ∘ m,Subtype.val_injective.comp m.injective,fun i ↦ (m i).property,?_⟩
  · intro v hv hnon
    obtain ⟨d,hd⟩ := (mem_inside.mp hv.elementary.mem).1
    have E : LeafStep D I L w (realVec r) d v := ⟨hv,hnon,hd⟩
    exact ⟨E.one h hx hl hn (H.subset hp) (no_two h hex) hp',E.four h hx hl hn (H.subset hp) W⟩
  intro i j hij
  exact H.adjacent hex hp W hx (m i).property (m j).property
    (fun e ↦ hij (m.injective (Subtype.ext e)))

end GroupOptimization.TrimodularIP.Obstruction
