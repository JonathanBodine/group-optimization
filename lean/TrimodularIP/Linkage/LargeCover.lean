import TrimodularIP.Linkage.TripleClear

/-! # Lemma 6.10. Uniform cardinal bound for covers through unlinked pairs -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Linkage

open Circuits Representatives Sites Sites.Projection Matrix Finset Function
open scoped Classical

variable {ι κ τ : Type} [Fintype ι] {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ r : Fin n → ℤ} {I J S T : Finset ι}
  {x y z d : Fin n → ℝ} {i j a b : ι} {P c : Form n}

variable [Fintype κ] {h : LocalData D F γ I} {μ : Fin n → ℝ}

theorem LargeCover.impossible {q : Index ι κ → ℤ} (L : LargeCover h μ S q) : False := by
  obtain ⟨k,l,m,hk,hl,hm,hf,hp⟩ := L.triple_free
  obtain ⟨a,ha,ha'⟩ := proper L.global L.heavy L.maximal.2.1 L.pair
  obtain ⟨i,hi,j,hj,hne,hu⟩ := L.pair
  have hex := L.global.excludes
  have hs := L.maximal.1
  have htwo := no_two h hex
  have ho : Obstruction D F I (triple F k l m) :=
    ⟨htwo,hf,i,hs hi,j,hs hj,hne,hp _ hi,hp _ hj,
      unlinked_single h htwo (hs hi) (hs hj) hu⟩
  have hclear := triple_clear h hex ho rfl hk hl hs hp a
  have hn := triple_omitted h hex hs hi hj hu hf rfl hp ha (L.maximal.2.2 a ha ha') hclear
  exact adjacent_a h ho rfl (hs hi) ha (hp _ hi) hn hk hl hm
    (certificates h hex (hs hi) ha (by rintro rfl; contradiction))

theorem large (G : Global h μ) (hw : 2 < wt D I μ) (hc : Covered h S)
    (hp : ContainsPair h S) : S.card ≤ largeBound := by
  obtain ⟨T,ht,hm⟩ := extend_cover h (J := I) hc.1 hc
  refine (card_le_card ht).trans (le_of_not_gt fun hbig ↦ ?_)
  obtain ⟨i,hi,j,hj,hne,hu⟩ := hp
  obtain ⟨_,q,hq,hb,hs⟩ := hm.2.1
  exact LargeCover.impossible (q := q)
    ⟨G,hw,hm,⟨i,ht hi,j,ht hj,hne,hu⟩,hbig,hq,hb,hs⟩

end GroupOptimization.TrimodularIP.Linkage
