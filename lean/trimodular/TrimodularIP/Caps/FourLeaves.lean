import TrimodularIP.Caps.Fewer

/-! # The two shifts for four private leaves (Claim 7.F) -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Caps

open Circuits Representatives Sites Sites.Projection Linkage Matrix Finset Function
open scoped Classical

variable {ι κ τ : Type} [Fintype ι] {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ : Fin n → ℤ} {I J S T : Finset ι}
  {u v : Option T → Fin n → ℝ} {x y z d : Fin n → ℝ}

variable [Fintype κ] {l : ι} {a b e : T} {r s : κ} {c : Form n}

variable {q : Fin n → ℤ} {i j k : ι}

variable {ι' κ' : Type} [Fintype ι'] [Fintype κ']
  {D' : Matrix ι' (Fin n) ℤ} {F' : Matrix κ' (Fin n) ℝ}
  {γ' : Fin n → ℤ} {I' T' S' : Finset ι'} {μ : Fin n → ℝ}
  {h : LocalData D F γ I} {h' : LocalData D' F' γ' I'}
  {m : SitesMap D F D' F' (thirdStep q) I I'} {U : Finset ι} {U' : Finset ι'}


theorem fourDichotomy (A : Cap h S) (hx : Excludes D F γ) (hs : S.card = 4)
    (ht : T ⊆ S) (hm : Marked D I T) (hu : U ⊆ S) (hn : Marked D I U)
    (he : T ≠ U) : ∀ V ⊆ S, V.card = 3 → Marked D I V := by
  have hsu := union_subset ht hu
  have hu' : T ∪ U = S := by
    apply eq_of_subset_of_card_le hsu
    have hlt : T.card < (T ∪ U).card := card_lt_card ⟨subset_union_left,fun hh ↦
      he (eq_of_subset_of_card_le (subset_union_right.trans hh) (by rw [hm.1,hn.1])).symm⟩
    rw [hs];rw [hm.1] at hlt;omega
  have hc := card_union_add_card_inter T U
  rw [hu',hs,hm.1,hn.1] at hc
  obtain ⟨i,j,hij,heq⟩ := card_eq_two.mp (show (T ∩ U).card = 2 by omega)
  obtain ⟨hi,hi'⟩ := mem_inter.mp (show i ∈ T ∩ U by simp [heq])
  obtain ⟨hj,hj'⟩ := mem_inter.mp (show j ∈ T ∩ U by simp [heq])
  obtain ⟨r,pr⟩ := pairRow (A.pair _ (ht hi) _ (ht hj) hij)
  intro V hv hc
  refine A.forced hx hv hc ⟨r,pr.free,fun k hk ↦ ?_⟩
  have hk' := hv hk
  rw [← hu'] at hk'
  exact (mem_union.mp hk').elim (markedThrough h hx hm hi hj hij pr k)
    (markedThrough h hx hn hi' hj' hij pr k)

theorem afterOne (L : Leaves D F I S l) (hx : Excludes D F γ) (hc : Complete h)
    (hs : S.card = 4) (hu : U ⊆ S) (h3 : U.card = 3) (hn : ¬ Marked D I U) :
    Cap h (insert l S) ∨ FullStar h S l := by
  by_cases ht : TripleFree D I S
  · exact L.unmarked h hx hc ht hs.ge
  unfold TripleFree at ht
  push Not at ht
  obtain ⟨T,ht,hm⟩ := ht
  obtain ⟨q,ι',κ',fi,fk,D',F',γ',I',m,h',R⟩ := remove (L.restrict ht) hx hc hm
  obtain ⟨S',hs',he⟩ := corresponding m L.inside
  have ht' : TripleFree D' I' S' := by
    intro V hv hV
    obtain ⟨W,hw,_⟩ := corresponding m.inverse (hv.trans hs'.2.1)
    have hw' : m.Correspond W V := hw.symm
    have hwS := (sameSubset hw' hs').mpr hv
    have A := L.cap hx hc
    have hm' := R.noNew A hx hc ht hm hwS hw' hV
    by_cases heq : T = W
    · subst W
      exact R.unmark V hw' hV
    exact hn (fourDichotomy A hx hs ht hm hwS hm' heq U hu h3)
  exact returnLeaves h hs' ⟨l,L.center⟩ ((R.leaves L ht hm hs').unmarked h' R.excludes
    (hc.transfer h' m) ht' (he.symm.trans hs).ge)

theorem fourLeaves (h : LocalData D F γ I) (hx : Excludes D F γ) (hc : Complete h) :
    FourLeaves h := by
  intro S l L hs
  by_cases ht : TripleFree D I S
  · exact L.unmarked h hx hc ht hs.ge
  unfold TripleFree at ht
  push Not at ht
  obtain ⟨T,ht,hm⟩ := ht
  obtain ⟨q,ι',κ',fi,fk,D',F',γ',I',m,h',R⟩ := remove (L.restrict ht) hx hc hm
  obtain ⟨S',hs',he⟩ := corresponding m L.inside
  obtain ⟨T',ht',he'⟩ := corresponding m (ht.trans L.inside)
  exact returnLeaves h hs' ⟨l,L.center⟩ (afterOne (R.leaves L ht hm hs') R.excludes
    (hc.transfer h' m) (he.symm.trans hs) ((sameSubset ht' hs').mp ht)
    (he'.symm.trans hm.1) (R.unmark T' ht'))

end GroupOptimization.TrimodularIP.Caps
