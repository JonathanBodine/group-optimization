import TrimodularIP.Caps.Transfer
import TrimodularIP.Caps.Spread

/-! # No new marks and descent of their number -/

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


def marks (D : Matrix ι (Fin n) ℤ) (I S : Finset ι) :=
  S.powerset.filter (Marked D I)

@[simp] theorem memMarks : U ∈ marks D I S ↔ U ⊆ S ∧ Marked D I U := by simp [marks]

theorem counted (hs : m.Correspond S S') : S.card = S'.card := by
  obtain ⟨_,ht,he⟩ := corresponding m hs.1
  rw [← sameTargets ht hs];exact he

namespace Removed

theorem noNew (R : Removed h h' m T) (A : Cap h S) (hx : Excludes D F γ) (hc : Complete h)
    (ht : T ⊆ S) (hm : Marked D I T) (hu : U ⊆ S) (hU : m.Correspond U U')
    (hm' : Marked D' I' U') : Marked D I U := by
  by_contra hn
  obtain ⟨i,j,k,eq,s,pr,hk,hs⟩ := A.survivor hx hc ht hm hu ((counted hU).trans hm'.1) hn
  subst U
  let a : I := ⟨i,hU.1 (by simp)⟩
  let b : I := ⟨j,hU.1 (by simp)⟩
  let e : I := ⟨k,hU.1 (by simp)⟩
  have he : m.Correspond {i,j,k} {(m.e a).val,(m.e b).val,(m.e e).val} := by
    simpa only [singleton_union] using (SitesMap.Correspond.single m a).union
      ((SitesMap.Correspond.single m b).union (SitesMap.Correspond.single m e))
  rw [sameTargets hU he] at hm'
  obtain ⟨s',fs',_,he'⟩ := R.keep s pr.free hs
  exact hk ((he' e).mpr ((spans_single h' (no_two h' R.excludes) fs'
    ((he' a).mp pr.left) ((he' b).mp pr.right)).2.2 _ hm'))

theorem fewer (R : Removed h h' m T) (A : Cap h S) (hx : Excludes D F γ) (hc : Complete h)
    (ht : T ⊆ S) (hm : Marked D I T) (hs : m.Correspond S S') :
    (marks D' I' S').card < (marks D I S).card := by
  have chooseU (U : Finset ι) : ∃ V, U ⊆ I → m.Correspond U V := by
    by_cases hu : U ⊆ I
    · obtain ⟨_,hv,_⟩ := corresponding m hu
      exact ⟨_,fun _ ↦ hv⟩
    exact ⟨∅,fun e ↦ (hu e).elim⟩
  choose f hf using chooseU
  have hsub : marks D' I' S' ⊆ ((marks D I S).erase T).image f := by
    intro V hv
    obtain ⟨hv',hm'⟩ := memMarks.mp hv
    obtain ⟨U,hu,_⟩ := corresponding m.inverse (hv'.trans hs.2.1)
    have hu' : m.Correspond U V := hu.symm
    have hsu := (sameSubset hu' hs).mpr hv'
    have hn : U ≠ T := by rintro rfl; exact R.unmark _ hu' hm'
    exact mem_image.mpr ⟨U,mem_erase.mpr ⟨hn,memMarks.mpr ⟨hsu,R.noNew A hx hc ht hm hsu hu' hm'⟩⟩,
      sameTargets (hf _ hu'.1) hu'⟩
  exact lt_of_le_of_lt ((card_le_card hsub).trans card_image_le)
    (card_erase_lt_of_mem (memMarks.mpr ⟨ht,hm⟩))

theorem leaves (R : Removed h h' m T) (L : Leaves D F I S l)
    (ht : T ⊆ S) (hm : Marked D I T) (hs : m.Correspond S S') :
    Leaves D' F' I' S' (m.e ⟨l,L.center⟩).val := by
  let p : I := ⟨l,L.center⟩
  refine ⟨(m.e p).property,hs.2.1,mt (hs.2.2 p).mp L.outside,fun i hi ↦ ?_⟩
  obtain ⟨a,ha,rfl⟩ := preimageSite hs hi
  obtain ⟨r,hw⟩ := L.spokes _ ha
  have hn : ¬ ∀ j ∈ T, Through D F I r j := by
    intro he
    obtain ⟨j,hj,hj'⟩ := exists_mem_notMem_of_card_lt_card
      (show ({a.val} : Finset ι).card < T.card by simp [hm.1])
    exact hw.privateLeaf _ (ht hj) (mt mem_singleton.mpr hj') (he _ hj)
  obtain ⟨s,fs,_,he⟩ := R.keep r hw.free hn
  refine ⟨s,fs,(he p).mp hw.center,(he a).mp hw.leaf,fun j hj hji h' ↦ ?_⟩
  obtain ⟨b,hb,rfl⟩ := preimageSite hs hj
  exact hw.privateLeaf _ hb ((neSites m).mp hji) ((he b).mpr h')

end Removed

end GroupOptimization.TrimodularIP.Caps
