import TrimodularIP.Caps.Crossing

/-! # The three-column obstruction to losing a star (Claim 7.F) -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Caps

open Circuits Representatives Sites Sites.Projection Linkage Matrix Finset Function
open scoped Classical

variable {ι κ τ : Type} [Fintype ι] {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ : Fin n → ℤ} {I J S T : Finset ι}
  {u : τ → Fin n → ℝ} {x y z d : Fin n → ℝ}

variable [Fintype κ] {h : LocalData D F γ I} {i j k : ι} {r s : κ} {P : Form n}
variable {l : ι} {a b e : S} {μ : Fin n → ℝ}


omit [Fintype κ] in
theorem missingValue (h : LocalData D F γ I) (hl : x ∈ Lifts D I l)
    (hr : PairRow D F I a.val b.val r) (hn : ¬ leafGraph D F I S x a b) :
    centered F r x = -1/3 := by
  obtain ⟨q,hq,rfl⟩ := hl
  exact (centered_lift h hq r).resolve_left (fun he ↦ hn ⟨_,hr,he⟩)

theorem Leaves.edge (L : Leaves D F I S l) (h : LocalData D F γ I)
    (hx : Excludes D F γ) (hc : Complete h) (ht : TripleFree D I S)
    (hl : x ∈ Lifts D I l) (hd : Turn D I x d) (hl' : x+d ∈ Lifts D I l) :
    ∃ U : S → Fin n → ℝ, LiftFamily D I Subtype.val U ∧ Edge D Subtype.val U d ∧
      ExactTrace D F I Subtype.val (attachDir x U) some none := by
  let R := leafRows D F I S l
  have hi := L.intersecting
  let c := total F R
  have hcd : c d = 0 := by
    unfold c total
    rw [LinearMap.sum_apply]
    apply sum_eq_zero
    intro r hr
    have hu := Leaves.through hr
    have he := universalLift hu hl'
    rw [map_add,universalLift hu hl] at he
    linarith
  have hlo : Lower D I c l (c x) := by
    intro y hy
    simp only [c,total,LinearMap.sum_apply]
    apply sum_le_sum
    intro r hr
    have hu := Leaves.through hr
    rw [universalLift hu hl]
    exact ((universal_iff h L.center (hi.free _ hr)).mp hu).1 _ hy
  have hn : NoMulti D I (insert l (univ.image (Subtype.val : S → ι))) := by
    rw [site_image];exact (spokeTripleFree h hx ht L.spokes).noMulti h hx
  obtain ⟨U,hU,hed,hj⟩ := exposeJoint h L.center hl (liftFiber h hl').1 hd.kernel
    (hd.incident h L.center hl (fun _ hz ↦ hz)) hi.totalFree hcd hlo
    (p := (Subtype.val : S → ι)) (fun t ↦ L.inside t.property) Subtype.val_injective
    (fun t he ↦ L.outside (he.symm ▸ t.property)) hn
  exact ⟨U,hU.1,hed,L.exactPairs h hc hl hU.1 hj (L.traces h hx hl hU)⟩

set_option maxHeartbeats 800000 in
theorem Leaves.starLoss (L : Leaves D F I S l) (h : LocalData D F γ I)
    (hx : Excludes D F γ) (hc : Complete h) (ht : TripleFree D I S)
    (hl : x ∈ Lifts D I l) (hd : Turn D I x d) (hl' : x+d ∈ Lifts D I l)
    (hs : 4 ≤ S.card) (hg : Star (leafGraph D F I S x) e)
    (hg' : Edgeless (leafGraph D F I S (x+d))) : False := by
  obtain ⟨a,b,ha,_,hb,_,hab⟩ := otherPair (by simpa using hs : 4 ≤ Fintype.card S) e e
  obtain ⟨r,hr,hxr⟩ := (hg e a ha.symm).mpr (.inl rfl)
  obtain ⟨s,hs',hxs⟩ := (hg e b hb.symm).mpr (.inl rfl)
  obtain ⟨U,hu,hed,hE⟩ := L.edge h hx hc ht hl hd hl'
  obtain ⟨t,ht'⟩ := hE.pairs a b hab
  have hxt := missingValue h hl ht' (fun hh ↦ ((hg a b hab).mp hh).elim ha hb)
  have hd1 : centered F r d = -1 := by
    have := missingValue h hl' hr (hg' _ _ ha.symm)
    rw [map_add] at this;linarith
  have hd2 : centered F s d = -1 := by
    have := missingValue h hl' hs' (hg' _ _ hb.symm)
    rw [map_add] at this;linarith
  have hd3 : centered F t d = 0 := by
    have := missingValue h hl' ht' (hg' _ _ hab)
    rw [map_add] at this;linarith
  have f₁ := hE.trace _ _ ha.symm _ hr
  have f₂ := hE.trace _ _ hb.symm _ hs'
  have f₃ := hE.trace _ _ hab _ ht'
  simp only [attachDir] at f₁ f₂ f₃
  obtain ⟨j,_,hj⟩ := hd.active
  have bd := centeredMinor h.rows (pivotEdge h hu hed hj) ![r,s,t] ![some a,some b,none]
  norm_num [Matrix.det_fin_three,attachDir,f₁,f₂,f₃,ha,hb,hab,hab.symm,hd1,hd2,hd3] at bd
  ring_nf at bd
  norm_num at bd

theorem Leaves.alwaysEmpty (L : Leaves D F I S l) (h : LocalData D F γ I)
    (hx : Excludes D F γ) (hc : Complete h) (ht : TripleFree D I S)
    (hs : 4 ≤ S.card) (hn : Edgeless (hitGraph h S l))
    (hl : x ∈ Lifts D I l) : Edgeless (leafGraph D F I S x) := by
  have w := L.law h hx hc ht hs
  obtain ⟨y,hy,he⟩ := L.emptyLift h hx ht w (by omega) hn
  by_contra hm
  obtain ⟨z,d,hz,hg,hd,hz',hg'⟩ := crossing h L.center
    (fun x ↦ ¬ Edgeless (leafGraph D F I S x)) hl hm hy (not_not.mpr he)
  obtain ⟨e,he⟩ := (w.classify _ hz).resolve_left hg
  exact L.starLoss h hx hc ht hz hd hz' hs he (not_not.mp hg')

end GroupOptimization.TrimodularIP.Caps
