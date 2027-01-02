import TrimodularIP.Caps.AtMost
import TrimodularIP.Caps.Mandatory

/-! # Private leaves after removing marks (Claim 7.F) -/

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


def leafRows (D : Matrix ι (Fin n) ℤ) (F : Matrix κ (Fin n) ℝ) (I S : Finset ι) (l : ι) :=
  univ.filter fun r ↦ ∃ i ∈ S, Spoke D F I S l i r

def leafIndex (S : Finset ι) (l : ι) : Option S → ι := fun a ↦ a.elim l Subtype.val

omit [Fintype ι] in
theorem leafImage (S : Finset ι) (l : ι) :
    univ.image (leafIndex S l) = insert l S := by
  ext i
  simp [leafIndex,Option.exists,eq_comm]

namespace Leaves

omit [Fintype κ] in
theorem distinct (L : Leaves D F I S l) : Injective (leafIndex S l) := by
  rintro (_|a) (_|b) he
  · rfl
  · exact (L.outside ((show l = b.val from he).symm ▸ b.property)).elim
  · exact (L.outside ((show a.val = l from he) ▸ a.property)).elim
  exact congrArg some (Subtype.ext he)

theorem through (hr : r ∈ leafRows D F I S l) :
    Through D F I r l := by
  obtain ⟨_,_,hw⟩ := (mem_filter.mp hr).2
  exact hw.center

theorem intersecting (L : Leaves D F I S l) : Intersecting D F I (leafRows D F I S l) := by
  refine ⟨fun r hr ↦ ?_,fun r hr s hs _ ↦ ⟨l,L.center,through hr,through hs⟩⟩
  obtain ⟨_,_,hw⟩ := (mem_filter.mp hr).2
  exact hw.free

theorem joint (L : Leaves D F I S l) (h : LocalData D F γ I) (hx : Excludes D F γ)
    (ht : TripleFree D I S) (hl : x ∈ Lifts D I l) :
    ∃ u : S → Fin n → ℝ, Joint D (attachDir x u) ∧
      Selected D I Subtype.val u (total F (leafRows D F I S l)) := by
  have hi : ∀ i, leafIndex S l i ∈ I := by
    rintro (_|i)
    · exact L.center
    exact L.inside i.property
  obtain ⟨c,w,⟨hg,hw,hm⟩,he⟩ := simultaneousPrescribed h hx L.intersecting hi
    L.distinct none hl (fun _ hr ↦ through hr)
  have htf : TripleFree D I (univ.image (leafIndex S l)) := by
    rw [leafImage];exact spokeTripleFree h hx ht L.spokes
  let u := fun t ↦ w (some t)
  have hw' : attachDir x u = w := by ext a;cases a <;> simp [attachDir,u,he]
  refine ⟨u,by rw [hw']; exact selectedJoint h hx hw hg htf,
    ⟨fun t ↦ L.inside t.property,Subtype.val_injective,fun t ↦ hw.1.lifts (some t)⟩,
    L.intersecting.totalFree,?_⟩
  intro t y hy
  simp only [total,LinearMap.sum_apply]
  exact sum_le_sum fun r hr ↦ hm _ hr (some t) y hy

variable {U : S → Fin n → ℝ}

theorem traces (L : Leaves D F I S l) (h : LocalData D F γ I) (hx : Excludes D F γ)
    (hl : x ∈ Lifts D I l) (hu : Selected D I Subtype.val U (total F (leafRows D F I S l))) :
    SpokeTrace F (attachDir x U) some none := by
  intro i
  obtain ⟨r,hw⟩ := L.spokes _ i.property
  refine ⟨r,fun k ↦ ?_,universalLift hw.center hl⟩
  by_cases hk : k = i
  · subst k
    rw [ite_eq_left rfl]
    exact universalLift hw.leaf (hu.1.lifts i)
  rw [ite_eq_right hk]
  have hr : r ∈ leafRows D F I S l := mem_filter.mpr ⟨mem_univ _,_,i.property,hw⟩
  have hlo := L.intersecting.simultaneousAt h hx (L.inside k.property) (hu.1.lifts k)
    (hu.2.2 k) hr
  have hm := missedAtMinimum h (hu.1.lifts k) hlo
    (hw.privateLeaf _ k.property (Subtype.val_injective.ne hk))
  exact hm.trans (by ring)

omit [Fintype κ] in
theorem exclude (h : LocalData D F γ I)
    (hj : Joint D (attachDir x U)) (hs : SpokeTrace F (attachDir x U) some none)
    (hab : a ≠ b) (hae : a ≠ e) (hbe : b ≠ e) (r : κ)
    (ha : centered F r (U a) = 2/3) (hb : centered F r (U b) = 2/3)
    (he : centered F r (U e) = 2/3) : False := by
  have tr (i j k : S) (hij : i ≠ j) (hik : i ≠ k) :
      ∃ r, PrivateTrace F (attachDir x U) (some i) (some j) (some k) none r := by
    obtain ⟨r,hr,hx⟩ := hs i
    exact ⟨r,by simp [hr],by rw [hr,ite_eq_right hij.symm];ring,
      by rw [hr,ite_eq_right hik.symm];ring,hx⟩
  obtain ⟨_,hi⟩ := tr a b e hab hae
  obtain ⟨_,h₁⟩ := tr b a e hab.symm hbe
  obtain ⟨_,h₂⟩ := tr e a b hae.symm hbe.symm
  exact spokeExclusion h.rows hj hi h₁ h₂ r ha hb he

theorem exactPairs (L : Leaves D F I S l) (h : LocalData D F γ I) (hc : Complete h)
    (hl : x ∈ Lifts D I l) (hu : LiftFamily D I Subtype.val U)
    (hj : Joint D (attachDir x U)) (hs : SpokeTrace F (attachDir x U) some none) :
    ExactTrace D F I Subtype.val (attachDir x U) some none := by
  refine ⟨⟨_,hl⟩,fun i j hij ↦ pairRow
    (hc _ (L.inside i.property) _ (L.inside j.property) (Subtype.val_injective.ne hij)),?_⟩
  intro i j hij r hr k
  have hi := universalLift hr.left (hu.lifts i)
  have hj' := universalLift hr.right (hu.lifts j)
  change centered F r (U k) = _
  split
  · next he => rcases he with rfl|rfl <;> assumption
  next he =>
    push Not at he
    have hm := exclude h hj hs hij (Ne.symm he.1) (Ne.symm he.2) r hi hj'
    obtain ⟨q,hq,hq'⟩ := hu.lifts k
    rw [← hq'] at hm ⊢
    exact ((centered_lift h hq r).resolve_left hm).trans (by ring)

end Leaves

end GroupOptimization.TrimodularIP.Caps
