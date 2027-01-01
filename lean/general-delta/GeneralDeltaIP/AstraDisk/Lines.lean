import GeneralDeltaIP.AstraDisk.Chain
import Schoenflies.Line

/-! # Avoiding a finite union of supporting lines -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Metric
open scoped Classical

variable {x y z w : Plane} {A B C D : Set Plane} {S : Set (Plane × Plane)} {O : Set Sphere}

open Schoenflies.Plane

lemma seg_line : seg x y ⊆ line x y := by
  rw [seg,segment_eq_image']
  rintro _ ⟨t,_,rfl⟩
  exact ⟨t,by rw [AffineMap.lineMap_apply_module']; dsimp; abel⟩

lemma line_unique (hx : x ∈ line z w) (hy : y ∈ line z w) (ne : x ≠ y) :
    line x y = line z w := by
  rw [line_eq_affineSpan] at hx hy
  rw [line_eq_affineSpan,line_eq_affineSpan,affineSpan_pair_eq_of_mem_of_mem_of_ne hx hy ne]

lemma leftLine (x y : Plane) : x ∈ line x y := seg_line (left_mem_segment ..)
lemma rightLine (x y : Plane) : y ∈ line x y := seg_line (right_mem_segment ..)

lemma excluded (h : z ∉ line x y) (ne : x ≠ y) : y ∉ seg x z := by
  intro hy
  apply h
  rw [line_unique (leftLine x z) (seg_line hy) ne]
  exact rightLine _ _

lemma uniqueOverlap (h : y ∉ line z w) : (seg x y ∩ seg z w).Subsingleton := by
  intro p hp q hq
  by_contra ne
  apply h
  rw [← line_unique (seg_line hp.2) (seg_line hq.2) ne,
    line_unique (seg_line hp.1) (seg_line hq.1) ne]
  exact rightLine _ _

lemma skipLine (ho : IsOpen A) (ha : A.Nonempty) (x y : Plane) : (A \ line x y).Nonempty := by
  by_contra hn
  have sub : A ⊆ line x y := fun z hz ↦ by_contra fun ne ↦ hn ⟨z,hz,ne⟩
  obtain ⟨p,hp⟩ := ha
  let f := fun t : ℝ ↦ p + t • mk 1 0
  let g := fun t : ℝ ↦ p + t • mk 0 1
  have hf : Continuous f := by unfold f; fun_prop
  have hg : Continuous g := by unfold g; fun_prop
  obtain ⟨t,ht,hf',hg'⟩ := (show ∃ t : ℝ, 0 < t ∧ f t ∈ A ∧ g t ∈ A from by
    obtain ⟨ε,pos,h⟩ := Metric.isOpen_iff.mp ((ho.preimage hf).inter (ho.preimage hg)) 0
      (by simpa [f,g] using hp)
    refine ⟨ε/2,by positivity,h ?_⟩
    rw [mem_ball,Real.dist_eq,sub_zero,abs_of_pos (by positivity)]
    linarith)
  have ne : p ≠ f t := by
    intro eq
    have h := congrArg (fun v : Plane ↦ v 0) eq
    simp [f] at h
    linarith
  have h := sub hg'
  rw [← line_unique (sub hp) (sub hf') ne] at h
  obtain ⟨s,hs⟩ := h
  have eq := congrArg (fun v : Plane ↦ v 1) hs
  simp [AffineMap.lineMap_apply_module',f,g] at eq
  linarith

lemma skipLines (hs : S.Finite) (ho : IsOpen A) (ha : A.Nonempty) :
    ∃ p ∈ A, ∀ e ∈ S, p ∉ line e.1 e.2 := by
  induction S,hs using Set.Finite.induction_on generalizing A with
  | empty => simpa [Set.Nonempty] using ha
  | @insert e T _ _ ih =>
    obtain ⟨p,⟨hp,off⟩,rest⟩ := ih (ho.sdiff (isClosed_line e.1 e.2)) (skipLine ho ha _ _)
    exact ⟨p,hp,forall_mem_insert.mpr ⟨off,rest⟩⟩

lemma avoidCarrier (hs : S.Finite) (ho : IsOpen A) (ha : A.Nonempty) :
    (A \ carrier S).Nonempty := by
  obtain ⟨p,hp,off⟩ := skipLines hs ho ha
  refine ⟨p,hp,?_⟩
  intro h
  obtain ⟨e,he,hm⟩ := mem_iUnion₂.mp h
  exact off e he (seg_line hm)

lemma carrierHits (hs : S.Finite) (h : ∀ e ∈ S, y ∉ line e.1 e.2) :
    (seg x y ∩ carrier S).Finite := by
  unfold carrier
  simp only [inter_iUnion]
  apply hs.biUnion
  intro e he
  exact (uniqueOverlap (h e he)).finite

end GroupOptimization.GeneralDeltaIP.Astra.Disk
