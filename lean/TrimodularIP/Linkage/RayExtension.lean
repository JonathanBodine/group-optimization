import TrimodularIP.Linkage.HullPrism

/-! # Lemma 6.3(b) from extreme points and nondegenerate segment faces -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Linkage

open Circuits Representatives Sites Sites.Projection Matrix Finset Function
open scoped Classical

variable {ι κ τ : Type} [Fintype ι] {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ r : Fin n → ℤ}
  {x y z d e : Fin n → ℝ} {V : Submodule ℝ (Fin n → ℝ)}
  {S : Finset τ} {L : τ → Set (Fin n → ℝ)}

omit [Fintype ι] in
theorem slice_rebase (hx : Slice D V z x) (y : Fin n → ℝ) :
    Slice D V x y ↔ Slice D V z y := by
  refine and_congr_left fun _ ↦ ⟨fun h ↦ ?_,fun h ↦ ?_⟩
  · simpa using V.add_mem h hx.1
  simpa using V.sub_mem h hx.1

omit [Fintype ι] in
theorem exposes_rebase (hx : Slice D V z x) {E : Set (Fin n → ℝ)}
    (h : Exposes D V x E) : Exposes D V z E := by
  obtain ⟨c,ho,he⟩ := h
  exact ⟨c,fun q hq ↦ ho q ((slice_rebase hx q).mpr hq),
    fun q ↦ by rw [← slice_rebase hx]; exact he q⟩

theorem HullSum.vertex_extension (h : HullSum D V z S L)
    (ha : ∀ j ∈ S, ∀ q ∈ L j, Avoids D (realVec r) q)
    (hm : MassRows D F γ) (hr : PositionRay D r) (hv : realVec r ∈ V)
    (hx : x ∈ Set.extremePoints ℝ {q | Slice D V z q}) :
    Exposes D V z {y | ∃ t : ℝ, 0 ≤ t ∧ y = x + t • realVec r} := by
  have hm' : Slice D V z x := hx.1
  have h' : HullSum D V x S L := fun q ↦ (slice_rebase hm' q).trans (h q)
  have hf : IsExtreme ℝ {q | Slice D V x q} (chord x 0) := by
    constructor
    · rintro q ⟨a,_,_,rfl⟩
      simpa using (slice_rebase hm' x).mpr hm'
    rintro q hq w hw y ⟨a,_,_,rfl⟩ ho
    simp only [smul_zero,add_zero] at ho
    exact ⟨0,by norm_num,by norm_num,by
      simpa using hx.2 ((slice_rebase hm' q).mp hq) ((slice_rebase hm' w).mp hw) ho⟩
  obtain ⟨c,i,hp,he⟩ := h'.prism ha hm hr hv hf
  apply exposes_rebase hm'
  apply hp.edge
  intro q hq hc
  obtain ⟨a,_,_,rfl⟩ := (he q).mp ⟨hq,hc⟩
  simp

theorem segment_chord (x y : Fin n → ℝ) :
    segment ℝ x y = chord ((1/2 : ℝ) • (x+y)) ((1/2 : ℝ) • (y-x)) := by
  rw [segment_eq_image]
  ext q
  constructor
  · rintro ⟨t,⟨ht,ht'⟩,rfl⟩
    refine ⟨2*t-1,by linarith,by linarith,?_⟩
    ext i
    simp
    ring
  rintro ⟨a,ha,hb,rfl⟩
  refine ⟨(1+a)/2,⟨by linarith,by linarith⟩,?_⟩
  ext i
  simp
  ring

theorem HullSum.edge_extension (h : HullSum D V z S L)
    (ha : ∀ j ∈ S, ∀ q ∈ L j, Avoids D (realVec r) q)
    (hm : MassRows D F γ) (hr : PositionRay D r) (hv : realVec r ∈ V)
    (hne : x ≠ y) (hf : IsExtreme ℝ {q | Slice D V z q} (segment ℝ x y)) :
    Exposes D V z {w | ∃ q ∈ segment ℝ x y, ∃ t : ℝ, 0 ≤ t ∧ w = q + t • realVec r} ∧
      (∀ a t : ℝ, a • (y-x) + t • realVec r = 0 → a = 0 ∧ t = 0) := by
  rw [segment_chord] at hf ⊢
  let m := (1/2 : ℝ) • (x+y)
  let d := (1/2 : ℝ) • (y-x)
  have hd : d ≠ 0 := smul_ne_zero (by norm_num : (1/2 : ℝ) ≠ 0) (sub_ne_zero.mpr hne.symm)
  have hx : Slice D V z m := hf.subset ⟨0,by norm_num,by norm_num,by simp [m]⟩
  have h' : HullSum D V m S L := fun q ↦ (slice_rebase hx q).trans (h q)
  have hf' : IsExtreme ℝ {q | Slice D V m q} (chord m d) := by
    rw [show {q | Slice D V m q} = {q | Slice D V z q} from Set.ext (slice_rebase hx)]
    exact hf
  obtain ⟨c,i,hp,he⟩ := h'.prism ha hm hr hv hf'
  obtain ⟨ho,hi⟩ := hp.twoFace hd he
  constructor
  · apply exposes_rebase hx
    convert ho using 1
    ext w
    constructor
    · rintro ⟨q,⟨a,ha,hb,rfl⟩,t,ht,rfl⟩
      exact ⟨a,t,ha,hb,ht,rfl⟩
    rintro ⟨a,t,ha,hb,ht,rfl⟩
    exact ⟨_,⟨a,ha,hb,rfl⟩,t,ht,rfl⟩
  intro a t hz
  have heq := hi (2*a) t (by
    unfold d
    rw [smul_smul,show (2*a)*(1/2) = a by ring]
    exact hz)
  exact ⟨by linarith [heq.1],heq.2⟩

end GroupOptimization.TrimodularIP.Linkage
