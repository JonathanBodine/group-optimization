import TrimodularIP.Linkage.Faces

/-! # Building the prism data of Lemma 6.3(b) on a general affine slice -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Linkage

open Circuits Representatives Sites Sites.Projection Matrix Finset Function
open scoped Classical

variable {ι κ τ : Type} [Fintype ι] {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ r : Fin n → ℤ}
  {x y z d e : Fin n → ℝ} {V : Submodule ℝ (Fin n → ℝ)}
  {S : Finset τ} {L : τ → Set (Fin n → ℝ)}

/-- Minkowski sum with arbitrary contributing lift sets, including restrictions to
a minimizing face. The translation space can include its cost equality. -/
def HullSum (D : Matrix ι (Fin n) ℤ) (V : Submodule ℝ (Fin n → ℝ))
    (x : Fin n → ℝ) (S : Finset τ) (L : τ → Set (Fin n → ℝ)) :=
  ∀ y, Slice D V x y ↔ ∃ v, Recedes D V v ∧ ∃ u : τ → Fin n → ℝ,
    (∀ j ∈ S, u j ∈ convexHull ℝ (L j)) ∧ y = v + ∑ j ∈ S, u j

omit [Fintype ι] in
theorem HullSum.split (h : HullSum D V x S L)
    (ha : ∀ j ∈ S, ∀ q ∈ L j, Avoids D e q) (hy : Slice D V x y) :
    ∃ q v, Slice D V x q ∧ Avoids D e q ∧ Recedes D V v ∧ q + v = y := by
  obtain ⟨v,hv,u,hu,rfl⟩ := (h y).mp hy
  refine ⟨_,v,(h _).mpr ⟨0,⟨V.zero_mem,by simp⟩,u,hu,(zero_add _).symm⟩,
    ?_,hv,add_comm _ _⟩
  intro i hi
  rw [map_sum]
  refine sum_eq_zero fun j hj ↦ ?_
  have he : convexHull ℝ (L j) ⊆ (LinearMap.ker (position D i) : Set _) :=
    convexHull_min (fun q hq ↦ ha j hj q hq i hi) (LinearMap.ker (position D i)).convex
  exact he (hu j hj)

theorem slice_open (hx : Slice D V z x) (hy : Slice D V z y) (hb : Below D y x) :
    ∃ q, Slice D V z q ∧ x ∈ openSegment ℝ y q := by
  obtain ⟨t,ht,hs⟩ := short Set.finite_univ (fun i ↦ position D i x)
    (fun i ↦ position D i (y - x)) (fun i _ ↦ hx.2 i)
    (fun i _ hi ↦ by simp [hi,hb i hi])
  refine ⟨x - t • (y-x),⟨?_,fun i ↦ ?_⟩,t/(1+t),1/(1+t),by positivity,by positivity,?_,?_⟩
  · rw [sub_right_comm]
    exact V.sub_mem hx.1 (V.smul_mem _ (by simpa using V.sub_mem hy.1 hx.1))
  · change 0 ≤ position D i _
    rw [map_sub,map_smul,sub_nonneg]
    exact hs _ trivial
  · field_simp
    ring
  ext i
  simp
  field_simp
  ring

/-- The symmetric parametrization allows a singleton when d is zero. -/
def chord (x d : Fin n → ℝ) : Set (Fin n → ℝ) :=
  {y | ∃ a : ℝ, -1 ≤ a ∧ a ≤ 1 ∧ y = x + a • d}

theorem chord_cost (hf : IsExtreme ℝ {q | Slice D V x q} (chord x d)) :
    ∃ c : Form n, (∀ q, Slice D V x q → c x ≤ c q) ∧
      (∀ q, Slice D V x q ∧ c q = c x ↔ q ∈ chord x d) ∧
      ∀ v, Recedes D V v → v ≠ 0 → 0 < c v := by
  have hm : x ∈ chord x d := ⟨0,by norm_num,by norm_num,by simp⟩
  have hx : Slice D V x x := hf.subset hm
  obtain ⟨c,hc,hz⟩ := expose_zeros D V x x
  have he := ((hz x).mpr ⟨hx,fun _ h ↦ h⟩).2
  have eq (q) : Slice D V x q ∧ c q = c x ↔ q ∈ chord x d := by
    rw [he,hz]
    constructor
    · rintro ⟨hq,hb⟩
      obtain ⟨w,hw,ho⟩ := slice_open hx hq hb
      exact hf.left_mem_of_mem_openSegment hq hw hm ho
    intro hq
    refine ⟨hf.subset hq,fun i hi ↦ ?_⟩
    obtain ⟨a,_,_,rfl⟩ := hq
    have hp : Slice D V x (x + d) := hf.subset ⟨1,by norm_num,le_rfl,by simp⟩
    have hn : Slice D V x (x - d) := hf.subset ⟨-1,le_rfl,by norm_num,by simp [sub_eq_add_neg]⟩
    have h₁ : 0 ≤ position D i (x + d) := hp.2 i
    have h₂ : 0 ≤ position D i (x - d) := hn.2 i
    rw [map_add] at h₁
    rw [map_sub] at h₂
    simp [hi,show position D i d = 0 by linarith]
  refine ⟨c,fun q hq ↦ he.le.trans (hc _ hq),eq,fun v hv hn ↦ ?_⟩
  have hnon := hc _ (hv.add hx)
  rw [map_add,he,zero_add] at hnon
  refine lt_of_le_of_ne hnon fun hzero ↦ ?_
  obtain ⟨i,hi⟩ := exists_coord hn
  have hi' := abs_pos.mpr hi
  let t := (|d i| + 1) / |v i|
  have ht : 0 < t := by unfold t; positivity
  obtain ⟨a,ha,hb,heq⟩ := (eq _).mp ⟨(hv.scale ht.le).add hx,by simp [← hzero]⟩
  have hmul : t * v i = a * d i := congrFun (add_left_cancel heq) i
  have hle := mul_le_mul_of_nonneg_right (abs_le.mpr ⟨ha,hb⟩) (abs_nonneg (d i))
  rw [← abs_mul,← hmul,abs_mul,abs_of_pos ht,div_mul_cancel₀ _ hi'.ne'] at hle
  linarith

theorem HullSum.prism (h : HullSum D V x S L)
    (ha : ∀ j ∈ S, ∀ q ∈ L j, Avoids D (realVec r) q)
    (hm : MassRows D F γ) (hr : PositionRay D r) (hv : realVec r ∈ V)
    (hf : IsExtreme ℝ {q | Slice D V x q} (chord x d)) :
    ∃ c i, Prism D V x (realVec r) c i ∧
      ∀ q, Slice D V x q ∧ c q = c x ↔ q ∈ chord x d := by
  obtain ⟨c,ho,he,hs⟩ := chord_cost hf
  obtain ⟨i,hi⟩ := exists_coord hr.1.elementary.ne
  have hp := pivot_ray hm hr (i := i) (by
    apply (position_bit hm hr i).resolve_left
    rwa [position_apply,← realVec_mulVec])
  have hx : Slice D V x x := hf.subset ⟨0,by norm_num,by norm_num,by simp⟩
  exact ⟨c,i,⟨hx.2,⟨hv,hr.nonneg⟩,hp,fun _ ↦ h.split ha,ho,hs⟩,he⟩

end GroupOptimization.TrimodularIP.Linkage
