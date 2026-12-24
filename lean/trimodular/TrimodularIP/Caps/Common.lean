import TrimodularIP.Caps.Expose

/-! # Absence of opposite derivatives for intersecting centered rows -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Caps

open Circuits Representatives Sites Sites.Projection Linkage Matrix Finset Function
open scoped Classical

variable {ι κ τ : Type} [Fintype ι] {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ : Fin n → ℤ} {I J S T : Finset ι}
  {u : τ → Fin n → ℝ} {x y z d : Fin n → ℝ}


variable {i j k : ι} {a b : κ} {P c : Form n}

theorem liftFiber (h : LocalData D F γ I) (hx : x ∈ Lifts D I i) :
    x ∈ fiber D I {i} := by
  obtain ⟨r,hr,rfl⟩ := hx
  exact lift_mem h hr

theorem universalLift (hu : Universal D I P i) (hx : x ∈ Lifts D I i) : P x = 2/3 := by
  obtain ⟨r,hr,rfl⟩ := hx
  exact hu _ hr

theorem edgeDisagreement (h : LocalData D F γ I) (hx : Excludes D F γ)
    (hi : i ∈ I) (hj : j ∈ I) (hij : i ≠ j)
    (hu : x ∈ Lifts D I i) (hd : d ∈ kernel D I) (he : Incident D i x d)
    (hy : 0 ≤ realMat D *ᵥ (x + d)) (h1 : position D k d = 1)
    (ha : Universal D I (centered F a) j) (hb : Universal D I (centered F b) j)
    (ha' : centered F a d < 0) (hb' : 0 < centered F b d) : False := by
  let p := fun _ : Unit ↦ j
  have hn : NoMulti D I (insert i (univ.image p)) := by
    have hc : (insert i (univ.image p)).card = 2 := by simp [p,hij]
    exact small (no_two h hx) (by omega) (fun hm ↦ by have := hm.1;omega)
  obtain ⟨u,hs,hedge⟩ := exposeEdge h hi hu hy hd he (c := 0) (fun _ _ ↦ le_rfl) rfl
    (fun _ _ ↦ le_rfl) (p := p) (fun _ ↦ hj) (fun _ _ _ ↦ Subsingleton.elim _ _)
    (fun _ ↦ hij) hn
  have hu' := hs.1.lifts ()
  have hjoint := pivotEdge h hs.1 hedge h1
  have hm := centeredMinor h.rows hjoint ![a,b] ![some (),none]
  simp only [Matrix.det_fin_two,Matrix.of_apply,Matrix.cons_val_zero,Matrix.cons_val_one,
    attachDir,map_sub,map_smul,smul_eq_mul,universalLift ha hu',universalLift hb hu'] at hm
  obtain ⟨v,hv⟩ := (Reading.hit a).integral h hd (he.step h1)
  obtain ⟨w,hw⟩ := (Reading.hit b).integral h hd (he.step h1)
  have hv' : v < 0 := by exact_mod_cast (show (v:ℝ) < 0 by linarith)
  have hw' : 0 < w := by exact_mod_cast (show 0 < (w:ℝ) by linarith)
  have hle : centered F a d ≤ -1 := by rw [hv]; exact_mod_cast (show v ≤ -1 by omega)
  have hge : 1 ≤ centered F b d := by rw [hw]; exact_mod_cast (show 1 ≤ w by omega)
  linarith only [hle,hge,(abs_le.mp hm).2]

omit [Fintype ι] in
theorem lowerOpt (hx : x ∈ fiber D I {i}) (hl : Lower D I c i (c x)) :
    Optimal D I c x := by
  intro y hy he
  refine hl _ ⟨hy,fun k hk ↦ ?_⟩
  have hz := mem_kernel.mp he k hk
  rw [mulVec_sub,Pi.sub_apply,sub_eq_zero] at hz
  exact hz.trans (hx.2 k hk)

/-- Intersections are required only for different members. -/
structure Intersecting (D : Matrix ι (Fin n) ℤ) (F : Matrix κ (Fin n) ℝ) (I : Finset ι)
    (R : Finset κ) : Prop where
  free : ∀ a ∈ R, Free D I (centered F a)
  meet : ∀ a ∈ R, ∀ b ∈ R, a ≠ b → ∃ j ∈ I,
    Universal D I (centered F a) j ∧ Universal D I (centered F b) j

def total (F : Matrix κ (Fin n) ℝ) (R : Finset κ) := ∑ a ∈ R, centered F a

variable {R : Finset κ}

theorem Intersecting.totalFree (hR : Intersecting D F I R) : Free D I (total F R) := by
  intro y hy
  rw [total,LinearMap.sum_apply]
  exact Finset.sum_nonneg fun a ha ↦ hR.free a ha y hy

theorem Intersecting.simultaneousAt (hR : Intersecting D F I R)
    (h : LocalData D F γ I) (hx : Excludes D F γ) (hi : i ∈ I)
    (hu : x ∈ Lifts D I i) (hl : Lower D I (total F R) i (total F R x))
    (ha : a ∈ R) : Lower D I (centered F a) i (centered F a x) := by
  intro y hy
  by_contra! hn
  have hni : ¬ Universal D I (centered F a) i := by
    intro he
    rw [universalLift he hu] at hn
    exact hn.not_ge (((universal_iff h hi (hR.free a ha)).mp he).1 _ hy)
  have hu' := liftFiber h hu
  have hk : y - x ∈ kernel D I := mem_kernel.mpr fun k hk ↦ by
    rw [mulVec_sub,Pi.sub_apply,hy.2 k hk,hu'.2 k hk,sub_self]
  obtain ⟨d,he,hm,hde,k,_,hk'⟩ := incident (pivot_lift h hi hu) (e := y - x)
    (mem_kernel.mp hk _ hi) (fun k h0 ↦ by rw [map_sub,h0,sub_zero]; exact hy.1 k)
    (P := centered F a) (by simpa using sub_neg.mpr hn)
  have hd := hm.kernel hu' he hk
  have hsum := (lowerOpt hu' hl).tangent hu'.1 hd fun k h0 ↦ (hm k h0).1
  rw [total,LinearMap.sum_apply] at hsum
  have ex : ∃ b ∈ R, 0 < centered F b d := by
    by_contra! hf
    exact (sum_neg' hf ⟨a,ha,hde⟩).not_ge hsum
  obtain ⟨b,hb,hbd⟩ := ex
  obtain ⟨j,hj,haj,hbj⟩ := hR.meet a ha b hb (by rintro rfl; linarith)
  have hn : 0 ≤ realMat D *ᵥ (x + d) := by
    obtain ⟨r,hr,rfl⟩ := hu
    exact (hm.next h.rows hr.1 hu' hd ((he.step hk').bound h.rows)).1
  exact edgeDisagreement h hx hi hj (by rintro rfl; exact hni haj)
    hu hd he hn hk' haj hbj hde hbd

end GroupOptimization.TrimodularIP.Caps
