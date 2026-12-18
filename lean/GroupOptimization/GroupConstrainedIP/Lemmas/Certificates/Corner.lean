import GroupOptimization.GroupConstrainedIP.Lemmas.Certificates.Display
import GroupOptimization.LP.Arrays
import GroupOptimization.RAM.Optimization

noncomputable section
namespace GroupOptimization.GroupConstrainedIP.Certificates

open Polyhedra Matrix IP GroupSFM GroupSFM.Machine
open scoped Classical

variable {p n m : ℕ} {A : Mat ℤ p n} {b : Vec ℤ p} {c : Vec ℤ n}
  {x : Vec ℚ n}

open Filter Topology LP
open GroupOptimization.Circuits (realVec realMat)

def Best (A : Mat ℤ p n) (b : Vec ℤ p) (c : Vec ℤ n) (x : Vec ℚ n) :=
  Maximal A (toReal (intVec ℚ b)) c (toReal x)

theorem Best.feasible (h : Best A b c x) : overQ A *ᵥ x ≤ intVec ℚ b := by
  rw [← cast_le]
  exact (cast_mul A x) ▸ (show realMat A *ᵥ toReal x ≤ _ from h.1)

theorem Best.ge (h : Best A b c x) {y : Vec ℚ n} (hy : overQ A *ᵥ y ≤ intVec ℚ b) :
    intVec ℚ c ⬝ᵥ y ≤ intVec ℚ c ⬝ᵥ x := by
  have e := h.2 _ (real_feasible hy)
  rwa [← cast_int,cast_dot,cast_dot,Rat.cast_le] at e

theorem best_zero (h : overQ A *ᵥ x ≤ intVec ℚ b) : Best A b 0 x :=
  ⟨real_feasible h,fun _ _ ↦ by simp⟩

theorem corner (h : Best A b (perturb A c) x) (hw : weight A ≠ 0) :
    Vertex A (intVec ℚ b) x := by
  refine ⟨h.feasible,?_⟩
  intro d hd
  have near : ∀ᶠ t : ℚ in 𝓝 0, overQ A *ᵥ (x + t • d) ≤ intVec ℚ b := by
    simp only [mulVec_add,mulVec_smul,Pi.le_def,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    apply eventually_all.mpr
    intro i
    rcases (h.feasible i).eq_or_lt with hi|hi
    · simp [hd i hi,hi]
    have hc : Continuous (fun t : ℚ ↦ (overQ A *ᵥ x) i + t * (overQ A *ᵥ d) i) := by fun_prop
    exact (hc.continuousAt.eventually (gt_mem_nhds (by simpa using hi))).mono fun _ ht ↦ le_of_lt ht
  obtain ⟨t,ht,ht'⟩ := ((near.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := Set.Ioi (0 : ℚ)) (a := 0))).exists
  obtain ⟨s,hs,hs'⟩ := ((near.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := Set.Iio (0 : ℚ)) (a := 0))).exists
  change 0 < t at ht'
  change s < 0 at hs'
  have a := h.ge ht
  have z := h.ge hs
  rw [dotProduct_add,dotProduct_smul,smul_eq_mul,add_le_iff_nonpos_right] at a z
  have e := le_antisymm (nonpos_of_mul_nonpos_right a ht') (nonneg_of_mul_nonpos_right z hs')
  have same : Best A b (perturb A c) (x+t • d) := by
    refine ⟨real_feasible ht,fun y hy ↦ (h.2 y hy).trans_eq ?_⟩
    rw [← cast_int,cast_dot,cast_dot,dotProduct_add,dotProduct_smul,e,smul_zero,add_zero]
  have r := separated h same
  rw [cast_mul,cast_mul] at r
  have eq : overQ A *ᵥ (x+t • d) = overQ A *ᵥ x := by
    ext i
    exact Rat.cast_injective (α := ℝ) (congrFun r i)
  have nd : ((overQ A)ᵀ * overQ A).det ≠ 0 := by rw [← castWeight];exact_mod_cast hw
  have inj := Matrix.mulVec_injective_of_det_ne_zero nd
  have ex : x+t • d = x := inj (by rw [← mulVec_mulVec,eq,mulVec_mulVec])
  exact (smul_eq_zero.mp (add_eq_left.mp ex)).resolve_left ht'.ne'

theorem refineBest (solve : LPSolver) (ok : LPCorrect solve) (h : Best A b c x) :
    let y := (call solve (overQ A) (intVec ℚ b) (intVec ℚ (perturb A c))).x
    Best A b (perturb A c) y := by
  have v := call_valid ok (overQ A) (intVec ℚ b) (intVec ℚ (perturb A c))
  rcases v with ⟨_, hn, he, hl⟩ | ⟨_, hf, hn, he, hc, hb⟩ | ⟨_, _, hd, hp⟩
  · exact (farkas (A := A) hn he hl h.1).elim
  · refine ⟨real_feasible (A := A) hf,fun _ hz ↦ ?_⟩
    rw [← cast_int]
    exact optimal (A := A) hn he hc hb hz
  have hh := no_secondary_ray h _ (real_direction (A := A) hd)
  rw [← cast_int,cast_dot,Rat.cast_nonpos] at hh
  exact (hp.not_ge hh).elim

end GroupOptimization.GroupConstrainedIP.Certificates
