import GeneralDeltaChallenges.QuietPacking
import GeneralDeltaIP.ActiveLimit.Results
import GeneralDeltaIP.CrossingBound.Pair
import GeneralDeltaIP.BoxRound.Results

/-! # Absolute and modular values on a coupled system -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Packing.Reorientation

open Finset Matrix Gain GroupConstrainedIP
open scoped Classical

variable {N n h e r M b : ℕ} {T : Matrix (Fin h) (Fin N) ℤ}
  {D : Arena N n e} {W : Matrix (Fin r) (Fin N) ℤ}

def residue (M : ℕ) (W : Matrix (Fin r) (Fin N) ℤ) : (Fin N → ℤ) →+ (Fin r → ZMod M) where
  toFun x i := ((W *ᵥ x) i : ZMod M)
  map_zero' := by ext; simp
  map_add' x y := by ext; simp [mulVec_add]

theorem project (couple : Coupled T D.E D.π) {u : Fin n → ℤ} (ker : D.E *ᵥ u = 0) :
    T *ᵥ (u ∘ D.π) = 0 := by
  have h := couple.down (realGain u) (by rw [real_image, ker]; ext; simp [realGain])
  change realMatrix T *ᵥ realGain (u ∘ D.π) = 0 at h
  rw [real_image] at h
  simpa [realGain, funext_iff] using h

theorem rule (couple : Coupled T D.E D.π) (null : NullValue T W D.c M) :
    D.Rule (residue M W) := by
  intro u hu bits zero
  apply null _ bits (project couple hu.ker)
  intro i
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ M).mp (congrFun zero i)

theorem active (couple : Coupled T D.E D.π) (hM : 0 < M) (null : NullValue T W D.c M) :
    D.Cap univ (2*M^r) := by
  intro m f good load
  apply le_of_lt
  refine activeLimit T W D.c hM null m (fun j ↦ f j ∘ D.π) ?_ load
  intro j
  obtain ⟨work,nz⟩ := good j
  refine ⟨⟨fun _ h ↦ (h (mem_univ _)).elim, ?_, project couple work.ker, ?_⟩, nz⟩
  · intro i
    have nn (l) := (good l).1.pos i
    have hi := (single_le_sum (f := fun l ↦ f l (D.π i))
      (fun l _ ↦ nn l) (mem_univ j)).trans (load i)
    have := nn j
    simp only [Function.comp_apply]
    omega
  · intro eq
    exact nz (by simp [Arena.val, eq])

theorem item (couple : Coupled T D.E D.π) {x} (mark : Marked T D.c D.p x) :
    ∃ y, D.Item univ y ∧ ∀ i, y i ≤ x i := by
  obtain ⟨u, ker, proj⟩ := couple.up (realGain x) (by
    rw [real_image, mark.1.1.2.2.1]
    ext
    simp [realGain])
  obtain ⟨v,hv,close⟩ := round_kernel D.tu D.full u ker
  have eq : v ∘ D.π = x := by
    funext i
    have he : u (D.π i) = (x i : ℝ) := congrFun proj i
    have h := close (D.π i)
    rw [he] at h
    have h' : |x i - v (D.π i)| < 1 := by exact_mod_cast h
    rw [abs_lt] at h'
    simp only [Function.comp_apply]
    omega
  have work : D.Work univ v := by
    refine ⟨hv, fun _ h ↦ (h (mem_univ _)).elim, fun i ↦ ?_⟩
    change 0 ≤ (v ∘ D.π) i
    rw [eq]
    rcases mark.1.1.2.1 i with h|h <;> simp [h]
  obtain ⟨y,hy,le⟩ := Crossing.marked_item work (by simpa [Arena.val, eq] using mark.2)
  exact ⟨y,hy,fun i ↦ (le i).2.trans_eq (congrFun eq i)⟩

theorem packing (couple : Coupled T D.E D.π) (bound : Packed (D.Item univ) b) :
    Packed (Marked T D.c D.p) b := by
  intro I _ f w good nn load
  choose g hg le using fun i ↦ item (D := D) couple (good i)
  exact bound g w hg nn (fun a ↦ (sum_le_sum fun i _ ↦
    mul_le_mul_of_nonneg_left (by exact_mod_cast le i a) (nn i)).trans (load a))

end GroupOptimization.GeneralDeltaIP.Packing.Reorientation
