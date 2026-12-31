import GeneralDeltaChallenges.CircuitIntervals
import GroupOptimization.Circuits.Decomposition
import GroupOptimization.Circuits.Duality
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Instances.Real.Lemmas

namespace GroupOptimization.GeneralDeltaIP.Terrain

open Gain Circuits Matrix

variable {n k : ℕ}

private theorem coord (g : (Fin n → ℝ) →ₗ[ℝ] ℝ) (x : Fin n → ℝ) :
    g x = (fun i ↦ g (Pi.single i 1)) ⬝ᵥ x := by
  have eq : ∑ i, x i • (Pi.single i 1 : Fin n → ℝ) = x := by
    funext j
    rw [Finset.sum_apply,Finset.sum_eq_single j]
    · simp
    · intro i _ ne
      simp [ne.symm]
    · simp
  rw [dotProduct_comm]
  calc
    g x = g (∑ i, x i • (Pi.single i 1 : Fin n → ℝ)) := congrArg g eq.symm
    _ = _ := by simp only [map_sum,map_smul,smul_eq_mul,dotProduct]

private theorem separate {M : Matrix (Fin k) (Fin n) ℤ} {b l u : Fin n → ℝ}
    (bad : ¬ ∃ v : Fin k → ℝ, Inside l u (b + (realMatrix M)ᵀ *ᵥ v)) :
    ∃ y ∈ null M, ∀ x, Inside l u x → y ⬝ᵥ x < y ⬝ᵥ b := by
  let U := LinearMap.range (realMatrix M)ᵀ.mulVecLin
  obtain ⟨s, hs⟩ := U.mkQ.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr U.mkQ_surjective)
  let g := s.comp U.mkQ
  have ker (v) : g v = 0 ↔ v ∈ U := by
    rw [← Submodule.Quotient.mk_eq_zero]
    constructor
    · intro h
      have eq : U.mkQ (g v) = U.mkQ v := LinearMap.congr_fun hs (U.mkQ v)
      exact eq.symm.trans (by rw [h,map_zero])
    · intro h
      change s (U.mkQ v) = 0
      change U.mkQ v = 0 at h
      rw [h,map_zero]
  have miss : g b ∉ g '' Set.Icc l u := by
    rintro ⟨x, hx, h⟩
    obtain ⟨v, hv⟩ := (ker (x - b)).mp (by rw [map_sub,h,sub_self])
    change (realMatrix M)ᵀ *ᵥ v = x - b at hv
    apply bad
    refine ⟨v, ?_⟩
    rw [hv,add_sub_cancel]
    exact fun i ↦ ⟨hx.1 i,hx.2 i⟩
  obtain ⟨f,t,below,above⟩ := geometric_hahn_banach_closed_point
    ((convex_Icc l u).linear_image g)
    (isCompact_Icc.image g.continuous_of_finiteDimensional).isClosed miss
  let d := f.toLinearMap.comp g
  let y := fun i ↦ d (Pi.single i 1)
  have read (x) : f (g x) = y ⬝ᵥ x := coord d x
  refine ⟨y, ?_, ?_⟩
  · change realMatrix M *ᵥ y = 0
    funext i
    have hy (v : Fin k → ℝ) : realMatrix M *ᵥ y ⬝ᵥ v = 0 := by
      have hz := (ker ((realMatrix M)ᵀ *ᵥ v)).mpr ⟨v,rfl⟩
      rw [← vecMul_transpose, ← dotProduct_mulVec, ← read, hz, map_zero]
    simpa using hy (Pi.single i 1)
  intro x hx
  rw [← read,← read]
  exact (below (g x) ⟨x,⟨fun i ↦ (hx i).1, fun i ↦ (hx i).2⟩,rfl⟩).trans above

theorem circuitIntervals : CircuitIntervals := by
  intro n k M b l u ok test
  by_contra bad
  obtain ⟨y, hy, sep⟩ := separate bad
  let x := fun i ↦ if 0 < y i then u i else l i
  have inside : Inside l u x := by
    intro i
    unfold x
    split
    · exact ⟨ok i,le_rfl⟩
    exact ⟨le_rfl,ok i⟩
  have comp (q : Fin n → ℤ) (hq : Circuit (null M) q)
      (hc : Conforms (realVec q) y) : realVec q ⬝ᵥ b ≤ realVec q ⬝ᵥ x := by
    obtain ⟨w, hw, eq⟩ := test q hq
    change realVec q ⬝ᵥ w = realVec q ⬝ᵥ b at eq
    rw [← eq]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rcases lt_trichotomy (y i) 0 with neg | zero | pos
    · have hq' : realVec q i ≤ 0 := nonpos_of_mul_nonneg_left (hc i).2 neg
      simpa only [x,ite_eq_right neg.not_gt] using mul_le_mul_of_nonpos_left (hw i).1 hq'
    · rw [(hc i).1 zero, zero_mul, zero_mul]
    · have hq' : 0 ≤ realVec q i := nonneg_of_mul_nonneg_left (hc i).2 pos
      simpa only [x,ite_eq_left pos] using mul_le_mul_of_nonneg_left (hw i).2 hq'
  obtain ⟨L, hL⟩ := decomposition (stable_null M) hy
  have aux (l : List (Term (Fin n))) (sub : ∀ t ∈ l, t ∈ L) :
      total l ⬝ᵥ b ≤ total l ⬝ᵥ x := by
    induction l with
    | nil => simp
    | cons t l ih =>
      obtain ⟨hp, hq, hc⟩ := hL.terms t (sub t List.mem_cons_self)
      rw [total_cons, add_dotProduct, add_dotProduct, Term.value, smul_dotProduct, smul_dotProduct]
      exact add_le_add (mul_le_mul_of_nonneg_left (comp _ hq hc) hp.le)
        (ih fun _ h ↦ sub _ (List.mem_cons_of_mem _ h))
  apply (sep x inside).not_ge
  rw [← hL.sum]
  exact aux L (fun _ h ↦ h)

end GroupOptimization.GeneralDeltaIP.Terrain
