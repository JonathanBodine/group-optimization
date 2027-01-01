import GeneralDeltaChallenges.Paper6Tables
import GeneralDeltaIP.FlowScalar.Layout

/-! # Extracting scalar costs and the two-root inequalities -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Tables

open Matrix Polyhedra Finset FlowPrivate ResiduePatterns GroupConstrainedIP Ports FlowScalar
open scoped Classical

variable {X G : Type} [AddCommGroup G]

theorem plane_add {a b : Triple} (ha : a ∈ W) (hb : b ∈ W) : a + b ∈ W := by
  simp only [W,Set.mem_ofPred,Pi.add_apply] at ha hb ⊢
  omega

theorem plane_sub {a b : Triple} (ha : a ∈ W) (hb : b ∈ W) : a - b ∈ W := by
  simp only [W,Set.mem_ofPred,Pi.sub_apply] at ha hb ⊢
  omega

theorem norm_small {a : Triple} (ha : a ∈ UnitTransferOrZero) :
    a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 ≤ 2 := by
  have z : a 0 + a 1 + a 2 = 0 := ha.1
  obtain ⟨x,x'⟩ := abs_le.mp (ha.2 0)
  obtain ⟨y,y'⟩ := abs_le.mp (ha.2 1)
  obtain ⟨w,w'⟩ := abs_le.mp (ha.2 2)
  interval_cases a 0 <;> interval_cases a 1 <;> interval_cases a 2 <;> norm_num at *

theorem compatible {a b : Triple} (ha : root a) (hb : root b) (h : a = b ∨ a ⬝ᵥ b = 1)
    (i : Fin 3) : |a i - b i| ≤ 1 := by
  rcases h with h | h
  · simp [h]
  rw [dotProduct,Fin.sum_univ_three] at h
  have hs : (a 0-b 0)^2 + (a 1-b 1)^2 + (a 2-b 2)^2 ≤ 2 := by
    nlinarith [norm_small ha.2,norm_small hb.2]
  have hi : (a i - b i)^2 ≤ 2 := by
    fin_cases i <;> simp only [Fin.zero_eta,Fin.mk_one,Fin.reduceFinMk] <;>
      linarith [sq_nonneg (a 0-b 0),sq_nonneg (a 1-b 1),sq_nonneg (a 2-b 2)]
  by_contra! bad
  have big : 2 ≤ |a i - b i| := bad
  nlinarith [sq_abs (a i - b i)]

theorem box_mid {l u x y z : Triple} (hx : Box l u x) (hy : Box l u y) (hz : z ∈ W)
    (mid : Between x y z) : Box l u z := by
  refine ⟨hz,fun i ↦ ?_,fun i ↦ ?_⟩
  · exact (le_min (hx.2.1 i) (hy.2.1 i)).trans (mid i).1
  exact (mid i).2.trans (max_le (hx.2.2 i) (hy.2.2 i))

theorem scalarStructure : ScalarStructure := by
  intro G _ T live ex
  obtain ⟨L,fit⟩ := Layout.exists_fits T live ex
  have inside (x) : L.inside x ↔ Box L.l L.upper x := by
    exact ⟨fun g ↦ ⟨g.1,fun i ↦ (g.2 i).1,fun i ↦ (g.2 i).2⟩,
      fun g ↦ ⟨g.1,fun i ↦ ⟨g.2.1 i,g.2.2 i⟩⟩⟩
  refine ⟨L.l,L.upper,L.C,⟨fun i ↦ (inside _).mp (fit.covers i),
    fun _ h ↦ fit.attains _ ((inside _).mpr h),fit.minimum⟩,?_,?_⟩
  · intro q a b ha hb hab hq hy
    have mid : Between q (q+a+b) (q+a) ∧ Between q (q+a+b) (q+b) := by
      constructor <;> intro i <;> simp only [Pi.add_apply] <;>
        have z := abs_le.mp (compatible ha hb hab i) <;> omega
    have x := plane_add hq.1 ha.2.1
    refine ⟨box_mid hq hy x mid.1,box_mid hq hy (plane_add hq.1 hb.2.1) mid.2,?_⟩
    have cost := fit.interpolate ex ((inside _).mpr hq) ((inside _).mpr hy) x mid.1
    rwa [show q + (q+a+b) - (q+a) = q+b by abel] at cost
  intro i
  simp [Layout.upper,fit.small i]

end GroupOptimization.GeneralDeltaIP.Paper.S6.Tables
