import Challenges.GroupConstrainedIP.Lemmas.LinearData
import GroupOptimization.GroupConstrainedIP.Lemmas.KernelTransfers

/-!
# Integral representatives on coordinate subspaces

A rational linear functional nonzero at one chosen coordinate transports a
real dependence to a rational one. Clearing denominators on the finitely
many inputs preserves the vanishing coordinates.
-/

noncomputable section
namespace GroupOptimization.GroupConstrainedIP.Decomposition
open Matrix Polyhedra IP Circuits Finset
open scoped Classical nonZeroDivisors
variable {n p : ℕ} {U : Submodule ℝ (Vec ℝ n)}

def RepresentsSupports (U : Submodule ℝ (Vec ℝ n)) :=
  ∀ x ∈ U, x ≠ 0 → ∃ y : Vec ℤ n, y ≠ 0 ∧ intVec ℝ y ∈ U ∧
    Function.support y ⊆ Function.support x

private theorem pick (a : ℝ) (ha : a ≠ 0) (x : Vec ℝ n) :
    ∃ (g : ℝ →ₗ[ℚ] ℚ) (y : Vec ℤ n), g a ≠ 0 ∧ ∀ i, g (x i) = y i := by
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_ne_zero ℚ ha
  obtain ⟨d,hd⟩ := IsLocalization.exist_integer_multiples_of_finite ℤ⁰ (fun i ↦ f (x i))
  have hn : (d.val : ℚ) ≠ 0 := by exact_mod_cast (nonZeroDivisors.ne_zero d.property)
  have he (i) : ∃ b : ℤ, (d.val : ℚ) * f (x i) = b := by
    obtain ⟨b,hb⟩ := hd i
    exact ⟨b,by simpa [zsmul_eq_mul] using hb.symm⟩
  choose y hy using he
  exact ⟨(d.val : ℚ) • f, y, mul_ne_zero hn hf, hy⟩

private theorem transport {g : ℝ →ₗ[ℚ] ℚ} {x : Vec ℝ n} {y : Vec ℤ n}
    (hy : ∀ i, g (x i) = y i) (A : Mat ℤ p n) (i : Fin p) :
    g ((realMat A *ᵥ x) i) = (A *ᵥ y) i := by
  change g (∑ j, (A i j : ℝ) * x j) = ((∑ j, A i j * y j : ℤ) : ℚ)
  rw [map_sum,Int.cast_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [← zsmul_eq_mul,map_zsmul,zsmul_eq_mul,hy,Int.cast_mul]

theorem of_columns (h : RationalSpace U) : RepresentsSupports U := by
  obtain ⟨p,A,rfl⟩ := h
  rintro x ⟨z,rfl⟩ hn
  obtain ⟨i,hi⟩ : ∃ i, (realMat A *ᵥ z) i ≠ 0 := Function.ne_iff.mp hn
  obtain ⟨g,y,hg,hy⟩ := pick _ hi z
  refine ⟨A *ᵥ y, ?_, ⟨intVec ℝ y, ?_⟩, ?_⟩
  · intro he
    exact hg (by rw [transport hy,he,Pi.zero_apply,Int.cast_zero])
  · exact funext fun j ↦ ((Int.castRingHom ℝ).map_mulVec A y j).symm
  · intro j hj hz
    change (realMat A *ᵥ z) j = 0 at hz
    have h := transport hy A j
    rw [hz,map_zero] at h
    exact hj (by exact_mod_cast h.symm)

theorem of_kernel (A : Mat ℤ p n) : RepresentsSupports (kernel A) := by
  intro x hx hn
  change realMat A *ᵥ x = 0 at hx
  obtain ⟨i,hi⟩ : ∃ i, x i ≠ 0 := Function.ne_iff.mp hn
  obtain ⟨g,y,hg,hy⟩ := pick _ hi x
  refine ⟨y, ?_, ?_, ?_⟩
  · intro he
    exact hg (by rw [hy,he,Pi.zero_apply,Int.cast_zero])
  · change realMat A *ᵥ intVec ℝ y = 0
    ext j
    have h := transport hy A j
    rw [hx,Pi.zero_apply,map_zero] at h
    have he : (A *ᵥ y) j = 0 := by exact_mod_cast h.symm
    exact ((Int.castRingHom ℝ).map_mulVec A y j).symm.trans (by rw [he,map_zero];rfl)
  · intro j hj hz
    have h := hy j
    rw [hz,map_zero] at h
    exact hj (by exact_mod_cast h.symm)

theorem primitive (h : RepresentsSupports U) {x : Vec ℝ n} (hx : x ∈ U) (hn : x ≠ 0) :
    ∃ y : Vec ℤ n, y ≠ 0 ∧ intVec ℝ y ∈ U ∧ univ.gcd (fun j ↦ (y j).natAbs) = 1 ∧
      Function.support y ⊆ Function.support x := by
  obtain ⟨z,hz,hu,hs⟩ := h x hx hn
  let d := univ.gcd (fun j ↦ (z j).natAbs)
  obtain ⟨i,hi⟩ : ∃ i, z i ≠ 0 := Function.ne_iff.mp hz
  have hd : d ≠ 0 := gcd_ne_zero_iff.mpr ⟨i, mem_univ _,by simpa using hi⟩
  have he (j) : (d : ℤ) ∣ z j := Int.natAbs_dvd_natAbs.mp (by
    rw [Int.natAbs_natCast]; exact gcd_dvd (mem_univ _))
  choose y hy using he
  have hy' : intVec ℝ z = (d : ℝ) • intVec ℝ y := by
    ext j
    simp only [intVec,hy,Int.cast_mul,Int.cast_natCast,Pi.smul_apply,smul_eq_mul]
  refine ⟨y,?_,?_,?_,?_⟩
  · intro h
    exact hi (by simp [hy i,h])
  · rw [hy'] at hu
    exact (U.smul_mem_iff (show (d : ℝ) ≠ 0 by exact_mod_cast hd)).mp hu
  · have he' : d = d * univ.gcd (fun j ↦ (y j).natAbs) := by
      calc
        d = univ.gcd (fun j ↦ d * (y j).natAbs) := by
          unfold d at *
          apply Finset.gcd_congr rfl
          intro j _
          conv_lhs => rw [hy j, Int.natAbs_mul, Int.natAbs_natCast]
        _ = _ := by simp [Finset.gcd_mul_left]
    exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hd) (he'.symm.trans (mul_one d).symm)
  · intro j hj
    exact hs (show z j ≠ 0 by rw [hy]; exact mul_ne_zero (by exact_mod_cast hd) hj)

theorem ternary {A : Mat ℤ p n} (hA : TotallyUnimodular A) {z : Vec ℤ n}
    (hc : Circuit (kernel A) z) : ∀ j, |z j| ≤ 1 := by
  have hz : A *ᵥ z = 0 := by
    have h : realMat A *ᵥ intVec ℝ z = 0 := hc.2.1
    ext i
    have he : ((A *ᵥ z) i : ℝ) = 0 := ((Int.castRingHom ℝ).map_mulVec A z i).trans (congrFun h i)
    exact_mod_cast he
  obtain ⟨v,hn,hk,ht,hs⟩ := Ports.Kernel.unit_step hA hc.1 hz
  obtain ⟨i,hi⟩ : ∃ i, v i ≠ 0 := Function.ne_iff.mp hn
  have hi' : v i = 1 ∨ v i = -1 := by have := abs_le.mp (ht i); omega
  have hsub (j) (hj : z j = 0) : v j = 0 := by have := hs j; omega
  let a := z i * v i
  have heq : z - a • v = 0 := by
    let w := z - a • v
    have hw : A *ᵥ w = 0 := by
      unfold w
      rw [mulVec_sub,mulVec_smul,hk,hz,smul_zero,sub_zero]
    have hu : intVec ℝ w ∈ kernel A := by
      change realMat A *ᵥ intVec ℝ w = 0
      exact funext fun j ↦ ((Int.castRingHom ℝ).map_mulVec A w j).symm.trans (by rw [hw]; simp)
    by_contra hn'
    have hn'' : intVec ℝ w ≠ 0 := by
      intro h
      apply hn'
      ext j
      exact_mod_cast (show (w j : ℝ) = 0 from congrFun h j)
    have he' := hc.2.2.2 _ hn'' hu (by
      intro j hj hj'
      exact hj (by simp [intVec,w,hj',hsub j hj']))
    have hs' : i ∈ Function.support z := fun h ↦ hi (hsub i h)
    rw [← he'] at hs'
    exact hs' (by rcases hi' with h|h <;> simp [intVec,w,a,h])
  have hval (j) : z j = a * v j := congrFun (sub_eq_zero.mp heq) j
  have hd : a.natAbs ∣ univ.gcd (fun j ↦ (z j).natAbs) := by
    apply Finset.dvd_gcd
    intro j _
    exact ⟨(v j).natAbs, (congrArg Int.natAbs (hval j)).trans (Int.natAbs_mul ..)⟩
  rw [hc.2.2.1,Nat.dvd_one] at hd
  intro j
  rw [hval, abs_mul,← Int.natCast_natAbs a,hd,Int.natCast_one,one_mul]
  exact ht j

end GroupOptimization.GroupConstrainedIP.Decomposition
