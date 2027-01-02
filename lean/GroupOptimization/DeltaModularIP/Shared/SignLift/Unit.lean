import GroupOptimization.DeltaModularIP.Shared.CapPrune.Keep
import GroupOptimization.DeltaModularIP.Shared.Clique.Clean
import GroupOptimization.DeltaModularIP.Shared.RationalWall.Complete
import GroupOptimization.DeltaModularIP.Shared.SignLift.Support

/-! # Ternary lifts of binary words in a cap-one space -/

namespace GroupOptimization.DeltaModularIP.Shared.SignLift

open Matrix Submodule Binary.Glue Saturation

private theorem cast_activity {E K : Type} [Field K] {r : ℕ}
    (A : Matrix (Fin r) E ℤ) (u : Fin r → ℤ) :
    (fun e ↦ (activity A u e : K)) =
      ∑ i, (u i : K) • (A.map (Int.castRingHom K)).row i := by
  funext e
  simp [activity,Finset.sum_apply,row,mul_comm]

/-- A parity-preserving signing of the row coefficients gives a ternary
word. Its nonzero coordinates are exactly those of the prescribed word. -/
theorem unitLift :
    open Finset Module Binary Function Cap in
    open scoped Classical in
    open Relations Replication Subdivision in
    ∀ {E : Type} [Fintype E] (L : Submodule ℚ (E → ℚ)), rho L ≤ 1 →
      ∀ y ∈ modTwo L, ∃ x ∈ L, ∀ e, if y e = 0 then x e = 0 else x e = 1 ∨ x e = -1 := by
  intro E _ L cap y hy
  obtain ⟨r,A,_,pres,tu,_⟩ := exists_tu_presentation_of_atMost_one (Cap.rho_le_iff.mp cap)
  rw [← pres.2,(Binary.tu_lift tu).2,Binary.rowSpace,mem_span_range_iff_exists_fun] at hy
  obtain ⟨c,hc⟩ := hy
  choose x hx using fun i ↦ ZMod.intCast_surjective (c i)
  obtain ⟨u,same,small⟩ := (tu_iff_rows A).mp tu x
  have parity (i : Fin r) : (u i : ZMod 2) = c i := by
    rw [← hx i,ZMod.intCast_eq_intCast_iff_dvd_sub]
    have := (same i).2
    omega
  have reduction : (fun e ↦ (activity A u e : ZMod 2)) = y := by
    rw [cast_activity]
    simp only [parity]
    exact hc
  refine ⟨fun e ↦ (activity A u e : ℚ),?_,fun e ↦ ?_⟩
  · rw [← pres.2,Cap.rowSpace,mem_span_range_iff_exists_fun]
    exact ⟨fun i ↦ (u i : ℚ),(cast_activity A u).symm⟩
  have eq : (activity A u e : ZMod 2) = y e := congrFun reduction e
  rw [← eq]
  rcases small e with h | h | h <;> simp [h]

end GroupOptimization.DeltaModularIP.Shared.SignLift

/-! # Lifting a binary graph on the same labels -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.SignLift

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication Subdivision

variable {E V F I : Type} {a z : E → V} {L : Submodule ℚ (E → ℚ)}

open RationalWall

private def sideSign (x : ℚ) : ℚ := if x < 0 then -1 else 1

private theorem sideSign_mul (x a : ℚ) (nz : x ≠ 0) (unit : a = 1 ∨ a = -1) :
    sideSign (a * x) = a * sideSign x := by
  rcases unit with rfl|rfl
  · simp
  rcases lt_or_gt_of_ne nz with h|h
  · simp [sideSign,h,not_lt_of_ge h.le]
  simp [sideSign,h,not_lt_of_ge h.le]

private theorem in_range (W : (V → ℚ) →ₗ[ℚ] (E → ℚ))
    (pair : unitPair a z W) (c : V → ℚ) (hc : c ∈ LinearMap.ker W) (nz : ∀ v, c v ≠ 0) :
    ∃ s, (tension ℚ a z).map (turn s) ≤ LinearMap.range W := by
  choose α β hα hβ coeff using pair
  let s : E → Bool := fun e ↦ decide (α e * sideSign (c (z e)) = -1)
  refine ⟨s,?_⟩
  rintro _ ⟨_,⟨u,rfl⟩,rfl⟩
  refine ⟨fun v ↦ sideSign (c v) * u v,?_⟩
  funext e
  have agree : α e * sideSign (c (z e)) = β e * sideSign (c (a e)) := by
    rw [← sideSign_mul _ _ (nz _) (hα e),← sideSign_mul _ _ (nz _) (hβ e)]
    apply congrArg
    rw [← sub_eq_zero,← coeff,LinearMap.mem_ker.mp hc]
    rfl
  have mask : α e * sideSign (c (z e)) = if s e then (-1 : ℚ) else 1 := by
    simp only [s,decide_eq_true_eq]
    unfold sideSign
    rcases hα e with h|h <;> rw [h] <;> split <;> norm_num
  rw [coeff,← mul_assoc,← mul_assoc,← agree,mask,← mul_sub]
  change (if s e then (-1 : ℚ) else 1) * (u (z e) - u (a e)) =
    if s e then -(u (z e) - u (a e)) else u (z e) - u (a e)
  split <;> simp

theorem graphic :
    ∀ {E V : Type} [Fintype E] [Fintype V] (a z : E → V) (L : Submodule ℚ (E → ℚ)),
      rho L ≤ 1 → modTwo L = tension (ZMod 2) a z →
        ∃ s, L = (tension ℚ a z).map (RationalWall.turn s) := by
  intro E V _ _ a z L cap bin
  obtain ⟨W,pair,sub⟩ := stars a z L (by rw [← bin]; exact unitLift L cap)
  have eq : finrank ℚ L = finrank ℚ (tension ℚ a z) := by
    rw [← finrank_modTwo L,bin,← tensionReduction a z,finrank_modTwo]
  obtain ⟨c,hc,nz⟩ := fullSupport a z W pair ((Submodule.finrank_mono sub).trans_eq eq)
  obtain ⟨s,le⟩ := in_range W pair c hc nz
  refine ⟨s,(Submodule.eq_of_le_of_finrank_eq (le.trans sub) ?_).symm⟩
  rw [← finrank_modTwo,(reorient s _).2,finrank_modTwo,eq]

end GroupOptimization.DeltaModularIP.Shared.SignLift

end

/-! # Reading a binary wall on a rational space of cap one -/

namespace GroupOptimization.DeltaModularIP.Shared.SignLift

open Binary Cap Subdivision Wall
open scoped Classical

theorem read :
    open Finset Matrix Module Function Saturation in
    open Relations Replication in
    open CapPrune Grid BoxGrid Triangular in
    ∀ {E I : Type} [Fintype E] [Fintype I] (L : Submodule ℚ (E → ℚ)) (f : I → E),
      Injective f → rho (copies L f) ≤ rho L ∧
      distance (modTwo (copies L f)) (copies (modTwo L) f) ≤ Nat.log 2 (rho L) := by
  intro E I _ _ L f _
  exact ⟨Clique.Lifting.read_le L f,
    (distance_comm _ _).trans_le (RationalWall.projectionLoss_le L f)⟩

/-- At cap one the reduction loses no rank on the selected steps, so
the graphic lift gives a signing on exactly the original subdivision. -/
theorem onOne :
    open Finset Matrix Module Function Saturation in
    open Relations Replication in
    open CapPrune Grid BoxGrid Triangular in
    ∀ {E : Type} [Fintype E] (L : Submodule ℚ (E → ℚ)) (r : ℕ),
      rho L ≤ 1 → WallOn (modTwo L) r → RationalWall.On L r := by
  rintro E _ L r cap ⟨D,f,inj,wall⟩
  obtain ⟨small,dist⟩ := read L f inj
  have zero := dist.trans (Nat.log_mono_right (b := 2) cap)
  rw [Nat.log_one_right] at zero
  have eq := (distance_eq_zero_iff _ _).mp (Nat.eq_zero_of_le_zero zero)
  obtain ⟨s,hs⟩ := graphic (source (lo r) D) (target (hi r) D) _
    (small.trans cap) (eq.trans wall)
  exact ⟨D,s,f,inj,hs⟩

end GroupOptimization.DeltaModularIP.Shared.SignLift
