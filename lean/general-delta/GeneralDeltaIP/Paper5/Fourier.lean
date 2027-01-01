import GeneralDeltaIP.Paper5.Leading
import GeneralDeltaIP.GroupLift.Results
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter

/-! # Two-prime separation for a linear form

Take a highest derivative of the test, then a character-weighted alternating
sum in the remaining active directions. The two orders of summation give
respectively a nonzero product and zero.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S5

open Finset PolyHit
open scoped Classical

variable {V K ι : Type} [Fintype V] [DecidableEq V] {d e : ℕ}
variable {p q : ℕ} [Fact p.Prime] [Fact q.Prime] [Field K]

omit [Fintype V] in
theorem charAlt (χ : AddChar (ZMod p) K) (a : V → ZMod p) (R : Finset V) :
    alternating R (fun Y ↦ χ (∑ i ∈ Y, a i)) = ∏ i ∈ R, (1-χ (a i)) := by
  induction R using Finset.induction_on with
  | empty => simp [alternating]
  | @insert i R hi ih =>
    rw [prod_insert hi,← ih,sub_mul,one_mul]
    unfold alternating
    rw [sum_powerset_insert hi,sub_eq_add_neg,Finset.mul_sum,← sum_neg_distrib]
    congr 1
    refine sum_congr rfl ?_
    intro Y hy
    have out : i ∉ Y := fun h ↦ hi (mem_powerset.mp hy h)
    simp only [card_insert_of_notMem out,sum_insert out,χ.map_add_eq_mul]
    simp only [pow_succ,mul_neg_one,neg_smul,smul_mul_assoc,mul_smul_comm]

omit [DecidableEq V] in
theorem linearCharacter {f : Finset V → K} (deg : Degree d f) (fz : f ∅ ≠ 0)
    (χ : AddChar (ZMod p) K) (a : V → ZMod p) {U : Finset V}
    (hit : ∀ i ∈ U, χ (a i) ≠ 1) (many : 2*d < U.card) :
    ∃ X, f X ≠ 0 ∧ ∑ i ∈ X, a i ≠ 0 := by
  by_contra! supp
  obtain ⟨S,c,lim,nz,h⟩ := leading deg fz
  let R := U \ S
  let t (Y : Finset V) := χ (∑ i ∈ Y, a i)
  have large : d < R.card := by
    have := le_card_sdiff S U
    unfold R
    omega
  have nzSum : alternating R t ≠ 0 := by
    unfold t
    rw [charAlt]
    exact prod_ne_zero_iff.mpr fun i hi ↦ sub_ne_zero.mpr
      (hit i (mem_sdiff.mp hi).1).symm
  have zero (X : Finset V) (hx : X ⊆ S) :
      alternating R (fun Y ↦ t Y * f ((univ \ Y) \ X)) = 0 := by
    have eq : alternating R (fun Y ↦ t Y * f ((univ \ Y) \ X)) =
        alternating R (fun Y ↦ t (univ \ X) * f ((univ \ X) \ Y)) := by
      apply alternating_congr
      intro Y hy
      have sub : Y ⊆ univ \ X := fun i hi ↦ mem_sdiff.mpr
        ⟨mem_univ _,fun m ↦ (mem_sdiff.mp (hy hi)).2 (hx m)⟩
      have swap : (univ \ Y) \ X = (univ \ X) \ Y := by
        ext; simp; tauto
      rw [swap]
      by_cases g : f ((univ \ X) \ Y) = 0
      · rw [g,mul_zero,mul_zero]
      have e := sum_sdiff (f := a) sub
      rw [supp _ g,zero_add] at e
      simp only [t,e]
    rw [eq]
    simpa only [alternating,mul_smul_comm,Finset.mul_sum,mul_zero]
      using congrArg (t (univ \ X) * ·) (vanishAlt deg large (univ \ X))
  have contradiction : alternating R t * c = 0 := by
    calc
      _ = ∑ Y ∈ R.powerset, ((-1 : ℤ)^Y.card • t Y) *
          alternating S (fun X ↦ f ((univ \ Y) \ X)) := by
        rw [alternating,Finset.sum_mul]
        refine sum_congr rfl ?_
        intro Y hy
        rw [h _ (fun i hi ↦ mem_sdiff.mpr ⟨mem_univ _,
          fun m ↦ (mem_sdiff.mp (mem_powerset.mp hy m)).2 hi⟩)]
      _ = ∑ X ∈ S.powerset, (-1 : ℤ)^X.card •
          alternating R (fun Y ↦ t Y * f ((univ \ Y) \ X)) := by
        simp only [alternating,Finset.mul_sum,Finset.smul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun X _ ↦ sum_congr rfl fun Y _ ↦ ?_
        rw [smul_mul_assoc,mul_smul_comm,smul_comm]
      _ = 0 := sum_eq_zero fun X hx ↦ by rw [zero X (mem_powerset.mp hx),smul_zero]
  exact mul_ne_zero nzSum nz contradiction

theorem linearTest {g : Finset V → ZMod q} (ne : p ≠ q)
    (deg : Degree d g) (start : g ∅ ≠ 0) (a : V → ZMod p) {U : Finset V}
    (hit : ∀ i ∈ U, a i ≠ 0) (many : 2*d < U.card) :
    ∃ X, g X ≠ 0 ∧ ∑ i ∈ X, a i ≠ 0 := by
  have h : (p : ZMod q) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun h ↦ ne (((Nat.prime_dvd_prime_iff_eq (Fact.out : q.Prime)
      (Fact.out : p.Prime)).mp h).symm)
  let C : AddChar.PrimitiveAddChar (ZMod p) (ZMod q) :=
    AddChar.primitiveZModChar ⟨p,(Fact.out : p.Prime).pos⟩ (ZMod q) h
  let φ := algebraMap (ZMod q) (CyclotomicField (C.n : ℕ) (ZMod q))
  have z : φ (g ∅) ≠ 0 := by simpa using start
  obtain ⟨X,n,v⟩ := linearCharacter (deg.map φ.toAddMonoidHom) z C.char a
    (fun i hi e ↦ hit i hi ((AddChar.IsPrimitive.zmod_char_eq_one_iff p C.prim _).mp e)) many
  exact ⟨X,fun eq ↦ n (by simp [eq]),v⟩

end GroupOptimization.GeneralDeltaIP.Paper.S5
