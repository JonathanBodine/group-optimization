import GeneralDeltaChallenges.FlowToll
import GeneralDeltaIP.PriceLP.Encoding
import GeneralDeltaIP.BitPrograms.Results
import GroupOptimization.GroupConstrainedIP.Lemmas.PackingsAndVertexLengths
import GroupOptimization.GroupConstrainedIP.ConfiningPackingGains

/-! # The fixed-subgroup program at the trivial subgroup -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Tolls

open GroupSFM GroupSFM.Machine GroupConstrainedIP Gain GainGraphs
open scoped Classical

open IP NetworkOpt TrimodularIP.Program TrimodularIP.Margin

variable {n e : ℕ} (tail head : Fin e → Fin n) (L : Labelling.{0} e)
    (w : Fin e → ℤ) (a : ℤ)

def priced : PricedGraph L.G n e := ⟨network tail head L,PriceLP.rhs w⟩

def scale : Fractions 1 := PriceLP.rhs (fun _ ↦ a)

theorem cost_val (j) : (priced tail head L w).price.val j = w j :=
  congrFun (PriceLP.rhs_val w) j

theorem scale_val : (scale a).val 0 = a := congrFun (PriceLP.rhs_val _) 0

theorem cost_nonneg (hw : ∀ j, 0 ≤ w j) : 0 ≤ (priced tail head L w).price.val := by
  intro i
  rw [cost_val,Pi.zero_apply]
  exact_mod_cast hw i

theorem scale_pos (ha : 0 < a) : 0 < (scale a).val 0 := by
  rw [scale_val]
  exact_mod_cast ha

variable (m κ : ℕ)

def query : Value :=
  packingInput m κ (.pair (.pricedGraph L.e (priced tail head L w))
    (.pair (.fractions (scale a)) (.pair (subgroupInput L.e ⊥) (subgroupInput L.e ⊥))))

def Reply (out : Value) :=
  (∃ y : Fractions n, out = .pair (.bit true) (.fractions y) ∧
    GroupConstrainedIP.Charges (priced tail head L w) ((scale a).val 0) ⊥ (Ξ₂ m κ) y.val) ∨
  ∃ U : CycleList (priced tail head L w).D, out = .pair (.bit false) (cyclesInput U) ∧
    Light (priced tail head L w) ⊥ ((scale a).val 0) (Ξ₂ m κ) U

/-- The LP in Paper II's fixed-subgroup test is valid for every subgroup.
Instantiate its internal program directly at the zero subgroup. -/
theorem test : ∃ (q : ICode) (d b : ℕ), ∀ {n e : ℕ}
    (tail head : Fin e → Fin n) (L : Labelling.{0} e) (w : Fin e → ℤ) (a : ℤ),
    (∀ j, 0 ≤ w j) → 0 < a →
    Runs q d b (n+e+L.m) (query tail head L w a m κ) (Reply tail head L w a m κ) := by
  obtain ⟨y,hy,ok⟩ := testForFixedSubgroup_aux_Test.testForFixedSubgroup_aux_program
  obtain ⟨p,d,b,_,_,run⟩ := roundingCycles_aux_Bounds.roundingCycles_aux_finish
    (Computable.const 0) hy (accept := testForFixedSubgroup_aux_Test.Input.ok) ok
  refine ⟨p,d (m,κ),b (m,κ),?_⟩
  intro n e tail head L w a hw ha
  exact run ⟨m,κ,n,e,L.m,L.G,L.add,L.e,priced tail head L w,scale a,⊥,⊥,
    cost_nonneg _ _ _ _ hw, scale_pos _ ha⟩

theorem enlarged (h c : ℕ) :
    ∃ κ, c ≤ κ ∧ Wall.PackingGainsAfterDeletion.{0,0,0} (h+2) κ := by
  obtain ⟨k,_,_,hk⟩ := confiningPackingGains.{0,0,0}
  refine ⟨k (h+2) + c,Nat.le_add_left ..,?_⟩
  intro G add card lo hi V E fv fe D om
  obtain ⟨X,M,size,ok,all⟩ := hk (h+2) (by omega) G lo hi V E D om
  exact ⟨X,M,size.trans (Nat.le_add_right ..),ok,all⟩

theorem robust_of_light {c : ℕ} (hc : c ≤ κ)
    (hm : 2 ≤ m) (confine : Wall.PackingGainsAfterDeletion.{0,0,0} m κ)
    (hl : L.m ≤ m) (hw : ∀ j, 0 ≤ w j) (ha : 0 < a)
    (U : CycleList (priced tail head L w).D)
    (light : Light (priced tail head L w) ⊥ ((scale a).val 0) (Ξ₂ m κ) U) :
    Robust tail head L w a (Ξ₁ m κ) c := by
  obtain ⟨_,_,_,_,_,run⟩ := roundingCycles
  obtain ⟨_,_,_,_,_,_,S,_,bound,ok⟩ := run m κ hm confine L.G L.e (priced tail head L w)
    (scale a) U hl (cost_nonneg _ _ _ _ hw) (scale_pos _ ha) light
  refine ⟨S,?_,fun X hx ↦ ok X (hx.trans hc)⟩
  simp only [cost_val,scale_val] at bound
  exact_mod_cast bound

end GroupOptimization.GeneralDeltaIP.Flow.Tolls
