import GeneralDeltaChallenges.AstraRegularLocal
import GeneralDeltaIP.Binary.Duality

/-! # Representatives for the linking pairing -/

noncomputable section
set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Astra.Regular.Link.Local

open Matrix Binary Function
open scoped Classical

variable {p r : ℕ} [Fact p.Prime] {E : Type} {A : Matrix (Fin r) E (O p)}
  {V : Submodule (ZMod p) (E → ZMod p)}

theorem pn (p : ℕ) [Fact p.Prime] : (p : O p) ≠ 0 := by
  have sub : den p ≤ nonZeroDivisors ℤ := by
    intro d hd
    apply mem_nonZeroDivisors_of_ne_zero
    rintro rfl
    exact (show (Int.castRingHom (ZMod p)) 0 ≠ 0 from hd) (map_zero _)
  have inj := IsLocalization.injective (O p) sub
  simpa using inj.ne (show (p : ℤ) ≠ 0 by exact_mod_cast (Fact.out : p.Prime).ne_zero)

theorem dvd {z : O p} (h : red p z = 0) : (p : O p) ∣ z := by
  obtain ⟨⟨a,b⟩,e⟩ := IsLocalization.surj (den p) z
  have he := congrArg (red p) e
  rw [map_mul,h,zero_mul] at he
  have hd : (p : ℤ) ∣ a := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp (by simpa using he.symm)
  rw [← (IsLocalization.map_units (O p) b).dvd_mul_right,e]
  simpa using map_dvd (algebraMap ℤ (O p)) hd

theorem reduce_digit (x : E → ZMod p) : red p ∘ digit x = x := by
  ext i
  simp [digit]

theorem diff {u : E → O p} {x : E → ZMod p} (hu : red p ∘ u = x) :
    ∃ a, u = digit x + (p : O p) • a := by
  have h (i) : (p : O p) ∣ u i - digit x i := dvd (by
    rw [map_sub,sub_eq_zero]
    exact congrFun (hu.trans (reduce_digit x).symm) i)
  choose a ha using h
  exact ⟨a,funext fun i ↦ by rw [Pi.add_apply,Pi.smul_apply,smul_eq_mul,← ha i]; ring⟩

theorem divide_spec {z : O p} (h : red p z = 0) : z = (p : O p) * divide p z := by
  rw [divide,dite_eq_left (dvd h)]
  exact (dvd h).choose_spec

variable [Fintype E]

theorem numerator (l : Lift A V) {x : E → ZMod p} (hx : x ∈ dual V)
    {u : E → O p} (hu : red p ∘ u = x) (v : Fin r → O p) :
    red p (v ⬝ᵥ A *ᵥ u) = 0 := by
  rw [dotProduct_mulVec,RingHom.map_dotProduct,hu]
  have e : red p ∘ (v ᵥ* A) = word A (red p ∘ v) := funext (RingHom.map_vecMul _ _ _)
  rw [e]
  exact mem_dual.mp hx _ ((l.2 _).mpr ⟨_,rfl⟩)

theorem representatives : Representatives := by
  intro p r _ E _ A V l x hx t u v hu hv hs
  obtain ⟨a,ea⟩ := diff hu
  obtain ⟨b,eb⟩ := diff hv
  have hzero (e) (ne : word A t e ≠ 0) : a e = 0 := by
    have eq : x e = 0 := by rw [← hu,Function.comp_apply,hs _ ne,map_zero]
    have h := congrFun ea e
    simpa [hs _ ne,digit,eq,pn] using h.symm
  have hz : red p (v ⬝ᵥ A *ᵥ a) = 0 := by
    rw [dotProduct_mulVec,RingHom.map_dotProduct]
    have e : red p ∘ (v ᵥ* A) = word A t := by
      rw [← hv]
      exact funext (RingHom.map_vecMul _ _ _)
    rw [e]
    apply Finset.sum_eq_zero
    intro i _
    by_cases zero : word A t i = 0
    · simp [zero]
    simp [hzero i zero]
  let N := digit t ⬝ᵥ A *ᵥ digit x
  have n : N = (p : O p) * divide p N := divide_spec (numerator l hx (reduce_digit x) _)
  refine ⟨divide p N + b ⬝ᵥ A *ᵥ digit x + v ⬝ᵥ A *ᵥ a,?_,?_⟩
  · rw [mul_add,mul_add,← n,ea,mulVec_add,mulVec_smul,dotProduct_add,dotProduct_smul,
      eb,add_dotProduct,smul_dotProduct,smul_eq_mul,smul_eq_mul]
  rw [map_add,map_add,hz,numerator l hx (reduce_digit x),add_zero,add_zero]
  rfl

end GroupOptimization.GeneralDeltaIP.Astra.Regular.Link.Local
