import GeneralDeltaChallenges.GridResponses
import GeneralDeltaIP.GridRows.Results
import GeneralDeltaIP.GridDepend.Basic

/-! # Detecting dependencies by their responses on the axes -/

namespace GroupOptimization.GeneralDeltaIP.Grid

open Binary Relations Mark Block Finset
open scoped Classical

variable {E : Type} [Fintype E] {U : Space E} {B D S : Set E} {w : E → Bits E}

/-- Pinning a subset of a coordinate basis retains every other axis. -/
theorem Axes.retained (axes : Axes U B w) (basis : IsBasis U B) (sub : D ⊆ B) :
    IsBasis (center U D) (B \ D) ∧ Axes (center U D) (B \ D) w := by
  have pin := Outside.pin_rank U D (B \ D)
  rw [Set.union_comm,Set.union_sdiff_cancel sub] at pin
  have all := Outside.pin_rank U D Set.univ
  rw [Set.univ_union] at all
  have ind := Capacity.sub_ind basis.1 sub
  have span : rk U B = rk U Set.univ := basis.2
  have count := Set.ncard_inter_add_ncard_sdiff_eq_ncard B D
  rw [Set.inter_eq_right.mpr sub] at count
  have := basis.1
  refine ⟨⟨by omega,by unfold Spans; omega⟩,?_⟩
  rintro r ⟨hr,off⟩
  refine ⟨⟨(axes r hr).1,LinearMap.mem_ker.mpr ?_⟩,fun i hi ↦ (axes r hr).2 i hi.1⟩
  funext i
  have ne : i.val ≠ r := fun eq ↦ off (eq ▸ i.property)
  exact ((axes r hr).2 i (sub i.property)).trans (ite_eq_right ne)

theorem response_eq_dot (x y : Bits E) (support : ∀ i, y i ≠ 0 ↔ i ∈ S) :
    response x S = x ⬝ᵥ y := by
  have eq : S.toFinset = univ.filter (fun i ↦ i ∈ S) := by ext; simp
  rw [response,eq,sum_filter,dotProduct]
  apply sum_congr rfl
  intro i _
  by_cases hi : i ∈ S
  · have one := (by decide : ∀ a : ZMod 2, a ≠ 0 → a = 1) _ ((support i).mpr hi)
    rw [ite_eq_left hi,one,mul_one]
  have zero : y i = 0 := by_contra fun nz ↦ hi ((support i).mp nz)
  rw [ite_eq_right hi,zero,mul_zero]

theorem dep_iff_response (U : Space E) (S : Set E) :
    Dep U S ↔ ∀ x ∈ U, response x S = 0 := by
  constructor
  · intro dep x hx
    obtain ⟨y,hy,support⟩ := dep.word
    exact (response_eq_dot x y support).trans (mem_dual.mp hy x hx)
  intro vanish
  let y : Bits E := fun i ↦ if i ∈ S then 1 else 0
  have support (i : E) : y i ≠ 0 ↔ i ∈ S := by by_cases hi : i ∈ S <;> simp [y,hi]
  refine ⟨y,mem_dual.mpr (fun x hx ↦ (response_eq_dot x y support).symm.trans (vanish x hx)),?_⟩
  ext i
  simp [activeOn,support]

theorem response_expand (basis : IsBasis U B) (axes : Axes U B w) {x : Bits E}
    (hx : x ∈ U) (S : Set E) :
    response x S = ∑ r ∈ B.toFinset, x r * response (w r) S := by
  conv => lhs; rw [basis.expand axes hx]
  simp only [response,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  rw [Finset.sum_comm]

theorem responseLaws : ResponseLaws := by
  intro E _ U B w S
  refine ⟨dep_iff_response U S,fun basis axes ↦ ?_⟩
  rw [dep_iff_response]
  refine ⟨fun vanish r hr ↦ vanish _ (axes r hr).1,?_⟩
  intro quiet x hx
  rw [response_expand basis axes hx S]
  exact Finset.sum_eq_zero fun i hi ↦ by rw [quiet i (Set.mem_toFinset.mp hi),mul_zero]

end GroupOptimization.GeneralDeltaIP.Grid
