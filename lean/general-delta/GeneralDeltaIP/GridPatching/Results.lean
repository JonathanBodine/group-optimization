import GeneralDeltaChallenges.GridGates
import GeneralDeltaIP.GridResponse.Results
import GeneralDeltaIP.GridDepend.Results

/-! # Patching parity-constrained words on disjoint circuit summands -/

namespace GroupOptimization.GeneralDeltaIP.Grid

open Binary Relations Mark Block Finset Function
open scoped Classical

variable {E I : Type} [Fintype E] {U : Space E}

/-- On a circuit the single parity constraint is sufficient. Prescribe all
positions but one independently and recover that last bit by taking the sum. -/
theorem Circuit.realize {C : Set E} (c : Circuit U C) {x : Bits E} (even : response x C = 0) :
    restrictCoords (ZMod 2) C x ∈ project U C := by
  obtain ⟨e,he⟩ := c.nonempty
  have strict : C \ {e} ⊂ C := ⟨Set.sdiff_subset,fun sub ↦ (sub he).2 rfl⟩
  have full : project U (C \ {e}) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Module.finrank_pi,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
    exact c.minimal _ strict
  obtain ⟨y,hy,same⟩ := mem_project.mp
    (show restrictCoords (ZMod 2) (C \ {e}) x ∈ project U (C \ {e}) from full.ge Submodule.mem_top)
  have other (i : E) (hi : i ∈ C) (ne : i ≠ e) : y i = x i :=
    congrFun same ⟨i,hi,ne⟩
  have total : (∑ i ∈ C.toFinset, (y i - x i)) = 0 := by
    rw [sum_sub_distrib]
    change response y C - response x C = 0
    rw [(dep_iff_response _ _).mp c.dependency y hy,even,sub_self]
  rw [sum_eq_single_of_mem e (Set.mem_toFinset.mpr he)
    (fun i hi ne ↦ sub_eq_zero.mpr (other i (Set.mem_toFinset.mp hi) ne))] at total
  refine mem_project.mpr ⟨y,hy,?_⟩
  funext i
  change y i.val = x i.val
  rcases eq_or_ne i.val e with eq|ne
  · rw [eq,sub_eq_zero.mp total]
  exact other i i.property ne

/-- Zero overlap lets each individual lift vanish on all other summands. -/
theorem Direct.patch [Fintype I] {C : I → Set E} (dir : Direct U (Set.range C))
    (inj : Injective C) (data : I → Bits E) (even : ∀ i, response (data i) (C i) = 0) :
    ∃ x ∈ U, ∀ i, ∀ e ∈ C i, x e = data i e := by
  let rest (i : I) := ⋃₀ (Set.range C \ {C i})
  have lift (i : I) : ∃ y ∈ center U (rest i),
      restrictCoords (ZMod 2) (C i) y = restrictCoords (ZMod 2) (C i) (data i) := by
    apply mem_project.mp
    rw [show project (center U (rest i)) (C i) = project U (C i) from
      project_center_of_overlap (dir.skew _ (Set.mem_range_self i))]
    exact (dir.circuit _ (Set.mem_range_self i)).realize (even i)
  choose y pin same using lift
  refine ⟨∑ i, y i,U.sum_mem fun i _ ↦ (pin i).1,?_⟩
  intro i e he
  rw [Finset.sum_apply,sum_eq_single_of_mem i (mem_univ _)]
  · exact congrFun (same i) ⟨e,he⟩
  intro j _ ne
  have mem : e ∈ rest j := ⟨C i,⟨Set.mem_range_self _,fun eq ↦ ne (inj eq).symm⟩,he⟩
  exact congrFun (LinearMap.mem_ker.mp (pin j).2) ⟨e,mem⟩

theorem patching : Patching := by
  intro I E _ _ U C K inj dir
  let J := ⋃ i, C i \ K i
  refine ⟨J,?_,?_⟩
  · intro x hx i
    have dep := (dir.circuit _ (Set.mem_range_self i)).dependency
    refine ⟨(dep_iff_response _ _).mp dep x hx.1,fun e he ↦ ?_⟩
    exact congrFun (LinearMap.mem_ker.mp hx.2) ⟨e,Set.mem_iUnion.mpr ⟨i,he⟩⟩
  intro data ok
  obtain ⟨x,hx,same⟩ := dir.patch inj data (fun i ↦ (ok i).1)
  refine ⟨x,⟨hx,LinearMap.mem_ker.mpr ?_⟩,same⟩
  funext e
  obtain ⟨i,he⟩ := Set.mem_iUnion.mp e.property
  exact (same i e he.1).trans ((ok i).2 e he)

end GroupOptimization.GeneralDeltaIP.Grid
