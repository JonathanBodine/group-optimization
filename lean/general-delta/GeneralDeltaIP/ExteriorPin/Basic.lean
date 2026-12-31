import GeneralDeltaChallenges.ExteriorPin
import GeneralDeltaIP.ExteriorGroup.Results
import GeneralDeltaIP.RepairCycle.Results
import GeneralDeltaIP.RepairBasics.Results

/-! # Recovering the original potential from the surviving differences -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Exterior

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair Transport Interpolation

variable {E F M N I J L K : Type} {A B C D X Y Z : Set I} {S : Set E}
    {U V W : Space I} {T : Relations.Rel E M} {x y z : Bits I}
    {m n k r t : ℕ}

theorem integrate : Integrate := by
  intro m n u p spec x pin
  let z := cyclic n x
  have even : (∑ j, z (u j)) = 0 := by
    have eq : (∑ j, z (u j)) = ∑ i, z i :=
      Fintype.sum_of_injective u u.injective _ _ pin (fun _ ↦ rfl)
    exact eq.trans ((cycleLaws n).2.1 x)
  obtain ⟨y,hy⟩ := (cycleLaws m).2.2 _ even
  let g := Replication.read (ZMod 2) p
  have same : cyclic n (g y) = cyclic n x := by
    funext i
    obtain ⟨hit,off⟩ := readGaps u p spec y
    by_cases h : i ∈ Set.range u
    · obtain ⟨j,rfl⟩ := h
      exact (hit j).trans (congrFun hy j)
    exact (off i h).trans (pin i h).symm
  obtain ⟨a,h⟩ := (cycleLaws n).1 (x - g y) (by rw [map_sub,same,sub_self])
  exact ⟨fun j ↦ a + y j,funext fun i ↦ (sub_eq_iff_eq_add.mp
    (show x i - g y i = a from h i)).symm⟩

theorem restrictGaps : RestrictGaps := by
  intro E m n u p T spec
  ext v
  constructor
  · rintro ⟨b,hb,rfl⟩
    obtain ⟨hit,off⟩ := readGaps u p spec (marks E _ b)
    have hb' := Submodule.mem_comap.mp hb
    refine ⟨_,mem_cut.mpr ⟨⟨_,hb',rfl⟩,?_⟩,?_⟩
    · rintro _ ⟨i,hi,rfl⟩
      exact off i hi
    funext i
    cases i with
    | inl => rfl
    | inr j => exact hit j
  rintro ⟨y,hy,rfl⟩
  obtain ⟨⟨b,hb,rfl⟩,pin⟩ := mem_cut.mp hy
  obtain ⟨x,hx⟩ := integrate u p spec (marks E _ b) (fun i hi ↦ pin _ ⟨i,hi,rfl⟩)
  refine ⟨Sum.elim (phys E _ b) x,?_,?_⟩
  · have eq : boundaryMap E (Replication.read (ZMod 2) p) (Sum.elim (phys E _ b) x) = b := by
      funext i
      cases i with
      | inl => rfl
      | inr j => exact congrFun hx j
    apply Submodule.mem_comap.mpr
    rwa [eq]
  have hit := (readGaps u p spec x).1
  rw [hx] at hit
  funext i
  cases i with
  | inl => rfl
  | inr j => exact (hit j).symm

end GroupOptimization.GeneralDeltaIP.Exterior
