import GeneralDeltaChallenges.GridCross
import GeneralDeltaIP.GridDeficit.Results
import GeneralDeltaIP.Trace.Basic

/-! # Lifting a balanced deficient cut from a deletion

Regard both shores as sets of original labels. Neither terminal counts
nor projection ranks change under this relabelling.
-/

namespace GroupOptimization.GeneralDeltaIP.Grid.BothCuts

open Binary Module
open scoped Classical

variable {K E : Type} [Field K] {T P Q : Set E} {e : E}

theorem complement (apart : Disjoint P Q) (all : P ∪ Q = survives e) :
    Pᶜ = insert e Q := by
  ext i
  have member : i ∈ P ∨ i ∈ Q ↔ i ≠ e := Set.ext_iff.mp all i
  rw [Set.mem_compl_iff,Set.mem_insert_iff]
  constructor
  · intro h
    by_cases he : i = e
    · exact .inl he
    exact .inr ((member.mpr he).resolve_left h)
  rintro (he|hq) hp
  · exact member.mp (.inl hp) he
  exact Set.disjoint_left.mp apart hp hq

theorem rank_image (U : Submodule K (E → K)) (D : Set E) (A : Set D) :
    finrank K (project (project U D) A) = finrank K (project U (Subtype.val '' A)) := by
  let f : A → E := fun i ↦ i.val.val
  have eq : Subtype.val '' A = Set.range f := by
    ext i
    exact ⟨fun ⟨j,hj,h⟩ ↦ ⟨⟨j,hj⟩,h⟩,fun ⟨j,h⟩ ↦ ⟨j.val,j.property,h⟩⟩
  rw [eq,Trace.finrank_project_range,project,project,← Submodule.map_comp]
  rfl

theorem terminal_count (A : Set (survives e)) :
    Nat.card ↥(T ∩ (Subtype.val '' A)) = Nat.card ↥(residual T e ∩ A) := by
  have eq : T ∩ (Subtype.val '' A) = Subtype.val '' (residual T e ∩ A) := by
    ext i
    constructor
    · rintro ⟨h,⟨j,hj,rfl⟩⟩
      exact ⟨j,⟨h,hj⟩,rfl⟩
    rintro ⟨j,⟨h,hj⟩,rfl⟩
    exact ⟨h,j,hj,rfl⟩
  rw [eq,Nat.card_coe_set_eq,Nat.card_coe_set_eq,Set.ncard_image_of_injective _
    Subtype.val_injective]

theorem residual_count (out : e ∉ T) : Nat.card (residual T e) = Nat.card T := by
  have eq : Subtype.val '' residual T e = T := by
    ext i
    constructor
    · rintro ⟨j,hj,rfl⟩
      exact hj
    intro hi
    exact ⟨⟨i,fun he ↦ out ((show i = e from he) ▸ hi)⟩,hi,rfl⟩
  rw [Nat.card_coe_set_eq,Nat.card_coe_set_eq,← Set.ncard_image_of_injective _
    Subtype.val_injective,eq]

theorem lift [Fintype E] {U : Submodule K (E → K)} {s : ℕ}
    (size : Nat.card T = 2*s) (out : e ∉ T)
    (fail : ¬ FullyLinked (project U (survives e)) (residual T e)) :
    ∃ P Q : Set E, Disjoint P Q ∧ P ∪ Q = survives e ∧
      Nat.card ↥(T ∩ P) = s ∧ Nat.card ↥(T ∩ Q) = s ∧
      finrank K (project U P) + finrank K (project U Q) < s + finrank K U := by
  obtain ⟨A,pa,qa,low⟩ := deficit _ _ s ((residual_count out).trans size) fail
  refine ⟨Subtype.val '' A,Subtype.val '' Aᶜ,?_,?_,
    (terminal_count A).trans pa,(terminal_count Aᶜ).trans qa,?_⟩
  · apply Set.disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,h⟩
    exact hy (Subtype.val_injective h ▸ hx)
  · rw [← Set.image_union,Set.union_compl_self,Set.image_univ,Subtype.range_coe]
  have total := cutOrder_add_finrank (project U (survives e)) A
  rw [rank_image,rank_image] at total
  have le := finrank_project_le U (survives e)
  omega

end GroupOptimization.GeneralDeltaIP.Grid.BothCuts
