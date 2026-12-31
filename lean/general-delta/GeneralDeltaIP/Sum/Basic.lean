import GeneralDeltaChallenges.Sum
import GeneralDeltaIP.Replication.Read

/-! # Direct sums as products and as spaces on the two shores of a cut -/

namespace GroupOptimization.GeneralDeltaIP.Binary

open Module Replication

variable {K ι κ : Type} [Field K]
variable {U : Submodule K (ι → K)} {V : Submodule K (κ → K)}

theorem mem_directSum {x : ι ⊕ κ → K} :
    x ∈ directSum U V ↔ x ∘ Sum.inl ∈ U ∧ x ∘ Sum.inr ∈ V := Iff.rfl

theorem mem_parallelExtension {x : ι ⊕ Unit → K} {i : ι} :
    x ∈ parallelExtension U i ↔ x ∘ Sum.inl ∈ U ∧ x (.inr ()) = x (.inl i) := by
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨hy,rfl⟩
  · rintro ⟨hx,he⟩
    refine ⟨_,hx,?_⟩
    funext j
    cases j with
    | inl => rfl
    | inr => exact he.symm

/-- Put the two components of a product side by side. -/
def joinWords (K ι κ : Type) [Field K] : ((ι → K) × (κ → K)) →ₗ[K] (ι ⊕ κ → K) where
  toFun p := Sum.elim p.1 p.2
  map_add' _ _ := by funext j; cases j <;> rfl
  map_smul' _ _ := by funext j; cases j <;> rfl

theorem joinWords_injective : Function.Injective (joinWords K ι κ) := by
  intro x y h
  exact Prod.ext (funext fun i ↦ congrFun h (.inl i)) (funext fun i ↦ congrFun h (.inr i))

variable (U V)

theorem directSum_eq_map_prod :
    directSum U V = (U.prod V).map (joinWords K ι κ) := by
  ext x
  constructor
  · intro hx
    refine ⟨(x ∘ Sum.inl,x ∘ Sum.inr),mem_directSum.mp hx,?_⟩
    funext j
    cases j <;> rfl
  · rintro ⟨p,hp,rfl⟩
    exact hp

theorem finrank_directSum [Fintype ι] [Fintype κ] :
    finrank K (directSum U V) = finrank K U + finrank K V := by
  rw [directSum_eq_map_prod,← (Submodule.equivMapOfInjective _ joinWords_injective
    (U.prod V)).finrank_eq,(U.prodEquiv V).finrank_eq,Module.finrank_prod]

section Cut

variable {S : Set ι} {X : Submodule K (S → K)} {Y : Submodule K (↥(Sᶜ) → K)}

theorem mem_cutSum {x : ι → K} :
    x ∈ cutSum S X Y ↔ restrictCoords K S x ∈ X ∧ restrictCoords K Sᶜ x ∈ Y := Iff.rfl

variable (S X Y)

/-- Relabelling the cut by two disjoint sets of labels gives the direct sum. -/
theorem copies_cutSum [DecidablePred (· ∈ S)] :
    copies (cutSum S X Y) (Equiv.Set.sumCompl S) = directSum X Y := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact hy
  · intro hx
    let e := Equiv.Set.sumCompl S
    have he : read K e (x ∘ e.symm) = x := funext fun j ↦ congrArg x (e.symm_apply_apply j)
    exact ⟨x ∘ e.symm,show read K e (x ∘ e.symm) ∈ directSum X Y by rwa [he],he⟩

theorem finrank_cutSum [Fintype ι] :
    finrank K (cutSum S X Y) = finrank K X + finrank K Y := by
  classical
  rw [← finrank_directSum X Y,← copies_cutSum]
  exact (Submodule.equivMapOfInjective _
    (read_injective (Equiv.Set.sumCompl S).surjective) _).finrank_eq

end Cut

end GroupOptimization.GeneralDeltaIP.Binary
