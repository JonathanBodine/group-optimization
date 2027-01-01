import GeneralDeltaIP.AstraWalks.SideRank

/-! # Combining the two high-dimensional spaces of tests -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Ports
open GeneralDeltaIP.Flow Signs DirectedPaths Finset Relation
open scoped Classical

variable {V I P : Type} {f : I → Dart V} {p : P → State V}
  {x y z : Node I P} {s : State V} {a b : Place V I P}
  {L : List (Node I P)} {W : List (Place V I P)} {i j : P}

open Equality Wick Pairings Matrix
variable {G : Type} [AddCommGroup G] {γ : Node I P → G} {χ : AddChar G ℂ}
open Trails
variable {side : P → Bool} {O R : Finset (I ⊕ P)} {ω : ℂ} {X : Finset V}
  {q c b₀ : ℕ} {K : Type} [Field K]
open Module LinearMap
variable [Fintype P] {Y : ∀ b, Submodule K (Vector K side b)}
  {A B : Matrix P P K}

def combine (Y : ∀ b, Submodule K (Vector K side b)) :
    ((Y true) × (Y false)) →ₗ[K] (P → K) where
  toFun z := pad (side := side) ⟨true,z.1.val⟩ + pad (side := side) ⟨false,z.2.val⟩
  map_add' a b := by
    ext i
    cases h : side i <;> simp [pad,h]
  map_smul' a b := by
    ext i
    cases h : side i <;> simp [pad,h]

omit [Fintype P] in
theorem combine_inj (Y : ∀ b, Submodule K (Vector K side b)) :
    Function.Injective (combine Y) := by
  intro a b e
  apply Prod.ext
  · ext i
    simpa [combine,pad,i.property] using congrFun e i.val
  ext i
  simpa [combine,pad,i.property] using congrFun e i.val

theorem combine_size (size : large side c Y) :
    Fintype.card P ≤ finrank K (range (combine Y)) + 2*c := by
  rw [finrank_range_of_inj (combine_inj Y),finrank_prod]
  have e : Fintype.card P = Fintype.card (Side side true) + Fintype.card (Side side false) := by
    simpa [Side] using (Fintype.sum_subtype_add_sum_subtype (fun i ↦ side i = true) (fun _ ↦ (1:ℕ))).symm
  have a := size true
  have b := size false
  omega

theorem wholeRank (size : large side c Y)
    (h : ∀ x y, freeAt Y x → freeAt Y y → test A x y = 0) : A.rank ≤ 4*c := by
  suffices A.rank ≤ 2*c + 2*c by omega
  apply viaSpaces _ _ _ (combine_size size) (combine_size size)
  rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩
  change (pad (side := side) ⟨true,a.1.val⟩ + pad (side := side) ⟨false,a.2.val⟩) ⬝ᵥ
    A *ᵥ (pad (side := side) ⟨true,b.1.val⟩ + pad (side := side) ⟨false,b.2.val⟩) = 0
  rw [mulVec_add,add_dotProduct,dotProduct_add,dotProduct_add]
  unfold test at h
  simp only [h ⟨true,a.1⟩ ⟨true,b.1⟩ a.1.property b.1.property,
    h ⟨true,a.1⟩ ⟨false,b.2⟩ a.1.property b.2.property,
    h ⟨false,a.2⟩ ⟨true,b.1⟩ a.2.property b.1.property,
    h ⟨false,a.2⟩ ⟨false,b.2⟩ a.2.property b.2.property,add_zero]

theorem normalized_test (A B : Matrix P P K) (s : Bool → K) (x y : Column K side) :
    test (normalized side s A B) x y =
      test A x y - s x.1 * test B x y * s y.1 := by
  rw [test_block,test_block,test_block]
  simp only [blockAt,dotProduct,mulVec,submatrix_apply,normalized,of_apply,
    Finset.mul_sum,Finset.sum_mul,← sum_sub_distrib]
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
  rw [i.property,j.property]
  ring

end GroupOptimization.GeneralDeltaIP.AstraWalks.Ports