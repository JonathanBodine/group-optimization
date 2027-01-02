import GroupOptimization.DeltaModularIP.PlaneTopologyAndFlatWalls.ApexCentralSpacesHelpers
import GroupOptimization.DeltaModularIP.PlaneTopologyAndFlatWalls.MixedBricksHelpers
import GroupOptimization.DeltaModularIP.Shared.Clique.SeamRelation

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Module
open scoped Classical
open Function
open PlaneWall

section

variable {p b α : ℕ} (A : Central p b α)

private theorem apexCentralSpaces_aux_off : A.FR ⊆ A.H.edgesᶜ := by
  rintro e ⟨Q,hQ,he⟩
  exact hQ.1.1 he

private theorem apexCentralSpaces_aux_closed : ∀ z ∈ A.T, A.FR.indicator z ∈ A.T := by
  have h (B : Set (Set A.E)) (hb : B ⊆ A.retained) :
      ∀ z ∈ A.T, (⋃₀ B).indicator z ∈ A.T := by
    induction B, B.toFinite using Set.Finite.induction_on with
    | empty =>
      intro z _
      rw [Set.sUnion_empty,Set.indicator_empty]
      exact A.T.zero_mem
    | @insert Q B _ _ ih =>
      intro z hz
      have hq := (hb (Set.mem_insert Q B)).1.2.2.1
      have hB := ih (Set.Subset.trans (Set.subset_insert _ _) hb) z hz
      have eq : (⋃₀ insert Q B).indicator z = (⋃₀ B).indicator z +
          Q.indicator (z - (⋃₀ B).indicator z) := by
        rw [Set.sUnion_insert]
        funext i
        by_cases hi : i ∈ Q <;> by_cases hj : i ∈ ⋃₀ B <;> simp [Set.indicator,hi,hj]
      rw [eq]
      exact A.T.add_mem hB (hq _ (A.T.sub_mem hz hB))
  exact h _ Set.Subset.rfl

open Shared.Clique.Pasting in
private theorem apexCentralSpaces_aux_primal (x : A.R → ZMod 2) :
    x ∈ A.checkV ↔ ∃ a, Set.EqOn (A.extend x) (gradient A.G a) A.Hc.edges ∧
      ∀ z ∈ A.TR, A.extend x ⬝ᵥ z = a ⬝ᵥ A.charge z := by
  constructor
  · rintro ⟨w,hw,rfl⟩
    obtain ⟨a,ha,he⟩ := (A.readings w).mp hw
    let c := a (A.H.vertex A.o)
    let a' : A.Vtx → ZMod 2 := a - fun _ ↦ c
    have shift : gradient A.G a' = gradient A.G a := by
      funext i
      change (a (A.G i true) - c) - (a (A.G i false) - c) = _
      exact sub_sub_sub_cancel_right _ _ _
    have eq := apexCentralSpaces_aux_ext A w
    refine ⟨a',?_,?_⟩
    · rw [shift]
      exact (eq.mono Set.subset_union_left).trans (ha.mono (apexCentralSpaces_aux_sub A))
    intro z hz
    have keep : ({A.H.vertex A.o}ᶜ : Set A.Vtx).indicator a' = a' := by
      funext v
      by_cases hv : v = A.H.vertex A.o <;> simp [a',c,hv]
    rw [dotProduct_comm, dot_eq hz.2 (eq.mono Set.subset_union_right),dotProduct_comm,he z hz.1,
      Central.charge, ← dot_cut,keep]
    have zero : (fun _ : A.Vtx ↦ c) ⬝ᵥ A.P z = 0 := by
      rw [dotProduct,← Finset.mul_sum,A.even z hz.1,mul_zero]
    rw [show a' = a - (fun _ ↦ c) from rfl,sub_dotProduct,zero,sub_zero]
  rintro ⟨a,hg,ht⟩
  let a' := ({A.H.vertex A.o}ᶜ : Set A.Vtx).indicator a
  obtain ⟨f,hf⟩ := apexLocality_aux_transpose A.P
  let y := A.H.edges.piecewise (gradient A.G a') (f a')
  let w := A.FR.piecewise (A.extend x) y
  have hy (z) (hz : z ∈ A.T) : y ⬝ᵥ z = a' ⬝ᵥ A.P z := by
    have eq : Set.EqOn y (f a') A.H.edgesᶜ := fun i hi ↦ Set.piecewise_eq_of_notMem _ _ _ hi
    rw [dotProduct_comm, dot_eq (A.offWall z hz) eq,dotProduct_comm,hf]
  have hmem : w ∈ A.Att := by
    refine (A.readings w).mpr ⟨a',?_,?_⟩
    · intro i hi
      have hn : i ∉ A.FR := fun h ↦ apexCentralSpaces_aux_off A h hi
      simp [w,y,hi,hn]
    intro z hz
    have ht' := apexCentralSpaces_aux_closed A z hz
    have hz' : A.FR.indicator z ∈ A.TR :=
      ⟨ht',fun i hi ↦ by_contra fun hn ↦ hi (Set.indicator_of_notMem hn _)⟩
    have eq : w = y + A.FR.indicator (A.extend x - y) := by
      funext i
      by_cases hi : i ∈ A.FR <;> simp [w,hi]
    rw [eq, add_dotProduct,dot_cut,sub_dotProduct,ht _ hz',Central.charge,← dot_cut,hy _ ht',
      hy _ hz]
    exact add_eq_left.mpr (sub_self _)
  refine ⟨w,hmem,funext fun i ↦ ?_⟩
  change w i.val = x i
  have ext : A.extend x i.val = x i := by simp [Central.extend,i.property]
  by_cases hi : i.val ∈ A.FR
  · simpa [w,hi] using ext
  have hc : i.val ∈ A.Hc.edges := i.property.resolve_right hi
  have he (b) : a' (A.G i.val b) = a (A.G i.val b) := by
    apply Set.indicator_of_mem
    intro h
    exact A.groundOutside (.inr (Set.mem_iUnion₂.mpr ⟨_,hc,b,h⟩))
  have hw : w i.val = gradient A.G a' i.val := by
    simp [w,y,hi,apexCentralSpaces_aux_sub A hc]
  rw [hw,← ext,hg hc]
  exact congrArg₂ (· - ·) (he true) (he false)

end

/-- Theorem 8.14, Claim 1 (The spaces V̌ and V̌ᗮ). Under the standing assumptions
of Steps 1–3, V̌ consists of central gradients with the retained charge equations.
In the dual, the retained part lies in T_R and its charge is the odd vertex set.
Potentials outside the central wall are immaterial. -/
theorem apexCentralSpaces {p b α : ℕ} (A : Central p b α) :
    (∀ x, x ∈ A.checkV ↔ ∃ a, Set.EqOn (A.extend x) (gradient A.G a) A.Hc.edges ∧
      ∀ z ∈ A.TR, A.extend x ⬝ᵥ z = a ⬝ᵥ A.charge z) ∧
    ∀ x, x ∈ dual A.checkV ↔
      let y := A.Hc.edges.indicator (A.extend x)
      let z := A.FR.indicator (A.extend x)
      z ∈ A.TR ∧ odd A.G y = A.charge z := by
  refine ⟨apexCentralSpaces_aux_primal A,?_⟩
  intro x
  let y := A.Hc.edges.indicator (A.extend x)
  let z := A.FR.indicator (A.extend x)
  change x ∈ dual A.checkV ↔ z ∈ A.TR ∧ odd A.G y = A.charge z
  have sy : support y ⊆ A.Hc.edges :=
    fun _ hi ↦ by_contra fun hn ↦ hi (Set.indicator_of_notMem hn _)
  have sz : support z ⊆ A.FR :=
    fun _ hi ↦ by_contra fun hn ↦ hi (Set.indicator_of_notMem hn _)
  have total : A.extend x = y + z := by
    funext i
    by_cases hi : i ∈ A.FR
    · have hn : i ∉ A.Hc.edges :=
        fun h ↦ apexCentralSpaces_aux_off A hi (apexCentralSpaces_aux_sub A h)
      simp [y,z,hi,hn]
    by_cases hc : i ∈ A.Hc.edges
    · simp [y,z,hi,hc]
    have hn : i ∉ A.R := fun h ↦ hi (h.resolve_left hc)
    simp [y,z,hi,hc,Central.extend,hn]
  have pair (u : A.R → ZMod 2) (a : A.Vtx → ZMod 2) (w : A.E → ZMod 2)
      (hg : Set.EqOn (A.extend u) (gradient A.G a) A.Hc.edges)
      (hw : Set.EqOn (A.extend u) w A.FR) :
      u ⬝ᵥ x = a ⬝ᵥ odd A.G y + w ⬝ᵥ z := by
    have hz : Shared.Binary.restrictCoords (ZMod 2) A.Rᶜ (A.extend x) = 0 := by
      funext i
      simp [Central.extend,show i.val ∉ A.R from i.property]
    have eq (v : A.R → ZMod 2) :
        Shared.Binary.restrictCoords (ZMod 2) A.R (A.extend v) = v := by
      funext i
      simp [Central.extend,i.property]
    have he := Shared.Binary.dotProduct_restrictCoords A.R (A.extend u) (A.extend x) hz
    rw [eq,eq] at he
    rw [← he,total,dotProduct_add,dotProduct_comm _ y,
      Shared.Clique.Pasting.dot_eq sy hg,dotProduct_comm y,
      apexCentralSpaces_aux_odd,dotProduct_comm _ z,
      Shared.Clique.Pasting.dot_eq sz hw,dotProduct_comm z]
  rw [dual_eq,Shared.Binary.mem_dual]
  constructor
  · intro h
    have test (a : A.Vtx → ZMod 2) (w : A.E → ZMod 2)
        (ht : ∀ t ∈ A.TR, w ⬝ᵥ t = a ⬝ᵥ A.charge t) : a ⬝ᵥ odd A.G y + w ⬝ᵥ z = 0 := by
      let q := A.FR.piecewise w (gradient A.G a)
      let u := read (ZMod 2) (Subtype.val : A.R → A.E) q
      have hg : Set.EqOn (A.extend u) (gradient A.G a) A.Hc.edges := by
        intro i hi
        have hn : i ∉ A.FR := fun t ↦ apexCentralSpaces_aux_off A t (apexCentralSpaces_aux_sub A hi)
        exact (apexCentralSpaces_aux_ext A q (.inl hi)).trans
          (Set.piecewise_eq_of_notMem _ _ _ hn)
      have hw : Set.EqOn (A.extend u) w A.FR :=
        fun _ hi ↦ (apexCentralSpaces_aux_ext A q (.inr hi)).trans (Set.piecewise_eq_of_mem _ _ _ hi)
      rw [← pair u a w hg hw]
      apply h
      refine (apexCentralSpaces_aux_primal A u).mpr ⟨a,hg,?_⟩
      intro t ht'
      rw [dotProduct_comm, Shared.Clique.Pasting.dot_eq ht'.2 hw, dotProduct_comm, ht t ht']
    have hz : z ∈ A.T := by
      rw [← Shared.Binary.dual_dual A.T,Shared.Binary.mem_dual]
      intro w hw
      simpa using test 0 w (fun t ht ↦ by
        rw [zero_dotProduct,dotProduct_comm]
        exact Shared.Binary.mem_dual.mp hw t ht.1)
    refine ⟨⟨hz,sz⟩,sub_eq_zero.mp (dotProduct_eq_zero _ fun a ↦ ?_)⟩
    obtain ⟨f,hf⟩ := apexLocality_aux_transpose A.P
    let w := f (({A.H.vertex A.o}ᶜ : Set A.Vtx).indicator a)
    have hw (t) : w ⬝ᵥ t = a ⬝ᵥ A.charge t :=
      (hf _ t).trans (Shared.Clique.Pasting.dot_cut _ _ _)
    have eq := test a w (fun t _ ↦ hw t)
    rw [hw] at eq
    rw [dotProduct_comm,dotProduct_sub,sub_eq_add_neg,CharTwo.neg_eq]
    exact eq
  · rintro ⟨hz,ho⟩ u hu
    obtain ⟨a,hg,ht⟩ := (apexCentralSpaces_aux_primal A u).mp hu
    rw [pair u a (A.extend u) hg (Set.eqOn_refl _ _),ht z hz,ho,CharTwo.add_self_eq_zero]

end GroupOptimization.DeltaModularIP
end
