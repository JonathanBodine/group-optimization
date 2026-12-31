import GeneralDeltaChallenges.WingPin
import GeneralDeltaIP.WingFamily.Results

/-! # Selecting the groups to pin

Each selected group is charged one dimension of the rank overlap of the
selected union with Y. This overlap is bounded by the order of Y. A failure
of absorption would raise the overlap by at least one, so it cannot occur
for a largest selection satisfying the charge bound.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Wing

open Finset Binary Block Module
open scoped Classical

namespace Pinning

variable {ι C : Type} [Fintype ι] (B : Submodule (ZMod 2) (ι → ZMod 2)) (p : ι → C)

def rankAt (D : Set ι) := finrank (ZMod 2) (project B D)

theorem submod (S T : Finset C) :
    rankOn B p (S ∪ T) + rankOn B p (S ∩ T) ≤ rankOn B p S + rankOn B p T := by
  change rankAt B (region p (S ∪ T)) + rankAt B (region p (S ∩ T)) ≤ _
  rw [region_union, region_inter]
  exact finrank_project_submodular B _ _

theorem mono {S T : Finset C} (h : S ⊆ T) : rankOn B p S ≤ rankOn B p T := by
  let f := fun A : Finset C ↦ restrictCoords (ZMod 2) (region p A)
  have ker : LinearMap.ker (f T) ≤ LinearMap.ker (f S) := by
    intro x hx
    exact LinearMap.mem_ker.mpr (funext fun i ↦
      congrFun (LinearMap.mem_ker.mp hx) ⟨i,region_mono p h i.property⟩)
  have := Submodule.finrank_mono (inf_le_inf_left B ker)
  have := finrank_map_add_finrank_inf_ker B (f S)
  have := finrank_map_add_finrank_inf_ker B (f T)
  change finrank (ZMod 2) (B.map (f S)) ≤ finrank (ZMod 2) (B.map (f T))
  omega

theorem bound [Fintype C] {Y Z : Finset C} (dis : Disjoint Y Z) :
    rankOn B p Y + rankOn B p Z ≤ order B p Y + rankOn B p (Y ∪ Z) := by
  have sub := submod B p (Y ∪ Z) Yᶜ
  have join : Y ∪ Z ∪ Yᶜ = univ := by ext; simp; tauto
  have meet : (Y ∪ Z) ∩ Yᶜ = Z := by
    ext i
    have : i ∈ Y → i ∈ Z → False := fun a b ↦ disjoint_left.mp dis a b
    simp; tauto
  rw [join,meet] at sub
  have total : rankOn B p univ = finrank (ZMod 2) B := by
    have a := finrank_sectionSpace_add_finrank_project B ∅
    have zero : sectionSpace B ∅ = ⊥ := by
      ext x
      have eq : x = 0 := funext fun i ↦ i.property.elim
      simp [eq]
    rw [zero,finrank_bot,zero_add] at a
    change rankAt B (region p univ) = _
    rw [show region p univ = (∅ : Set ι)ᶜ by ext; simp [region]]
    exact a
  have cut : order B p Y + finrank (ZMod 2) B = rankOn B p Y + rankOn B p Yᶜ := by
    change _ = _ + rankAt B (region p Yᶜ)
    rw [region_compl]
    exact cutOrder_add_finrank B _
  omega

theorem gain (Y Z A : Finset C)
    (fail : rankOn B p (A ∪ Y) + rankOn B p Z < rankOn B p (A ∪ Z) + rankOn B p Y) :
    rankOn B p (Y ∪ (A ∪ Z)) + rankOn B p Z < rankOn B p (Y ∪ Z) + rankOn B p (A ∪ Z) := by
  have sm := submod B p (A ∪ Y) (Y ∪ Z)
  have lower := mono B p (show Y ⊆ (A ∪ Y) ∩ (Y ∪ Z) from
    subset_inter subset_union_right subset_union_left)
  rw [show A ∪ Y ∪ (Y ∪ Z) = Y ∪ (A ∪ Z) by ext; simp; tauto] at sm
  omega

end Pinning

theorem pinGroups : PinGroups := by
  intro ι C _ _ B p Y F sep
  let r := rankOn B p
  let good (N : Finset (Finset C)) := N.card + r (Y ∪ packed N) ≤ r Y + r (packed N)
  let candidates := F.powerset.filter good
  have empty : ∅ ∈ candidates :=
    mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simp [good,packed]⟩
  obtain ⟨N,hn,best⟩ := candidates.exists_max_image card ⟨_,empty⟩
  obtain ⟨ns,le⟩ := mem_filter.mp hn
  have sub := mem_powerset.mp ns
  have dis : Disjoint Y (packed N) := by
    refine disjoint_left.mpr fun c cy cn ↦ ?_
    obtain ⟨A,ha,ca⟩ := mem_biUnion.mp cn
    exact disjoint_left.mp (sep A (sub ha)) cy ca
  unfold good r at le
  refine ⟨N,sub,?_,?_⟩
  · have := Pinning.bound B p dis
    omega
  intro A ha
  obtain ⟨af,an⟩ := mem_sdiff.mp ha
  by_contra! fail
  have step := Pinning.gain B p Y (packed N) A fail
  have more : insert A N ∈ candidates := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset af sub),?_⟩
    have eq : packed (insert A N) = A ∪ packed N := by simp [packed]
    unfold good r
    rw [eq,card_insert_of_notMem an]
    omega
  have := best _ more
  rw [card_insert_of_notMem an] at this
  omega

end GroupOptimization.GeneralDeltaIP.Wing
