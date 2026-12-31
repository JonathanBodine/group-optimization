import GeneralDeltaChallenges.MosaicEdges
import GeneralDeltaIP.CellGraph.Results

/-! # Restoring a zero coordinate or subdividing a column of an incidence map -/

namespace GroupOptimization.GeneralDeltaIP.Mosaic

open Binary Relations Function Pair.CellGraph
open scoped Classical

variable {E V : Type} [Fintype V]

private theorem split_column (x : Bits V) (h : Nat.card (support x) ≤ 2) :
    ∃ v : Bits V, Nat.card (support v) ≤ 1 ∧ Nat.card (support (x - v)) ≤ 1 := by
  by_cases small : Nat.card (support x) ≤ 1
  · exact ⟨0,by simp,by simpa using small⟩
  rw [Nat.card_coe_set_eq] at h small
  obtain ⟨a,ha⟩ := (Set.ncard_pos (support x).toFinite).mp (by omega)
  let v := ({a} : Set V).indicator x
  have sub : support (x - v) ⊆ support x \ {a} := by
    intro b hb
    have ne : b ∉ ({a} : Set V) := fun he ↦
      hb (sub_eq_zero.mpr (Set.indicator_of_mem he x).symm)
    refine ⟨?_,ne⟩
    change x b - v b ≠ 0 at hb
    rwa [show v b = 0 from Set.indicator_of_notMem ne x,sub_zero] at hb
  refine ⟨v,?_,?_⟩
  · rw [Nat.card_coe_set_eq]
    exact (Set.ncard_le_ncard Set.support_indicator_subset).trans_eq (Set.ncard_singleton a)
  rw [Nat.card_coe_set_eq]
  apply (Set.ncard_le_ncard sub).trans
  rw [Set.ncard_sdiff_singleton_of_mem ha]
  omega

/-- Adjoin the constraint r and use it to move part of a column to i. -/
private theorem extend (U : Space E) (i : E) (L : Bits E →ₗ[ZMod 2] Bits V)
    (old : ∀ x, restrictCoords (ZMod 2) {i}ᶜ x ∈ project U {i}ᶜ ↔ L x = 0)
    (r : Bits E →ₗ[ZMod 2] ZMod 2) (v : Bits V)
    (vanish : ∀ x ∈ U, r x = 0) (pivot : r (Pi.single i 1) = 1)
    (bound : ∀ k : E, Nat.card (support (L (Pi.single k 1) + r (Pi.single k 1) • v)) +
      (if r (Pi.single k 1) = 0 then 0 else 1) ≤ 2) :
    Incidence U := by
  let g := L + r.smulRight v
  let R : Unit → _ := fun _ ↦ r
  let G : Unit → _ := fun _ ↦ g
  refine ⟨V ⊕ Unit,inferInstance,combine R G,fun k ↦ ?_,?_⟩
  · exact (combine_card R G () (Pi.single k 1) (fun d ne ↦
      (ne (Subsingleton.elim _ _)).elim)).trans (bound k)
  have diff (x y : Bits E) (h : restrictCoords (ZMod 2) {i}ᶜ x =
      restrictCoords (ZMod 2) {i}ᶜ y) : x - y = (x i - y i) • Pi.single i 1 := by
    funext k
    by_cases eq : k = i
    · simp [eq]
    have he : x k = y k := congrFun h ⟨k,eq⟩
    simp [he,eq]
  ext x
  rw [LinearMap.mem_ker,combine_zero]
  simp only [R,G,Fintype.sum_unique,forall_const]
  constructor
  · intro hx
    have zero := (old x).mp ⟨x,hx,rfl⟩
    exact ⟨vanish x hx,by simp [g,zero,vanish x hx]⟩
  rintro ⟨hr,hg⟩
  have zero : L x = 0 := by simpa [g,hr] using hg
  obtain ⟨y,hy,eq⟩ := (old x).mpr zero
  have he := congrArg r (diff x y eq.symm)
  rw [map_sub,hr,vanish y hy,sub_zero,map_smul,pivot,smul_eq_mul,mul_one] at he
  have same := diff x y eq.symm
  rw [← he,zero_smul,sub_eq_zero] at same
  exact same.symm ▸ hy

theorem subdivide : Subdivide := by
  rintro E _ U i rule ⟨V,_,M,edge,eq⟩
  let L := M.comp (restrictCoords (ZMod 2) {i}ᶜ)
  have off : L (Pi.single i 1) = 0 := by
    have hz : restrictCoords (ZMod 2) {i}ᶜ (Pi.single i 1) = 0 :=
      funext fun k ↦ Pi.single_eq_of_ne k.property _
    simp [L,hz]
  have old (x) : restrictCoords (ZMod 2) {i}ᶜ x ∈ project U {i}ᶜ ↔ L x = 0 := by
    rw [eq,LinearMap.mem_ker]
    rfl
  have two (k : E) (ne : k ≠ i) : Nat.card (support (L (Pi.single k 1))) ≤ 2 := by
    let j : ↥({i}ᶜ : Set E) := ⟨k,ne⟩
    let : DecidableEq ↥({i}ᶜ : Set E) := Classical.typeDecidableEq _
    have he : restrictCoords (ZMod 2) {i}ᶜ (Pi.single k 1) = Pi.single j 1 := by
      funext t
      change (Pi.single k 1 : Bits E) t.val = _
      simp only [Pi.single_apply,← Subtype.val_inj]
      rfl
    change Nat.card (support (M _)) ≤ 2
    rw [he]
    exact edge j
  rcases rule with vanish | ⟨j,ne,same⟩
  · apply extend U i L old (LinearMap.proj i) 0 vanish (by simp)
    intro k
    by_cases h : k = i
    · simp [h,off]
    simpa [Ne.symm h] using two k h
  obtain ⟨v,left,right⟩ := split_column _ (two j ne.symm)
  apply extend U i L old ((LinearMap.proj i : Bits E →ₗ[ZMod 2] ZMod 2) - LinearMap.proj j) v
    (fun x hx ↦ sub_eq_zero.mpr (same x hx)) (by simp [ne.symm])
  intro k
  by_cases h : k = i
  · simpa [h,off,ne.symm] using Nat.add_le_add_right left 1
  by_cases h' : k = j
  · simpa [h',ne,sub_eq_add_neg] using Nat.add_le_add_right right 1
  simpa [Ne.symm h,Ne.symm h'] using two k h

end GroupOptimization.GeneralDeltaIP.Mosaic
