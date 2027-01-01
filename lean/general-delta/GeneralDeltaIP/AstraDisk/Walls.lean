import GeneralDeltaChallenges.AstraDiskWalls
import GeneralDeltaIP.Paper3.WallVertex
import GeneralDeltaIP.BrickHeight.Results

/-! # Restricting vertex layouts and counting mixed bricks -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Module Binary Relations WallGraph Paper.S3
open scoped Classical

variable {E V : Type} [Fintype E] [Fintype V]

theorem separator_bound (a b : E → V) (S : Set E) :
    cutOrder (LinearMap.range (Clique.cuts a b)) S ≤ (separator a b S).ncard := by
  let U := LinearMap.range (Clique.cuts a b)
  let A := vertices a b S
  let D := separator a b S
  let P := LinearMap.ker (restrictCoords (ZMod 2) D)
  let L := (restrictCoords (ZMod 2) S).comp (Clique.cuts a b)
  have surj : LinearMap.range L = project U S := LinearMap.range_comp _ _
  have part : P.map L ≤ sectionSpace U S := by
    rintro _ ⟨x,hx,rfl⟩
    let y := A.indicator x
    have outside (v) (h : v ∈ vertices a b Sᶜ) : y v = 0 := by
      by_cases hv : v ∈ A
      · exact (Set.indicator_of_mem hv x).trans
          (congrFun (LinearMap.mem_ker.mp hx) ⟨v,hv,h⟩)
      exact Set.indicator_of_notMem hv x
    refine mem_sectionSpace.mpr ⟨_,⟨y,rfl⟩,?_,?_⟩
    · funext e
      change y (a e) + y (b e) = 0
      rw [outside _ (.inl ⟨_,e.property,rfl⟩),outside _ (.inr ⟨_,e.property,rfl⟩),add_zero]
    funext e
    change y (a e) + y (b e) = x (a e) + x (b e)
    exact congrArg₂ (· + ·)
      (Set.indicator_of_mem (show a e ∈ A from .inl ⟨_,e.property,rfl⟩) x)
      (Set.indicator_of_mem (show b e ∈ A from .inr ⟨_,e.property,rfl⟩) x)
  have rank := L.finrank_range_add_finrank_ker
  rw [surj] at rank
  have := finrank_map_add_finrank_inf_ker P L
  have := Submodule.finrank_mono (inf_le_right : P ⊓ LinearMap.ker L ≤ LinearMap.ker L)
  have := Submodule.finrank_mono part
  have := cutOrder_add_finrank_sectionSpace U S
  have dim := (restrictCoords (ZMod 2) D).finrank_range_add_finrank_ker
  have le := (LinearMap.range (restrictCoords (ZMod 2) D)).finrank_le
  rw [finrank_pi,Set.fintypeCard_eq_ncard] at le
  change _ + finrank (ZMod 2) P = finrank (ZMod 2) (Bits V) at dim
  change cutOrder U S ≤ D.ncard
  linarith!

theorem wallsOrBounded : WallsOrBounded := by
  refine ⟨vertexWall,?_⟩
  intro E V _ _ a b U
  constructor
  · intro w tree
    apply branchWidth_le_of_layout
    change Layout U w Set.univ
    generalize Set.univ = X at tree ⊢
    induction tree with
    | leaf h c => exact .leaf h ((separator_bound _ _ _).trans c)
    | fork sep _ _ c left right => exact .fork sep left right ((separator_bound _ _ _).trans c)
  intro small
  apply Nat.eq_zero_of_le_zero
  apply branchWidth_le_of_layout
  refine .leaf (by simpa using small) ?_
  have aux := cutOrder_le_finrank_project U (Set.univ : Set E)ᶜ
  rw [cutOrder_compl] at aux
  exact aux.trans (by simpa using (project U (Set.univ : Set E)ᶜ).finrank_le)

open GroupOptimization.GeneralDeltaIP.Wall Subdivision Brick Replication

private theorem singleton_cut {U : Space E} {w : ℕ} {S : Set E} (h : Layout U w S) :
    ∀ x ∈ S, cutOrder U {x} ≤ w := by
  induction h with
  | @leaf S small cut =>
    intro x hx
    have eq : {x} = S := Set.eq_of_subset_of_ncard_le (Set.singleton_subset_iff.mpr hx)
      (by rw [Set.ncard_singleton];exact small)
    rwa [eq]
  | fork _ _ _ _ l r =>
    intro x hx
    exact hx.elim (l x) (r x)

omit [Fintype E] in
private theorem few_bricks {r : ℕ} {b : Tile r → Set E} {S : Set E} {k : ℕ}
    (s : Brick.Sparse b S k) : (hit b S).ncard ≤ k^2 := by
  obtain ⟨A,B,ha,hb,loc⟩ := s
  have sub : hit b S ⊆ A ×ˢ B := by
    rintro ⟨i,j⟩ ⟨x,hx,hS⟩
    exact loc i j fun h ↦ h hx hS
  refine (Set.ncard_le_ncard sub).trans ?_
  rw [Set.ncard_prod,sq]
  exact Nat.mul_le_mul ha hb

theorem mixedBricks : MixedBricks := by
  intro E _ r U d f v e hr inj eq placed drawn b
  let cells := fun j ↦ Set.range (e j)
  have size (j : Tile r) : (cells j).ncard ≤ 6 := by
    unfold cells
    rw [← Set.image_univ]
    exact le_trans Set.ncard_image_le (by rw [Set.ncard_univ,Nat.card_fin])
  obtain ⟨arr,parts⟩ := expand _ _ 6 cells d f inj (meet r v e placed drawn)
    size (cover r hr v e placed drawn)
  have he := colour r v e placed drawn
  have test : Detects U b shade := by
    apply detect
    apply lift U (fun j ↦ Sigma.fst ⁻¹' cells j) shade f inj
    rw [eq]
    exact series _ _ cells shade Sigma.fst (fun i ↦ ⟨⟨i,0⟩,rfl⟩)
      (pathDual _ _ d) (hex _ _ e v shade he)
  have mixed_count (Y) : (mixed b Y).ncard ≤ 4*cutOrder U Y := by
    have h := Brick.bound U b shade test Y
    rwa [Nat.card_prod,Nat.card_fin] at h
  constructor
  · have pos : 1 ≤ branchWidth U := by
      let j : Tile r := (⟨0,by omega⟩,⟨0,by omega⟩)
      let t := fun i ↦ (⟨e j i,0⟩ : Steps d)
      have mem (i) : f (t i) ∈ b j := ⟨t i,⟨i,rfl⟩,rfl⟩
      have hm : j ∈ mixed b {f (t 0)} := by
        constructor
        · intro h
          have ht := inj (show f (t 1) = f (t 0) from h (mem 1))
          exact one_ne_zero (he.edges j (congrArg Sigma.fst ht))
        · exact fun h ↦ h (mem 0) rfl
      have nz := (Set.ncard_pos (Set.toFinite _)).mpr ⟨j,hm⟩
      have le := mixed_count {f (t 0)}
      have cut := singleton_cut ((branchWidth_le_iff U _).mp le_rfl) (f (t 0)) trivial
      omega
    have bound : r < height (branchWidth U) := by
      by_contra! h
      exact Nat.lt_irrefl _ (wallTangle U _ _ d f pos h inj eq).2
    rw [branchWidth_dual]
    unfold height at bound
    constructor <;> omega
  intro Y k le
  have bound := (mixed_count Y).trans (Nat.mul_le_mul_left 4 le)
  refine ⟨bound,?_⟩
  intro high
  constructor
  · have ok (S) (s : Brick.Sparse b S (13*k)) : Shore b (strands f) S k := by
      refine ⟨few_bricks s,?_⟩
      rw [sq,mul_comm]
      exact fewHits _ _ 6 _ _ parts S _ s
    exact (majority _ _ b arr Y (13*k) (by omega) (by omega) (by omega)).imp (ok _) (ok _)
  intro many both
  have sub : Set.univ ⊆ hit b Y ∪ hit b Yᶜ := by
    intro j _
    obtain ⟨x,hx⟩ := arr.live j
    by_cases h : x ∈ Y
    · exact .inl ⟨x,hx,h⟩
    exact .inr ⟨x,hx,h⟩
  have le := (Set.ncard_le_ncard sub).trans ((Set.ncard_union_le _ _).trans
    (Nat.add_le_add both.1.1 both.2.1))
  rw [Set.ncard_univ,Nat.card_prod,Nat.card_fin,← sq,← two_mul] at le
  exact many.not_ge le

end GroupOptimization.GeneralDeltaIP.Astra.Disk
