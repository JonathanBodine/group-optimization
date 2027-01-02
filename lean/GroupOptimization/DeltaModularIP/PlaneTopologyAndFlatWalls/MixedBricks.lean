import GroupOptimization.DeltaModularIP.PlaneTopologyAndFlatWalls.MixedBricksHelpers

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Module
open scoped Classical
open Function
open PlaneWall

section

open Shared.Brick (shade dx dy finish)
open Shared.Subdivision (tension paths source target Steps Nodes diff)

variable {h : ℕ}

private theorem mixedBricks_aux_cover (hh : 2 ≤ h) (l : ↥(links h)) :
    ∃ j, l ∈ mixedBricks_aux_tile j := brickIncidences_aux_cover hh l.property

variable {W E : Type} {G : PlaneWall.Graph W E} (H : Wall G) (full : H.omitted = ∅)

include full

open Shared.Brick (strands expanded)

private theorem mixedBricks_aux_transfer [Fintype E] [Fintype W] (V : BinarySpace E)
    (cycles : ∀ y : E → ZMod 2, y ≠ 0 → support y ⊆ H.edges →
      (y ∈ dual V ↔ odd G y = 0)) :
    Shared.Brick.Cycles V H.brick shade := by
  have le (j) : H.brick j ⊆ H.edges := by
    intro e he
    obtain ⟨l,hl,hp⟩ := Set.mem_iUnion₂.mp he
    exact Set.mem_iUnion₂.mpr ⟨l,hl.1,hp⟩
  have eq (y : E → ZMod 2) (hy : support y ⊆ H.edges) :
      y ∈ dual V ↔ y ∈ dual (cut G) := by
    by_cases hz : y = 0
    · simp [hz]
    rw [cycles y hz hy,dual_eq,Shared.Binary.mem_dual]
    constructor
    · rintro h _ ⟨a,rfl⟩
      rw [apexCentralSpaces_aux_odd,h,dotProduct_zero]
    intro h
    apply dotProduct_eq_zero
    intro a
    rw [dotProduct_comm,← apexCentralSpaces_aux_odd]
    exact h _ ⟨a,rfl⟩
  have hc := mixedBricks_aux_cut H full
  refine ⟨fun j ↦ (eq _ (Set.support_indicator_subset.trans (le j))).mpr (hc.sum j),hc.apart,?_⟩
  intro j z hz sub
  have hl : support z ⊆ H.edges := by
    intro i hi
    obtain ⟨k,_,hk⟩ := sub hi
    exact le k hk
  exact hc.flat j z ((eq z hl).mp hz) sub

private theorem mixedBricks_aux_small [Fintype W] [Fintype E] (k : ℕ) (S : Set E)
    (hs : Shared.Brick.Sparse H.brick S (13*k)) : H.Small k S := by
  constructor
  · obtain ⟨A,B,ha,hb,h⟩ := hs
    have le : {j | (H.brick j ∩ S).Nonempty} ⊆ A ×ˢ B := by
      rintro ⟨i,j⟩ ⟨e,he,he'⟩
      exact h i j fun hh ↦ hh he he'
    rw [sq]
    exact (Set.ncard_le_ncard le).trans ((Set.ncard_prod).le.trans (Nat.mul_le_mul ha hb))
  · have few := Shared.Brick.fewHits _ _ _ _ _ (mixedBricks_aux_subdivision H full).2 S _ hs
    let R := Shared.Brick.hit (fun l : ↥(links H.h) ↦ H.path l.val) S
    have he : {l ∈ links H.h | (H.path l ∩ S).Nonempty} = Subtype.val '' R := by
      ext l
      exact ⟨fun h ↦ ⟨⟨l,h.1⟩,h.2,rfl⟩,by rintro ⟨m,hm,rfl⟩; exact ⟨m.property,hm⟩⟩
    rw [he,sq,mul_comm 6]
    exact le_trans Set.ncard_image_le few

omit full in
private theorem mixedBricks_aux_iff (Y : Set E) :
    H.mixed Y = Shared.Brick.mixed H.brick Y := by
  ext j
  simp only [Wall.mixed,Shared.Brick.mixed,Set.mem_ofPred_eq,Set.not_subset,
    Set.mem_compl_iff,not_not,Set.Nonempty,Set.mem_inter_iff,Set.mem_sdiff]
  exact and_comm

omit full in
private theorem mixedBricks_aux_width (h : ℕ) (hh : 2 ≤ h) :
    h - 1 ≤ 32 * branchWidth (cut (elementaryWall h)) := by
  rw [mixedBricks_aux_elementary,branchWidth_eq]
  let U := tension (ZMod 2) (@mixedBricks_aux_lo h) mixedBricks_aux_hi
  let w := Shared.Binary.branchWidth U
  let p : ↥(links h) → Set ↥(links h) := fun i ↦ {i}
  have hp : Shared.Brick.Paths p mixedBricks_aux_tile 6 := by
    refine ⟨fun i ↦ ⟨i,rfl⟩,fun i j hij ↦ Set.disjoint_singleton.mpr hij,?_,?_⟩
    · intro i
      obtain ⟨j,hj⟩ := mixedBricks_aux_cover hh i
      exact ⟨j,Set.singleton_subset_iff.mpr hj⟩
    intro j
    have eq : Shared.Brick.hit p (mixedBricks_aux_tile j) = mixedBricks_aux_tile j := by
      ext i
      simp [Shared.Brick.hit,p]
    rw [eq,mixedBricks_aux_size]
  have lower : (h-1)*(h-1) ≤ Nat.card ↥(links h) := by
    have inj : Injective (fun j : Brick h ↦ mixedBricks_aux_side j 0) := by
      intro i j eq
      have he := congrArg (fun l : ↥(links h) ↦ l.val.1) eq
      change mixedBricks_aux_point i _ = mixedBricks_aux_point j _ at he
      simp only [mixedBricks_aux_point,Prod.mk.injEq] at he
      exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
    simpa only [Brick,Nat.card_prod,Nat.card_fin] using Nat.card_le_card_of_injective _ inj
  have six : 6 ≤ Nat.card ↥(links h) := by
    let j : Brick h := (⟨0,by omega⟩,⟨0,by omega⟩)
    rw [← mixedBricks_aux_size j,← Set.ncard_univ]
    exact Set.ncard_le_ncard (Set.subset_univ _)
  change h-1 ≤ 32*w
  by_contra! bad
  have large : 3 * (1 + 4*w*(4*w)*6) < Nat.card ↥(links h) := by
    by_cases hw : w = 0
    · simp only [hw,mul_zero,zero_mul,add_zero]
      omega
    have h1 : 32*w < h-1 := bad
    nlinarith [Nat.mul_self_lt_mul_self h1]
  have orient (S) (hs : Shared.Binary.cutOrder U S ≤ w) :
      Shared.Brick.Small p (1+4*w*(4*w)*6) S ∨
      Shared.Brick.Small p (1+4*w*(4*w)*6) Sᶜ := by
    have hb := Shared.Brick.bound U _ _
      (Shared.Brick.detect _ _ _ (mixedBricks_aux_cycles h)) S
    rw [Nat.card_prod,Nat.card_fin] at hb
    have few := hb.trans (Nat.mul_le_mul_left _ hs)
    have sel := Shared.Brick.majority _ _ _ (mixedBricks_aux_array h hh) S _
      few (by omega) (by omega)
    exact sel.imp (fun ha ↦ (Shared.Brick.fewHits _ _ _ _ _ hp S _ ha).trans
      (Nat.le_add_left _ _)) (fun ha ↦ (Shared.Brick.fewHits _ _ _ _ _ hp Sᶜ _ ha).trans
      (Nat.le_add_left _ _))
  exact (lt_irrefl w) (Shared.Brick.tangleWidth U w _
    (Shared.Brick.tangle U w _ p hp.live hp.separate (by omega) large orient))

end

/-- Lemma D.15 (Mixed bricks). A cut of order at most k mixes at most 13k
bricks. For h > 13k+1 one shore meets at most (13k)² bricks and 6(13k)² wall
edges, uniquely under the stated size bound. The elementary cut space and its
dual both have branch-width at least (h−1)/32. -/
theorem mixedBricks {W E : Type} [Fintype W] [Fintype E] {G : PlaneWall.Graph W E}
    (H : Wall G) (full : H.omitted = ∅) (V : BinarySpace E)
    (cycles : ∀ y : E → ZMod 2, y ≠ 0 → support y ⊆ H.edges →
      (y ∈ dual V ↔ odd G y = 0)) (Y : Set E) (k : ℕ) (order : conn V Y ≤ k) :
    (H.mixed Y).ncard ≤ 13*k ∧
    (H.h > 13*k+1 → (∃ Y' ∈ ({Y,Yᶜ} : Set (Set E)), H.Small k Y') ∧
      ((H.h-1)^2 > 2*(13*k)^2 → ∃! Y', Y' ∈ ({Y,Yᶜ} : Set (Set E)) ∧ H.Small k Y')) ∧
    H.h - 1 ≤ 32 * branchWidth (cut (elementaryWall H.h)) ∧
    H.h - 1 ≤ 32 * branchWidth (dual (cut (elementaryWall H.h))) := by
  have hb := Shared.Brick.bound V _ _
    (Shared.Brick.detect _ _ _ (mixedBricks_aux_transfer H full V cycles)) Y
  rw [Nat.card_prod,Nat.card_fin,← conn_eq,← mixedBricks_aux_iff] at hb
  have few : (H.mixed Y).ncard ≤ 13*k := by omega
  have width := mixedBricks_aux_width H.h H.order
  refine ⟨few,?_,width,?_⟩
  · intro high
    obtain ⟨arr,_⟩ := mixedBricks_aux_subdivision H full
    rw [mixedBricks_aux_iff] at few
    have sel : ∃ S ∈ ({Y,Yᶜ} : Set (Set E)), H.Small k S := by
      rcases Shared.Brick.majority _ _ _ arr Y _ few (by omega) (by omega) with h | h
      · exact ⟨Y,by simp,mixedBricks_aux_small H full k _ h⟩
      exact ⟨Yᶜ,by simp,mixedBricks_aux_small H full k _ h⟩
    refine ⟨sel,fun large ↦ ?_⟩
    obtain ⟨S,hs,hS⟩ := sel
    refine ⟨S,⟨hs,hS⟩,?_⟩
    rintro T ⟨ht,hT⟩
    by_contra hne
    have cover : (Set.univ : Set (Brick H.h)) ⊆
        {b | (H.brick b ∩ S).Nonempty} ∪ {b | (H.brick b ∩ T).Nonempty} := by
      intro j _
      obtain ⟨e,he⟩ := arr.live j
      have hit : e ∈ S ∨ e ∈ T := by
        simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hs ht
        rcases hs with rfl|rfl <;> rcases ht with rfl|rfl
        · exact (hne rfl).elim
        · exact Classical.em _
        · exact Or.symm (Classical.em _)
        · exact (hne rfl).elim
      exact hit.imp (fun h ↦ ⟨e,he,h⟩) (fun h ↦ ⟨e,he,h⟩)
    have le := (Set.ncard_le_ncard cover).trans
      ((Set.ncard_union_le _ _).trans (Nat.add_le_add hS.1 hT.1))
    rw [Set.ncard_univ,Brick,Nat.card_prod,Nat.card_fin,← sq] at le
    omega
  · rw [branchWidth_eq,dual_eq,Shared.Binary.branchWidth_dual,← branchWidth_eq]
    exact width

end GroupOptimization.DeltaModularIP
end
