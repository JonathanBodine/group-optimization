import GeneralDeltaIP.AstraRegular.GridLast

/-! # Repeated weighted patterns on a common palette -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Regular.FiniteGrid

open Binary Function Module
open Grid (Edge Vertex)
open scoped Classical

open Finset Matrix
open Grid (FullyLinked)

variable {𝕜 : Type} [Field 𝕜] [Fintype 𝕜]

section

variable {E : Type} {t : ℕ}

def nonzero (H : E → RowType 𝕜 t → 𝕜) (e : E) := {a | H e a ≠ 0}

def pattern (H : E → RowType 𝕜 t → 𝕜) (Z : Set (RowType 𝕜 t)) (C : Set E) :=
  (fun e ↦ nonzero H e ∩ Z) '' C

def ConnectedEdges {T : Type} (F : Set (Set T)) : Prop :=
  ∀ A ⊂ ⋃₀ F, A.Nonempty → ∃ D ∈ F, (D ∩ A).Nonempty ∧ (D \ A).Nonempty

structure Repeated [Fintype E] (U : Space 𝕜 E) (X Y : Set E) (P Q : Set (Set E)) (t : ℕ)
    (f : E → ℕ) (w : E → Bits 𝕜 E) (z : E → RowType 𝕜 t) (H : E → RowType 𝕜 t → 𝕜)
    (W : Set E) (Z : Set (RowType 𝕜 t)) (σ : Set E → ℕ) (F : Set (Set (RowType 𝕜 t))) : Prop where
  table : RowTable U X Y P t f w z H
  win : Window P Q (ordinary X Y P) W f z Z σ
  one : ∀ C ∈ Q, MinimalSum w W C
  same : ∀ C ∈ Q, pattern H Z C = F
  sums : FullSums w W Q
  connected : ConnectedEdges F
  mirror : ∀ C ∈ Q, ∀ D ∈ Q, H '' C = H '' D

def PatternConnection (𝕜 : Type) [Field 𝕜] [Fintype 𝕜] : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (X Y : Set E) (P : Set (Set E)) (t : ℕ)
    (f : E → ℕ) (w : E → Bits 𝕜 E) (z : E → RowType 𝕜 t) (H : E → RowType 𝕜 t → 𝕜)
    (W C : Set E),
    RowTable U X Y P t f w z H → W ⊆ ordinary X Y P → C ∈ P →
      MinimalSum w W C → ConnectedEdges (pattern H (z '' W) C)

def GetRepeat (𝕜 : Type) [Field 𝕜] [Fintype 𝕜] : Prop :=
  ∀ t l : ℕ, 1 ≤ l → ∃ k : ℕ,
    ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (X Y : Set E) (P : Set (Set E)) (f : E → ℕ),
    BasisOrder U X Y P t f → k ≤ P.ncard →
    ∃ Q w z H W Z σ F, Q.ncard = l ∧ Repeated U X Y P Q t f w z H W Z σ F

def FewTypes (𝕜 : Type) [Field 𝕜] [Fintype 𝕜] : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (X Y : Set E) (P Q : Set (Set E)) (t : ℕ)
    (f : E → ℕ) (w : E → Bits 𝕜 E) (z : E → RowType 𝕜 t) (H : E → RowType 𝕜 t → 𝕜)
    (W : Set E) (Z : Set (RowType 𝕜 t)) (σ : Set E → ℕ) (F : Set (Set (RowType 𝕜 t))),
    Repeated U X Y P Q t f w z H W Z σ F →
      Connects (center U (⋃₀ Q)) X Y (t - (⋃₀ F).ncard - 1)

end

section

theorem badLimit : BadLimit 𝕜 := badLimit_of_laws responseLaws

theorem patternConnection : PatternConnection 𝕜 := by
  intro E _ U X Y P t f w z H W C tab rows c minimal A ss ne
  by_contra no
  let L := {e | ((nonzero H e ∩ z '' W) ∩ A).Nonempty}
  have contained (e : E) (he : e ∈ C) (hit : e ∈ L) : nonzero H e ∩ z '' W ⊆ A := by
    intro a ha
    by_contra out
    exact no ⟨_,⟨e,he,rfl⟩,hit,a,ha,out⟩
  obtain ⟨a,ha⟩ := ne
  obtain ⟨_,⟨e,he,rfl⟩,inc⟩ := ss.1 ha
  have part : (C ∩ L).Nonempty := ⟨e,he,a,inc,ha⟩
  have strict : C ∩ L ⊂ C := by
    refine ⟨Set.inter_subset_left,fun sub ↦ ss.2 ?_⟩
    rintro b ⟨_,⟨i,hi,rfl⟩,mem⟩
    exact contained i hi (sub hi).2 mem
  obtain ⟨v,nz,tot⟩ := minimal.1
  refine minimal.2 _ strict part ⟨v,fun i hi ↦ nz i hi.1,?_⟩
  intro r hr
  have typ : z r ∈ z '' W := ⟨r,hr,rfl⟩
  have read (i : E) (hi : i ∈ C) (miss : z r ∉ nonzero H i) : w r i = 0 := by
    rw [tab.bit r (rows hr) i (Set.subset_sUnion_of_mem c hi)]
    have z0 : H i (z r) = 0 := not_ne_iff.mp miss
    simp [z0]
  by_cases hit : z r ∈ A
  · refine (Last.restrict _ ?_).trans (tot r hr)
    intro i hi
    rw [Pi.mul_apply,read i hi.1 (fun mem ↦ hi.2 ⟨z r,⟨mem,typ⟩,hit⟩),zero_mul]
  apply Last.vanish
  intro i hi
  rw [Pi.mul_apply,read i hi.1 (fun mem ↦ hit (contained i hi.1 hi.2 ⟨mem,typ⟩)),zero_mul]

end

section

private theorem common_pattern {I T : Type} [Fintype I] [Fintype T] [Nonempty T]
    (color : I → T) (S : Set I) (l : ℕ) (many : Fintype.card T * l ≤ S.ncard) :
    ∃ Q ⊆ S, ∃ F, Q.ncard = l ∧ ∀ x ∈ Q, color x = F := by
  have enough : (univ : Finset T).card * l ≤ S.toFinset.card := by
    rw [card_univ,Set.toFinset_card,← Nat.card_eq_fintype_card (α := ↥S),Nat.card_coe_set_eq]
    exact many
  obtain ⟨F,_,le⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to (f := color)
    (fun i _ ↦ mem_univ (color i)) univ_nonempty enough
  obtain ⟨Q,sub,num⟩ := exists_subset_card_eq le
  exact ⟨Q,fun _ h ↦ Set.mem_toFinset.mp (mem_filter.mp (sub h)).1,F,
    by rw [Set.ncard_coe_finset,num],fun _ h ↦ (mem_filter.mp (sub h)).2⟩

theorem getRepeat : GetRepeat 𝕜 := by
  intro t l hl
  let d := Fintype.card (Set (RowType 𝕜 t → 𝕜))
  obtain ⟨k,pick⟩ := chooseWindow (𝕜 := 𝕜) t (sumBudget 𝕜 t + d*l + 1) (by omega)
  refine ⟨k,?_⟩
  intro E _ U X Y P f order many
  obtain ⟨w,z,H,tab⟩ := readRows U X Y P t f order
  obtain ⟨T,W,Z,σ,size,win⟩ := pick U X Y P f z order many
  let bad := {C | ¬ MinimalSum w W C}
  have limit : (T ∩ bad).ncard ≤ sumBudget 𝕜 t :=
    badLimit U X Y P T t f w z H W Z σ tab win
  have count := Set.ncard_inter_add_ncard_sdiff_eq_ncard T bad
  obtain ⟨Q,sub,F,num,same⟩ := common_pattern (fun C ↦ H '' C) (T \ bad) l
    (show d*l ≤ (T \ bad).ncard by omega)
  have select := win.subset (sub.trans Set.sdiff_subset)
  have minimal (C : Set E) (c : C ∈ Q) : MinimalSum w W C := not_not.mp (sub c).2
  obtain ⟨C,c⟩ := (Set.ncard_pos Q.toFinite).mp (by omega)
  have mirror : ∀ D ∈ Q, ∀ B ∈ Q, H '' D = H '' B :=
    fun D d B b ↦ (same D d).trans (same B b).symm
  have pat (D : Set E) (d : D ∈ Q) : pattern H Z D = pattern H Z C := by
    let g (x : RowType 𝕜 t → 𝕜) := {a | x a ≠ 0} ∩ Z
    change (g ∘ H) '' D = (g ∘ H) '' C
    rw [Set.image_comp,Set.image_comp,mirror D d C c]
  refine ⟨Q,w,z,H,W,Z,σ,pattern H Z C,num,tab,select,minimal,pat,
    lastStrand U X Y P Q t f w z H W Z σ tab select minimal,?_,mirror⟩
  rw [← win.types]
  exact patternConnection U X Y P t f w z H W C tab win.rows (select.sub c) (minimal C c)

end

end GroupOptimization.GeneralDeltaIP.Astra.Regular.FiniteGrid
