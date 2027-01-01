import GeneralDeltaIP.Paper3.StrandsBlocks

/-!
# Nullities of homogeneous restrictions and extraction at high corank
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

namespace Strand

open Function Rank
open scoped Classical


variable {E : Type} [Fintype E] {U : Rank E}
    {S T X Y Z C D F A B P Q H J : Set E} {x y e : E} {t q : ℕ}


theorem restore_rank (U : Rank E) (A X : Set E) :
    U.rk X = rk (center U A) X + overlap U A X := by
  have h := pin_rank U A X
  rw [Set.union_comm] at h
  have := U.add A X
  unfold overlap
  omega

variable {R L : Set (Set E)} {ε : ℕ}

def whole (R : Set (Set E)) (X : Set E) := {C ∈ R | C ⊆ X}

theorem nullity_blocks (h : Blocks U A R) (level : ∀ C ∈ R, overlap U A C = ε)
    (inc : X ⊆ ⋃₀ R) :
    nullity (center U A) X = (whole R X).ncard ∧ (ε = 0 → overlap U A X = 0) := by
  induction R, Set.toFinite R using Set.Finite.induction_on generalizing X with
  | empty =>
    have eq : X = ∅ := by simpa using inc
    simp [eq,nullity,whole,overlap]
  | @insert C R off _ ih =>
    have cm : C ∈ insert C R := Set.mem_insert _ _
    have apart : Disjoint C (⋃₀ R) := by
      apply Set.disjoint_left.mpr
      rintro e he ⟨B,hb,eb⟩
      have ne : C ≠ B := by rintro rfl; contradiction
      exact Set.disjoint_left.mp (h.apart C cm B (Set.mem_insert_of_mem _ hb) ne) he eb
    have sub : X \ C ⊆ ⋃₀ R := by
      rw [Set.sUnion_insert] at inc
      exact fun _ h ↦ (inc h.1).resolve_left h.2
    have sub' := Set.subset_insert C R
    obtain ⟨eq,zero⟩ := ih (h.subset sub') (fun _ m ↦ level _ (sub' m)) sub
    have eqw : whole R (X \ C) = whole R X := by
      ext B
      refine ⟨fun m ↦ ⟨m.1,m.2.trans Set.sdiff_subset⟩,?_⟩
      intro m
      exact ⟨m.1,fun i hi ↦ ⟨m.2 hi,fun hit ↦ Set.disjoint_left.mp apart hit ⟨B,m.1,hi⟩⟩⟩
    rw [eqw] at eq
    have skew := h.skew C cm
    rw [Set.insert_sdiff_self_of_notMem off] at skew
    have sep := Nat.eq_zero_of_le_zero ((overlap_mono (center U A)
      (Set.inter_subset_right : X ∩ C ⊆ C) sub).trans_eq skew)
    have ranks := (overlap_zero_iff _ _ _).mp sep
    have split : X ∩ C ∪ (X \ C) = X := Set.inter_union_sdiff _ _
    rw [split] at ranks
    constructor
    · have size := split_size X C
      have card := (center U A).card (X \ C)
      unfold nullity at eq ⊢
      by_cases full : C ⊆ X
      · have all : whole (insert C R) X = insert C (whole R X) := by
          ext B; simp only [whole,Set.mem_setOf_eq,Set.mem_insert_iff]; grind
        rw [all,Set.ncard_insert_of_notMem (show C ∉ whole R X from fun m ↦ off m.1)]
        rw [Set.inter_eq_self_of_subset_right full] at size ranks
        have := (h.circuit C cm).card_eq
        omega
      have some : whole (insert C R) X = whole R X := by
        ext B; simp only [whole,Set.mem_setOf_eq,Set.mem_insert_iff]; grind
      rw [some]
      have := (h.circuit C cm).minimal (X ∩ C)
        ⟨Set.inter_subset_right,fun l ↦ full (l.trans Set.inter_subset_left)⟩
      omega
    intro e0
    have ordinary := U.add (X ∩ C) (X \ C)
    rw [split] at ordinary
    have eq1 := Nat.eq_zero_of_le_zero ((overlap_mono U (Set.Subset.refl A)
      (Set.inter_subset_right : X ∩ C ⊆ C)).trans_eq ((level C cm).trans e0))
    have r1 := restore_rank U A (X ∩ C)
    have r2 := restore_rank U A (X \ C)
    have := restore_rank U A X
    have := zero e0
    omega

theorem blocks_homogeneous (h : Blocks U A R) (le : ε ≤ 1)
    (level : ∀ C ∈ R, overlap U A C = ε) : Homogeneous U.rk R := by
  refine ⟨h.nonempty,h.apart,ε,le,?_⟩
  intro X inc
  obtain ⟨eq,zero⟩ := nullity_blocks h level inc
  have ord := restore_rank U A X
  have up := (overlap_mono U Set.Subset.rfl inc).trans h.price
  change X.ncard - rk U X = (whole R X).ncard - ε
  unfold nullity at eq
  by_cases pos : ε = 0
  · have := zero pos
    omega
  by_cases non : (whole R X).ncard = 0
  · omega
  obtain ⟨C,hc⟩ := (Set.ncard_pos (Set.toFinite _)).mp (Nat.pos_of_ne_zero non)
  have lo := overlap_mono U (Set.Subset.refl A) hc.2
  rw [level C hc.1] at lo
  omega

theorem extract_inside {n q d : ℕ} (hn : 1 ≤ n) (hd : 3 ≤ d) :
    ∃ h : ℕ, ∀ {E : Type} [Fintype E] (U : Rank E) (G : Set E),
      ClassOn n q U G → h ≤ nullity U G →
      ∃ R : Set (Set E), R.ncard = d ∧ ⋃₀ R ⊆ G ∧ Homogeneous U.rk R := by
  let m := 2*d - 1
  have pos : 1 ≤ m := by unfold m; omega
  obtain ⟨r,ordered⟩ := orderedCircuits (q := q) (1 + (m-1)*m) hn
  refine ⟨r+1,?_⟩
  intro E _ U G h big
  obtain ⟨e,he⟩ := (Set.ncard_pos G.toFinite).mp
    (show 0 < G.ncard by unfold nullity at big; omega)
  obtain ⟨C,list,inside⟩ := ordered U G e h he (by omega)
  obtain ⟨A,P,size,sub,bl⟩ := extractBlocks pos list inside
  obtain ⟨R,inc,eq,blocks,ε,le,same⟩ :=
    levelBlocks U A P d bl (by unfold m at size; omega)
  exact ⟨R,eq,(Set.sUnion_mono inc).trans sub,blocks_homogeneous blocks le same⟩

theorem extraction {n q : ℕ} (hn : 1 ≤ n) : Extraction n q := by
  intro d hd
  obtain ⟨r,full⟩ := extract_inside (q := q) hn hd
  refine ⟨r,?_⟩
  intro E _ U h big
  rw [← Nat.card_eq_fintype_card,← Set.ncard_univ] at big
  obtain ⟨R,sz,_,hom⟩ := full U Set.univ h big
  exact ⟨R,sz,hom⟩

end Strand

end GroupOptimization.GeneralDeltaIP.Paper.S3
