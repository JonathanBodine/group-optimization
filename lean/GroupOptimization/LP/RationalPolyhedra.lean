import GroupOptimization.Statements.Polyhedra
import Mathlib.Analysis.Convex.Combination

namespace GroupOptimization.Polyhedra

open Matrix
open scoped BigOperators Matrix Pointwise

section Conic

variable {K E I : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommGroup E] [Module K E]

end Conic

section Polyhedra

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {m n : ℕ} {A : Mat K m n} {b : Vec K m} {x y d : Vec K n}

def tight (A : Mat K m n) (b : Vec K m) (x : Vec K n) : Finset (Fin m) :=
  Finset.univ.filter (fun i ↦ (A *ᵥ x) i = b i)

@[simp] theorem mem_tight {i : Fin m} : i ∈ tight A b x ↔ (A *ᵥ x) i = b i := by
  simp [tight]

def tangent (A : Mat K m n) (s : Finset (Fin m)) : Submodule K (Vec K n) :=
  LinearMap.ker (A.submatrix ((↑) : s → Fin m) id).mulVecLin

theorem mem_tangent {s : Finset (Fin m)} :
    d ∈ tangent A s ↔ ∀ i ∈ s, (A *ᵥ d) i = 0 :=
  ⟨fun h i hi ↦ congrFun (show (A.submatrix ((↑) : s → Fin m) id) *ᵥ d = 0 from h) ⟨i, hi⟩,
    fun h ↦ funext fun i ↦ h i i.2⟩

theorem lineality_le_tangent (A : Mat K m n) (s : Finset (Fin m)) :
    lineality A ≤ tangent A s :=
  fun d hd ↦ mem_tangent.mpr fun i _ ↦ congrFun (show A *ᵥ d = 0 from hd) i

private theorem activity_step (A : Mat K m n) (x d : Vec K n) (t : K) (i : Fin m) :
    (A *ᵥ (x + t • d)) i = (A *ᵥ x) i + t * (A *ᵥ d) i := by
  rw [mulVec_add, mulVec_smul]
  rfl

theorem tight_step (hd : d ∈ tangent A (tight A b x)) (t : K) :
    tight A b x ⊆ tight A b (x + t • d) := by
  intro i hi
  simp [activity_step, mem_tangent.mp hd i hi, mem_tight.mp hi]

/-- The first constraint reached along a direction preserving the tight equations. -/
private theorem first_hit (hx : x ∈ feasible A b) (hd : d ∈ tangent A (tight A b x))
    (hpos : ∃ j, 0 < (A *ᵥ d) j) :
    ∃ (t : K) (i : Fin m), 0 < t ∧ 0 < (A *ᵥ d) i ∧
      x + t • d ∈ feasible A b ∧ i ∈ tight A b (x + t • d) ∧ i ∉ tight A b x := by
  classical
  let p := Finset.univ.filter (fun j ↦ 0 < (A *ᵥ d) j)
  obtain ⟨j, hj⟩ := hpos
  have hp : p.Nonempty := ⟨j, by simp [p, hj]⟩
  obtain ⟨i, hi, hmin⟩ := p.exists_min_image (fun j ↦ (b j - (A *ᵥ x) j) / (A *ᵥ d) j) hp
  have hi' : 0 < (A *ᵥ d) i := (Finset.mem_filter.mp hi).2
  have hni : i ∉ tight A b x := fun h ↦ hi'.ne' (mem_tangent.mp hd i h)
  have hsl := lt_of_le_of_ne (hx i) (mt mem_tight.mpr hni)
  let t := (b i - (A *ᵥ x) i) / (A *ᵥ d) i
  have ht : 0 < t := div_pos (sub_pos.mpr hsl) hi'
  refine ⟨t, i, ht, hi', ?_, ?_, hni⟩
  · intro j
    rw [activity_step]
    by_cases hj : 0 < (A *ᵥ d) j
    · have h := (le_div_iff₀ hj).mp (hmin j (by simp [p, hj]))
      change t * (A *ᵥ d) j ≤ _ at h
      linarith
    · exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos ht.le (le_of_not_gt hj))).trans (hx j)
  · rw [mem_tight, activity_step, div_mul_cancel₀ _ hi'.ne']
    abel

private theorem recession_step (hx : x ∈ feasible A b) (hd : d ∈ feasible A 0)
    {t : K} (ht : 0 ≤ t) : x + t • d ∈ feasible A b := by
  intro i
  rw [activity_step]
  exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos ht (hd i))).trans (hx i)

private theorem some_step (hx : x ∈ feasible A b) (hd : d ∈ tangent A (tight A b x)) :
    ∃ t : K, 0 < t ∧ x + t • d ∈ feasible A b := by
  by_cases h : ∃ j, 0 < (A *ᵥ d) j
  · obtain ⟨t, _, ht, _, hy, _, _⟩ := first_hit hx hd h
    exact ⟨t, ht, hy⟩
  · exact ⟨1, one_pos, recession_step hx (fun i ↦ le_of_not_gt (fun hi ↦ h ⟨i, hi⟩)) zero_le_one⟩

theorem feasible_convex (A : Mat K m n) (b : Vec K m) : Convex K (feasible A b) := by
  intro x hx y hy a c ha hc hsum i
  rw [mulVec_add, mulVec_smul, mulVec_smul]
  change a * _ + c * _ ≤ _
  calc
    _ ≤ a * b i + c * b i := add_le_add (mul_le_mul_of_nonneg_left (hx i) ha)
      (mul_le_mul_of_nonneg_left (hy i) hc)
    _ = _ := by rw [← add_mul, hsum, one_mul]

def sectionFace (A : Mat K m n) (b : Vec K m) (s : Finset (Fin m)) :=
  feasible A b ∩ equations A b s

theorem section_face {s : Finset (Fin m)} (hne : (sectionFace A b s).Nonempty) :
    Face (feasible A b) (sectionFace A b s) := by
  refine ⟨hne, ?_, Set.inter_subset_left, ?_⟩
  · intro x hx y hy a c ha hc hsum
    refine ⟨feasible_convex A b hx.1 hy.1 ha hc hsum, ?_⟩
    intro i hi
    rw [mulVec_add, mulVec_smul, mulVec_smul]
    change a * _ + c * _ = _
    rw [hx.2 i hi, hy.2 i hi, ← add_mul, hsum, one_mul]
  · rintro x hx y hy z hz ⟨a, c, ha, hc, hsum, rfl⟩
    refine ⟨hx, fun i hi ↦ ?_⟩
    have h := hz.2 i hi
    rw [mulVec_add, mulVec_smul, mulVec_smul] at h
    change a * _ + c * _ = _ at h
    by_contra hne
    have hlt := add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left ((hx i).lt_of_ne hne) ha)
      (mul_le_mul_of_nonneg_left (hy i) hc.le)
    rw [← add_mul, hsum, one_mul, h] at hlt
    exact hlt.false

private theorem self_section (hx : x ∈ feasible A b) : x ∈ sectionFace A b (tight A b x) :=
  ⟨hx, fun _ hi ↦ mem_tight.mp hi⟩

private theorem sub_tangent_iff {s : Finset (Fin m)} (hx : x ∈ equations A b s) :
    y - x ∈ tangent A s ↔ y ∈ equations A b s := by
  simp only [mem_tangent, mulVec_sub, Pi.sub_apply, sub_eq_zero, equations, Set.mem_ofPred_eq]
  exact forall₂_congr fun i hi ↦ by rw [hx i hi]

/-- The tight rows at a point cut out the smallest face containing that point. -/
theorem section_subset_face {F : Set (Vec K n)} (hF : Face (feasible A b) F) (hxF : x ∈ F) :
    sectionFace A b (tight A b x) ⊆ F := by
  intro y hy
  have hx := hF.2.2.subset hxF
  have hd := (sub_tangent_iff (self_section hx).2).mpr hy.2
  obtain ⟨t, ht, hz⟩ := some_step hx ((tangent A _).neg_mem hd)
  refine hF.2.2.left_mem_of_mem_openSegment hy.1 hz hxF ?_
  have h : 0 < 1 + t := by linarith
  refine ⟨t / (1 + t), 1 / (1 + t), div_pos ht h, div_pos one_pos h, ?_, ?_⟩
  · field_simp; ring
  · ext j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.neg_apply, Pi.sub_apply]
    field_simp
    ring

theorem face_eq_section {F : Set (Vec K n)} (hF : Face (feasible A b) F) :
    ∃ x ∈ F, F = sectionFace A b (tight A b x) := by
  classical
  have h : ∃ k : ℕ, ∃ x ∈ F, (tight A b x).card = k :=
    ⟨_, _, hF.1.some_mem, rfl⟩
  obtain ⟨x, hxF, hmin⟩ := Nat.find_spec h
  refine ⟨x, hxF, Set.Subset.antisymm ?_ (section_subset_face hF hxF)⟩
  intro y hyF
  let z := (1 / 2 : K) • x + (1 / 2 : K) • y
  have hzF : z ∈ F := hF.2.1 hxF hyF (by norm_num) (by norm_num) (by norm_num)
  have hz := self_section (hF.2.2.subset hzF)
  have hs := (section_face ⟨z, hz⟩).2.2
  have hseg : z ∈ openSegment K x y := ⟨_, _, by norm_num, by norm_num, by norm_num, rfl⟩
  have h1 := hs.left_mem_of_mem_openSegment (hF.2.2.subset hxF) (hF.2.2.subset hyF) hz hseg
  have h2 := hs.right_mem_of_mem_openSegment (hF.2.2.subset hxF) (hF.2.2.subset hyF) hz hseg
  have hzx : tight A b z = tight A b x := Finset.eq_of_subset_of_card_le
    (fun i hi ↦ mem_tight.mpr (h1.2 i hi))
    (hmin ▸ Nat.find_min' h (show ∃ w ∈ F, (tight A b w).card = _ from ⟨z, hzF, rfl⟩))
  rwa [← hzx]

theorem finite_faces (A : Mat K m n) (b : Vec K m) :
    {F | Face (feasible A b) F}.Finite := by
  apply (Set.finite_range (sectionFace A b)).subset
  intro F hF
  obtain ⟨x, _, he⟩ := face_eq_section hF
  exact ⟨_, he.symm⟩

theorem direction_section (hx : x ∈ feasible A b) :
    (affineSpan K (sectionFace A b (tight A b x))).direction = tangent A (tight A b x) := by
  rw [direction_affineSpan, vectorSpan_eq_span_vsub_set_right K (self_section hx)]
  refine le_antisymm (Submodule.span_le.mpr ?_) ?_
  · rintro _ ⟨y, hy, rfl⟩
    exact (sub_tangent_iff (self_section hx).2).mpr hy.2
  · intro d hd
    obtain ⟨t, ht, hy⟩ := some_step hx hd
    apply (Submodule.smul_mem_iff _ ht.ne').mp
    apply Submodule.subset_span
    exact ⟨x + t • d, ⟨hy, fun i hi ↦ mem_tight.mp (tight_step hd t hi)⟩, by simp [vsub_eq_sub]⟩

private theorem increasing_direction {s : Finset (Fin m)} (hn : tangent A s ≠ lineality A) :
    ∃ d ∈ tangent A s, ∃ i, 0 < (A *ᵥ d) i := by
  have h : ¬ tangent A s ≤ lineality A := fun h ↦ hn (le_antisymm h (lineality_le_tangent _ _))
  obtain ⟨d, hd, hn⟩ := Set.not_subset.mp h
  change A *ᵥ d ≠ 0 at hn
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hn
  rcases lt_or_gt_of_ne hi with hi | hi
  · exact ⟨-d, (tangent A s).neg_mem hd, i, by simpa [mulVec_neg]⟩
  · exact ⟨d, hd, i, hi⟩

private theorem extend_tight (hx : x ∈ feasible A b) (hn : tangent A (tight A b x) ≠ lineality A) :
    ∃ y ∈ feasible A b, tight A b x ⊂ tight A b y := by
  obtain ⟨d, hd, hp⟩ := increasing_direction hn
  obtain ⟨t, i, _, _, hy, hi, hni⟩ := first_hit hx hd hp
  exact ⟨_, hy, Finset.ssubset_iff_subset_ne.mpr ⟨tight_step hd t, fun he ↦ hni (he ▸ hi)⟩⟩

theorem exists_terminal_point (hne : (feasible A b).Nonempty) :
    ∃ x ∈ feasible A b, tangent A (tight A b x) = lineality A := by
  classical
  let P := feasible A b
  let q (j : ℕ) := ∃ x ∈ P, m - (tight A b x).card = j
  have hp : ∃ j, q j := ⟨_, _, hne.some_mem, rfl⟩
  obtain ⟨x, hx, hk⟩ := Nat.find_spec hp
  refine ⟨x, hx, by_contra fun hn ↦ ?_⟩
  obtain ⟨y, hy, hlt⟩ := extend_tight hx hn
  have hcard := Finset.card_lt_card hlt
  have hle : (tight A b y).card ≤ m := by simpa using (tight A b y).card_le_univ
  have hj := Nat.find_min' hp (show q (m - (tight A b y).card) from ⟨y, hy, rfl⟩)
  omega

theorem minimalFace_iff_equations (F : Set (Vec K n)) :
    MinimalFace (feasible A b) F ↔ F.Nonempty ∧ F ⊆ feasible A b ∧ ∃ s, F = equations A b s := by
  constructor
  · intro h
    obtain ⟨x, hxF, he⟩ := face_eq_section h.1
    have hx := h.1.2.2.subset hxF
    have htan : tangent A (tight A b x) = lineality A := by
      by_contra hn
      obtain ⟨y, hy, hlt⟩ := extend_tight hx hn
      have hle := Finset.ssubset_iff_subset_ne.mp hlt
      have hsub : sectionFace A b (tight A b y) ⊆ F := by
        rw [he]
        exact fun z hz ↦ ⟨hz.1, fun i hi ↦ hz.2 i (hle.1 hi)⟩
      have heq := h.2 _ (section_face ⟨_, self_section hy⟩) hsub
      have hxy : x ∈ sectionFace A b (tight A b y) := heq ▸ hxF
      exact hle.2 (Finset.Subset.antisymm hle.1 (fun i hi ↦ mem_tight.mpr (hxy.2 i hi)))
    refine ⟨h.1.1, h.1.2.2.subset, tight A b x, ?_⟩
    rw [he]
    apply Set.Subset.antisymm Set.inter_subset_right
    intro y hy
    have hd := (sub_tangent_iff (self_section hx).2).mpr hy
    rw [htan] at hd
    change A *ᵥ (y - x) = 0 at hd
    rw [mulVec_sub, sub_eq_zero] at hd
    exact ⟨show A *ᵥ y ≤ b from hd ▸ hx, hy⟩
  · rintro ⟨hne, hsub, s, rfl⟩
    have heq : sectionFace A b s = equations A b s := Set.inter_eq_self_of_subset_right hsub
    refine ⟨heq ▸ section_face (heq ▸ hne), ?_⟩
    intro G hG hGF
    apply Set.Subset.antisymm hGF
    intro y hy
    obtain ⟨x, hxG⟩ := hG.1
    have hx := hGF hxG
    have hz : x + (x - y) ∈ equations A b s := by
      intro i hi
      simp [mulVec_add, mulVec_sub, hx i hi, hy i hi]
    apply hG.2.2.left_mem_of_mem_openSegment (hsub hy) (hsub hz) hxG
    refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    ext j
    simp [Pi.smul_apply]
    ring

theorem extreme_iff_tangent :
    x ∈ (feasible A b).extremePoints K ↔ x ∈ feasible A b ∧ tangent A (tight A b x) = ⊥ := by
  constructor
  · intro hx
    have hs : Face (feasible A b) {x} :=
      ⟨Set.singleton_nonempty _, convex_singleton _, isExtreme_singleton.mpr hx⟩
    have hsub := section_subset_face hs (Set.mem_singleton x)
    have heq := Set.Subset.antisymm hsub (Set.singleton_subset_iff.mpr (self_section hx.1))
    refine ⟨hx.1, ?_⟩
    rw [← direction_section hx.1, heq, direction_affineSpan]
    simp
  · rintro ⟨hx, ht⟩
    have heq : sectionFace A b (tight A b x) = {x} := by
      refine Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr (self_section hx))
      intro y hy
      have hd := (sub_tangent_iff (self_section hx).2).mpr hy.2
      rwa [ht, Submodule.mem_bot, sub_eq_zero] at hd
    exact isExtreme_singleton.mp (heq ▸ (section_face ⟨_, self_section hx⟩).2.2)

private theorem rank_null (s : Finset (Fin m)) :
    Module.finrank K (Submodule.span K (A '' (s : Set (Fin m)))) +
      Module.finrank K (tangent A s) = n := by
  let H := A.submatrix ((↑) : s → Fin m) id
  have hr : Set.range H.row = A '' (s : Set (Fin m)) := by
    ext z
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨i.1, i.2, hi⟩, fun ⟨i, hi, he⟩ ↦ ⟨⟨i, hi⟩, he⟩⟩
  rw [← hr, ← H.rank_eq_finrank_span_row]
  exact H.mulVecLin.finrank_range_add_finrank_ker.trans (Module.finrank_fin_fun K)

private theorem row_basis (A : Mat K m n) (s : Finset (Fin m)) :
    ∃ t ⊆ s, LinearIndepOn K A (t : Set (Fin m)) ∧ tangent A t = tangent A s ∧
      t.card + Module.finrank K (tangent A s) = n := by
  classical
  obtain ⟨T, hTs, _, hspan, hli⟩ := exists_linearIndepOn_extension
    (linearIndepOn_empty K A) (Set.empty_subset (s : Set (Fin m)))
  let t := T.toFinset
  have ht : (t : Set (Fin m)) = T := Set.coe_toFinset T
  have heq := le_antisymm (Submodule.span_mono (R := K) (Set.image_mono hTs))
    (Submodule.span_le.mpr hspan)
  have h1 := rank_null (A := A) t
  have h2 := rank_null (A := A) s
  rw [ht, heq] at h1
  have htan : tangent A s = tangent A t := Submodule.eq_of_le_of_finrank_eq
    (fun _ hd ↦ mem_tangent.mpr (fun i hi ↦ mem_tangent.mp hd i (hTs (ht ▸ hi)))) (by omega)
  have hli' : LinearIndepOn K A (t : Set (Fin m)) := ht ▸ hli
  refine ⟨t, fun i hi ↦ hTs (ht ▸ hi), hli', htan.symm, ?_⟩
  let H := A.submatrix ((↑) : t → Fin m) id
  have hrow : LinearIndependent K H.row := hli'
  have hr := hrow.rank_matrix
  have hdim : H.rank + Module.finrank K (tangent A t) = n := by
    exact H.mulVecLin.finrank_range_add_finrank_ker.trans (Module.finrank_fin_fun K)
  rw [htan]
  simpa only [hr, Fintype.card_coe] using hdim

theorem facesAndVertices (A : Mat K m n) (b : Vec K m) : FacesAndVertices A b := by
  refine ⟨minimalFace_iff_equations, ?_, ?_⟩
  · intro hP hL
    obtain ⟨x, hx, he⟩ := exists_terminal_point hP
    exact ⟨x, extreme_iff_tangent.mpr ⟨hx, he.trans hL⟩⟩
  · intro x
    rw [extreme_iff_tangent]
    apply and_congr_right
    intro hx
    constructor
    · intro h0
      obtain ⟨s, hs, hli, _, hcard⟩ := row_basis A (tight A b x)
      rw [h0] at hcard
      have hc : s.card = n := by simpa using hcard
      let e := (s.equivFinOfCardEq hc).symm
      let f : Fin n ↪ Fin m := ⟨fun i ↦ (e i).val, Subtype.val_injective.comp e.injective⟩
      have hrow : LinearIndependent K (A.submatrix f id).row := hli.comp e e.injective
      exact ⟨f, ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_row_iff_isUnit.mp hrow)).ne_zero,
        fun j ↦ mem_tight.mp (hs (e j).property)⟩
    · rintro ⟨f, hf, ht⟩
      apply bot_unique
      intro d hd
      apply (A.submatrix f id).mulVec_injective_of_det_ne_zero hf
      rw [mulVec_zero]
      exact funext fun i ↦ mem_tangent.mp hd (f i) (mem_tight.mpr (ht i))

private theorem tight_induction {Q : Vec K n → Prop}
    (step : ∀ x ∈ feasible A b, (∀ y ∈ feasible A b, tight A b x ⊂ tight A b y → Q y) → Q x) :
    ∀ x ∈ feasible A b, Q x := by
  intro x hx
  generalize h : m - (tight A b x).card = k
  induction k using Nat.strong_induction_on generalizing x with
  | ind k ih =>
    apply step x hx
    intro y hy hxy
    have hlt := Finset.card_lt_card hxy
    have hle : (tight A b y).card ≤ m := by simpa using (tight A b y).card_le_univ
    exact ih _ (by omega) _ hy rfl

private theorem step_larger (hx : x ∈ feasible A b) (hd : d ∈ tangent A (tight A b x))
    (hp : ∃ j, 0 < (A *ᵥ d) j) :
    ∃ t : K, 0 < t ∧ x + t • d ∈ feasible A b ∧ tight A b x ⊂ tight A b (x + t • d) := by
  obtain ⟨t, i, ht, _, hy, hi, hni⟩ := first_hit hx hd hp
  exact ⟨t, ht, hy, Finset.ssubset_iff_subset_ne.mpr ⟨tight_step hd t, fun he ↦ hni (he ▸ hi)⟩⟩

private theorem between_steps {W : Set (Vec K n)} (hW : Convex K W) {u t : K}
    (hu : 0 < u) (ht : 0 < t) (hp : x + t • d ∈ W) (hn : x + u • (-d) ∈ W) : x ∈ W := by
  have h : 0 < t + u := add_pos ht hu
  have hsum : u / (t + u) + t / (t + u) = 1 := by field_simp; ring
  have hm := hW hp hn (div_nonneg hu.le h.le) (div_nonneg ht.le h.le) hsum
  convert hm using 1
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.neg_apply]
  field_simp
  ring

private theorem recession_smul (hd : d ∈ feasible A 0) {t : K} (ht : 0 ≤ t) :
    t • d ∈ feasible A 0 := by
  intro i
  rw [mulVec_smul]
  exact mul_nonpos_of_nonneg_of_nonpos ht (hd i)

/-- A convex set stable under recession contains the whole polyhedron as soon as it
contains the points whose tight equations have only lineality directions. -/
theorem feasible_induction {W : Set (Vec K n)} (hW : Convex K W)
    (hterm : ∀ x ∈ feasible A b, tangent A (tight A b x) = lineality A → x ∈ W)
    (hrec : ∀ z ∈ W, ∀ d ∈ feasible A 0, z + d ∈ W) : feasible A b ⊆ W := by
  apply tight_induction
  intro x hx ih
  by_cases hm : tangent A (tight A b x) = lineality A
  · exact hterm x hx hm
  obtain ⟨d, hd, hpos⟩ := increasing_direction hm
  obtain ⟨t, ht, hy, hxy⟩ := step_larger hx hd hpos
  have hp := ih _ hy hxy
  by_cases hn : ∃ j, 0 < (A *ᵥ (-d)) j
  · obtain ⟨u, hu, hz, hxz⟩ := step_larger hx ((tangent A _).neg_mem hd) hn
    exact between_steps hW hu ht hp (ih _ hz hxz)
  · have hrec' : -d ∈ feasible A 0 := fun i ↦ le_of_not_gt (fun h ↦ hn ⟨i, h⟩)
    simpa using hrec _ hp _ (recession_smul hrec' ht.le)

private theorem lineality_mem_cone {d : Vec K n} (h : d ∈ lineality A) : d ∈ feasible A 0 :=
  (show A *ᵥ d = 0 from h).le

private theorem bounded_recession (hx : x ∈ feasible A b)
    (hb : ∃ M : K, ∀ y ∈ feasible A b, ∀ i, |y i| ≤ M) {d : Vec K n}
    (hd : d ∈ feasible A 0) : d = 0 := by
  obtain ⟨M, hM⟩ := hb
  ext i
  by_contra hn
  change d i ≠ 0 at hn
  let t := (M + |x i| + 1) / |d i|
  have hM0 := (abs_nonneg _).trans (hM x hx i)
  have ht : 0 ≤ t := div_nonneg (by positivity) (abs_nonneg _)
  have hsum := hM _ (recession_step hx hd ht) i
  change |x i + t * d i| ≤ M at hsum
  have hprod : |t * d i| = M + |x i| + 1 := by
    rw [abs_mul, abs_of_nonneg ht, div_mul_cancel₀ _ (abs_ne_zero.mpr hn)]
  have hle := abs_sub_le (x i + t * d i) 0 (x i)
  rw [add_sub_cancel_left, hprod, sub_zero, zero_sub, abs_neg] at hle
  linarith

theorem bounded_hull (A : Mat K m n) (b : Vec K m)
    (hb : ∃ M : K, ∀ y ∈ feasible A b, ∀ i, |y i| ≤ M) :
    ((feasible A b).extremePoints K).Finite ∧
      feasible A b = convexHull K ((feasible A b).extremePoints K) := by
  refine ⟨?_, Set.Subset.antisymm ?_ (convexHull_min extremePoints_subset (feasible_convex A b))⟩
  · apply (finite_faces A b).of_injOn (f := fun y ↦ {y})
    · intro x hx
      exact ⟨Set.singleton_nonempty _, convex_singleton _, isExtreme_singleton.mpr hx⟩
    · exact Set.singleton_injective.injOn
  apply feasible_induction (convex_convexHull _ _)
  · intro x hx ht
    apply subset_convexHull
    exact extreme_iff_tangent.mpr ⟨hx, ht.trans (bot_unique
      (fun d hd ↦ bounded_recession hx hb (lineality_mem_cone hd)))⟩
  · intro z hz d hd
    have hz' := convexHull_min extremePoints_subset (feasible_convex A b) hz
    simpa [bounded_recession hz' hb hd] using hz

/-- Relabel finite rows by natural indices for the polyhedral statements. -/
noncomputable def finiteRows {R I : Type} [Fintype I] {n : ℕ} (H : Matrix I (Fin n) R) :
    Mat R (Fintype.card I) n := H.submatrix (Fintype.equivFin I).symm id

noncomputable def finiteRhs {R I : Type} [Fintype I] (b : I → R) : Vec R (Fintype.card I) :=
  b ∘ (Fintype.equivFin I).symm

theorem finite_rows_iff {I : Type} [Fintype I] {H : Matrix I (Fin n) K} {a : I → K} :
    x ∈ feasible (finiteRows H) (finiteRhs a) ↔ H *ᵥ x ≤ a :=
  ⟨fun hx i ↦ by simpa [finiteRows, finiteRhs, Matrix.mulVec] using hx ((Fintype.equivFin I) i),
    fun hx j ↦ hx ((Fintype.equivFin I).symm j)⟩

end Polyhedra

end GroupOptimization.Polyhedra
