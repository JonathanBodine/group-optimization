import Challenges.GroupConstrainedIP.Lemmas.TreeData

noncomputable section
namespace GroupOptimization.GroupConstrainedIP.Bonds

open Polyhedra Matrix StarRefinement Assembly Signed Finset
open scoped Classical

variable {n p v : ℕ} {A : Mat ℤ p n} {K : Graph v n} {T : Finset (Fin n)}

abbrev red (A : Mat ℤ p n) := A.map (Int.castRingHom Binary)

private lemma restrictSum (X : Finset (Fin n)) (x : Fin n → Binary)
    (h : ∀ i, i ∉ X → x i = 0) :
    red A *ᵥ x = ∑ i : ↥X, x i • (red A).col i := by
  calc
    _ = ∑ i, x i • (red A).col i := by
      ext j
      simp [Matrix.mulVec, dotProduct, Finset.sum_apply, Matrix.col, mul_comm]
    _ = ∑ i ∈ X, x i • (red A).col i :=
      (sum_subset (subset_univ X) fun i _ hi ↦ by simp [h i hi]).symm
    _ = _ := sum_subtype X (fun _ ↦ Iff.rfl) _

lemma span_iff (X : Finset (Fin n)) (b : Fin p → Binary) :
    b ∈ binarySpan A X ↔ ∃ x, (∀ i, i ∉ X → x i = 0) ∧ red A *ᵥ x = b := by
  rw [binarySpan, Submodule.mem_span_image_finset_iff_exists_fun]
  constructor
  · rintro ⟨c, rfl⟩
    let x := fun i ↦ if h : i ∈ X then c ⟨i, h⟩ else 0
    have hx : ∀ i, i ∉ X → x i = 0 := fun i hi ↦ dite_eq_right hi
    refine ⟨x, hx, ?_⟩
    rw [restrictSum _ _ hx]
    exact sum_congr rfl fun i _ ↦ by simp [x, i.property, red]
  · rintro ⟨x, hx, rfl⟩
    exact ⟨fun i ↦ x i, (restrictSum _ _ hx).symm⟩

lemma full_support (h : Triangle A T) {x : Fin n → Binary}
    (hx : red A *ᵥ x = 0) (hz : ∀ i, i ∉ T → x i = 0) (hn : ∃ i, x i ≠ 0) :
    ∀ i, i ∈ T ↔ x i ≠ 0 := by
  intro i
  refine ⟨fun hi he ↦ ?_, fun hne ↦ by_contra fun hm ↦ hne (hz i hm)⟩
  let Y := T.erase i
  have hy : ∀ j, j ∉ Y → x j = 0 := by
    intro j hj
    by_cases hji : j = i
    · exact hji.symm ▸ he
    · exact hz j fun hj' ↦ hj (mem_erase.mpr ⟨hji, hj'⟩)
  have indep : LinearIndependent Binary (fun j : ↥Y ↦ (red A).col j) :=
    h.2.2 _ (erase_ssubset hi)
  obtain ⟨j, hj⟩ := hn
  have hj' : j ∈ Y := by_contra fun hj' ↦ hj (hy j hj')
  exact hj (Fintype.linearIndependent_iff.mp indep (fun j ↦ x j)
    ((restrictSum _ _ hy).symm.trans hx) ⟨j, hj'⟩)

lemma potential (h : Triangle A T)
    (ker : ∀ x, red A *ᵥ x = 0 ↔ Kernel (.cographic v K) x) :
    ∃ φ : Fin v → Binary, ∀ i, i ∈ T ↔ φ (K.head i) ≠ φ (K.tail i) := by
  have hd : ¬LinearIndependent Binary (fun i : ↥T ↦ (red A).col i) := h.2.1
  obtain ⟨c, hc, j, hj⟩ := Fintype.not_linearIndependent_iff.mp hd
  let x := fun i ↦ if hi : i ∈ T then c ⟨i, hi⟩ else 0
  have hz : ∀ i, i ∉ T → x i = 0 := fun i hi ↦ dite_eq_right hi
  have hx : red A *ᵥ x = 0 := by
    rw [restrictSum _ _ hz, ← hc]
    exact sum_congr rfl fun i _ ↦ by simp [x, i.property]
  obtain ⟨φ, hφ⟩ := (ker x).mp hx
  have hs := full_support h hx hz ⟨j, by simpa [x, j.property] using hj⟩
  exact ⟨φ, fun i ↦ by rw [hs i, hφ i, sub_ne_zero]⟩

lemma rank_lt (h : Triangle A T) : Module.finrank Binary (binarySpan A T) < 3 := by
  have hd : ¬LinearIndependent Binary (fun i : ↥T ↦ (red A).col i) := h.2.1
  rw [linearIndependent_iff_card_le_finrank_span, not_le, Fintype.card_coe, h.1] at hd
  have he : Set.range (fun i : ↥T ↦ (red A).col i) = (red A).col '' (T : Set (Fin n)) := by
    ext b
    simp
  rw [he] at hd
  exact hd

lemma col_mem {i : Fin n} (hi : i ∈ T) : (red A).col i ∈ binarySpan A T :=
  Submodule.subset_span ⟨i, hi, rfl⟩

lemma outside (h : Triangle A T) (hinj : Function.Injective (red A).col)
    (hnz : ∀ j, (red A).col j ≠ 0) {i : Fin n} (hi : i ∉ T) :
    (red A).col i ∉ binarySpan A T := by
  intro hm
  let C := binarySpan A T
  let f : Option ↥(insert i T : Finset (Fin n)) → C
    | none => 0
    | some j => ⟨(red A).col j, by
        rcases mem_insert.mp j.property with he | he
        · rw [he]; exact hm
        · exact col_mem he⟩
  have inj : Function.Injective f := by
    rintro (_|j) (_|k) eq
    · rfl
    · exact (hnz k (congrArg Subtype.val eq.symm)).elim
    · exact (hnz j (congrArg Subtype.val eq)).elim
    · exact congrArg some (Subtype.ext (hinj (congrArg Subtype.val eq)))
  have bound := Fintype.card_le_of_injective _ inj
  have small : Fintype.card C ≤ 2 ^ 2 := by
    rw [Module.card_eq_pow_finrank (K := Binary), ZMod.card]
    exact Nat.pow_le_pow_right (by decide) (Nat.le_of_lt_succ (rank_lt h))
  rw [Fintype.card_option, Fintype.card_coe, card_insert_of_notMem hi, h.1] at bound
  omega

private lemma inter_le (ker : ∀ x, red A *ᵥ x = 0 ↔ Kernel (.cographic v K) x)
    (φ : Fin v → Binary) (hφ : ∀ i, i ∈ T ↔ φ (K.head i) ≠ φ (K.tail i))
    (X : Finset (Fin n)) (hX : ∀ i, i ∈ X ↔ φ (K.head i) = 0 ∧ φ (K.tail i) = 0) :
    binarySpan A X ⊓ binarySpan A Xᶜ ≤ binarySpan A T := by
  intro b hb
  obtain ⟨u, hu, hu'⟩ := (span_iff _ _).mp hb.1
  obtain ⟨w, hw, hw'⟩ := (span_iff _ _).mp hb.2
  have hsub : red A *ᵥ (u - w) = 0 := by rw [mulVec_sub, hu', hw', sub_self]
  obtain ⟨ψ, hψ⟩ := (ker _).mp hsub
  let χ := fun j ↦ if φ j = 0 then ψ j else 0
  let z := fun i ↦ χ (K.head i) - χ (K.tail i)
  have hz : red A *ᵥ z = 0 := (ker _).mpr ⟨χ, fun _ ↦ rfl⟩
  refine (span_iff _ _).mpr ⟨u - z, ?_, by rw [mulVec_sub, hu', hz, sub_zero]⟩
  intro i hi
  have he := not_ne_iff.mp (mt (hφ i).mpr hi)
  by_cases hh : φ (K.head i) = 0
  · have ht := he.symm.trans hh
    have hwi := hw i (by simpa using (hX i).mpr ⟨hh, ht⟩)
    have hi' := hψ i
    simp only [Pi.sub_apply, hwi, sub_zero] at hi'
    simp [z, χ, hh, ht, hi']
  · have ht : φ (K.tail i) ≠ 0 := by rwa [← he]
    have hui := hu i fun hm ↦ hh ((hX i).mp hm).1
    simp [z, χ, hh, ht, hui]

private lemma empty_side (h : Triangle A T) (comp : CompleteBelow A 3)
    (hinj : Function.Injective (red A).col) (hnz : ∀ j, (red A).col j ≠ 0)
    (X : Finset (Fin n)) (hle : binarySpan A X ⊓ binarySpan A Xᶜ ≤ binarySpan A T) :
    (∀ i ∈ X, i ∈ T) ∨ (∀ i ∈ Xᶜ, i ∈ T) := by
  by_contra! hbad
  obtain ⟨⟨i, hi, hi'⟩, ⟨j, hj, hj'⟩⟩ := hbad
  let S := binarySpan A X ⊓ binarySpan A Xᶜ
  have small : Module.finrank Binary S < 3 :=
    lt_of_le_of_lt (Submodule.finrank_mono hle) (rank_lt h)
  have lower (Y : Finset (Fin n)) (hle' : S ≤ binarySpan A Y)
      {a : Fin n} (ha : a ∈ Y) (ha' : a ∉ T) :
      Module.finrank Binary S < Module.finrank Binary (binarySpan A Y) := by
    apply lt_of_not_ge
    intro hr
    have he := Submodule.eq_of_le_of_finrank_le hle' hr
    exact outside h hinj hnz ha' (hle (show (red A).col a ∈ S by rw [he]; exact col_mem ha))
  exact comp _ small X ⟨⟨i, hi⟩, ⟨j, hj⟩, rfl, fun _ ↦
    ⟨lower X inf_le_left hi hi', lower Xᶜ inf_le_right hj hj'⟩⟩

private lemma star_of_shore (h : Triangle A T)
    (ker : ∀ x, red A *ᵥ x = 0 ↔ Kernel (.cographic v K) x)
    (P : Fin v → Prop) (free : ∀ i, i ∉ T → ¬P (K.head i) ∧ ¬P (K.tail i))
    (cross : ∀ i ∈ T, (P (K.head i) ∨ P (K.tail i)) ∧ K.head i ≠ K.tail i) :
    ∃ z, ∀ i, i ∈ T ↔ K.head i = z ∨ K.tail i = z := by
  obtain ⟨a, ha⟩ := card_pos.mp (show 0 < T.card by rw [h.1]; decide)
  obtain ⟨hor, hne⟩ := cross a ha
  obtain ⟨z, hz, hinc⟩ : ∃ z, P z ∧ (K.head a = z ∨ K.tail a = z) := by
    rcases hor with hp | hp
    · exact ⟨_, hp, .inl rfl⟩
    · exact ⟨_, hp, .inr rfl⟩
  let φ : Fin v → Binary := fun j ↦ if j = z then 1 else 0
  let x := fun i ↦ φ (K.head i) - φ (K.tail i)
  have hx : red A *ᵥ x = 0 := (ker _).mpr ⟨φ, fun _ ↦ rfl⟩
  have ext : ∀ i, i ∉ T → K.head i ≠ z ∧ K.tail i ≠ z := by
    intro i hi
    obtain ⟨hh, ht⟩ := free i hi
    exact ⟨fun e ↦ hh (e.symm ▸ hz), fun e ↦ ht (e.symm ▸ hz)⟩
  have hz' : ∀ i, i ∉ T → x i = 0 := by
    intro i hi
    simp [x, φ, (ext i hi).1, (ext i hi).2]
  have ha' : x a ≠ 0 := by
    rcases hinc with he | he
    · simp [x, φ, ← he, hne.symm]
    · simp [x, φ, ← he, hne]
  have supp := full_support h hx hz' ⟨a, ha'⟩
  refine ⟨z, fun i ↦ ⟨fun hi ↦ ?_, fun hi ↦ ?_⟩⟩
  · by_contra! bad
    exact (supp i).mp hi (by simp [x, φ, bad.1, bad.2])
  · by_contra bad
    exact hi.elim (ext i bad).1 (ext i bad).2

theorem star (h : Triangle A T) (comp : CompleteBelow A 3)
    (hinj : Function.Injective (red A).col) (hnz : ∀ j, (red A).col j ≠ 0)
    (ker : ∀ x, red A *ᵥ x = 0 ↔ Kernel (.cographic v K) x) :
    ∃ z, ∀ i, i ∈ T ↔ K.head i = z ∨ K.tail i = z := by
  obtain ⟨φ, hφ⟩ := potential h ker
  let X := univ.filter fun i ↦ φ (K.head i) = 0 ∧ φ (K.tail i) = 0
  have hX : ∀ i, i ∈ X ↔ φ (K.head i) = 0 ∧ φ (K.tail i) = 0 := by simp [X]
  have diff (i) (hi : i ∈ T) : K.head i ≠ K.tail i :=
    fun eq ↦ (hφ i).mp hi (congrArg φ eq)
  rcases empty_side h comp hinj hnz X (inter_le ker φ hφ X hX) with left | right
  · apply star_of_shore h ker (fun j ↦ φ j = 0)
    · intro i hi
      have he := not_ne_iff.mp (mt (hφ i).mpr hi)
      exact ⟨fun hh ↦ hi (left i ((hX i).mpr ⟨hh, he.symm.trans hh⟩)),
        fun ht ↦ hi (left i ((hX i).mpr ⟨he.trans ht, ht⟩))⟩
    · intro i hi
      have bin : ∀ a b : Binary, a ≠ b → a = 0 ∨ b = 0 := by decide
      exact ⟨bin _ _ ((hφ i).mp hi), diff i hi⟩
  · apply star_of_shore h ker (fun j ↦ φ j ≠ 0)
    · intro i hi
      have hmem : i ∈ X := by_contra fun hm ↦ hi (right i (mem_compl.mpr hm))
      simpa using (hX i).mp hmem
    · intro i hi
      refine ⟨?_, diff i hi⟩
      by_contra! bad
      exact (hφ i).mp hi (bad.1.trans bad.2.symm)

end GroupOptimization.GroupConstrainedIP.Bonds
