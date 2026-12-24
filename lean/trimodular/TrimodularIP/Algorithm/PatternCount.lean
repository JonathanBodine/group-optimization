import TrimodularIP.Algorithm.Nearest

/-!
# Distinct patterns in Lemma 3.3(a)

Count restrictions to J before the compatibility and fixed-row tests.
Repeated flips in the trial list name a single exception.
-/

noncomputable section
namespace GroupOptimization.TrimodularIP.UnitBox

open Finset
open scoped Classical

variable {ι : Type} {n K : ℕ} (X : UnitBox ι n) (u : Fin n → ℝ) (J : Finset ι)

def nearbyPatterns (K : ℕ) : Finset (J → ℤ) :=
  ((range (K+1)).biUnion fun r ↦ J.powersetCard r).image fun s i ↦
    if i.val ∈ s then 1 - X.nearest u i else X.nearest u i

theorem mem_nearbyPatterns (b : J → ℤ) :
    b ∈ X.nearbyPatterns u J K ↔ (∀ i, b i = 0 ∨ b i = 1) ∧
      (J.attach.filter fun i ↦ b i ≠ X.nearest u i).card ≤ K := by
  let s := J.attach.filter fun i ↦ b i ≠ X.nearest u i
  have hc : (s.image Subtype.val).card = s.card :=
    card_image_of_injective _ Subtype.val_injective
  have hs (i : J) : i.val ∈ s.image Subtype.val ↔ b i ≠ X.nearest u i := by
    constructor
    · intro hi
      obtain ⟨j,hj,e⟩ := mem_image.mp hi
      have : j = i := Subtype.ext e
      subst j
      exact (mem_filter.mp hj).2
    exact fun h ↦ mem_image_of_mem _ (mem_filter.mpr ⟨mem_attach _ _,h⟩)
  have hn (i : J) : X.nearest u i = 0 ∨ X.nearest u i = 1 := by
    unfold nearest
    split <;> simp
  unfold nearbyPatterns
  constructor
  · intro hb
    obtain ⟨t,ht,he⟩ := mem_image.mp hb
    obtain ⟨r,hr,h⟩ := mem_biUnion.mp ht
    constructor
    · intro i
      have e := congrFun he i
      have := hn i
      split at e <;> omega
    change s.card ≤ K
    rw [← hc]
    refine (card_le_card (t := t) ?_).trans
      ((mem_powersetCard.mp h).2.le.trans (Nat.le_of_lt_succ (mem_range.mp hr)))
    intro a ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    by_contra hni
    exact (mem_filter.mp hi).2 (by rw [← he]; simp [hni])
  rintro ⟨hb,hk⟩
  refine mem_image.mpr ⟨s.image Subtype.val,mem_biUnion.mpr
    ⟨s.card,mem_range.mpr (Nat.lt_succ_of_le hk),mem_powersetCard.mpr ⟨?_,hc⟩⟩,?_⟩
  · intro a ha
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    exact i.property
  funext i
  have := hn i
  have := hb i
  simp only [hs]
  split <;> omega

theorem nearbyPatterns_card (K : ℕ) :
    (X.nearbyPatterns u J K).card = ∑ r ∈ range (K+1), J.card.choose r := by
  unfold nearbyPatterns
  rw [card_image_of_injOn, card_biUnion]
  · simp only [card_powersetCard]
  · intro i _ j _ hij
    refine disjoint_left.mpr fun s hi hj ↦ hij ?_
    exact (mem_powersetCard.mp hi).2.symm.trans (mem_powersetCard.mp hj).2
  intro s hs t ht he
  obtain ⟨_,_,hs'⟩ := mem_biUnion.mp hs
  obtain ⟨_,_,ht'⟩ := mem_biUnion.mp ht
  ext i
  by_cases hi : i ∈ J
  · have e := congrFun he ⟨i,hi⟩
    simp only at e
    split_ifs at e <;> first | tauto | omega
  exact iff_of_false (fun h ↦ hi ((mem_powersetCard.mp hs').1 h))
    (fun h ↦ hi ((mem_powersetCard.mp ht').1 h))

variable [Fintype ι]

theorem nearbyPatterns_eq_trials (K : ℕ) :
    X.nearbyPatterns u J K =
      univ.image (fun (f : Fin K → Option ι) (i : J) ↦ X.trialBits u f i) := by
  ext b
  unfold nearbyPatterns
  constructor
  · intro hb
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hb
    obtain ⟨r,hr,h⟩ := mem_biUnion.mp hs
    obtain ⟨f,hf⟩ := pack_exceptions (K := K) s
      ((mem_powersetCard.mp h).2.le.trans (Nat.le_of_lt_succ (mem_range.mp hr)))
    refine mem_image.mpr ⟨f,mem_univ _,?_⟩
    funext i
    simp only [trialBits,hf]
  intro hb
  obtain ⟨f,_,rfl⟩ := mem_image.mp hb
  let s := J.filter fun i ↦ ∃ j, f j = some i
  have hsub : s.image some ⊆ univ.image f := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    obtain ⟨j,hj⟩ := (mem_filter.mp hi).2
    exact mem_image.mpr ⟨j,mem_univ _,hj⟩
  have hk := (card_le_card hsub).trans card_image_le
  rw [card_image_of_injective _ (Option.some_injective ι),card_univ,Fintype.card_fin] at hk
  refine mem_image.mpr ⟨s,mem_biUnion.mpr ⟨s.card,mem_range.mpr (Nat.lt_succ_of_le hk),
    mem_powersetCard.mpr ⟨filter_subset _ _,rfl⟩⟩,?_⟩
  funext i
  simp only [s,mem_filter,i.property,true_and,trialBits]

theorem nearbyPatterns_bound (K : ℕ) :
    (X.nearbyPatterns u J K).card ≤ (Fintype.card ι + 1)^K := by
  rw [nearbyPatterns_eq_trials, ← trial_count ι K, ← card_univ]
  exact card_image_le

end GroupOptimization.TrimodularIP.UnitBox
