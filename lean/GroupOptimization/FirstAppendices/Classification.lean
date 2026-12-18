module

public import GroupOptimization.FirstAppendices.Penalty

/-!
# Exact classification of strict sublevel monomial lifts

The sublevel separator is certified as an integer-valued function,
with its polynomial-time evaluation proved separately.
-/

@[expose] public section

namespace GroupOptimization.Monomial

open Finset

variable {V : Type*} [DecidableEq V] [Fintype V]
  {E A : Finset (Finset V)} {d r : ℕ} {e : Bool}

private theorem supported (ha : A ⊆ E) :
    valid A ⊆ large (Φ E (support A)) := by
  simp only [Finset.subset_iff,valid,large,Φ,mem_filter]
  rintro S ⟨⟨hs,hc⟩,hx⟩
  exact ⟨⟨ha hs,hx⟩,hc⟩

omit [Fintype V] in
private theorem miss_lift (E : Finset (Finset V)) (X : Finset V) :
    miss E (Φ E X) = 0 := by
  simp [miss,Φ]

private theorem combine (ha : A ⊆ E) (hm : miss E A = 0)
    (hl : large A = large (Φ E (support A))) : InMonomialFamily E A := by
  refine ⟨support A,?_⟩
  ext S
  by_cases hc : 2 ≤ S.card
  · simpa [large,hc] using (show S ∈ large (Φ E (support A)) ↔ S ∈ large A by rw [hl])
  by_cases h : S.card = 0
  · obtain rfl := card_eq_zero.mp h
    simp only [Φ,mem_filter,empty_subset,and_true]
    refine ⟨fun he ↦ ?_,fun he ↦ ha he⟩
    by_contra hn
    simp [miss,he,hn] at hm
  obtain ⟨i,rfl⟩ := card_eq_one.mp (show S.card = 1 by omega)
  simp only [Φ,mem_filter,singleton_subset_iff,mem_support]
  exact ⟨And.right,fun h ↦ ⟨ha h,h⟩⟩

private theorem isLift_counts (ha : A ⊆ E) (hs : ∀ i, {i} ∈ E) :
    InMonomialFamily E A ↔ (valid A).card = (large (Φ E (support A))).card ∧
      (valid A).card = (large A).card ∧ miss E A = 0 := by
  constructor
  · rintro ⟨X,rfl⟩
    have hx : support (Φ E X) = X := by ext; simp [support,Φ,hs]
    have hv : valid (Φ E X) = large (Φ E X) := by
      unfold valid
      rw [hx]
      exact filter_true_of_mem fun _ h ↦ (mem_filter.mp (mem_filter.mp h).1).2
    rw [hv,hx,miss_lift]
    exact ⟨rfl,rfl,rfl⟩
  · rintro ⟨h₁,h₂,h₃⟩
    have h : valid A = large A := eq_of_subset_of_card_le (filter_subset _ _) h₂.ge
    exact combine ha h₃ (h.symm.trans (eq_of_subset_of_card_le (supported ha) h₁.ge))

private def count (k r : ℕ) := k.choose 2 + if r = 3 then k.choose 3 else 0

private theorem count_large (hr : r = 2 ∨ r = 3) (X : Finset (Fin d)) :
    (large (Φ (coordinates d r e) X)).card = count X.card r := by
  have h : large (Φ (coordinates d r e) X) =
      X.powersetCard 2 ∪ (if r = 3 then X.powersetCard 3 else ∅) := by
    ext S
    rcases hr with rfl|rfl <;>
      simp [large,Φ,mem_powersetCard,← card_pos] <;> grind
  have hd : Disjoint (X.powersetCard 2) (X.powersetCard 3) := by
    simp [Finset.disjoint_left,mem_powersetCard]
    grind
  rw [h]
  rcases hr with rfl|rfl <;> simp [count,card_union_of_disjoint hd]

private theorem numeric {k a b m : ℕ} (hr : (r = 2 ∧ d ≤ 4) ∨ d = 3 ∧ r = 3)
    (hk : k ≤ d) (ha : a ≤ count k r) (hb : a ≤ b) :
    (-(if r = 2 then 10 else 9) + 5 * k + 10 * b - 12 * a + 12 * m : ℤ) < 0 ↔
      a = count k r ∧ a = b ∧ m = 0 := by
  rcases hr with ⟨rfl,hd⟩|⟨rfl,rfl⟩
  · have : k ≤ 4 := hk.trans hd
    interval_cases k <;> norm_num [count,Nat.choose] at ha ⊢ <;> omega
  · interval_cases k <;> norm_num [count,Nat.choose] at ha ⊢ <;> omega

theorem penalty_negative (hr : AdmittedDegrees d r) {A : Finset (Finset (Fin d))}
    (ha : A ⊆ coordinates d r e) :
    penalty (coordinates d r e) r A < 0 ↔ InMonomialFamily (coordinates d r e) A := by
  unfold penalty
  rcases hr with h|h
  · rw [ite_eq_left h]
    have nil {B} (hb : B ⊆ coordinates d r e) : large B = ∅ := by
      apply eq_empty_of_forall_notMem
      intro S hs
      obtain ⟨hs,hc⟩ := mem_filter.mp hs
      have := (mem_family.mp (hb hs)).1
      omega
    constructor
    · exact fun h ↦ combine ha (by omega) (by rw [nil ha,nil (lift_sub _ _)])
    · rintro ⟨X,rfl⟩
      rw [miss_lift]
      norm_num
  · have h₂ : 2 ≤ r := by omega
    have ht : r = 2 ∨ r = 3 := by omega
    have hb : (valid A).card ≤ (large A).card := card_le_card (filter_subset _ _)
    have hk : (support A).card ≤ d := by simpa using card_le_univ (support A)
    have ha' := card_le_card (supported ha)
    rw [count_large ht] at ha'
    rw [ite_eq_right (by omega),isLift_counts ha (singles (by omega)),count_large ht]
    exact numeric h hk ha' hb

theorem realizes (hr : AdmittedDegrees d r) (e : Bool) :
    RepresentsOnSubsets (coordinates d r e) (fun A ↦ (penalty (coordinates d r e) r A : ℝ)) := by
  constructor
  · intro A _ B _
    dsimp only
    exact_mod_cast penalty_submodular (coordinates d r e) r A B
  · intro A ha
    dsimp only
    exact_mod_cast penalty_negative hr ha

/-- Paper I, Proposition E.1, both conventions for the empty coordinate. -/
theorem classification (hr : r ≤ d) (e : Bool) :
    Realizable (coordinates d r e) ↔ AdmittedDegrees d r :=
  ⟨necessary hr,fun h ↦ ⟨_,realizes h e⟩⟩

theorem classification_with_bits (hr : r ≤ d) (e : Bool)
    (U : Type*) [DecidableEq U] [Fintype U] :
    (∃ f : Finset (Finset (Fin d)) → Finset U → ℝ, Projects (coordinates d r e) f) ↔
      AdmittedDegrees d r :=
  (with_bits _ _).trans (classification hr e)

end GroupOptimization.Monomial
