module

public import GroupOptimization.Positive.Compression

/-!
# Assigning pairwise incomparable membership profiles

Paper I, Lemma 3.3. Select a largest available profile that can serve any unfilled
slot. A later selection cannot be below it, by the availability test. Nor can
it strictly contain it, by maximality at the earlier step. After filling the slots
we minimize the sum of profile sizes to prevent cancellation within each region.
-/

@[expose] public section

noncomputable section

namespace GroupOptimization.Positive

open Finset
open scoped Classical

variable {V G ι : Type*} [DecidableEq V] [AddCommGroup G]
variable {R L : Finset (Finset V)} {F : Finset V → ℝ} {g : V → G}

section Selection

variable {U : Finset ι} {S : Finset V} {a : ℕ}

/-- A partial assignment whose chosen profiles are incomparable and avoid all profiles
below any previously excluded vertex. -/
def Assigned (R : Finset (Finset V)) (good : ι → V → Prop) (U : Finset ι)
    (S : Finset V) (f : ι → V) : Prop :=
  (∀ i ∈ U, f i ∈ cover R ∧ good i (f i) ∧ ∀ w ∈ S, ¬ profile R (f i) ⊆ profile R w) ∧
  ∀ i ∈ U, ∀ j ∈ U, i ≠ j → ¬ profile R (f i) ⊆ profile R (f j)

/-- Greedy selection. The existence premise is only needed for one slot at a time.
The proof works with repeated tests and arbitrary finite sets of slots. -/
theorem assign [Nonempty V] (good : ι → V → Prop)
    (supply : ∀ (i : ι) (B : Finset V), B.card ≤ a →
      ∃ v ∈ cover R, good i v ∧ ∀ w ∈ B, ¬ profile R v ⊆ profile R w)
    (budget : S.card + U.card ≤ a) :
    ∃ f : ι → V, Assigned R good U S f := by
  induction U using Finset.strongInductionOn generalizing S with
  | _ U ih =>
    rcases U.eq_empty_or_nonempty with rfl | ⟨j, hj⟩
    · exact ⟨fun _ ↦ Classical.arbitrary V, by simp [Assigned]⟩
    let C := (cover R).filter fun v ↦
      (∃ i ∈ U, good i v) ∧ ∀ w ∈ S, ¬ profile R v ⊆ profile R w
    obtain ⟨w, hw, hgw, hwS⟩ := supply j S (by omega)
    obtain ⟨v, hv, largest⟩ := C.exists_max_image (fun u ↦ (profile R u).card)
      ⟨w, mem_filter.mpr ⟨hw, ⟨j, hj, hgw⟩, hwS⟩⟩
    obtain ⟨hvr, ⟨i, hi, hgi⟩, hvS⟩ := mem_filter.mp hv
    have hbudget : (insert v S).card + (U.erase i).card ≤ a := by
      rw [card_erase_of_mem hi]
      have hcard := card_insert_le v S
      have hpos := card_pos.mpr ⟨i, hi⟩
      omega
    obtain ⟨f, hf, hpair⟩ := ih (U.erase i) (erase_ssubset hi) hbudget
    have later (k : ι) (hk : k ∈ U) (hne : k ≠ i) :
        (¬ profile R (f k) ⊆ profile R v) ∧ ¬ profile R v ⊆ profile R (f k) := by
      obtain ⟨hfk, hgk, hks⟩ := hf k (mem_erase.mpr ⟨hne, hk⟩)
      have hn := hks v (mem_insert_self ..)
      have hcard := largest (f k) (mem_filter.mpr
        ⟨hfk, ⟨k, hk, hgk⟩, fun x hx ↦ hks x (mem_insert_of_mem hx)⟩)
      exact ⟨hn, fun h ↦ hn (eq_of_subset_of_card_le h hcard).ge⟩
    refine ⟨Function.update f i v, ?_, ?_⟩
    · intro k hk
      by_cases e : k = i
      · subst k
        rw [Function.update_self]
        exact ⟨hvr, hgi, hvS⟩
      rw [Function.update_of_ne e]
      obtain ⟨hfk, hgk, hks⟩ := hf k (mem_erase.mpr ⟨e, hk⟩)
      exact ⟨hfk, hgk, fun x hx ↦ hks x (mem_insert_of_mem hx)⟩
    · intro k hk l hl hne
      by_cases ek : k = i
      · subst k
        rw [Function.update_self, Function.update_of_ne hne.symm]
        exact (later l hl hne.symm).2
      rw [Function.update_of_ne ek]
      by_cases el : l = i
      · subst l
        rw [Function.update_self]
        exact (later k hk ek).1
      rw [Function.update_of_ne el]
      exact hpair k (mem_erase.mpr ⟨ek, hk⟩) l (mem_erase.mpr ⟨el, hl⟩) hne

end Selection

/-- A block is visible to a test precisely when its *aggregate* label is detected.
The Boolean index makes two separate slots available for each character. -/
def Visible (R : Finset (Finset V)) (g : V → G) (i : Test G × Bool) (v : V) : Prop :=
  blockSum (cover R) (profile R) g (profile R v) ∉ testKernel i.1

/-- After at most 2k exclusions, every test still sees some surviving profile.
In the contrary case all surviving members are unions of blocks labelled in the kernel.
Induction there gives a transversal on classes. One representative per class, together
with the excluded vertices, then contradicts hardness. -/
theorem profile_supply [Nonempty V] [Fintype G] (hL : UnionInterClosed L) (h0 : ∅ ∈ L)
    (hF : RewardSupermodular L F) (hz : F ∅ = 0)
    (hzero : ∀ X ∈ L, (∑ v ∈ X, g v) = 0 → F X ≤ 0)
    (hr : ∀ X ∈ R, MinimalPositive L F X) (hard : Hard R (8 * (Fintype.card G - 1) - 1))
    (ih : ∀ χ : Test G, RewardBound (Finset (Finset V)) (testKernel χ)
      (12 * (Fintype.card (testKernel χ) - 1))) (i : Test G × Bool) (B : Finset V)
    (hb : B.card ≤ 2 * (Fintype.card G - 1)) :
    ∃ v ∈ cover R, Visible R g i v ∧ ∀ w ∈ B, ¬ profile R v ⊆ profile R w := by
  obtain ⟨P, hp, hit⟩ := compress hL h0 hF hz hzero (cover R) (profile R) (ih i.1)
  let pick (A : Finset (Finset V)) :=
    if h : ∃ v, profile R v = A then h.choose else Classical.arbitrary V
  have pick_eq (v : V) : profile R (pick (profile R v)) = profile R v := by
    have h : ∃ w, profile R w = profile R v := ⟨v, rfl⟩
    simp only [pick, dite_eq_left h]
    exact h.choose_spec
  have hsize : (B ∪ P.image pick).card ≤ 8 * (Fintype.card G - 1) - 1 := by
    refine (card_union_le _ _).trans ?_
    have hsmall := testKernel_small i.1
    have hpos := Fintype.card_pos (α := testKernel i.1)
    have hcard : (P.image pick).card ≤ P.card := card_image_le
    omega
  obtain ⟨X, hx, hd⟩ := hard (B ∪ P.image pick) hsize
  obtain ⟨hxb, hxp⟩ := disjoint_union_right.mp hd
  have hkeep : ∃ v ∈ X, Visible R g i v := by
    by_contra! h
    have hk : ∀ v ∈ X, blockSum (cover R) (profile R) g (profile R v) ∈ testKernel i.1 :=
      fun v hv ↦ not_not.mp (h v hv)
    obtain ⟨A, hA⟩ := hit X (hr X hx).1 (hr X hx).2.1 (expand_profile hx) hk
    obtain ⟨ha, hpA⟩ := mem_inter.mp hA
    obtain ⟨v, hv, rfl⟩ := mem_image.mp ha
    have hm : X ∈ profile R (pick (profile R v)) := by
      rw [pick_eq]
      exact mem_profile.mpr ⟨hx, hv⟩
    exact disjoint_left.mp hxp (mem_profile.mp hm).2 (mem_image_of_mem _ hpA)
  obtain ⟨v, hv, hg⟩ := hkeep
  exact ⟨v, subset_cover hx hv, hg, fun w hw hsub ↦
    disjoint_left.mp hxb (mem_profile.mp (hsub (mem_profile.mpr ⟨hx, hv⟩))).2 hw⟩

/-- A full assignment in which no representative can be moved down while staying
incomparable to the other slots and retaining the same detection. -/
structure Tight (R : Finset (Finset V)) (good : ι → V → Prop) (f : ι → V) : Prop where
  mem : ∀ i, f i ∈ cover R
  seen : ∀ i, good i (f i)
  anti : ∀ i j, i ≠ j → ¬ profile R (f i) ⊆ profile R (f j)
  minimal : ∀ i v, v ∈ cover R → profile R v ⊆ profile R (f i) →
    (∀ j, i ≠ j → ¬ profile R v ⊆ profile R (f j)) →
    good i v → profile R v = profile R (f i)

/-- Tighten a full assignment by minimizing the sum of the profile cardinalities. -/
theorem tighten [Fintype V] [Fintype ι] (good : ι → V → Prop)
    (h : ∃ f, Assigned R good univ ∅ f) : ∃ f, Tight R good f := by
  let A := univ.filter (Assigned R good univ ∅)
  let size (f : ι → V) := ∑ i, (profile R (f i)).card
  obtain ⟨f₀, h₀⟩ := h
  obtain ⟨f, hf, hmin⟩ := A.exists_min_image size
    ⟨f₀, mem_filter.mpr ⟨mem_univ _, h₀⟩⟩
  obtain ⟨hmem, hpair⟩ := (mem_filter.mp hf).2
  have hanti : ∀ i j, i ≠ j → ¬ profile R (f i) ⊆ profile R (f j) :=
    fun i j ↦ hpair i (mem_univ _) j (mem_univ _)
  refine ⟨f, fun i ↦ (hmem i (mem_univ _)).1, fun i ↦ (hmem i (mem_univ _)).2.1,
    hanti, fun i v hv hsub he hg ↦ ?_⟩
  by_contra hne
  let u := Function.update f i v
  have hu (j) : profile R (u j) ⊆ profile R (f j) := by
    by_cases hj : j = i
    · subst j
      simpa only [u, Function.update_self] using hsub
    · rw [show u j = f j from Function.update_of_ne hj v f]
  have hvalid : u ∈ A := by
    refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
    · intro j hj
      by_cases e : j = i
      · subst j
        simpa [u] using And.intro hv hg
      · rw [show u j = f j from Function.update_of_ne e v f]
        exact hmem j hj
    · intro j _ k _ hjk hle
      have hincl := hle.trans (hu k)
      by_cases e : j = i
      · subst j
        rw [show u i = v from Function.update_self ..] at hincl
        exact he k hjk hincl
      · rw [show u j = f j from Function.update_of_ne e v f] at hincl
        exact hanti j k hjk hincl
  have hlt : size u < size f := by
    refine sum_lt_sum (fun j _ ↦ card_le_card (hu j)) ⟨i, mem_univ _, ?_⟩
    rw [show u i = v from Function.update_self ..]
    exact card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)
  exact hlt.not_ge (hmin u hvalid)

end GroupOptimization.Positive
