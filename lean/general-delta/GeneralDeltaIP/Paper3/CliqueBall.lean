import GeneralDeltaIP.Paper3.CliqueDelete
import GeneralDeltaIP.Paper3.CliqueWeight

/-!
# A correction subspace for all columns in a ball around one actual column
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

open Binary Relations Block Clique Function GroupOptimization.GeneralDeltaIP.Flag
open Module (finrank)
open scoped Classical


namespace Kp

variable {M E : Type}

theorem support_restrict (S : Set M) (x : Bits M) (R : Set S) :
    (support (restrictCoords (ZMod 2) S x) \ R).ncard =
      (support x \ (Sᶜ ∪ Subtype.val '' R)).ncard := by
  rw [← Set.ncard_image_of_injective _ (Subtype.val_injective (p := fun i ↦ i ∈ S))]
  congr 1
  ext i
  constructor
  · rintro ⟨j,hj,rfl⟩
    refine ⟨hj.1,fun h ↦ ?_⟩
    rcases h with h|⟨k,hk,eq⟩
    · exact h j.property
    exact hj.2 ((Subtype.ext eq : k = j) ▸ hk)
  rintro ⟨hi,hn⟩
  have hs : i ∈ S := by_contra fun h ↦ hn (Or.inl h)
  exact ⟨⟨i,hs⟩,⟨hi,fun h ↦ hn (Or.inr ⟨⟨i,hs⟩,h,rfl⟩)⟩,rfl⟩

theorem wt_restrict (S : Set M) (x : Bits M) :
    wt (restrictCoords (ZMod 2) S x) = (support x \ Sᶜ).ncard := by
  simpa [wt] using support_restrict S x ∅

variable [Fintype M] [DecidableEq M] [Fintype E]
    {A : Mat M E} {U : Space E} {k r : ℕ}

/-- The subset version of `Clique.greedy`. Only the selected columns
are charged, while all clique labels remain available as witnesses. -/
theorem greedy_part (shows : Shows U A) (full : Complete A)
    (budget : nonregularity U ≤ k) {P : E → Prop} (width : ∀ e, P e → wt (A.col e) ≤ r) :
    ∃ S : Set M, S.ncard ≤ k*r ∧ ∀ e, P e → (support (A.col e) \ S).ncard ≤ 2 := by
  by_contra! fail
  have next (S : Set M) : ∃ T : Set M, S ⊆ T ∧ T.ncard ≤ S.ncard + r ∧
      (S.ncard ≤ k*r → ¬ Regular (grade U (labelsOn A S) (labelsOn A T))) := by
    by_cases small : S.ncard ≤ k*r
    · obtain ⟨e,he,large⟩ := fail S small
      refine ⟨S ∪ support (A.col e),Set.subset_union_left,?_,fun _ ↦ ?_⟩
      · exact (Set.ncard_union_le _ _).trans (Nat.add_le_add_left (width e he) _)
      exact fanoGrade U A shows full S e large
    exact ⟨S,Set.Subset.rfl,Nat.le_add_right _ _,fun h ↦ (small h).elim⟩
  choose nextS sub size bad using next
  let F : ℕ → Set M := Nat.rec ∅ (fun _ S ↦ nextS S)
  have mono : Monotone F := monotone_nat_of_le_succ fun i ↦ sub (F i)
  have bound (i : ℕ) : (F i).ncard ≤ i*r := by
    induction i with
    | zero => simp [F]
    | succ i ih =>
      rw [Nat.succ_mul]
      exact (size (F i)).trans (Nat.add_le_add_right ih _)
  have labels : Monotone (fun i ↦ labelsOn A (F i)) :=
    fun _ _ le _ he ↦ Set.Subset.trans he (mono le)
  have many := chain_le U _ (k+1) labels fun i hi ↦
    bad (F i) ((bound i).trans (Nat.mul_le_mul_right r (Nat.le_of_lt_succ hi)))
  omega

theorem small_columns (shows : Shows U A) (full : Complete A)
    (budget : nonregularity U ≤ k) {P : E → Prop}
    (width : ∀ e, P e → wt (A.col e) ≤ r) : Covered A P (k*r+1) := by
  obtain ⟨S,hs,h⟩ := greedy_part shows full budget width
  apply Covered.mono (P := P) (d := S.ncard+1) _ (fun _ h ↦ h) (by omega)
  apply cover_sparse 0 S
  simpa using h

theorem pivot_ball (shows : Shows U A) (full : Complete A)
    (budget : nonregularity U ≤ k) (c : E) (w : M) (hw : w ∈ support (A.col c)) :
    Covered A (fun e ↦ wt (A.col e + A.col c) ≤ r ∧ w ∈ support (A.col e)) (k*r + 2) := by
  have hw' : A.col c w = 1 := (by decide : ∀ a : ZMod 2, a ≠ 0 → a = 1) _ hw
  obtain ⟨hp,hf⟩ := pivot_step shows full c w hw'
  let P e := wt (A.col e + A.col c) ≤ r ∧ w ∈ support (A.col e)
  have eq (e : E) (he : P e) : (colMap (pivot (A.col c) w) A).col e =
      restrictCoords (ZMod 2) {w}ᶜ (A.col e + A.col c) := by
    have hw'' : A.col e w = 1 := (by decide : ∀ a : ZMod 2, a ≠ 0 → a = 1) _ he.2
    rw [colMap_col,pivot_apply,hw'',one_smul]
  have width (e : E) (he : P e) : wt ((colMap (pivot (A.col c) w) A).col e) ≤ r := by
    rw [eq e he,wt_restrict]
    exact (Set.ncard_le_ncard Set.sdiff_subset).trans he.1
  obtain ⟨T,ht,h⟩ := greedy_part hp hf ((center_flag U _).trans budget) width
  let S := ({w}ᶜ : Set M)ᶜ ∪ Subtype.val '' T
  have hs : S.ncard ≤ k*r + 1 := by
    unfold S
    rw [compl_compl]
    have h1 := Set.ncard_union_le ({w} : Set M) (Subtype.val '' T)
    rw [Set.ncard_singleton,Set.ncard_image_of_injective _ Subtype.val_injective] at h1
    omega
  refine Covered.mono (d := S.ncard + 1) (P := P) ?_ (fun _ h ↦ h) (by omega)
  apply cover_sparse (A.col c) S
  intro e he
  have h' := h e he
  rw [eq e he,support_restrict] at h'
  exact h'

def ballCost (k r : ℕ) := k * (r+r) + 1 + (r+1)*(k*r+2)

theorem ball (shows : Shows U A) (full : Complete A)
    (budget : nonregularity U ≤ k) (c : E) (r : ℕ) :
    Covered A (fun e ↦ wt (A.col e + A.col c) ≤ r) (ballCost k r) := by
  by_cases small : wt (A.col c) ≤ r
  · refine (small_columns shows full budget (r := r+r) (P := fun e ↦
      wt (A.col e + A.col c) ≤ r) ?_).mono (fun _ h ↦ h) (Nat.le_add_right _ _)
    intro e he
    have h := weight_triangle (A.col e + A.col c) (A.col c)
    rw [add_assoc, twice, add_zero] at h
    exact h.trans (Nat.add_le_add he small)
  obtain ⟨S,hs,_,sz⟩ := Set.exists_subset_ncard_eq
    (show r+1 ≤ (support (A.col c)).ncard from Nat.lt_of_not_ge small)
  let P (w : M) (e : E) := wt (A.col e + A.col c) ≤ r ∧ w ∈ support (A.col e)
  have h := union_many (P := P) (d := k*r+2) S.toFinset
    (fun w hw ↦ pivot_ball shows full budget c w (hs (Set.mem_toFinset.mp hw)))
  have card : S.toFinset.card = r+1 := by rwa [← Set.ncard_eq_toFinset_card']
  rw [card] at h
  apply h.mono _ (Nat.le_add_left _ _)
  intro e he
  by_contra! none
  have sub : S ⊆ support (A.col c) \ support (A.col e) := by
    intro i hi
    exact ⟨hs hi,fun hi' ↦ none i (Set.mem_toFinset.mpr hi) ⟨he,hi'⟩⟩
  have too := Set.ncard_le_ncard sub
  rw [weight_add] at he
  omega

end Kp

end GroupOptimization.GeneralDeltaIP.Paper.S3
