import TrimodularChallenges.Bits

/-!
# Lemma 3.3(a) · Enumerating patterns and the exact separating cut

A list of at most K exceptions is encoded by K optional indices. Padded
and reordered lists can yield the same pattern. This gives (m+1)^K
branches and avoids forming a powerset.
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.UnitBox

open Matrix Circuits Function Finset
open scoped Classical

variable {ι : Type} {n K : ℕ} {X : UnitBox ι n} {u : Fin n → ℝ}
  {J : Finset ι} {x : Fin n → ℤ}

def bits (X : UnitBox ι n) (x : Fin n → ℤ) := X.a + X.Q *ᵥ x

theorem slack_bits (X : UnitBox ι n) (x : Fin n → ℤ) (i : ι) :
    X.slack (realVec x) i = (X.bits x i : ℝ) := by
  unfold slack bits
  rw [← realVec_mulVec,Pi.add_apply,Int.cast_add]; rfl

theorem integer_bit (h : X.Feasible (realVec x)) (i : ι) :
    X.bits x i = 0 ∨ X.bits x i = 1 := by
  have hb := h.1 i
  rw [slack_bits] at hb
  have he : 0 ≤ X.bits x i ∧ X.bits x i ≤ 1 := by exact_mod_cast hb
  omega

def nearest (X : UnitBox ι n) (u : Fin n → ℝ) (i : ι) : ℤ :=
  if X.slack u i ≤ 1 / 2 then 0 else 1

def cutRow (X : UnitBox ι n) (u : Fin n → ℝ) (J : Finset ι) (i : ι) : ℤ :=
  if i ∈ J then (if X.slack u i ≤ 1 / 2 then 1 else -1) else 0

def exceptions (X : UnitBox ι n) (u : Fin n → ℝ) (J : Finset ι) (x : Fin n → ℤ) : Finset ι :=
  J.filter fun i ↦ X.bits x i ≠ X.nearest u i

def trialBits (X : UnitBox ι n) (u : Fin n → ℝ) (f : Fin K → Option ι) (i : ι) : ℤ :=
  if ∃ j, f j = some i then 1 - X.nearest u i else X.nearest u i

theorem trial_pattern (X : UnitBox ι n) (u : Fin n → ℝ)
    (J : Finset ι) (f : Fin K → Option ι) : Pattern J (X.trialBits u f) := by
  intro i _
  unfold trialBits nearest
  split_ifs <;> simp

theorem pack_exceptions (s : Finset ι) (hs : s.card ≤ K) :
    ∃ f : Fin K → Option ι, ∀ i, (∃ j, f j = some i) ↔ i ∈ s := by
  let e : s ≃ Fin s.card := s.equivFin
  let f := fun j : Fin K ↦
    if hj : j.val < s.card then some (e.symm ⟨j.val,hj⟩).val else none
  refine ⟨f,fun i ↦ ⟨?_,?_⟩⟩
  · rintro ⟨j,hj⟩
    unfold f at hj
    split at hj
    · exact Option.some.inj hj ▸ (e.symm _).property
    contradiction
  intro hi
  let a : s := ⟨i,hi⟩
  refine ⟨⟨(e a).val,lt_of_lt_of_le (e a).isLt hs⟩,?_⟩
  simp [f,(e a).isLt,a]

theorem trial_hits (h : X.Feasible (realVec x)) (hk : (X.exceptions u J x).card ≤ K) :
    ∃ f : Fin K → Option ι, ∀ i ∈ J, X.trialBits u f i = X.bits x i := by
  obtain ⟨f,hf⟩ := pack_exceptions _ hk
  refine ⟨f,fun i hi ↦ ?_⟩
  have hn : X.nearest u i = 0 ∨ X.nearest u i = 1 := by unfold nearest; split <;> simp
  simp only [trialBits,hf,exceptions,mem_filter,hi,true_and]
  have := integer_bit h i
  split <;> omega

variable [Fintype ι]

theorem trial_count (ι : Type) [Fintype ι] (K : ℕ) :
    Fintype.card (Fin K → Option ι) = (Fintype.card ι + 1)^K := by simp

theorem cut_identity (h : X.Feasible (realVec x)) :
    realVec (X.cutRow u J) ⬝ᵥ (X.slack (realVec x) - X.slack u) =
      ((X.exceptions u J x).card : ℝ) -
        ∑ i ∈ J, min (X.slack u i) (1 - X.slack u i) := by
  have hs : realVec (X.cutRow u J) ⬝ᵥ (X.slack (realVec x) - X.slack u) =
      ∑ i ∈ J, realVec (X.cutRow u J) i * (X.slack (realVec x) i - X.slack u i) := by
    symm
    exact sum_subset (subset_univ _) (fun i _ hi ↦ by simp [cutRow,hi])
  rw [hs]
  have hc : ((X.exceptions u J x).card : ℝ) =
      ∑ i ∈ J, if X.bits x i ≠ X.nearest u i then (1 : ℝ) else 0 := by
    rw [← sum_filter]
    simp [exceptions]
  rw [hc, ← sum_sub_distrib]
  refine sum_congr rfl fun i hi ↦ ?_
  by_cases hu : X.slack u i ≤ 1 / 2
  · rw [min_eq_left (by linarith)]
    rcases integer_bit h i with hb|hb <;>
      simp only [realVec_apply,nearest,cutRow,hi,hu,↓reduceIte] <;> simp [slack_bits,hb]
  rw [min_eq_right (by linarith)]
  rcases integer_bit h i with hb|hb <;>
    simp only [realVec_apply,nearest,cutRow,hi,hu,↓reduceIte] <;> simp [slack_bits,hb]

theorem cut_of_no_nearby {p t : ℤ} {μ : ι → ℤ} {ℓ : Fin n → ℤ}
    (h : X.CloseRows u K J p μ)
    (hfar : ∀ x, X.Qualifies ℓ t x → K < (X.exceptions u J x).card) :
    X.MarginOne u ℓ t (X.cutRow u J) := by
  constructor
  · intro i; unfold cutRow; split_ifs <;> simp
  intro x hx
  rw [cut_identity hx.1]
  have he : (K : ℝ) + 1 ≤ (X.exceptions u J x).card := by
    exact_mod_cast (hfar x hx)
  linarith [h.distance]

end GroupOptimization.TrimodularIP.UnitBox
