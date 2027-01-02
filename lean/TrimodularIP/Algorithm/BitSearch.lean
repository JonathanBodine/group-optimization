import TrimodularIP.Algorithm.BoxLP
import TrimodularIP.Algorithm.FaceIntegral
import TrimodularIP.Algorithm.Nearest

/-!
# Lemma 3.3(a) · The finite bit search

The LP is run on a compatible face without the threshold. Each admissible
branch makes at most one such LP call. The first qualifying integral answer
is returned. Failure of all branches gives the original row cut.
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.UnitBox

open Matrix Circuits Function Finset
open scoped Classical

variable {ι : Type} [Fintype ι] {n K : ℕ} {X : UnitBox ι n} {u : Fin n → ℝ}
  {J : Finset ι} {μ b : ι → ℤ} {x : Fin n → ℤ} {ℓ : Fin n → ℤ} {p t : ℤ}

/-- The LP solver contract applied to the finitely many trial patterns. -/
def AllFaces (X : UnitBox ι n) (ℓ : Fin n → ℤ) (J : Finset ι)
    (solve : (ι → ℤ) → Option (Fin n → ℝ)) : Prop :=
  ∀ b, Pattern J b → X.FaceAnswer ℓ J b (solve b)

theorem all_faces_exist (h : Full X.Q) (ℓ : Fin n → ℤ) (J : Finset ι) :
    ∃ solve, X.AllFaces ℓ J solve := by
  have ha (b : ι → ℤ) : ∃ ans, Pattern J b → X.FaceAnswer ℓ J b ans := by
    by_cases hb : Pattern J b
    · obtain ⟨ans,hans⟩ := face_answer_exists h ℓ hb
      exact ⟨ans,fun _ ↦ hans⟩
    exact ⟨none,fun he ↦ (hb he).elim⟩
  exact Classical.axiomOfChoice ha

def uncast (v : Fin n → ℝ) : Fin n → ℤ := fun i ↦ ⌊v i⌋

theorem uncast_real (x : Fin n → ℤ) : uncast (realVec x) = x := by
  ext i
  simp [uncast]

theorem bits_compatible (h : X.Dependence J p μ) (hx : X.Feasible (realVec x))
    (he : ∀ i ∈ J, b i = X.bits x i) :
    X.Compatible J p μ b ∧ X.Face J b (realVec x) := by
  have hs (i) (hi : i ∈ J) : X.slack (realVec x) i = b i := by
    rw [slack_bits,he i hi]
  refine ⟨⟨fun i hi hfix ↦ ?_,?_⟩,hx,hs⟩
  · have hz := hx.2 i hfix
    rw [hs i hi] at hz
    exact_mod_cast hz
  · have eq : μ ⬝ᵥ (b - X.a) = μ ⬝ᵥ (X.Q *ᵥ x) := by
      apply sum_congr rfl
      intro i _
      by_cases hi : i ∈ J
      · simp [he i hi,bits]
      · simp [h.supported i hi]
    rw [eq]
    exact h.kills x

/-- A branch only needs a modular compatibility check, an LP call,
and the objective threshold. -/
def branch (X : UnitBox ι n) (ℓ : Fin n → ℤ) (t : ℤ) (J : Finset ι) (p : ℤ) (μ : ι → ℤ)
    (solve : (ι → ℤ) → Option (Fin n → ℝ)) (b : ι → ℤ) : Option (Fin n → ℤ) :=
  if X.Compatible J p μ b then
    match solve b with
    | some v => if t ≤ ℓ ⬝ᵥ uncast v then some (uncast v) else none
    | none => none
  else none

/-- An accepted pattern returns a feasible point. A rejected one
excludes every qualifying integer point with these bits. -/
theorem branch_spec (hm : ∀ f : Fin n → ι, |(X.Q.submatrix f id).det| ≤ 3)
    (h : X.CloseRows u K J p μ) {solve} (hs : X.AllFaces ℓ J solve)
    (hb : Pattern J b) (t : ℤ) :
    (∀ y, X.branch ℓ t J p μ solve b = some y → X.Qualifies ℓ t y) ∧
    (∀ x, X.Qualifies ℓ t x → (∀ i ∈ J, b i = X.bits x i) →
      X.branch ℓ t J p μ solve b ≠ none) := by
  unfold branch
  have ha := hs b hb
  by_cases hc : X.Compatible J p μ b
  · rw [ite_eq_left hc]
    cases he : solve b with
    | none =>
      rw [he] at ha
      exact ⟨by simp,fun x hx hx' ↦ (ha _ (bits_compatible h.dependence hx.1 hx').2).elim⟩
    | some v =>
      rw [he] at ha
      change X.Face J b v ∧ X.Vertex v ∧ _ at ha
      obtain ⟨y,rfl⟩ := compatible_vertex hm h.prime h.independent h.dependence hb hc ha.1 ha.2.1
      simp only [uncast_real]
      constructor
      · intro z hz
        split at hz
        · obtain rfl := Option.some.inj hz
          exact ⟨ha.1.1,by assumption⟩
        contradiction
      · intro x hx hx'
        have he' := ha.2.2 _ (bits_compatible h.dependence hx.1 hx').2
        rw [← cast_dot_chart,← cast_dot_chart] at he'
        have hle : ℓ ⬝ᵥ x ≤ ℓ ⬝ᵥ y := by exact_mod_cast he'
        simp [hx.2.trans hle]
  rw [ite_eq_right hc]
  exact ⟨by simp,fun x hx hx' ↦ (hc (bits_compatible h.dependence hx.1 hx').1).elim⟩

/-- Stop at the first successful branch. -/
def firstTrial {α β : Type} (g : α → Option β) : List α → Option β
  | [] => none
  | i :: tail => match g i with
    | some x => some x
    | none => firstTrial g tail

theorem firstTrial_none {α β : Type} {g : α → Option β} {l : List α}
    (h : firstTrial g l = none) : ∀ i ∈ l, g i = none := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [firstTrial] at h
    cases e : g i with
    | some a => simp [e] at h
    | none =>
      simp only [e] at h
      exact List.forall_mem_cons.mpr ⟨e,ih h⟩

theorem firstTrial_some {α β : Type} {g : α → Option β} {l : List α} {x : β}
    (h : firstTrial g l = some x) : ∃ i, g i = some x := by
  induction l with
  | nil => simp [firstTrial] at h
  | cons i l ih =>
    rw [firstTrial] at h
    cases e : g i with
    | some a => exact ⟨i, by rw [e]; simpa only [e] using h⟩
    | none => exact ih (by simpa only [e] using h)

/-- The finite search has exactly (m+1)^K available trial indices. -/
def enumerateBits (X : UnitBox ι n) (u : Fin n → ℝ) (ℓ : Fin n → ℤ) (t : ℤ)
    (J : Finset ι) (p : ℤ) (μ : ι → ℤ) (K : ℕ)
    (solve : (ι → ℤ) → Option (Fin n → ℝ)) : (Fin n → ℤ) ⊕ (ι → ℤ) :=
  match firstTrial (fun f : Fin K → Option ι ↦ X.branch ℓ t J p μ solve (X.trialBits u f))
      univ.toList with
  | some x => .inl x
  | none => .inr (X.cutRow u J)

/-- Lemma 3.3(a), correctness of the search relative to its LP calls.
See all_faces_exist and trial_count. The binary implementation is separate. -/
theorem enumerateBits_spec (hm : ∀ f : Fin n → ι, |(X.Q.submatrix f id).det| ≤ 3)
    (h : X.CloseRows u K J p μ) {solve} (hs : X.AllFaces ℓ J solve) (t : ℤ) :
    X.PointOrCut u ℓ t (X.enumerateBits u ℓ t J p μ K solve) := by
  let g := fun f : Fin K → Option ι ↦ X.branch ℓ t J p μ solve (X.trialBits u f)
  have hs' (f : Fin K → Option ι) := branch_spec hm h hs (X.trial_pattern u J f) t
  unfold enumerateBits
  cases he : firstTrial g univ.toList with
  | some x =>
    obtain ⟨f,hf⟩ := firstTrial_some he
    exact (hs' f).1 x hf
  | none =>
    apply cut_of_no_nearby h
    intro x hx
    by_contra! hle
    obtain ⟨f,hf⟩ := trial_hits hx.1 hle
    exact (hs' f).2 x hx hf (firstTrial_none he f (by simp))

end GroupOptimization.TrimodularIP.UnitBox
