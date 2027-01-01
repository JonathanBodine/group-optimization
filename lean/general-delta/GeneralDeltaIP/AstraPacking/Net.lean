import GeneralDeltaIP.AstraPacking.Separated

/-! # One adjusted height controlling all distances among essential vertices -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraPacking.Word.Strips
open Finset Packing
open scoped Classical

variable {V G R : Type} [AddCommGroup G] [PartialOrder V] [Fintype V] [DecidableEq V]
  [Fintype G] [Fintype R] {f : V → G} {S : Set G} {H : AddSubgroup G}
  {X : R → Finset V} {w u : R → ℝ} {h : V → ℝ} {q L : ℕ}
open CutSystem

structure Control (X : R → Finset V) (w : R → ℝ) (f : V → G) (H : AddSubgroup G)
    (h : V → ℝ) (r C : ℝ) : Prop where
  mono : Monotone h
  compare : ∀ x y, x ≤ y → cutDistance X w x y ≤ 2 * |h x - h y|
  essential : ∀ x y, f x ∉ H → f y ∉ H → cutDistance X w x y ≤ r + C*|h x - h y|

variable {r C : ℝ} {A : Finset V}

omit [Fintype G] in
theorem net (X : R → Finset V) (w : R → ℝ) (f : V → G) (H : AddSubgroup G) (pos : 0 < r) :
    ∃ A : Finset V, (∀ x ∈ A, f x ∉ H) ∧
      (∀ x ∈ A, ∀ y ∈ A, x ≠ y → r < cutDistance X w x y) ∧
      ∀ x, f x ∉ H → ∃ y ∈ A, cutDistance X w x y ≤ r := by
  let F := univ.filter fun A : Finset V ↦ (∀ x ∈ A, f x ∉ H) ∧
    ∀ x ∈ A, ∀ y ∈ A, x ≠ y → r < cutDistance X w x y
  have empty : ∅ ∈ F := by simp [F]
  obtain ⟨A, ha, most⟩ := F.exists_max_image card ⟨_,empty⟩
  have good := (mem_filter.mp ha).2
  refine ⟨A,good.1,good.2,fun x hx ↦ ?_⟩
  by_contra! far
  have out : x ∉ A := fun he ↦ by simpa [CutSystem.dist_self, pos.not_gt] using far x he
  have extend : insert x A ∈ F := by
    refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
    · intro y hy
      rcases mem_insert.mp hy with rfl|h
      · exact hx
      exact good.1 _ h
    intro y hy z hz ne
    rcases mem_insert.mp hy with rfl|h <;> rcases mem_insert.mp hz with rfl|k
    · exact (ne rfl).elim
    · exact far _ k
    · rw [CutSystem.dist_comm]
      exact far _ h
    exact good.2 _ h _ k ne
  have bad := most _ extend
  rw [card_insert_of_notMem out] at bad
  omega

omit [Fintype V] [Fintype G] in
theorem extend (nn : ∀ i, 0 ≤ w i) (pos : 0 < C)
    (cover : ∀ x, f x ∉ H → ∃ y ∈ A, cutDistance X w x y ≤ r)
    (lip : ∀ x y, |h x - h y| ≤ cutDistance X w x y)
    (gap : ∀ x ∈ A, ∀ y ∈ A, cutDistance X w x y ≤ C * |h x - h y|)
    {x y : V} (hx : f x ∉ H) (hy : f y ∉ H) :
    cutDistance X w x y ≤ (2*r+C*(2*r)) + C*|h x - h y| := by
  obtain ⟨a,ha,xa⟩ := cover x hx
  obtain ⟨b,hb,yb⟩ := cover y hy
  have diff : |h a - h b| ≤ 2*r + |h x - h y| := by
    have p := abs_le.mp ((lip x a).trans xa)
    have q := abs_le.mp ((lip y b).trans yb)
    have u := abs_le.mp (le_refl |h x - h y|)
    exact abs_le.mpr (by constructor <;> linarith)
  have ab := (gap a ha b hb).trans (mul_le_mul_of_nonneg_left diff pos.le)
  have by' : cutDistance X w b y ≤ r := by rw [CutSystem.dist_comm]; exact yb
  linarith [dist_triangle (S := X) nn x a y,dist_triangle (S := X) nn a b y]

theorem controls (groups : ContainsGroups S H) (card : Fintype.card G ≤ q)
    (up : ∀ i, Up (X i)) (nn : ∀ i, 0 ≤ w i)
    (feas : ∀ u, Adjusted w u → Feasible f (cutHeight X u) S q L)
    (pos : 0 < C) (sep : ∀ A : Finset V, A.card ≤ q*q+1 →
      ∃ u : R → ℝ, Adjusted w u ∧ ∀ x ∈ A, ∀ y ∈ A,
        cutDistance X w x y ≤ C * |cutHeight X u x - cutHeight X u y|) :
    let r := C*(2*L+1 : ℝ)
    ∃ h, Control X w f H h (2*r+C*(2*r)) C ∧ Feasible f h S q L := by
  let r := C*(2*L+1 : ℝ)
  obtain ⟨A,ess,far,cover⟩ := net X w f H (show 0 < r by unfold r; positivity)
  have size : A.card ≤ q*q := by
    by_contra! many
    obtain ⟨B,sub,eq⟩ := exists_subset_card_eq many
    obtain ⟨u,box,gap⟩ := sep B eq.le
    have mono : Monotone (cutHeight X u) := fun _ _ le ↦ (ordered up nn box le).1
    have small := spacing groups (feas u box) card mono B (fun _ h ↦ ess _ (sub h)) (by
      intro x hx y hy ne
      have le := (far x (sub hx) y (sub hy) ne).trans_le (gap x hx y hy)
      have lt := (mul_lt_mul_iff_right₀ pos).mp le
      linarith)
    omega
  obtain ⟨u,box,gap⟩ := sep A (by omega)
  exact ⟨_,⟨fun _ _ le ↦ (ordered up nn box le).1,fun _ _ le ↦ (ordered up nn box le).2,
    fun _ _ hx hy ↦ extend nn pos cover (dist_height nn box) gap hx hy⟩,feas u box⟩

end GroupOptimization.GeneralDeltaIP.AstraPacking.Word.Strips
