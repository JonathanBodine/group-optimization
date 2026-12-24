import TrimodularIP.Algorithm.Projection

/-!
# Applying the margin search to labeled coordinates

The two nested searches use different finite row types. Keep the original
row labels at both interfaces, including when labels share a row vector.
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.Margin

open Matrix Finset
open scoped Classical

variable {ι κ ν α : Type} [Fintype ι] [Fintype κ] [Fintype ν]

def toReal (x : ι → ℚ) : ι → ℝ := fun i ↦ (x i : ℝ)

def index (ι : Type) [Fintype ι] := (Fintype.equivFin ι).symm

/-- An explicit LP on variables labeled by ν. The search sees only the
coordinates indexed by ι. -/
structure Display (ι κ ν : Type) where
  A : Matrix κ ν ℚ
  b : κ → ℚ
  coord : ι → ν

def Sound (S : Set (ι → ℝ)) (ok : α → Prop) (c : ι → ℚ) :
    α ⊕ (ι → ℚ) → Prop
  | .inl b => ok b
  | .inr a => (∀ i, |(a i : ℝ)| ≤ 1) ∧ ∀ w ∈ S, (1:ℝ)/2 ≤ toReal a ⬝ᵥ (w - toReal c)

namespace Display

variable (P : Display ι κ ν)

def feasible : Set (ι → ℝ) :=
  {w | ∃ x : ν → ℝ, realMatrix P.A *ᵥ x ≤ toReal P.b ∧ w = x ∘ P.coord}

abbrev shadow : Shadow (Fintype.card ι) where
  m := Fintype.card κ
  n := Fintype.card ν
  A := P.A.submatrix (index κ) (index ν)
  b := P.b ∘ index κ
  coord := (index ν).symm ∘ P.coord ∘ index ι

theorem evaluate (x : ν → ℝ) (i : Fin (Fintype.card κ)) :
    (realMatrix P.shadow.A *ᵥ (x ∘ index ν)) i =
    (realMatrix P.A *ᵥ x) (index κ i) :=
  (index ν).sum_comp fun j ↦ (P.A (index κ i) j : ℝ) * x j

theorem mem_iff (w : ι → ℝ) :
    w ∘ index ι ∈ P.shadow.points ↔ w ∈ P.feasible := by
  constructor
  · rintro ⟨y,hy,he⟩
    let x := y ∘ (index ν).symm
    have eq : x ∘ index ν = y := by ext; simp [x,Function.comp_def]
    refine ⟨x,?_,?_⟩
    · intro j
      obtain ⟨i,rfl⟩ := (index κ).surjective j
      rw [← P.evaluate,eq]
      exact hy i
    · ext j
      obtain ⟨i,rfl⟩ := (index ι).surjective j
      exact congrFun he i
  · rintro ⟨x,hx,rfl⟩
    refine ⟨x ∘ index ν,fun i ↦ ?_,?_⟩
    · rw [P.evaluate]
      exact hx _
    ext
    simp [shadow]

theorem mem_iff' (y : Point (Fintype.card ι)) :
    y ∈ P.shadow.points ↔ y ∘ (index ι).symm ∈ P.feasible := by
  rw [← P.mem_iff]
  simp [Function.comp_def]

def targets (S : Set (ι → ℝ)) : Set (Point (Fintype.card ι)) :=
  {w | w ∘ (index ι).symm ∈ S}

def tabulate (f : (ι → ℚ) → α ⊕ (ι → ℚ)) (u : Query (Fintype.card ι)) :
    Reply (Fintype.card ι) α :=
  (f (u ∘ (index ι).symm)).map id (fun a ↦ a ∘ index ι)

theorem valid {S : Set (ι → ℝ)} {ok : α → Prop}
    {f : (ι → ℚ) → α ⊕ (ι → ℚ)}
    (hf : ∀ c, toReal c ∈ P.feasible → Sound S ok c (f c))
    (u : Query (Fintype.card ι)) (hu : liftQ u ∈ P.shadow.points) :
    Valid (targets S) ok u (1/2) (tabulate f u) := by
  have h := hf (u ∘ (index ι).symm) ((P.mem_iff' _).mp hu)
  unfold tabulate
  cases e : f (u ∘ (index ι).symm) with
  | inl b => rw [e] at h; exact h
  | inr a =>
    rw [e] at h
    refine ⟨fun i ↦ h.1 _,fun w hw ↦ ?_⟩
    refine (h.2 _ hw).trans_eq ?_
    rw [dotProduct, ← (index ι).sum_comp]
    simp [product,toReal]

theorem solvers [Nonempty ι] (h : P.feasible.Nonempty) :
    Nonempty (∀ y, P.shadow.Certificate y) := by
  obtain ⟨w,hw⟩ := h
  exact ⟨fun y ↦ Classical.choice (P.shadow.certificate_exists Fintype.card_pos
    ⟨_,(P.mem_iff w).mpr hw⟩ y)⟩

/-- The underlying search has at most 32 k^4 + 1 queries. -/
def search (solve : ∀ y, P.shadow.Certificate y) (f : (ι → ℚ) → α ⊕ (ι → ℚ)) :
    Option α :=
  walk (ask (fun y ↦ (solve y).reply) (tabulate f)) (32 * (Fintype.card ι)^4 + 1) 0

theorem search_spec [Nonempty ι] {S : Set (ι → ℝ)} {ok : α → Prop}
    (box : ∀ w ∈ P.feasible, ∀ i, 0 ≤ w i ∧ w i ≤ 1) (sub : S ⊆ P.feasible)
    (solve : ∀ y, P.shadow.Certificate y) {f : (ι → ℚ) → α ⊕ (ι → ℚ)}
    (hf : ∀ c, toReal c ∈ P.feasible → Sound S ok c (f c)) :
    match P.search solve f with
    | some b => ok b
    | none => S = ∅ := by
  have hb (w) (hw : w ∈ P.shadow.points) : cube w := by
    intro i
    simpa using box _ ((P.mem_iff' _).mp hw) (index ι i)
  have hh : targets S ⊆ P.shadow.points :=
    fun w hw ↦ (P.mem_iff' w).mpr (sub hw)
  have h := P.shadow.distance_search Fintype.card_pos hb hh solve _ (P.valid hf)
  unfold search
  split
  · rename_i e
    rw [e] at h
    exact h
  · rename_i e
    rw [e] at h
    have he : targets S = ∅ := h
    apply Set.eq_empty_of_forall_notMem
    intro w hw
    have hm : w ∘ index ι ∈ targets S := by simpa [targets,Function.comp_def] using hw
    rw [he] at hm
    exact hm

end Display

end GroupOptimization.TrimodularIP.Margin
