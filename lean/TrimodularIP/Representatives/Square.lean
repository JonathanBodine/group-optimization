import TrimodularIP.Representatives.Graph
import TrimodularIP.Representatives.K4Complete

/-!
# The ordinary restriction underlying the square

In Appendix B, keep only the two exchange coordinates at issue. Lemma 4.4
then gives a square parametrization whose four corner rows are necessarily
ordinary. Restricting to the union of its active ordinary positions still
leaves the *entire* ordinary kernel on those positions.
-/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Representatives

open Matrix Finset Function Circuits Sites

variable {ι κ : Type} [Fintype ι] {V : Submodule ℝ (ι → ℝ)}
  {F : κ → ι → ℤ} {a b : κ} {R : Triple →ₗ[ℝ] (ι → ℝ)}

def rowSupport (R : Triple →ₗ[ℝ] (ι → ℝ)) : Set ι :=
  {i | ∃ t, R t i ≠ 0}

/-- A square parametrization after removing the two exchange rows. -/
structure OrdinarySquare (V : Submodule ℝ (ι → ℝ)) (F : κ → ι → ℤ)
    (a b : κ) (R : Triple →ₗ[ℝ] (ι → ℝ)) : Prop where
  onto : LinearMap.range R = inside V (rowSupport R)
  left : ∀ t, realVec (F a) ⬝ᵥ R t = t 0
  right : ∀ t, realVec (F b) ⬝ᵥ R t = t 1
  rows : ∀ i, (∀ t, R t i = 0) ∨
    SignedCopy R i (fun t ↦ t 0) ∨ SignedCopy R i (fun t ↦ t 1) ∨
    SignedCopy R i (fun t ↦ t 2) ∨ SignedCopy R i (fun t ↦ t 2 + t 0) ∨
    SignedCopy R i (fun t ↦ t 2 + t 1) ∨ SignedCopy R i (fun t ↦ t 2 + t 0 + t 1)
  corner00 : ∃ i, SignedCopy R i (fun t ↦ t 2)
  corner10 : ∃ i, SignedCopy R i (fun t ↦ t 2 + t 0)
  corner01 : ∃ i, SignedCopy R i (fun t ↦ t 2 + t 1)
  corner11 : ∃ i, SignedCopy R i (fun t ↦ t 2 + t 0 + t 1)

theorem OrdinarySquare.mem (h : OrdinarySquare V F a b R) (t : Triple) : R t ∈ V :=
  (mem_inside.mp (h.onto ▸ (show R t ∈ LinearMap.range R from ⟨t, rfl⟩) :
    R t ∈ inside V (rowSupport R))).1

theorem OrdinarySquare.param (h : OrdinarySquare V F a b R)
    {z : ι → ℝ} (hz : z ∈ inside V (rowSupport R)) : ∃ t, R t = z :=
  (show z ∈ LinearMap.range R from h.onto.symm ▸ hz)

omit [Fintype ι] in
theorem support_param (R : Triple →ₗ[ℝ] (ι → ℝ)) (t : Triple) :
    support (R t) ⊆ rowSupport R := fun _ hi ↦ ⟨t, hi⟩

def ordinary (P : Triple →ₗ[ℝ] ((ι ⊕ κ) → ℝ)) : Triple →ₗ[ℝ] (ι → ℝ) where
  toFun t i := P t (.inl i)
  map_add' t u := by ext i; simp
  map_smul' r t := by ext i; simp

private theorem extractSquare {B : Set ι} {S : Set (ι ⊕ κ)}
    (ha : Sum.inr a ∈ S) (hb : Sum.inr b ∈ S)
    {P : Triple →ₗ[ℝ] ((ι ⊕ κ) → ℝ)}
    (h : SquareChart (inside (graph (inside V B) (keepForms F {a,b})) S)
      (.inr a) (.inr b) P) :
    rowSupport (ordinary P) ⊆ B ∧ OrdinarySquare V F a b (ordinary P) := by
  classical
  let T := keepForms F {a,b}
  have hm (t : Triple) :
      P t ∈ graph (inside V B) T ∧ support (P t) ⊆ S := by
    apply mem_inside.mp
    rw [← h.onto]
    exact ⟨t, rfl⟩
  have hg (t : Triple) :
      ordinary P t ∈ inside V B ∧ graphMap T (ordinary P t) = P t := by
    obtain ⟨z, hz, he⟩ := graph_mem.mp (hm t).1
    have hz' : ordinary P t = z := funext fun i ↦ (congrFun he (.inl i)).symm
    rw [hz']
    exact ⟨hz, he⟩
  have hs : rowSupport (ordinary P) ⊆ B := by
    rintro i ⟨t, ht⟩
    exact (mem_inside.mp (hg t).1).2 ht
  have hz (j : κ) (hja : j ≠ a) (hjb : j ≠ b) : T j = 0 :=
    hide_of_mem _ (by simp [hja, hjb])
  have corners (f : Triple → ℝ) (he : f ![0,0,1] = 1)
      (hf : ∃ i, SignedCopy P i f) : ∃ i, SignedCopy (ordinary P) i f := by
    obtain ⟨i, hi⟩ := hf
    cases i with
    | inl i => exact ⟨i, hi⟩
    | inr j =>
      have h0 : P ![0,0,1] (.inr j) = 0 := by
        by_cases hja : j = a
        · rw [hja, h.left]; rfl
        by_cases hjb : j = b
        · rw [hjb, h.right]; rfl
        rw [← (hg _).2, graphMap_inr, hz _ hja hjb]
        simp
      rcases hi with hi | hi <;> rw [hi, he] at h0 <;> norm_num at h0
  refine ⟨hs, ?_, ?_, ?_, fun i ↦ h.rows (.inl i),
    corners _ (by norm_num) h.corner00,
    corners _ (by norm_num) h.corner10,
    corners _ (by norm_num) h.corner01,
    corners _ (by norm_num) h.corner11⟩
  · refine le_antisymm ?_ ?_
    · rintro _ ⟨t, rfl⟩
      exact mem_inside.mpr ⟨(mem_inside.mp (hg t).1).1, support_param _ _⟩
    · intro z hz'
      obtain ⟨hmz, hsz⟩ := mem_inside.mp hz'
      have he : graphMap T z ∈ LinearMap.range P := by
        rw [h.onto]
        refine mem_inside.mpr ⟨graphMap_mem T (mem_inside.mpr ⟨hmz, hsz.trans hs⟩), ?_⟩
        rintro (i | j) hi
        · obtain ⟨t, ht⟩ := hsz (show z i ≠ 0 from hi)
          exact (hm t).2 ht
        · by_cases hja : j = a
          · exact hja.symm ▸ ha
          by_cases hjb : j = b
          · exact hjb.symm ▸ hb
          exact False.elim (hi (by rw [graphMap_inr, hz j hja hjb]; simp))
      obtain ⟨t, ht⟩ := he
      exact ⟨t, funext fun i ↦ congrFun ht (.inl i)⟩
  · intro t
    have he : T a = F a := hide_of_notMem _ (by simp)
    rw [← he, ← graphMap_inr, (hg t).2, h.left]
  · intro t
    have he : T b = F b := hide_of_notMem _ (by simp)
    rw [← he, ← graphMap_inr, (hg t).2, h.right]

variable [Fintype κ]

theorem ordinaryRestriction (hG : UnitSpace (graph V F))
    {B : Set ι} {q r : ι → ℤ} (hq : Circuit V q) (hr : Circuit V r)
    (hsq : support q ⊆ B) (hsr : support r ⊆ B)
    (hp : (F a ⬝ᵥ q) * (F b ⬝ᵥ q) = 1)
    (hn : (F a ⬝ᵥ r) * (F b ⬝ᵥ r) = -1) :
    ∃ R, rowSupport R ⊆ B ∧ OrdinarySquare V F a b R := by
  let T := keepForms F {a,b}
  have ha : T a = F a := hide_of_notMem _ (by simp)
  have hb : T b = F b := hide_of_notMem _ (by simp)
  have hT := unit_graph_keep (unit_graph_inside hG B) {a,b}
  obtain ⟨_, h₁, h₂, _, P, h⟩ := squareRestrictionByMinor (a := .inr a) (b := .inr b) hT
    (baseCircuit T (circuit_restrict hq hsq)) (baseCircuit T (circuit_restrict hr hsr))
    (by simpa only [graphVec_inr, ha, hb] using hp)
    (by simpa only [graphVec_inr, ha, hb] using hn)
  exact ⟨ordinary P, extractSquare h₁ h₂ h⟩

end GroupOptimization.TrimodularIP.Representatives
