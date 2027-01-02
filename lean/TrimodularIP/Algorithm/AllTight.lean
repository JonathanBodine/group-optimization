import TrimodularIP.Algorithm.LabelChart

/-!
# The direct all-tight branch and early rejections of Lemma 3.5
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.UnitBox

open Matrix Circuits
open scoped Classical

variable {ι : Type} [Fintype ι] {n : ℕ} {X : UnitBox ι n} {u v : Fin n → ℝ}
  {B : Matrix (Fin n) (Fin n) ℤ} {D : Matrix (X.Tight v) (Fin n) ℤ}
  {w H y ℓ : Fin n → ℤ} {p t : ℤ} {b : X.Tight v → ℝ}

def gap (ℓ : Fin n → ℤ) (t : ℤ) (v : Fin n → ℝ) := realVec ℓ ⬝ᵥ v - (t : ℝ)

omit [Fintype ι] in
theorem Qualifies.real {x : Fin n → ℤ} (hx : X.Qualifies ℓ t x) :
    (t : ℝ) ≤ realVec ℓ ⬝ᵥ realVec x := by
  rw [← cast_dot_chart]
  exact_mod_cast hx.2

theorem OptimalPrices.gap_bound (hb : X.OptimalPrices v ℓ b)
    (h : X.Coordinates v B D w p) (hu : X.Feasible u) (ht : (t : ℝ) ≤ realVec ℓ ⬝ᵥ u) :
    b ⬝ᵥ (realMat D *ᵥ coordinatesOf B v u) ≤ gap ℓ t v := by
  rw [hb.coordinates h hu.2,gap]
  exact sub_le_sub_left ht _

theorem label_bound (hb : X.OptimalPrices v ℓ b) (h : X.Coordinates v B D w p)
    {x : Fin n → ℤ} (hx : X.Qualifies ℓ t x) :
    b ⬝ᵥ realVec (D *ᵥ (B *ᵥ x - w)) ≤ gap ℓ t v := by
  rw [realVec_mulVec,← h.integral]
  exact hb.gap_bound h hx.1 hx.real

theorem qualified_of_label (hb : X.OptimalPrices v ℓ b) (h : X.Coordinates v B D w p)
    (ht : ChartTest B v w p H) (hy : (X.vertexLabel v D w H p).Feasible y)
    (hcost : b ⬝ᵥ realVec (D *ᵥ y) ≤ gap ℓ t v)
    (hf : X.Feasible (pointAt B v (realVec y))) : ∃ x, X.Qualifies ℓ t x := by
  obtain ⟨x,hx⟩ : IntegralPoint (pointAt B v (realVec y)) := (ht.test y).mpr hy.residue
  refine ⟨x,by rw [hx]; exact hf,?_⟩
  have he := hb.coordinates h hf.2
  rw [h.coordinates_at,← realVec_mulVec,← hx,← cast_dot_chart] at he
  unfold gap at hcost
  exact_mod_cast (show (t : ℝ) ≤ ((ℓ ⬝ᵥ x : ℤ) : ℝ) by linarith)

def UnderGap (D : Matrix (X.Tight v) (Fin n) ℤ) (b : X.Tight v → ℝ)
    (ℓ : Fin n → ℤ) (t : ℤ) : Option (Fin n → ℤ) → Prop
  | some y => b ⬝ᵥ realVec (D *ᵥ y) ≤ gap ℓ t v
  | none => False

theorem underGap_of_qualified (hv : X.Feasible v) (hb : X.OptimalPrices v ℓ b)
    (h : X.Coordinates v B D w p) (ht : ChartTest B v w p H)
    {o} (ho : (X.vertexLabel v D w H p).Answer b o) {x} (hx : X.Qualifies ℓ t x) :
    UnderGap D b ℓ t o := by
  have hy := h.vertex_feasible ht hv hx.1
  cases o with
  | none => exact (ho _ hy).elim
  | some y => exact (ho.2 _ hy).1.trans (label_bound hb h hx)

theorem all_tight (hv : X.Feasible v) (hb : X.OptimalPrices v ℓ b)
    (h : X.Coordinates v B D w p) (ht : ChartTest B v w p H)
    (hl : ¬ Nonempty (X.Loose v))
    {o} (ho : (X.vertexLabel v D w H p).Answer b o) :
    UnderGap D b ℓ t o ↔ ∃ x, X.Qualifies ℓ t x := by
  constructor
  · intro ha
    cases o with
    | none => exact False.elim ha
    | some y =>
      exact qualified_of_label hb h ht ho.1 ha (h.of_vertex_label hv ho.1 (fun i ↦ (hl ⟨i⟩).elim))
  · rintro ⟨x,hx⟩
    exact underGap_of_qualified hv hb h ht ho hx

end GroupOptimization.TrimodularIP.UnitBox
