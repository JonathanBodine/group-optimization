import TrimodularIP.Algorithm.ChargedLabel
import TrimodularIP.Algorithm.PriceRows

/-!
# The separation query of the inner search

One optimum for each nonzero residue class. If neither class yields a
cheap vector, doubling the query prices makes the representative theorem
applicable. Its cost bound gives the integer parameter 2340 T.
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.UnitBox

open Circuits Matrix Margin
open scoped Classical

variable {ι κ δ : Type} [Fintype ι] [Fintype δ] {n T : ℕ}
  {X : UnitBox ι n} {u v : Fin n → ℝ} {ℓ γ w : Fin n → ℤ} {t : ℤ}
  {B : Matrix (Fin n) (Fin n) ℤ}

/-- The branch of the probe ending with the outer answer. -/
theorem Coordinates.expensive (hs : Representatives.RepresentativeFromSplit)
    (hf : Full X.Q) (hminor : ∀ f : Fin n → ι, |(X.Q.submatrix f id).det| ≤ 3)
    {D : Matrix (X.Tight v) (Fin n) ℤ} (h : X.Coordinates v B D w 3)
    (ht : ChartTest B v w 3 γ) (hu : X.Feasible u)
    {F : Matrix κ (Fin n) ℝ} (hm : MassRows D F γ)
    {c : X.Tight v → ℝ} (hc : 0 ≤ c)
    (hbudget : c ⬝ᵥ (realMat D *ᵥ coordinatesOf B v u) ≤ (T : ℝ))
    (hbig : ∀ y, ¬CheapBinary D γ c y) (ℓ : Fin n → ℤ) (t : ℤ) :
    ∃ b, X.PointOrCut u ℓ t b := by
  have hb : 1170 * (((2:ℝ) • c) ⬝ᵥ (realMat D *ᵥ coordinatesOf B v u)) ≤
      ((2340*T : ℕ) : ℝ) := by
    rw [smul_dotProduct,smul_eq_mul,Nat.cast_mul,Nat.cast_ofNat]
    linarith
  obtain ⟨J,μ,hr⟩ := Coordinates.rows_three hs h ht hu hm
    (smul_nonneg (by norm_num : (0:ℝ) ≤ 2) hc) (cover_of_not_cheap h.tu hbig) hb
  exact hr.search hf hminor ℓ t

abbrev Outer (ι : Type) (n : ℕ) := (Fin n → ℤ) ⊕ (ι → ℤ)

abbrev LabelCalls (δ : Type) (n : ℕ) := (δ → ℚ) → ℤ → Option (Fin n → ℤ)

variable {D : Matrix δ (Fin n) ℤ} {F : Matrix κ (Fin n) ℝ} {z : Fin n → ℝ}

def GoodCalls (D : Matrix δ (Fin n) ℤ) (γ : Fin n → ℤ) (solve : LabelCalls δ n) :=
  ∀ a j, (innerLabel D γ j).Answer (toReal a) (solve a j)

theorem calls_exist (hd : HasIdentityRows D) (γ : Fin n → ℤ) :
    ∃ solve, GoodCalls D γ solve := by
  choose f hf using fun (a : δ → ℚ) (j : ℤ) ↦
    (innerLabel D γ j).answer_exists hd (toReal a)
  exact ⟨f,hf⟩

def probe (D : Matrix δ (Fin n) ℤ) (solve : LabelCalls δ n)
    (fallback : (δ → ℚ) → Outer ι n) (a : δ → ℚ) : Outer ι n ⊕ (δ → ℚ) :=
  match nonzeroSearch D (toReal a) (solve a 1) (solve a 2) with
  | some y => .inr (fun i ↦ ((D *ᵥ y) i : ℚ))
  | none => .inl (fallback a)

theorem probe_spec (hm : MassRows D F γ) {x : δ → ℚ} (hx : toReal x = realMat D *ᵥ z)
    {solve} (hs : GoodCalls D γ solve) {fallback : (δ → ℚ) → Outer ι n}
    (hb : ∀ a, 0 ≤ toReal a → toReal a ⬝ᵥ (realMat D *ᵥ z) ≤ (T : ℝ) →
      (∀ y, ¬CheapBinary D γ (toReal a) y) → X.PointOrCut u ℓ t (fallback a))
    (a) (ha : toReal a ∈ (priceDisplay x T).feasible) :
    Sound {c | Prices D γ z T c} (X.PointOrCut u ℓ t) a (probe D solve fallback a) := by
  have hh := nonzeroSearch_spec (hs a 1) (hs a 2)
  unfold probe
  cases e : nonzeroSearch D (toReal a) (solve a 1) (solve a 2) with
  | some y =>
    rw [e] at hh
    exact CheapBinary.sound hh hm
  | none =>
    rw [e] at hh
    obtain ⟨hn,_,hc⟩ := (priceDisplay_iff x).mp ha
    rw [hx] at hc
    exact hb a hn hc hh

theorem probe_exists (hs : Representatives.RepresentativeFromSplit)
    (hf : Full X.Q) (hminor : ∀ f : Fin n → ι, |(X.Q.submatrix f id).det| ≤ 3)
    {D : Matrix (X.Tight v) (Fin n) ℤ} (h : X.Coordinates v B D w 3)
    (ht : ChartTest B v w 3 γ) (hu : X.Feasible u)
    {F : Matrix κ (Fin n) ℝ} (hm : MassRows D F γ)
    {x : X.Tight v → ℚ} (hx : toReal x = realMat D *ᵥ coordinatesOf B v u)
    (T : ℕ) (ℓ : Fin n → ℤ) (t : ℤ) :
    ∃ solve fallback, GoodCalls D γ solve ∧
      ∀ a, toReal a ∈ (priceDisplay x T).feasible →
        Sound {c | Prices D γ (coordinatesOf B v u) T c} (X.PointOrCut u ℓ t) a
          (probe D solve fallback a) := by
  obtain ⟨solve,hsolve⟩ := calls_exist h.identity γ
  have haux (a : X.Tight v → ℚ) : ∃ b, 0 ≤ toReal a →
      toReal a ⬝ᵥ (realMat D *ᵥ coordinatesOf B v u) ≤ (T : ℝ) →
      (∀ y, ¬CheapBinary D γ (toReal a) y) → X.PointOrCut u ℓ t b := by
    by_cases hh : 0 ≤ toReal a ∧
        toReal a ⬝ᵥ (realMat D *ᵥ coordinatesOf B v u) ≤ (T : ℝ) ∧
        ∀ y, ¬CheapBinary D γ (toReal a) y
    · obtain ⟨b,hb⟩ := Coordinates.expensive hs hf hminor h ht hu hm hh.1 hh.2.1 hh.2.2 ℓ t
      exact ⟨b,fun _ _ _ ↦ hb⟩
    exact ⟨.inl 0,fun h1 h2 h3 ↦ (hh ⟨h1,h2,h3⟩).elim⟩
  choose f hf' using haux
  exact ⟨solve,f,hsolve,probe_spec hm hx hsolve hf'⟩

end GroupOptimization.TrimodularIP.UnitBox
