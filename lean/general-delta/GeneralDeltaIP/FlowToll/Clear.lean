import GeneralDeltaIP.FlowToll.Raw

/-! # Clearing tolls and the walk inequalities with a common scale -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Tolls

open GroupSFM GroupSFM.Machine GroupConstrainedIP Gain GainGraphs
open scoped Classical

open IP NetworkOpt TrimodularIP.Program TrimodularIP.Margin
variable {n e : ℕ} (tail head : Fin e → Fin n) (L : Labelling.{0} e)
    (w : Fin e → ℤ) (a : ℤ)

private theorem walk_eq (ha : 0 < (a : ℚ)) (y : Price n) (l : List (Fin e)) :
    ((l.map fun j ↦ w j * y.den + a * y.num (head j)).sum : ℤ) =
      (a : ℚ) * (y.den : ℚ) *
      (l.map (Toll.arcLength (network tail head L) (priced tail head L w).price.val
        ((scale a).val 0) y.val)).sum := by
  have hp : (0 : ℚ) < y.den := by exact_mod_cast y.pos
  induction l with
  | nil => simp
  | cons j l ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,Int.cast_add,ih,mul_add]
    congr 1
    rw [Toll.arcLength,cost_val,scale_val,Price.val]
    change ((w j * y.den + a * y.num (head j) : ℤ) : ℚ) =
      (a : ℚ) * y.den * (w j / (a : ℚ) + y.num (head j) / (y.den : ℚ))
    push_cast
    field_simp

theorem clear {B : ℕ} (ha : 0 < a) (y : Price n)
    (h : GroupConstrainedIP.Charges (priced tail head L w) ((scale a).val 0) ⊥ B y.val) :
    Charges tail head L w a B y := by
  obtain ⟨⟨nn,budget⟩,ok⟩ := h
  have hp : (0 : ℚ) < y.den := by exact_mod_cast y.pos
  have pos : (0 : ℚ) < a := by exact_mod_cast ha
  refine ⟨fun v ↦ ?_,?_,?_⟩
  · have t := nn v
    rw [Price.val,le_div_iff₀ hp,zero_mul] at t
    exact_mod_cast t
  · unfold Price.val at budget
    rw [← Finset.sum_div,div_le_iff₀ hp] at budget
    exact_mod_cast budget
  intro W closed nz
  have length := ok W closed nz
  have le := le_mul_of_one_le_right (mul_pos pos hp).le length
  have final := le.trans_eq (walk_eq tail head L w a pos y W.arcs).symm
  exact_mod_cast final

variable {m κ c : ℕ}

theorem decode (hc : c ≤ κ) (hm : 2 ≤ m)
    (confine : Wall.PackingGainsAfterDeletion.{0,0,0} m κ)
    (hl : L.m ≤ m) (hw : ∀ j, 0 ≤ w j) (ha : 0 < a) {out : Value}
    (r : Reply tail head L w a m κ out) :
    ∃ (tag : Bool) (payload : Value) (y : Fractions n),
      out = .pair (.bit tag) payload ∧
      (tag = true → payload = .fractions y ∧
        Charges tail head L w a (Ξ₂ m κ) (PriceLP.price y)) ∧
      (tag = false → y = PriceLP.rhs 0 ∧ Robust tail head L w a (Ξ₁ m κ) c) := by
  rcases r with ⟨y,he,hy⟩ | ⟨U,he,hu⟩
  · refine ⟨true,_,y,he,fun _ ↦ ⟨rfl,clear _ _ _ _ _ ha _ ?_⟩,by simp⟩
    rwa [PriceLP.price_val]
  exact ⟨false,_,_,he,by simp,fun _ ↦ ⟨rfl,robust_of_light _ _ _ _ _ m κ hc hm confine hl hw ha U hu⟩⟩

end GroupOptimization.GeneralDeltaIP.Flow.Tolls
