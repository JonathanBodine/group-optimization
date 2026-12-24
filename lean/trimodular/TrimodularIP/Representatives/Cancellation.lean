import TrimodularIP.Representatives.CornerShifts

/-!
# Unambiguous sign ratio on a balanced set, Lemma 4.5

Here V denotes a single working component. The numerical consequences
of Lemma 4.3 used in the proof are bundled as ExchangeControl. In the
three-color case the third color row represents the character modulo three.
-/

set_option autoImplicit false

namespace GroupOptimization.TrimodularIP.Representatives

open Matrix Finset Function Circuits Sites

variable {ι κ : Type} [Fintype ι] [Fintype κ]
  {V : Submodule ℝ (ι → ℝ)} {F : κ → ι → ℤ} {a b : κ}
  {q r h : ι → ℤ} {p : ℕ} {B : Set ι} {R : Triple →ₗ[ℝ] (ι → ℝ)}

private theorem noSquare (hV : UnitSpace V) (hconn : CircuitConnected V)
    (hc : ExchangeControl V F p h)
    (hw : ∃ v : ι → ℤ, realVec v ∈ V ∧ ¬ (p : ℤ) ∣ h ⬝ᵥ v)
    (hab : a ≠ b) (hs : OrdinarySquare V F a b R)
    (hn : Balanced V p h (rowSupport R)) : False := by
  obtain ⟨hp, hvert⟩ := squareValue hc hab hs hn
  subst p
  have hd : ∃ z ∈ V, ∃ i ∈ rowSupport R, z i ≠ 0 := by
    obtain ⟨i, hi⟩ := exists_coord hs.plus.elementary.ne
    exact ⟨_, hs.plus.elementary.mem, i, hs.point_support _ _ _ (by simpa using hi), hi⟩
  obtain ⟨u, hu, hu', hproj, hout⟩ := chargedProjection hV hconn hd (p := 3) (by decide) hn hw
  apply hout
  apply Fiber.zeroExtension (F := F) (a := a) (b := b) (h := h)
  refine ⟨hs, hu, hproj, hvert, ?_⟩
  intro x y z hq
  have hd' : ¬ (3 : ℤ) ∣ h ⬝ᵥ (u + point R x y z) := by
    intro he
    rw [dotProduct_add] at he
    apply hu'
    have hdv := hn _ (hs.point_mem x y z) (hs.point_support _ _ _)
    norm_num at hdv ⊢
    exact (dvd_add_left hdv).mp he
  constructor
  · by_contra! hne
    have ha : F a ⬝ᵥ (u + point R x y z) ≠ 0 := by
      rw [dotProduct_add, hs.left_point]
      exact hne.1
    have hb : F b ⬝ᵥ (u + point R x y z) ≠ 0 := by
      rw [dotProduct_add, hs.right_point]
      exact hne.2
    exact hd' (by rw [hc.pair_zero rfl hq hab ha hb]; exact dvd_zero _)
  · have bound := abs_le.mp (hc.three rfl _ hq).1
    rw [abs_le]
    constructor <;> omega

private theorem noOpposite (hV : UnitSpace V) (hconn : CircuitConnected V)
    (hc : ExchangeControl V F p h)
    (hw : ∃ v : ι → ℤ, realVec v ∈ V ∧ ¬ (p : ℤ) ∣ h ⬝ᵥ v)
    (hn : Balanced V p h B) (hab : a ≠ b)
    (hq : Circuit V q) (hr : Circuit V r)
    (hsq : support q ⊆ B) (hsr : support r ⊆ B)
    (hp : (F a ⬝ᵥ q) * (F b ⬝ᵥ q) = 1)
    (hm : (F a ⬝ᵥ r) * (F b ⬝ᵥ r) = -1) : False := by
  obtain ⟨_, hsub, hs⟩ := ordinaryRestriction hc.graphTU hq hr hsq hsr hp hm
  exact noSquare hV hconn hc hw hab hs (fun _ hv hv' ↦ hn _ hv (hv'.trans hsub))

theorem formSign (hG : UnitSpace (graph V F)) (hq : Circuit V q) (ha : F a ⬝ᵥ q ≠ 0) :
    F a ⬝ᵥ q = 1 ∨ F a ⬝ᵥ q = -1 := by
  have := abs_le.mp (form_bound hG hq a)
  omega

/-- Lemma 4.5. On a balanced subset of a working component, all signed
ordinary circuits seeing both exchange forms give the very same product. -/
theorem unambiguousSignRatio (hV : UnitSpace V) (hconn : CircuitConnected V)
    (hc : ExchangeControl V F p h)
    (hw : ∃ v : ι → ℤ, realVec v ∈ V ∧ ¬ (p : ℤ) ∣ h ⬝ᵥ v)
    (hn : Balanced V p h B) (hq : Circuit V q) (hr : Circuit V r)
    (hsq : support q ⊆ B) (hsr : support r ⊆ B)
    (haq : F a ⬝ᵥ q ≠ 0) (hbq : F b ⬝ᵥ q ≠ 0)
    (har : F a ⬝ᵥ r ≠ 0) (hbr : F b ⬝ᵥ r ≠ 0) :
    (F a ⬝ᵥ q) * (F b ⬝ᵥ q) = (F a ⬝ᵥ r) * (F b ⬝ᵥ r) := by
  have prod {v : ι → ℤ} (hv : Circuit V v) (ha : F a ⬝ᵥ v ≠ 0) (hb : F b ⬝ᵥ v ≠ 0) :
      (F a ⬝ᵥ v) * (F b ⬝ᵥ v) = 1 ∨ (F a ⬝ᵥ v) * (F b ⬝ᵥ v) = -1 := by
    rcases formSign hc.graphTU hv ha with e | e <;>
      rcases formSign hc.graphTU hv hb with e' | e' <;> simp [e, e']
  by_cases hab : a = b
  · subst b
    rcases formSign hc.graphTU hq haq with e | e <;>
      rcases formSign hc.graphTU hr har with e' | e' <;> simp [e, e']
  rcases prod hq haq hbq with eq | eq <;> rcases prod hr har hbr with er | er
  · exact eq.trans er.symm
  · exact (noOpposite hV hconn hc hw hn hab hq hr hsq hsr eq er).elim
  · exact (noOpposite hV hconn hc hw hn hab hr hq hsr hsq er eq).elim
  · exact eq.trans er.symm

end GroupOptimization.TrimodularIP.Representatives
