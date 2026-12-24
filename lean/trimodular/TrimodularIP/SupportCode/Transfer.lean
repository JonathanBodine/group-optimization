import TrimodularIP.SupportCode.Tight
import TrimodularIP.Algorithm.PositionCost

/-! # Inclusion-minimal optimal row sets give independent integral certificates -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.UnitBox.SupportCode

open Matrix Finset Function Circuits Polyhedra IP GroupConstrainedIP Certificates GroupSFM
open GroupSFM.Machine Representatives
open scoped Classical


open TrimodularIP.Positive Sites
variable {m n K : ℕ} {X : UnitBox (Fin m) n} {v u : Vec ℝ n} {B : Mat ℤ n n}
  {D : Matrix (X.Tight v) (Fin n) ℤ} {p : ℤ} {w H : Vec ℤ n}
  {r : Vec ℤ m} {x : Vec ℚ m} {a : Vec ℝ m} {b : X.Tight v → ℤ}

theorem selected_close (h : X.Coordinates v B D w p) (ht : ChartTest B v w p H) (hu : X.Feasible u)
    (hx : 0 ≤ x) (he : LP.toReal x ∘ (Subtype.val : X.Tight v → Fin m) =
      realMat D *ᵥ coordinatesOf B v u)
    (ha : ∀ y : Vec ℤ n, (r ∘ Subtype.val) ⬝ᵥ (D *ᵥ y) ≡ H ⬝ᵥ y [ZMOD p])
    (hb : cost (realVec (r ∘ Subtype.val)) (realMat D *ᵥ coordinatesOf B v u) ≤ (K : ℝ)) :
    ∃ μ, X.CloseRows u K (chosen (Pad.matrix D) r x) p μ := by
  let A := Pad.matrix D
  let J := chosen A r x
  let t := (Subtype.val : X.Tight v → Fin m)
  have hy : 0 ≤ LP.toReal x := by rw [← LP.real_zero,LP.cast_le]; exact hx
  have hi : (optimum A r x : ℝ) ≤ (K : ℝ) := by
    have hi := (initial hx A r).2 (pad (realVec (r ∘ t))) (by
      intro z; unfold A; rw [pad_eval,padded_eval]; rfl)
    rw [pad_cost,he] at hi
    exact hi.trans hb
  obtain ⟨⟨a,hs,heq,hc⟩,hmin⟩ := minimal hx A r
  have eq (z) (hz : z ∈ columns D) : (a ∘ t) ⬝ᵥ z = realVec (r ∘ t) ⬝ᵥ z := by
    obtain ⟨y,rfl⟩ := hz
    have hh := heq y
    unfold A at hh
    rw [padded_eval,padded_eval] at hh
    exact hh
  have hint : IntegralOn (columns D) (a ∘ t) := fun g hg ↦ by
    rw [eq _ hg]; exact integral_row _ (r ∘ t) g hg
  obtain ⟨b,hcon,hrep,hind,hl⟩ := integralSignedMinimum (UnitSpace.of_columns h.tu) hint (h.bounds hu).1
  have less := hl _ (Conforms.refl _) (fun _ _ ↦ rfl)
  have hcost := restrict_cost (X:=X) (v:=v) a hy
  rw [he] at hcost
  have bcost := less.trans (hcost.trans hc)
  have bform z hz := (hrep z hz).trans (eq z hz)
  have hbS : selected b ⊆ J := by
    intro j hj
    change j ∈ (selected b : Set (Fin m)) at hj
    rw [selected_indices] at hj
    obtain ⟨⟨i,hi⟩,rfl⟩ := hj
    apply hs
    intro hz
    have hz' := (hcon i).1 hz
    exact hi (by simpa using hz')
  have hbJ : selected b = chosen (Pad.matrix D) r x := by
    refine hmin _ hbS ⟨pad (realVec b),pad_support b,?_,?_⟩
    · intro y
      unfold A
      rw [pad_eval,padded_eval]
      exact bform _ ⟨y,rfl⟩
    rw [pad_cost,he]; exact bcost
  rw [← hbJ]
  refine ⟨_,CloseRows.of_independent h ht hu hind ?_ (bcost.trans hi)⟩
  intro y
  have hm : realVec (D *ᵥ y) ∈ columns D := by rw [realVec_mulVec]; exact ⟨_,rfl⟩
  have e := bform _ hm
  rw [realVec_dot,realVec_dot] at e
  rw [Int.cast_injective (α := ℝ) e]
  exact ha y

end GroupOptimization.TrimodularIP.UnitBox.SupportCode
