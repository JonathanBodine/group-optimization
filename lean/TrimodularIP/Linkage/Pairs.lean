import TrimodularIP.Sites.Certificates
import TrimodularIP.Linkage.Border

/-! # Pair certificates evaluated on prescribed lifts -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Linkage

open Circuits Representatives Sites Sites.Projection Matrix Finset Function
open scoped Classical

variable {ι κ τ : Type} [Fintype ι] {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ r : Fin n → ℤ} {I J S T : Finset ι}
  {x y z d : Fin n → ℝ} {i j a b : ι} {P c : Form n}

variable {p : τ → ι} {u : τ → Fin n → ℝ} {B : Set ι} {w : B → Fin n → ℝ}
  {s t : τ} {K : Finset τ}

variable [Fintype κ]

omit [Fintype κ] in
theorem common_hit (h : LocalData D F γ I)
    (ha : IsLift D I i r) {q} (hb : IsLift D I j q)
    (hp : UnitForm D F P) (hu : 1 ≤ P (realVec r)) (hv : 1 ≤ P (realVec q)) :
    (∃ l, position D l (realVec r) = 1 ∧ position D l (realVec q) = 1) ∨
    ∃ l, centered F l (realVec r) = 2/3 ∧ centered F l (realVec q) = 2/3 := by
  rcases hp with ⟨l,rfl⟩|⟨l,k,rfl⟩|⟨l,k,m,rfl⟩
  · left
    refine ⟨l,le_antisymm ?_ hu,le_antisymm ?_ hv⟩
    · rw [position_apply,← realVec_mulVec];rcases ha.1.binary h.rows.tu l with he|he <;> simp [he]
    rw [position_apply,← realVec_mulVec];rcases hb.1.binary h.rows.tu l with he|he <;> simp [he]
  · right
    simp only [LinearMap.sub_apply] at hu hv
    refine ⟨l,?_,?_⟩
    · rcases centered_lift h ha l with he|he
      · exact he
      rcases centered_lift h ha k with hk|hk <;> linarith
    rcases centered_lift h hb l with he|he
    · exact he
    rcases centered_lift h hb k with hk|hk <;> linarith
  right
  simp only [LinearMap.add_apply] at hu hv
  by_contra! hn
  have hd (j : κ) : centered F j (realVec r) + centered F j (realVec q) ≤ 1/3 := by
    rcases centered_lift h ha j with e|e
    · have hv' := (centered_lift h hb j).resolve_left (hn _ e)
      linarith
    rcases centered_lift h hb j with f|f <;> linarith
  linarith [hd l,hd k,hd m]

theorem LiftFamily.coverPair (hu : LiftFamily D I p u) (h : LocalData D F γ I)
    (hx : Excludes D F γ) (hne : s ≠ t) :
    (∃ l, position D l (u s) = 1 ∧ position D l (u t) = 1) ∨
    ∃ l, centered F l (u s) = 2/3 ∧ centered F l (u t) = 2/3 := by
  obtain ⟨r,hr,er⟩ := hu.lifts s
  obtain ⟨q,hq,eq⟩ := hu.lifts t
  rw [← er,← eq]
  rcases certificates h hx (hu.inside s) (hu.inside t) (hu.distinct.ne hne)
    with ⟨l,_,hl⟩|⟨P,hp,_,hl⟩
  · exact .inr ⟨l,hl _ (by simp) _ hr,hl _ (by simp) _ hq⟩
  exact common_hit h hr hq hp (hl _ (by simp) _ (lift_mem h hr))
    (hl _ (by simp) _ (lift_mem h hq))

end GroupOptimization.TrimodularIP.Linkage
