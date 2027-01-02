import TrimodularIP.Linkage.Drop

/-! # Agreement of two masks on a minimizing selection -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Linkage

open Circuits Representatives Sites Sites.Projection Matrix Finset Function
open scoped Classical

variable {ι κ τ : Type} [Fintype ι] {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ r : Fin n → ℤ} {I J S T : Finset ι}
  {x y z d : Fin n → ℝ} {i j a b : ι} {P c : Form n}

variable {k l m : κ} {v e : Fin n → ℝ}

theorem triple.swap (F : Matrix κ (Fin n) ℝ) (k l m : κ) :
    triple F k l m = triple F l k m := by unfold triple;rw [add_comm (centered F k)]

theorem triple.last (F : Matrix κ (Fin n) ℝ) (k l m : κ) :
    triple F k l m = triple F k m l := by unfold triple;rw [add_right_comm]

theorem Pair.strong (h : Pair D I P i j x y) (hm : LocalData D F γ I)
    (hi : i ∈ I) (hj : j ∈ I) (hp : P = triple F k l m)
    (hk : centered F k x = 2/3) (hk' : centered F k y = 2/3)
    (hl : centered F l x = 2/3) (hm' : centered F m y = 2/3) :
    Strong D I (centered F k) i := by
  by_contra hn
  have hx := (h.first.mem hm).1
  have hy := (h.second.mem hm).1
  have hu := (down_of_not_strong hm h.first.1 hk hn).up (below_add hx hy)
  obtain ⟨d,hd,he⟩ := hu.at_turn h.corner
  have hv : 0 ≤ realMat D *ᵥ (x+y) := by rw [mulVec_add];exact add_nonneg hx hy
  obtain ⟨e,_,f,_⟩ := hd.rise hm h.optimal hv hp he hi h.first.1 (below_add hx hy) hk hl
  exact hd.not_opposite hm hj h.second.1 (by rw [add_comm];exact below_add hy hx) hk' hm' e f

/-- No two different common masks, including repetitions. -/
def Aligned (F : Matrix κ (Fin n) ℝ) (P : Form n) (x y : Fin n → ℝ) :=
  ∀ k l m, P = triple F k l m →
    centered F k x = 2/3 → centered F k y = 2/3 →
    centered F l x = 2/3 → centered F m y = 2/3 → False

theorem Aligned.swap (h : Aligned F P x y) : Aligned F P y x :=
  fun k l m hp hx hy hl hm ↦ h k m l (hp.trans (triple.last _ _ _ _)) hy hx hm hl

theorem lift_value (h : LocalData D F γ I) (hx : x ∈ Lifts D I i) (k : κ) :
    centered F k x = 2/3 ∨ centered F k x = -1/3 := by
  obtain ⟨r,hr,rfl⟩ := hx
  exact centered_lift h hr k

theorem hits_two (h : LocalData D F γ I) (hx : x ∈ Lifts D I i)
    (hp : P = triple F k l m) (ha : 1 ≤ P x) :
    centered F k x = 2/3 ∨ centered F l x = 2/3 := by
  by_contra! hn
  have hk := (lift_value h hx k).resolve_left hn.1
  have hl := (lift_value h hx l).resolve_left hn.2
  rw [hp] at ha
  simp only [triple,LinearMap.add_apply] at ha
  rcases lift_value h hx m with he|he <;> linarith

theorem Aligned.transfer (h : Aligned F P x y) (hm : LocalData D F γ I)
    (hx : x ∈ Lifts D I i) (hy : y ∈ Lifts D I j)
    (ha : 1 ≤ P x) (hb : 1 ≤ P y)
    (hp : P = triple F k l m) (hk : centered F k x = 2/3) :
    centered F k y = 2/3 := by
  by_contra hn
  have hl := (hits_two hm hy hp hb).resolve_left hn
  have hmp := hp.trans (triple.last _ _ _ _)
  have hm' := (hits_two hm hy hmp hb).resolve_left hn
  have hp' := (hp.trans (triple.swap _ _ _ _))
  rcases hits_two hm hx (hp'.trans (triple.last _ _ _ _)) ha with he | he
  · exact h l k m hp' he hl hk hm'
  exact h m k l (hmp.trans (triple.swap _ _ _ _)) he hm' hk hl

theorem Aligned.one (h : Aligned F P x y) (hm : LocalData D F γ I)
    (hx : x ∈ Lifts D I i) (hy : y ∈ Lifts D I j)
    (ha : 1 ≤ P x) (hb : 1 ≤ P y) (hp : P = triple F k l m) : P x = 1 := by
  have ht : ¬(centered F k x = 2/3 ∧ centered F l x = 2/3 ∧ centered F m x = 2/3) := by
    rintro ⟨e,f,g⟩
    exact h k l m hp e (h.transfer hm hx hy ha hb hp e) f
      (h.transfer hm hx hy ha hb ((hp.trans (triple.last _ _ _ _)).trans (triple.swap _ _ _ _)) g)
  rw [hp] at ha ⊢
  simp only [triple,LinearMap.add_apply] at ha ⊢
  rcases lift_value hm hx k with e|e <;> rcases lift_value hm hx l with f|f <;>
    rcases lift_value hm hx m with g|g
  · exact (ht ⟨e,f,g⟩).elim
  all_goals linarith

end GroupOptimization.TrimodularIP.Linkage
