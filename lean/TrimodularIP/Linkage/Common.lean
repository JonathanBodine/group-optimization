import TrimodularIP.Linkage.PairPattern

/-! # A common hit changes along a bounded edge when all summands are free -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Linkage

open Circuits Representatives Sites Sites.Projection Matrix Finset Function
open scoped Classical

variable {ι κ τ : Type} [Fintype ι] {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ r : Fin n → ℤ} {I J S T : Finset ι}
  {x y z d : Fin n → ℝ} {i j a b : ι} {P c : Form n}

variable {k l m : κ} {v e w : Fin n → ℝ} {Q : Form n}


theorem pair_family (hi : i ∈ I) (hj : j ∈ I) (hne : i ≠ j) (h₁ : x ∈ Lifts D I i)
    (h₂ : y ∈ Lifts D I j) : LiftFamily D I (two i j) (two x y) := by
  refine ⟨?_,?_,?_⟩
  · rintro (_|_) <;> simp [two,hi,hj]
  · rintro (_|_) (_|_) <;> simp [two,hne,hne.symm]
  rintro (_|_)
  · exact h₁
  exact h₂

theorem pair_small (hn : NoTwo D I) (i j : ι) :
    NoMulti D I (univ.image (two i j)) := by
  have hc : (univ.image (two i j)).card ≤ 2 := card_image_le.trans (by simp)
  exact small hn (by omega) (fun h ↦ by have := h.1;omega)

omit [Fintype ι] in
theorem Turn.not_free (ht : Turn D I z d) (hf : Free D I P) (hp : P d = -1) :
    ¬ 0 ≤ realMat D *ᵥ d := by
  intro hd
  have := hf d ⟨hd,fun i hi ↦ by rw [mem_kernel.mp ht.kernel i hi];simp [Projection.bit]⟩
  linarith

theorem PairPattern.common (ht : PairPattern D F I P i j x y d e k l m)
    (h : LocalData D F γ I) (hn : NoTwo D I) (hi : i ∈ I) (hj : j ∈ I) (hne : i ≠ j)
    (fk : Free D I (centered F k)) (fl : Free D I (centered F l))
    {q : κ} (hx : centered F q x = 2/3) (hy : centered F q y = 2/3) :
    ∃ w v, Turn D I (∑ t, two x y t) w ∧ Jump D I (two i j) (two x y) v w ∧
      v false ≠ x ∧ v true = y ∧ centered F q w = -1 ∧ Best D I P i (v false) := by
  have hu := pair_family hi hj hne ht.pair.first.1 ht.pair.second.1
  have hp := ht.pattern
  have hs : ∃ w, Turn D I (x+y) w ∧ (¬ 0 ≤ realMat D *ᵥ w) ∧ centered F q w = -1 ∧
      P w = 0 ∧ ∃ a, centered F a y = -1/3 ∧ centered F a w = -1 := by
    rcases hp.decreases h hx hy with he|he
    · exact ⟨d,hp.neighbor.first,hp.neighbor.first.not_free fk hp.kd,he.1,ht.first,k,hp.ky,hp.kd⟩
    exact ⟨e,hp.neighbor.second,hp.neighbor.second.not_free fl hp.le,he.2,ht.second,l,hp.ly,hp.le⟩
  obtain ⟨w,hw,hb,hq,hz,a,ha,ha'⟩ := hs
  have hw' : Turn D I (∑ t, two x y t) w := by simpa [Fintype.sum_bool,two,add_comm] using hw
  obtain ⟨v,hv⟩ := hu.jump h (pair_small hn i j) hw' hb
  have he : v true = y := hv.fixed (t := true) h (show centered F a w < 0 by linarith) ha
  refine ⟨w,v,hw',hv,?_,he,hq,hv.finish.lifts false,fun z hz' ↦ ?_⟩
  · obtain ⟨(_|_),hh⟩ := hv.changed
    · exact hh
    exact (hh he).elim
  rw [hv.flat hz]
  exact ht.pair.first.2 z hz'

end GroupOptimization.TrimodularIP.Linkage
