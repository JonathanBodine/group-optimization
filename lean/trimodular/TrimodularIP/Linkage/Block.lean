import TrimodularIP.Linkage.Jump

/-! # A common hit cannot be lost at one endpoint alone

If a direction decreases a shared hit while not decreasing the full cost,
some summand must increase. The two-column minor excludes this summand
at both lifts. Thus both lifts already minimize the cost, even for a
selection initially required to minimize it only on a smaller face. -/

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

variable {k l m : κ} {v e w : Fin n → ℝ} {Q : Form n}


theorem shared_summand (h : LocalData D F γ I) (hx : x ∈ Lifts D I i)
    (hy : y ∈ Lifts D I j) (hp : P = triple F k l m) (h₁ : 1 ≤ P x) (h₂ : 1 ≤ P y) :
    ∃ k l m, P = triple F k l m ∧ centered F k x = 2/3 ∧ centered F k y = 2/3 := by
  obtain ⟨k,l,m,he,hk,hl⟩ := ordered h hx hp h₁
  rcases hits_two h hy he h₂ with e|e
  · exact ⟨_,_,_,he,hk,e⟩
  exact ⟨_,_,_,he.trans (triple.swap _ _ _ _),hl,e⟩

theorem Turn.one (hd : Turn D I z d) (h : LocalData D F γ I)
    (hi : i ∈ I) (hx : x ∈ Lifts D I i) (hb : Below D x z)
    (hp : P = triple F k l m) (hk : centered F k x = 2/3) (h₁ : 1 ≤ P x)
    (he : centered F k d = -1) (hn : 0 ≤ P d) : P x = 1 ∧ P d = 0 := by
  have hle (j : κ) (hj : centered F j x = 2/3) : centered F j d ≤ 0 := by
    have hnot := hd.not_opposite h hi hx hb hk hj he
    rcases hd.ternary h j with e|e|e <;> first | linarith | exact (hnot e).elim
  have hall (j : κ) : centered F j d ≤ 1 := by
    rcases hd.ternary h j with e|e|e <;> linarith
  rw [hp] at hn h₁ ⊢
  simp only [triple,LinearMap.add_apply] at hn h₁ ⊢
  rcases lift_value h hx l with e|e <;> rcases lift_value h hx m with f|f
  · exfalso;linarith [hle _ e,hle _ f]
  · constructor <;> linarith [hle _ e,hall m]
  · constructor <;> linarith [hle _ f,hall l]
  exfalso;linarith

variable [Fintype τ] {u' : τ → Fin n → ℝ}

theorem Jump.block (hj : Jump D I p u u' d) (h : LocalData D F γ I)
    (hd : Turn D I (∑ t, u t) d) (hne : s ≠ t) (ho : Obstruction D F I P)
    (hi : Lower D I P (p s) 1) (ht : Lower D I P (p t) 1)
    (hp : P = triple F k l m) (hx : centered F k (u s) = 2/3) (hy : centered F k (u t) = 2/3)
    (he : centered F k d = -1) (hs : u' s ≠ u s) (ht' : u' t = u t)
    (hopt : P (u s) ≤ P (u' s)) : False := by
  have hn : 0 ≤ P d := le_of_not_gt fun hlt ↦ hopt.not_gt (hj.decrease hlt hs)
  have hit (s) (hh : centered F k (u s) = 2/3) (hb : Lower D I P (p s) 1) :
      Best D I P (p s) (u s) ∧ P d = 0 := by
    have h₁ : 1 ≤ P (u s) := by
      obtain ⟨r,hr,hx⟩ := hj.start.lifts s
      exact hb _ (hx ▸ lift_mem h hr)
    obtain ⟨hx,hz⟩ := hd.one h (hj.start.inside s) (hj.start.lifts s)
      (hj.start.below h s) hp hh h₁ he hn
    exact ⟨⟨hj.start.lifts s,fun y hy ↦ hx.le.trans (hb _ hy)⟩,hz⟩
  obtain ⟨h₁,hz⟩ := hit s hx hi
  have hpair := hj.pair h ho.noTwo hne ho.free h₁ (hit t hy ht).1 hz
  have hh := (masks h ho (hj.start.inside s) (hj.start.inside t) hi ht hp hpair).2.2.1
  have hit' := hh.mpr (ht'.symm ▸ hy)
  have hlt := hj.decrease (show centered F k d < 0 by linarith) hs
  linarith

end GroupOptimization.TrimodularIP.Linkage
