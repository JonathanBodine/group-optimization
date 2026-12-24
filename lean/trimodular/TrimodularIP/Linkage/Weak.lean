import TrimodularIP.Linkage.Aligned

/-! # Propagating mask agreement across positive sites -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Linkage

open Circuits Representatives Sites Sites.Projection Matrix Finset Function
open scoped Classical

variable {ι κ τ : Type} [Fintype ι] {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ r : Fin n → ℤ} {I J S T : Finset ι}
  {x y z d : Fin n → ℝ} {i j a b : ι} {P c : Form n}

variable {k l m : κ} {v e : Fin n → ℝ}

/-- No summand is a free universal hit. -/
def WeakAt (D : Matrix ι (Fin n) ℤ) (F : Matrix κ (Fin n) ℝ)
    (I : Finset ι) (P : Form n) (i : ι) :=
  ∀ k l m, P = triple F k l m → ¬ Strong D I (centered F k) i

def Agree (D : Matrix ι (Fin n) ℤ) (F : Matrix κ (Fin n) ℝ)
    (I : Finset ι) (P : Form n) (i j : ι) :=
  ∀ x y, Pair D I P i j x y → Aligned F P x y

theorem WeakAt.agree (h : WeakAt D F I P i) (hm : LocalData D F γ I)
    (hi : i ∈ I) (hj : j ∈ I) : Agree D F I P i j :=
  fun _ _ hp k l m he hk hk' hl hm' ↦ h k l m he (hp.strong hm hi hj he hk hk' hl hm')

theorem Agree.swap (h : Agree D F I P i j) : Agree D F I P j i :=
  fun _ _ hp ↦ (h _ _ hp.swap).swap

theorem missing_best (h : LocalData D F γ I) (hi : Lower D I P i 1)
    (hp : P = triple F k l m) (hx : x ∈ Lifts D I i) (hk : centered F k x ≠ 2/3) :
    Best D I P i x := by
  refine ⟨hx,fun y hy ↦ le_trans ?_ (hi _ hy)⟩
  have he := (lift_value h hx k).resolve_left hk
  rw [hp]
  simp only [triple,LinearMap.add_apply]
  rcases lift_value h hx l with e|e <;> rcases lift_value h hx m with f|f <;> linarith

theorem Agree.strong (ha : Agree D F I P i j) (h : LocalData D F γ I)
    (hn : NoTwo D I) (hf : Free D I P) (hi : i ∈ I) (hj : j ∈ I) (hne : i ≠ j)
    (h₁ : Lower D I P i 1) (h₂ : Lower D I P j 1)
    (hp : P = triple F k l m) (hs : Strong D I (centered F k) i) :
    Strong D I (centered F k) j := by
  refine ⟨hs.1,fun r hr ↦ ?_⟩
  by_contra he
  have hbest := missing_best h h₂ hp (x := realVec r) ⟨r,hr,rfl⟩ he
  obtain ⟨x,hx⟩ := choosePair h hn hf hj hi hne.symm hbest
  have hm : centered F k x = 2/3 := by
    obtain ⟨s,hs',rfl⟩ := hx.second.1
    exact hs.2 s hs'
  exact he ((ha _ _ hx.swap).transfer h hx.second.1 hx.first.1
    (h₁ _ (hx.second.mem h)) (h₂ _ (hx.first.mem h)) hp hm)

theorem single (hs : Strong D I (centered F k) i) (ht : Strong D I (centered F k) j) :
    Single D F I {i,j} := by
  refine ⟨k,hs.1,fun l hl ↦ ?_⟩
  simp only [mem_insert,mem_singleton] at hl
  rcases hl with rfl|rfl
  · exact hs.2
  exact ht.2

theorem no_single (h : LocalData D F γ I) (hn : NoTwo D I) (hf : Free D I P)
    (hi : i ∈ I) (hj : j ∈ I) (hne : i ≠ j) (h₁ : Lower D I P i 1) (h₂ : Lower D I P j 1)
    (hs : ¬ Single D F I {i,j}) : WeakAt D F I P i := by
  have ha : Agree D F I P i j := by
    intro x y hp k l m he hk hk' hl hm
    exact hs (single (hp.strong h hi hj he hk hk' hl hm)
      (hp.swap.strong h hj hi (he.trans (triple.last _ _ _ _)) hk' hk hm hl))
  intro k l m hp hk
  exact hs (single hk (ha.strong h hn hf hi hj hne h₁ h₂ hp hk))

theorem WeakAt.propagate (hw : WeakAt D F I P i) (h : LocalData D F γ I)
    (hn : NoTwo D I) (hf : Free D I P) (hi : i ∈ I) (hj : j ∈ I)
    (h₁ : Lower D I P i 1) (h₂ : Lower D I P j 1) : WeakAt D F I P j := by
  by_cases he : j = i
  · exact he.symm ▸ hw
  intro k l m hp hk
  exact hw k l m hp ((hw.agree h hi hj).swap.strong h hn hf hj hi he h₂ h₁ hp hk)

end GroupOptimization.TrimodularIP.Linkage
