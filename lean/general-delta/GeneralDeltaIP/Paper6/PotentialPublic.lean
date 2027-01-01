import GeneralDeltaIP.Paper6.PotentialTube

/-! # The public coordinates of a system extended by private variables -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Potential

open Finset Matrix Stable Stable.Box
open Stable.Clause (Literal)
open GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

namespace Component

variable (J : Component) (t K : ℕ)

def orig (i : Literal (Fin J.n)) : Literal (Fin (J.n+t)) := (i.1.castAdd t,i.2)

def cut (i : Literal (Fin (J.n+t))) (h : i.1.val < J.n) : Literal (Fin J.n) :=
  (⟨i.1.val,h⟩,i.2)

def publicRows : Panel (J.n+t) where
  unary i := if h : i.1.val < J.n then J.C.upper (J.cut t i h) else K
  pair i j := if h : i.1.val < J.n ∧ j.1.val < J.n then
    let b := J.C.bound (J.cut t i h.1) (J.cut t j h.2)
    if b < 2 * (J.C.k : ℤ) then b else 2*K
    else 2*K
  profit := Fin.append J.w (0 : Fin t → ℤ)

def project {u : ℕ} (z : Fin (J.n+u) → ℤ) (j : Fin J.n) := z (j.castAdd u)

def projected {u : ℕ} (S : Finset (Fin (J.n+u))) :=
  univ.filter fun j : Fin J.n ↦ j.castAdd u ∈ S

theorem public_pay (z : Fin (J.n+t) → ℤ) :
    (J.publicRows t K).pay z = J.w ⬝ᵥ J.project z := by
  simp [Panel.pay,publicRows,dotProduct,Fin.sum_univ_add,project]

theorem public_ok (z : Fin (J.n+t) → ℤ) (bd : Panel.within K z) :
    (J.publicRows t K).ok z ↔ holds J.C (J.project z) := by
  constructor
  · intro h
    constructor
    · intro i
      have b := h.1 (J.orig t i)
      change atLit z (J.orig t i) ≤ _
      simpa [publicRows,orig,cut] using b
    intro i j e
    have ne : (J.orig t i).1 ≠ (J.orig t j).1 :=
      fun h ↦ e.1 (Fin.ext (congrArg (@Fin.val (J.n+t)) h))
    have p := h.2 _ _ ne
    change atLit z (J.orig t i) + atLit z (J.orig t j) ≤ _
    simpa [publicRows,orig,cut,e.2] using p
  intro h
  constructor
  · intro i
    simp only [publicRows]
    split
    · exact h.1 _
    exact bd _
  intro i j ne
  have lim : atLit z i + atLit z j ≤ 2*K := by
    have := bd i
    have := bd j
    omega
  simp only [publicRows]
  split
  · rename_i p
    split
    · rename_i q
      exact h.2 _ _ ⟨fun e ↦ ne (Fin.ext (congrArg (@Fin.val J.n) e)),q⟩
    exact lim
  exact lim

theorem public_colors (S : Finset (Fin (J.n+t))) {b : Fin (J.n+t) → Bool}
    {c : Fin J.n → Bool} (ext : ∀ i, b (i.castAdd t) = c i)
    (col : ∀ i j : Literal (Fin J.n), i.1 ∈ J.projected S → j.1 ∈ J.projected S →
      J.palette.ban i j → (c i.1 == i.2) ≠ (c j.1 == j.2)) :
    (J.publicRows t K).colors K S b := by
  intro i j u v ne eq
  simp only [publicRows]
  split
  · rename_i p
    split
    · rename_i q
      exfalso
      have co := col (J.cut t i p.1) (J.cut t j p.2) (mem_filter.mpr ⟨mem_univ _,u⟩)
        (mem_filter.mpr ⟨mem_univ _,v⟩)
        (.inl ⟨fun e ↦ ne (Fin.ext (congrArg (@Fin.val J.n) e)),q⟩)
      apply co
      rw [← ext,← ext]
      exact eq
    exact le_rfl
  exact le_rfl

end Component

end GroupOptimization.GeneralDeltaIP.Paper.S6.Potential
