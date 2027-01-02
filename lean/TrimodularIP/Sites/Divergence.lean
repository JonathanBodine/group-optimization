import TrimodularIP.Sites.PhysicalSites

/-! # Divergence of the global minimum (§5, sub:origin)

A uniform upper bound on globally minimizing systems bounds the initial
number of charged summands. All constants here are explicit.
-/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Sites

open Circuits Representatives Matrix Finset Function
open scoped Classical

variable {ι : Type} [Fintype ι] {V : Submodule ℝ (ι → ℝ)}

namespace Projection

variable {κ : Type} {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ f H Y : Fin n → ℤ} {I J : Finset ι}
  {M η : ℝ}

variable {S U : Finset ι} {i j : ι} {r : Fin n → ℤ} {x y : Fin n → ℝ}

variable [Fintype κ] {q t : Index ι κ → ℤ} {P : Form n}

open GroupOptimization.TrimodularIP.Positive

variable {v d : Fin n → ℝ} {p l : ι} {a : ι ⊕ κ} {z : ι ⊕ κ → ℤ}

variable {h : LocalData D F γ I} {u w : ι → ℝ}

variable {ι' κ' : Type} [Fintype ι'] [Fintype κ']
  {D' : Matrix ι' (Fin n) ℤ} {F' : Matrix κ' (Fin n) ℝ}
  {γ' : Fin n → ℤ} {I' : Finset ι'} {μ : Fin n → ℝ}

theorem Global.card_le (G : Global h μ) :
    (I.card:ℝ) ≤ 78 * wt D I μ := by
  have he := sum_le_sum (s := I) (fun i _ ↦ G.common.position i)
  rw [sum_const,nsmul_eq_mul] at he
  rw [wt_eval]
  linarith

def initialBound (W : ℝ) := thinBound (3 * Modular.cost ⌈78 * W⌉₊) 1

theorem divergence (h : LocalData D F γ I) (hex : Excludes D F γ)
    (hmin : Minimizes D γ Y I) (hy : ∀ i, 1 ≤ (D *ᵥ Y) i)
    (c : Change D F D' F' v) (h' : LocalData D' F' γ' I')
    (G : Global h' x) (he : c.point x = initial Y)
    {W : ℝ} (hW : wt D' I' x ≤ W) :
    (I.card:ℝ) < initialBound W := by
  obtain ⟨X,B,o,g⟩ := physical_exists h.rows
  obtain ⟨K,a,hcard,hi,hd⟩ := c.physicalDependence g h.rows h'
  have hx : InQ3 D F (initial Y) := by
    rw [← he]
    exact (c.box _).mp G.common.feasible
  have hs : I'.card ≤ ⌈78 * W⌉₊ := by
    exact_mod_cast (show (I'.card:ℝ) ≤ (⌈78 * W⌉₊:ℝ) from le_trans
      (by linarith [G.card_le] : (I'.card:ℝ) ≤ 78 * W) (Nat.le_ceil _))
  exact Modular.bound g h hex (.inr rfl) hi hd hx hmin hy (hcard.trans_le hs)

def UniformGlobal : Prop :=
  ∃ W : ℝ, ∀ {ι κ : Type} [Fintype ι] [Fintype κ] {n : ℕ}
    {D : Matrix ι (Fin n) ℤ} {F : Matrix κ (Fin n) ℝ} {γ : Fin n → ℤ} {I : Finset ι}
    {μ : Fin n → ℝ} (h : LocalData D F γ I), Global h μ → wt D I μ ≤ W

theorem integral_of_global (hb : UniformGlobal) : IntegralDecompositions := by
  obtain ⟨W,hW⟩ := hb
  apply integral_of_active (R := ⌈13 * initialBound W⌉₊)
  intro ι κ _ _ n D F γ hm Y hy hf hex _ l hl he
  obtain ⟨I,h,hmin⟩ := site_minimum hm hex hy
  obtain ⟨ι',κ',fi,fk,D',F',γ',v,c,x,I',h',hc,G⟩ :=
    global_exists h hex (initial_common hm hy hf)
  have hs := divergence h hex hmin (fun i ↦ (hy i).1) c h' G hc (hW h' G)
  have hh := charged_multiset (total_admissible h) hl
  rw [he,display_eval (show total D I = ∑ i ∈ I, D.row i from rfl)] at hh
  have hu := hh.trans (sum_le_sum (fun i _ ↦ (hy i).2))
  rw [sum_const,nsmul_eq_mul] at hu
  have hu' : ((l.filter (Charged γ)).card:ℝ) ≤ (I.card:ℝ) * 13 := by exact_mod_cast hu
  exact_mod_cast (show ((l.filter (Charged γ)).card:ℝ) ≤ (⌈13 * initialBound W⌉₊:ℝ) from
    le_trans (by linarith : ((l.filter (Charged γ)).card:ℝ) ≤ 13 * initialBound W) (Nat.le_ceil _))


end Projection
end GroupOptimization.TrimodularIP.Sites
