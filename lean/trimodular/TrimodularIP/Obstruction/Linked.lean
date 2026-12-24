import TrimodularIP.Obstruction.Threshold
import TrimodularIP.Linkage.LargeCover
import TrimodularIP.Caps.Five

/-! # Complete linkage, Theorem 6.12 -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Obstruction

open Circuits Representatives Sites Sites.Projection Linkage Matrix Finset Function
open scoped Classical

variable {ι κ τ : Type} [Fintype ι] {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ r e u : Fin n → ℤ} {I J S T U : Finset ι}
  {x y z d : Fin n → ℝ} {i j a b : ι} {k : κ} {P Q : Form n}
  {h : LocalData D F γ I}

variable [Fintype κ] {q : Index ι κ → ℤ} {p l : ι} {w : ι → ℝ}

def linkageBound : ℝ := max 2 (linkageThreshold largeBound : ℝ)

variable {μ : Fin n → ℝ}

/-- The uniform threshold independent of all index types and dimensions. -/
theorem linked (G : Global h μ) (hw : linkageBound < wt D I μ) : Caps.Complete h := by
  obtain ⟨hw₂,hw₀⟩ := max_lt_iff.mp hw
  have hb : CoverBound h largeBound := fun _ hc hp ↦ Linkage.large G hw₂ hc hp
  exact hb.complete G.excludes (by exact_mod_cast hw₀.trans_le (Caps.massLeCard G))

open Filter

/-- The sequence formulation allows all dimensions and row labels to vary. -/
theorem eventually_linked {α β : ℕ → Type} [∀ t, Fintype (α t)] [∀ t, Fintype (β t)]
    {m : ℕ → ℕ} {A : ∀ t, Matrix (α t) (Fin (m t)) ℤ}
    {B : ∀ t, Matrix (β t) (Fin (m t)) ℝ} {c : ∀ t, Fin (m t) → ℤ}
    {J : ∀ t, Finset (α t)} {u : ∀ t, Fin (m t) → ℝ}
    (H : ∀ t, LocalData (A t) (B t) (c t) (J t))
    (G : ∀ t, Global (H t) (u t))
    (hw : Tendsto (fun t ↦ wt (A t) (J t) (u t)) atTop atTop) :
    ∀ᶠ t in atTop, Caps.Complete (H t) :=
  (hw.eventually (eventually_gt_atTop linkageBound)).mono fun t ht ↦ linked (G t) ht

end GroupOptimization.TrimodularIP.Obstruction
