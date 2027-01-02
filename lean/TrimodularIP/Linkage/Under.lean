import TrimodularIP.Linkage.Masks

/-! # Costs for which no sum of separately minimizing lifts is optimal -/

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

open Filter Topology
variable [Fintype τ]

def Under (D : Matrix ι (Fin n) ℤ) (I : Finset ι) (p : τ → ι) (P : Form n) :=
  ∃ x ∈ fiber D I (univ.image p), ∀ u : τ → Fin n → ℝ,
    (∀ t, u t ∈ Lifts D I (p t)) → P x < P (∑ t, u t)

theorem Under.change (hu : Under D I p P) (h : LocalData D F γ I) (c : Form n) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, Under D I p (P + t • c) := by
  obtain ⟨x,hx,hh⟩ := hu
  let A := fun t : τ ↦ {r | IsLift D I (p t) r}
  let inst (t) : Fintype (A t) := (finite_lifts h _).fintype
  have ha (r : ∀ t, A t) : ∀ᶠ s : ℝ in 𝓝[>] 0,
      (P + s • c) x < (P + s • c) (∑ t, realVec (r t).val) := by
    have hgt := hh (fun t ↦ realVec (r t).val) (fun t ↦ ⟨_,(r t).property,rfl⟩)
    have hp := small_change ((∑ t, realVec (r t).val) - x) P c
      (Ioi_mem_nhds (show 0 < P ((∑ t, realVec (r t).val) - x) by rw [map_sub];exact sub_pos.mpr hgt))
    filter_upwards [hp] with s hs
    rw [← sub_pos,← map_sub]
    exact hs
  filter_upwards [eventually_all.mpr ha] with s hs
  refine ⟨x,hx,fun u hu ↦ ?_⟩
  choose r hr he using hu
  rw [← show (fun t ↦ realVec (r t)) = u from funext he]
  exact hs (fun t ↦ ⟨r t,hr t⟩)

theorem Under.scale (hu : Under D I p P) {s : ℝ} (hs : 0 < s) :
    Under D I p (s • P) := by
  obtain ⟨x,hx,h⟩ := hu
  exact ⟨x,hx,fun u he ↦ mul_lt_mul_of_pos_left (h u he) hs⟩

theorem Under.improves (hu : Under D I p P) (h : LocalData D F γ I)
    (hf : LiftFamily D I p u) : ¬ Optimal D I P (∑ t, u t) := by
  obtain ⟨x,hx,hh⟩ := hu
  exact fun ho ↦ (hh u hf.lifts).not_ge (ho x hx.1 (mem_kernel.mpr fun i hi ↦ by
    rw [mulVec_sub,Pi.sub_apply,hx.2 i hi,(hf.sum_mem h univ).2 i hi,sub_self]))

theorem Selected.cheaper (hu : Selected D I p u P) (h : LocalData D F γ I)
    (v : τ → Fin n → ℝ) (hv : ∀ t, v t ∈ Lifts D I (p t)) :
    P (∑ t, u t) ≤ P (∑ t, v t) := by
  rw [map_sum,map_sum]
  apply sum_le_sum
  intro t _
  obtain ⟨r,hr,he⟩ := hv t
  exact hu.2.2 t _ (he ▸ lift_mem h hr)

end GroupOptimization.TrimodularIP.Linkage
