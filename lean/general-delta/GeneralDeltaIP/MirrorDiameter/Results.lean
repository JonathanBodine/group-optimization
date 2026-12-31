import GeneralDeltaChallenges.UnitPotentials
import GeneralDeltaIP.Mirror.Basic

/-!
# Distances when a component is covered by few balls

Grow the set of centers within reach of the initial literal. Once
one more step of length twice the radius plus one adds no center,
walk induction shows that the component is already covered.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Gain

open Finset Matrix Module Cap
open scoped Classical

namespace Mirror

variable {V : Type} [Fintype V] {G : Mirror V} {m r b : ℕ} {u v : V} {C : Finset V}

private theorem stable_centers (size : C.card ≤ m) (u : V)
    (G : Mirror V) (r : ℕ) :
    ∃ b ≤ r + (2*r+1)*m, r ≤ b ∧ ∀ x ∈ C,
      G.Near univ (b + (2*r+1)) u x → G.Near univ b u x := by
  let radius := fun j ↦ r + (2*r+1)*j
  let A := fun j ↦ C.filter (G.Near univ (radius j) u)
  have mono (j : ℕ) : A j ⊆ A (j+1) := by
    intro x hx
    obtain ⟨inC,near⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨inC,near.mono Subset.rfl (by unfold radius; rw [Nat.mul_succ]; omega)⟩
  have stop : ∃ k ≤ m, A (k+1) ⊆ A k := by
    by_contra! none
    have grows (k : ℕ) (hk : k ≤ m+1) : k ≤ (A k).card := by
      induction k with
      | zero => omega
      | succ k ih =>
        have inc := Finset.card_lt_card (show A k ⊂ A (k+1) from ⟨mono k,none k (by omega)⟩)
        exact (ih (by omega)).trans_lt inc
    have le := (grows _ (le_refl _)).trans ((card_filter_le ..).trans size)
    omega
  obtain ⟨k,hk,done⟩ := stop
  refine ⟨radius k,Nat.add_le_add_left (Nat.mul_le_mul_left _ hk) _,Nat.le_add_right ..,?_⟩
  intro x hx near
  have eq : radius (k+1) = radius k + (2*r+1) := by
    unfold radius
    rw [Nat.mul_succ,add_assoc]
  exact (mem_filter.mp (done (mem_filter.mpr ⟨hx,eq.symm ▸ near⟩))).2

private theorem propagate (start : r ≤ b)
    (step : ∀ x ∈ C, G.Near univ (b + (2*r+1)) u x → G.Near univ b u x)
    (cover : ∀ v, G.rev v ≠ v → ∃ x ∈ C, G.Near univ r v x)
    {n} (p : G.Walk univ n v u) :
    ∀ x ∈ C, G.Near univ r v x → G.Near univ b u x := by
  induction p with
  | here _ => exact fun _ _ hx ↦ hx.mono Subset.rfl start
  | @step k v w z _ e tail ih =>
    intro x hx near
    obtain ⟨y,hy,close⟩ := cover w (G.free (G.symm e))
    have hop : G.Near univ 1 w v := ⟨1,le_rfl,.step (mem_univ _) (G.symm e) (.here (mem_univ _))⟩
    have path := ((ih step y hy close).trans close.symm).trans (hop.trans near)
    exact step x hx (path.mono Subset.rfl (by omega))

end Mirror

theorem mirrorDiameter : MirrorDiameter := by
  intro r m
  refine ⟨r + (2*r+1)*m + r,?_⟩
  intro V _ G C size cover n u v path
  obtain ⟨b,le,start,step⟩ := Mirror.stable_centers size u G r
  by_cases fixed : G.rev v = v
  · have rev := path.symm
    cases rev with
    | here _ => exact ⟨0,Nat.zero_le _,.here (mem_univ _)⟩
    | step _ e _ => exact (G.free e fixed).elim
  obtain ⟨x,hx,near⟩ := cover v fixed
  have hit := Mirror.propagate start step cover path.symm x hx near
  exact (hit.trans near.symm).mono Subset.rfl (by omega)

end GroupOptimization.GeneralDeltaIP.Gain
