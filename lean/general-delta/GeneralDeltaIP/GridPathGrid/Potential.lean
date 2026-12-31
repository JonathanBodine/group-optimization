import GeneralDeltaChallenges.GridPaths
import GeneralDeltaIP.GridBasis.Edges
import GeneralDeltaIP.GridTransfer.Minor

/-! # Prefix potentials on grid vertices -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Grid.PathGrid

open GridBasis Function Binary Relations Replication Mark Finset
open scoped Classical

variable {n : ℕ} {E : Type} {V : Space E} {g : Vertex n → E}

def potential (y : Bits (Vertex n)) (v : Vertex n) : ZMod 2 :=
  ∑ k : Fin (n+1), if k ≤ v.2 then y (v.1,k) else 0

theorem start_level (y : Bits (Vertex n)) (i : Fin (n+1)) :
    potential y (i,0) = y (i,0) := by
  unfold potential
  rw [sum_eq_single_of_mem 0 (mem_univ _)]
  · simp
  intro j _ ne
  exact ite_eq_right (fun h ↦ ne (le_antisymm h (Fin.zero_le _)))

theorem step (y : Bits (Vertex n)) (i : Fin (n+1)) (j : Fin n) :
    potential y (i,j.succ) = potential y (i,j.castSucc) + y (i,j.succ) := by
  have inc (k : Fin (n+1)) :
      (if k ≤ j.succ then y (i,k) else 0) =
      (if k ≤ j.castSucc then y (i,k) else 0) + (if k = j.succ then y (i,k) else 0) := by
    by_cases eq : k = j.succ
    · have lt : j.castSucc < j.succ := Nat.lt_succ_self _
      simp [eq,lt.not_ge]
    have same : k ≤ j.succ ↔ k ≤ j.castSucc := by
      change k.val ≤ j.val + 1 ↔ k.val ≤ j.val
      have : k.val ≠ j.val + 1 := fun h ↦ eq (Fin.ext h)
      omega
    simp [same,eq]
  simp only [potential,inc,sum_add_distrib,sum_ite_eq',mem_univ,ite_true]

theorem onto : Surjective (potential (n := n)) := by
  apply Finite.injective_iff_surjective.mp
  intro x y eq
  funext ⟨i,j⟩
  induction j using Fin.induction with
  | zero => rw [← start_level x i,← start_level y i,eq]
  | succ k _ =>
    have same := congrFun eq (i,k.succ)
    rw [step,step,eq] at same
    exact add_left_cancel same

theorem realize (inj : Injective g) (basis : IsBasis V (Set.range g)) (q : Bits (Vertex n)) :
    ∃ x ∈ V, potential (x ∘ g) = q := by
  obtain ⟨y,rfl⟩ := onto q
  have full : project V (Set.range g) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Module.finrank_pi,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
    exact basis.1
  let target (a : Set.range g) := extend g y 0 a.val
  obtain ⟨x,hx,same⟩ := mem_project.mp (show target ∈ project V (Set.range g) from
    full.ge Submodule.mem_top)
  refine ⟨x,hx,congrArg potential (funext fun i ↦ ?_)⟩
  exact (congrFun same ⟨g i,Set.mem_range_self _⟩).trans (inj.extend_apply y 0 i)

/-- Horizontal readings and vertical increments give a labelled grid minor. -/
theorem minor (inj : Injective g) (basis : IsBasis V (Set.range g))
    (horizontal : ∀ (i : Fin n) (j : Fin (n+1)), ∃ a, ∀ x ∈ V,
      x a = potential (x ∘ g) (i.castSucc,j) + potential (x ∘ g) (i.succ,j)) :
    HasMinor V (gradient n) := by
  have edge (e : Edge n) : ∃ a, ∀ x ∈ V, x a = difference n (potential (x ∘ g)) e := by
    simp only [value]
    rcases e with ⟨i,j⟩ | ⟨i,j⟩
    · exact horizontal i j
    refine ⟨g (i,j.succ),fun x _ ↦ ?_⟩
    change (x ∘ g) (i,j.succ) = potential (x ∘ g) (i,j.castSucc) + potential (x ∘ g) (i,j.succ)
    rw [step]
    exact (by decide : ∀ a b : ZMod 2, b = a + (a + b)) _ _
  choose f hf using edge
  have unique : Injective f := by
    intro e d eq
    apply distinguish
    intro q
    obtain ⟨x,hx,rfl⟩ := realize inj basis q
    rw [← hf _ _ hx,← hf _ _ hx,eq]
  have eq : Replication.copies V f = gradient n := by
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨potential (x ∘ g),funext fun i ↦ (hf i x hx).symm⟩
    rintro ⟨q,rfl⟩
    obtain ⟨x,hx,rfl⟩ := realize inj basis q
    exact ⟨x,hx,funext fun i ↦ hf i x hx⟩
  rw [← eq]
  exact (Minor.refl (U := V)).has.read_inj unique

end GroupOptimization.GeneralDeltaIP.Grid.PathGrid
