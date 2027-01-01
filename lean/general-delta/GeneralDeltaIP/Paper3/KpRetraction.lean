import GeneralDeltaIP.Paper3.KpGauge

/-! # Collapsing dependent positions to independent ones -/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3.Kp

open Matrix Binary Relations Block Clique Function GroupOptimization.GeneralDeltaIP.Flag
open Module (finrank)
open scoped Classical

variable {E T V M C : Type} [Fintype E] [Fintype T] [Fintype V] [Fintype M] [Fintype C]
  {B : Relations.Rel E T} {q : Arc T → E} {L X U : Space E}
  {I J : Set E} {k h r : ℕ}

variable {t : Fin r → T} {u : T → Bits (Fin r)} {p : Bits E →ₗ[ZMod 2] Bits (Fin r)}
    {α : T → Fin r}

/-- A vector annihilated by a retraction is supported on at most twice the
number of omitted positions. -/
theorem retraction_weight (back : LeftInverse α t) (x : Bits T) (zero : collapse α x = 0) :
    wt x ≤ 2 * (Fintype.card T - r) := by
  let y := (Set.range t)ᶜ.indicator x
  have small := Set.ncard_le_ncard (show support y ⊆ (Set.range t)ᶜ from Set.support_indicator_subset)
  have n := Set.ncard_compl_add_ncard (Set.range t)
  rw [Set.ncard_range_of_injective back.injective,Nat.card_fin,Nat.card_eq_fintype_card] at n
  have keep : collapse t (collapse α (x + y)) = x + y := by
    rw [← basis_sum (x+y),map_sum,map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul,map_smul,collapse_single,collapse_single]
    by_cases hi : i ∈ Set.range t
    · obtain ⟨a,rfl⟩ := hi
      rw [back a]
    have zero : (x+y) i = 0 := by
      rw [Pi.add_apply,show y i = x i from Set.indicator_of_mem hi _]
      exact congrFun (twice x) i
    rw [zero,zero_smul,zero_smul]
  rw [map_add,zero,zero_add] at keep
  have le := (collapse_wt t (collapse α y)).trans (collapse_wt α y)
  rw [keep] at le
  have big := weight_triangle (x+y) y
  rw [add_assoc,twice,add_zero] at big
  change wt y ≤ _ at small
  omega

/-- The representatives at the independent coordinates may be chosen to be
the coordinates themselves. -/
theorem retract (sc : Scores B t p u) {D : Space (Fin r)}
    (near : ∀ a, u a - Pi.single (α a) 1 ∈ D) :
    ∃ β : T → Fin r, LeftInverse β t ∧ ∀ a, u a - Pi.single (β a) 1 ∈ D := by
  have hit (i) : u (t i) = Pi.single i 1 := by
    apply sub_eq_zero.mp
    apply dotProduct_eq_zero_iff.mp
    intro v
    obtain ⟨z,hz,rfl⟩ := sc.basis.onto v
    rw [sub_dotProduct,single_dotProduct,one_mul,← sc.vertex _ _ hz]
    exact sub_self _
  let β (a) := if h : a ∈ Set.range t then h.choose else α a
  have back : LeftInverse β t := by
    intro i
    unfold β
    rw [dite_eq_left (Set.mem_range_self i)]
    exact sc.basis.inj (Set.mem_range_self i).choose_spec
  refine ⟨β,back,fun a ↦ ?_⟩
  by_cases h : a ∈ Set.range t
  · obtain ⟨i,rfl⟩ := h
    rw [back i,hit,sub_self]
    exact D.zero_mem
  unfold β
  rw [dite_eq_right h]
  exact near a

/-- A dependence of the represented columns becomes a word in the correction
space after collapse. -/
theorem collapsed {D : Space (Fin r)}
    (sc : Scores B t p u) (near : ∀ a, u a - Pi.single (α a) 1 ∈ D)
    (x : Bits T) (van : ∀ z ∈ B, x ⬝ᵥ marks E T z = 0) : collapse α x ∈ D := by
  have rel : ∑ i, x i • u i = 0 := by
    apply dotProduct_eq_zero_iff.mp
    intro v
    obtain ⟨z,hz,rfl⟩ := sc.basis.onto v
    rw [sum_dotProduct]
    simp only [smul_dotProduct,← sc.vertex _ _ hz,smul_eq_mul]
    exact van _ hz
  have mem := D.sum_mem (t := Finset.univ) (fun i _ ↦ D.smul_mem (x i) (near i))
  simp only [smul_sub,Finset.sum_sub_distrib,rel,zero_sub] at mem
  rw [← basis_sum x,map_sum]
  simp only [map_smul,collapse_single]
  convert! D.neg_mem_iff.mp mem using 1
  ext i
  simp only [Finset.sum_apply,Pi.smul_apply,Pi.single_apply]
  apply Finset.sum_congr rfl
  intro j _
  by_cases eq : i = α j <;> simp [eq]

end GroupOptimization.GeneralDeltaIP.Paper.S3.Kp
