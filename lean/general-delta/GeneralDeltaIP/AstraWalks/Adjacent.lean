import GeneralDeltaChallenges.AstraWalksOrderly

/-! # The exact triangular bound for adjacent exchanges -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Trails
open GeneralDeltaIP.Flow Finset
open scoped Classical

variable {V I U E : Type} {f : I → Dart V} {g : E → Dart U} {a b q : ℕ}


namespace Wiring

variable {m : ℕ}

def inv (π : Equiv.Perm (Fin m)) :=
  univ.filter fun p : Fin m × Fin m ↦ p.1 < p.2 ∧ π p.2 < π p.1

theorem initial (π : Equiv.Perm (Fin m)) : (inv π).card ≤ m.choose 2 := by
  let pair (p : Fin m × Fin m) := ({p.1,p.2} : Finset (Fin m))
  have le : (inv π).card ≤ ((univ : Finset (Fin m)).powersetCard 2).card := by
    apply card_le_card_of_injOn pair
    · intro p hp
      have t := (mem_filter.mp hp).2.1
      exact mem_powersetCard.mpr ⟨subset_univ _,by simp [pair,t.ne]⟩
    intro p hp q hq eq
    have t := (mem_filter.mp hp).2.1
    have u := (mem_filter.mp hq).2.1
    have a : p.1 ∈ pair q := eq ▸ (by simp [pair] : p.1 ∈ pair p)
    have b : p.2 ∈ pair q := eq ▸ (by simp [pair] : p.2 ∈ pair p)
    simp only [pair,mem_insert,mem_singleton] at a b
    exact Prod.ext (by omega) (by omega)
  simpa [card_powersetCard] using le

private theorem descent (π : Equiv.Perm (Fin m)) (ne : π ≠ Equiv.refl _) :
    ∃ i j : Fin m, j.val = i.val+1 ∧ π.symm j < π.symm i := by
  cases m with
  | zero => exact (ne (Subsingleton.elim _ _)).elim
  | succ m =>
  by_contra! no
  have mono : StrictMono π.symm := by
    intro i j h
    induction j using Fin.induction with
    | zero => exact ((Fin.zero_le i).not_gt h).elim
    | succ j ih =>
      have t := lt_of_le_of_ne (no j.castSucc j.succ rfl)
        (π.symm.injective.ne (show j.castSucc < j.succ from Nat.lt_succ_self _).ne)
      by_cases eq : i = j.castSucc
      · exact eq.symm ▸ t
      exact (ih (lt_of_le_of_ne (show i.val ≤ j.val from Nat.le_of_lt_succ h) eq)).trans t
  have eq (i : Fin (m+1)) : i ≤ π.symm i := by
    induction i using Fin.induction with
    | zero => exact Fin.zero_le _
    | succ i ih =>
      have t := mono (show i.castSucc < i.succ from Nat.lt_succ_self _)
      exact Nat.succ_le_of_lt (lt_of_le_of_lt ih t)
  apply ne
  ext i
  have exact' : π.symm (π i) = π i := by
    have sum : ∑ j, (π.symm j).val = ∑ j : Fin (m+1), j.val := π.symm.sum_comp Fin.val
    exact Fin.ext (le_antisymm (le_of_not_gt fun bad ↦ by
      have lt := sum_lt_sum (s := univ) (f := fun j : Fin (m+1) ↦ j.val)
        (g := fun j ↦ (π.symm j).val) (fun j _ ↦ eq j) ⟨π i,mem_univ _,bad⟩
      exact lt.ne sum.symm) (eq _))
  simpa using congrArg Fin.val exact'.symm

private theorem reflects {u v x y : Fin m} (adj : v.val = u.val+1)
    (lt : Equiv.swap u v x < Equiv.swap u v y) : x < y ∨ x = v ∧ y = u := by
  by_cases a : x = u <;> by_cases b : x = v <;> by_cases c : y = u <;> by_cases d : y = v <;>
    simp [Equiv.swap_apply_def,a,b,c,d] at lt <;> omega

inductive Program {m : ℕ} : Equiv.Perm (Fin m) → ℕ → Prop
  | empty : Program (Equiv.refl _) 0
  | swap {π : Equiv.Perm (Fin m)} {d : ℕ} (prev : Program π d)
      (i j : Fin m) (adj : j.val = i.val+1) : Program (π.trans (Equiv.swap i j)) (d+1)

theorem compile (π : Equiv.Perm (Fin m)) :
    ∃ d ≤ (inv π).card, Program π d := by
  by_cases done : π = Equiv.refl _
  · subst π
    exact ⟨0,Nat.zero_le _,.empty⟩
  obtain ⟨i,j,h,t⟩ := descent π done
  let ρ := π.trans (Equiv.swap i j)
  have lower : (inv ρ).card < (inv π).card := by
    apply card_lt_card
    constructor
    · intro p hp
      obtain ⟨_,a,b⟩ := mem_filter.mp hp
      refine mem_filter.mpr ⟨mem_univ _,a,?_⟩
      rcases reflects h b with l|⟨u,v⟩
      · exact l
      have e := π.symm_apply_apply p.1
      have e' := π.symm_apply_apply p.2
      rw [v] at e
      rw [u] at e'
      exact (a.not_ge (e'.symm.le.trans (t.le.trans e.le))).elim
    intro sub
    have m : (π.symm j,π.symm i) ∈ inv π := by
      simp only [inv,mem_filter,mem_univ,true_and,t,Equiv.apply_symm_apply]
      omega
    have bad := (mem_filter.mp (sub m)).2.2
    simp only [ρ,Equiv.trans_apply,Equiv.apply_symm_apply,Equiv.swap_apply_left,
      Equiv.swap_apply_right] at bad
    omega
  obtain ⟨d,small,p⟩ := compile ρ
  have eq : ρ.trans (Equiv.swap i j) = π := by ext; simp [ρ]
  exact ⟨d+1,by omega,eq ▸ p.swap i j h⟩
termination_by (inv π).card

end Wiring
end GroupOptimization.GeneralDeltaIP.AstraWalks.Trails
