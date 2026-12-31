import GeneralDeltaIP.FlowRepair.Basic

/-! # Composing two roots and retaining a cheap same-key residue -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Tables.Instance

open Finset Matrix
open scoped Classical
open FlowPrivate Terminals ResiduePatterns

variable {G : Type} [AddCommGroup G] {r : ℕ} {J : Instance G}
  {E : Type} {R : J.Roots E} {t : ℚ}

private theorem inverse_step {x : Triple} {a b c : Fin 3} (ab : a ≠ b)
    (unit : x ∈ UnitTransferOrZero)
    (cf : Polyhedra.ConformalTo x (rootKey b c - rootKey a b)) (neg : x a < 0) :
    x = rootKey b a := by
  have le : ∀ k, x k ≤ rootKey b a k := by
    intro k
    by_cases ka : k = a
    · subst k
      simp [rootKey,ab]
      omega
    by_cases kb : k = b
    · subst k
      simp [rootKey,ab.symm]
      have := (abs_le.mp (unit.2 b)).2
      omega
    simp [rootKey,ka,kb]
    have nonpos : (rootKey b c - rootKey a b) k ≤ 0 := by
      simp [rootKey,ka,kb]
      split <;> omega
    obtain ⟨z,m⟩ := cf k
    rcases nonpos.eq_or_lt with h | h
    · exact (z h).le
    rcases mul_nonneg_iff.mp m with p|p <;> omega
  have s : ∑ k, x k = ∑ k, rootKey b a k := by
    rw [show ∑ k, rootKey b a k = 0 by simp [rootKey,sum_sub_distrib]]
    rw [Fin.sum_univ_three]
    exact unit.1
  funext k
  exact (sum_eq_sum_iff_of_le (fun j (_ : j ∈ (univ : Finset (Fin 3))) ↦ le j)).mp s k
    (mem_univ _)

theorem root_join (a b c : Fin 3) : rootKey a b + rootKey b c = rootKey a c := by
  ext
  simp only [Pi.add_apply,rootKey]
  omega

theorem compose {i : Fin J.s} {u v : Fin (J.T i).size} {a b c : Fin 3}
    (h : J.Ready r) (ab : a ≠ b) (m : J.move i u = rootKey a b)
    (n : J.move i v = rootKey b c) :
    ∃ z w, J.move i z = 0 ∧ J.move i w = rootKey a c ∧
      J.shift i z + J.shift i w = J.shift i u + J.shift i v ∧
      J.reduced i z + J.weight i w ≤ J.weight i u + J.weight i v := by
  obtain ⟨d,x,g,p,sx,sg,sp,st,offers⟩ := h.valid.exchange i u v
  have diff : (J.T i).q v - (J.T i).q u = rootKey b c - rootKey a b := by
    rw [← m,← n,move,move]
    abel
  obtain ⟨l,neg⟩ : ∃ l, x l a < 0 := by
    by_contra! pos
    have le : 0 ≤ (∑ l, x l) a := by
      rw [Finset.sum_apply]
      exact sum_nonneg fun j _ ↦ pos j
    rw [sx,diff] at le
    simp [rootKey,ab] at le
    split at le <;> omega
  have step := inverse_step ab (st l).1 (diff ▸ (st l).2 : Polyhedra.ConformalTo (x l)
    (rootKey b c - rootKey a b)) neg
  obtain ⟨_,⟨z,qz,hz,rfl⟩,cz⟩ := offers {l}
  obtain ⟨_,⟨w,qw,hw,rfl⟩,cw⟩ := offers (univ.erase l)
  simp only [sum_singleton] at qz hz cz
  have dec {A : Type} [AddCommGroup A] (f : Fin d → A) :
      ∑ j ∈ univ.erase l, f j = (∑ j, f j) - f l :=
    eq_sub_of_add_eq (sum_erase_add _ _ (mem_univ _))
  rw [dec,sx] at qw
  rw [dec,sg] at hw
  rw [dec,sp] at cw
  have inv : x l = -J.move i u := by
    rw [m,step]
    ext
    simp only [rootKey,Pi.neg_apply]
    omega
  have mz : J.move i z = 0 := by rw [move,qz,inv,move]; abel
  have mw : J.move i w = J.move i u + J.move i v := by
    rw [move,qw,inv,move,move]
    abel
  refine ⟨z,w,mz,by rw [mw,m,n,root_join],?_,?_⟩
  · unfold shift
    rw [hz,hw]
    abel
  have bound := mul_le_mul_of_nonneg_left
    (show (J.T i).c z + (J.T i).c w ≤ (J.T i).c u + (J.T i).c v by omega)
    h.quoted.pos.le
  have := h.quoted.nonneg i
  unfold reduced weight contrib
  rw [mz,mw,emit_zero,dotProduct_zero,emit_add,dotProduct_add]
  linarith

end GroupOptimization.GeneralDeltaIP.Flow.Tables.Instance
