import GeneralDeltaChallenges.ConsolePark
import GeneralDeltaIP.WiringPanels.Results

/-! # Moving a single exchange to any neighboring pair of slots -/

namespace GroupOptimization.GeneralDeltaIP.Console

open Wiring

private theorem place {n k m : ℕ} (l r i j : Fin n) (space : room k l r)
    (inside : occupied l r i j) (small : m ≤ k) (a b : Fin m) (adj : a.val+1 = b.val) :
    ∃ p : Fin m → Fin n, StrictMono p ∧ p a = i ∧ p b = j ∧
      ∀ t, t ≠ a → t ≠ b → (p t < l ∨ r < p t) ∧
        (p t).val = if t < a then t.val else r.val+1+t.val := by
  obtain ⟨left,right⟩ := space
  obtain ⟨lo,lt,hi⟩ := inside
  let p (t : Fin m) : Fin n :=
    if t = a then i else if t = b then j else if t < a then ⟨t.val,by omega⟩
    else ⟨r.val+1+t.val,by omega⟩
  refine ⟨p,?_,by simp [p],by simp [p,show b ≠ a by omega],?_⟩
  · intro x y xy
    unfold p
    split_ifs <;> simp only [Fin.lt_def] <;> omega
  · intro t na nb
    simp only [p,ite_eq_right na,ite_eq_right nb]
    split <;> exact ⟨by simp only [Fin.lt_def]; omega,rfl⟩

theorem placement : Placement := by
  intro n k l r i j space inside m small a b adj
  obtain ⟨p,mono,pa,pb,off⟩ := place l r i j space inside small a b adj
  exact ⟨p,mono,pa,pb,fun t na nb ↦ (off t na nb).1⟩

theorem park : Park := by
  intro n k U l r i j u v space input output exchange m small a b adj
  obtain ⟨p,hp,pa,pb,left⟩ := place l r i j space input small a b adj
  obtain ⟨q,hq,qa,qb,right⟩ := place l r u v space output small a b adj
  refine ⟨p,hp,U.weak (U.chain exchange (relocate U q p hq hp)) ?_⟩
  rintro x z ⟨y,⟨putU,putV,stay⟩,back⟩ t
  rw [Function.comp_apply, back]
  by_cases ta : t = a
  · rw [ta,Equiv.swap_apply_left,qb,pa]
    exact putV
  by_cases tb : t = b
  · rw [tb,Equiv.swap_apply_right,qa,pb]
    exact putU
  have same : q t = p t := Fin.ext ((right t ta tb).2.trans (left t ta tb).2.symm)
  rw [Equiv.swap_apply_of_ne_of_ne ta tb, same]
  exact stay _ (left t ta tb).1

end GroupOptimization.GeneralDeltaIP.Console
