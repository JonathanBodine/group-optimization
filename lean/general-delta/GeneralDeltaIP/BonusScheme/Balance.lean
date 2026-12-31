import GeneralDeltaIP.BonusScheme.Gates

/-! # Suppressing auxiliary variables preserves the odd packing bound -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Stable.Bonus

open Finset
open scoped Classical

open Clause GroupSFM GroupSFM.Machine

variable {n m g d r : ℕ} (G : Scheme n m)

theorem balanced {S : Finset (Fin (n+m))} (h : colors G (project S)) :
    Balanced (clauses G) S := by
  obtain ⟨c,hc⟩ := h
  let side (j : Fin m) := ∃ p : Literal (Fin n), p.1 ∈ project S ∧ G.forbid j p ∧ c p.1 = p.2
  let a : Fin (n+m) → Bool := Fin.addCases c (fun j => !decide (side j))
  have ok (x y : Literal (Fin (n+m))) (hx : x.1 ∈ S) (ban : conflict G x y) :
      (a x.1 == x.2) ≠ (a y.1 == y.2) := by
    obtain ⟨i,j,hx',hy',hy,hh⟩ := ban
    have hi : i ∈ project S := mem_filter.mpr ⟨mem_univ _,hx' ▸ hx⟩
    have he : side j ↔ c i = x.2 := by
      constructor
      · rintro ⟨p,hp,hu,hv⟩
        have e := hc j p (i,x.2) hp hi hu hh
        exact beq_iff_eq.mp (e.symm.trans (beq_iff_eq.mpr hv))
      exact fun e => ⟨(i,x.2),hi,hh,e⟩
    rw [hx',hy',hy]
    by_cases e : c i = x.2 <;> simp [a,he,e]
  refine ⟨a,?_⟩
  intro x y hx hy hn
  exact hn.elim (ok x y hx) fun h => (ok y x hy h).symm

theorem packing (h : Packable G r) : Packing (clauses G) r := by
  intro k B disj odd
  apply h (fun i => project (B i))
  · intro i j hij
    exact disjoint_left.mpr fun _ ha hb =>
      disjoint_left.mp (disj hij) (mem_filter.mp ha).2 (mem_filter.mp hb).2
  exact fun i hh => odd i (balanced G hh)

theorem test {L : Finset (Fin n) → Prop} (h : Polynomial.Checkable g d L) :
    Polynomial.Checkable g d (fun X : Finset (Fin (n+m)) => L (project X)) := by
  obtain ⟨l,a,sz,deg,law⟩ := h
  refine .test _ a sz (PolyHit.substitution deg (u := project) ?_) fun _ => law _
  intro i
  exact ⟨{i.castAdd m},by simp,fun X Y hh => by simp [project,hh _ (mem_singleton_self _)]⟩

def take (a : Reply (Fin (n+m))) : Reply (Fin n) := ⟨a.ok,project a.chosen⟩

theorem correct {L : Finset (Fin n) → Prop} {a : Reply (Fin (n+m))}
    (pos : ∀ j, 0 ≤ G.reward j)
    (h : Tested.answer (clauses G) (gains G) (fun X => L (project X)) a) :
    answer G L (take a) := by
  let b := fun i => decide (i ∈ a.chosen)
  have he : (fun i => decide (i ∈ (take a).chosen)) = head b := by
    funext i
    simp [take,project,head,b]
  unfold answer
  rw [he]
  constructor
  · intro ok
    simpa [take,Tested.bits] using (h.1 ok).2
  intro u hu
  obtain ⟨fit,eq⟩ := canonical G u
  obtain ⟨ok,hv⟩ := h.2 _ fit (by simpa only [project_bits, head_make] using hu)
  exact ⟨ok,eq.ge.trans (hv.trans (upper G pos (h.1 ok).1))⟩

end GroupOptimization.GeneralDeltaIP.Stable.Bonus
