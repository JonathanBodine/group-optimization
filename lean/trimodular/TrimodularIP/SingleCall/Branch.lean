import TrimodularIP.SingleCall.Plan

/-! # Branching before the optional call of Proposition 2.3 -/

noncomputable section

namespace GroupOptimization.TrimodularIP.SingleCall

open Matrix Polyhedra IP GroupConstrainedIP Certificates GroupSFM GroupSFM.Machine Program
open scoped Classical

variable {Ω Δ : Type} {E : Env Ω} {D : Env Δ} {π : Δ → Ω}
  {b : Ω → ℕ} {P Q : Ω → Value → Prop}

theorem Once.pure {n : Ω → ℕ} (hn : Act E (fun i ↦ .idx (n i)))
    (h : Computes E P) : Once E b P := by
  refine ⟨fun _ ↦ none,(hn.bool false).pair (hn.bool false),fun _ ↦ trivial,
    .const (width none),?_⟩
  intro Δ D π a v _ _
  obtain ⟨y,hy,hP⟩ := h
  exact ⟨_,a.act hy,fun i ↦ hP (π i)⟩

theorem Access.on (l : Access D E π) (C : Ω → Prop) :
    Access (D.on fun i ↦ C (π i)) (E.on C) (fun i ↦ ⟨π i.val,i.2⟩) := by
  refine ⟨funext fun i ↦ congrFun l.dim i.val,fun _ _ ↦ l.pre _ _,?_⟩
  exact actOn l.src (fun i ↦ C (π i))

/-- The query and decoder need run only on the branch selected by the
input. The maximum of the two width degrees works on the union. -/
theorem Once.branch {C : Ω → Prop} [DecidablePred C]
    (h : Act E (fun i ↦ .bit (decide (C i))))
    (yes : Once (E.on C) (fun i ↦ b i.val) (fun i ↦ P i.val))
    (no : Once (E.on fun i ↦ ¬ C i) (fun i ↦ b i.val) (fun i ↦ P i.val)) :
    Once E b P := by
  obtain ⟨y,hy,fy,⟨d,hd⟩,ky⟩ := yes
  obtain ⟨z,hz,fz,⟨e,he⟩,kz⟩ := no
  let q := fun i ↦ if t : C i then y ⟨i,t⟩ else z ⟨i,t⟩
  have qy (i : {i // C i}) : q i.val = y i := by simp [q,i.2]
  have qz (i : {i // ¬ C i}) : q i.val = z i := by simp [q,i.2]
  refine ⟨q,?_,?_,⟨max d e,?_⟩,?_⟩
  · obtain ⟨_,test⟩ := h
    exact Seed.Integral.split (E := E) (C := C) test
      (actCongr hy fun i ↦ congrArg message (qy i).symm)
      (actCongr hz fun i ↦ congrArg message (qz i).symm)
  · intro i
    by_cases t : C i
    · rw [show q i = _ from qy ⟨i,t⟩]
      exact fy _
    rw [show q i = _ from qz ⟨i,t⟩]
    exact fz _
  · intro i B _
    change width (q i) ≤ _
    by_cases t : C i
    · rw [show q i = _ from qy ⟨i,t⟩]
      exact (hd ⟨i,t⟩ B trivial).trans
        (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
    rw [show q i = _ from qz ⟨i,t⟩]
    exact (he ⟨i,t⟩ B trivial).trans
      (Nat.pow_le_pow_right (by omega) (le_max_right _ _))
  intro Δ D π l v hv ok
  refine branchAct (C := fun j ↦ C (π j)) (l.act h) ?_ ?_
  · refine ky _ _ (l.on C) (actOn hv _) (fun j ↦ ?_)
    rw [← qy]
    exact ok j.val
  refine kz _ _ (l.on (fun i ↦ ¬ C i)) (actOn hv _) (fun j ↦ ?_)
  rw [← qz]
  exact ok j.val

end GroupOptimization.TrimodularIP.SingleCall
