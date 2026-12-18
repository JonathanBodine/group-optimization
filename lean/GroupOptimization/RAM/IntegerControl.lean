import GroupOptimization.RAM.IntegerLoops

/-!
# Local variables and guarded calls in the integer extension

A branch need only supply executions on its own subdomain. A charged
integer subroutine may expose its output to later rational code just
like the original local-variable operation.
-/

namespace GroupOptimization.GroupSFM.Machine.ISP

open private by_parts from GroupOptimization.Minimization.Control

variable {Ω Ω' : Type*} {E : Env Ω} {D : Env Ω'} {π : Ω' → Ω}
  {x y : Ω → Value} {C : Ω → Prop}

theorem pull (h : ISP E x) (l : Lift D E π) (hs : ∀ u, D.oracle u = silent) :
    ISP D (fun u ↦ x (π u)) := by
  refine (l.src.integer hs).bind fun F _ hn hx he ↦ ?_
  obtain ⟨p, a, hp, ht, hw⟩ := h
  refine ⟨p, fun u ↦ a (π u), fun u ↦ by rw [hx]; exact hp _, ?_, ?_⟩
  · rw [hn]; exact l.time ht
  · rw [hn]; exact (l.small hw).restrict he

theorem share (h : ISP E x) (hs : ∀ u, E.oracle u = silent)
    (body : ∀ F : Env Ω, Lift F E id → SP F x → ISP F y) : ISP E y := by
  refine (((Run.arg E).integer hs).pair h).bind fun F ho hn hx he ↦ ?_
  have ha := (Run.arg F).congr fun u ↦ congrFun hx u
  exact body F ⟨fun u ↦ congrFun ho u, hn, he, ha.fst⟩ ha.snd

theorem branch [DecidablePred C] (h : ISP E (fun u ↦ .bit (decide (C u))))
    (yes : ISP (E.on C) (fun u ↦ x u.1))
    (no : ISP (E.on fun u ↦ ¬ C u) (fun u ↦ x u.1)) : ISP E x := by
  obtain ⟨p,a,he,ht,hw⟩ := h
  obtain ⟨q,b,hf,bt,bw⟩ := yes
  obtain ⟨r,c,hg,ct,cw⟩ := no
  let d := fun u ↦ if t : C u then b ⟨u, t⟩ else c ⟨u, t⟩
  have db : (fun u : {u // C u} ↦ d u.1) = b := funext fun u ↦ by simp [d, u.2]
  have dc : (fun u : {u // ¬ C u} ↦ d u.1) = c := funext fun u ↦ by simp [d, u.2]
  have dt : Time E.N (fun u ↦ (d u).time) := by
    apply by_parts (C := C)
    · rw [← db] at bt; exact bt
    · rw [← dc] at ct; exact ct
  have dw : Small E.N E.pre (fun u ↦ (d u).bits) := by
    apply by_parts (C := C)
    · rw [← db] at bw; exact bw
    · rw [← dc] at cw; exact cw
  refine ⟨.branch p q r, fun u ↦ (a u).join (d u), ?_,
    (ht.add dt).add (.const 1), hw.max dw⟩
  intro u
  dsimp only
  have hh := he u
  by_cases hu : C u
  · simp only [decide_eq_true hu] at hh
    rw [show d u = _ from congrFun db ⟨u, hu⟩]
    exact .branchT hh (hf ⟨u, hu⟩)
  · simp only [decide_eq_false hu] at hh
    rw [show d u = _ from congrFun dc ⟨u, hu⟩]
    exact .branchF hh (hg ⟨u, hu⟩)

end GroupOptimization.GroupSFM.Machine.ISP
