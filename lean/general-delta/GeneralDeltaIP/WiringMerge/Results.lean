import GeneralDeltaChallenges.WiringGap

/-! # Reintroducing a bulk equality across an unmarked gap -/

namespace GroupOptimization.GeneralDeltaIP.Wiring

open Anchors Signal Relations

variable {n : ℕ}

private def view (t : Bool) (a b : State (n+1)) :=
  if t then together b a else together a b

private theorem view_at (t : Bool) (a b : State (n+1)) (i : Fin (n+1)) :
    view t a b (i,t) = a i := by cases t <;> rfl

private theorem restore {D : Anchors.Panel n} {t : Bool} {i j : Fin (n+1)} (h : gap D t i j)
    (w v : Bits (Label n)) (eq : ∀ u ∈ D.bulk ∪ D.pins, v u = w u) :
    w (i,t) = w (j,t) ∧ agrees (omitEnd D (j,t)) v ↔ agrees D w := by
  have bulkEq (u) (hu : u ∈ D.bulk) := eq u (.inl hu)
  have tieEq (u z) (tie : D.tie u z) : v u = v z ↔ w u = w z := by
    obtain ⟨hu,hz⟩ := D.uses u z tie
    rw [eq u (.inr hu), eq z (.inr hz)]
  constructor
  · rintro ⟨ij,bulk,ties⟩
    have centre (u) (hu : u ∈ D.bulk) : w (i,t) = w u := by
      by_cases hit : u = (j,t)
      · rwa [hit]
      have keep : (i,t) ∈ (omitEnd D (j,t)).bulk :=
        ⟨h.2.1,fun e ↦ h.1.ne (congrArg Prod.fst e)⟩
      rw [← bulkEq _ h.2.1, ← bulkEq _ hu]
      exact bulk _ keep _ ⟨hu,hit⟩
    exact ⟨fun u hu z hz ↦ (centre u hu).symm.trans (centre z hz),
      fun u z tie ↦ (tieEq u z tie).mp (ties u z tie)⟩
  · rintro ⟨bulk,ties⟩
    refine ⟨bulk _ h.2.1 _ h.2.2.1, ?_, fun u z tie ↦ (tieEq u z tie).mpr (ties u z tie)⟩
    intro u hu z hz
    rw [bulkEq u hu.1, bulkEq z hz.1]
    exact bulk _ hu.1 _ hz.1

theorem mergeOf (cpy : Copies) : Merge := by
  intro n U D t i j h old
  have lt := h.1
  let l : Fin (n+1) := ⟨j.val-1,by omega⟩
  have adj : l.val + 1 = j.val := by simp only [l]; omega
  have le : i ≤ l := by omega
  obtain ⟨f,move,copy,off⟩ := cpy U l i
  have fixed (u) (hu : (u,t) ∈ D.bulk ∪ D.pins) : f u = u := by
    apply off
    rw [min_eq_right le, max_eq_left le]
    by_cases inside : i < u ∧ u < j
    · exact (h.2.2.2.2 u inside.1 inside.2 hu).elim
    omega
  have start : U.allows (fun a b ↦ agrees (omitEnd D (j,t)) (view t a b)) := by
    cases t
    · exact old
    · exact U.mirror old
  have result : U.allows (fun a b ↦ agrees D (view t a b)) := by
    apply U.pull move (U.guard start l j adj)
    rintro a _ b rfl
    simp only [Function.comp_apply, copy, fixed j (.inl h.2.2.1)]
    rw [← view_at t a b i, ← view_at t a b j]
    apply restore h
    rintro ⟨u,s⟩ hu
    by_cases eq : s = t
    · subst s
      rw [view_at,view_at,Function.comp_apply,fixed u hu]
    cases s <;> cases t <;> first | rfl | exact (eq rfl).elim
  cases t
  · exact result
  · exact U.mirror result

end GroupOptimization.GeneralDeltaIP.Wiring
