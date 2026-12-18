import GroupOptimization.Minimization.HeightOutput

/-!
# Comparing entries of explicit arrays

Choose a minimum among eligible entries, breaking ties by the largest
index. The eligibility and order tests all run in the register language.
-/

namespace GroupOptimization.GroupSFM.Machine.Run

open Finset

variable {Ω : Type*} {E : Env Ω} {n : Ω → ℕ}
variable {x : ∀ u, Fin (n u) → ℚ} {z : Ω → ℚ}
variable {R : ∀ u, Fin (n u) → Prop} [∀ u, DecidablePred (R u)]

theorem cheapestQ (hx : SP E (fun u ↦ .rats (x u)))
    (hr : ∀ D : Env (Steps n), Lift D E Sigma.fst → SP D (fun i ↦ .idx i.2.val) →
      SP D (fun i ↦ .bit (decide (R i.1 i.2))))
    (h : ∀ u, (∃ i, R u i ∧ x u i = z u) ∧ ∀ i, R u i → z u ≤ x u i) :
    SP E (fun u ↦ .rat (z u)) := by
  let S := fun u (i : Fin (n u)) ↦ R u i ∧ ∀ j, R u j → x u i ≤ x u j
  have hh (u) : ∃ i, S u i := by
    obtain ⟨i,hi,he⟩ := (h u).1
    exact ⟨i,hi,fun j hj ↦ he.trans_le ((h u).2 j hj)⟩
  have hi := hx.len.selectIndex hh fun D l ha ↦ ?_
  · refine (hx.entry (j := fun u ↦ pick (hh u)) hi).congr fun u ↦ ?_
    obtain ⟨j,hj,he⟩ := (h u).1
    obtain ⟨h₁,h₂⟩ := pick_spec (hh u)
    rw [le_antisymm ((h₂ j hj).trans_eq he) ((h u).2 _ h₁)]
  · have hb := hr D l ha
    have hf := (hx.len.vec (x := fun u i ↦ .bit (decide (R u i))) hr).pull l
    refine hb.conj ((hx.len.pull l).all
      (R := fun i j ↦ R i.1 j → x i.1 i.2 ≤ x i.1 j) ?_)
    intro _ r hj
    exact ((hf.pull r).get (i := fun j ↦ j.2) hj).imp
      (((hx.pull l).entry ha |>.pull r).leQ ((hx.pull (r.trans l)).entry hj))

variable {a : ∀ u, Fin (n u) → ℤ}

theorem infInt (ha : SP E (fun u ↦ .heights (a u)))
    (hn : ∀ u, (Finset.univ : Finset (Fin (n u))).Nonempty) :
    SP E (fun u ↦ .rat (Finset.univ.inf' (hn u) (a u) : ℤ)) := by
  refine cheapestQ (R := fun _ _ ↦ True) ha (fun D _ _ ↦ yes D) fun u ↦ ?_
  obtain ⟨i,_,he⟩ := exists_mem_eq_inf' (hn u) (a u)
  exact ⟨⟨i,trivial,by rw [he]⟩,fun i _ ↦ Int.cast_le.mpr (inf'_le (a u) (mem_univ i))⟩

theorem supInt (ha : SP E (fun u ↦ .heights (a u)))
    (hn : ∀ u, (Finset.univ : Finset (Fin (n u))).Nonempty) :
    SP E (fun u ↦ .rat (Finset.univ.sup' (hn u) (a u) : ℤ)) := by
  have h := ha.len.vector (x := fun u i ↦ -(a u i : ℚ)) fun _ l hi ↦
    ((ha.pull l).entry hi).negQ
  have hp := cheapestQ (R := fun _ _ ↦ True) (z := fun u ↦ -((Finset.univ.sup' (hn u) (a u) : ℤ) : ℚ))
    h (fun D _ _ ↦ yes D) ?_
  · exact hp.negQ.congr fun u ↦ by simp
  · intro u
    obtain ⟨i,_,he⟩ := exists_mem_eq_sup' (hn u) (a u)
    refine ⟨⟨i,trivial,by simp [he]⟩,fun i _ ↦ ?_⟩
    exact neg_le_neg (Int.cast_le.mpr (le_sup' (a u) (mem_univ i)))

end GroupOptimization.GroupSFM.Machine.Run
