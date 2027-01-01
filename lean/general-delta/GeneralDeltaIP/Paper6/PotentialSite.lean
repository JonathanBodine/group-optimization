import GeneralDeltaIP.Paper6.PotentialBatch
import GeneralDeltaIP.Paper6.PotentialTube

/-! # Machine operations on signed sites and their tags -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Potential

open Finset Matrix Stable Stable.Box
open Stable.Clause (Literal)
open GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

open WalkLP

variable {n : ℕ}

def num : Site n → ℕ
  | none => 0
  | some (v,_) => v.val+1

def phase : Site n → Bool
  | none => false
  | some (_,a) => a

theorem site_eq (p : Site n) : site p = .pair (.idx (num p)) (.bit (phase p)) := by
  cases p <;> rfl

variable {Ω : Type} {E : Env Ω} {n : Ω → ℕ} {p q : ∀ i, Site (n i)}
  {u v : ∀ i, Literal (Fin (n i))} {b c : Ω → Bool}

theorem bitTest (h : SP E (fun i ↦ .bit (b i))) : SP E (fun i ↦ .bit (decide (b i = true))) :=
  h.congr fun i ↦ by simp

theorem bitConst (E : Env Ω) (a : Bool) : SP E (fun _ ↦ .bit a) :=
  (RoundCode.flag (s := fun _ ↦ a) (side a)).congr fun _ ↦ by simp

theorem bitEq (h : SP E (fun i ↦ .bit (b i))) (k : SP E (fun i ↦ .bit (c i))) :
    SP E (fun i ↦ .bit (decide (b i = c i))) :=
  ((bitTest h).ite k k.not).congr fun i ↦ by cases b i <;> cases c i <;> simp

theorem unpack (h : SP E (fun i ↦ site (p i))) :
    SP E (fun i ↦ .idx (num (p i))) ∧ SP E (fun i ↦ .bit (phase (p i))) := by
  have u := h.congr (fun i ↦ site_eq (p i))
  exact ⟨u.fst,u.snd⟩

theorem equalSite (h : SP E (fun i ↦ site (p i))) (k : SP E (fun i ↦ site (q i))) :
    SP E (fun i ↦ .bit (decide (p i = q i))) := by
  refine (((unpack h).1.eq (unpack k).1).conj (bitEq (unpack h).2 (unpack k).2)).iff ?_
  intro i
  cases p i <;> cases q i <;> simp [num,phase,Prod.ext_iff,Fin.ext_iff]

theorem litSite (size : SP E (fun i ↦ .idx (n i)))
    (a : SP E (fun i ↦ (states (n i)).key (u i))) :
    SP E (fun i ↦ site (some (u i))) := by
  obtain ⟨j,b⟩ := nodeParts size a
  exact (j.add (.one E)).both ((RoundCode.flag b).congr (y := fun i ↦ .bit (u i).2)
    fun _ ↦ by simp)

theorem flippedSite (size : SP E (fun i ↦ .idx (n i)))
    (a : SP E (fun i ↦ (states (n i)).key (u i))) :
    SP E (fun i ↦ site (some (Tube.rev (u i)))) := by
  obtain ⟨j,b⟩ := nodeParts size a
  exact (j.add (.one E)).both ((RoundCode.flag b).not.congr (y := fun i ↦ .bit (!(u i).2))
    fun _ ↦ by simp)

theorem equalLit (_size : SP E (fun i ↦ .idx (n i)))
    (a : SP E (fun i ↦ (states (n i)).key (u i))) (z : SP E (fun i ↦ (states (n i)).key (v i))) :
    SP E (fun i ↦ .bit (decide (u i = v i))) :=
  (a.eqFin z).iff fun i ↦ (states (n i)).e.symm.injective.eq_iff

theorem noneSite (E : Env Ω) (n : Ω → ℕ) : SP E (fun i ↦ site (n := n i) none) :=
  (Run.const E 0).both (bitConst E false)

theorem siteValue {x : ∀ i, Fin (n i) → ℤ} (arg : SP E (fun i ↦ .integerVector (x i)))
    (pkey : SP E (fun i ↦ site (p i))) :
    SP E (fun i ↦ .rat (value (x i) (p i))) := by
  let live := fun i ↦ p i ≠ none
  have flag : SP E (fun i ↦ .bit (decide (live i))) := (equalSite pkey (noneSite E n)).neg
  refine flag.branch ?_ ?_
  · have l := E.on_lift live
    choose v ev using fun i : Subtype live ↦ Option.ne_none_iff_exists'.mp i.2
    have key : SP (E.on live) (fun i ↦ site (some (v i))) :=
      (pkey.pull l).congr fun i ↦ congrArg site (ev i)
    have a : SP (E.on live) (fun i ↦ .idx (v i).1.val) :=
      ((unpack key).1.sub (Run.one _)).congr fun i ↦ by simp [num]
    have z := (arg.pull l).entry a
    refine ((bitTest (unpack key).2).ite z z.negQ).congr fun i ↦ ?_
    rw [ev]
    cases h : (v i).2 <;> simp [phase,value,atLit,act,h]
  refine (Run.const _ 0).castQ.congr fun i ↦ ?_
  have e : p i.1 = none := not_not.mp i.2
  simp [e,value]

end GroupOptimization.GeneralDeltaIP.Paper.S6.Potential
