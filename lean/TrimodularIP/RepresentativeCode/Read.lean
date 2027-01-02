import TrimodularIP.RepresentativeCode.State

/-! # Machine access to the LP search, witness lift and state update -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.RepresentativeCode

open Matrix Finset Circuits Representatives Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

variable {m n p : ℕ} {M : Mat ℤ m n}

open Sites Toolkit

structure Available {Ω : Type} (E : Env Ω) (J : Ω → Job) : Prop where
  m : SP E (fun u ↦ .idx (J u).m)
  p : SP E (fun u ↦ .idx (J u).p)
  d : SP E (fun u ↦ .idx (J u).d.val)
  A : SP E (fun u ↦ .mat (J u).A)
  I : SP E (fun u ↦ .mask (J u).I)
  S : SP E (fun u ↦ .mask (J u).S)
  r : SP E (fun u ↦ .integerVector (J u).r)
  b : SP E (fun u ↦ .rats (J u).b)
  δ : SP E (fun u ↦ .rat (J u).δ)
  x : SP E (fun u ↦ .integerVector (J u).x)

variable {Ω : Type} {E : Env Ω} {J : Ω → Job} {c : ∀ u, (J u).Color}
    {k : Ω → ℕ} {i : ∀ u, Fin (J u).n}

namespace Available

variable (H : Available E J)
include H

theorem pull {Ω' : Type} {D : Env Ω'} {π : Ω' → Ω} (l : Lift D E π) :
    Available D (fun u ↦ J (π u)) :=
  ⟨H.m.pull l,H.p.pull l,H.d.pull l,H.A.pull l,H.I.pull l,H.S.pull l,
    H.r.pull l,H.b.pull l,H.δ.pull l,H.x.pull l⟩

theorem T : SP E (fun u ↦ .integerMatrix (J u).T) :=
  equationsCode (eraseCode H.A H.I H.m) H.m (fun u ↦ exteriorUnit _ _ (J u).P.unit)

theorem L : SP E (fun u ↦ .integerMatrix (J u).L) :=
  liftCode H.A H.I H.m (fun u ↦ (J u).P.unit)

theorem color (hc : SP E (fun u ↦ .indices fun j ↦ (c u j).val)) :
    SP E (fun u ↦ .integerVector ((J u).G (c u) (J u).d)) :=
  computedCode H.p H.I H.r hc H.L H.d

theorem witness (hc : SP E (fun u ↦ .indices fun j ↦ (c u j).val)) :
    SP E (fun u ↦ .integerVector ((J u).witness (c u))) := by
  have g := H.color hc
  have y := optimizeCode H.T H.x g (fun u ↦ (J u).tu) (fun u ↦ (J u).nonneg)
  have t := trialCode H.T H.x y (fun u ↦ (J u).tu) (fun u ↦ (J u).ker)
    (fun u ↦ (J u).best (c u))
  exact findCode H.S H.b H.δ g t

theorem fresh (hc : SP E (fun u ↦ .indices fun j ↦ (c u j).val)) :
    SP E (fun u ↦ .integerVector ((J u).fresh (c u))) := by
  have ht : SP E (fun u ↦ .mat (overQ (J u).L)) := H.L
  have hq := H.witness hc
  refine H.I.len.vector fun D l hi ↦ ?_
  exact (((ht.pull l).line hi).dot (hq.pull l)).congr fun u ↦ by
    simp [overQ,Job.fresh,mulVec,dotProduct]

end Available

def encode {J : Job} {c₀ : J.Color} {k : ℕ} (s : J.State c₀ k) :=
  Value.pair (.indices fun i ↦ (s.c i).val) (.integerMatrix s.Z)

theorem addedCode (H : Available E J) (hi : SP E (fun u ↦ .idx (i u).val))
    {s : ∀ u, (J u).State (c u) (i u).val} (hs : SP E (fun u ↦ encode (s u))) :
    SP E (fun u ↦ .integerMatrix (s u).added) := by
  have hf := H.fresh (c := fun u ↦ (s u).c) hs.fst
  have hz : SP E (fun u ↦ .integerMatrix (s u).Z) := hs.snd
  refine H.I.len.vec fun D l hj ↦ ?_
  have row := (hz.pull l).get (i := fun u ↦ u.2) hj
  exact ((hj.eqFin (hi.pull l)).ite (hf.pull l) row).congr fun u ↦ by
    by_cases e : u.2 = i u.1
    · rw [ite_eq_left e,e,Job.State.self]
    rw [ite_eq_right e,Job.State.others _ e]

theorem advanceCode (H : Available E J) (hi : SP E (fun u ↦ .idx (i u).val))
    {s : ∀ u, (J u).State (c u) (i u).val} (hs : SP E (fun u ↦ encode (s u))) :
    ∃ t : ∀ u, (J u).State (c u) ((i u).val+1), SP E (fun u ↦ encode (t u)) := by
  have hc : SP E (fun u ↦ .indices fun j ↦ ((s u).c j).val) := hs.fst
  have hw := H.witness hc
  have hz := addedCode H hi hs
  have ha := orthRowsCode (restrictCode H.A H.I H.m) H.m
  have he (u) := describes_image (interior_unit (J u).A (J u).I (J u).P.unit)
  obtain ⟨c',hc',h⟩ := correctCode H.p H.I H.r hc hz ha (fun u ↦ (J u).P)
    (fun u ↦ (s u).valid) (fun u ↦ image_restricted _ _ ▸ he u)
    (fun u ↦ (s u).list) (fun u ↦ (s u).third)
  refine ⟨fun u ↦ (s u).advance (c' u) (h u).1 (h u).2,?_⟩
  exact ((nonzeroProgram hw).ite (hc'.both hz) hs).congr fun u ↦ by
    dsimp only
    unfold Job.State.advance
    by_cases e : (J u).witness (s u).c ≠ 0
    · rw [ite_eq_left e,dite_eq_left e]; rfl
    rw [ite_eq_right e,dite_eq_right e]; rfl

end GroupOptimization.TrimodularIP.RepresentativeCode
