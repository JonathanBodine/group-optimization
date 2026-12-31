import GeneralDeltaIP.FlowRepair.Basic

/-! # Private copies of terminal vertices and unit connectors -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Tables.Instance

open Finset Matrix
open scoped Classical
open FlowPrivate Terminals ResiduePatterns

variable {G : Type} [AddCommGroup G] {r : ℕ} {J : Instance G}
  {E : Type} {R : J.Roots E} {t : ℚ}

abbrev Slot (J : Instance G) :=
  {p : Fin J.s × Fin 3 // (J.A p.1 p.2).isSome}

def loc (p : J.Slot) := (J.A p.val.1 p.val.2).get p.property

omit [AddCommGroup G] in
theorem at_loc (p : J.Slot) : J.A p.val.1 p.val.2 = some (loc p) :=
  (Option.some_get p.property).symm

abbrev Wide (J : Instance G) := Fin J.n ⊕ J.Slot
abbrev Edge (J : Instance G) (U : Finset E) := U ⊕ (J.Slot × Bool)

def embed (J : Instance G) (x : State (Fin J.n)) : State J.Wide := (.inl x.1,x.2)

def port (p : J.Slot) (b : Bool) : State J.Wide := (.inr p,b)

def join (p : J.Slot) (b : Bool) : Dart J.Wide where
  tail := port p b
  head := J.embed (if b then loc p else mate (loc p))
  diff := by simp [port,embed]

namespace Roots

variable (R : J.Roots E) (U : Finset E)

def src (u : E) : J.Slot := ⟨(R.table u,R.plus u),by simp [R.atPlus]⟩
def dst (u : E) : J.Slot := ⟨(R.table u,R.minus u),by simp [R.atMinus]⟩

omit [AddCommGroup G] in
theorem src_eq (u : E) : loc (R.src u) = (R.dart u).tail :=
  Option.some.inj ((at_loc (R.src u)).symm.trans (R.atPlus u))

omit [AddCommGroup G] in
theorem dst_eq (u : E) : loc (R.dst u) = (R.dart u).head :=
  Option.some.inj ((at_loc (R.dst u)).symm.trans (R.atMinus u))

def link (u : E) : Dart J.Wide where
  tail := port (R.src u) true
  head := port (R.dst u) true
  diff := by
    intro eq
    have := congrArg loc (Sum.inr.inj eq)
    rw [src_eq,dst_eq] at this
    exact (R.dart u).diff (congrArg Prod.fst this)

def network : J.Edge U → Dart J.Wide
  | .inl u => R.link u
  | .inr e => join e.1 e.2

def label (H : AddSubgroup G) : J.Edge U → G ⧸ H
  | .inl u => QuotientAddGroup.mk' H (R.gain u)
  | .inr _ => 0

def large (H : AddSubgroup G) := gainLift (R.network U) (R.label U H)

end Roots

end GroupOptimization.GeneralDeltaIP.Flow.Tables.Instance
