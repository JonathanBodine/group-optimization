import GeneralDeltaIP.Paper6.PotentialWords

/-! # Theorem 6.7, simultaneous strongly polynomial lists -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Potential

open Finset Matrix Stable Stable.Box
open Stable.Clause (Literal)
open GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

open Certificates TrimodularIP.Program

namespace Cluster

def Live (P : Cluster) := ∀ i, (P.part i).Live

def reply (P : Cluster) (g d : ℕ) (v : Value) := ∃ X, v = .list P.code X ∧ P.Hits g d X

variable {Ω : Type} {E : Env Ω} {P : Ω → Cluster} {X : ∀ i, (P i).Stock}

theorem liveCode (arg : SP E (fun i ↦ (P i).input)) :
    SP E (fun i ↦ .bit (decide (P i).Live)) := by
  refine (arg.snd.len.all (R := fun i j ↦ ((P i).part j).Live) ?_).iff fun _ ↦ Iff.rfl
  intro F l j
  have u := ((arg.snd.pull l).get (i := fun i ↦ i.2) j).snd.snd.fst
  refine (u.len.all (R := fun i k ↦ 0 < (((P i.1).part i.2).T k).m) ?_).iff fun _ ↦ Iff.rfl
  exact fun G r k ↦ (Run.const G 0).lt ((u.pull r).get (i := fun i ↦ i.2) k).len

theorem finish (g d : ℕ) (ok : ∀ i j, ((P i).part j).Covers g d (X i j))
    (arg : Act E (fun i ↦ (P i).input)) (data : Act E (fun i ↦ (P i).stock (X i))) :
    Computes E (fun i ↦ (P i).reply g d) := by
  let C := fun i ↦ (P i).ready (X i)
  have test := mapAct arg.fst data fun _ z ↦ readyCode (P := P) (X := X) z
  refine branchAct (C := C) test ?_ ?_
  · obtain ⟨t,hit⟩ := PolyHit.polynomialHits g (d+1)
    have out := mapAct (actOn arg.fst C) (actOn (arg.pair data) C) fun F z ↦
      outputCode (E := F) (P := fun i ↦ P i.1) (X := fun i ↦ X i.1) (fun i ↦ i.2) t z.fst z.snd
    exact ⟨_,out,fun i ↦ ⟨_,rfl,(P i.1).assemble (X i.1) (ok i.1) i.2 hit⟩⟩
  let B := fun i ↦ ¬ C i
  have out := mapAct (actOn arg.fst B) (actOn arg B) fun F _ ↦ empty (E := F) (fun i ↦ (P i.1).code)
  exact ⟨_,out,fun i ↦ ⟨_,rfl,(P i.1).missing (X i.1) (ok i.1) i.2⟩⟩

theorem solveLive (r g d : ℕ) (valid : ∀ i j, ((P i).part j).Valid r) (live : ∀ i, (P i).Live)
    (arg : Act E (fun i ↦ (P i).input)) : Computes E (fun i ↦ (P i).reply g d) := by
  let m := fun i ↦ (P i).q
  let Q := fun i j out ↦ ∃ X, out = Value.list ((P i).part j).code X ∧ ((P i).part j).Covers g d X
  have body : ∀ F : Env (Steps m), Act F (fun i ↦ (P i.1).input) →
      Act F (fun i ↦ .idx i.2.val) → Computes F (fun i ↦ Q i.1 i.2) := by
    intro F a j
    have one := mapAct a.fst (a.snd.pair j) fun _ z ↦ z.fst.get (i := fun i ↦ i.2) z.snd
    exact Component.liveLists (E := F) (J := fun i ↦ (P i.1).part i.2) r g d
      (fun i ↦ valid i.1 i.2) (fun i ↦ live i.1 i.2) a.fst one
  obtain ⟨y,out,h⟩ := tabulateAct (p := Q) (n := m) arg arg.snd.len body
  choose X eq ok using h
  have table : Act E (fun i ↦ (P i).stock (X i)) :=
    actCongr out fun i ↦ congrArg (Value.vec (m i)) (funext (eq i))
  exact finish g d ok arg table

theorem solve (r g d : ℕ) (valid : ∀ i j, ((P i).part j).Valid r)
    (arg : Act E (fun i ↦ (P i).input)) : Computes E (fun i ↦ (P i).reply g d) := by
  let C := fun i ↦ (P i).Live
  have test := mapAct arg.fst arg fun _ z ↦ liveCode (P := P) z
  refine branchAct (C := C) test ?_ ?_
  · exact solveLive (P := fun i : Subtype C ↦ P i.1) r g d (fun i ↦ valid i.1)
      (fun i ↦ i.2) (actOn arg C)
  let B := fun i ↦ ¬ C i
  have out := mapAct (actOn arg.fst B) (actOn arg B) fun F _ ↦ empty (E := F) (fun i ↦ (P i.1).code)
  refine ⟨_,out,fun i ↦ ⟨_,rfl,by simp,?_⟩⟩
  intro H a b f size label x hx
  exact (i.2 fun j k ↦ Nat.zero_lt_of_lt ((x j).2 k).isLt).elim

end Cluster

theorem simultaneous : Simultaneous := by
  intro r g d
  let Ω := {P : Cluster // ∀ j, (P.part j).Valid r}
  let N := fun i : Ω ↦ i.1.size
  let src := fun i : Ω ↦ i.1.input
  have words : Time N (fun i ↦ (src i).words) := Cluster.words (P := fun i : Ω ↦ i.1)
  let E := make N src words
  have arg : Act E src := Act.arg _ rfl
  obtain ⟨y,out,ok⟩ := Cluster.solve (P := fun i : Ω ↦ i.1) r g d (fun i ↦ i.2) arg
  obtain ⟨p,u,e,run⟩ := Act.finish (N := N) (src := src) (h := words)
    (accept := fun i ↦ i.1.reply g d) out ok
  exact ⟨p,u,e,fun P h ↦ run ⟨P,h⟩⟩

end GroupOptimization.GeneralDeltaIP.Paper.S6.Potential
