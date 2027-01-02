import GroupOptimization.DeltaModularIP.Shared.Program.ReuseRegularAdapter
import GroupOptimization.DeltaModularIP.Shared.Window.Working

/-!
# Native-input preprocessing for arbitrary fixed Δ

Branch on the column count before constructing the arithmetic unit.
With no columns the only candidate is the empty vector. With columns,
full rank permits construction of the unit from a nonzero matrix entry.
The proof uses the literal-free scan of TrimodularIP.Timing.Empty.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Window

open Matrix Polyhedra IP GroupConstrainedIP Certificates GroupSFM GroupSFM.Machine
open TrimodularIP.Program TrimodularIP.Short.Translation
open scoped Classical

variable {Ω : Type} {E : Env Ω} {I : Ω → Instance} {Δ : ℕ}

theorem emptyAct (arg : Act E (fun i ↦ (I i).input)) (hn : ∀ i, (I i).n = 0) :
    Computes E (fun i ↦ Reply (I i) Δ) := by
  let C := fun i ↦ ∀ j, 0 ≤ (I i).b j
  have ht := nonnegativeAct (b := fun i ↦ (I i).b) arg.snd.fst
  have hz (i) (x : Vec ℤ (I i).n) : x = 0 := by
    ext j
    have := j.isLt
    have := hn i
    omega
  have he : Act E (fun i ↦ .integerVector (0 : Vec ℤ (I i).n)) :=
    actCongr arg.snd.snd (fun i ↦ congrArg Value.integerVector (hz i _))
  refine branchAct (C := C) ht ?_ ?_
  · have hc := actOn he C
    have no := hc.len.bool false
    have out := no.pair ((hc.len.bool true).pair (no.pair hc))
    refine ⟨_,out,fun i ↦ .inl ⟨.optimal 0,rfl,⟨?_,?_⟩,.inl (hn i.val)⟩⟩
    · have hb : 0 ≤ (I i.val).b := i.2
      simpa only [mulVec_zero] using hb
    intro x _
    rw [hz i.val x]
  have no := (actOn he (fun i ↦ ¬ C i)).len.bool false
  refine ⟨_,no.pair (no.pair no),fun i ↦ .inl ⟨.infeasible,rfl,fun x hx ↦ i.2 ?_,.inr rfl⟩⟩
  rwa [hz i.val x,mulVec_zero] at hx

theorem positiveAct (hΔ : 1 ≤ Δ) (arg : Act E (fun i ↦ (I i).input))
    (hI : ∀ i, (I i).Promised Δ) (hn : ∀ i, 0 < (I i).n) :
    Computes E (fun i ↦ Reply (I i) Δ) := by
  have u := Program.seedOfFull (I := I) arg (fun i ↦ (hI i).1) hn
  obtain ⟨x,hx,hp⟩ := prepareAct (I := I) hΔ u arg hI
  choose y z eq using fun i ↦ (hp i).status_eq
  let C := fun i ↦ status (x i) = 0
  have test : Act E (fun i ↦ .bit (decide (C i))) :=
    mapAct u (actCongr hx eq) fun D h ↦ h.fst.fst.eq (Run.zero D)
  refine branchAct (C := C) test ?_ ?_
  · have no := (actOn arg.snd.snd.len C).bool false
    exact ⟨_,no.pair (no.pair no),fun i ↦ .inl
      ⟨.infeasible,rfl,(hp i.val).inactive i.2,.inr rfl⟩⟩
  let N := fun i ↦ ¬ C i
  obtain ⟨Q,hq,ok⟩ := activeAct (I := fun i : {i // N i} ↦ I i.val)
    (actOn u N) (actOn arg N) (actOn hx N) (fun i ↦ hp i.val) (fun i ↦ i.2)
  have yes := (actOn arg.snd.snd.len N).bool true
  exact ⟨_,yes.pair hq,fun i ↦ .inr ⟨Q i,rfl,ok i,hn i.val⟩⟩

theorem compute (hΔ : 1 ≤ Δ) (arg : Act E (fun i ↦ (I i).input))
    (hI : ∀ i, (I i).Promised Δ) : Computes E (fun i ↦ Reply (I i) Δ) := by
  let C := fun i ↦ (I i).n = 0
  refine branchAct (C := C) arg.snd.snd.len.empty ?_ ?_
  · exact emptyAct (I := fun i : {i // C i} ↦ I i.val) (actOn arg C) (fun i ↦ i.2)
  exact positiveAct (I := fun i : {i // ¬ C i} ↦ I i.val) hΔ (actOn arg (fun i ↦ ¬ C i))
    (fun i ↦ hI i.val) (fun i ↦ Nat.pos_of_ne_zero i.2)

end GroupOptimization.DeltaModularIP.Shared.Window

end

/-!
# Continuation after preprocessing

The sole bounded optimization call takes place on the active branch.
The charged decoder reads a point only on success and tags that point
with the improving ray exactly when the original LP was unbounded.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Window

open Matrix Polyhedra IP GroupConstrainedIP Certificates GroupSFM GroupSFM.Machine
open TrimodularIP.Program TrimodularIP.Short.Translation
open scoped Classical

variable {Δ : ℕ} {Ω : Type} {E : Env Ω} {I : Ω → Instance} {Q : ∀ i, Query (I i) Δ}
  {a : ∀ i, Option (Vec ℤ (I i).n)}

theorem Query.recoverCode (hn : SP E (fun i ↦ .idx (I i).n))
    (ha : SP E (fun i ↦ Query.vector (a i))) (hd : SP E (fun i ↦ Query.vector (Q i).ray)) :
    SP E (fun i ↦ .ipAnswer ((Q i).recover (a i))) := by
  obtain ⟨fa,hx⟩ := unpackCode (x := a) hn (ha.congr fun i ↦ (vector_eq (a i)).symm)
  obtain ⟨fd,hy⟩ := unpackCode (x := fun i ↦ (Q i).ray) hn
    (hd.congr fun i ↦ (vector_eq (Q i).ray).symm)
  have he := fd.holds.ite ((Run.yes E).both (hx.both hy)) ((Run.no E).both hx)
  refine (fa.holds.ite ((Run.yes E).both he) ((Run.no E).both (Run.no E))).congr fun i ↦ ?_
  unfold recover
  cases a i <;> cases (Q i).ray <;> rfl

variable {P : Instance → Prop}

def hasBox : Value → Prop
  | .pair (.bit true) _ => True
  | _ => False

theorem splitReply {J : Instance} {x : Value} (h : Reply J Δ x) :
    ∃ y, x = .pair (.bit (decide (hasBox x))) y ∧
      (hasBox x → ∃ Q : Query J Δ, y = Q.input ∧ Q.Valid ∧ 0 < J.n) ∧
      (¬hasBox x → ∃ a, y = .ipAnswer a ∧ J.Correct a) := by
  rcases h with ⟨a,rfl,ha,_⟩|⟨Q,rfl,hq,hn⟩
  · exact ⟨.ipAnswer a,by rw [decide_eq_false (by simp [hasBox])],fun h ↦ False.elim h,
      fun _ ↦ ⟨a,rfl,ha⟩⟩
  exact ⟨Q.input,by rw [decide_eq_true (by trivial)]; rfl,fun _ ↦ ⟨Q,rfl,hq,hn⟩,
    fun h ↦ (h trivial).elim⟩

end GroupOptimization.DeltaModularIP.Shared.Window

end
