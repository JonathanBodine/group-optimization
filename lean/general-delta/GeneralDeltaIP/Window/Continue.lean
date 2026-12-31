import GeneralDeltaIP.Window.Program

/-!
# Continuation after preprocessing

The sole bounded optimization call takes place on the active branch.
The charged decoder reads a point only on success and tags that point
with the improving ray exactly when the original LP was unbounded.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Window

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

/-- An implementation of the bounded step can instead be supplied directly
as a uniform construction on families of inputs. -/
def ContinuationOn (Δ : ℕ) (P : Instance → Prop) : Prop :=
  ∀ {Ω : Type} {E : Env Ω} {I : Ω → Instance} {Q : ∀ i, Query (I i) Δ},
    Act E (fun i ↦ (I i).input) → Act E (fun i ↦ (Q i).input) →
    (∀ i, P (I i)) → (∀ i, 0 < (I i).n) → (∀ i, (Q i).Valid) →
    Computes E (fun i out ↦ ∃ a, out = Query.vector a ∧ (Q i).Best a)

variable {P : Instance → Prop}

theorem BoxSolverOn.continuation (h : BoxSolverOn Δ P) : ContinuationOn Δ P := by
  obtain ⟨q,d,e,run⟩ := h
  intro Ω E I Q arg data hI hn hQ
  have sz := (indexBound arg.fst.len).add (indexBound arg.snd.snd.len)
  exact subroutine (arg.pair data) sz fun i ↦ run (I i) (Q i) (hI i) (hn i) (hQ i)

theorem continueAct (full : ∀ I, P I → I.Promised Δ) (solve : ContinuationOn Δ P)
    (arg : Act E (fun i ↦ (I i).input)) (data : Act E (fun i ↦ (Q i).input))
    (hI : ∀ i, P (I i)) (hn : ∀ i, 0 < (I i).n) (hQ : ∀ i, (Q i).Valid) :
    Computes E (fun i out ↦ ∃ a, out = .ipAnswer a ∧ (I i).Correct a) := by
  obtain ⟨_,hout,ok⟩ := solve (Q := Q) arg data hI hn hQ
  choose a eq ha using ok
  have u := Program.seedOfFull (I := I) arg (fun i ↦ (full _ (hI i)).1) hn
  have src := arg.snd.snd.len.pair ((actCongr hout eq).pair data.snd.fst)
  have sol := mapAct u src fun _ x ↦ Query.recoverCode (Q := Q) (a := a)
    x.fst x.snd.fst x.snd.snd
  exact ⟨_,sol,fun i ↦ ⟨_,rfl,(hQ i).correct (ha i)⟩⟩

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

theorem of_continuationOn (hΔ : 1 ≤ Δ) (full : ∀ I, P I → I.Promised Δ)
    (solve : ContinuationOn Δ P) : SolvesOn P := by
  apply Program.finish
  intro Ω E I arg hI
  obtain ⟨x,hx,hp⟩ := compute (I := I) hΔ arg (fun i ↦ full _ (hI i))
  choose y eq active done using fun i ↦ splitReply (hp i)
  have out := actCongr hx eq
  let C := fun i ↦ hasBox (x i)
  refine branchAct (C := C) out.fst ?_ ?_
  · choose Q enc valid hn using fun i : {i // C i} ↦ active i.val i.property
    exact continueAct (Q := Q) full solve (actOn arg C) (actCongr (actOn out.snd C) enc)
      (fun i ↦ hI i.val) hn valid
  exact ⟨_,actOn out.snd (fun i ↦ ¬ C i),fun i ↦ done i.val i.property⟩

/-- Extra input promises are available to the solver unchanged. -/
theorem reduceOn (hΔ : 1 ≤ Δ) (full : ∀ I, P I → I.Promised Δ)
    (solve : BoxSolverOn Δ P) : SolvesOn P :=
  of_continuationOn hΔ full solve.continuation

/-- Full native-input algorithm conditional on the bounded solver. -/
theorem reduce (hΔ : 1 ≤ Δ) (solve : BoxSolver Δ) : SolvableAt Δ :=
  reduceOn hΔ (fun _ h ↦ h) solve

end GroupOptimization.GeneralDeltaIP.Window
