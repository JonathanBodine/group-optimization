import GeneralDeltaIP.Paper3.WallProgramWords
import GeneralDeltaIP.Paper3.WallProgramSearch
import GeneralDeltaIP.Paper3.WallProgramPhysical
import GeneralDeltaIP.Paper3.PhysicalBalance

/-! # Returning the signed step list and full retained-coordinate mask -/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3.Subwall.Program

open Matrix GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

open WallGraph GeneralDeltaIP.Wall Replication Relations Function OddPivot


open Grid Interior Subdivision

namespace Input

variable {G : Host} {n r h : ℕ}

section
variable {Ω : Type} {E : Env Ω} {G : Ω → Host} {n r h l : Ω → ℕ}

theorem memberCode {f : ∀ i, Fin (n i) → Fin (G i).N} {x : ∀ i, Fin (G i).N}
    (a : SP E fun i ↦ indices (f i)) (j : SP E fun i ↦ .idx (x i).val) :
    SP E fun i ↦ .bit (decide (x i ∈ Set.range (f i))) := by
  exact (a.len.any (R := fun i k ↦ f i k = x i) fun _ t k ↦
    ((a.pull t).get (i := fun i ↦ i.2) k).eqFin (j.pull t)).iff fun i ↦ Iff.rfl

theorem retainedCode {f : ∀ i, Fin (n i) → Fin (G i).N} {g : ∀ i, Fin (l i) → Fin (G i).N}
    (d : SP E fun i ↦ .idx (G i).N)
    (a : SP E fun i ↦ indices (f i)) (b : SP E fun i ↦ indices (g i)) :
    SP E fun i ↦ .mask (retained (G := G i) (f i) (g i)) := by
  refine d.mask fun F t x ↦ ?_
  have inX := memberCode (E := F) (G := fun i ↦ G i.1) (x := fun i ↦ i.2) (a.pull t) x
  have inY := memberCode (E := F) (G := fun i ↦ G i.1) (x := fun i ↦ i.2) (b.pull t) x
  exact (inX.neg.disj inY).iff fun i ↦ by simp [retained]

end

open GroupConstrainedIP.Certificates TrimodularIP.Program

theorem procedure (D B : ℕ) {E : Env (Instance D B)} (data : SP E Instance.data) :
    ∃ out, SP E out ∧ ∀ i, Instance.post i (out i) := by
  let u := fun i : Instance D B ↦ initialNode D B i.P i.fit
  have U : SP E (fun i ↦ (u i).data) :=
    initialCode D B (P := Instance.P) Instance.fit data.snd.fst data.snd.snd.fst
  obtain ⟨out,o,h⟩ := reduction (balanceCodeOf physical) routeCode D B (u := u) (H := Instance.H)
    U data.snd.snd.snd Instance.cap Instance.near
  choose M l e s eq good using h
  have a := o.congr eq
  let g := fun i ↦ (M i).steps ∘ e i
  have keep := retainedCode (G := Instance.G) (f := fun i ↦ i.P.list.f) (g := g)
    U.fst.snd.fst.len U.snd.fst a.fst.fst
  refine ⟨_,a.both keep,fun i ↦ ⟨_,g i,_,_,rfl,?_⟩⟩
  exact ⟨M i,l i,e i,s i,rfl,good i⟩

theorem extractionMachine : ExtractionMachine := by
  intro D B
  let N := Instance.cost (D := D) (B := B)
  let input := Instance.data (D := D) (B := B)
  let E := make N input Instance.words
  have arg : Act E input := Act.arg _ rfl
  have proc : Computes E Instance.post := by
    refine Gain.Reading.Core.chooseAct arg.fst arg fun F data ↦ ?_
    exact procedure D B data
  obtain ⟨_,data,ok⟩ := proc
  obtain ⟨q,d,e,run⟩ := Act.finish (N := N) (src := input)
    (h := Instance.words) (accept := Instance.post) data ok
  exact ⟨factor D B,q,d,e,by unfold factor; omega,
    fun {_ _ _ _} P H fit cap near ↦ run ⟨_,_,_,_,P,H,fit,cap,near⟩⟩

/-- A target order chosen by integer division loses at most a constant
factor on every input order beyond the threshold. -/
theorem proportional (D B r : ℕ) (large : 2 * factor D B ≤ r) :
    2 ≤ r / factor D B ∧ factor D B * (r / factor D B) ≤ r ∧
      r ≤ (2 * factor D B) * (r / factor D B) := by
  let C := factor D B
  have pos : 0 < C := by unfold C factor; omega
  have low : 2 ≤ r / C := (Nat.le_div_iff_mul_le pos).mpr large
  have eq := Nat.mod_add_div r C
  have rem := Nat.mod_lt r pos
  have prod := Nat.mul_le_mul_left C low
  refine ⟨low,Nat.mul_div_le _ _,?_⟩
  change r ≤ 2 * C * (r / C)
  rw [Nat.mul_assoc]
  omega

end Input

end GroupOptimization.GeneralDeltaIP.Paper.S3.Subwall.Program
