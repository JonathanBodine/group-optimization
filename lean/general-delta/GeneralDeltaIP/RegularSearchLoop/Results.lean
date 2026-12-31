import GeneralDeltaChallenges.RegularSearch
import GeneralDeltaIP.RegularIterate.Results
import GeneralDeltaIP.RegularShore.Results
import GeneralDeltaIP.TangleClosure.Cut
import GeneralDeltaIP.FiberCode.Branch
import GeneralDeltaIP.PathSize.Results
import GeneralDeltaIP.SignFinish.Results

/-! # Search by strictly decreasing the cardinality of a ready shore -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.RecoverRegular

open GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates BinaryCode Binary
open TrimodularIP.Margin TrimodularIP.Program TrimodularIP.RepresentativeCode
open scoped Classical

variable {n b h k : ℕ} {A : Mat n} {z : Value}

private def frame (A : Mat n) (b h k : ℕ) (v : Value) :=
  (∃ y, answer (space A) b h y ∧ v = .pair (.bit true) y) ∨
    ∃ S : Finset (Fin n), ready (space A) b S ∧ k + S.card ≤ n ∧ v = .pair (.bit false) (.mask S)

private theorem initial (A : Mat n) (b h : ℕ) :
    frame A b h 0 (.pair (.bit false) (.mask (Finset.univ : Finset (Fin n)))) := by
  refine .inr ⟨Finset.univ,⟨by simp [order],?_⟩,by simp,rfl⟩
  have zero (V : Space n) (hs : onSet V (Finset.univᶜ : Finset (Fin n))) : V = ⊥ := by
    apply le_bot_iff.mp
    intro x hx
    rw [Submodule.mem_bot]
    exact funext fun i ↦ hs x hx i (by simp)
  obtain ⟨up,lo,_⟩ := shores (space A) Finset.univᶜ
  rw [clear,zero _ up,zero _ lo]
  exact ⟨regular_bot,regular_bot⟩

private theorem frameSize (hz : frame A b h k z) :
    ∃ B : Mat n, size z ≤ size (matrix B) + n + n + 10 := by
  rcases hz with ⟨y,hy,rfl⟩ | ⟨S,_,_,rfl⟩
  · rcases hy with ⟨_,rfl⟩ | ⟨B,_,rfl⟩
    · exact ⟨A,le_trans (show size (.pair (.bit true) noResult) ≤ 10 from by decide)
        (Nat.le_add_left ..)⟩
    refine ⟨B,?_⟩
    apply (size_pair ..).trans
    have bound : size (withResult (matrix B)) ≤ 1 + size (matrix B) + 1 := size_pair ..
    change 1 + _ + 1 ≤ _
    omega
  refine ⟨A,(size_pair ..).trans ?_⟩
  have empty : (Value.mask S).width ≤ 0 := Finset.sup_le fun _ _ ↦ le_rfl
  have words : (Value.mask S).words = n + n + 1 := by
    simp [Value.mask,Value.words]
  change 1 + ((Value.mask S).words + (Value.mask S).width) + 1 ≤ _
  omega

private theorem update {Ω : Type} {src : Ω → Value} {d j : Ω → ℕ}
    {M : ∀ i, Mat (d i)} {v : Ω → Value} (step : Advance b h)
    (arg : Binary src (fun i ↦ SignTable.source (M i)))
    (raw : Binary src v) (ok : ∀ i, frame (M i) b h (j i) (v i)) :
    Procedure src (fun i ↦ frame (M i) b h (j i + 1)) := by
  let pending (i : Ω) := {S : Finset (Fin (d i)) // ready (space (M i)) b S ∧ j i + S.card ≤ d i}
  let done (i : Ω) := {y : Value // answer (space (M i)) b h y}
  refine Gain.tagged (A := pending) (B := done) (fun _ S ↦ .mask S.val) (fun _ y ↦ y.val)
    raw ?_ ?_ ?_
  · intro i
    rcases ok i with ⟨y,hy,eq⟩ | ⟨S,hs,le,eq⟩
    · exact .inr ⟨⟨y,hy⟩,eq⟩
    exact .inl ⟨⟨S,hs,le⟩,eq⟩
  · intro Ξ p S mask
    obtain ⟨q,a,c,run⟩ := step
    have inp := arg.pull p
    obtain ⟨y,code,ans⟩ := subroutine (inp.pair mask) (indexBound inp.snd.fst)
      fun i ↦ run (M (p i)) (S i).val (S i).property.1
    refine (show Binary _ y from code).result fun i ↦ ?_
    rcases ans i with out | ⟨R,hr,lt,eq⟩
    · exact .inl out
    have := (S i).property.2
    exact .inr ⟨R,hr,by omega,eq⟩
  intro Ξ p y data
  have yes : Binary (fun i ↦ src (p i)) (fun _ ↦ .bit true) :=
    Act.bool (arg.pull p).snd.fst true
  exact (yes.pair data).result fun i ↦ .inl ⟨_,(y i).property,rfl⟩

private theorem loop {Ω : Type} {d : Ω → ℕ} (M : ∀ i, Mat (d i)) (step : Advance b h) :
    Procedure (fun i ↦ SignTable.source (M i)) (fun i ↦ answer (space (M i)) b h) := by
  let src := fun i ↦ SignTable.source (M i)
  let count := fun i ↦ d i + 1
  let X := fun i k ↦ {v // frame (M i) b h k v}
  let enc := fun i k (v : X i k) ↦ v.val
  let init := fun i ↦ (⟨_,initial (M i) b h⟩ : X i 0)
  have arg : Binary src src := Act.arg _ rfl
  have dim : Binary src (fun i ↦ .idx (d i)) := arg.snd.fst
  have total : Binary src (fun i ↦ .idx (count i)) :=
    Binary.map arg.fst dim fun E l ↦ l.add (Run.const E 1)
  have all : Binary src (fun i ↦ .mask (Finset.univ : Finset (Fin (d i)))) :=
    Binary.map arg.fst dim fun _ l ↦ l.mask fun F _ _ ↦ (Run.yes F).congr fun _ ↦ by simp
  have no : Binary src (fun _ ↦ .bit false) := Act.bool dim false
  have iter : ∃ out : ∀ i, X i (count i), Binary src (fun i ↦ (out i).val) := by
    refine iterate (X := X) (init := init) (enc := enc) total (no.pair all) ?_ ?_
    · let f := fun i : States count X ↦ i.1.1
      choose B sizeB using fun i : States count X ↦ frameSize i.2.property
      have rows := (indexBound dim).pull f
      exact ((((PathSize.mat (A := B) rows rows).add rows).add rows).add (.const 10)).mono sizeB
    intro Ξ y p k x _ input _ state
    obtain ⟨z,code,ok⟩ := Procedure.iff_binary.mp
      (update (M := fun i ↦ M (p i)) (j := k) step input state fun i ↦ (x i).property)
    exact ⟨fun i ↦ ⟨z i,ok i⟩,code⟩
  obtain ⟨out,code⟩ := iter
  have complete (i : Ω) : ∃ y, answer (space (M i)) b h y ∧ (out i).val = .pair (.bit true) y := by
    apply (out i).property.resolve_right
    rintro ⟨S,_,le,_⟩
    unfold count at le
    omega
  choose y ok eq using complete
  exact (code.congr eq).snd.result ok

private structure Request where
  n : ℕ
  A : Mat n

private def Request.src (i : Request) := SignTable.source i.A

theorem searchStep : SearchStep := by
  intro b h step
  obtain ⟨y,code,ok⟩ := Procedure.iff_binary.mp (loop Request.A step)
  have time : Time Request.n (fun i ↦ size i.src) :=
    SignTable.sourceTime (A := Request.A) Small.base Small.base
  have words : Time Request.n (fun i ↦ i.src.words) := time.mono fun _ ↦ Nat.le_add_right ..
  have active : Act (make Request.n Request.src words) y := code.rescale time
  obtain ⟨q,a,c,run⟩ := Act.finish active ok
  exact ⟨q,a,c,fun {_} A ↦ run ⟨_,A⟩⟩

end GroupOptimization.GeneralDeltaIP.RecoverRegular
