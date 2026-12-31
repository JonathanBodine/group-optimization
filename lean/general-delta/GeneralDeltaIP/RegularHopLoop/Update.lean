import GeneralDeltaChallenges.RegularHop
import GeneralDeltaIP.RegularLifts.Results
import GeneralDeltaIP.FiberCode.Branch
import GeneralDeltaIP.SignFinish.Results

/-! # A single iteration of regular recovery

A pending frame records a presentation on the reduced label set and one
relation back to the original labels. A completed frame stores the final
answer, so later iterations can pass it through unchanged.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.RecoverRegular.HopLoop

open GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates BinaryCode Binary
open TrimodularIP.Margin TrimodularIP.Program
open scoped Classical

variable {n b h j : ℕ} {U : Space n}

structure Pending (U : Space n) (b j : ℕ) where
  p : ℕ
  B : Mat p
  M : Mat (n+p)
  left : j + p ≤ n
  ok : lifts U (b+1) B M

def Pending.data (s : Pending U b j) : Value :=
  .pair (SignTable.source s.B) (matrix s.M)

def result (U : Space n) (b h : ℕ) := output U (b+1) (4 * terminal (b+1) h)

def frame (U : Space n) (b h j : ℕ) (v : Value) :=
  (∃ s : Pending U b j, v = .pair (.bit false) s.data) ∨
    ∃ z, result U b h z ∧ v = .pair (.bit true) z

theorem initial (A : Mat n) (b h : ℕ) :
    frame (space A) b h 0
      (.pair (.bit false) (.pair (SignTable.source A) (matrix (identityLink n)))) :=
  .inl ⟨⟨n,A,identityLink n,by simp,initialLifts A _⟩,rfl⟩

variable {Ω : Type} {src : Ω → Value} {d k : Ω → ℕ}
    {V : ∀ i, Space (d i)} {s : ∀ i, Pending (V i) b (k i)} {z : Ω → Value}

private theorem restore (dim : Binary src (fun i ↦ .idx (d i)))
    (data : Binary src (fun i ↦ (s i).data))
    (ans : Binary src z) (ok : ∀ i, restored (space (s i).B) b h (z i)) :
    Procedure src (fun i ↦ frame (V i) b h (k i + 1)) := by
  let miss (i : Ω) := {u : Unit // ¬ regularCost (space (s i).B) ≤ b+1}
  let found (i : Ω) := {D : Mat (s i).p // saved (space (s i).B) (4*terminal (b+1) h) D}
  have yes : Binary src (fun _ ↦ .bit true) := Act.bool dim true
  refine Gain.tagged (A := miss) (B := found) (fun _ _ ↦ .bit false)
    (fun _ D ↦ matrix D.val) ans ?_ ?_ ?_
  · intro i
    rcases ok i with ⟨bad,eq⟩ | ⟨D,good,eq⟩
    · exact .inl ⟨⟨(),bad⟩,eq⟩
    exact .inr ⟨⟨D,good⟩,eq⟩
  · intro Ξ π bad no
    exact ((yes.pull π).pair (no.pair no)).result fun i ↦
      .inr ⟨noResult,.inl ⟨fun small ↦ (bad i).property ((s (π i)).ok.1 small),rfl⟩,rfl⟩
  intro Ξ π D mat
  have cur := data.pull π
  have backMat := Binary.map cur.fst.fst ((dim.pull π).pair (cur.pair mat)) fun _ arg ↦
    backCode (M := fun i ↦ (s (π i)).M) (B := fun i ↦ (D i).val)
      arg.fst arg.snd.fst.fst.snd.fst arg.snd.fst.snd arg.snd.snd
  exact ((yes.pull π).pair ((yes.pull π).pair backMat)).result fun i ↦
    .inr ⟨_,.inr ⟨_,((s (π i)).ok.2 _ _ (D i).property).1,rfl⟩,rfl⟩

private theorem compress (dim : Binary src (fun i ↦ .idx (d i)))
    (data : Binary src (fun i ↦ (s i).data))
    (t : ∀ i, Pending (space (s i).B) b 1)
    (next : Binary src (fun i ↦ (t i).data)) :
    Procedure src (fun i ↦ frame (V i) b h (k i + 1)) := by
  have joined := Binary.map data.fst.fst (dim.pair (data.pair next)) fun _ arg ↦
    chainCode (M := fun i ↦ (s i).M) (N := fun i ↦ (t i).M)
      arg.fst arg.snd.fst.fst.snd.fst arg.snd.snd.fst.snd.fst arg.snd.fst.snd arg.snd.snd.snd
  have no : Binary src (fun _ ↦ .bit false) := Act.bool dim false
  refine (no.pair (next.fst.pair joined)).result fun i ↦
    .inl ⟨⟨(t i).p,(t i).B,_,?_,chainLifts (s i).ok (t i).ok⟩,rfl⟩
  have := (s i).left
  have := (t i).left
  omega

private theorem advance (step : Hop b h)
    (dim : Binary src (fun i ↦ .idx (d i)))
    (data : Binary src (fun i ↦ (s i).data)) :
    Procedure src (fun i ↦ frame (V i) b h (k i + 1)) := by
  obtain ⟨_,_,_,run⟩ := step
  obtain ⟨y,code,ok⟩ := subroutine data.fst (indexBound data.fst.snd.fst)
    fun i ↦ run (s i).B
  let done (i : Ω) := {v : Value // restored (space (s i).B) b h v}
  refine Gain.tagged (A := fun i ↦ Pending (space (s i).B) b 1) (B := done)
    (fun _ t ↦ t.data) (fun _ v ↦ v.val) (show Binary src y from code) ?_ ?_ ?_
  · intro i
    rcases ok i with ⟨v,hv,eq⟩ | ⟨p,lt,B,M,lift,eq⟩
    · exact .inr ⟨⟨v,hv⟩,eq⟩
    exact .inl ⟨⟨p,B,M,by omega,lift⟩,eq⟩
  · intro Ξ π t next
    exact compress (s := fun i ↦ s (π i)) (dim.pull π) (data.pull π) t next
  intro Ξ π v ans
  exact restore (s := fun i ↦ s (π i)) (dim.pull π) (data.pull π) ans fun i ↦ (v i).property

theorem update (step : Hop b h) (dim : Binary src (fun i ↦ .idx (d i)))
    (raw : Binary src z) (ok : ∀ i, frame (V i) b h (k i) (z i)) :
    Procedure src (fun i ↦ frame (V i) b h (k i + 1)) := by
  let done (i : Ω) := {y : Value // result (V i) b h y}
  refine Gain.tagged (A := fun i ↦ Pending (V i) b (k i)) (B := done)
    (fun _ x ↦ x.data) (fun _ y ↦ y.val) raw ?_ ?_ ?_
  · intro i
    rcases ok i with pending | ⟨y,hy,eq⟩
    · exact .inl pending
    exact .inr ⟨⟨y,hy⟩,eq⟩
  · intro Ξ π t data
    exact advance (s := t) step (dim.pull π) data
  intro Ξ π y data
  have yes : Binary (fun i ↦ src (π i)) (fun _ ↦ .bit true) := Act.bool (dim.pull π) true
  exact (yes.pair data).result fun i ↦ .inr ⟨_,(y i).property,rfl⟩

end GroupOptimization.GeneralDeltaIP.RecoverRegular.HopLoop
