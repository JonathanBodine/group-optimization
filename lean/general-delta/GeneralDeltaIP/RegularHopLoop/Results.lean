import GeneralDeltaIP.RegularHopLoop.Update
import GeneralDeltaIP.RegularIterate.Results
import GeneralDeltaIP.PathSize.Results

/-! # Iterating boundary compressions

The original presentation has n labels, and each pending update removes
at least one. Thus after n + 1 rounds only completed frames remain.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.RecoverRegular

open GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates BinaryCode
open TrimodularIP.Margin TrimodularIP.Program TrimodularIP.RepresentativeCode
open scoped Classical

namespace HopLoop

variable {n b h k : ℕ} {U : Space n} {z : Value}

private theorem frameSize (hz : frame U b h k z) :
    ∃ p ≤ n, ∃ (B : Mat p) (M : Mat (n+p)) (D : Mat n),
      size z ≤ size (SignTable.source B) + size (matrix M) + size (matrix D) + 10 := by
  rcases hz with ⟨s,rfl⟩ | ⟨y,hy,rfl⟩
  · refine ⟨s.p,(Nat.le_add_left _ _).trans s.left,s.B,s.M,0,(size_pair ..).trans ?_⟩
    have bound : size s.data ≤ size (SignTable.source s.B) + size (matrix s.M) + 1 :=
      size_pair ..
    change 1 + _ + 1 ≤ _
    omega
  rcases hy with ⟨_,rfl⟩ | ⟨D,_,rfl⟩
  · exact ⟨n,le_rfl,0,0,0,le_trans (show size (.pair (.bit true) noResult) ≤ 10 from by decide)
      (Nat.le_add_left ..)⟩
  refine ⟨n,le_rfl,0,0,D,(size_pair ..).trans ?_⟩
  have bound : size (withResult (matrix D)) ≤ 1 + size (matrix D) + 1 := size_pair ..
  change 1 + _ + 1 ≤ _
  omega

private theorem store {Ω : Type} {d j N : Ω → ℕ} {V : ∀ i, Space (d i)} {v : Ω → Value}
    (dim : Time N d) (ok : ∀ i, frame (V i) b h (j i) (v i)) :
    Time N (fun i ↦ size (v i)) := by
  choose p le B M D bound using fun i ↦ frameSize (ok i)
  have small := dim.mono le
  have width := dim.add small
  have cur := SignTable.sourceTime (A := B) small small
  have link := PathSize.mat (A := M) width width
  have ans := PathSize.mat (A := D) dim dim
  exact (((cur.add link).add ans).add (.const 10)).mono bound

private theorem runLoop {Ω : Type} {d r : Ω → ℕ}
    (A : ∀ i, Matrix (Fin (r i)) (Fin (d i)) (ZMod 2)) (step : Hop b h) :
    Procedure (fun i ↦ SignTable.source (A i)) (fun i ↦ result (space (A i)) b h) := by
  let src := fun i ↦ SignTable.source (A i)
  let count := fun i ↦ d i + 1
  let X := fun i k ↦ {v // frame (space (A i)) b h k v}
  let enc := fun i k (v : X i k) ↦ v.val
  have start (i : Ω) : frame (space (A i)) b h 0
      (.pair (.bit false) (.pair (SignTable.source (table (A i))) (matrix (identityLink (d i))))) := by
    simpa only [(sweep (A i)).2] using initial (table (A i)) b h
  let init := fun i ↦ (⟨_,start i⟩ : X i 0)
  have arg : Binary src src := Act.arg _ rfl
  have dim : Binary src (fun i ↦ .idx (d i)) := arg.snd.fst
  have total : Binary src (fun i ↦ .idx (count i)) :=
    Binary.map arg.fst dim fun E l ↦ l.add (Run.const E 1)
  have normalized := Binary.map arg.fst arg.snd fun _ h ↦ tableCode (A := A) h.fst h.snd
  have current := arg.fst.pair (dim.pair normalized)
  have link := Binary.map arg.fst dim fun _ h ↦ identityLinkCode h
  have no : Binary src (fun _ ↦ .bit false) := Act.bool dim false
  have iter : ∃ out : ∀ i, X i (count i), Binary src (fun i ↦ (out i).val) := by
    refine iterate (X := X) (init := init) (enc := enc) total (no.pair (current.pair link)) ?_ ?_
    · let f := fun i : States count X ↦ i.1.1
      exact store (V := fun i ↦ space (A (f i))) (j := fun i ↦ i.1.2.val)
        (b := b) (h := h) ((indexBound dim).pull f) (fun i ↦ i.2.property)
    intro Ξ y p k x _ input _ state
    obtain ⟨w,code,ok⟩ := Procedure.iff_binary.mp
      (update (V := fun i ↦ space (A (p i))) (k := k) step input.snd.fst state fun i ↦ (x i).property)
    exact ⟨fun i ↦ ⟨w i,ok i⟩,code⟩
  obtain ⟨out,code⟩ := iter
  have complete (i : Ω) : ∃ y, result (space (A i)) b h y ∧ (out i).val = .pair (.bit true) y := by
    apply (out i).property.resolve_left
    rintro ⟨s,_⟩
    have le := s.left
    unfold count at le
    omega
  choose y ok eq using complete
  exact (code.congr eq).snd.result ok

end HopLoop

theorem iterateHop : IterateHop := by
  intro b h step
  obtain ⟨_,code,ok⟩ := Procedure.iff_binary.mp (HopLoop.runLoop SignTable.Request.A step)
  obtain ⟨q,d,e,run⟩ := SignTable.finish code
  refine ⟨q,d,e,fun {r n} A ↦ ?_⟩
  obtain ⟨time,v,exec,s,steps,bits,rfl⟩ := run ⟨r,n,A⟩
  exact ⟨time,_,exec,s,steps,bits,ok ⟨r,n,A⟩⟩

end GroupOptimization.GeneralDeltaIP.RecoverRegular
