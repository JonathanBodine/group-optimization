import GroupOptimization.DeltaModularIP.Shared.DisplayTree.DisplayRoute
import GroupOptimization.DeltaModularIP.Shared.Fabric.Paste

/-! # Finding the signed space without knowing the orientation -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Shore

open Finset Matrix Module Function
open Binary PortMinor Saturation PortMap Replication DisplayTree
open PortChart (Bin)
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP
open TrimodularIP.Margin TrimodularIP.Program Certificates

private theorem up {n a b : ℕ} {S : Family n} {L : Rational n}
    (ab : a ≤ b) (h : covering L S a) : covering L S b :=
  let ⟨W,d,gr⟩ := h
  ⟨W,d.trans ab,gr⟩

theorem structureCode :
    ∀ t, Process (nucleus t) (nearby t (t+5)) := by
  intro t Ω src z n L _ _ data ok
  choose r a b k H A S home u pos eq tu tree own scoreBound ready input using ok
  have arg := (bitData_iff.mp data).congr input
  let P i := district (S i) (home i) (u i)
  have masksCode : Binary src (fun i ↦ masks (P i)) := by
    refine Binary.map arg.fst.fst arg fun _ h ↦ ?_
    exact districtCode (S := S) (home := home) (u := u) own
      h.fst.snd.fst h.snd.snd.fst h.snd.snd.snd
  have cover (i) : Partition (P i) ∧ Promising (Cap.rowSpace (H i)) (P i) ∧
      Cap.rho (Cap.rowSpace (H i)) ≤ t ∧ twoSided (Cap.rowSpace (H i)) (P i) (t+5) := by
    rw [← eq]
    obtain ⟨part,pro⟩ := supply (tree i).1 (ready i) (Fabric.marked (tree i) (own i) (u i))
    have h := scoreBound i
    unfold score at h
    have dist := distance_le_codimSum (modTwo (L i)) (Binary.rowSpace (A i))
    refine ⟨part,pro,by omega,?_⟩
    exact (Fabric.cover (tree i) (own i) (ready i)).imp (up (by omega)) (up (by omega))
  have run := both t (t+5) (S := P) (H := H)
    (bitData_iff.mpr arg.fst) (bitData_iff.mpr masksCode) cover
  exact bitRun_iff.mpr ((bitRun_iff.mp run).mono fun i _ h ↦ by rw [eq]; exact h)

end GroupOptimization.DeltaModularIP.Shared.Shore

end

/-! # Direct computation of signed approximations to all centers -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Shore

open Finset Matrix Module Function
open Binary PortMinor Saturation PortMap Replication DisplayTree
open PortChart (Bin)
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP
open TrimodularIP.Margin TrimodularIP.Program Certificates

private theorem process (t h : ℕ) : Process (prepared t h) (comparisons t h) := by
  intro Ω src z n L units dim data ok
  choose R rep dist using ok
  obtain ⟨y,code,correct⟩ := Procedure.iff_binary.mp
    (bitRun_iff.mp (liftProcess (structureCode t) h (L := R) units dim data rep))
  exact bitRun_iff.mpr (code.result fun i ↦ ⟨R i,correct i,dist i⟩)

theorem fromOriginal :
    ∀ D a, Gain.ConvertAt (Gain.closeDisplay a) (comparisons (level D a) (level D a)) D := by
  intro D a
  apply Gain.Cut.compile
  let Ω := Gain.Cut.Source (Gain.closeDisplay a) D
  let src := fun i : Ω ↦ i.input
  let t := level D a
  have arg : Binary src src := Act.arg _ rfl
  have first : Procedure src (fun i ↦ prepared t t i.n (Cap.rowSpace i.H)) := by
    obtain ⟨q,d,e,run⟩ := prepare D a
    exact ⟨q,d,e,fun i ↦ run i.H i.z i.full i.cap i.valid⟩
  obtain ⟨y,code,ok⟩ := Procedure.iff_binary.mp first
  exact bitRun_iff.mp (process t t (src := src) (n := fun i ↦ i.n)
    (L := fun i ↦ Cap.rowSpace i.H) (z := y)
    (bitData_iff.mpr arg.fst) (bitData_iff.mpr arg.snd.fst)
    (bitData_iff.mpr code) ok)

end GroupOptimization.DeltaModularIP.Shared.Shore

end

/-! # Pricing with a product of signed comparisons suffices -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Shore

open Finset Matrix Module Function
open Binary PortMinor Saturation PortMap Replication DisplayTree
open PortChart (Bin)
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP

theorem signedProgramOf (sh : (
    ∀ t h n L y, products (nearby t (t+5)) h n L y →
      ∃ R, products (signed (qBound t)) h n R y ∧ codimSum L R ≤ shift t h)) :
    ∀ D a, Gain.ConvertAt (Gain.closeDisplay a) (target (level D a) (level D a)) D := by
  intro D a
  obtain ⟨q,d,e,run⟩ := fromOriginal D a
  refine ⟨q,d,e,?_⟩
  intro n p H z full cap near
  obtain ⟨t,y,exec,calls,time,bits,R,rep,budget⟩ := run H z full cap near
  obtain ⟨B,hB,cost⟩ := sh _ _ _ _ _ rep
  exact ⟨t,y,exec,calls,time,bits,B,hB,(codimSum_triangle _ _ _).trans
    (Nat.add_le_add budget cost)⟩

end GroupOptimization.DeltaModularIP.Shared.Shore

end

/-! # Uniform construction of the signed product and the remaining pricing step -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Shore

open Finset Matrix Module Function
open Binary PortMinor Saturation PortMap Replication DisplayTree
open PortChart (Bin)
open scoped Classical

theorem signedProgram :
    open GroupSFM GroupSFM.Machine GroupConstrainedIP in
    ∀ D a, Gain.ConvertAt (Gain.closeDisplay a) (target (level D a) (level D a)) D := signedProgramOf shiftBound

end GroupOptimization.DeltaModularIP.Shared.Shore

end
