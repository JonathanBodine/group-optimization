import GeneralDeltaChallenges.Paper4Ports
import GeneralDeltaIP.PortConnected.Results
import GeneralDeltaIP.PortProgram.Results
import GeneralDeltaIP.PortIntegral.Results
import GeneralDeltaIP.PortMultiple.Results
import GeneralDeltaIP.PortExport.Results

/-! # Signing and substitution with zero, one or two channels -/

namespace GroupOptimization.GeneralDeltaIP.Paper.S4

open PortMinor PortSign Matrix Binary
open GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates
open TrimodularIP.Program
open scoped Classical
open private mem_append from GeneralDeltaIP.PortTriangle.Results

variable {E : Type} [Fintype E] {p : ℕ} {T : Matrix (Fin p) E ℤ} {a b : E → ℤ}

private theorem linked_of_chart (con : Connected T) : linked (dual (Cap.rowSpace T)) := by
  obtain ⟨J,eq,span⟩ := con
  exact (chartLinked T J eq).mpr span

private theorem of_dual_eq {X Y : Submodule ℚ (E → ℚ)}
    (h : dual X = dual Y) : X = Y := by rw [← dual_dual X,h,dual_dual]

private theorem silent_row :
    Cap.rowSpace (PortSign.append T 0) = Cap.rowSpace T := by
  apply of_dual_eq
  · ext x
    simp [mem_append,observe,dotProduct]

private theorem cap_pair (g : Given T a b (0 : Fin 0 → ℚ) 0) :
    Cap.rho (Cap.rowSpace T) = 1 ∧ Cap.rho (Cap.rowSpace (twin T a b)) = 1 := by
  have one {m : ℕ} {B : Matrix (Fin m) E ℤ} (h : B.IsTotallyUnimodular) :
      Cap.rho (Cap.rowSpace B) = 1 :=
    le_antisymm (Cap.rho_le_iff.mpr (tu_lift h).1) (Cap.rho_pos _)
  cases g with
  | none tu _ =>
    rw [twin,silent_row,silent_row]
    exact ⟨one tu,one tu⟩
  | edge a _ tu _ =>
    have first : T.IsTotallyUnimodular := tu.submatrix Fin.succ id
    have eq : Cap.rowSpace (twin T a 0) = Cap.rowSpace (PortSign.append T a) := by
      apply of_dual_eq
      · ext x
        simp [twin,mem_append,silent_row]
    rw [eq]
    exact ⟨one first,one tu⟩
  | pair a b _ _ tu _ =>
    exact ⟨one (tu.submatrix (fun i : Fin p ↦ i.succ.succ) Sum.inl),
      one (tu.submatrix id Sum.inl)⟩

theorem common (g : Given T a b (0 : Fin 0 → ℚ) 0) (con : Connected T)
    {Q P : Submodule ℚ (E → ℚ)} (c : Cap.rho Q = 1) (d : Cap.rho P = 1)
    (sub : Q ≤ P) (m : Saturation.modTwo (Cap.rowSpace T) = Saturation.modTwo Q)
    (n : Saturation.modTwo (Cap.rowSpace (twin T a b)) = Saturation.modTwo P) :
    ∃ X, Matches X (Cap.rowSpace T) Q ∧ Matches X (Cap.rowSpace (twin T a b)) P := by
  have link := linked_of_chart con
  have tri : triangle (dual (Cap.rowSpace T)) (observe a) (observe b) := by
    rw [Cap.dual_rowSpace]
    exact (integral g link).tri
  exact rowPair (cap_pair g).1 (cap_pair g).2 c d m n link tri (readPair T a b) sub

open private Task Task.dim Task.src Task.accept Task.words Task.T Task.a Task.b Task.Q Task.P
  Task.exists_sign Task.mk appendCode from GeneralDeltaIP.PortProgram.Results

theorem simultaneousSigns : SimultaneousSigns := by
  let E := make Task.dim Task.src Task.words
  have arg : Act E Task.src := Act.arg _ rfl
  have proc : Computes E Task.accept := by
    refine Gain.Reading.Core.chooseAct arg.fst arg.snd fun _ data ↦ ?_
    have T := data.snd.fst
    have a := data.snd.snd.fst
    have b := data.snd.snd.snd.fst
    have both := data.snd.snd.snd.snd
    have twinData := appendCode (T := fun i : Task ↦ PortSign.append (Task.T i) (Task.b i)) (a := Task.a)
      (appendCode (T := Task.T) (a := Task.b) T b) a
    obtain ⟨X,c,s⟩ := locate (A := Task.T) (B := Task.Q)
      (C := fun i ↦ twin (Task.T i) (Task.a i) (Task.b i)) (D := Task.P)
      data.fst T both.fst twinData both.snd Task.exists_sign
    exact ⟨_,c,fun i ↦ ⟨_,(s i).1,(s i).2,rfl⟩⟩
  obtain ⟨_,code,ok⟩ := proc
  obtain ⟨q,d,e,run⟩ := Act.finish (N := Task.dim) (src := Task.src)
    (h := Task.words) (accept := Task.accept) code ok
  refine ⟨q,d,e,?_⟩
  intro n r u v T a b Q P g con c d' sub bin bin'
  exact run (Task.mk n r u v T a b Q P (common g con c d' sub bin bin'))

theorem substitution : Substitution := by
  intro I Y _ _ _ E _ p t P C charts full
  have good (i) : (P i).Good := ⟨(charts i).1,linked_of_chart (charts i).2⟩
  have independent : LinearIndependent ℚ (compact P C).row := by
    apply LinearIndependent.of_comp
      (Replication.read ℚ (Sum.map (fun j : I × Fin 2 ↦ (j.1,j.2.castSucc)) (id : Y → Y)))
    exact full
  obtain ⟨basis,_,cap⟩ := multipleSpectra P C good independent
  exact ⟨exportGlobal P C good,basis,multiple P C good,cap⟩

end GroupOptimization.GeneralDeltaIP.Paper.S4
