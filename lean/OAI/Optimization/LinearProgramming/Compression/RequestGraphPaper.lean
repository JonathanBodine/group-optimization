import OAI.Optimization.LinearProgramming.Compression.RequestGraphExecution
import OAI.Optimization.LinearProgramming.Compression.RequestGraphInputSize
import OAI.Optimization.LinearProgramming.Compression.ProxyHomogeneousFuel

/-! On a real paper request the initial bit tape, every internal word, and the
complete graph-dialogue time are polynomial in the original combinatorial
dimension, independently of the supplied magnitudes. -/

namespace OAI
namespace Optimization
namespace LinearProgramming
namespace Compression
namespace RequestTable

open ExactQuantumFactoring.BitStackProgram
open OracleSpec _root_.OAI.Optimization.LinearProgramming.Lattice Lattice.Bit

/-- Every new sign call made by the graph routine has the correct public field
encoding and fits the manuscript cutoff, in front of the caller's existing transcript. -/
theorem graphRequest_session_paper_for {n : ℕ} (N : ℕ) (hn : n≤paperWidth N)
    (v : Fin (n+1) → ℝ) (neg : (Fin (n+1) → ℤ) → ℤ → Bool)
    (hneg : ∀ a c, neg a c=true ↔ requestForm v a+c<0) (oracle : WordOracle) (initial : Transcript) :
    let p := paperRadius N+7
    let fuel := manuscriptProxyFuel N
    let w := roundedFor neg
    let g := fun i => requestDecodeRow (nativeGraphRowReducer n w i)
    let input : Input := (paperGrid N,List.ofFn w)
    let len := (inputCode input).length
    (∀ hist (a : Fin ((n+1)+1) → ℤ), (2:ℤ)^p*(∑ i, |a i|)≤(2:ℤ)^fuel →
      Driver.nonnegativeAnswer (oracle hist (signRowWord a))=affineCommitReply neg a ∧
        (oracle hist (signRowWord a)).length≤2) →
    ∃ (fresh : Transcript) (rounds : ℕ), WordDialogue.Session inputCode Dialogue.carryCode
      graphRequestDispatch oracle ((Dialogue.dispatchWidthPoly prepareP).eval len) (.inl input) initial
      (outputWord (runMinorRequest w g neg (paperGrid N))) (fresh++initial) rounds ∧
      rounds≤(Dialogue.depthPoly prepareP).eval len+1 ∧
      ∀ event∈fresh, ∃ a : Fin ((n+1)+1) → ℤ, event.1=signRowWord a ∧
        (2:ℤ)^p*(∑ i, |a i|)≤(2:ℤ)^fuel := by
  intro p fuel w g input len ho
  have hs := (roundedFor_spec v neg hneg).2
  have hd := Nat.add_le_add_right hn 1
  obtain ⟨fresh,rounds,run,bound,events⟩ := graphRequest_session_from_traced v w p neg hneg hs oracle
    initial (fun hist a ha => ho hist a (manuscript_homogeneous_grid_l1 N _ hd _ ha))
  refine ⟨fresh,rounds,run,bound,?_⟩
  intro event h
  obtain ⟨a,ha,sz⟩ := events event h
  exact ⟨a,ha,manuscript_homogeneous_grid_l1 N _ hd _ sz⟩

end RequestTable
end Compression
end LinearProgramming
end Optimization
end OAI
