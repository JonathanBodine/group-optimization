import OAI.Optimization.LinearProgramming.Compression.NativeCache
import OAI.Optimization.LinearProgramming.Compression.ProxyFuelQueries
import OAI.Optimization.LinearProgramming.Compression.ProxyCost
import OAI.Optimization.LinearProgramming.Lattice.LLLWire

/-! Coordinates, admissible coefficient budget, exact trichotomy, and the returned integer
row for the numerical service. These definitions also serve the host RAM adapter. -/
namespace OAI
namespace Optimization
namespace LinearProgramming
namespace Compression
namespace Inner
open OracleSpec _root_.OAI.Optimization.LinearProgramming.Lattice SignType
open scoped BigOperators

def permitted {p : ℕ} (N : ℕ) (a : Fin p → ℤ) : Prop :=
  (2:ℤ)^(paperRadius N+7)*(∑ i, |a i|) ≤ (2:ℤ)^manuscriptProxyFuel N

def goodWord (N p : ℕ) (w : Word) : Prop := ∃ a : Fin p → ℤ, w=signRowWord a ∧ permitted N a

def goodHistory (N p : ℕ) (h : Transcript) : Prop := ∀ e∈h, goodWord N p e.1

theorem cached_sign_order {d : ℕ} (fuel p : ℕ) (mag : Fin d → ℚ) (a : Fin (d+1) → ℤ) :
    orderOfSign (generatorSign fuel p mag a) = logProxySign fuel p (a (Fin.last d)) (fun i => a i.castSucc) mag := by
  unfold generatorSign
  cases logProxySign fuel p (a (Fin.last d)) (fun i => a i.castSucc) mag <;> rfl

def «matches» {g : ℕ} (N : ℕ) (mag : Fin (g+1) → ℚ) (o : WordOracle) : Prop :=
  ∀ h (a : Fin ((g+1)+1) → ℤ), permitted N a → o h (signRowWord a) =
    signReply (logProxySign (manuscriptProxyFuel N) (paperRadius N+7) (a (Fin.last (g+1)))
      (fun i => a i.castSucc) mag)

def position (g : ℕ) (member : Bool) (rank : ℕ) : Option (Fin g) :=
  if h : member=true ∧ rank<g then some ⟨rank,h.2⟩ else none

theorem position_of_coherent {g : ℕ} (pos : Option (Fin g)) (rank : ℕ)
    (coherent : ∀ i,pos=some i → i.val=rank) :
    position g pos.isSome rank=pos ∧ (pos.isSome=true → rank<g) := by
  cases pos with
  | none => simp [position]
  | some i =>
    have h := coherent i rfl
    subst rank
    simp [position,i.isLt]

def epochRadius (N g : ℕ) := epochFormBudget g (paperWidth N) (epochHeightFor N g)
def requestRadius (g : ℕ) := (g+3)*(requestCutoff (g+1)+3)

end Inner
end Compression
end LinearProgramming
end Optimization
end OAI
