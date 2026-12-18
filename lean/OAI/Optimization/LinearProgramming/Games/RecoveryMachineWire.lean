import OAI.Optimization.LinearProgramming.OracleSpec.ArithmeticEncoding
import OAI.Optimization.LinearProgramming.OracleSpec.BitStack

namespace OAI
namespace Optimization
namespace LinearProgramming
namespace Games
namespace RecoveryMachine

open ExactQuantumFactoring.BitStackProgram OracleSpec
open ExactQuantumFactoring.BitStackProgram.Procedure

def answerCode : Option ℚ → Word
  | none => [false]
  | some q => true :: ratCode q

def outputWire : Option ℚ → Word
  | none => [false]
  | some q => true :: encodeRat q

/-- The failure tag and all successful output bits are physically written by the transducer. -/
noncomputable def writeAnswer : Procedure answerCode id outputWire := by
  let fail := Procedure.constant emptyCode (id : Word → Word) [false]
  let win : Procedure ratCode id (fun q => true :: encodeRat q) :=
    ((Procedure.prepend (id : Word → Word) [true]).comp Wire.writeRat).result (by intro _;rfl)
  let cast (q : Option ℚ) : Unit ⊕ ℚ := match q with | none => .inl () | some y => .inr y
  let code := ((fail.casesSum win).precompose cast).congrEncoding (ec := answerCode)
    (fun q => by cases q <;> rfl) (fun _ => rfl)
  exact code.congrFun (fun q => by cases q <;> rfl)

end RecoveryMachine
end Games
end LinearProgramming
end Optimization
end OAI
