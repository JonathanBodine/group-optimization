import OAI.Optimization.LinearProgramming.PriceGame.ControlPrefix
import OAI.Optimization.LinearProgramming.OracleSpec.Dialogue
import OAI.Optimization.LinearProgramming.OracleSpec.PriceEncoding

/-! External continuation of the price-game dispatcher. The first frame is the reverse
reply tape. Its terminating zero is the initial dialogue tag; each incoming tagged answer
is literally a framed cons. -/
namespace OAI
namespace Optimization
namespace LinearProgramming
namespace PriceGame
namespace Control

open OracleSpec
open ExactQuantumFactoring.BitStackProgram

def encodeInput (i : PublicInput) : OracleSpec.Word := priceInput i.range i.anchor

def encodeTape (t : Tape) : OracleSpec.Word := frame t.reverseReplies ++ encodeInput t.input

theorem encodeInput_length (i : PublicInput) :
    (encodeInput i).length = 2*(i.goods.size + i.range.size + i.anchor.val.size)+3 := by
  simp only [encodeInput,priceInput,List.length_append,encodeNat_length]
  omega

theorem encodeTape_length (t : Tape) :
    (encodeTape t).length = 2*(t.reverseReplies.length + t.input.goods.size +
      t.input.range.size + t.input.anchor.val.size) + 4 := by
  simp only [encodeTape,List.length_append,frame_length,encodeInput_length]
  omega

end Control
end PriceGame
end LinearProgramming
end Optimization
end OAI
