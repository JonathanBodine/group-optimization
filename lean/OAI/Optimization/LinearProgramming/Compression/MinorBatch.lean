import OAI.Optimization.LinearProgramming.Compression.MinorBatchBounds
import OAI.Optimization.LinearProgramming.Compression.MinorDetFrame

/-! Repeated exact minor requests through one fixed scalar/address RAM program. -/

namespace OAI
namespace Optimization
namespace LinearProgramming
namespace Compression
namespace MinorLoad

open RAM

theorem fixedMinorCall {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    BatchCallSpec K determinantBlock := by
  intro v m N hi hdst hm hn hk P initialP hz ho hneg hreg
  obtain ⟨t, c, hcost, eval, hanswer, hframe⟩ := determinantBlock_eval m hi hdst P initialP hz ho hneg hreg
  have hbound := determinantBlock_costBound hm hn hk hcost
  exact ⟨t,c,by omega,eval,hanswer,hframe,determinantBlock_index_frame eval⟩

end MinorLoad
end Compression
end LinearProgramming
end Optimization
end OAI
