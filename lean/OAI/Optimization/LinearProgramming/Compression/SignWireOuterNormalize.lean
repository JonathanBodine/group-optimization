import OAI.Optimization.LinearProgramming.RAM.Array
import OAI.Optimization.LinearProgramming.BitRAM.Ops
import OAI.Optimization.LinearProgramming.RAM.CallableBase

/-! Normalize the low even address registers of the bit controller before a nested
numeric call. Physical index `4*j` is an inner native cell and `4*j+2` is an inner
odd caller cell. Their encoded zero addresses are respectively zero and two. -/
namespace OAI
namespace Optimization
namespace LinearProgramming
namespace Compression
namespace SignWire

open RAM

/-- Each pair contains one inner native and one inner caller address word. -/
def normalizeOuterPairs : ℕ → Block
  | 0 => .skip
  | n+1 => .seq (normalizeOuterPairs n)
      (.seq (.op (.addrConst (4*n) 0)) (.op (.addrConst (4*n+2) 2)))

def normalizedOuterPairs {K : Type*} (m : Memory K) : ℕ → Memory K
  | 0 => m
  | n+1 => ((normalizedOuterPairs m n).putIndex (4*n) 0).putIndex (4*n+2) 2

@[simp] theorem normalizedOuterPairs_data {K : Type*} (m : Memory K) (n : ℕ) :
    (normalizedOuterPairs m n).data=m.data := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

theorem normalizedOuterPairs_index {K : Type*} (m : Memory K) (n i : ℕ) :
    (normalizedOuterPairs m n).index i =
      if i<4*n ∧ i%2=0 then i%4 else m.index i := by
  induction n with
  | zero => simp [normalizedOuterPairs]
  | succ n ih =>
    by_cases h0 : i=4*n
    · subst i
      rw [normalizedOuterPairs,Memory.putIndex_ne _ (by omega : 4*n≠4*n+2),Memory.putIndex_same]
      split_ifs <;> omega
    · by_cases h2 : i=4*n+2
      · subst i
        rw [normalizedOuterPairs,Memory.putIndex_same]
        split_ifs <;> omega
      · rw [normalizedOuterPairs,Memory.putIndex_ne _ h2,Memory.putIndex_ne _ h0,ih]
        split_ifs <;> omega

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

theorem normalizeOuterPairs_eval (P : K → Prop) (m : Memory K) (n : ℕ) (hs : m.AllData P) :
    Block.Eval (Memory.AllData P) (normalizeOuterPairs n) m (2*n) (normalizedOuterPairs m n) := by
  induction n with
  | zero => exact .skip hs
  | succ n ih =>
    let a := normalizedOuterPairs m n
    let b := a.putIndex (4*n) 0
    have hA : a.AllData P := ih.safe_end
    have ea := Block.Eval.op_addrConst (safe := Memory.AllData P) a (4*n) 0 hA hA
    have eb := Block.Eval.op_addrConst (safe := Memory.AllData P) b (4*n+2) 2 hA hA
    simpa only [normalizeOuterPairs,normalizedOuterPairs,Nat.mul_succ] using ih.seq (ea.seq eb)

/-- One fixed block, requiring exactly thirty-two genuine scalar-RAM instructions. -/
def outerNormalize : Block := normalizeOuterPairs 16

def outerNormalized {F : Type*} (m : Memory F) : Memory F := normalizedOuterPairs m 16

theorem outerNormalize_spec (P : K → Prop) (m : Memory K) (hs : m.AllData P) :
    Block.Eval (Memory.AllData P) outerNormalize m 32 (outerNormalized m) :=
  normalizeOuterPairs_eval P m 16 hs

section Frame
variable {F : Type*}

@[simp] theorem outerNormalized_data (m : Memory F) : (outerNormalized m).data=m.data :=
  normalizedOuterPairs_data m 16

theorem outerNormalized_index (m : Memory F) (i : ℕ) :
    (outerNormalized m).index i = if i<64 ∧ i%2=0 then i%4 else m.index i :=
  normalizedOuterPairs_index m 16 i

end Frame
end SignWire
end Compression
end LinearProgramming
end Optimization
end OAI
