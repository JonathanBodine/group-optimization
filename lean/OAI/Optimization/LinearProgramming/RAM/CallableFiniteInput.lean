import OAI.Optimization.LinearProgramming.RAM.CallableLocal
import OAI.Optimization.LinearProgramming.RAM.CallableBase
import OAI.Optimization.LinearProgramming.RAM.CallableOddBase

/-! Finite list encodings for the two logical register banks at a native RAM entry. -/
namespace OAI
namespace Optimization
namespace LinearProgramming
namespace RAM
namespace Callable
namespace Odd

private def addressWord (native caller : List ℕ) (j : ℕ) : ℕ :=
  if j%2=0 then 2*(native[j/2]?.getD 0) else slot (caller[j/2]?.getD 0)

private def scalarWord {K : Type*} [Zero K] (native caller : List K) (j : ℕ) : K :=
  if j%2=0 then native[j/2]?.getD 0 else caller[j/2]?.getD 0

/-- The initialized address window is finite even though the ideal representation has
an infinite tail of encoded logical zeros. -/
def finiteDims (cap : ℕ) (native caller : List ℕ) : List ℕ :=
  List.ofFn fun j : Fin (cap+1) => addressWord native caller j

def finiteScalars {K : Type*} [Zero K] (native caller : List K) : List K :=
  List.ofFn fun j : Fin (2*max native.length caller.length) => scalarWord native caller j

private theorem finiteDims_get (cap : ℕ) (native caller : List ℕ) (j : ℕ) :
    (finiteDims cap native caller)[j]?.getD 0 = if j≤cap then addressWord native caller j else 0 := by
  simp only [finiteDims,List.getElem?_ofFn]
  split <;> rename_i h
  · simp [show j≤cap by omega]
  · simp [show ¬ j≤cap by omega]

private theorem finiteScalars_get {K : Type*} [Zero K] (native caller : List K) (j : ℕ) :
    (finiteScalars native caller)[j]?.getD 0 = scalarWord native caller j := by
  simp only [finiteScalars,List.getElem?_ofFn]
  split
  · rfl
  · rename_i h
    have hn := le_max_left native.length caller.length
    have hc := le_max_right native.length caller.length
    have n : native.length≤j/2 := by omega
    have c : caller.length≤j/2 := by omega
    simp [scalarWord,List.getElem?_eq_none n,List.getElem?_eq_none c]

/-- Every outside or even address is zero on entry to a fresh native bank. -/
theorem finiteDims_empty_native (cap : ℕ) (ds : List ℕ) (j : ℕ) :
    (finiteDims cap [] ds)[j]?.getD 0 = if j≤cap ∧ j%2=1 then slot (ds[j/2]?.getD 0) else 0 := by
  rw [finiteDims_get]
  by_cases he : j%2=0
  · simp [addressWord,he]
  · have ho : j%2=1 := by omega
    simp [addressWord,ho]

/-- Scalars are scattered onto the odd physical cells in their input order. -/
theorem finiteScalars_empty_native {K : Type*} [Zero K] (xs : List K) (j : ℕ) :
    (finiteScalars [] xs)[j]?.getD 0 = if j%2=1 then xs[j/2]?.getD 0 else 0 := by
  rw [finiteScalars_get]
  by_cases he : j%2=0
  · simp [scalarWord,he]
  · have ho : j%2=1 := by omega
    simp [scalarWord,ho]

theorem start_finite {K : Type*} [Zero K] (cap : ℕ) (dn dc : List ℕ) (xn xc : List K) :
    start (finiteDims cap dn dc) (finiteScalars xn xc) =
      trimIndex cap ((memory (start dn xn).memory (start dc xc).memory).atPC 0) := by
  apply congrArg₂ (fun d a => (⟨0,d,a,none⟩ : State K))
  · exact funext (finiteScalars_get xn xc)
  · exact funext (finiteDims_get cap dn dc)

private theorem entry_le_sum (l : List ℕ) (j : ℕ) : l[j]?.getD 0 ≤ l.sum := by
  cases h : l[j]? with
  | none => exact Nat.zero_le _
  | some n => exact List.le_sum_of_mem (List.mem_of_getElem? h)

theorem initial_index_bound {K : Type*} [Zero K] (dn dc : List ℕ) (xn xc : List K) (j : ℕ) :
    (memory (start dn xn).memory (start dc xc).memory).index j ≤ 2*max dn.sum dc.sum+1 := by
  change addressWord dn dc j ≤ _
  have hdn := (entry_le_sum dn (j/2)).trans (le_max_left dn.sum dc.sum)
  have hdc := (entry_le_sum dc (j/2)).trans (le_max_right dn.sum dc.sum)
  unfold addressWord slot
  split <;> omega

end Odd
end Callable
end RAM
end LinearProgramming
end Optimization
end OAI
