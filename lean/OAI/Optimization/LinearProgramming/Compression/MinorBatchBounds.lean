import OAI.Optimization.LinearProgramming.Compression.MinorBatchLoop
import OAI.Optimization.LinearProgramming.Compression.DetRamBits

/-! Repeated exact minor requests through one fixed scalar/address RAM program. -/

namespace OAI
namespace Optimization
namespace LinearProgramming
namespace Compression
namespace MinorLoad

open RAM

/-- All values used for a request depend on the sizes of that request's original entries.
The lengths of unrelated registers and previous answers do not enter this estimate. -/
theorem queryRegisterBits {q : ℕ} (v : BatchLayout ℚ q) (N B : ℕ)
    (hN : ∀a, (v.query a).k≤N) (hinput : ∀a i j,
      ratBits ((v.query a).matrix ((v.query a).row i) ((v.query a).col j)) ≤ B)
    (a : Fin q) (j : ℕ) (hj : j < (v.query a).k) (r : BirdRegister (v.query a).k) :
    ratBits (r.read ((v.query a).matrix.submatrix (v.query a).row (v.query a).col)
      (birdLayer ((v.query a).matrix.submatrix (v.query a).row (v.query a).col) j)) ≤ detRegisterBits N B := by
  let V := v.query a
  let A := V.matrix.submatrix V.row V.col
  apply (birdRegister_bits A (hinput a) j r).trans
  have hk : V.k≤N := hN a
  have hjN : j≤N := hj.le.trans hk
  change 3 + (V.k+B+2*B*V.k^2+3)*(j+2) ≤ 3 + (N+B+2*B*N^2+3)*(N+2)
  gcongr

/-- A fall-through call using a global bit allowance `M` and a possibly smaller input-block
allowance `B`. The calling program can retain other scalar data throughout all the requests. -/
theorem batchBlock_bits_at (call : Block) (hcall : BatchCallSpec ℚ call) {q : ℕ}
    (v : BatchLayout ℚ q) (m : Memory ℚ) (initial : BatchInput v m) (N B M : ℕ)
    (hN : ∀a, (v.query a).m≤N ∧ (v.query a).n≤N ∧ (v.query a).k≤N)
    (hstart : ∀p, ratBits (m.data p) ≤ M) (hinput : ∀a i j,
      ratBits ((v.query a).matrix ((v.query a).row i) ((v.query a).col j)) ≤ B)
    (hcap : detRegisterBits N B ≤ M) :
    ∃ t cost, cost ≤ q*(2200*(N+1)^7+17)+2 ∧
      Block.Eval (fun z => ∀p, ratBits (z.data p) ≤ M) (batchBlock call) m cost t ∧
      (∀ a : Fin q, t.data (v.answerBase+a.val)=answerOf (v.query a)) ∧
      (∀ a, 7≤a → a<v.answerBase → t.data a=m.data a) ∧ ∀ a, 20≤a → t.index a=m.index a := by
  have hsmall : 3 ≤ M := (Nat.le_add_right 3 _).trans hcap
  exact batchBlock_eval call hcall v m initial N hN (fun x => ratBits x ≤ M) hstart
    (show 3 ≤ M from hsmall) (show 3 ≤ M from hsmall) (fun x hx => by simpa [ratBits] using hx)
    (fun a j hj r => (queryRegisterBits v N B (fun a => (hN a).2.2) hinput a j hj r).trans hcap)

end MinorLoad
end Compression
end LinearProgramming
end Optimization
end OAI
