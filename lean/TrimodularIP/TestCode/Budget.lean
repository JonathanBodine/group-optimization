import TrimodularIP.TestCode.Cases
import TrimodularIP.RecoveryCode.Storage

/-!
# Binary size for the trial threshold input
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.UnitBox.Test

open Matrix Circuits Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine Finset Margin Certificates
open scoped Classical

/-- The legacy fixed-bound input omits the enumeration size. -/
structure Bounded (B : ℕ) extends Test where
  upper : T ≤ B

namespace Bounded
variable {B : ℕ} (I : Bounded B)

def data := I.toTest.data
def src := Value.pair (Seed.seed true) (.pair I.data (.pair (.rat I.t) (.idx I.T)))
def ok := I.toTest.ok

def budget := I.m + I.n + I.data.width + (Value.rat I.t).width

theorem words : Time (@budget B) (fun j ↦ j.data.words) := by
  have hm : Time (@budget B) (fun j ↦ j.m) := Small.base.mono fun j ↦ by unfold budget; omega
  have hn : Time (@budget B) (fun j ↦ j.n) := Small.base.mono fun j ↦ by unfold budget; omega
  have row := (hn.add hn).add (.const 1)
  have vec := (hm.add hm).add (.const 1)
  have mat := ((hm.mul row).add hm).add (.const 1)
  simp only [data,Test.data,Recovery.encoded_words]
  exact (mat.add ((vec.add ((vec.add row).add (.const 1))).add (.const 1))).add (.const 1)

theorem pair {u v : Bounded B → Value}
    (a : Time budget (fun j ↦ size (u j))) (b : Time budget (fun j ↦ size (v j))) :
    Time budget (fun j ↦ size (.pair (u j) (v j))) :=
  ((a.add b).add (.const 1)).mono fun _ ↦ size_pair ..

theorem sized : Time (@budget B) (fun j ↦ size j.src) := by
  have hd : Time (@budget B) (fun j ↦ size j.data) :=
    words.add (Small.base.mono fun j ↦ by unfold budget; omega)
  have ht : Time (@budget B) (fun j ↦ size (.rat j.t)) :=
    (Small.const 1).add (Small.base.mono fun j ↦ Nat.le_add_left ..)
  have hT : Time (@budget B) (fun j ↦ size (.idx j.T)) := by
    refine (Small.const (B+1)).mono fun j ↦ ?_
    have := j.upper
    simp only [size,Value.words,Value.width]
    omega
  exact pair (.const _) (pair hd (pair ht hT))

end Bounded
end GroupOptimization.TrimodularIP.UnitBox.Test
