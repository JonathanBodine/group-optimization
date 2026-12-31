import GeneralDeltaIP.FlowChain.Choice

/-! # A bounded sequence of relaxations with explicit minimizing paths -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Tables

open Finset GroupSFM GroupSFM.Machine
open scoped Classical

namespace Chain

open GroupConstrainedIP TrimodularIP.Margin Certificates

variable {Ω : Type} {E : Env Ω} {src : Ω → Value} {m k : Ω → ℕ}
  {V : Ω → Type} {D : ∀ i, Chain (m i) (V i)} {x y : ∀ i, Bid (m i)}

theorem stateWords {m k : ℕ} {V : Type} (D : Chain m V) (le : k ≤ m) :
    (D.state k).words ≤ m * (m*m + m + 3) + m + 1 := by
  unfold state
  rw [Value.words]
  gcongr
  apply le_trans (b := ∑ _ : Fin m, (m*m + m + 3))
  · refine Finset.sum_le_sum fun i _ ↦ ?_
    let L := (D.scan k (D.dst i)).word
    have b : L.length ≤ m := (D.scan_bound k _).trans le
    have c : ∑ j, ((L.get j).val + 1) ≤ m*m := by
      refine le_trans (b := ∑ _j : Fin L.length, m) ?_ ?_
      · exact Finset.sum_le_sum fun j _ ↦ (L.get j).isLt
      simpa using Nat.mul_le_mul_right m b
    simp only [Bid.data,output,Value.words]
    dsimp only [L] at b c
    omega
  simp

theorem finalCode {j : ∀ i, Fin (m i)}
    (d : SP E (fun i ↦ (D i).input)) (a : SP E (fun i ↦ .idx (j i).val)) :
    SP E (fun i ↦ .bit (decide ((D i).dst (j i) = (D i).last))) :=
  (d.snd.snd.snd.snd.fst.mem a).iff fun _ ↦ by simp

theorem scanCode (d : SP E (fun i ↦ (D i).input)) :
    SP E (fun i ↦ (D i).state (m i)) := by
  have store : Storage E m (fun i k ↦ (D i).state k) (fun _ _ _ ↦ True) := by
    constructor
    · have n := d.fst.len.idx_time
      have t := ((n.mul (((n.mul n).add n).add (.const 3))).add n).add (.const 1)
      exact (t.pull Sigma.fst).mono fun i ↦ stateWords (D i.1) (by omega)
    refine (Small.const 0).mono fun i ↦ ?_
    simp [state,Bid.data,output,Value.width]
  have init : SP E (fun i ↦ (D i).state 0) := by
    refine d.fst.len.vec fun _ l j ↦ ?_
    exact nilCode (m := fun i ↦ m i.1) (finalCode (d.pull l) j)
  refine d.fst.len.fold init store fun _ l _ old ↦ ?_
  refine old.len.vec fun _ r j ↦ ?_
  have arg := d.pull (r.trans l)
  have adj := arg.snd.snd.snd.snd.snd.get (i := fun i ↦ i.2) j
  refine stepCode (k := fun i ↦ i.1.2.val) arg (finalCode arg j) ?_ (old.pull r)
  exact adj.len.vec fun _ t u ↦ ((adj.pull t).mem u).iff fun _ ↦ by simp [eq_comm]

theorem firstCode (d : SP E (fun i ↦ (D i).input)) :
    SP E (fun i ↦ ((D i).scan (m i+1) (D i).first).data) := by
  refine stepCode d d.snd.snd.fst ?_ (scanCode d)
  refine d.fst.len.vec fun _ l j ↦ ?_
  exact ((d.snd.snd.snd.fst.pull l).mem j).iff fun _ ↦ by simp

end Chain

theorem chainPrice : ChainPrice := by
  intro Ω src m V D hs hd rank
  let best := fun i ↦ (D i).scan (m i+1) (D i).first
  refine ⟨fun i ↦ (best i).yes,fun i ↦ (best i).word,bitData_iff.mpr ?_,?_⟩
  · exact TrimodularIP.Margin.Binary.map (bitData_iff.mp hs) (bitData_iff.mp hd)
      fun _ d ↦ Chain.firstCode d
  intro i
  have ok := (D i).scan_ok (m i+1) (D i).first
  exact ⟨ok.1,fun W path ↦ ok.2 W (((D i).short (rank i) path).trans (Nat.le_succ _)) path⟩

end GroupOptimization.GeneralDeltaIP.Flow.Tables
