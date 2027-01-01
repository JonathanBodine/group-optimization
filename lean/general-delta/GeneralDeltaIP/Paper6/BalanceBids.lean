import GeneralDeltaIP.Paper6.BalanceMerge

/-! # Combining the independent component bids with one balanced instance

In the last problem an unavailable component label contributes one
unit across the same two sites. Demand zero enforces availability for
every selected label. All placements have positive signs, and within
each menu the two possible keys differ by a single root. -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Balance

open Finset GroupSFM GroupSFM.Machine GroupConstrainedIP FlowPrivate Terminals Flow.Tables
open Paper.S6.Compact Graphic.Grid TrimodularIP.PriceReduction
open scoped Classical

open ResiduePatterns

def pairPath : Path 2 := ![some (0,true),some (1,true),none]

def flagKey (yes : Prop) : Triple := if yes then 0 else ![1,-1,0]

theorem flag_valid (a : Prop) : flagKey a ∈ W := by
  unfold flagKey
  split <;> simp [W]

theorem flag_unit (a b : Prop) : flagKey b - flagKey a ∈ UnitTransferOrZero := by
  refine ⟨Tables.plane_sub (flag_valid b) (flag_valid a),?_⟩
  intro i
  fin_cases i <;> simp [flagKey] <;> split_ifs <;> norm_num

theorem flag_emit (a : Prop) : emit pairPath (flagKey a) 0 = if a then 0 else 1 := by
  by_cases h : a <;>
    simp [emit,Fin.sum_univ_three,pairPath,flagKey,h,Terminals.pin,Gain.Reading.unit,Stable.Box.act]

structure Bids (J : Task) where
  yes : J.Piece → Fin J.L.m → Prop
  x : ∀ b : J.Piece, Fin J.L.m → Pick (J.partMenu b)

abbrev Choice (J : Task) := J.Piece → Fin J.L.m

namespace Bids
variable {J : Task} (R : Bids J)

def Correct := ∀ b t, answer (J.partPath b) (J.partMenu b) (J.partDemand b)
  (J.L.e t) (R.yes b t) (R.x b t)

def offer (b : J.Piece) : Menu J.L.G where
  size := J.L.m
  q i := flagKey (R.yes b i)
  h := J.L.e
  c i := cost (J.partMenu b) (R.x b i)
  valid _ := flag_valid _
  distinct := fun _ _ h ↦ J.L.e.injective (congrArg Prod.snd h)

def final : Task :=
  ⟨2,J.n+1,J.L,fun _ ↦ pairPath,R.offer,0,
    fun _ ↦ Nat.zero_lt_of_lt (J.L.e.symm J.L.r).isLt⟩

theorem valid : Valid R.final.A R.final.T 0 := by
  refine ⟨R.final.live,fun _ ↦ oneStep (fun _ _ ↦ flag_unit _ _),?_,?_,?_⟩
  · intro j k l v a b
    change pairPath k = _ → pairPath l = _ → _
    fin_cases k <;> fin_cases l <;> simp [pairPath] <;> grind
  · intro j k h i
    change pairPath k = none at h
    change flagKey _ k = 0
    fin_cases k <;> simp [pairPath,flagKey] at h ⊢; split <;> rfl
  intro m B _ neg
  by_cases pos : 0 < m
  · refine False.elim (neg ⟨0,pos⟩ ⟨fun _ ↦ true,?_⟩)
    intro j k l v a w b x y _ _
    have all (u : Fin 3) x b (h : pairPath u = some (x,b)) : b = true := by
      fin_cases u <;> simp [pairPath] at h <;> tauto
    rw [all k _ _ x,all l _ _ y]
  omega

theorem final_size : R.final.size = 2 + (J.n+1) + J.L.m + (J.n+1) * J.L.m := by
  simp [Task.size,final,offer]
  exact Or.inl (Finset.card_univ.trans (Fintype.card_fin (J.n+1)))

theorem balance_iff (y : Choice J) :
    total R.final.A R.final.T y = R.final.d ↔ ∀ b, R.yes b (y b) := by
  constructor
  · intro h b
    have low (a : J.Piece) : 0 ≤ emit pairPath (flagKey (R.yes a (y a))) 0 := by
      rw [flag_emit]; split <;> norm_num
    have le := single_le_sum (fun a _ ↦ low a) (mem_univ b)
    have z := congrFun h (0 : Fin 2)
    change (∑ a, emit pairPath (flagKey (R.yes a (y a)))) 0 = 0 at z
    rw [Finset.sum_apply] at z
    rw [z,flag_emit] at le
    by_contra bad
    simp [bad] at le
  intro h
  change ∑ a, emit pairPath (flagKey (R.yes a (y a))) = 0
  exact sum_eq_zero fun a _ ↦ by
    rw [flagKey,ite_eq_left (h a),Flow.Tables.Instance.emit_zero]

def join (y : Choice J) := J.merge fun b ↦ R.x b (y b)

theorem join_cost (y : Choice J) :
    cost J.T (R.join y) = cost R.final.T y := by
  rw [← J.total_cost]
  simp only [join,Task.trim_merge]
  rfl

theorem recovers (ok : R.Correct) (y : Choice J)
    (live : total R.final.A R.final.T y = R.final.d)
    (h : Flow.Tables.mark R.final.T y = J.L.r) :
    total J.A J.T (R.join y) = J.d ∧ Flow.Tables.mark J.T (R.join y) = J.L.r := by
  have a (b) := (ok b (y b)).1 ((R.balance_iff y).mp live b)
  constructor
  · rw [J.trim_all]
    intro b
    rw [join,Task.trim_merge]
    exact (a b).1
  rw [← J.total_gain]
  simp_rw [join,Task.trim_merge,fun b ↦ (a b).2]
  exact h

end Bids
end GroupOptimization.GeneralDeltaIP.Paper.S6.Balance
