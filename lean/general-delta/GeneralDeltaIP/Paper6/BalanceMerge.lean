import GeneralDeltaIP.Paper6.BalancePart

/-! # Gluing local table choices without duplicating costs or gains -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Balance

open Finset GroupSFM GroupSFM.Machine GroupConstrainedIP FlowPrivate Terminals Flow.Tables
open Paper.S6.Compact Graphic.Grid TrimodularIP.PriceReduction
open scoped Classical

namespace Task

variable (J : Task) (b : J.Piece)

def trim (x : Pick J.T) : Pick (J.partMenu b) := fun i ↦
  ⟨if J.owns b i then (x i).val else 0,by
    by_cases h : J.owns b i
    · simp [partMenu,h]
    rw [ite_eq_right h]; exact J.part_live b i⟩

def merge (x : ∀ a, Pick (J.partMenu a)) : Pick J.T := fun i ↦
  ⟨(x (J.owner i) i).val,by
    have eq : (J.partMenu (J.owner i) i).size = (J.T i).size := by
      rw [partMenu,ite_eq_left (J.own i)]
    exact (x (J.owner i) i).isLt.trans_eq eq⟩

theorem trim_merge (x : ∀ a, Pick (J.partMenu a)) :
    J.trim b (J.merge x) = x b := by
  funext i
  apply Fin.ext
  by_cases h : J.owns b i
  · obtain rfl := J.owner_eq.mp h
    simp [trim,merge,h]
  have le := (x b i).isLt
  have eq : (J.partMenu b i).size = 1 := by rw [partMenu,ite_eq_right h]; rfl
  have z : (x b i).val = 0 := by omega
  simp [trim,h,z]

private theorem entry_eq {A B : Menu J.L.G} {a : Fin A.size} {c : Fin B.size}
    (e : A = B) (x : a.val = c.val) :
    (A.q a,A.c a,A.h a) = (B.q c,B.c c,B.h c) := by
  subst B
  obtain rfl := Fin.ext x
  rfl

private theorem trim_entry (x : Pick J.T) (j) :
    let A := J.partMenu b j
    let a := J.trim b x j
    (A.q a,A.c a,A.h a) = if J.owns b j then ((J.T j).q (x j),(J.T j).c (x j),(J.T j).h (x j))
      else (0,0,0) := by
  by_cases h : J.owns b j
  · rw [ite_eq_left h]
    exact J.entry_eq (by rw [partMenu,ite_eq_left h]) (by simp [trim,h])
  rw [ite_eq_right h]
  exact J.entry_eq (B := dummy J.L.G) (c := ⟨0,Nat.one_pos⟩)
    (by rw [partMenu,ite_eq_right h]) (by simp [trim,h])

theorem trim_key (x : Pick J.T) (j) :
    (J.partMenu b j).q (J.trim b x j) = if J.owns b j then (J.T j).q (x j) else 0 := by
  have t := J.trim_entry b x j
  by_cases h : J.owns b j <;> simp [h] at t ⊢ <;> exact t.1

theorem trim_cost (x : Pick J.T) (j) :
    (J.partMenu b j).c (J.trim b x j) = if J.owns b j then (J.T j).c (x j) else 0 := by
  have t := J.trim_entry b x j
  by_cases h : J.owns b j <;> simp [h] at t ⊢ <;> exact t.2.1

theorem trim_gain (x : Pick J.T) (j) :
    (J.partMenu b j).h (J.trim b x j) = if J.owns b j then (J.T j).h (x j) else 0 := by
  have t := J.trim_entry b x j
  by_cases h : J.owns b j <;> simp [h] at t ⊢ <;> exact t.2.2

theorem total_cost (x : Pick J.T) :
    ∑ b, cost (J.partMenu b) (J.trim b x) = cost J.T x := by
  simp only [cost,trim_cost,owner_eq]
  rw [sum_comm]
  simp

theorem total_gain (x : Pick J.T) :
    ∑ b, mark (J.partMenu b) (J.trim b x) = mark J.T x := by
  simp only [Flow.Tables.mark,trim_gain,owner_eq]
  rw [sum_comm]
  simp

theorem no_touch (j v) (h : ¬ J.touch j v) (x : Pick J.T) :
    emit (J.A j) ((J.T j).q (x j)) v = 0 := by
  rw [emit,Finset.sum_apply]
  apply sum_eq_zero
  intro k _
  have z : Terminals.pin (J.A j k) v = 0 := by
    cases e : J.A j k with
    | none => rfl
    | some y =>
      have ne : v ≠ y.1 := by
        rintro rfl
        exact h ⟨k,y.2,e⟩
      simp [Terminals.pin,Gain.Reading.unit,ne]
  rw [Pi.smul_apply,z,smul_zero]

theorem trim_balance (x : Pick J.T) (v) :
    total (J.partPath b) (J.partMenu b) (J.trim b x) v =
      if J.site b v then total J.A J.T x v else 0 := by
  unfold Flow.Tables.total
  rw [Finset.sum_apply,Finset.sum_apply]
  by_cases hin : J.site b v
  · rw [ite_eq_left hin]
    apply sum_congr rfl
    intro j _
    rw [trim_key,partPath]
    by_cases h : J.owns b j
    · rw [ite_eq_left h,ite_eq_left h]
    rw [ite_eq_right h,ite_eq_right h,Flow.Tables.Instance.emit_zero]
    exact (J.no_touch j v (fun hv ↦ h ((J.own_site hv).mpr hin)) x).symm
  rw [ite_eq_right hin]
  apply sum_eq_zero
  intro j _
  rw [trim_key,partPath]
  by_cases h : J.owns b j
  · rw [ite_eq_left h,ite_eq_left h]
    exact J.no_touch _ _ (fun hv ↦ hin ((J.own_site hv).mp h)) x
  rw [ite_eq_right h,ite_eq_right h,Flow.Tables.Instance.emit_zero]
  rfl

theorem trim_all (x : Pick J.T) : total J.A J.T x = J.d ↔
    ∀ b, total (J.partPath b) (J.partMenu b) (J.trim b x) = J.partDemand b := by
  constructor
  · intro h b
    funext i
    rw [trim_balance,h,partDemand]
  intro h
  funext i
  obtain ⟨b,hi⟩ := (J.covered i).exists
  have z := congrFun (h b) i
  simpa [trim_balance,partDemand,hi] using z

end Task
end GroupOptimization.GeneralDeltaIP.Paper.S6.Balance
