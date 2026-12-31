import GeneralDeltaIP.FlowPartition.Pack

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Tables

open Finset Matrix GroupSFM GroupSFM.Machine FlowPrivate Terminals ResiduePatterns
open scoped Classical
open TrimodularIP.Margin GroupConstrainedIP Certificates

namespace Partition

variable {G : Type} [AddCommGroup G] {n s g r : ℕ} {J : Instance G}

namespace Side

variable (D : Side J)

def join (x : Pick D.menu) (y : Pick D.other.menu) : J.Word :=
  fun i ↦ if i ∈ D.own then D.read i (x i) else D.other.read i (y i)

def delta := total J.A J.T J.x - total J.A J.T D.w

def demand := fun v ↦ if v ∈ D.S then D.delta v else 0

theorem marks (x : Pick D.menu) (y : Pick D.other.menu) :
    mark J.T (D.join x y) = mark D.menu x + mark D.other.menu y := by
  rw [mark,mark,mark,← sum_add_distrib]
  exact sum_congr rfl fun i _ ↦ by by_cases h : i ∈ D.own <;> simp [join,menu,other,h]; rfl

theorem costs (x : Pick D.menu) (y : Pick D.other.menu) :
    cost J.T (D.join x y) = cost D.menu x + cost D.other.menu y := by
  rw [cost,cost,cost,← sum_add_distrib]
  exact sum_congr rfl fun i _ ↦ by by_cases h : i ∈ D.own <;> simp [join,menu,other,h]; rfl

theorem single (i) (j : Fin (D.menu i).size) :
    emit (D.path i) ((D.menu i).q j) =
      emit (J.A i) ((J.T i).q (D.read i j)) - emit (J.A i) ((J.T i).q (D.w i)) := by
  rw [emit,emit,emit,← sum_sub_distrib]
  apply sum_congr rfl
  intro k _
  change ((J.T i).q (D.read i j) k - (J.T i).q (D.w i) k) • _ = _
  rw [← sub_smul]
  by_cases hk : k ∈ slots (J.A i) D.S
  · rw [path,ite_eq_left hk]
  rw [(D.holds i j).2 k hk,sub_self,zero_smul,zero_smul]

theorem totals (x : Pick D.menu) (y : Pick D.other.menu) :
    total J.A J.T (D.join x y) - total J.A J.T D.w =
      total D.path D.menu x + total D.other.path D.other.menu y := by
  simp only [total,← sum_add_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [D.single,D.other.single]
  by_cases h : i ∈ D.own
  · have u := (D.other.holds i (y i)).1 (by simp [other,h])
    rw [u,sub_self,add_zero,join,ite_eq_left h]
  rw [(D.holds i (x i)).1 h,sub_self,zero_add,join,ite_eq_right h]
  rfl

theorem supported (x : Pick D.menu) {v} (out : v ∉ D.S) :
    total D.path D.menu x v = 0 := by
  rw [total,Finset.sum_apply]
  refine sum_eq_zero fun i _ ↦ ?_
  rw [emit,Finset.sum_apply]
  refine sum_eq_zero fun k _ ↦ ?_
  cases eq : D.path i k with
  | none => simp [Terminals.pin]
  | some l =>
    have ne : v ≠ l.1 := fun h ↦ out (h.symm ▸ (D.origin eq).2)
    simp [Terminals.pin,Gain.Reading.unit,ne]

theorem matched (x : Pick D.menu) (y : Pick D.other.menu) :
    total J.A J.T (D.join x y) = total J.A J.T J.x ↔
      total D.path D.menu x = D.demand ∧ total D.other.path D.other.menu y = D.other.demand := by
  rw [← sub_left_inj (a := total J.A J.T D.w),D.totals]
  change _ + _ = D.delta ↔ _
  constructor
  · intro h
    constructor
    · funext v
      by_cases hv : v ∈ D.S
      · rw [demand,ite_eq_left hv,← h,Pi.add_apply,D.other.supported y (by simp [other,hv]),add_zero]
      rw [demand,ite_eq_right hv,D.supported x hv]
    funext v
    unfold demand
    change _ = if v ∈ D.Sᶜ then D.delta v else 0
    by_cases hv : v ∈ D.S
    · rw [ite_eq_right (by simp [hv]),D.other.supported y (by simp [other,hv])]
    rw [ite_eq_left (by simp [hv]),← h,Pi.add_apply,D.supported x hv,zero_add]
  rintro ⟨u,v⟩
  rw [u,v]
  funext i
  by_cases h : i ∈ D.S <;> simp [demand,other,delta,h]

end Side
end Partition

end GroupOptimization.GeneralDeltaIP.Flow.Tables
