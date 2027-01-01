import GeneralDeltaIP.Paper6.PlanarBoundary

/-! # Net inflows at the three terminals and at the private grid nodes -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Planar

open Finset FlowScalar ResiduePatterns FlowPrivate GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical


theorem option_zero {E V : Type} [Fintype E] [Fintype V] [DecidableEq V]
    (D : Graph E (Option V)) (x : E → ℤ) :
    D.balance x = 0 ↔ ∀ v, D.balance x (some v) = 0 := by
  refine ⟨fun h v ↦ congrFun h _,?_⟩
  intro h
  funext v
  cases v with
  | some v => exact h v
  | none =>
    have t := D.total x
    rw [Fintype.sum_option] at t
    simpa [h] using t

namespace Data

variable (D : Data) (x : D.Edge → ℤ)

abbrev inside := x ∘ Sum.inl

theorem some_net (v) : D.flow.balance x (some v) =
    net D.tail D.head (D.inside x) v + ∑ j : Fin 3, unit (j.castAdd D.n) v * x (.inr j) := by
  rw [Graph.balance,net,Fintype.sum_sum_type]
  simp [inc,unit,net,inside,flow,port]

theorem private_net (i : Fin D.n) :
    D.flow.balance x (some (i.natAdd 3)) = net D.tail D.head (D.inside x) (i.natAdd 3) := by
  rw [some_net]
  have ne (j : Fin 3) : j.castAdd D.n ≠ i.natAdd 3 := by simp [Fin.ext_iff]; omega
  simp [unit,ne]

theorem public_net (i : Fin 3) :
    D.flow.balance x (D.port i) = D.boundary (D.inside x) i + x (.inr i) := by
  rw [port,some_net]
  have eq (j : Fin 3) : j.castAdd D.n = i.castAdd D.n ↔ j = i := by simp [Fin.ext_iff]
  simp [unit,eq,boundary,ite_mul]

theorem center_net :
    D.flow.balance x none = -∑ i : Fin 3, x (.inr i) := by
  rw [Graph.balance,net,Fintype.sum_sum_type]
  simp [inc,unit,flow,port]

theorem flow_zero : D.flow.balance x = 0 ↔
    D.internal (D.inside x) ∧ ∀ i, D.boundary (D.inside x) i + x (.inr i) = 0 := by
  rw [option_zero]
  constructor
  · intro h
    exact ⟨fun i ↦ (D.private_net x i).symm.trans (h _),fun i ↦ (D.public_net x i).symm.trans (h _)⟩
  rintro ⟨h,b⟩ j
  induction j using Fin.addCases with
  | left i => exact (D.public_net x i).trans (b _)
  | right i => exact (D.private_net x i).trans (h _)

def collapse (j : Fin (3+D.n)) : Option (Fin D.n) :=
  Fin.addCases (fun _ ↦ none) some j

def compact : Graph D.Edge (Option (Fin D.n)) :=
  ⟨Sum.elim (D.collapse ∘ D.tail) (fun _ ↦ none),Sum.elim (D.collapse ∘ D.head) (fun _ ↦ none)⟩

theorem collapse_eq (j : Fin (3+D.n)) (i : Fin D.n) :
    D.collapse j = some i ↔ j = i.natAdd 3 := by
  induction j using Fin.addCases with
  | left k =>
    simp [collapse,Fin.ext_iff]
    omega
  | right k => simp [collapse,Fin.ext_iff]

theorem compact_zero : D.compact.balance x = 0 ↔ D.internal (D.inside x) := by
  rw [option_zero,internal]
  refine forall_congr' fun i ↦ ?_
  rw [Graph.balance,net,Fintype.sum_sum_type]
  simp [inc,unit,net,compact,inside,collapse_eq]

theorem bounds (f : Triple) : D.allowed f x ↔
    (∀ j, Bit (D.inside x j)) ∧ ∀ i, x (.inr i) = f i := by
  constructor
  · rintro ⟨a,b⟩
    exact ⟨fun j ↦ ⟨a (.inl j),b (.inl j)⟩,fun i ↦ le_antisymm (b (.inr i)) (a (.inr i))⟩
  rintro ⟨a,b⟩
  constructor
  · rintro (j|i)
    · exact (a j).1
    exact (b i).symm.le
  rintro (j|i)
  · exact (a j).2
  exact (b i).le

theorem width_one (f : Triple) : D.width f := by
  rintro (j|i) <;> simp [upper,lower]

theorem body_cost : D.cost x = D.body.price (D.inside x) - D.K := by
  rw [cost,Fintype.sum_sum_type]
  simp [Gadget.price,body,inside]
  rfl

theorem flow_loopless (h : ∀ j, D.tail j ≠ D.head j) : D.flow.loopless := by
  rintro (j|i) <;> simp [flow,port,h]

end Data
end GroupOptimization.GeneralDeltaIP.Paper.S6.Planar
