import GeneralDeltaIP.AstraTree.Rule
import GeneralDeltaIP.AstraTree.Counting

/-! # Interface table sizes and optimum at the root -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Shore.Box

open Matrix Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open Binary Finset

variable {J : Box} {S A B C : J.Side} {T X Y Z : J.Table} {W b g : ℕ}

theorem Good.size (h : J.Good S T) (w : Width S J.l J.u W)
    (c : Count J.I.space J.I.a.val S W b) (m : J.I.L.m ≤ g) : T.len ≤ g*b := by
  let f := fun i ↦ J.tag (T.row i).x
  have mp : Set.MapsTo f (↑(univ : Finset (Fin T.len))) (↑(univ : Finset J.I.L.G)) :=
    fun _ _ ↦ mem_univ _
  have s (z : J.I.L.G) (_ : z ∈ univ) : (univ.filter fun i ↦ f i = z).card ≤ b := by
    let A := univ.filter fun i ↦ f i = z
    let a := A.orderEmbOfFin rfl
    have he (i) : f (a i) = z := (mem_filter.mp (A.orderEmbOfFin_mem rfl i)).2
    refine c J.l J.u w (fun i ↦ (T.row (a i)).x) (fun i ↦ h.valid _) (fun i j e ↦ ?_)
    exact a.injective (h.unique _ _ ⟨e,(he i).trans (he j).symm⟩)
  have eq : Fintype.card J.I.L.G = J.I.L.m :=
    (Fintype.card_congr J.I.L.e.symm).trans (Fintype.card_fin _)
  have h := (card_eq_sum_card_fiberwise mp).trans_le (Finset.sum_le_sum s)
  simp [eq] at h
  exact h.trans (Nat.mul_le_mul_right _ m)

def Feasible (J : Box) (x : J.X) :=
  intVec ℚ x - J.I.a.val ∈ J.I.space ∧ J.l ≤ x ∧ x ≤ J.u ∧ J.tag x = J.I.L.r

def Solved (J : Box) (v : Option J.X) : Prop :=
  match v with
  | none => ∀ x, ¬ J.Feasible x
  | some x => J.Feasible x ∧ ∀ y, J.Feasible y → J.price y ≤ J.price x

theorem whole {x} : J.fits univ x ∧ J.tag x = J.I.L.r ↔ J.Feasible x := by
  have e : proj J.I.space univ = J.I.space := by ext; simp [mem_proj]
  simp [Feasible,fits,Point,Aff,e,InBox,forall_and,Pi.le_def,and_assoc]

theorem result_none (h : J.Good univ T) (none : ∀ i, (T.row i).label ≠ J.I.L.r) :
    J.Solved Option.none := by
  intro x hx
  obtain ⟨f,e⟩ := whole.mpr hx
  obtain ⟨i,hi,_⟩ := h.covers x f
  exact none i ((h.labels i).trans (hi.2.symm.trans e))

theorem result_some (h : J.Good univ T) (i) (ok : (T.row i).label = J.I.L.r) :
    J.Solved (some (T.row i).x) := by
  have e := (h.labels i).symm.trans ok
  refine ⟨whole.mp ⟨h.valid i,e⟩,fun y hy ↦ ?_⟩
  obtain ⟨f,t⟩ := whole.mpr hy
  obtain ⟨j,hj,u⟩ := h.covers y f
  have a : Aff J.I.space J.I.a.val univ (intVec ℚ (T.row i).x) := (h.valid i).1
  have k : Aff J.I.space J.I.a.val univ (intVec ℚ (T.row j).x) := (h.valid j).1
  have s := k.sub a
  have g : Same J.I.space (T.row j).x (T.row i).x := by
    simpa [Same,mem_proj] using s
  rwa [h.unique _ _ ⟨g,hj.2.symm.trans (t.trans e.symm)⟩] at u

end GroupOptimization.GeneralDeltaIP.Astra.Shore.Box
