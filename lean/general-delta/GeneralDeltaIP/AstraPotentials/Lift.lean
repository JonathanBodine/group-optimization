import GeneralDeltaIP.AstraPotentials.Interval

/-! # Transporting local reading functions without giving them to the program -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Potentials

open Matrix Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open Finset Paper.S6 Paper.S6.Potential FlowPrivate ResiduePatterns Stable Stable.Box

namespace Pairs

variable (P : Pairs)

def expand : Cluster := ⟨P.r,fun i ↦ (P.block i).expand⟩

def forget (x : P.expand.Point) : P.Point := fun i ↦ (x i).1

theorem lift_point {x : P.Point} (h : P.feasible x) :
    ∃ y, P.expand.feasible y ∧ P.forget y = x := by
  choose y ok eq using fun i ↦ (P.block i).extend (h i)
  exact ⟨y,ok,funext eq⟩

theorem forget_feasible {x : P.expand.Point} (h : P.expand.feasible x) :
    P.feasible (P.forget x) := fun i ↦ (P.block i).accepts (h i)

theorem read_eq {x y : P.expand.Point} (hx : P.expand.feasible x) (hy : P.expand.feasible y)
    (j : P.Index) (e : P.expand.selection x j = P.expand.selection y j) :
    P.read j (P.forget x) = P.read j (P.forget y) := by
  exact ((P.block j.1).entry (hx j.1) j.2).trans
    ((congrArg (fun a ↦ (P.block j.1).l j.2 + (a : Fin ((P.block j.1).len j.2)).val) e).trans
      ((P.block j.1).entry (hy j.1) j.2).symm)

theorem value_eq (x : P.expand.Point) : P.expand.gain x = P.profit (P.forget x) := by
  simp only [Cluster.gain,Component.gain,expand,Part.expand,line,Finset.sum_const_zero,
    sub_zero,profit,forget]
  rfl

variable {H : Type} [AddCommGroup H]

/-- Extend each term off the feasible set by agreeing with a feasible
completion whenever the selected row numbers admit one. -/
theorem term (t : P.Point → H) (S : Finset P.Index)
    (dep : ∀ x y, (∀ j ∈ S, P.read j x = P.read j y) → t x = t y) :
    ∃ u : P.expand.Point → H,
      (∀ x, P.expand.feasible x → u x = t (P.forget x)) ∧
      ∀ x y, (∀ j ∈ S, P.expand.selection x j = P.expand.selection y j) → u x = u y := by
  let condition := fun x z ↦ P.expand.feasible z ∧
    ∀ j ∈ S, P.expand.selection x j = P.expand.selection z j
  let choose := fun c : P.expand.Point → Prop ↦
    if h : ∃ a, c a then t (P.forget h.choose) else 0
  refine ⟨fun x ↦ choose (condition x),fun x hx ↦ ?_,fun x y he ↦ ?_⟩
  · have p : ∃ a, condition x a := ⟨x,hx,fun _ _ ↦ rfl⟩
    dsimp only [choose]
    rw [dite_eq_left p]
    exact dep _ _ fun j hj ↦ (P.read_eq hx p.choose_spec.1 j (p.choose_spec.2 j hj)).symm
  refine congrArg choose (funext fun z ↦ propext (and_congr_right fun _ ↦ ?_))
  exact forall_congr' fun j ↦ forall_congr' fun hj ↦ by rw [he j hj]

theorem lift_label {d : ℕ} {f : P.Point → H} (h : P.labels d f) :
    ∃ F : P.expand.Point → H, P.expand.Labels d F ∧
      ∀ x, P.expand.feasible x → F x = f (P.forget x) := by
  obtain ⟨a,b,t,l,e⟩ := h
  choose S m dep using l
  choose u eq loc using fun i ↦ P.term (t i) (S i) (dep i)
  let F := fun x ↦ a (P.forget x) + ∑ i, u i x
  refine ⟨F,⟨a,b,u,fun i ↦ ⟨S i,m i,loc i⟩,fun _ ↦ rfl⟩,fun x hx ↦ ?_⟩
  exact (congrArg (a (P.forget x) + ·) (sum_congr rfl (fun i _ ↦ eq i x hx))).trans (e _).symm

theorem transport {g d : ℕ} {X : List P.expand.Point} (h : P.expand.Hits g d X) :
    P.hits g d (X.map P.forget) := by
  refine ⟨?_,?_⟩
  · intro y hy
    obtain ⟨x,a,rfl⟩ := List.mem_map.mp hy
    exact P.forget_feasible (h.1 x a)
  intro H _ _ f ord l x hx
  obtain ⟨F,b,e⟩ := P.lift_label l
  obtain ⟨z,t,rfl⟩ := P.lift_point hx
  obtain ⟨y,hy,q,c⟩ := h.2 F ord b z t
  exact ⟨_,List.mem_map_of_mem hy,(e _ (h.1 _ hy)).symm.trans (q.trans (e _ t)),
    (P.value_eq z).symm.trans_le (c.trans_eq (P.value_eq y))⟩

end Pairs

end GroupOptimization.GeneralDeltaIP.Astra.Potentials
