import GeneralDeltaIP.Paper5.Cube

/-! # Freezing the first argument of a tensor and restricting the remaining coordinates -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S5

open Finset PolyHit
open scoped Classical

variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] {p d : ℕ}

def prepend (X : Finset V) (z : Finset (Fin d × V)) : Finset (Fin (d+1) × V) :=
  univ.filter fun b ↦ Fin.cases (b.2 ∈ X) (fun i ↦ (i,b.2) ∈ z) b.1

omit [DecidableEq V] in
theorem atFirst (X : Finset V) (z : Finset (Fin d × V)) (x : V) :
    (0,x) ∈ prepend X z ↔ x ∈ X := by simp [prepend]

omit [DecidableEq V] in
theorem atNext (X : Finset V) (z : Finset (Fin d × V)) (i : Fin d) (x : V) :
    (i.succ,x) ∈ prepend X z ↔ (i,x) ∈ z := by simp [prepend]

omit [DecidableEq V] in
theorem emptyMask : prepend (V := V) (d := d) ∅ ∅ = ∅ := by
  ext ⟨i,x⟩
  cases i using Fin.cases <;> simp [atFirst,atNext]

omit [DecidableEq V] in
theorem frontUnary : UnaryMap (fun X : Finset V ↦ prepend (d := d) X ∅) := by
  rintro ⟨i,v⟩
  cases i using Fin.cases with
  | zero => exact ⟨{v},by simp,fun Y Z h ↦ by rw [atFirst,atFirst,h _ (by simp)]⟩
  | succ i => exact ⟨∅,by simp,fun Y Z _ ↦ by rw [atNext,atNext]⟩

omit [DecidableEq V] in
theorem firstUnary (X : Finset V) : UnaryMap (prepend (d := d) X) := by
  rintro ⟨i,v⟩
  cases i using Fin.cases with
  | zero => exact ⟨∅,by simp,fun Y Z _ ↦ by rw [atFirst,atFirst]⟩
  | succ i => exact ⟨{(i,v)},by simp,fun Y Z h ↦ by rw [atNext,atNext,h _ (by simp)]⟩

omit [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] in
theorem embedUnary (e : W ↪ V) : UnaryMap (fun T ↦ T.map e) := by
  intro v
  by_cases m : ∃ i, e i = v
  · obtain ⟨i,rfl⟩ := m
    exact ⟨{i},by simp,fun Y Z h ↦ by rw [mem_map',mem_map',h _ (by simp)]⟩
  push Not at m
  exact ⟨∅,by simp,fun Y Z _ ↦ by simp [m]⟩

def headSum (A : (Fin (d+1) → V) → ZMod p) (X : Finset V)
    (u : Fin d → V) : ZMod p := ∑ i ∈ X, A (Fin.cons i u)

theorem tensorHead (A : (Fin (d+1) → V) → ZMod p) (X : Finset V)
    (z : Finset (Fin d × V)) : tensor A (prepend X z) = tensor (headSum A X) z := by
  unfold tensor
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (d+1) ↦ V)),Fintype.sum_prod_type_right]
  refine sum_congr rfl ?_
  intro u _
  simp only [Fin.consEquiv_apply,Fin.forall_fin_succ,Fin.cons_zero,Fin.cons_succ,atFirst,atNext]
  by_cases h : ∀ i, (i,u i) ∈ z
  · simp [h,headSum]
  simp [h]

def coordMap (d : ℕ) (e : W ↪ V) := (Function.Embedding.refl (Fin d)).prodMap e

theorem tensorEmbed (A : (Fin d → V) → ZMod p) (e : W ↪ V) (z : Finset (Fin d × W)) :
    tensor A (z.map (coordMap d e)) = tensor (fun u ↦ A (e ∘ u)) z := by
  symm
  let g (u : Fin d → W) : Fin d → V := e ∘ u
  have inj : Function.Injective g := fun x y h ↦ funext fun i ↦ e.injective (congrFun h i)
  unfold tensor
  refine Fintype.sum_of_injective g inj _ _ ?_ ?_
  · intro v hv
    apply ite_eq_right
    intro h
    have each (i) : ∃ y, e y = v i := by
      obtain ⟨y,_,hy⟩ := mem_map.mp (h i)
      exact ⟨y.2,congrArg Prod.snd hy⟩
    choose u hu using each
    exact hv ⟨u,funext hu⟩
  intro u
  have eq : (∀ i, (i,g u i) ∈ z.map (coordMap d e)) ↔ ∀ i, (i,u i) ∈ z :=
    forall_congr' fun i ↦ mem_map' (a := (i,u i)) (s := z) (coordMap d e)
  exact if_congr eq.symm rfl rfl

end GroupOptimization.GeneralDeltaIP.Paper.S5
