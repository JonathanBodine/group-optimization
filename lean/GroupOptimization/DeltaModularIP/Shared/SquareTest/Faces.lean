import GroupOptimization.DeltaModularIP.Shared.Grid.Dual
import GroupOptimization.DeltaModularIP.Shared.Readout.Middle
import GroupOptimization.DeltaModularIP.Shared.SquareTest.Edit

/-! # Reading the grid of faces with its perimeter attachments -/

namespace GroupOptimization.DeltaModularIP.Shared.SquareTest

open Finset Function Relations Binary

variable {n : ℕ}

private theorem side (i : Rim n) : ∃ a t, i = slot a t := by
  obtain ⟨⟨a,t⟩, rfl⟩ := finProdFinEquiv.surjective i
  exact ⟨a,t,rfl⟩

theorem rimLabels :
    open Matrix Module Cap Saturation in
    open scoped Classical in
    open Block Replication Readout PairRepair CyclicTest in
    open GroupOptimization.DeltaModularIP.Shared.Flag in
    ∀ {n : ℕ}, Injective (rimEdge (n := n)) ∧
      ∀ (a : Fin 4) (t : Fin (n+1)),
      rimEdge (slot a t) = edge a t ∧ rimCell (slot a t) = cell a t ∧
      (slot a t).val = a.val*(n+1)+t.val := by
  intro n
  have read (a : Fin 4) (t : Fin (n+1)) : rimEdge (slot a t) = edge a t ∧
      rimCell (slot a t) = cell a t := by
    simp [rimEdge,rimCell,slot]
  constructor
  · intro i j eq
    obtain ⟨a,t,rfl⟩ := side i
    obtain ⟨b,u,rfl⟩ := side j
    rw [(read a t).1, (read b u).1] at eq
    fin_cases a <;> fin_cases b <;> simp [edge,Fin.ext_iff,Fin.val_rev] at eq
    all_goals have : t = u := Fin.ext (by omega)
    all_goals rw [this]
  · intro a t
    refine ⟨(read a t).1, (read a t).2, ?_⟩
    simp [slot, finProdFinEquiv, Nat.add_comm, Nat.mul_comm]

open Grid.Faces

private theorem outside (i : Rim n) (e : Grid.Edge n) : rimEdge i ≠ across e := by
  obtain ⟨a,t,rfl⟩ := side i
  rw [(rimLabels.2 a t).1]
  rcases e with ⟨j,k⟩ | ⟨j,k⟩ <;> fin_cases a <;>
    simp [edge,across,right,top,Fin.ext_iff] <;> omega

private theorem boundary (x : Bits (Grid.Vertex n)) (i : Rim n) :
    Grid.Faces.cycle (n+1) x (rimEdge i) = x (rimCell i) := by
  obtain ⟨a,t,rfl⟩ := side i
  rw [(rimLabels.2 a t).1, (rimLabels.2 a t).2.1]
  simp only [Grid.Faces.cycle, LinearMap.add_apply, LinearMap.sub_apply, Pi.add_apply, Pi.sub_apply]
  have neg (a : ZMod 2) : 0 - a = a := (by decide : ∀ b : ZMod 2, 0 - b = b) a
  rcases (by decide : ∀ j : Fin 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) a with rfl | rfl | rfl | rfl
  · have b : scatter bottom x (edge 0 t) = x (cell 0 t) := at_image bottom_inj x (t,0)
    have z : scatter top x (edge 0 t) = 0 := off_image (by simp [edge,top]) x
    have l : scatter left x (edge 0 t) = 0 := off_image (fun _ ↦ Sum.inr_ne_inl) x
    have r : scatter right x (edge 0 t) = 0 := off_image (fun _ ↦ Sum.inr_ne_inl) x
    rw [b,z,l,r,sub_zero,sub_zero,add_zero]
  · have r : scatter right x (edge 1 t) = x (cell 1 t) :=
      at_image right_inj x (Fin.last _,t)
    have l : scatter left x (edge 1 t) = 0 := off_image (by simp [edge,left,Fin.ext_iff]; omega) x
    have b : scatter bottom x (edge 1 t) = 0 := off_image (fun _ ↦ Sum.inl_ne_inr) x
    have z : scatter top x (edge 1 t) = 0 := off_image (fun _ ↦ Sum.inl_ne_inr) x
    rw [b,z,l,r,sub_zero,sub_zero,zero_add]
  · have z : scatter top x (edge 2 t) = x (cell 2 t) :=
      at_image top_inj x (t.rev,Fin.last _)
    have b : scatter bottom x (edge 2 t) = 0 := off_image (by simp [edge,bottom,Fin.ext_iff]; omega) x
    have l : scatter left x (edge 2 t) = 0 := off_image (fun _ ↦ Sum.inr_ne_inl) x
    have r : scatter right x (edge 2 t) = 0 := off_image (fun _ ↦ Sum.inr_ne_inl) x
    rw [b,z,l,r,sub_zero,add_zero,neg]
  · have l : scatter left x (edge 3 t) = x (cell 3 t) := at_image left_inj x (0,t.rev)
    have r : scatter right x (edge 3 t) = 0 := off_image (by simp [edge,right]) x
    have b : scatter bottom x (edge 3 t) = 0 := off_image (fun _ ↦ Sum.inl_ne_inr) x
    have z : scatter top x (edge 3 t) = 0 := off_image (fun _ ↦ Sum.inl_ne_inr) x
    rw [b,z,l,r,sub_zero,add_zero,neg]

private theorem spread_at (w : Bits (Rim n)) (i : Rim n) :
    spread rimEdge w (rimEdge i) = w i := by
  rw [spread, sum_eq_single_of_mem i (mem_univ _)]
  · simp
  intro j _ ne
  exact ite_eq_right (fun eq ↦ ne (rimLabels.1 eq))

private theorem spread_off (w : Bits (Rim n)) (e : Grid.Edge n) :
    spread rimEdge w (across e) = 0 := by
  exact sum_eq_zero (fun i _ ↦ ite_eq_right (outside i e))

theorem facesOf (transfer : (
    open Matrix Module Cap Saturation in
    open scoped Classical in
    open Block Replication Readout PairRepair CyclicTest in
    open GroupOptimization.DeltaModularIP.Shared.Flag in
    ∀ {E I J X Y : Type} [Fintype E] [Fintype I] [Fintype J] (l : I → E)
      (P : J → Bits I) (f : X → Bits E) (g : Y → Bits E) (U : Space E),
      presents U f → presents (dual U) g → ∀ k, limited (liftRows l P ∘ f) k →
      limited (fun z : Bits J × Y ↦ liftDual l P z.1 (g z.2)) k)) :
    open Matrix Module Cap Saturation in
    open scoped Classical in
    open Block Replication Readout PairRepair CyclicTest in
    open GroupOptimization.DeltaModularIP.Shared.Flag in
    ∀ {J : Type} [Fintype J] {n k : ℕ} (P : J → Bits (Rim n)),
      limited (around P) k → limited (attached P) k := by
  intro J _ n k P small
  have primal : Readout.presents (Grid.gradient (n+1)) (Grid.difference (n+1)) :=
    fun _ ↦ Iff.rfl
  have faces : Readout.presents (dual (Grid.gradient (n+1))) (Grid.Faces.cycle (n+1)) := by
    rw [← Grid.Faces.basis n]
    exact fun _ ↦ Iff.rfl
  have lifted := transfer rimEdge P _ _ _ primal faces k small
  refine Readout.inheritFlags _ _ ?_ k lifted
  let label : DualLabels n J → J ⊕ Grid.Edge (n+1) :=
    Sum.elim Sum.inl (Sum.elim (Sum.inr ∘ across) (Sum.inr ∘ rimEdge))
  have read (w : Bits J × Bits (Grid.Vertex n)) :
      liftDual rimEdge P w.1 (Grid.Faces.cycle (n+1) w.2) ∘ label = attached P w := by
    funext i
    rcases i with j | e | t
    · rfl
    · simp [label,liftDual,attached,value,spread_off]
    · simp [label,liftDual,attached,boundary,spread_at]
  exact ⟨∅, label, fun w _ ↦ ⟨w,read w⟩, fun w ↦ ⟨w,fun _ h ↦ h.elim,read w⟩⟩

end GroupOptimization.DeltaModularIP.Shared.SquareTest
