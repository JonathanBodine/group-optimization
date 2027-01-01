import GeneralDeltaChallenges.AstraDiskTables
import GeneralDeltaIP.SquareTestFaces.Results

/-! # 9.6. Exact dual row space and bijection of the labels

The earlier flag argument used the face labels only in the forward
direction. Here the private dot and incidence calculations are reused to
prove both directions, including exhaustion of the physical edges.
-/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Binary Relations SquareTest Finset Function
open scoped Classical

section
variable {E I J : Type} [Fintype E] [Fintype I] [Fintype J]
private theorem spreadDot (l : I → E) (x : Bits E) (b : Bits I) :
    x ⬝ᵥ spread l b = b ⬝ᵥ (x ∘ l) := by
  simp only [dotProduct, spread, mul_sum, mul_ite, mul_zero]
  rw [sum_comm]
  simp [mul_comm]

private theorem liftDot (l : I → E) (P : J → Bits I) (x : Bits E) (z : Bits (J ⊕ E)) :
    liftRows l P x ⬝ᵥ z =
      x ⬝ᵥ (z ∘ Sum.inr + spread l (transpose P (z ∘ Sum.inl))) := by
  rw [dotProduct_add, spreadDot, add_comm]
  unfold dotProduct
  rw [Fintype.sum_sum_type]
  congr 1
  simp only [liftRows, Sum.elim_inl, transpose, Function.comp_apply, dotProduct, sum_mul]
  conv => rhs; rw [sum_comm]
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ac_rfl


end
variable {n : ℕ}
private theorem side (i : Rim n) : ∃ a t, i = slot a t := by
  obtain ⟨⟨a,t⟩, rfl⟩ := finProdFinEquiv.surjective i
  exact ⟨a,t,rfl⟩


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


private theorem bijective {J : Type} : Bijective (label (n := n) (J := J)) := by
  have eq : (crossing (n := n)) = across := by
    funext e
    rcases e with ⟨i,j⟩|⟨i,j⟩ <;> rfl
  have inj : Injective (Sum.elim (across (n := n)) rimEdge) := by
    rintro (i|i) (j|j) h
    · exact congrArg _ (across_inj h)
    · exact (outside j i h.symm).elim
    · exact (outside i j h).elim
    exact congrArg _ (rimLabels.1 h)
  have bij := (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨inj,by
      simp only [Grid.Edge, Rim,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
      ring⟩
  have h : label (n := n) (J := J) = Sum.map id (Sum.elim across rimEdge) := by
    funext i
    rcases i with j|e|k <;> simp [label,eq]
  rw [h]
  exact (Equiv.sumCongr (Equiv.refl J) (Equiv.ofBijective _ bij)).bijective

theorem dualGrid : DualGrid := by
  intro J _ n P V hv
  refine ⟨bijective, ?_⟩
  let l := label (n := n) (J := J)
  have read (w : Bits J × Bits (Grid.Vertex n)) :
      liftDual rimEdge P w.1 (Grid.Faces.cycle (n+1) w.2) ∘ l = attached P w := by
    funext i
    have eq : (crossing (n := n)) = across := by
      funext e
      rcases e with ⟨i,j⟩|⟨i,j⟩ <;> rfl
    rcases i with j | e | t
    · rfl
    · simp [l,label,eq,liftDual,attached,value,spread_off]
    · simp [l,label,liftDual,attached,boundary,spread_at]
  have hg : Readout.presents (dual (Grid.gradient (n+1))) (Grid.Faces.cycle (n+1)) := by
    rw [← Grid.Faces.basis n]
    exact fun _ ↦ Iff.rfl
  intro z
  constructor
  · intro hz
    have mem : z ∘ Sum.inr + spread rimEdge (SquareTest.transpose P (z ∘ Sum.inl)) ∈
        dual (Grid.gradient (n+1)) := by
      apply mem_dual.mpr
      intro x hx
      obtain ⟨a, rfl⟩ := hx
      rw [← liftDot]
      exact hz _ ((hv _).mpr ⟨a, rfl⟩)
    obtain ⟨y, hy⟩ := (hg _).mp mem
    refine ⟨(z ∘ Sum.inl, y), ?_⟩
    rw [← read]
    apply congrArg (fun x ↦ x ∘ l)
    funext e
    cases e with
    | inl j => rfl
    | inr i =>
      simp [liftDual, hy, add_assoc, CharTwo.add_self_eq_zero]
  · rintro ⟨⟨a,y⟩,e⟩
    have same : liftDual rimEdge P a (Grid.Faces.cycle (n+1) y) = z :=
      (bijective (n := n) (J := J)).2.injective_comp_right ((read (a,y)).trans e)
    rw [← same]
    intro x hx
    obtain ⟨b,rfl⟩ := (hv x).mp hx
    change liftRows rimEdge P (Grid.difference (n+1) b) ⬝ᵥ
      liftDual rimEdge P a (Grid.Faces.cycle (n+1) y) = 0
    rw [liftDot]
    have cancel (v : Bits (Grid.Edge (n+1))) : v + v = 0 :=
      funext fun _ ↦ CharTwo.add_self_eq_zero _
    simp only [liftDual, Sum.elim_comp_inl, Sum.elim_comp_inr, add_assoc,cancel,add_zero]
    exact (hg _).mpr ⟨y, rfl⟩ _ ⟨b,rfl⟩

end GroupOptimization.GeneralDeltaIP.Astra.Disk
