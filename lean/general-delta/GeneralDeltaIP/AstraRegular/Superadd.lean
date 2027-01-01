import GeneralDeltaChallenges.AstraRegularLink
import GeneralDeltaIP.Packing.Results

/-! # Superadditivity by lifting parameters in a common kernel -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Regular

open Matrix Function Binary Relations Triangular Module
open scoped Classical

variable {E : Type} [Fintype E] {r s : ℕ} {A : Matrix (Fin r) E ℤ}
  {B : Matrix (Fin s) E ℤ} {U : Space E}

namespace Cross

variable {k m : ℕ} {X : Fin k → Bits E} {T : Fin k → Bits (Fin r)}
  {Y : Fin m → Bits E} {W : Fin m → Bits (Fin r)}

def table (A : Matrix (Fin r) E ℤ) (X : Fin k → Bits E) (T : Fin k → Bits (Fin r)) :=
  Matrix.of fun i j ↦ pairing A (X i) (T j)

theorem nonsingular (l : FullList A X T) : (table A X T).det ≠ 0 := by
  rw [Matrix.det_of_isLowerTriangular]
  · exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ l.diagonal i
  exact fun i j h ↦ l.upper i j h

theorem solve (l : FullList A X T) (v : Bits (Fin r)) :
    ∃ u : Bits (Fin k), ∀ i, pairing A (X i) (u ᵥ* Matrix.of T) = pairing A (X i) v := by
  obtain ⟨u,h⟩ := (linearIndependent_rows_of_det_ne_zero (nonsingular l)).mulVec_surjective
    (fun i ↦ pairing A (X i) v)
  refine ⟨u,fun i ↦ ?_⟩
  rw [pairing,← dotProduct_mulVec,dotProduct_comm]
  exact congrFun h i

theorem append (l : FullList A X T) (h : FullList A Y W)
    (ap : ∀ i j, Apart (X i) (cocycle A (W j)))
    (zero : ∀ i j, pairing A (X i) (W j) = 0)
    (other : ∀ i j, Apart (Y i) (cocycle A (T j))) : k+m ≤ fullLength A := by
  have cross : ∀ i j, Apart (Fin.append X Y i) (cocycle A (Fin.append T W j)) := by
    intro i j
    cases i using Fin.addCases <;> cases j using Fin.addCases <;>
      simp only [Fin.append_left,Fin.append_right]
    · apply l.cross
    · apply ap
    · apply other
    apply h.cross
  have list : FullList A (Fin.append X Y) (Fin.append T W) := by
    refine ⟨⟨?_,fun i j _ ↦ cross i j,?_,?_⟩,cross⟩
    · intro i
      cases i using Fin.addCases <;> simp only [Fin.append_left,Fin.append_right]
      · apply l.cycle
      apply h.cycle
    · intro i
      cases i using Fin.addCases <;> simp only [Fin.append_left,Fin.append_right]
      · apply l.diagonal
      apply h.diagonal
    intro i j
    cases i using Fin.addCases <;> cases j using Fin.addCases <;>
      simp only [Fin.append_left,Fin.append_right,Fin.lt_def,Fin.val_castAdd,Fin.val_natAdd]
    · exact fun lt ↦ l.upper _ _ lt
    · exact fun _ ↦ zero _ _
    · omega
    exact fun lt ↦ h.upper _ _ (by omega)
  exact list.le_fullLength

section Multiple

variable {ι κ : Type} [Fintype ι] [Fintype κ] {r k : ℕ}
  {A : Matrix (Fin r) ι ℤ} {U : Submodule (ZMod 2) (ι → ZMod 2)}
  {V : Submodule (ZMod 2) (κ → ZMod 2)} {C D : Set ι} {f : κ → ι}
  {x : ι → ZMod 2} {t : Fin r → ZMod 2} {m : ℕ} {q : Fin m → Fin r → ZMod 2} {H : Matrix ι κ ℤ}

def Killed (A : Matrix (Fin r) ι ℤ) (C : Set ι) (f : κ → ι)
    (V : Submodule (ZMod 2) (κ → ZMod 2)) (q : Fin m → Fin r → ZMod 2) : Prop :=
  ∀ y ∈ V, ∃ t, Pinned A C t ∧ cocycle A t ∘ f = y ∧ ∀ j, t ⬝ᵥ q j = 0

theorem chooseRows (h : CycleMap A C f V H)
    (hv : Killed A C f V q) :
    ∃ (s : ℕ) (P : Matrix (Fin s) (Fin r) ℤ), Lifts (P * A * H) V ∧
      ∀ t : Fin s → ZMod 2, Pinned A C (t ᵥ* P.map (Int.castRingHom (ZMod 2))) ∧
        ∀ j, (t ᵥ* P.map (Int.castRingHom (ZMod 2))) ⬝ᵥ q j = 0 := by
  obtain ⟨s, B, hB⟩ := exists_lift V
  let M := B.map (Int.castRingHom (ZMod 2))
  have hm (i : Fin s) : M.row i ∈ V := by
    rw [← hB.2]
    exact Submodule.subset_span ⟨i, rfl⟩
  choose p hp he hq using fun i => hv _ (hm i)
  let P := Matrix.of fun i => digits (p i)
  have hP : P.map (Int.castRingHom (ZMod 2)) = Matrix.of p := by
    ext i j
    exact cast_digits _ _
  have hM : (P * A * H).map (Int.castRingHom (ZMod 2)) = M := by
    rw [Matrix.map_mul, Matrix.map_mul, hP]
    ext i j
    exact congrFun ((h.read _ (hp i)).trans (he i)) j
  refine ⟨s, P, ?_, ?_⟩
  · rw [Lifts, Binary.rowSpace, hM]
    exact hB
  · intro t
    rw [hP]
    constructor
    · intro e hC
      rw [cocycle, vecMul_vecMul]
      have hz : ((Matrix.of p) * A.map (Int.castRingHom (ZMod 2))).col e = 0 :=
        funext fun i => hp i _ hC
      exact (congrArg (dotProduct t) hz).trans (dotProduct_zero _)
    · intro j
      have hz : Matrix.of p *ᵥ q j = 0 := funext fun i ↦ hq i j
      rw [← dotProduct_mulVec, hz, dotProduct_zero]

theorem liftFull (h : Restriction A C f V) (hCD : C ⊆ D)
    (hv : Killed A D f V q) :
    ∃ (k : ℕ) (X : Fin k → ι → ZMod 2) (T : Fin k → Fin r → ZMod 2),
      sigma V ≤ k ∧ FullList A X T ∧
      (∀ i e, e ∉ C → e ∉ Set.range f → X i e = 0) ∧
      (∀ i, Pinned A D (T i) ∧ ∀ j, T i ⬝ᵥ q j = 0) := by
  obtain ⟨H, hH⟩ := h.exists_cycleMap
  have hD : CycleMap A D f V H :=
    ⟨fun e he => hH.support e (fun hc => he (hCD hc)),
      fun u hu => hH.read u (fun e he => hu e (hCD he)), hH.cycle⟩
  obtain ⟨s, P, hl, hp⟩ := chooseRows hD hv
  obtain ⟨x, t, hlist⟩ := exists_longest_full (P * A * H)
  let X := fun i => H.map (Int.castRingHom (ZMod 2)) *ᵥ x i
  let T := fun i => t i ᵥ* P.map (Int.castRingHom (ZMod 2))
  have hx (i) : x i ∈ dual V := by rw [← hl.2]; exact hlist.cycle i
  have ht (i j) :
      Apart (X i) (cocycle A (T j)) ∧ pairing A (X i) (T j) = pairing (P * A * H) (x i) (t j) :=
    hD.transfer hl (hx i) (hp (t j)).1 (hlist.cross i j)
  refine ⟨_, X, T, hl.sigma_le, ⟨?_, fun i j => (ht i j).1⟩, ?_, fun i => hp (t i)⟩
  · refine ⟨fun i => hH.cycle _ (hx i), fun i j _ => (ht i j).1, ?_, ?_⟩
    · intro i
      rw [(ht i i).2]
      exact hlist.diagonal i
    · intro i j hij
      rw [(ht i j).2]
      exact hlist.upper i j hij
  · intro i e he hn
    apply Finset.sum_eq_zero
    intro j _
    simp [hH.support e he j (fun hj => hn ⟨j, hj⟩)]

end Multiple

/-- Lift a longest rectangle on the left first. On the right, correct
the parameters by left parameters before choosing the second lift.
This absorbs all off-diagonal terms simultaneously. -/
theorem superadd {I : Type} [Fintype I] (U : Space E) (V : Space I) :
    sigma U + sigma V ≤ sigma (directSum U V) := by
  obtain ⟨r,A,h,eq⟩ := exists_optimal_full (directSum U V)
  obtain ⟨k,X,T,le,l,off,pin⟩ := (h.restriction_inl (Set.empty_subset _)).lift_full_list
    (Set.empty_subset _) (h.restriction_inl (Set.Subset.refl _)).vanishing_zero
  let C : Set (E ⊕ I) := {e | ∃ i, X i e ≠ 0}
  let q := fun i j ↦ (halfCycle A (X i) j : ZMod 2)
  have left (i) (j : I) : X i (.inr j) = 0 := off _ _ (by simp) (by simp)
  have kill : Killed A C Sum.inr V q := by
    intro y hy
    obtain ⟨v,hv,ev⟩ := (h.restriction_inr (Set.Subset.refl _) _).mp hy
    obtain ⟨u,solveU⟩ := solve l v
    let w := u ᵥ* Matrix.of T
    have zero (e) (he : ∀ i, cocycle A (T i) e = 0) : cocycle A w e = 0 := by
      rw [cocycle,show w = _ from rfl,vecMul_vecMul]
      have col : ((Matrix.of T) * A.map (Int.castRingHom (ZMod 2))).col e = 0 := funext he
      exact (congrArg (dotProduct u) col).trans (dotProduct_zero _)
    have sub : cocycle A (v-w) = cocycle A v - cocycle A w := sub_vecMul _ _ _
    refine ⟨v-w,?_,?_,?_⟩
    · rintro (e|e) ⟨i,hi⟩
      · rw [sub,Pi.sub_apply,hv _ ⟨_,rfl⟩,zero _ (fun j ↦ l.cross i j _ hi),sub_zero]
      exact (hi (left i e)).elim
    · funext e
      rw [sub,Function.comp_apply,Pi.sub_apply,zero _ (fun i ↦ (pin i).1 _ ⟨_,rfl⟩),sub_zero]
      exact congrFun ev e
    intro j
    rw [sub_dotProduct,sub_eq_zero]
    exact (solveU j).symm
  obtain ⟨m,Y,W,ge,d,away,pinned⟩ := liftFull (h.restriction_inr (Set.empty_subset _))
    (Set.empty_subset _) kill
  rw [← eq]
  apply (Nat.add_le_add le ge).trans
  refine append l d (fun i j e he ↦ (pinned j).1 e ⟨i,he⟩)
    (fun i j ↦ (pinned j).2 i) ?_
  rintro i j (e|e) he
  · exact (he (away i _ (by simp) (by simp))).elim
  exact (pin j).1 _ ⟨e,rfl⟩

end Cross
end GroupOptimization.GeneralDeltaIP.Astra.Regular
