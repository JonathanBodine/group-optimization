import GroupOptimization.DeltaModularIP.Shared.PrefixTest.PrefixCentral
import GroupOptimization.DeltaModularIP.Shared.SquareTest.Faces

/-! # Grounding the first spoke -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.SquareTest

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block Replication Readout PairRepair CyclicTest
open GroupOptimization.DeltaModularIP.Shared.Flag

variable {X Y Z I J K E F M N R C S T V W : Type}
    {d h k m n p r s t l b : ℕ}

def front (i : Fin (n+2)) : Bits (Rim n) := fun t ↦ if t.val < i.val then 1 else 0

def prepare (M : J → Bits (Fin (n+2))) : J ⊕ Fin (n+2) → Bits (Rim n) :=
  Sum.elim (fun j ↦ transpose front (M j)) front

end GroupOptimization.DeltaModularIP.Shared.SquareTest

end

/-! # Prefix sums on the first side of a grounded wheel -/

namespace GroupOptimization.DeltaModularIP.Shared.SquareTest

open Relations Finset
open scoped Classical

variable {n : ℕ} {J : Type}

private theorem frontStep (t : Fin (n+1)) :
    front t.succ = front t.castSucc + Pi.single (slot 0 t) 1 := by
  have pos : (slot 0 t).val = t.val := by simpa using (rimLabels.2 0 t).2.2
  funext j
  by_cases eq : j = slot 0 t
  · subst j
    simp [front, pos]
  · have ne : j.val ≠ t.val := fun e ↦ eq (Fin.ext (e.trans pos.symm))
    simp only [front, Fin.val_succ, Fin.val_castSucc, Pi.add_apply,
      Pi.single_eq_of_ne eq, add_zero]
    split_ifs <;> first | rfl | omega

theorem prefixValue :
    open Matrix Module Binary Function Cap Saturation in
    open Block Replication Readout PairRepair CyclicTest in
    open GroupOptimization.DeltaModularIP.Shared.Flag in
    ∀ {n : ℕ} (x : Bits (Grid.Vertex (n+1))) (i : Fin (n+2)),
      front i ⬝ᵥ (Grid.difference (n+1) x ∘ rimEdge) = x (i,0) + x (0,0) := by
  intro n x i
  induction i using Fin.induction with
  | zero =>
    have eq : front (0 : Fin (n+2)) = 0 := funext fun j ↦ by simp [front]
    rw [eq, zero_dotProduct, CharTwo.add_self_eq_zero]
  | succ t ih =>
    rw [frontStep, add_dotProduct, ih, single_dotProduct, one_mul,
      Function.comp_apply, (rimLabels.2 0 t).1]
    exact (by decide : ∀ a b c : ZMod 2, a + b + (a - c) = c + b) _ _ _

private theorem readTop (x : Bits (Grid.Vertex (n+1))) (m : Bits (Fin (n+2))) :
    transpose front m ⬝ᵥ (Grid.difference (n+1) x ∘ rimEdge) =
      m ⬝ᵥ (fun i ↦ x (i,0) + x (0,0)) := by
  have eq : (fun i ↦ x (i,0) + x (0,0)) =
      (fun i ↦ front i ⬝ᵥ (Grid.difference (n+1) x ∘ rimEdge)) :=
    funext fun i ↦ (prefixValue x i).symm
  rw [eq]
  simp only [dotProduct, transpose, sum_mul, mul_sum, mul_assoc]
  rw [sum_comm]

theorem ground :
    open Matrix Module Binary Function Cap Saturation in
    open Block Replication Readout PairRepair CyclicTest in
    open GroupOptimization.DeltaModularIP.Shared.Flag in
    ∀ {n : ℕ} {J : Type} (M : J → Bits (Fin (n+2))),
      extracts (wheel M) (around (prepare M)) := by
  intro n J M
  let label : (J ⊕ Fin (n+2)) ⊕ Grid.Edge (n+1) → J ⊕ Fin (n+2) ⊕ Grid.Edge (n+1) :=
    Sum.elim (Sum.elim Sum.inl (Sum.inr ∘ Sum.inl)) (Sum.inr ∘ Sum.inr)
  let norm := fun (x : Bits (Grid.Vertex (n+1))) v ↦ x v + x (0,0)
  have read (x : Bits (Grid.Vertex (n+1))) :
      wheel M (norm x) ∘ label = around (prepare M) x := by
    funext e
    rcases e with (j | t) | e
    · exact (readTop x (M j)).symm
    · exact (prefixValue x t).symm
    · change Grid.difference (n+1) (norm x) e = Grid.difference (n+1) x e
      cases e <;> simp [Grid.difference, norm]
  refine ⟨{Sum.inr (.inl 0)}, label, ?_, ?_⟩
  · intro x pin
    have hz : x (0,0) = 0 := pin _ rfl
    have eq : norm x = x := funext fun _ ↦ by simp [norm, hz]
    exact ⟨x, by simpa only [eq] using read x⟩
  · intro x
    refine ⟨norm x, ?_, read x⟩
    rintro e rfl
    exact CharTwo.add_self_eq_zero _

end GroupOptimization.DeltaModularIP.Shared.SquareTest

/-! # Recovering spoke rows from adjacent rim readings -/

namespace GroupOptimization.DeltaModularIP.Shared.SquareTest

open Finset Relations

private theorem slotZero {n : ℕ} (i : Fin (n+1)) : (slot 0 i).val = i.val := by
  simp [(rimLabels.2 0 i).2.2]

theorem recoverTop :
    open Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Block Replication Readout PairRepair CyclicTest in
    open GroupOptimization.DeltaModularIP.Shared.Flag in
    ∀ {n : ℕ} {J : Type} (M : J → Bits (Fin (n+2))),
      PrefixTest.containsAll (fun j ↦ prepare M j ∘ slot 0) ∧
      ∀ j (i : Fin n), PrefixTest.adjacent n (prepare M (.inl j) ∘ slot 0) i = M j i.succ.castSucc := by
  intro n J M
  constructor
  · intro c
    refine ⟨.inr c,?_⟩
    funext i
    simp [prepare,front,PrefixTest.initial,slotZero]
  · intro j i
    change transpose front (M j) (slot 0 i.castSucc) +
      transpose front (M j) (slot 0 i.succ) = M j i.succ.castSucc
    unfold transpose
    rw [← sum_add_distrib, sum_eq_single_of_mem i.succ.castSucc (mem_univ _)]
    · simp [front,slotZero]
    · intro a _ ne
      have eq : i.val < a.val ↔ i.val + 1 < a.val := by
        have neq : a.val ≠ i.val + 1 := fun e ↦ ne (Fin.ext e)
        omega
      simp [front,slotZero,eq,show ∀ x : ZMod 2, x + x = 0 by decide]

theorem restoreEnds :
    open Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Block Replication Readout PairRepair CyclicTest in
    open GroupOptimization.DeltaModularIP.Shared.Flag in
    ∀ {n k : ℕ} {J : Type} [Fintype J] (M : J → Bits (Fin (n+2))),
      editRows (fun j ↦ PrefixTest.adjacent n (prepare M j ∘ slot 0)) Set.univ k →
        editRows M Set.univ (k+2) := by
  intro n k J _ M edited
  let B : Set (Fin (n+2)) := {0, Fin.last (n+1)}
  let p : Fin n → Fin (n+2) := fun i ↦ i.succ.castSucc
  have inj : Function.Injective p := by
    intro i j h
    simpa [p] using h
  have sub : Bᶜ ⊆ Set.range p := by
    intro j hj
    have lo : j.val ≠ 0 := fun e ↦ hj (.inl (Fin.ext e))
    have hi : j.val ≠ n+1 := fun e ↦ hj (.inr (Fin.ext e))
    refine ⟨⟨j.val-1,by omega⟩,?_⟩
    apply Fin.ext
    simp only [p, Fin.val_castSucc, Fin.val_succ]
    omega
  have bound : B.ncard = 2 := by
    apply Set.ncard_pair
    simp [Fin.ext_iff]
  rw [← show k + B.ncard = k + 2 from congrArg (k + ·) bound]
  obtain ⟨V,rank,fit⟩ := edited
  exact PrefixTest.extra M B k (CyclicTest.pullCost M Bᶜ _ p k inj sub
    (fun j i _ ↦ (recoverTop M).2 j i) ⟨V,rank,fun j _ ↦ fit (.inl j) trivial⟩)

end GroupOptimization.DeltaModularIP.Shared.SquareTest

/-! # Adjacent differences along the first side of the square -/

namespace GroupOptimization.DeltaModularIP.Shared.SquareTest

open Function Relations PairRepair CyclicTest

private theorem firstVal {n : ℕ} (i : Fin (n+1)) : (slot 0 i).val = i.val := by
  simp [(rimLabels.2 0 i).2.2]

private theorem atFirst {n : ℕ} (x : Bits (Rim n)) (i : Fin n) :
    PrefixTest.adjacent n (x ∘ slot 0) i = derivative (4*n+3) x (slot 0 i.succ) := by
  let j : Fin (4*n+3) := ⟨i.val, by omega⟩
  have left : slot 0 i.castSucc = j.castSucc := Fin.ext (firstVal _)
  have right : slot 0 i.succ = j.succ := Fin.ext (firstVal _)
  have step : after (4*n+3) (slot 0 i.castSucc) = slot 0 i.succ := by
    rw [left,right,after,Fin.lastCases_castSucc]
  have read := (cyclicReading (4*n+3)).2.2 x (slot 0 i.castSucc)
  rw [step] at read
  exact (add_comm _ _).trans read.symm

theorem topChangesOf (pres : (
    open GroupOptimization.DeltaModularIP.Shared.PrefixTest in
    open Finset Matrix Module Binary Cap Saturation in
    open scoped Classical in
    open Block Interpolation in
    ∀ {I J : Type} [Fintype I] [Fintype J] {n k : ℕ}
      (f : J → Bits I) (p : Fin (n+1) → I), containsAll (fun j ↦ f j ∘ p) →
      laminarCost f Set.univ k →
      editRows (fun j ↦ adjacent n (f j ∘ p)) Set.univ (k + exceptions k))) :
    open Finset Matrix Module Binary Cap Saturation in
    open scoped Classical in
    open Block Replication Readout in
    open GroupOptimization.DeltaModularIP.Shared.Flag in
    ∀ {n k : ℕ} {J : Type} [Fintype J] (P : J → Bits (Rim n)),
      PrefixTest.containsAll (fun j ↦ P j ∘ slot 0) → CyclicTest.good (n := 4*n+3) P k →
        editRows (fun j ↦ PrefixTest.adjacent n (P j ∘ slot 0)) Set.univ
          (k + PrefixTest.exceptions k) := by
  intro n k J _ P all good
  rcases good with ⟨V,rank,close⟩ | lam
  · let p : Fin n → Rim n := fun i ↦ slot 0 i.succ
    have inj : Injective p := by
      intro i j eq
      have vals := congrArg Fin.val eq
      apply Fin.ext
      simpa [p,firstVal] using vals
    refine ⟨V.map (readCols p), (Submodule.finrank_map_le _ _).trans
      (rank.trans (Nat.le_add_right _ _)), ?_⟩
    intro a ha
    obtain ⟨v, hv, small⟩ := close a ha
    refine ⟨readCols p v, Submodule.mem_map_of_mem hv, ?_⟩
    unfold wt
    rw [← Set.ncard_image_of_injective _ inj]
    refine le_trans (Set.ncard_le_ncard ?_) small
    rintro _ ⟨i,hit,rfl⟩
    change PrefixTest.adjacent n (P a ∘ slot 0) i - v (p i) ≠ 0 at hit
    rw [atFirst] at hit
    exact hit
  · exact pres P (slot 0) all lam

end GroupOptimization.DeltaModularIP.Shared.SquareTest

/-! # The spoke test follows from the perimeter alternative -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.SquareTest

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block Replication Readout PairRepair CyclicTest
open GroupOptimization.DeltaModularIP.Shared.Flag

variable {X Y Z I J K E F M N R C S T V W : Type}
    {d h k m n p r s t l b : ℕ}

theorem faces :
    ∀ {J : Type} [Fintype J] {n k : ℕ} (P : J → Bits (Rim n)),
      limited (around P) k → limited (attached P) k := facesOf duality

theorem prepared :
    ∀ {n k : ℕ} {J : Type} [Fintype J] (M : J → Bits (Fin (n+2))),
      limited (wheel M) k → limited (around (prepare M)) k :=
  fun M ↦ inheritFlags _ _ (ground M) _

theorem topChanges :
    ∀ {n k : ℕ} {J : Type} [Fintype J] (P : J → Bits (Rim n)),
      PrefixTest.containsAll (fun j ↦ P j ∘ slot 0) → CyclicTest.good (n := 4*n+3) P k →
        editRows (fun j ↦ PrefixTest.adjacent n (P j ∘ slot 0)) Set.univ
          (k + PrefixTest.exceptions k) := topChangesOf PrefixTest.withPrefixes

theorem spokesOfPerimeter :
    Perimeter → Spokes := by
  intro perimeter k
  obtain ⟨b,test⟩ := perimeter k
  refine ⟨b+PrefixTest.exceptions b+2,?_⟩
  intro J _ n M low
  cases n with
  | zero =>
    refine ⟨⊥,by simp,fun j _ ↦ ⟨0,zero_mem _,?_⟩⟩
    exact le_trans (Set.ncard_le_card _) (by simp)
  | succ n =>
    have present := (recoverTop M).1
    exact restoreEnds M (topChanges (prepare M) present (test _ (prepared M low)))

end GroupOptimization.DeltaModularIP.Shared.SquareTest

end

/-! # From incompatible ordered configurations to the perimeter alternative -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.SquareTest

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block Replication Readout PairRepair CyclicTest
open GroupOptimization.DeltaModularIP.Shared.Flag

variable {X Y Z I J K E F M N R C S T V W : Type}
    {d h k m n p r s t l b : ℕ}

theorem perimeterRouteOf (rank : (
    ∀ {J : Type} [Fintype J] {n k r : ℕ} (P Q : J → Bits (Rim n)),
      limited (attached P) k → Laminar.edit P Q Set.univ r → limited (attached Q) (k+2*r))) (cost : (
    ∀ {I J K : Type} [Fintype I] [Fintype J] [Fintype K] (P Q : J → Bits I)
      (a : Bits I →ₗ[ZMod 2] Bits K) (k r : ℕ), Laminar.edit P Q Set.univ r →
      editRows (a ∘ Q) Set.univ k → editRows (a ∘ P) Set.univ (k+r))) :
    Conflict → Perimeter := by
  intro conflict k
  choose b h len rule using conflict
  obtain ⟨r,_,fit⟩ := Laminar.exclusion (fun i ↦ h (k+2*i)) (fun i ↦ len _)
  let t := ∑ i ∈ Finset.range (r+1), (b (k+2*i)+i)
  refine ⟨max t r,?_⟩
  intro J _ n P small
  by_cases ok : changesAt (n := 4*n+3) P (max t r)
  · exact Or.inl ok
  right
  have avoid : Laminar.avoids P (fun i ↦ h (k+2*i)) r := by
    intro i hi Q edit found
    have a := rule _ Q (rank P Q (faces _ small) edit) found
    have u := cost P Q (derivative (4*n+3)) _ i edit a
    have bound : b (k+2*i)+i ≤ t := by
      apply single_le_sum (f := fun i ↦ b (k+2*i)+i) (fun _ _ ↦ Nat.zero_le _)
      exact mem_range.mpr (by omega)
    obtain ⟨V,dim,near⟩ := u
    exact ok ⟨V,dim.trans (bound.trans (le_max_left _ _)),near⟩
  obtain ⟨g,lam,le⟩ := fit P avoid
  exact ⟨g,lam,le.trans (le_max_right _ _)⟩

end GroupOptimization.DeltaModularIP.Shared.SquareTest

end

/-! # The remaining simultaneous configuration test -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.SquareTest

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem editGrid :
    open Relations Block Replication Readout PairRepair CyclicTest in
    open GroupOptimization.DeltaModularIP.Shared.Flag in
    ∀ {J : Type} [Fintype J] {n k r : ℕ} (P Q : J → Bits (Rim n)),
      limited (attached P) k → Laminar.edit P Q Set.univ r → limited (attached Q) (k+2*r) := editGridOf editFlags

theorem perimeterRoute :
    open Relations Block Replication Readout PairRepair CyclicTest in
    open GroupOptimization.DeltaModularIP.Shared.Flag in
    Conflict → Perimeter := perimeterRouteOf editGrid editCost

end GroupOptimization.DeltaModularIP.Shared.SquareTest

end
