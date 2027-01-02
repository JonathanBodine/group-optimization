import GroupOptimization.DeltaModularIP.Shared.CyclicTest.CyclicOrder
import GroupOptimization.DeltaModularIP.Shared.Readout.Outer

/-! # Perimeter and spoke tests on a square grid -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.SquareTest

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block Replication Readout PairRepair CyclicTest
open GroupOptimization.DeltaModularIP.Shared.Flag

variable {X Y Z I J K E F M N R C S T V W : Type}
    {d h k m n p r s t l b : ℕ}

abbrev Rim (n : ℕ) := Fin (4*(n+1))

def slot (a : Fin 4) (t : Fin (n+1)) : Rim n := finProdFinEquiv (a,t)

def edge (a : Fin 4) (t : Fin (n+1)) : Grid.Edge (n+1) :=
  ![Sum.inl (t,0), Sum.inr (Fin.last _,t),
    Sum.inl (t.rev,Fin.last _), Sum.inr (0,t.rev)] a

def cell (a : Fin 4) (t : Fin (n+1)) : Grid.Vertex n :=
  ![(t,0), (Fin.last _,t), (t.rev,Fin.last _), (0,t.rev)] a

def rimEdge (i : Rim n) : Grid.Edge (n+1) :=
  uncurry edge (finProdFinEquiv.symm i)

def rimCell (i : Rim n) : Grid.Vertex n :=
  uncurry cell (finProdFinEquiv.symm i)

def around (P : J → Bits (Rim n)) (x : Bits (Grid.Vertex (n+1))) :
    Bits (J ⊕ Grid.Edge (n+1)) :=
  let g := Grid.difference (n+1) x
  Sum.elim (fun j ↦ P j ⬝ᵥ (g ∘ rimEdge)) g

def wheel (M : J → Bits (Fin (n+1))) (x : Bits (Grid.Vertex n)) :
    Bits (J ⊕ Fin (n+1) ⊕ Grid.Edge n) :=
  let y := fun i ↦ x (i,0)
  Sum.elim (fun j ↦ M j ⬝ᵥ y) (Sum.elim y (Grid.difference n x))

def Perimeter : Prop :=
  ∀ k : ℕ, ∃ b : ℕ, ∀ {J : Type} [Fintype J] {n : ℕ} (P : J → Bits (Rim n)),
    limited (around P) k → CyclicTest.good (n := 4*n+3) P b

def Spokes : Prop :=
  ∀ k : ℕ, ∃ b : ℕ, ∀ {J : Type} [Fintype J] {n : ℕ} (M : J → Bits (Fin (n+1))),
    limited (wheel M) k → editRows M Set.univ b

end GroupOptimization.DeltaModularIP.Shared.SquareTest

end

/-! # Face potentials with boundary attachments -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.SquareTest

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block Replication Readout PairRepair CyclicTest
open GroupOptimization.DeltaModularIP.Shared.Flag

variable {X Y Z I J K E F M N R C S T V W : Type}
    {d h k m n p r s t l b : ℕ}

def transpose [Fintype J] (P : J → Bits I) (a : Bits J) : Bits I :=
  fun i ↦ ∑ j, a j * P j i

def spread [Fintype I] (l : I → E) (b : Bits I) : Bits E :=
  fun e ↦ ∑ i, if l i = e then b i else 0

def liftRows [Fintype I] (l : I → E) (P : J → Bits I) (x : Bits E) : Bits (J ⊕ E) :=
  Sum.elim (fun j ↦ P j ⬝ᵥ (x ∘ l)) x

def liftDual [Fintype I] [Fintype J] (l : I → E) (P : J → Bits I)
    (a : Bits J) (y : Bits E) : Bits (J ⊕ E) :=
  Sum.elim a (y + spread l (transpose P a))

abbrev DualLabels (n : ℕ) (J : Type) := J ⊕ Grid.Edge n ⊕ Rim n

def attached [Fintype J] (P : J → Bits (Rim n)) (w : Bits J × Bits (Grid.Vertex n)) :
    Bits (DualLabels n J) :=
  Sum.elim w.1 (Sum.elim (Grid.difference n w.2)
    (fun i ↦ w.2 (rimCell i) + transpose P w.1 i))

end GroupOptimization.DeltaModularIP.Shared.SquareTest

end

/-! # Rank edits and the perimeter alternative -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.SquareTest

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block Replication Readout PairRepair CyclicTest
open GroupOptimization.DeltaModularIP.Shared.Flag

variable {X Y Z I J K E F M N R C S T V W : Type}
    {d h k m n p r s t l b : ℕ}

def variation (f g : X → Bits E) (r : ℕ) :=
  ∃ W : Space E, finrank (ZMod 2) W ≤ r ∧ ∀ x, f x - g x ∈ W

def Conflict : Prop :=
  ∀ k : ℕ, ∃ b h : ℕ, 2 ≤ h ∧ ∀ {J : Type} [Fintype J] {n : ℕ} (P : J → Bits (Rim n)),
    limited (attached P) k → Laminar.forbidden P h → changesAt (n := 4*n+3) P b

end GroupOptimization.DeltaModularIP.Shared.SquareTest

end

/-! # Dual presentations for lifted boundary readings -/

namespace GroupOptimization.DeltaModularIP.Shared.SquareTest

open Binary Relations Readout Finset
open scoped Classical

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

theorem duality :
    open Matrix Module Function Cap Saturation in
    open Block Replication PairRepair CyclicTest in
    open GroupOptimization.DeltaModularIP.Shared.Flag in
    ∀ {E I J X Y : Type} [Fintype E] [Fintype I] [Fintype J] (l : I → E)
      (P : J → Bits I) (f : X → Bits E) (g : Y → Bits E) (U : Space E),
      presents U f → presents (dual U) g → ∀ k, limited (liftRows l P ∘ f) k →
      limited (fun z : Bits J × Y ↦ liftDual l P z.1 (g z.2)) k := by
  rintro E I J X Y _ _ _ l P f g U hf hg k ⟨V, hv, bound⟩
  refine ⟨dual V, ?_, by rwa [Flag.dual_eq]⟩
  intro z
  constructor
  · intro hz
    have mem : z ∘ Sum.inr + spread l (transpose P (z ∘ Sum.inl)) ∈ dual U := by
      apply mem_dual.mpr
      intro x hx
      obtain ⟨a, rfl⟩ := (hf x).mp hx
      rw [← liftDot]
      exact hz _ ((hv _).mpr ⟨a, rfl⟩)
    obtain ⟨y, hy⟩ := (hg _).mp mem
    refine ⟨(z ∘ Sum.inl, y), ?_⟩
    funext e
    cases e with
    | inl j => rfl
    | inr i =>
      simp [liftDual, hy, add_assoc, CharTwo.add_self_eq_zero]
  · rintro ⟨⟨a,y⟩,rfl⟩ x hx
    obtain ⟨b,rfl⟩ := (hv x).mp hx
    change liftRows l P (f b) ⬝ᵥ liftDual l P a (g y) = 0
    rw [liftDot]
    change f b ⬝ᵥ (g y + spread l (transpose P a) + spread l (transpose P a)) = 0
    have cancel (v : Bits E) : v + v = 0 := funext fun _ ↦ CharTwo.add_self_eq_zero _
    rw [add_assoc, cancel, add_zero]
    exact (hg (g y)).mpr ⟨y, rfl⟩ _ ((hf _).mpr ⟨b,rfl⟩)

end GroupOptimization.DeltaModularIP.Shared.SquareTest

/-! # Lifting row errors to the perimeter coordinates -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.SquareTest

open Relations PairRepair Readout Finset

variable {I J : Type} [Fintype J] {n : ℕ}

theorem transpose_mem_rows (P : J → Bits I) (a : Bits J) :
    transpose P a ∈ rows P Set.univ := by
  have eq : transpose P a = ∑ j, a j • P j := by
    funext i
    simp [transpose, Finset.sum_apply]
  rw [eq]
  exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _
    (Submodule.subset_span ⟨j, Set.mem_univ _, rfl⟩)

def attachedMap (P : J → Bits (Rim n)) :
    (Bits J × Bits (Grid.Vertex n)) →ₗ[ZMod 2] Bits (DualLabels n J) where
  toFun := attached P
  map_add' x y := by
    funext e
    rcases e with j | e | i
    · rfl
    · simp [attached]
    · simp only [attached, Prod.fst_add, Prod.snd_add, Sum.elim_inr, Pi.add_apply, transpose,
        add_mul, sum_add_distrib]
      ac_rfl
  map_smul' c x := by
    funext e
    rcases e with j | e | i
    · rfl
    · simp [attached]
    · simp [attached, transpose, mul_add, mul_sum, mul_assoc]

theorem attachedPresents (P : J → Bits (Rim n)) :
    presents (LinearMap.range (attachedMap P)) (attached P) :=
  fun _ ↦ Iff.rfl

private def onRim (n : ℕ) (J : Type) : Bits (Rim n) →ₗ[ZMod 2] Bits (DualLabels n J) where
  toFun x := Sum.elim 0 (Sum.elim 0 x)
  map_add' x y := by
    funext e
    rcases e with j | e | i <;> simp
  map_smul' c x := by
    funext e
    rcases e with j | e | i <;> simp

theorem editGridOf (edit : (
    open Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Block Replication CyclicTest in
    open GroupOptimization.DeltaModularIP.Shared.Flag in
    ∀ {X E : Type} [Fintype E] (f g : X → Bits E) (k r : ℕ),
      limited f k → (∃ U : Space E, presents U g) → variation f g r →
      limited g (k+2*r))) :
    open Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Block Replication CyclicTest in
    open GroupOptimization.DeltaModularIP.Shared.Flag in
    ∀ {J : Type} [Fintype J] {n k r : ℕ} (P Q : J → Bits (Rim n)),
      limited (attached P) k → Laminar.edit P Q Set.univ r → limited (attached Q) (k+2*r) := by
  intro J _ n k r P Q limited low
  apply edit _ _ k r limited ⟨_,attachedPresents Q⟩
  refine ⟨(rows (P-Q) Set.univ).map (onRim n J), (Submodule.finrank_map_le _ _).trans low, ?_⟩
  intro w
  refine ⟨_, transpose_mem_rows (P-Q) w.1, ?_⟩
  funext e
  rcases e with j | e | i
  · simp [attached, onRim]
  · simp [attached, onRim]
  · simp [attached, onRim, transpose, mul_sub, sum_sub_distrib]

end GroupOptimization.DeltaModularIP.Shared.SquareTest

end

/-! # Transferring flag and row bounds through rank edits -/

namespace GroupOptimization.DeltaModularIP.Shared.SquareTest

open Binary Relations PairRepair Module

theorem editFlags :
    open Finset Matrix Function Cap Saturation in
    open scoped Classical in
    open Block Replication Readout CyclicTest in
    open GroupOptimization.DeltaModularIP.Shared.Flag in
    ∀ {X E : Type} [Fintype E] (f g : X → Bits E) (k r : ℕ),
      limited f k → (∃ U : Space E, presents U g) → variation f g r →
      limited g (k+2*r) := by
  rintro X E _ f g k r ⟨U,hf,small⟩ ⟨V,hg⟩ ⟨W,rank,diff⟩
  have left : U ≤ V ⊔ W := by
    intro y hy
    obtain ⟨x,rfl⟩ := (hf y).mp hy
    exact Submodule.mem_sup.mpr ⟨_, (hg _).mpr ⟨x,rfl⟩, _, diff x, by abel⟩
  have right : V ≤ U ⊔ W := by
    intro y hy
    obtain ⟨x,rfl⟩ := (hg y).mp hy
    exact Submodule.mem_sup.mpr ⟨_, (hf _).mpr ⟨x,rfl⟩, _, W.neg_mem (diff x), by abel⟩
  refine ⟨V,hg,(Flag.lipschitz V U).trans (Nat.add_le_add small ?_)⟩
  have bound (A B : Space E) (le : A ≤ B ⊔ W) : deficit A B ≤ r := by
    rw [deficit, inf_comm]
    have := sup_cost le
    omega
  rw [two_mul]
  exact Nat.add_le_add (bound V U right) (bound U V left)

theorem editCost :
    open Finset Matrix Function Cap Saturation in
    open scoped Classical in
    open Block Replication Readout CyclicTest in
    open GroupOptimization.DeltaModularIP.Shared.Flag in
    ∀ {I J K : Type} [Fintype I] [Fintype J] [Fintype K] (P Q : J → Bits I)
      (a : Bits I →ₗ[ZMod 2] Bits K) (k r : ℕ), Laminar.edit P Q Set.univ r →
      editRows (a ∘ Q) Set.univ k → editRows (a ∘ P) Set.univ (k+r) := by
  rintro I J K _ _ _ P Q a k r diff ⟨V,rank,small⟩
  let W := (rows (P-Q) Set.univ).map a
  have dim : finrank (ZMod 2) W ≤ r := (Submodule.finrank_map_le _ _).trans diff
  refine ⟨V ⊔ W, ?_, ?_⟩
  · have := Submodule.finrank_sup_add_finrank_inf_eq V W
    omega
  intro j hj
  obtain ⟨e,mem,wt⟩ := small j hj
  have err : a (P j - Q j) ∈ W :=
    ⟨(P-Q) j, Submodule.subset_span ⟨j,hj,rfl⟩, rfl⟩
  refine ⟨e + a (P j - Q j), Submodule.mem_sup.mpr ⟨_,mem,_,err,rfl⟩, ?_⟩
  rw [Function.comp_apply, map_sub, show a (P j) - (e + (a (P j) - a (Q j))) =
    a (Q j) - e by abel]
  exact wt

end GroupOptimization.DeltaModularIP.Shared.SquareTest
