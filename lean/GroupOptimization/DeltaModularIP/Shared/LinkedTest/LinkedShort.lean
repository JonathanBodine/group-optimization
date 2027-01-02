import GroupOptimization.DeltaModularIP.Shared.Exterior.Commute
import GroupOptimization.DeltaModularIP.Shared.SquareTest.Edit

/-! # Testing a free exterior against an actual graph -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.LinkedTest

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair CyclicTest Exterior SquareTest Readout Interpolation

variable {I J K X Y E M F R C S T W V : Type}
    {d h k m n p r s t l b : ℕ}

def attachedTo (T : Relations.Rel E M) (r : X → Bits M) (g : X → Bits I)
    (z : {z : Bits E × X // Sum.elim z.1 (r z.2) ∈ T}) : Bits (E ⊕ I) :=
  Sum.elim z.val.1 (g z.val.2)

def test [Fintype M] (f : J → Bits M) (r : X → Bits M) (g : X → Bits I)
    (x : X) : Bits (J ⊕ I) := Sum.elim (fun j ↦ f j ⬝ᵥ r x) (g x)

def limit [Fintype E] [Fintype I] (T : Relations.Rel E M) (r : X → Bits M) (g : X → Bits I)
    (k : ℕ) := limited (attachedTo T r g) k

end GroupOptimization.DeltaModularIP.Shared.LinkedTest

end

/-! # A spoked grid with an arbitrary subset of contact vertices -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.LinkedTest

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair CyclicTest Exterior SquareTest Readout Interpolation

variable {I J K X Y E M F R C S T W V : Type}
    {d h k m n p r s t l b : ℕ}

def zeroAtApex (x : Bits (Fin (n+1))) : Bits (Option (Fin (n+1))) :=
  fun a ↦ a.elim 0 x

def axle (j : M → Option (Fin (n+1))) (x : Bits (Grid.Vertex n)) : Bits M :=
  zeroAtApex (fun a ↦ x (a,0)) ∘ j

def spokeGrid (x : Bits (Grid.Vertex n)) : Bits (Fin (n+1) ⊕ Grid.Edge n) :=
  Sum.elim (fun a ↦ x (a,0)) (Grid.difference n x)

def pad [Fintype M] (j : M → Option (Fin (n+1))) (f : J → Bits M) (i : J) :=
  push j (f i) ∘ some

end GroupOptimization.DeltaModularIP.Shared.LinkedTest

end

/-! # The ordered boundary of the test grid -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.LinkedTest

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair CyclicTest Exterior SquareTest Readout Interpolation

variable {I J K X Y E M F R C S T W V : Type}
    {d h k m n p r s t l b : ℕ}

def start (a : Fin 4) (t : Fin (n+1)) : Grid.Vertex (n+1) :=
  ![(t.castSucc,0),(Fin.last _,t.castSucc),(t.rev.succ,Fin.last _),(0,t.rev.succ)] a

def boundary (i : Rim n) := uncurry start (finProdFinEquiv.symm i)

def edges (x : Bits (Grid.Vertex (n+1))) := x ∘ boundary

def square [Fintype E] (T : Relations.Rel E (Fin (n+1))) (m k : ℕ) :=
  ∀ u : Rim m ↪o Fin (n+1), ∃ p, groups u p ∧
    limit (restrictTo p T) edges (Grid.difference (m+1)) k

end GroupOptimization.DeltaModularIP.Shared.LinkedTest

end

/-! # Clearing the output of a short boundary -/

namespace GroupOptimization.DeltaModularIP.Shared.LinkedTest

open Relations PairRepair Binary Module

theorem short :
    open Finset Matrix Function Cap Saturation in
    open scoped Classical in
    open Block CyclicTest Exterior SquareTest Readout Interpolation in
    ∀ {E M : Type} [Fintype E] [Fintype M] (T : Relations.Rel E M),
      repair (dual T) (Fintype.card M) := by
  intro E M _ _ T
  let R := dual T ⊓ LinearMap.ker (marks E M)
  have zero (x) (hx : x ∈ R) : marks E M x = 0 := LinearMap.mem_ker.mp hx.2
  refine ⟨R,?_,?_,?_⟩
  · intro x hx
    exact Finset.sum_eq_zero fun i _ ↦ congrFun (zero x hx) i
  · intro D
    rintro _ ⟨x,hx,rfl⟩
    rw [zero x (cut_le _ _ hx)]
    exact Submodule.zero_mem _
  · rw [distance_comm,distance_of_le (show R ≤ dual T from inf_le_left)]
    have rk := finrank_map_add_finrank_inf_ker (dual T) (marks E M)
    have bound := ((dual T).map (marks E M)).finrank_le
    rw [finrank_pi] at bound
    unfold R
    omega

end GroupOptimization.DeltaModularIP.Shared.LinkedTest
