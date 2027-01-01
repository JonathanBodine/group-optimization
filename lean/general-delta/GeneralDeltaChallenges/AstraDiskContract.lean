import GeneralDeltaChallenges.TrackMarks
import GeneralDeltaChallenges.SwitchContract
import GeneralDeltaChallenges.GridBoundary

/-! # Contractions of gradient spaces with extra readings (D.5 and D.6) -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Relations Subdivision Tracks Function
open scoped Classical

variable {K E I H V W : Type} [Field K]
  {a z : E → V} {l r : I → W} {q : V → Option W} {D : E → ℕ}
  {c : (e : E) → Fin (D e + 1)}


def gradientReadings [Fintype V] (a z : E → V) (N : Matrix H V K) :=
  LinearMap.range ({
    toFun := fun x ↦ Sum.elim (diff K a z x) (N.mulVecLin x)
    map_add' := by intro x y; ext (i|i) <;> simp [Matrix.mulVec_add]
    map_smul' := by intro c x; ext (i|i) <;> simp
  } : (V → K) →ₗ[K] (E ⊕ H → K))

def aggregate [Fintype V] (q : V → W) (N : Matrix H V K) : Matrix H W K :=
  Matrix.of fun i w ↦ ∑ v, if q v = w then N i v else 0

/-- Any simple target graph in place of the grid. The target orientation
is inherited from the actual selected edges. -/
def ContractReadings : Prop :=
  ∀ {K E I H V W : Type} [Field K] [Fintype V] [Fintype W]
    (a z : E → V) (l r : I → W) (q : V → W) (N : Matrix H V K),
    Switch.Model a z l r q →
    (∀ i, ∑ w, aggregate q N i w = ∑ v, N i v) ∧
      ∃ f : I → E, Injective f ∧
        (∀ i, (q (a (f i)) = l i ∧ q (z (f i)) = r i) ∨
          (q (a (f i)) = r i ∧ q (z (f i)) = l i)) ∧
        let U := gradientReadings a z N
        let X := gradientReadings (q ∘ a ∘ f) (q ∘ z ∘ f) (aggregate q N)
        Grid.pinRead U (Sum.inl '' {e | q (a e) = q (z e)}) (Sum.map f id) = X ∧
          HasMinor U X

def Admissible (a z : E → V) (l r : I → W) (q : V → Option W) :=
  (∀ w, ∃ v, q v = some w) ∧
    (∀ w, BoxGrid.Tied a z (q ⁻¹' {some w})) ∧
    ∀ i, BoxGrid.Bridge a z (q ⁻¹' {some (l i)}) (q ⁻¹' {some (r i)})

def Covered (a z : E → V) (D : E → ℕ) (q : V → Option W) : Nodes V D → Prop :=
  Sum.elim (fun _ ↦ True) fun t ↦ q (a t.1) ≠ none ∧ q (z t.1) ≠ none

def assign (a z : E → V) (D : E → ℕ) (q : V → Option W)
    (c : (e : E) → Fin (D e + 1)) (x : Nodes V D) : Option W :=
  if Covered a z D q x then q (pull a z D c x) else none

def ContractPaths : Prop :=
  ∀ {E I V W : Type} (a z : E → V) (l r : I → W) (D : E → ℕ) (q : V → Option W)
    (c : (e : E) → Fin (D e + 1)), Admissible a z l r q →
    Admissible (source a D) (target z D) l r (assign a z D q c) ∧
      ((∀ v, q v ≠ none) → BoxGrid.Distinct l r →
        ∃ u, Switch.Model (source a D) (target z D) l r u ∧ ∀ x, assign a z D q c x = some (u x))

def ContractGrid : Prop := ContractReadings ∧ ContractPaths

/-- For a single switch, the argument uses only coverage of out-neighbors
and that the two families differ precisely at the chosen site. -/
def MoveOwned : Prop :=
  ∀ {E V W : Type} (a z : E → V) (D : E → ℕ) (σ : V)
    (Q : Bool → V → Option W) (g : Bool → W),
    (∀ b, Q b σ = some (g b)) → g true ≠ g false →
    (∀ v, v ≠ σ → Q true v = Q false v) →
    (∀ e, a e = σ → z e ≠ σ ∧ Q true (z e) ≠ none) →
    ∀ (v : Nodes V D) (c : (e : E) → Fin (D e + 1)),
    Sum.elim id (fun t ↦ a t.1) v = σ →
    ∃ (b b' : Bool) (d d' : (e : E) → Fin (D e + 1)) (k : W),
      k ≠ g b ∧ assign a z D (Q b) d v = some (g b) ∧ assign a z D (Q b') d' v = some k ∧
      (∀ x, x ≠ v → assign a z D (Q b) d x = assign a z D (Q b') d' x) ∧
      ∀ e, a e ≠ σ → z e ≠ σ → d e = c e ∧ d' e = c e

end GroupOptimization.GeneralDeltaIP.Astra.Disk
