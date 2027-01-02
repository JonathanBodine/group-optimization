module

public import Challenges.DeltaModularIP.Approximation
public import Challenges.DeltaModularIP.BinaryStructure
public import Challenges.DeltaModularIP.Shared.Ports
public import Challenges.DeltaModularIP.Shared.SumTrees

/-!
# Trees, signing and signed lifts (Appendix E)

In E.1 the coordinates of a side are a disjoint sum, with the physical elements on
the left and the ports on the right. Both copies of the separator have the same labels.
In E.3 the forest edges are oriented from child to parent.
-/

@[expose] public section

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Matrix Module GroupSFM.Machine ApproxApp
open scoped Classical

/-- General duality step of (E.1). A full kernel projection and the prescribed
kernel section give the allowed row readings and a zero row section. -/
theorem sideProperties {X S : Type} [Fintype X] [Fintype S] (_hS : Separator S)
    (V : BinarySpace (X ⊕ S)) (hproj : portReadings (dual V) = ⊤)
    (hsect : ∀ z, Sum.elim (0 : X → ZMod 2) z ∈ dual V ↔ z ∈ dual (allowed S)) :
    SideProperties V := by
  sorry

/-- Equation (E.1) in the proof of Lemma 10.5. Let `M` be the binary cycle space represented by `T`.
On either side `s` of edge `j`, dualizing Corollary 6.5(2) gives exactly the allowed readings on
the separator, and every row-space word zero on the real elements is zero on the separator. -/
theorem sidePropertiesOfSumTree {E : Type} [Fintype E] {b l : ℕ}
    (T : SumTree E b l) (M : BinarySpace E) (represents : T.Represents M)
    (copies : T.ValidCopies) (j : Fin l) (s : Bool) :
    SideProperties (T.sideRows j s) := by
  sorry

/-- General form of Claim E.A. If the kernels join and both row spaces satisfy
(E.1), the row spaces join and the connectivity equals the allowed dimension. -/
theorem joiningRowSpaces {X Y S : Type} [Fintype X] [Fintype Y] [Fintype S]
    (hS : Separator S) (V : BinarySpace (X ⊕ Y))
    (V₁ : BinarySpace (X ⊕ S)) (V₂ : BinarySpace (Y ⊕ S))
    (hker : dual V = join (dual V₁) (dual V₂))
    (h₁ : SideProperties V₁) (h₂ : SideProperties V₂) :
    V = join V₁ V₂ ∧
      conn V (Set.range Sum.inl) = finrank (ZMod 2) (allowed S) ∧
      finrank (ZMod 2) (allowed S) ≤ 2 := by
  sorry

/-- Claim E.A (Joining row spaces). Read the dual of the represented cycle space `M` on the
child shore of edge `j` followed by the parent shore. It is the join of the two side row spaces.
The cut has order `r ≤ 2`, the dimension of the allowed readings. This also holds in a subtree
when its real elements `E` include the exposed copies of all outgoing separators. -/
theorem joiningRowSpacesOfSumTree {E : Type} [Fintype E] {b l : ℕ}
    (T : SumTree E b l) (M : BinarySpace E) (represents : T.Represents M)
    (copies : T.ValidCopies) (j : Fin l) :
    let V := dual M
    let r := finrank (ZMod 2) (allowed (Fin (T.size j)))
    V.map (read (ZMod 2) (Equiv.Set.sumCompl (T.shore j true))) =
        join (T.sideRows j true) (T.sideRows j false) ∧
      conn V (T.shore j true) = r ∧ r ≤ 2 := by
  sorry

/-- Claim E.B (Joining TU matrices), in the proof of Lemma 10.5. Each TU matrix Tᵢ has
mᵢ rows and nᵢ physical columns followed by k shared ports (0, 1 or 3). The first matrix
satisfies (E.1). The second need only have allowed port readings. One program computes
a full-row-rank TU matrix for the join on the physical elements in polynomial bit time.
In `BitRun`, d and e are the exponents for charged time and maximum register width,
respectively. Both bounds use the sum of the dimensions and the input width. -/
theorem joiningTUMatrices :
    ∃ (q : Program) (d e : ℕ), ∀ {m₁ m₂ n₁ n₂ k : ℕ}
      (T₁ : Matrix (Fin m₁) (Fin n₁ ⊕ Fin k) ℤ) (T₂ : Matrix (Fin m₂) (Fin n₂ ⊕ Fin k) ℤ),
      Separator (Fin k) → TU T₁ → TU T₂ → SideProperties (row₂ T₁) →
      portReadings (row₂ T₂) ≤ allowed (Fin k) →
      BitRun q d e (m₁ + m₂ + n₁ + n₂ + k) (joinInput T₁ T₂) fun out ↦
        ∃ (mOut : ℕ) (M : Matrix (Fin mOut) (Fin n₁ ⊕ Fin n₂) ℤ),
          TU M ∧ LinearIndependent ℚ (overQ M).row ∧
          row₂ M = join (row₂ T₁) (row₂ T₂) ∧ out = columnArray M := by
  sorry

/-- Claim E.C (Diagonal invariance), in the proof of Lemma 10.8. Assume the
connected TU chart T with basis B, terminal rows A and full-row-rank stack
T̂ of that lemma. Every rational diagonal matrix sending row T into row T̂
also sends row T̂ into itself. Its diagonal entries ψ may include zeros. -/
theorem diagonalInvariance {Y : Type} [Fintype Y] {m r : ℕ} (T : Matrix (Fin m) Y ℚ)
    (B : Fin m ↪ Y) (A : Matrix (Fin r) Y ℚ) (hT : T.IsTotallyUnimodular)
    (hB : T.submatrix id B = 1) (hconn : (chartGraph T B).Connected)
    (hr : r ≤ 2) (hA : A.submatrix id B = 0)
    (hfull : LinearIndependent ℚ (T.fromRows A).row)
    (hTU : (Matrix.fromBlocks T 0 A (J r)).IsTotallyUnimodular)
    (ψ : Y → ℚ) (hψ : ∀ w ∈ rowQ T, w ᵥ* diagonal ψ ∈ rowQ (T.fromRows A)) :
    ∀ w ∈ rowQ (T.fromRows A), w ᵥ* diagonal ψ ∈ rowQ (T.fromRows A) := by
  sorry

/-- Equation (E.2), pieces in Step 5 of the proof of Theorem 10.9. For any set Ξ
of marks and any mark ϑ on the path of a chord uv, the column splits into two
piece contributions and a root-path term at ϑ. The proof applies this identity
in all five charts with the same mark chosen in stage (ii). -/
theorem piecesOfChord {V Υ : Type} [Fintype V] [Fintype Υ] (F : LiftForest V Υ)
    (u v ϑ : V) (huv : u ≠ v) (Ξ : Set V) (hmark : ϑ ∈ Ξ)
    (hpath : ∃ P : (F.graph Set.univ).Path u v, ϑ ∈ P.val.support)
    (α : Υ → ℚ) (hα : ∀ t, Sign (α t)) (x y : ℚ) (hx : Sign x) (hy : Sign y) :
    Ψ α (x • F.τ u + y • F.τ v) =
      x • Ψ α (F.pathVector u ϑ) + y • Ψ α (F.pathVector v ϑ) + (x + y) • Ψ α (F.τ ϑ) := by
  sorry

/-- Equation (E.3), contracted column in Step 5(iii) of the proof of Theorem 10.9.
Take the signs in two charts containing the edge, with o the root at u. After
restricting the difference to Υθ, signing its rows by αᵢ and applying contracted
incidence, a chord has two endpoint terms. A leaving edge has just the first.
Here e w denotes the unit vector at the image of w after contraction. -/
theorem contractedColumn {V Υ : Type} [Fintype V] [Fintype Υ] (F : LiftForest V Υ)
    (u o : V) (ho : F.RootOf o u) (αᵢ αⱼ : Υ → ℚ)
    (hi : ∀ t, Sign (αᵢ t)) (hj : ∀ t, Sign (αⱼ t)) (θ : ℚ) (hθ : Sign θ)
    (xᵢ xⱼ : ℚ) (hxi : Sign xᵢ) (hxj : Sign xⱼ) :
    let Υθ := {t | αᵢ t = θ * αⱼ t}
    let e : V → (F.graph Υθᶜ).ConnectedComponent → ℚ := fun w ↦ Pi.single (F.bar Υθ w) 1
    (∀ v, v ≠ u → F.RootOf o v → ∀ yᵢ yⱼ, Sign yᵢ → Sign yⱼ →
      F.contracted Υθ αᵢ
        (Ψ αᵢ (xᵢ • F.τ u + yᵢ • F.τ v) - Ψ αⱼ (xⱼ • F.τ u + yⱼ • F.τ v)) =
        (xᵢ - θ * xⱼ) • (e u - e o) + (yᵢ - θ * yⱼ) • (e v - e o)) ∧
    F.contracted Υθ αᵢ (Ψ αᵢ (xᵢ • F.τ u) - Ψ αⱼ (xⱼ • F.τ u)) =
      (xᵢ - θ * xⱼ) • (e u - e o) := by
  sorry

end GroupOptimization.DeltaModularIP
