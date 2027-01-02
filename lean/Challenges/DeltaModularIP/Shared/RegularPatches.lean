module

public import Challenges.DeltaModularIP.Shared.Walls

/-!
# Readings, grid contractions and switches on regular patches (Appendix D.4–D.5)
-/

@[expose] public section

noncomputable section

namespace GroupOptimization.DeltaModularIP.RegularPatches

open Function Matrix
open scoped Classical

variable {U E F I 𝕜 : Type} [Field 𝕜] {n r ν : ℕ}

/-- Lemma D.3 (Readings under pins). Read all edges and retain precisely the positions in B. -/
def onPositions (V : Submodule 𝕜 (E ⊕ F → 𝕜)) (B : Set F) : Submodule 𝕜 (E ⊕ ↥B → 𝕜) :=
  V.map (read 𝕜 (Sum.map id Subtype.val))

/-- Lemma D.3(1) (Readings under pins). Pin all positions outside B before reading E(H) ⊔ B. -/
def pinOutside (V : Submodule 𝕜 (E ⊕ F → 𝕜)) (B : Set F) : Submodule 𝕜 (E ⊕ ↥B → 𝕜) :=
  onPositions (V ⊓ LinearMap.ker (read 𝕜 (fun i : ↥(Bᶜ) ↦ Sum.inr i.val))) B

/-- Section D.4. A grid-indexed family of disjoint connected nonempty sets with an edge
between the sets at every adjacent pair of indices. It may cover only part of the graph. -/
def Admissible (G : SimpleGraph U) (R : Grid ν → Set U) : Prop :=
  Pairwise (fun g h ↦ Disjoint (R g) (R h)) ∧
  (∀ g, (G.induce (R g)).Connected) ∧
  ∀ g h, (grid ν).Adj g h → Joined G (R g) (R h)

/-- Lemma D.5(1) (Contraction to a grid). The nonempty blocks partition all vertices and induce
connected subgraphs. Every pair of grid-adjacent blocks has an edge between them. -/
def GridPartition (G : SimpleGraph U) (B : Grid ν → Set U) : Prop :=
  Admissible G B ∧ (⋃ g, B g) = Set.univ

/-- Lemma D.5(1) (Contraction to a grid). The column at g is the sum of the columns of N in B_g.
-/
def contracted [Fintype U] (N : Matrix I U 𝕜) (B : Grid ν → Set U) : Matrix I (Grid ν) 𝕜 :=
  Matrix.of fun i g ↦ ∑ v : B g, N i v

/-- Lemma D.5(1) (Contraction to a grid). Pin exactly the internal edges and read one edge per
grid edge,
in the induced orientation, together with every reading. -/
def ContractToGrid [Fintype U] (H : OrientedGraph U E) (N : Matrix I U 𝕜)
    (B : Grid ν → Set U) (G : OrientedGraph (Grid ν) (GridEdge ν)) : Prop :=
  let internal := {e | ∃ g, H.tail e ∈ B g ∧ H.head e ∈ B g}
  let pinned := X H N ⊓ LinearMap.ker (read 𝕜 (fun e : internal ↦ Sum.inl e.val))
  ∃ f : GridEdge ν ↪ E, (∀ e, H.tail (f e) ∈ B (G.tail e) ∧ H.head (f e) ∈ B (G.head e)) ∧
    pinned.map (read 𝕜 (Sum.map f id)) = X G (contracted N B)

/-- Lemma D.5(2) (Contraction to a grid). One kept step per path. Choices on paths with an
uncovered end are ignored. -/
abbrev Kept (d : WallEdge r → ℕ) := ∀ e, Fin (d e + 1)

/-- Lemma D.5(2) (Contraction to a grid). The lifted sets B_g. On a path with both ends covered,
internal vertex
j belongs to the start when j precedes the kept step and to the end otherwise. -/
def lifted {d : WallEdge r → ℕ} (R : Grid ν → Set (WallVertex r)) (k : Kept d)
    (g : Grid ν) : Set (Vertex d) :=
  let W := ⋃ h, R h
  {v | match v with
    | .inl u => u ∈ R g
    | .inr ⟨e, j⟩ =>
      (wall r).tail e ∈ W ∧ (wall r).head e ∈ W ∧
      (if j.val < (k e).val then (wall r).tail e else (wall r).head e) ∈ R g}

/-- Section D.4, before Lemma D.6 (Switches). The two admissible families of a switch.
The indices true and false denote the signs + and −. Only σ moves. -/
structure Switch (ν : ℕ) (σ : WallVertex r) where
  family : Bool → Grid ν → Set (WallVertex r)
  index : Bool → Grid ν
  admissible : ∀ b, Admissible (wall r).graph (family b)
  atIndex : ∀ b, σ ∈ family b (index b)
  distinct : index true ≠ index false
  agree : ∀ g, family true g \ {σ} = family false g \ {σ}

/-- Section D.4. The support Γ of a switch relative to the original family R. -/
def Switch.support {σ : WallVertex r} (s : Switch ν σ) (R : Grid ν → Set (WallVertex r)) :=
  {g | ∃ b, s.family b g ≠ R g}

/-- Lemma D.6 (Switches). The path indexed by e has σ as an endpoint. -/
def Incident (σ : WallVertex r) (e : WallEdge r) : Prop :=
  (wall r).tail e = σ ∨ (wall r).head e = σ

/-- Lemma D.6 (Switches). The measured index and two choices of sign and kept steps.
True selects the first choice and false the second. The signs can coincide. -/
structure Choices (ν : ℕ) (d : WallEdge r → ℕ) where
  measured : Grid ν
  sign : Bool → Bool
  kept : Bool → Kept d

/-- Lemma D.6 (Switches). With the given steps fixed off σ, only v changes sets, leaving the
measured set when we pass from the first choice to the second. -/
def Moves {σ : WallVertex r} {d : WallEdge r → ℕ} (s : Switch ν σ) (v : Vertex d)
    (fixed : Kept d) (C : Choices ν d) : Prop :=
  let B := fun b ↦ lifted (s.family (C.sign b)) (C.kept b)
  C.measured ∈ ({s.index true, s.index false} : Set (Grid ν)) ∧
  (∀ b e, ¬ Incident σ e → C.kept b e = fixed e) ∧
  v ∈ B true C.measured ∧ (∃ g ≠ C.measured, v ∈ B false g) ∧
  ∀ g, B true g \ {v} = B false g \ {v}

/-- Equation (D.1). Distinct sites are at least two apart in the maximum norm and have disjoint,
nonadjacent supports. Both families at σ cover the same wall vertices as R. Every wall vertex at
maximum-norm distance one from σ lies in a support block or a neighboring block in each family. -/
def SeparatedSwitches (R : Grid ν → Set (WallVertex r)) (sites : Set (WallVertex r))
    (s : ∀ σ : sites, Switch ν σ.val) : Prop :=
  let Γ := fun σ ↦ (s σ).support R
  (∀ σ b, (⋃ g, (s σ).family b g) = ⋃ g, R g) ∧
  (∀ σ τ : sites, σ ≠ τ → 2 ≤ wallDist σ.val τ.val ∧ Disjoint (Γ σ) (Γ τ) ∧
    ¬ Joined (grid ν) (Γ σ) (Γ τ)) ∧
  ∀ σ b u, wallDist u σ.val = 1 → ∃ g, u ∈ (s σ).family b g ∧
    (g ∈ Γ σ ∨ ∃ h ∈ Γ σ, (grid ν).Adj g h)

/-- Equation (D.1). Use the selected family on each support and the selected kept steps
on paths incident with its site. All other sets and steps retain their original values. -/
def Combined {d : WallEdge r → ℕ} {sites : Set (WallVertex r)}
    (R : Grid ν → Set (WallVertex r)) (s : ∀ σ : sites, Switch ν σ.val)
    (fixed : Kept d) (C : sites → Choices ν d) (ξ : sites → Bool)
    (B : Grid ν → Set (Vertex d)) : Prop :=
  ∃ (R' : Grid ν → Set (WallVertex r)) (k : Kept d), B = lifted R' k ∧
    (∀ σ g, g ∈ (s σ).support R → R' g = (s σ).family ((C σ).sign (ξ σ)) g) ∧
    (∀ g, (∀ σ, g ∉ (s σ).support R) → R' g = R g) ∧
    (∀ (σ : sites) e, Incident σ.val e → k e = (C σ).kept (ξ σ) e) ∧
    (∀ e, (∀ σ : sites, ¬ Incident σ.val e) → k e = fixed e)

/-- Lemma D.8 (Exposed vectors). Two different basis rows are adjacent when they have a common
nonzero position. -/
def rowGraph {T : BinarySpace F} (z : I → T) : SimpleGraph I where
  Adj i j := i ≠ j ∧ ∃ f, (z i).val f ≠ 0 ∧ (z j).val f ≠ 0
  symm := ⟨fun _ _ ⟨ne, f, hi, hj⟩ ↦ ⟨ne.symm, f, hj, hi⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Section D.5. The separation c_far used to define colors and to space switches. -/
def cFar (cSep : ℕ) := 2000 * (cSep + 2)

/-- Section D.5. The pair of residues of the wall coordinates modulo 4 c_far. -/
def color (cSep : ℕ) (u : WallVertex r) : ℕ × ℕ :=
  let m := 4 * cFar cSep
  ((coords u.val).1 % m, (coords u.val).2 % m)

/-- Section D.5. A vertex within distance twenty of a corner of [2r] × [r] is exempt. -/
def Exempt (u : WallVertex r) : Prop :=
  ∃ x ∈ ({1, 2 * r} : Set ℕ), ∃ y ∈ ({1, r} : Set ℕ), boxDist (coords u.val) (x, y) ≤ 20

/-- Lemma D.9 (Moving one wall vertex). Distance at most r/500 from (r,r/2). Doubling the second
coordinate
preserves the half-integer center for odd r. -/
def NearCenter (u : WallVertex r) : Prop :=
  500 * Nat.dist (coords u.val).1 r ≤ r ∧ 250 * Nat.dist (2 * (coords u.val).2) r ≤ r

end GroupOptimization.DeltaModularIP.RegularPatches
