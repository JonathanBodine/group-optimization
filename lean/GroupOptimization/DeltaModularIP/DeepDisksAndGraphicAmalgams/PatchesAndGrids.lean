module

public import Challenges.DeltaModularIP.Shared.BoundarySystems

@[expose] public section

noncomputable section

namespace GroupOptimization.DeltaModularIP.Disk

open Module Function Filter GroupSFM.Machine
open scoped Classical

variable {K U E F I J O R C : Type} [Field K] {n r h : ℕ}

variable {G : Graph U E}

/-- Lemma 8.6. Removing a quarter, rounded up, at each side. -/
def Square.half (S : Square r) : Set (Point r) :=
  let d := (S.side+3)/4
  {p | S.x+d ≤ p.val.1 ∧ p.val.1+d < S.x+S.side ∧
       S.y+d ≤ p.val.2 ∧ p.val.2+d < S.y+S.side}

/-- Lemma 8.6(1). Simultaneous injection on chosen vertices and on a remote path. -/
def patchTest [Fintype U] (H : Wall G r) (A : Readings (ZMod 2) U F) (m : ℕ) :=
  ∃ (S : Square r) (f : ↥(H.omittedᶜ)) (p : Fin m ↪ Point r) (u : Fin m → U) (Y₀ : Set F),
    S.points.ncard = S.side^2 ∧ f.val.val.1 ∉ S.points ∧ f.val.val.2 ∉ S.points ∧
    (∀ i, p i ∈ S.half ∧ H.owns (p i) (u i)) ∧ finrank (ZMod 2) (pins A.T Y₀) = m ∧
    ∀ z : A.T, z.val ∈ pins A.T Y₀ →
      ((∀ i, A.P z (u i) = 0) → z = 0) ∧
      ((∀ v ∈ (H.route f).internal, A.P z v = 0) → z = 0)

/-- Lemma 8.6(2). Locality at nonexceptional central wall vertices. -/
def localParts (H : Wall G r) {T : BinarySpace F} (P : T →ₗ[ZMod 2] Bits U)
    (Q : Set (Set F)) (X : Set (Point r)) (a : ℕ) :=
  ∀ q ∈ Q, ((active H P q ∅ \ X) ∩ central r 1000).Nonempty →
    diameterAtMost (active H P q ∅ \ X) a

/-- Lemma 8.6(2). The refinement, the allowed change of P and the regular patch. -/
def changedPatch [Fintype U] [Fintype F] (H : Wall G r) (L : RationalSpace (E ⊕ F))
    (A : Readings (ZMod 2) U F) (Q : Set (Set F)) (X : Set (Point r)) (a B : ℕ) (η : ℝ) :=
  ∃ (Q' : Set (Set F)) (P' : A.T →ₗ[ZMod 2] Bits U) (hz : ∀ z, ∑ v, P' z v = 0)
      (o : Point r) (S : Square r) (V' : BinarySpace (E ⊕ F)),
    Parts A.T Q' ∧ (∀ q' ∈ Q', ∃ q ∈ Q, q' ⊆ q) ∧
    finrank (ZMod 2) (LinearMap.range (P'-A.P)) ≤ B ∧
    (∀ z u, P' z u ≠ A.P z u → u = H.vertex o ∨ ∃ v ∈ X, H.owns v u) ∧
    (∃ c, corner c ∧ wallDist o c ≤ 5) ∧ η*r ≤ S.side ∧ S.points.ncard = S.side^2 ∧
    S.points ⊆ central r 1000 ∧ Disjoint S.points X ∧ Attached G ⟨A.T,P',hz⟩ V' ∧
    regularOn H P' V' Q' S o a ∧ dist (bin L) V' ≤ B

open PlaneWall (Sphere)

/-- Lemma 9.6. The 4(n+1) perimeter edges of a grid with n+2 vertices per side. -/
abbrev Rim (n : ℕ) := Fin (4*(n+1))

/-- Lemma 9.6 (Dual grid). Use the clockwise perimeter of Theorem 9.7(2), starting at the
top left with the second coordinate increasing downwards. -/
def rimEdge (i : Rim n) : GridEdge (n+1) :=
  DiskAmalgam.perimeter n i

/-- Lemma 9.6. The incidence row of v, extended by the boundary parities. -/
def primalRow (π : F → Set (Rim n)) (v : GridPoint (n+1)) : Bits (GridEdge (n+1) ⊕ F) :=
  let G := grid (n+1)
  let entry := fun e ↦ if G.tail e = v ∨ G.head e = v then (1 : ZMod 2) else 0
  Sum.elim entry fun f ↦ ∑ i ∈ (π f).toFinset, entry (rimEdge i)

/-- Lemma 9.6. One bounded face row gives Inc(H₀) on interior edges and Bd
on the perimeter. The original edge labels avoid a permutation of the columns. -/
def faceRow (F : Type) (p : GridPoint n) : Bits (GridEdge (n+1) ⊕ F) :=
  let sides : Set (GridEdge (n+1)) :=
    {.inl (p.1,p.2.castSucc), .inl (p.1,p.2.succ),
     .inr (p.1.castSucc,p.2), .inr (p.1.succ,p.2)}
  Sum.elim (fun e ↦ if e ∈ sides then 1 else 0) 0

/-- Lemma 9.6. The row (0, χ_{π_f}, e_f) of the lower block. -/
def perimeterRow (π : F → Set (Rim n)) (f : F) : Bits (GridEdge (n+1) ⊕ F) :=
  Sum.elim (fun e ↦ if e ∈ rimEdge '' π f then 1 else 0) (fun j ↦ if j = f then 1 else 0)

/-- Theorem 9.7(1) (Boundary tests). For a graph of a map on finite sets, spd*(S) ≤ k
means that for every physical coordinate basis, the outputs of its unit preimages admit
corrections from one common space of dimension at most k for that basis. Each corrected
output has weight at most two. -/
def starBound (S : BinarySpace (E ⊕ O)) (k : ℕ) :=
  GraphicReadouts.CorrectionBound S k

/-- Theorem 9.7(2) (Boundary tests). The grid gradient takes the head potential minus
the tail potential along each horizontal and vertical edge. -/
def differences (a : Bits (GridPoint n)) : Bits (GridEdge n) :=
  (grid n).gradient (ZMod 2) a

/-- Theorem 9.7(2). The readings Pu of perimeter differences and all grid gradients. -/
def perimeterReadings (P : J → Bits (Rim n)) (a : Bits (GridPoint (n+1))) :
    Bits (J ⊕ GridEdge (n+1)) :=
  let g := differences a
  Sum.elim (fun j ↦ P j ⬝ᵥ (g ∘ rimEdge)) g

/-- Theorem 9.7(3). Ground the apex, so the top potentials are the spoke
differences. Record Mx, the spokes and the grid edges. -/
def apexReadings (M : J → Bits (Fin (n+1))) (a : Bits (GridPoint n)) :
    Bits (J ⊕ Fin (n+1) ⊕ GridEdge n) :=
  let x := fun i ↦ a (i,0)
  Sum.elim (fun j ↦ M j ⬝ᵥ x) (Sum.elim x (differences a))

/-- Theorem 9.7. The space parametrized by the given readings has at most k layers. -/
def layerBound {X : Type} (f : X → Bits E) (k : ℕ) :=
  ∃ V : BinarySpace E, (∀ z, z ∈ V ↔ ∃ x, f x = z) ∧ layers V ≤ k

/-- Lemma 9.8. The cycles separate the two circles and are ordered from outer
to inner by the sides containing the inner circle. -/
def nestedCycles (L : Drawing G) (D₁ D₂ : Set Sphere) (k : ℕ) :=
  ∃ C : Fin k → Cycle G, nestedCycleFamily L D₁ D₂ C

/-- Lemma 9.8. There are d+1 disjoint paths between the circles and enough
nested cycles for t+1 rings. -/
def crossing {d : ℕ} (L : Drawing G) (D₁ D₂ : Set Sphere) (o : Fin (d+1) → U) (t : ℕ) :=
  inAnnulus L D₁ D₂ ∧ Circular (frontier D₁) (L.atV ∘ o) ∧
  (∃ P : Fin (d+1) → Path G, disjointPaths o (L.atV ⁻¹' frontier D₂) P) ∧
  nestedCycles L D₁ D₂ ((d+1+2)*(t+1))

/-- Lemma 9.8. The Cartesian product of a cycle and a path. -/
def cylinder (d t : ℕ) : Graph (Fin (d+1) × Fin (t+1))
    ((Fin (d+1) × Fin (t+1)) ⊕ (Fin (d+1) × Fin t)) :=
  ⟨Sum.elim id (fun x ↦ (x.1,x.2.castSucc)),
   Sum.elim (fun x ↦ (next d x.1,x.2)) (fun x ↦ (x.1,x.2.succ))⟩

/-- Lemma 9.8. The initial gradient space with the exterior equations on w. -/
def cylinderSpace {d : ℕ} [Fintype F] (G : Graph U E) (o : Fin (d+1) → U)
    (R : Matrix I F (ZMod 2)) (H : Matrix I (Fin (d+1)) (ZMod 2))
    (V : BinarySpace (E ⊕ F)) :=
  ∀ x, x ∈ V ↔ ∃ a, read (ZMod 2) Sum.inl x = G.gradient (ZMod 2) a ∧
    R.mulVec (read (ZMod 2) Sum.inr x) = H.mulVec (gaps d (a ∘ o))

/-- Lemma 9.8 (Cylindrical grids). Write the paper's p as a+1. The 4(a+1) gaps selected by J
index the perimeter in cyclic order on a grid with a+2 vertices per side. The proof pins w
off the basis and projects onto the basis columns indexed by I and the grid edges. -/
def gridMinor {d a : ℕ} [Fintype I] [Fintype F] [Fintype E] (V : BinarySpace (E ⊕ F))
    (R : Matrix I F (ZMod 2)) (H : Matrix I (Fin (d+1)) (ZMod 2))
    (b : I ↪ F) (J : Rim a ↪o Fin (d+1)) :=
  let P := ((R.submatrix id b)⁻¹ * H).submatrix id J
  ∃ W : BinarySpace (I ⊕ GridEdge (a+1)),
    (∀ x, x ∈ W ↔ ∃ a', perimeterReadings P.row a' = x) ∧
    ∃ (Y : Set (E ⊕ F)) (f : I ⊕ GridEdge (a+1) ↪ ↥(Yᶜ)),
      (∀ i, (f (.inl i)).val = .inr (b i)) ∧
      (∀ e, (f (.inr e)).val ∈ Set.range Sum.inl) ∧
      (sect V Yᶜ).map (read (ZMod 2) f) = W

end GroupOptimization.DeltaModularIP.Disk
