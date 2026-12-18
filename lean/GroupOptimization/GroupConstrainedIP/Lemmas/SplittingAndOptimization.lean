import GroupOptimization.GroupConstrainedIP.Programs.InputSize
import GroupOptimization.TU.NetworkMatrices
import GroupOptimization.GroupConstrainedIP.Lemmas.Displacement.IntegralPoint
import GroupOptimization.Cographic.Extrema
import GroupOptimization.GroupConstrainedIP.Lemmas.OptimalCoordinates
import GroupOptimization.GroupConstrainedIP.Lemmas.RealizedTransfers
import GroupOptimization.GroupConstrainedIP.Lemmas.ModifiedTransfers

noncomputable section

namespace GroupOptimization.GroupConstrainedIP

open Polyhedra Matrix IP GroupSFM.Machine
open GroupSFM hiding Table
open scoped Classical

open Ports ResiduePatterns

variable {G : Type} [AddCommGroup G] [Fintype G] {n e k : ℕ}

/-- Example 3.2. The two unit routes with prices 1 and 3 and labels 0 and g ≠ 0. -/
def TwoRoutes (g : G) (C : Table G) :=
  g ≠ 0 ∧ ∀ q h c, C.offers q h c ↔
    (q = 0 ∧ h = 0 ∧ c = 0) ∨ (q = ![1,-1,0] ∧ h = 0 ∧ c = 1) ∨
    (q = ![1,-1,0] ∧ h = g ∧ c = 3) ∨ (q = ![2,-2,0] ∧ h = g ∧ c = 4)

/-- Lemma 4.2 (i). A list of conformal unit transfers or zeros with sum z.
Part (i) compares the nonzero terms up to permutation. -/
def Transfers (z : Triple) (l : List Triple) :=
  l.sum = z ∧ ∀ v ∈ l, v ∈ UnitTransferOrZero ∧ ConformalTo v z

/-- Lemma 4.2 (iii). On W any affine function extends to triples by ignoring one coordinate. -/
def AffineTrace {H : Type} [AddCommGroup H] (f : Triple → H) :=
  ∃ (g : Triple →+ H) (b : H), ∀ q ∈ W, f q = g q + b

private theorem transfer_count (l : List Triple) (v : Triple) :
    l.count v = (Finset.univ.filter fun i ↦ l.get i = v).card := by
  suffices l.count v = ∑ i, if l.get i = v then 1 else (0 : ℕ) by
    simpa only [Finset.sum_boole, Nat.cast_id] using this
  induction l with
  | nil => simp
  | cons h t ih =>
    rw [List.count_cons]
    change _ = ∑ i : Fin (t.length + 1), if (h :: t).get i = v then 1 else (0 : ℕ)
    rw [Fin.sum_univ_succ, ih, add_comm]
    simp; split <;> simp_all

private theorem transfer_properties {z : Triple} {l : List Triple} (hl : Transfers z l) :
    (∀ i ∈ Finset.univ, l.get i ∈ UnitTransferOrZero ∧ Within (l.get i) z) ∧
      ∑ i, l.get i = z := by
  refine ⟨fun i _ ↦ ?_, by rw [← Fin.sum_ofFn, List.ofFn_get,hl.1]⟩
  have h := hl.2 _ (l.get_mem i)
  exact ⟨h.1,ConformalWithin h.2 h.1.2⟩

private theorem affine_trace {H : Type} [AddCommGroup H] {f : Triple → H}
    (hf : AffineTrace f) : AffineOnW f := by
  obtain ⟨g,c,h⟩ := hf
  intro a ha t ht
  have hu : a+t ∈ W := by
    simp only [W, Set.mem_ofPred_eq, Pi.add_apply] at ha ht ⊢
    omega
  rw [h _ hu, h _ ha, h _ ht, h 0 (by simp [W]), map_zero, map_add]
  abel

/-- Lemma 4.2 (i). The difference of the traces determines the nonzero transfers
up to permutation. They all increase or all decrease a common coordinate. -/
def UniqueTransfers (C : Table G) :=
  ∀ q h c r g d, C.offers q h c → C.offers r g d →
    ∀ l l', Transfers (r-q) l → Transfers (r-q) l' →
      let nz := fun x : List Triple ↦ x.filter (· != 0)
      (nz l).Perm (nz l') ∧ ∃ i : Fin 3, ∃ s : ℤ, |s| = 1 ∧ ∀ v ∈ nz l, v i = s

/-- Lemma 4.2 (ii). Interpolate at u and its complementary trace, preserving
the sum of the labels without increasing the total cost in (4.2). -/
def TraceInterpolation (C : Table G) :=
  ∀ q h c r g d, C.offers q h c → C.offers r g d →
    ∀ u ∈ W, q ⊓ r ≤ u → u ≤ q ⊔ r → ∃ a b x y, a+b = h+g ∧
      C.offers u a x ∧ C.offers (q+r-u) b y ∧ x+y ≤ c+d

/-- Lemma 4.2 (iii). Restricting the trace to a box, translating it in W and
adding affine functions to the label and cost preserve splitting. -/
def PreservesSplitting (C : Table G) :=
  ∀ (l u z : Triple) (α : Triple → G) (β : Triple → ℚ) (C' : Table G),
    z ∈ W → AffineTrace α → AffineTrace β →
    (∀ q h c, C'.offers q h c ↔ ∃ v, l ≤ v ∧ v ≤ u ∧ q = v+z ∧
      C.offers v (h-α v) (c-β v)) → C'.Splitting

/-- Lemma 4.2 (Splitting and interpolation), parts (i)–(iii). Realizations give splitting,
nonzero transfers are unique up to order, intermediate traces satisfy (4.2), and restriction,
translation and affine changes preserve splitting. -/
theorem splittingAndInterpolation :
    ∀ C : Table G, (TURealizable C → C.Splitting) ∧
      (C.Splitting → UniqueTransfers C ∧ TraceInterpolation C ∧ PreservesSplitting C) := by
  intro C
  refine ⟨fun h ↦ realized_splitting h, fun hs ↦ ⟨?_, ?_, ?_⟩⟩
  · intro q h c r g d hq hr l l' hl hr' nz
    obtain ⟨fl,sl⟩ := transfer_properties hl
    obtain ⟨fr,sr⟩ := transfer_properties hr'
    constructor
    · apply List.perm_iff_count.mpr
      intro v
      by_cases hv : v = 0
      · subst v
        have hn (t : List Triple) : 0 ∉ nz t := by simp [nz]
        rw [List.count_eq_zero_of_not_mem (hn l), List.count_eq_zero_of_not_mem (hn l')]
      · have hp : (v != 0) = true := by simp [hv]
        unfold nz
        rw [List.count_filter (p := fun x ↦ x != 0) (a := v) hp,
          List.count_filter (p := fun x ↦ x != 0) (a := v) hp, transfer_count, transfer_count]
        exact multiplicity fl sl fr sr hv
    · obtain ⟨i,hi⟩ := common_index fl
      have hall (a : ℤ) (h : ∀ j ∈ Finset.univ, l.get j ≠ 0 → l.get j i = a) :
          ∀ v ∈ nz l, v i = a := by
        intro v hv
        obtain ⟨hm,hn⟩ := List.mem_filter.mp hv
        obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hm
        exact h j (Finset.mem_univ j) (by simpa using hn)
      rcases hi with hi | hi
      · exact ⟨i, 1, by decide, hall 1 hi⟩
      · exact ⟨i, -1, by decide, hall (-1) hi⟩
  · intro q h c r g d hq hr u hu hlo hhi
    obtain ⟨a,b,x,y,ha,hb,he,hc⟩ := hs.interpolate hq hr hu (fun j ↦ ⟨hlo j, hhi j⟩)
    exact ⟨a,b,x,y,he,ha,hb,hc⟩
  · intro l u z α β C' _ hα hβ he
    have hm : C.Modified C' (Set.Icc l u) z α β := by
      intro q g d
      rw [he]
      constructor
      · rintro ⟨v,hl,hu,hq,hc⟩
        have hv := add_right_cancel hq
        subst v
        exact ⟨⟨hl,hu⟩, by simpa using hc⟩
      · rintro ⟨⟨hl,hu⟩,hc⟩
        exact ⟨q,hl,hu,rfl,by simpa using hc⟩
    exact hm.splitting hs (closedBox l u) (affine_trace hα) (affine_trace hβ)

/-- Definition 4.3. At each table attach injects the increments into the moves.
Each nonzero trace change is matched to an increment of that trace. Each zero-trace
increment has a separate move with no other increment or coordinate change. -/
structure Moves (P : TableGraph G n e k) (mode : Problem n) (φ ψ : Vec ℤ n)
    (X Y : TableAssignment G e k) where
  -- A move a : Fin count changes arcs, potentials and all k traces simultaneously.
  count : ℕ
  dx : Fin count → Vec ℤ e
  dφ : Fin count → Vec ℤ n
  dq : Fin count → Fin k → Triple
  changes : Fin k → Changes G
  -- Position i in table j’s splitting list contributes its step and label to move attach j i.
  attach : ∀ j, Fin (changes j).n ↪ Fin count
  split : ∀ j, Split (P.table j) ⟨X.q j, X.h j, X.c j⟩ ⟨Y.q j, Y.h j, Y.c j⟩ (changes j)
  equal : ∀ j i, dq (attach j i) j = (changes j).step i
  covers : ∀ a j, dq a j ≠ 0 → a ∈ Set.range (attach j)
  -- A zero step can change the label. Its move is reserved for just this position.
  separate : ∀ j i, (changes j).step i = 0 →
    dx (attach j i) = 0 ∧ dφ (attach j i) = 0 ∧ dq (attach j i) = 0 ∧
      ∀ j', attach j i ∈ Set.range (attach j') → j = j'
  -- Replace flow balances by zero. For potentials keep the input anchor.
  homogeneous : ∀ i, Linked P (dφ i) (dx i) (dq i) (Sum.map (fun _ ↦ 0) id mode)
  arc : (∑ i, dx i) = Y.x-X.x ∧ ∀ i, ConformalTo (dx i) (Y.x-X.x) ∧ ∀ a, |dx i a| ≤ 1
  potential : (∑ i, dφ i) = ψ-φ ∧ ∀ i, ConformalTo (dφ i) (ψ-φ) ∧ ∀ a, |dφ i a| ≤ 1
  trace : (∑ i, dq i) = Y.q-X.q

/-- Definition 4.3. Applying a subset of moves adds exactly its summands and matched labels. -/
def Applied {P : TableGraph G n e k} {mode : Problem n} {φ ψ X Y}
    (M : Moves P mode φ ψ X Y) (S : Finset (Fin M.count)) (Z : TableAssignment G e k) :=
  Ordinary P mode (φ + ∑ i ∈ S, M.dφ i) Z ∧ Z.x = X.x + ∑ i ∈ S, M.dx i ∧
  Z.q = X.q + ∑ i ∈ S, M.dq i ∧
  ∀ j, Z.h j = X.h j + ∑ i with M.attach j i ∈ S, (M.changes j).label i

private theorem contribution_add (v : Fin e → Fin n) (x y : Fin e → ℤ) :
    contribution v (x+y) = contribution v x + contribution v y := by
  ext u
  simp only [contribution, Pi.add_apply, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  split <;> simp

omit [AddCommGroup G] [Fintype G] in
private theorem linked_add {P : TableGraph G n e k} {m : Problem n}
    {φ ψ : Vec ℤ n} {x y : Vec ℤ e} {q r : Fin k → Triple}
    (hx : Linked P φ x q m) (hy : Linked P ψ y r (Sum.map (fun _ ↦ 0) id m)) :
    Linked P (φ+ψ) (x+y) (q+r) m := by
  cases m with
  | inl b =>
    simp only [Sum.map_inl, Linked, FlowBalance, ArcEndpoints.outflow] at hx hy ⊢
    refine ⟨by rw [hx.1, hy.1, add_zero], ?_⟩
    simp only [Pi.add_apply, contribution_add, Finset.sum_add_distrib]
    conv_rhs => rw [← hx.2, ← add_zero (_ + _), ← hy.2]
    abel
  | inr a =>
    simp only [Sum.map_inr, id_eq, Linked, PotentialEquations] at hx hy ⊢
    refine ⟨by simp [hx.1, hy.1], ?_, ?_⟩
    · ext i
      simp only [hx.2.1, hy.2.1, Pi.add_apply]
      abel
    · ext j i
      simp only [hx.2.2, hy.2.2, Pi.add_apply, Q]
      abel

section
variable {P : TableGraph G n e k} {m : Problem n} {φ ψ : Vec ℤ n}
    {X Y : TableAssignment G e k} (M : Moves P m φ ψ X Y) (S : Finset (Fin M.count))

omit [Fintype G] in
private theorem move_trace (j : Fin k) :
    (∑ i ∈ S, M.dq i) j = ∑ i with M.attach j i ∈ S, (M.changes j).step i := by
  rw [Finset.sum_apply]
  let A := Finset.univ.filter fun i ↦ M.attach j i ∈ S
  have sub : A.image (M.attach j) ⊆ S := by
    intro i hi
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hi
    exact (Finset.mem_filter.mp ha).2
  rw [← Finset.sum_subset sub (by
    intro i hi h
    by_contra hn
    obtain ⟨a,rfl⟩ := M.covers i j hn
    exact h (Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩,rfl⟩)),
    Finset.sum_image (M.attach j).injective.injOn]
  exact Finset.sum_congr rfl fun i _ ↦ M.equal j i

private theorem move_linked (hX : Ordinary P m φ X) :
    Linked P (φ + ∑ i ∈ S, M.dφ i) (X.x + ∑ i ∈ S, M.dx i) (X.q + ∑ i ∈ S, M.dq i) m := by
  induction S using Finset.induction_on with
  | empty => simpa using hX.1
  | @insert a S ha ih =>
    simp only [Finset.sum_insert ha]
    convert linked_add ih (M.homogeneous a) using 1 <;> abel

private theorem apply_moves (hX : Ordinary P m φ X) (hY : Ordinary P m ψ Y)
    (p : Fin k → ℚ)
    (hp : ∀ j, (P.table j).offers (X.q j + ∑ i with M.attach j i ∈ S, (M.changes j).step i)
      (X.h j + ∑ i with M.attach j i ∈ S, (M.changes j).label i) (p j)) :
    ∃ U, Applied M S U ∧ U.c = p := by
  have hx : P.lo ≤ X.x + ∑ i ∈ S, M.dx i ∧ X.x + ∑ i ∈ S, M.dx i ≤ P.hi := by
    have h := conformal_subsum (c := M.dx)
      (fun i _ ↦ ConformalWithin (M.arc.2 i).1 (M.arc.2 i).2) (Finset.subset_univ S)
    rw [M.arc.1] at h
    constructor <;> intro i <;> have := h i <;> have := hX.2.1 i <;>
      have := hX.2.2.1 i <;> have := hY.2.1 i <;> have := hY.2.2.1 i <;>
      simp only [Pi.add_apply, Pi.sub_apply] at * <;> omega
  refine ⟨⟨X.x + ∑ i ∈ S, M.dx i, X.q + ∑ i ∈ S, M.dq i,
    fun j ↦ X.h j + ∑ i with M.attach j i ∈ S, (M.changes j).label i, p⟩,
    ⟨⟨move_linked M S hX, hx.1, hx.2, ?_⟩, rfl, rfl, fun _ ↦ rfl⟩, rfl⟩
  intro j
  simpa only [Pi.add_apply, move_trace] using hp j
end

/-- Lemma 4.4 (Pairing transfers with table increments). Applying complementary sets of
moves at X gives two feasible assignments without the label constraint. Their combined
cost is at most cost(X) + cost(X′). If X is optimal, any subset costs at most cost(X′). -/
theorem pairingTransfers :
    ∀ (P : TableGraph G n e k) mode φ ψ X Y, GraphProblem P mode →
      Ordinary P mode φ X → Ordinary P mode ψ Y →
      ∀ (M : Moves P mode φ ψ X Y) S, ∃ U V, Applied M S U ∧ Applied M Sᶜ V ∧
        P.cost U + P.cost V ≤ P.cost X + P.cost Y ∧
        ((∀ θ Z, Ordinary P mode θ Z → P.cost X ≤ P.cost Z) → P.cost U ≤ P.cost Y) := by
  intro P m φ ψ X Y _ hx hy M S
  let z (j : Fin k) (i : Fin (M.changes j).n) : Fin 2 := if M.attach j i ∈ S then 0 else 1
  choose p hp hle using fun j ↦ (M.split j).2.2.2.2.2 2 (by decide) (z j)
  obtain ⟨U, hu, cu⟩ := apply_moves M S hx hy (fun j ↦ p j 0) (by
    intro j
    simpa [z] using hp j 0)
  obtain ⟨V, hv, cv⟩ := apply_moves M Sᶜ hx hy (fun j ↦ p j 1) (by
    intro j
    simpa [z] using hp j 1)
  have hsum : U.x + V.x = X.x + Y.x := by
    rw [hu.2.1, hv.2.1, add_add_add_comm, Finset.sum_add_sum_compl, M.arc.1]
    abel
  have harc : evaluate P.price.val U.x + evaluate P.price.val V.x =
      evaluate P.price.val X.x + evaluate P.price.val Y.x := by
    simp only [evaluate, ← Finset.sum_add_distrib, ← add_smul]
    exact Finset.sum_congr rfl fun i _ ↦ congrArg (· • P.price.val i) (congrFun hsum i)
  have hcost : P.cost U + P.cost V ≤ P.cost X + P.cost Y := by
    unfold TableGraph.cost
    rw [add_add_add_comm, add_add_add_comm (evaluate _ X.x), harc, cu, cv,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine add_le_add_right (Finset.sum_le_sum ?_) _
    intro j _
    have h := hle j
    simp only [Fin.sum_univ_two] at h
    linarith
  refine ⟨U, V, hu, hv, hcost, fun hopt ↦ ?_⟩
  linarith [hopt _ _ hv.1]

/-- Lemma 4.5. Coordinate box intersected with the trace lattice. -/
def traceBox (S : Set Triple) :=
  {q ∈ W | ∀ i, (∃ u ∈ S, u i ≤ q i) ∧ ∃ v ∈ S, q i ≤ v i}

/-- Lemma 4.5 (Trace boxes). The domain and all affine-tilted minimizers fill their boxes.
Each coordinate width of the domain is at most its cardinality minus one. -/
theorem traceBoxes :
    ∀ C : Table G, C.Splitting →
      (C.domain : Set Triple) = traceBox C.domain ∧
      (∀ q ∈ C.domain, ∀ r ∈ C.domain, ∀ i, (q i - r i).natAbs ≤ C.domain.card - 1) ∧
      ∀ θ : Triple → ℝ, AffineTrace θ →
        let S := {q | q ∈ C.domain ∧ ∀ v ∈ C.domain,
          (traceCost C q : ℝ) - θ q ≤ traceCost C v - θ v}
        S = traceBox S := by
  intro C hc
  have hs := hc
  refine ⟨hs.hull.symm, fun a ha b hb i ↦ hs.width hb ha i, ?_⟩
  intro θ hθ S
  have hf := hs.tilted θ (by
    intro a ha b hb q hq
    obtain ⟨g,c,hg⟩ := hθ
    have ht : a + b - q ∈ W := by
      simp only [W, Set.mem_ofPred_eq, Pi.add_apply, Pi.sub_apply] at ha hb hq ⊢
      omega
    rw [hg a ha, hg b hb, hg q hq, hg _ ht, map_sub, map_add]
    abel)
  let M := C.domain.filter fun a ↦ ∀ b ∈ C.domain, (traceCost C a : ℝ) - θ a ≤ traceCost C b - θ b
  have he : S = (M : Set Triple) := by ext a; simp [S, M]
  rw [he]
  exact hf.hull.symm

/-- Lemma 4.6. The two optional endpoint arrays for a family of intervals. -/
structure Bounds (ι : Type) where
  lo : ι → Option ℤ
  hi : ι → Option ℤ

/-- Lemma 4.6. Additional intervals for trace coordinates and potentials use
separate arrays of lower and upper endpoints, as in Appendix J. -/
def Bounds.input {r : ℕ} (B : Bounds (Fin r)) : Value := .pair (.ends B.lo) (.ends B.hi)

/-- Lemma 4.6. The same integral intervals apply to integral points and LP averages. -/
def Bounds.holds {ι : Type} (B : Bounds ι) (x : ι → ℝ) :=
  RealIntervals B.lo B.hi x

/-- Section 4.3. A point before enforcing the linking equations. The table variables give
the mean trace and expected cost of a probability distribution over the restricted domain. -/
structure RelaxationPoint (n e k : ℕ) where
  x : Vec ℝ e
  φ : Vec ℝ n
  q : Fin k → Vec ℝ 3
  price : Vec ℝ k

/-- Section 4.3. P includes arc or difference bounds and, for potentials, the anchor. -/
def ProductDomain (P : TableGraph G n e k) (mode : Problem n) (B : Bounds (Fin n))
    (J : Fin k → Bounds (Fin 3)) (z : RelaxationPoint n e k) :=
  intVec ℝ P.lo ≤ z.x ∧ z.x ≤ intVec ℝ P.hi ∧
  (match mode with
   | .inl _ => z.φ = 0
   | .inr a => z.φ a = 0 ∧ B.holds z.φ ∧ ∀ i, z.x i = z.φ (P.D.head i) - z.φ (P.D.tail i)) ∧
  ∀ j, (z.q j, z.price j) ∈ convexHull ℝ
    ((fun q ↦ (intVec ℝ q, (traceCost (P.table j) q : ℝ))) ''
      {q | q ∈ (P.table j).domain ∧ (J j).holds (intVec ℝ q)})

/-- Section 4.3. Prices on balances or terminal differences. Only the relevant array is used. -/
abbrev Prices (n k : ℕ) := Vec ℝ n × (Fin k → Vec ℝ 3)

/-- Equation (4.3). Lagrangian with the multiplier of b − Dy − ∑ Dⱼqⱼ. -/
def tilted (P : TableGraph G n e k) (mode : Problem n) (π : Prices n k)
    (z : RelaxationPoint n e k) : ℝ :=
  ratVec ℝ P.price.val ⬝ᵥ z.x + (∑ j, z.price j) +
  match mode with
  | .inl b => π.1 ⬝ᵥ intVec ℝ b -
      (∑ i, (π.1 (P.D.tail i) - π.1 (P.D.head i)) * z.x i) -
      ∑ j, ∑ a, π.1 (P.terminals j a) * z.q j a
  | .inr _ => ∑ j, ∑ a, π.2 j a *
      (z.φ (P.terminals j (a-1)) - z.φ (P.terminals j a) - z.q j a)

/-- Section 4.3. Equality of a linked primal cost with the dual lower bound. Testing all
multipliers for zero correction expresses exactly the linking equations. -/
def PrimalDual (P : TableGraph G n e k) (mode : Problem n) (B : Bounds (Fin n))
    (J : Fin k → Bounds (Fin 3)) (z : RelaxationPoint n e k) (π : Prices n k) :=
  ProductDomain P mode B J z ∧ (∀ σ, tilted P mode σ z = tilted P mode 0 z) ∧
    ∀ w, ProductDomain P mode B J w → tilted P mode 0 z ≤ tilted P mode π w

/-- Lemma 4.6. Extra intervals imposed on integral assignments. -/
def Restricted (P : TableGraph G n e k) (mode : Problem n) (B : Bounds (Fin n))
    (J : Fin k → Bounds (Fin 3)) (φ : Vec ℤ n) (X : TableAssignment G e k) :=
  Ordinary P mode φ X ∧ (mode.isRight → B.holds (intVec ℝ φ)) ∧
    ∀ j, (J j).holds (intVec ℝ (X.q j))

/-- Lemma 4.6. The input contains the graph, trace intervals and prescribed balances. -/
def flowInput (g : Fin (Fintype.card G) ≃ G) (P : TableGraph G n e k)
    (J : Fin k → Bounds (Fin 3)) (b : Vec ℤ n) : Value :=
  .pair (P.input g) (.pair (.vec k fun j ↦ (J j).input) (.integerVector b))

/-- Lemma 4.6. For potentials the last fields are the anchor and the vertex bounds. -/
def potentialInput (g : Fin (Fintype.card G) ≃ G) (P : TableGraph G n e k)
    (J : Fin k → Bounds (Fin 3)) (a : Fin n) (B : Bounds (Fin n)) : Value :=
  .pair (P.input g) (.pair (.vec k fun j ↦ (J j).input) (.pair (.idx a.val) B.input))

/-- Lemma 4.6. The first bit says whether the price is zero. In that case the unused
field is a bit, so even the empty graph needs no rational register. Otherwise the
payload gives the explicit fractions for the scalar or vector. -/
def priceReply {r : ℕ} (u : Fractions r) : Value :=
  if u.val = 0 then .pair (.bit true) (.bit false) else .pair (.bit false) (.fractions u)

/-- Lemma 4.6. Send only multipliers of the linking equations in use. The flow assignment
lists the arc counts. The potential assignment omits its fixed zero at the anchor. -/
def ordinaryOutput (g : Fin (Fintype.card G) ≃ G) (mode : Problem n)
    (φ : Vec ℤ n) (X : TableAssignment G e k) (c : Fractions 1)
    (u : Fractions n) (v : Fin k → Fractions 3) : Value :=
  match mode with
  | .inl _ => .pair (tableOutput g X.x X) (.pair (priceReply c) (priceReply u))
  | .inr a =>
    -- Reinsert zero at the input anchor a to obtain the whole potential.
    let y := (List.ofFn φ).eraseIdx a.val
    .pair (tableOutput g y.get X) (.pair (priceReply c) (.vec k fun j ↦ priceReply (v j)))

/-- Lemma 4.6. A successful assignment attains the dual bound and remains optimal
under any choice of minimizing labels. Only the relevant component of π enters tilted. -/
def OrdinaryReply (g : Fin (Fintype.card G) ≃ G) (P : TableGraph G n e k)
    (mode : Problem n) (B : Bounds (Fin n)) (J : Fin k → Bounds (Fin 3)) (out : Value) :=
  let F := Restricted P mode B J
  (out = noResult ∧ ¬∃ φ X, F φ X) ∨
    ∃ φ X, ∃ (c : Fractions 1) (u : Fractions n) (v : Fin k → Fractions 3),
      F φ X ∧ c.val 0 = P.cost X ∧ out = withResult (ordinaryOutput g mode φ X c u v) ∧
      PrimalDual P mode B J
        ⟨intVec ℝ X.x, intVec ℝ φ, fun j ↦ intVec ℝ (X.q j), ratVec ℝ X.c⟩
        (ratVec ℝ u.val, fun j ↦ ratVec ℝ (v j).val) ∧
      (∀ ψ Y, F ψ Y → P.cost X ≤ P.cost Y) ∧
      ∀ Y, F φ Y → Y.x = X.x → Y.q = X.q →
        (∀ j, Y.c j = traceCost (P.table j) (X.q j)) → P.cost Y = P.cost X

/-! ### Selecting the ordinary and table parts of the optimal face

The ordinary coordinates use the active bounds of a relative interior
optimum. For each table, interpolation fills the box of minimum tilted
traces. Convexity puts the primal mean in that same box.
-/

namespace DualIntervals

open Finset
variable {I : Type}

private def slack (B : Bounds I) (x : I → ℝ) : I ⊕ I → ℝ
  | .inl i => match B.lo i with
    | none => 0
    | some a => x i - a
  | .inr i => match B.hi i with
    | none => 0
    | some a => a - x i

private theorem nonneg (B : Bounds I) (x : I → ℝ) :
    (∀ i, 0 ≤ slack B x i) ↔ B.holds x := by
  constructor
  · intro h
    exact ⟨fun i a ha ↦ by simpa [slack,ha] using h (.inl i),
      fun i a ha ↦ by simpa [slack,ha] using h (.inr i)⟩
  · rintro ⟨hl,hu⟩ (i|i)
    · cases ha : B.lo i with
      | none => simp [slack,ha]
      | some a => simpa [slack,ha] using hl i a ha
    · cases ha : B.hi i with
      | none => simp [slack,ha]
      | some a => simpa [slack,ha] using hu i a ha

private theorem linear_slack (B : Bounds I) (x y : I → ℝ) (t : ℝ) (i) :
    slack B ((1-t) • x + t • y) i = (1-t) * slack B x i + t * slack B y i := by
  rcases i with i|i
  · cases h : B.lo i <;> simp [slack,h]; ring
  · cases h : B.hi i <;> simp [slack,h]; ring

private theorem lock (B : Bounds I) (x : I → ℝ) :
    ∃ L : Bounds I, ∀ y, L.holds y ↔ ∀ i, slack B x i = 0 → slack B y i = 0 := by
  let active (i) := ∃ a : ℤ, (B.lo i = some a ∨ B.hi i = some a) ∧ x i = (a : ℝ)
  let endpt i := if h : active i then some (Classical.choose h) else none
  refine ⟨⟨endpt,endpt⟩,fun y ↦ ?_⟩
  have act (i) (ha : active i) : endpt i = some (Classical.choose ha) := by simp [endpt,ha]
  constructor
  · intro h
    have he (i) (ha : active i) : x i = y i :=
      (Classical.choose_spec ha).2.trans ((h.2 _ _ (act i ha)).antisymm (h.1 _ _ (act i ha))).symm
    rintro (i|i) hi
    · cases ha : B.lo i with
      | none => simp [slack,ha]
      | some a =>
        simp only [slack,ha,sub_eq_zero] at hi ⊢
        exact (he i ⟨a,Or.inl ha,hi⟩).symm.trans hi
    · cases ha : B.hi i with
      | none => simp [slack,ha]
      | some a =>
        simp only [slack,ha,sub_eq_zero] at hi ⊢
        exact hi.trans (he i ⟨a,Or.inr ha,hi.symm⟩)
  · intro h
    have aux (i) (a : ℤ) (he : (B.lo i = some a ∨ B.hi i = some a) ∧ x i = a) : y i = a := by
      obtain ⟨hl|hu,hx⟩ := he
      · simpa [slack,hl,sub_eq_zero] using h (.inl i) (by simp [slack,hl,hx])
      · symm
        simpa [slack,hu,sub_eq_zero] using h (.inr i) (by simp [slack,hu,hx])
    have eq (i a) (he : endpt i = some a) : y i = (a : ℝ) := by
      by_cases ha : active i
      · rw [act i ha,Option.some.injEq] at he
        subst a
        exact aux i _ (Classical.choose_spec ha)
      · simp [endpt,ha] at he
    exact ⟨fun i a hi ↦ (eq i a hi).ge,fun i a hi ↦ (eq i a hi).le⟩

variable (P : TableGraph G n e k) (m : Problem n) (B : Bounds (Fin n)) (π : Prices n k)

private def box : Bounds (Fin e) := ⟨some ∘ P.lo,some ∘ P.hi⟩

omit [AddCommGroup G] [Fintype G] in
private theorem box_holds (x : Vec ℝ e) :
    (box P).holds x ↔ intVec ℝ P.lo ≤ x ∧ x ≤ intVec ℝ P.hi := by
  simp [Bounds.holds,RealIntervals,box,Pi.le_def,intVec]

private def vertices : Bounds (Fin n) :=
  match m with
  | .inl _ => ⟨fun _ ↦ none,fun _ ↦ none⟩
  | .inr _ => B

private def equations (v : Vec ℝ e × Vec ℝ n) :=
  match m with
  | .inl _ => v.2 = 0
  | .inr a => v.2 a = 0 ∧ ∀ i, v.1 i = v.2 (P.D.head i) - v.2 (P.D.tail i)

private def base (v : Vec ℝ e × Vec ℝ n) : ℝ :=
  ratVec ℝ P.price.val ⬝ᵥ v.1 +
    match m with
    | .inl b => π.1 ⬝ᵥ intVec ℝ b -
        ∑ i, (π.1 (P.D.tail i) - π.1 (P.D.head i)) * v.1 i
    | .inr _ => ∑ j, ∑ a, π.2 j a *
        (v.2 (P.terminals j (a-1)) - v.2 (P.terminals j a))

private def fee (j : Fin k) (i : Fin 3) :=
  match m with
  | .inl _ => π.1 (P.terminals j i)
  | .inr _ => π.2 j i

private def term (j : Fin k) (q : Vec ℝ 3) (c : ℝ) := c - fee P m π j ⬝ᵥ q

omit [AddCommGroup G] [Fintype G] in
private theorem split (v : RelaxationPoint n e k) :
    tilted P m π v = base P m π (v.x,v.φ) + ∑ j, term P m π j (v.q j) (v.price j) := by
  cases m <;> simp [base,term,fee,tilted,dotProduct,mul_sub,sum_sub_distrib] <;> ring

private def OrdinaryPart (v : Vec ℝ e × Vec ℝ n) :=
  equations P m v ∧ (box P).holds v.1 ∧ (vertices m B).holds v.2

private def TablePart (J : Fin k → Bounds (Fin 3)) (j : Fin k) :=
  convexHull ℝ ((fun q ↦ (intVec ℝ q, (traceCost (P.table j) q : ℝ))) ''
    {q | q ∈ (P.table j).domain ∧ (J j).holds (intVec ℝ q)})

private theorem product_iff (J : Fin k → Bounds (Fin 3)) (z : RelaxationPoint n e k) :
    ProductDomain P m B J z ↔ OrdinaryPart P m B (z.x,z.φ) ∧
      ∀ j, (z.q j,z.price j) ∈ TablePart P J j := by
  unfold OrdinaryPart
  rw [box_holds]
  cases m <;> simp only [equations,vertices,ProductDomain,TablePart,Bounds.holds,RealIntervals]
  all_goals try simp
  all_goals tauto

omit [AddCommGroup G] [Fintype G] in
private theorem base_box (z : Vec ℝ e × Vec ℝ n) (hz : OrdinaryPart P m B z)
    (hm : ∀ v, OrdinaryPart P m B v → base P m π z ≤ base P m π v) :
    ∃ (U : Bounds (Fin e)) (V : Bounds (Fin n)), U.holds z.1 ∧ V.holds z.2 ∧
      ∀ v, OrdinaryPart P m B v → (base P m π v = base P m π z ↔ U.holds v.1 ∧ V.holds v.2) := by
  let s := fun v : Vec ℝ e × Vec ℝ n ↦ Sum.elim (slack (box P) v.1) (slack (vertices m B) v.2)
  have hs (v) : (∀ j, 0 ≤ s v j) ↔ (box P).holds v.1 ∧ (vertices m B).holds v.2 := by
    rw [Sum.forall,← nonneg,← nonneg]; rfl
  let mix := fun x y : Vec ℝ e × Vec ℝ n ↦ fun t : ℝ ↦ (1-t) • x + t • y
  have closed (x y) (t : ℝ) (hx : equations P m x) (hy : equations P m y) :
      equations P m (mix x y t) := by
    cases m with
    | inl b => simp only [equations] at hx hy; simp [equations,mix,hx,hy]
    | inr a =>
      simp only [equations] at hx hy ⊢
      refine ⟨by simp [mix,hx.1,hy.1],fun i ↦ ?_⟩
      simp [mix,hx.2,hy.2]; ring
  have sl (x y) (t : ℝ) (j) : s (mix x y t) j = (1-t) * s x j + t * s y j := by
    rcases j with j | j
    · exact linear_slack (box P) x.1 y.1 t j
    · exact linear_slack (vertices m B) x.2 y.2 t j
  have cost (x y) (t : ℝ) :
      base P m π (mix x y t) = (1-t)*base P m π x + t*base P m π y := by
    cases m <;> simp only [base,mix,Prod.fst_add,Prod.snd_add, Prod.smul_fst,Prod.smul_snd,
      dotProduct_add,dotProduct_smul,smul_eq_mul,Pi.add_apply,Pi.smul_apply]
    · simp only [mul_add,mul_left_comm (_ - _) (1-t),mul_left_comm (_ - _) t,
        sum_add_distrib,← mul_sum]; ring
    · simp only [show ∀ a b c d : ℝ, (1-t)*a + t*b - ((1-t)*c + t*d) =
          (1-t)*(a-c) + t*(b-d) from by intros;ring, mul_add,
        mul_left_comm (π.2 _ _) (1-t),mul_left_comm (π.2 _ _) t,
        sum_add_distrib,← mul_sum]; ring
  obtain ⟨x,hx⟩ := optimal_coordinates (equations P m) s (base P m π) mix closed sl cost
    z hz.1 ((hs z).mpr hz.2) (fun v hv h ↦ hm v ⟨hv,(hs v).mp h⟩)
  obtain ⟨U,hu⟩ := lock (box P) x.1
  obtain ⟨V,hv⟩ := lock (vertices m B) x.2
  have eq (y) (hy : OrdinaryPart P m B y) :
      base P m π y = base P m π z ↔ U.holds y.1 ∧ V.holds y.2 := by
    rw [hu,hv,hx y hy.1 ((hs y).mpr hy.2)]
    simp only [Sum.forall,s,Sum.elim_inl,Sum.elim_inr]
  exact ⟨U,V,((eq z hz).mp rfl).1,((eq z hz).mp rfl).2,eq⟩

private theorem controls (L : Bounds (Fin 3)) (r : Vec ℝ 3) (b : ℝ) :
    Convex ℝ {z : Vec ℝ 3 × ℝ | b ≤ z.2 - r ⬝ᵥ z.1 ∧
      (z.2 - r ⬝ᵥ z.1 = b → L.holds z.1)} := by
  rintro x ⟨hx,hx'⟩ y ⟨hy,hy'⟩ u v hu hv he
  by_cases hu₀ : u = 0
  · rw [hu₀,zero_add] at he
    rw [hu₀,he,zero_smul,one_smul,zero_add]
    exact ⟨hy,hy'⟩
  by_cases hv₀ : v = 0
  · rw [hv₀,add_zero] at he
    rw [hv₀,he,zero_smul,one_smul,add_zero]
    exact ⟨hx,hx'⟩
  simp only [Set.mem_ofPred_eq,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
    dotProduct_add,dotProduct_smul,smul_eq_mul]
  have hu' := mul_le_mul_of_nonneg_left hx hu
  have hv' := mul_le_mul_of_nonneg_left hy hv
  have hb := congrArg (fun z ↦ z*b) he
  refine ⟨by nlinarith,fun h ↦ ?_⟩
  have ax := hx' (by
    by_contra! hn
    nlinarith [mul_lt_mul_of_pos_left (lt_of_le_of_ne hx (Ne.symm hn)) (lt_of_le_of_ne hu (Ne.symm hu₀))])
  have ay := hy' (by
    by_contra! hn
    nlinarith [mul_lt_mul_of_pos_left (lt_of_le_of_ne hy (Ne.symm hn)) (lt_of_le_of_ne hv (Ne.symm hv₀))])
  constructor
  · intro i a ha
    rw [Pi.add_apply,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
    nlinarith [mul_le_mul_of_nonneg_left (ax.1 i a ha) hu,
      mul_le_mul_of_nonneg_left (ay.1 i a ha) hv,congrArg (fun t ↦ t*(a : ℝ)) he]
  · intro i a ha
    rw [Pi.add_apply,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
    nlinarith [mul_le_mul_of_nonneg_left (ax.2 i a ha) hu,
      mul_le_mul_of_nonneg_left (ay.2 i a ha) hv,congrArg (fun t ↦ t*(a : ℝ)) he]

omit [AddCommGroup G] [Fintype G] in
private theorem intervalsFromDual_aux_attained (T : Table G) (J : Bounds (Fin 3))
    (r : Vec ℝ 3) (x : Vec ℝ 3) (c : ℝ)
    (hx : (x,c) ∈ convexHull ℝ ((fun q ↦ (intVec ℝ q, (traceCost T q : ℝ))) ''
      {q | q ∈ T.domain ∧ J.holds (intVec ℝ q)}))
    (hl : ∀ q ∈ T.domain, J.holds (intVec ℝ q) →
      c - r ⬝ᵥ x ≤ traceCost T q - r ⬝ᵥ intVec ℝ q) :
    let M := T.domain.filter fun q ↦ J.holds (intVec ℝ q) ∧
      traceCost T q - r ⬝ᵥ intVec ℝ q = c - r ⬝ᵥ x
    M.Nonempty := by
  dsimp only
  let b := c - r ⬝ᵥ x
  let f (q : Triple) : ℝ := traceCost T q - r ⬝ᵥ intVec ℝ q
  let M := T.domain.filter fun q ↦ J.holds (intVec ℝ q) ∧ f q = b
  have hn : M.Nonempty := by
    by_contra h
    have hc : Convex ℝ {y : Vec ℝ 3 × ℝ | b < y.2 - r ⬝ᵥ y.1} := by
      intro u hu v hv a d ha hd e
      simp only [Set.mem_ofPred_eq] at hu hv ⊢
      simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
        dotProduct_add,dotProduct_smul,smul_eq_mul]
      rcases ha.eq_or_lt with h₀ | h₀
      · rw [← h₀,zero_add] at e
        simp only [← h₀,e,one_mul,zero_mul,zero_add]
        exact hv
      nlinarith [mul_lt_mul_of_pos_left hu h₀,mul_le_mul_of_nonneg_left hv.le hd,
        congrArg (fun t ↦ t*b) e]
    have hh : b < b := convexHull_min (by
      rintro _ ⟨q,⟨hq,hj⟩,rfl⟩
      exact lt_of_le_of_ne (hl q hq hj)
        (fun he ↦ h ⟨q,mem_filter.mpr ⟨hq,hj,he.symm⟩⟩)) hc hx
    exact (lt_irrefl _ hh)
  exact hn

private theorem terminal_sum {a : ℕ} (r : Vec ℝ n) (v : Fin a → Fin n) (x : Vec ℤ a) :
    r ⬝ᵥ intVec ℝ (contribution v x) = ∑ i, r (v i) * (x i : ℝ) := by
  simp only [dotProduct,intVec,contribution,Int.cast_sum,Finset.mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [sum_eq_single (v i)]
  · simp
  · intro b _ hb; simp [Ne.symm hb]
  · simp

omit [AddCommGroup G] [Fintype G] in
private theorem balance (b : Vec ℤ n) (X : TableAssignment G e k) (h : FlowBalance P b X.x X.q) :
    π.1 ⬝ᵥ intVec ℝ b =
      (∑ i, (π.1 (P.D.tail i) - π.1 (P.D.head i)) * intVec ℝ X.x i) +
      ∑ j, ∑ a, π.1 (P.terminals j a) * intVec ℝ (X.q j) a := by
  have he : intVec ℝ b =
      intVec ℝ (contribution P.D.tail X.x) - intVec ℝ (contribution P.D.head X.x) +
      ∑ j, intVec ℝ (contribution (P.terminals j) (X.q j)) := by
    rw [← h, ArcEndpoints.outflow]
    ext i
    simp [intVec,Finset.sum_apply]
  rw [he,dotProduct_add,dotProduct_sub,dotProduct_sum]
  simp only [terminal_sum,intVec,sub_mul,sum_sub_distrib]

private def point (φ : Vec ℤ n) (X : TableAssignment G e k) : RelaxationPoint n e k :=
  ⟨intVec ℝ X.x,intVec ℝ φ,fun j ↦ intVec ℝ (X.q j),
    fun j ↦ traceCost (P.table j) (X.q j)⟩

private theorem point_value (φ : Vec ℤ n) (X : TableAssignment G e k) (h : Ordinary P m φ X) :
    tilted P m π (point P φ X) =
      ((evaluate P.price.val X.x + ∑ j, traceCost (P.table j) (X.q j) : ℚ) : ℝ) := by
  have he : ratVec ℝ P.price.val ⬝ᵥ intVec ℝ X.x =
      ((evaluate P.price.val X.x : ℚ) : ℝ) := by
    simp only [dotProduct,ratVec,intVec,evaluate,zsmul_eq_mul,Rat.cast_sum,
      Rat.cast_mul,Rat.cast_intCast]
    exact sum_congr rfl fun i _ ↦ mul_comm _ _
  cases m with
  | inl b =>
    simp only [tilted,point,he,balance P π b X h.1.2,Rat.cast_add,Rat.cast_sum]
    ring
  | inr a =>
    have hq (j : Fin k) (i : Fin 3) :
        intVec ℝ φ (P.terminals j (i-1)) - intVec ℝ φ (P.terminals j i) -
          intVec ℝ (X.q j) i = 0 := by
      rw [h.1.2.2]; simp [intVec,Q]
    simp only [tilted,point,hq,he,mul_zero,sum_const_zero,add_zero,Rat.cast_add,Rat.cast_sum]

private theorem point_part (J : Fin k → Bounds (Fin 3)) (φ : Vec ℤ n)
    (X : TableAssignment G e k) (h : Restricted P m B J φ X) :
    OrdinaryPart P m B ((point P φ X).x,(point P φ X).φ) := by
  rw [OrdinaryPart,box_holds]
  refine ⟨?_,⟨fun i ↦ ?_, fun i ↦ ?_⟩,?_⟩
  · cases m with
    | inl b => simp [equations,point,h.1.1.1]; rfl
    | inr a =>
      refine ⟨by simp [point,intVec,h.1.1.1],fun i ↦ ?_⟩
      simp [point,intVec,h.1.1.2.1]
  · change (P.lo i : ℝ) ≤ (X.x i : ℝ)
    exact_mod_cast h.1.2.1 i
  · change (X.x i : ℝ) ≤ (P.hi i : ℝ)
    exact_mod_cast h.1.2.2.1 i
  · cases m with
    | inl b => simp [vertices,Bounds.holds,RealIntervals]
    | inr a => exact h.2.1 rfl

variable (J : Fin k → Bounds (Fin 3)) (z : RelaxationPoint n e k)

private theorem min_base (hz : PrimalDual P m B J z π) :
    ∀ v, OrdinaryPart P m B v → base P m π (z.x,z.φ) ≤ base P m π v := by
  intro v hv
  let y := {z with x := v.1, φ := v.2}
  have hh := hz.2.2 y ((product_iff P m B J y).mpr
    ⟨hv,((product_iff P m B J z).mp hz.1).2⟩)
  rw [← hz.2.1 π,split,split] at hh
  exact le_of_add_le_add_right hh

private theorem min_table (hz : PrimalDual P m B J z π) (j : Fin k) :
    ∀ q ∈ (P.table j).domain, (J j).holds (intVec ℝ q) →
      term P m π j (z.q j) (z.price j) ≤
        term P m π j (intVec ℝ q) (traceCost (P.table j) q) := by
  intro q hq hj
  let v := {z with q := Function.update z.q j (intVec ℝ q),
                   price := Function.update z.price j (traceCost (P.table j) q)}
  let a (w : RelaxationPoint n e k) i := term P m π i (w.q i) (w.price i)
  have hv : ProductDomain P m B J v := by
    refine ⟨hz.1.1,hz.1.2.1,hz.1.2.2.1,?_⟩
    intro l
    by_cases hlj : l = j
    · subst l
      simp only [v, Function.update_self]
      exact subset_convexHull ℝ _ ⟨q,⟨hq,hj⟩,rfl⟩
    · simpa [v, hlj] using hz.1.2.2.2 l
  have hl := hz.2.2 v hv
  rw [← hz.2.1 π, split,split] at hl
  have he : ∑ i, a z i ≤ ∑ i, a v i := le_of_add_le_add_left hl
  rw [← add_sum_erase _ _ (mem_univ j),← add_sum_erase _ (a v) (mem_univ j)] at he
  have hsame : ∑ i ∈ univ.erase j, a v i = ∑ i ∈ univ.erase j, a z i := by
    apply sum_congr rfl
    intro i hi
    simp [a,v,(mem_erase.mp hi).1]
  rw [hsame,add_le_add_iff_right] at he
  simpa [a,v] using he

end DualIntervals

namespace DualIntervals

private theorem intervalsFromDual_aux_equality (P : TableGraph G n e k) (m : Problem n)
    (B : Bounds (Fin n)) (J : Fin k → Bounds (Fin 3)) (z : RelaxationPoint n e k)
    (π : Prices n k) (hz : PrimalDual P m B J z π)
    (U : Bounds (Fin e)) (V : Bounds (Fin n)) (W' : Fin k → Bounds (Fin 3))
    (he : ∀ v, OrdinaryPart P m B v →
      (base P m π v = base P m π (z.x,z.φ) ↔ U.holds v.1 ∧ V.holds v.2))
    (he' : ∀ j, ∀ q ∈ (P.table j).domain, (J j).holds (intVec ℝ q) →
      (term P m π j (intVec ℝ q) (traceCost (P.table j) q) =
        term P m π j (z.q j) (z.price j) ↔ (W' j).holds (intVec ℝ q))) :
    ∀ φ X, Restricted P m B J φ X →
      (((evaluate P.price.val X.x + ∑ j, traceCost (P.table j) (X.q j) : ℚ) : ℝ) =
        tilted P m 0 z ↔ U.holds (intVec ℝ X.x) ∧ V.holds (intVec ℝ φ) ∧
        ∀ j, (W' j).holds (intVec ℝ (X.q j))) := by
  have hmin := min_base P m B π J z hz
  have htable := min_table P m B π J z hz
  intro φ X hX
  let v := point P φ X
  have hv' := point_part P m B J φ X hX
  have heq := he (v.x,v.φ) hv'
  have hbase := hmin (v.x,v.φ) hv'
  let b := fun j ↦ term P m π j (v.q j) (v.price j) - term P m π j (z.q j) (z.price j)
  have hb (j) : 0 ≤ b j := sub_nonneg.mpr
    (htable j _ (hX.1.2.2.2 j).mem (hX.2.2 j))
  have hi (j) : b j = 0 ↔ (W' j).holds (intVec ℝ (X.q j)) :=
    sub_eq_zero.trans (he' j _ (hX.1.2.2.2 j).mem (hX.2.2 j))
  rw [← point_value P m π φ X hX.1, ← hz.2.1 π]
  change tilted P m π v = tilted P m π z ↔ _
  rw [DualIntervals.split,DualIntervals.split]
  have hh : ∑ j, b j =
      (∑ j, term P m π j (v.q j) (v.price j)) - ∑ j, term P m π j (z.q j) (z.price j) :=
    Finset.sum_sub_distrib _ _
  constructor
  · intro h
    have hn : 0 ≤ ∑ j, b j := Finset.sum_nonneg fun j _ ↦ hb j
    have hzero : ∑ j, b j = 0 := by linarith
    obtain ⟨hu',hv''⟩ := heq.mp (by linarith)
    exact ⟨hu',hv'',fun j ↦ (hi j).mp
      ((Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ hb j)).mp hzero j (Finset.mem_univ j))⟩
  · rintro ⟨hu',hv'',hw'⟩
    have hzero : ∑ j, b j = 0 := Finset.sum_eq_zero fun j _ ↦ (hi j).mpr (hw' j)
    have heq' := heq.mpr ⟨hu',hv''⟩
    linarith

end DualIntervals

/-- Claim 4.A. The integral objective uses the minimum cost at each chosen trace,
independently of the labels witnessing membership in the domain. -/
def integralCost (P : TableGraph G n e k) (X : TableAssignment G e k) : ℝ :=
  ((evaluate P.price.val X.x + ∑ j, traceCost (P.table j) (X.q j) : ℚ) : ℝ)

/-- Claim 4.A. Test the tightened arc or difference, potential and trace intervals. -/
def Tight (U : Bounds (Fin e)) (V : Bounds (Fin n)) (W' : Fin k → Bounds (Fin 3))
    (x : Vec ℝ e) (φ : Vec ℝ n) (q : Fin k → Vec ℝ 3) :=
  U.holds x ∧ V.holds φ ∧ ∀ j, (W' j).holds (q j)

/-- Claim 4.A. Apply all three tests to an integral assignment. -/
def TightIntegral (U : Bounds (Fin e)) (V : Bounds (Fin n)) (W' : Fin k → Bounds (Fin 3))
    (φ : Vec ℤ n) (X : TableAssignment G e k) :=
  Tight U V W' (intVec ℝ X.x) (intVec ℝ φ) (fun j ↦ intVec ℝ (X.q j))

/-- Section 4.3. Restrict Ω to the supplied trace intervals before minimizing. -/
def restrictedDomain (T : Table G) (J : Bounds (Fin 3)) : Set Triple :=
  {q | q ∈ T.domain ∧ J.holds (intVec ℝ q)}

/-- Equation (4.3). The minimizing domain Ωⱼ* consists of the restricted traces
minimizing fⱼ(q) − πᵀDⱼq. The two modes use different linking equations. -/
def tiltedDomain (P : TableGraph G n e k) (mode : Problem n)
    (J : Fin k → Bounds (Fin 3)) (π : Prices n k) (j : Fin k) : Set Triple :=
  let price := match mode with
    | .inl _ => fun i ↦ π.1 (P.terminals j i)
    | .inr _ => π.2 j
  let cost := fun q ↦ (traceCost (P.table j) q : ℝ) - price ⬝ᵥ intVec ℝ q
  {q | IsMinOn cost (restrictedDomain (P.table j) (J j)) q ∧
    q ∈ restrictedDomain (P.table j) (J j)}

/-- Claim 4.A and (4.3). The zero-sum integer points of each refined trace box
are exactly the minimizers Ωⱼ* of the tilted cost in the restricted table. -/
def TiltedTraceBoxes (P : TableGraph G n e k) (mode : Problem n) (J : Fin k → Bounds (Fin 3))
    (π : Prices n k) (W' : Fin k → Bounds (Fin 3)) :=
  ∀ j, ∀ q ∈ W, ((W' j).holds (intVec ℝ q) ↔ q ∈ tiltedDomain P mode J π j)

/-- Claim 4.A. Among restricted integral assignments, the refined intervals
select exactly those attaining the LP value at z. -/
def IntegralOptima (P : TableGraph G n e k) (mode : Problem n) (B : Bounds (Fin n))
    (J : Fin k → Bounds (Fin 3)) (z : RelaxationPoint n e k)
    (U : Bounds (Fin e)) (V : Bounds (Fin n)) (W' : Fin k → Bounds (Fin 3)) :=
  ∀ φ X, Restricted P mode B J φ X →
    (integralCost P X = tilted P mode 0 z ↔ TightIntegral U V W' φ X)

/-- Claim 4.A. Tighten the intervals while keeping the given optimum z.
The new boxes describe both the tilted traces and the integral LP optima. -/
def SelectsOptima (P : TableGraph G n e k) (mode : Problem n) (B : Bounds (Fin n))
    (J : Fin k → Bounds (Fin 3)) (z : RelaxationPoint n e k) (π : Prices n k)
    (U : Bounds (Fin e)) (V : Bounds (Fin n)) (W' : Fin k → Bounds (Fin 3)) :=
  Tight U V W' z.x z.φ z.q ∧
  (∀ x, U.holds x → intVec ℝ P.lo ≤ x ∧ x ≤ intVec ℝ P.hi) ∧
  (mode.isRight → ∀ φ, V.holds φ → B.holds φ) ∧
  (∀ j q, (W' j).holds q → (J j).holds q) ∧
  TiltedTraceBoxes P mode J π W' ∧
  IntegralOptima P mode B J z U V W'

/-- Claim 4.A. Explicit rational primal data (including expected costs) and linking
multipliers. Computing any further interval multipliers is charged to the program. -/
structure RationalPair (n e k : ℕ) where
  x : Fractions e
  φ : Fractions n
  mean : Fin k → Fractions 3
  price : Fractions k
  balance : Fractions n
  terminal : Fin k → Fractions 3

/-- Claim 4.A. View the represented LP point in the real relaxation. -/
def RationalPair.point (a : RationalPair n e k) : RelaxationPoint n e k :=
  ⟨ratVec ℝ a.x.val, ratVec ℝ a.φ.val, fun j ↦ ratVec ℝ (a.mean j).val, ratVec ℝ a.price.val⟩

/-- Claim 4.A. The flow and potential multipliers occupy separate arrays. -/
def RationalPair.prices (a : RationalPair n e k) : Prices n k :=
  (ratVec ℝ a.balance.val, fun j ↦ ratVec ℝ (a.terminal j).val)

/-- Claim 4.A. The mode bit distinguishes the two inputs of Lemma 4.6. The remaining
fields are the primal arrays and the prices in the order of RationalPair. -/
def tighteningInput (g : Fin (Fintype.card G) ≃ G) (P : TableGraph G n e k)
    (mode : Problem n) (B : Bounds (Fin n)) (J : Fin k → Bounds (Fin 3))
    (a : RationalPair n e k) : Value :=
  let problem := match mode with
    | .inl b => Value.pair (.bit false) (flowInput g P J b)
    | .inr v => Value.pair (.bit true) (potentialInput g P J v B)
  let primal := Value.pair (.fractions a.x) (.pair (.fractions a.φ)
    (.pair (.vec k fun j ↦ .fractions (a.mean j)) (.fractions a.price)))
  .pair problem (.pair primal (.pair (.fractions a.balance)
    (.vec k fun j ↦ .fractions (a.terminal j))))

/-- Claim 4.A. Return the actual intersections with the original intervals. Flows have
no extra potential constraints. Each output contains both arrays of integral endpoints. -/
def RefinedIntervals (P : TableGraph G n e k) (mode : Problem n) (B : Bounds (Fin n))
    (J : Fin k → Bounds (Fin 3)) (z : RelaxationPoint n e k) (π : Prices n k) (out : Value) :=
  ∃ (U : Bounds (Fin e)) (V : Bounds (Fin n)) (W' : Fin k → Bounds (Fin 3)),
    out = .pair U.input (.pair V.input (.vec k fun j ↦ (W' j).input)) ∧
    SelectsOptima P mode B J z π U V W'

namespace DualIntervals

open Finset

private def intervalsFromDual_aux_closed {r : ℕ} (lo hi : Vec ℤ r) : Bounds (Fin r) :=
  ⟨some ∘ lo,some ∘ hi⟩

private theorem intervalsFromDual_aux_closed_iff {r : ℕ} {lo hi : Vec ℤ r} {y : Vec ℝ r} :
    (intervalsFromDual_aux_closed lo hi).holds y ↔ intVec ℝ lo ≤ y ∧ y ≤ intVec ℝ hi := by
  simp [intervalsFromDual_aux_closed,Bounds.holds,RealIntervals,intVec,Pi.le_def]

private def intervalsFromDual_aux_lower (T : Table G) (J : Bounds (Fin 3))
    (r : Vec ℝ 3) (b : ℝ) (i : Fin T.size) :=
  J.holds (intVec ℝ (T.row i).q) ∧
    ((T.row i).c : ℝ) - r ⬝ᵥ intVec ℝ (T.row i).q = b

private def intervalsFromDual_aux_extrema (T : Table G) (J : Bounds (Fin 3))
    (r : Vec ℝ 3) (b : ℝ) (l u : Triple) :=
  let S := intervalsFromDual_aux_lower T J r b
  (∀ i, S i → l ≤ (T.row i).q ∧ (T.row i).q ≤ u) ∧
  ∀ a, (∃ i, S i ∧ (T.row i).q a = l a) ∧ ∃ i, S i ∧ (T.row i).q a = u a

variable (P : TableGraph G n e k) (m : Problem n) (B : Bounds (Fin n))
  (J : Fin k → Bounds (Fin 3)) (z : RelaxationPoint n e k) (π : Prices n k)

private def intervalsFromDual_aux_trace (j : Fin k) (l u : Triple) :=
  let L := intervalsFromDual_aux_closed l u
  L.holds (z.q j) ∧ (∀ x, L.holds x → (J j).holds x) ∧
  (∀ q ∈ W, L.holds (intVec ℝ q) ↔ q ∈ tiltedDomain P m J π j) ∧
  (∀ q ∈ (P.table j).domain, (J j).holds (intVec ℝ q) →
      (term P m π j (intVec ℝ q) (traceCost (P.table j) q) =
        term P m π j (z.q j) (z.price j) ↔ L.holds (intVec ℝ q))) ∧
  intervalsFromDual_aux_extrema (P.table j) (J j) (fee P m π j)
    (term P m π j (z.q j) (z.price j)) l u

/-- Restriction leaves the cheapest label at each surviving trace unchanged. -/
private theorem intervalsFromDual_aux_restrict (T : Table G) (D : Bounds (Fin 3))
    (ht : T.Splitting) {w : Triple} (hw : w ∈ T.domain) (hd : D.holds (intVec ℝ w)) :
    ∃ U : Table G, U.Splitting ∧
      (∀ q, q ∈ U.domain ↔ q ∈ T.domain ∧ D.holds (intVec ℝ q)) ∧
      ∀ q ∈ U.domain, traceCost U q = traceCost T q := by
  let R := {i : Fin T.size // D.holds (intVec ℝ (T.row i).q)}
  have hn : Nonempty R := by
    obtain ⟨_,i,hi⟩ := Table.cost_mem hw
    exact ⟨⟨i,by rw [hi]; exact hd⟩⟩
  let E := (Fintype.equivFin R).symm
  let U : Table G :=
    { size := Fintype.card R
      nonempty := Fintype.card_pos
      row := fun i ↦ T.row (E i).val
      valid := fun _ ↦ T.valid _
      distinct := fun _ _ h ↦ E.injective (Subtype.ext (T.distinct h)) }
  have offer (q h c) : U.offers q h c ↔ D.holds (intVec ℝ q) ∧ T.offers q h c := by
    constructor
    · rintro ⟨i,he⟩
      change T.row (E i).val = _ at he
      exact ⟨by simpa only [he] using (E i).property,_,he⟩
    · rintro ⟨hj,i,hi⟩
      let a : R := ⟨i,by rw [hi]; exact hj⟩
      exact ⟨E.symm a,by change T.row (E (E.symm a)).val = _; rw [Equiv.apply_symm_apply]; exact hi⟩
  have dom (q) : q ∈ U.domain ↔ q ∈ T.domain ∧ D.holds (intVec ℝ q) := by
    rw [Table.mem_iff,Table.mem_iff]
    simp only [offer]
    aesop
  refine ⟨U,?_,dom,?_⟩
  · let lo : Triple := fun i ↦ (D.lo i).getD (w i - T.domain.card)
    let hi : Triple := fun i ↦ (D.hi i).getD (w i + T.domain.card)
    have mem (q) (hq : q ∈ T.domain) : D.holds (intVec ℝ q) ↔ lo ≤ q ∧ q ≤ hi := by
      have width := (traceBoxes T ht).2.1 q hq w hw
      unfold Bounds.holds RealIntervals
      simp only [Pi.le_def]
      apply and_congr <;> apply forall_congr' <;> intro i <;> specialize width i
      · cases e : D.lo i <;> simp [lo,e,intVec]; omega
      · cases e : D.hi i <;> simp [hi,e,intVec]; omega
    have zero {A : Type} [AddCommGroup A] : AffineTrace (0 : Triple → A) :=
      ⟨0,0,by simp⟩
    apply ((splittingAndInterpolation T).2 ht).2.2 lo hi 0 0 0 U (by simp [W]) zero zero
    intro q h c
    rw [offer]
    simp only [Pi.zero_apply,sub_zero,add_zero]
    constructor
    · rintro ⟨hj,ho⟩
      exact ⟨q,((mem _ ho.mem).mp hj).1,((mem _ ho.mem).mp hj).2,rfl,ho⟩
    · rintro ⟨v,hl,hu,rfl,ho⟩
      exact ⟨(mem _ ho.mem).mpr ⟨hl,hu⟩,ho⟩
  · intro q hq
    obtain ⟨hq',hj⟩ := (dom q).mp hq
    obtain ⟨_,ha⟩ := Table.cost_mem hq
    obtain ⟨_,hb⟩ := Table.cost_mem hq'
    exact le_antisymm ((offer _ _ _).mpr ⟨hj,hb⟩).cost_le ((offer _ _ _).mp ha).2.cost_le

private theorem intervalsFromDual_aux_hull (T : Table G) (D : Bounds (Fin 3))
    (ht : T.Splitting) (r : Vec ℝ 3) (b : ℝ)
    (hl : ∀ q ∈ T.domain, D.holds (intVec ℝ q) → b ≤ traceCost T q - r ⬝ᵥ intVec ℝ q)
    (M : Finset Triple)
    (hm : ∀ q, q ∈ M ↔ q ∈ T.domain ∧ D.holds (intVec ℝ q) ∧
      traceCost T q - r ⬝ᵥ intVec ℝ q = b) (hn : M.Nonempty) :
    (M : Set Triple) = traceBox M := by
  obtain ⟨w,hw⟩ := hn
  obtain ⟨htw,hdw,hbw⟩ := (hm w).mp hw
  obtain ⟨U,hu,dom,cost⟩ := intervalsFromDual_aux_restrict T D ht htw hdw
  let θ : Triple →+ ℝ :=
    { toFun := fun q ↦ r ⬝ᵥ intVec ℝ q
      map_zero' := by simp [dotProduct,intVec]
      map_add' := by intros; simp [dotProduct,intVec,mul_add,sum_add_distrib] }
  have hc := (traceBoxes U hu).2.2 θ ⟨θ,0,by simp⟩
  let S := {q | q ∈ U.domain ∧ ∀ v ∈ U.domain,
    (traceCost U q : ℝ) - θ q ≤ traceCost U v - θ v}
  have eq : (M : Set Triple) = S := by
    ext q
    rw [mem_coe,hm]
    constructor
    · rintro ⟨hq,hj,he⟩
      have h := (dom q).mpr ⟨hq,hj⟩
      refine ⟨h,fun v hv ↦ ?_⟩
      rw [cost _ h,cost _ hv]
      exact he.trans_le (hl v ((dom v).mp hv).1 ((dom v).mp hv).2)
    · rintro ⟨hq,he⟩
      obtain ⟨htq,hdq⟩ := (dom _).mp hq
      have hw' := (dom _).mpr ⟨htw,hdw⟩
      specialize he w hw'
      rw [cost _ hq,cost _ hw'] at he
      exact ⟨htq,hdq,le_antisymm (he.trans_eq hbw) (hl _ htq hdq)⟩
  rw [eq]
  exact hc

private theorem intervalsFromDual_aux_window (hp : GraphProblem P m)
    (hz : PrimalDual P m B J z π) (j : Fin k) :
    ∃ l u, intervalsFromDual_aux_trace P m J z π j l u := by
  let T := P.table j
  let r := fee P m π j
  let b := term P m π j (z.q j) (z.price j)
  let f (q : Triple) : ℝ := traceCost T q - r ⬝ᵥ intVec ℝ q
  let M := T.domain.filter fun q ↦ (J j).holds (intVec ℝ q) ∧ f q = b
  have hm (q) : q ∈ M ↔ q ∈ T.domain ∧ (J j).holds (intVec ℝ q) ∧ f q = b :=
    mem_filter
  have hx := ((product_iff P m B J z).mp hz.1).2 j
  have hl := min_table P m B π J z hz j
  have hn : M.Nonempty := intervalsFromDual_aux_attained T (J j) r _ _ hx hl
  have hfill := intervalsFromDual_aux_hull T (J j) (hp.1.2 j) r b hl M hm hn
  choose a ha hmin using fun i ↦ M.exists_min_image (fun q ↦ q i) hn
  choose d hd hmax using fun i ↦ M.exists_max_image (fun q ↦ q i) hn
  let l : Triple := fun i ↦ a i i
  let u : Triple := fun i ↦ d i i
  let L := intervalsFromDual_aux_closed l u
  have inside (q) (hq : q ∈ M) : l ≤ q ∧ q ≤ u :=
    ⟨fun i ↦ hmin i _ hq,fun i ↦ hmax i _ hq⟩
  have cover (q) (hq : q ∈ M) : L.holds (intVec ℝ q) :=
    intervalsFromDual_aux_closed_iff.mpr ⟨fun i ↦ Int.cast_le.mpr ((inside q hq).1 i),
      fun i ↦ Int.cast_le.mpr ((inside q hq).2 i)⟩
  have eq (q) (hq : q ∈ W) : L.holds (intVec ℝ q) ↔ q ∈ M := by
    refine ⟨fun h ↦ ?_,cover _⟩
    obtain ⟨h₁,h₂⟩ := intervalsFromDual_aux_closed_iff.mp h
    change q ∈ (M : Set Triple)
    rw [hfill]
    exact ⟨hq,fun i ↦ ⟨⟨a i,ha i,Int.cast_le (R := ℝ) |>.mp (h₁ i)⟩,
      ⟨d i,hd i,Int.cast_le (R := ℝ) |>.mp (h₂ i)⟩⟩⟩
  refine ⟨l,u,?_,?_,?_,?_,?_,?_⟩
  · have hmem : (z.q j,z.price j) ∈ {y : Vec ℝ 3 × ℝ | b ≤ y.2 - r ⬝ᵥ y.1 ∧
        (y.2 - r ⬝ᵥ y.1 = b → L.holds y.1)} := by
      refine convexHull_min ?_ (controls L r b) hx
      rintro _ ⟨q,⟨hq,hj⟩,rfl⟩
      exact ⟨hl _ hq hj,fun h ↦ cover _ ((hm _).mpr ⟨hq,hj,h⟩)⟩
    exact hmem.2 rfl
  · intro x h
    obtain ⟨h₁,h₂⟩ := intervalsFromDual_aux_closed_iff.mp h
    exact ⟨fun i c hc ↦ (((hm _).mp (ha i)).2.1.1 i c hc).trans (h₁ i),
      fun i c hc ↦ (h₂ i).trans (((hm _).mp (hd i)).2.1.2 i c hc)⟩
  · intro q hq
    rw [eq _ hq,hm]
    have hfee : q ∈ tiltedDomain P m J π j ↔
        IsMinOn f (restrictedDomain T (J j)) q ∧ q ∈ restrictedDomain T (J j) := by
      cases m <;> rfl
    rw [hfee]
    rw [isMinOn_iff]
    constructor
    · rintro ⟨h,hj,hv⟩
      exact ⟨fun v hv' ↦ hv.trans_le (hl v hv'.1 hv'.2),h,hj⟩
    · rintro ⟨h,ht,hj⟩
      obtain ⟨p,hp⟩ := hn
      obtain ⟨ht',hj',he⟩ := (hm p).mp hp
      exact ⟨ht,hj,le_antisymm ((h p ⟨ht',hj'⟩).trans_eq he) (hl _ ht hj)⟩
  · intro q hq hj
    rw [eq _ (T.lattice hq),hm]
    exact ⟨fun h ↦ ⟨hq,hj,h⟩,fun h ↦ h.2.2⟩
  · rintro i ⟨hj,he⟩
    have ho : T.offers (T.row i).q (T.row i).h (T.row i).c := ⟨i,rfl⟩
    apply inside
    refine (hm _).mpr ⟨ho.mem,hj,le_antisymm ?_ (hl _ ho.mem hj)⟩
    exact (sub_le_sub (Rat.cast_le.mpr ho.cost_le) (le_refl _)).trans_eq he
  · have row (q) (h : q ∈ M) : ∃ i, intervalsFromDual_aux_lower T (J j) r b i ∧
          (T.row i).q = q := by
      obtain ⟨hq,hj,he⟩ := (hm q).mp h
      obtain ⟨_,i,hi⟩ := Table.cost_mem hq
      exact ⟨i,by unfold intervalsFromDual_aux_lower; rw [hi]; exact ⟨hj,he⟩,
        by rw [hi]⟩
    intro i
    obtain ⟨p,hp,ep⟩ := row _ (ha i)
    obtain ⟨q,hq,eq'⟩ := row _ (hd i)
    exact ⟨⟨p,hp,congrFun ep i⟩,q,hq,congrFun eq' i⟩

end DualIntervals

namespace DualIntervals

private theorem intervalsFromDual_aux_meet {r : ℕ} (A D : Bounds (Fin r)) :
    ∃ C : Bounds (Fin r), ∀ x, C.holds x ↔ A.holds x ∧ D.holds x := by
  let combine (f : ℤ → ℤ → ℤ) (a b : Option ℤ) :=
    match a,b with
    | none,b => b
    | a,none => a
    | some u,some v => some (f u v)
  refine ⟨⟨fun i ↦ combine max (A.lo i) (D.lo i),fun i ↦ combine min (A.hi i) (D.hi i)⟩,
    fun x ↦ ?_⟩
  unfold Bounds.holds RealIntervals
  rw [and_and_and_comm]
  dsimp only
  apply and_congr <;> rw [← forall_and] <;> apply forall_congr' <;> intro i
  · cases A.lo i <;> cases D.lo i <;> simp [combine,max_le_iff]
  · cases A.hi i <;> cases D.hi i <;> simp [combine,le_min_iff]

variable (P : TableGraph G n e k) (m : Problem n) (B : Bounds (Fin n))
  (J : Fin k → Bounds (Fin 3)) (z : RelaxationPoint n e k) (π : Prices n k)

private def intervalsFromDual_aux_base (U : Bounds (Fin e)) (V : Bounds (Fin n)) :=
  (∀ x, U.holds x → (box P).holds x) ∧
  (∀ y, V.holds y → (vertices m B).holds y) ∧
  ∀ v, OrdinaryPart P m B v →
    (base P m π v = base P m π (z.x,z.φ) ↔ U.holds v.1 ∧ V.holds v.2)

private theorem intervalsFromDual_aux_combine (hz : PrimalDual P m B J z π)
    {U : Bounds (Fin e)} {V : Bounds (Fin n)} (hb : intervalsFromDual_aux_base P m B z π U V)
    {l u : Fin k → Triple} (hw : ∀ j, intervalsFromDual_aux_trace P m J z π j (l j) (u j)) :
    SelectsOptima P m B J z π U V (fun j ↦ intervalsFromDual_aux_closed (l j) (u j)) := by
  have hv := (hb.2.2 _ ((product_iff P m B J z).mp hz.1).1).mp rfl
  refine ⟨⟨hv.1,hv.2,fun j ↦ (hw j).1⟩,fun x h ↦ (box_holds P _).mp (hb.1 x h),
    ?_,fun j ↦ (hw j).2.1,fun j ↦ (hw j).2.2.1,?_⟩
  · cases m with
    | inl => simp
    | inr => exact fun _ ↦ hb.2.1
  · exact intervalsFromDual_aux_equality P m B J z π hz U V _ hb.2.2
      (fun j ↦ (hw j).2.2.2.1)

private theorem intervalsFromDual_aux_real (hp : GraphProblem P m) (hz : PrimalDual P m B J z π) :
    ∃ U V W', SelectsOptima P m B J z π U V W' := by
  choose l u hw using intervalsFromDual_aux_window P m B J z π hp hz
  obtain ⟨A,D,_,_,h⟩ := base_box P m B π _ ((product_iff P m B J z).mp hz.1).1
    (min_base P m B π J z hz)
  obtain ⟨U,hU⟩ := intervalsFromDual_aux_meet A (box P)
  obtain ⟨V,hV⟩ := intervalsFromDual_aux_meet D (vertices m B)
  refine ⟨U,V,_,intervalsFromDual_aux_combine P m B J z π hz
    ⟨fun _ ha ↦ ((hU _).mp ha).2,fun _ hd ↦ ((hV _).mp hd).2,?_⟩ hw⟩
  intro v hv
  rw [h v hv,hU,hV,and_iff_left hv.2.1,and_iff_left hv.2.2]

end DualIntervals

namespace DualIntervals

open LP Circuits Certificates Intervals

variable {p : ℕ}

/-- Complementary slackness with the interval multipliers obtained by solving
the ordinary part at the specified linking prices. -/
private theorem intervalsFromDual_aux_dual (solve : LPSolver) (ok : LPCorrect solve)
    (A : Mat ℤ p n) (b : Vec ℤ p) (c : Vec ℚ n) (z : Vec ℝ n)
    (hz : region A b z)
    (ho : ∀ w, region A b w → toReal c ⬝ᵥ w ≤ toReal c ⬝ᵥ z)
    (w : Vec ℝ n) (hw : region A b w) :
    let y := (call solve (overQ A) (intVec ℚ b) c).y
    toReal c ⬝ᵥ w = toReal c ⬝ᵥ z ↔
      ∀ i, y i ≠ 0 → (realMat A *ᵥ w) i = intVec ℝ b i := by
  let r := call solve (overQ A) (intVec ℚ b) c
  have cast : toReal (intVec ℚ b) = intVec ℝ b := cast_int b
  have feas : z ∈ poly A (toReal (intVec ℚ b)) := by rw [cast]; exact hz
  rcases call_valid ok (overQ A) (intVec ℚ b) c with
    ⟨_,hy,he,hb⟩|⟨_,hx,hy,he,hv,hb⟩|⟨_,_,hd,hc⟩
  · exact (farkas hy he hb feas).elim
  · have h₁ : toReal c ⬝ᵥ z ≤ toReal c ⬝ᵥ toReal r.x := optimal hy he hv hb feas
    have h₂ := real_feasible (A := A) hx
    rw [cast] at h₂
    have eq := h₁.antisymm (ho _ h₂)
    have ey : (realMat A)ᵀ *ᵥ toReal r.y = toReal c :=
      (cast_mul Aᵀ r.y).trans (congrArg toReal he)
    have gap : toReal c ⬝ᵥ z - toReal c ⬝ᵥ w =
        toReal r.y ⬝ᵥ (intVec ℝ b - realMat A *ᵥ w) := by
      rw [eq,cast_dot,hv,← hb,← cast_dot,cast,dotProduct_sub,
        dotProduct_comm (intVec ℝ b),dotProduct_mulVec,← mulVec_transpose,ey]
    have hpos : 0 ≤ toReal r.y := by rw [← real_zero,cast_le]; exact hy
    have hge (i) (_ : i ∈ Finset.univ) : 0 ≤ toReal r.y i * (intVec ℝ b - realMat A *ᵥ w) i :=
      mul_nonneg (hpos i) (sub_nonneg.mpr (hw i))
    rw [eq_comm,← sub_eq_zero,gap,dotProduct,Finset.sum_eq_zero_iff_of_nonneg hge]
    simp only [Finset.mem_univ,forall_const,Pi.sub_apply,mul_eq_zero,sub_eq_zero]
    exact forall_congr' fun i ↦ by
      change ((r.y i : ℝ) = 0 ∨ _ = _) ↔ r.y i ≠ 0 → _
      rw [Rat.cast_eq_zero]
      grind
  · have h := ho (z + toReal r.ray) (by
      unfold region
      rw [mulVec_add]
      exact (add_le_of_nonpos_right (real_direction (A := A) hd)).trans hz)
    rw [dotProduct_add,cast_dot,add_le_iff_nonpos_right,Rat.cast_nonpos] at h
    exact (hc.not_ge h).elim

private def intervalsFromDual_aux_pin (l u : Option ℤ) (v : ℚ) :=
  if v ≠ 0 ∧ u.isSome then u else l

private def intervalsFromDual_aux_cut (D : Bounds (Fin n)) (s t : Vec ℚ n) : Bounds (Fin n) :=
  ⟨fun i ↦ intervalsFromDual_aux_pin (D.lo i) (D.hi i) (t i),
   fun i ↦ intervalsFromDual_aux_pin (D.hi i) (D.lo i) (s i)⟩

private theorem intervalsFromDual_aux_cut_iff (D : Bounds (Fin n)) (s t : Vec ℚ n)
    {z : Vec ℝ n} (hz : D.holds z)
    (tight : (∀ i, s i ≠ 0 → (realMat (limits D.lo) *ᵥ z) i = intVec ℝ (ends D.lo) i) ∧
      ∀ i, t i ≠ 0 → (realMat (limits D.hi) *ᵥ z) i = intVec ℝ (ends D.hi) i)
    (x : Vec ℝ n) :
    (intervalsFromDual_aux_cut D s t).holds x ↔ D.holds x ∧
      (∀ i, s i ≠ 0 → (realMat (limits D.lo) *ᵥ x) i = intVec ℝ (ends D.lo) i) ∧
      ∀ i, t i ≠ 0 → (realMat (limits D.hi) *ᵥ x) i = intVec ℝ (ends D.hi) i := by
  unfold Bounds.holds RealIntervals
  rw [← forall_and,← forall_and,← forall_and,← forall_and]
  apply forall_congr'
  intro i
  have ⟨hl,hu⟩ := And.intro (hz.1 i) (hz.2 i)
  have ⟨hs,ht⟩ := And.intro (tight.1 i) (tight.2 i)
  cases e₁ : D.lo i <;> cases e₂ : D.hi i <;> by_cases h : s i = 0 <;>
    by_cases h' : t i = 0 <;>
    simp [intervalsFromDual_aux_cut,intervalsFromDual_aux_pin,lower,intVec,ends,e₁,e₂,h,h']
      at hl hu hs ht ⊢ <;> grind

private def intervalsFromDual_aux_prices (solve : LPSolver) (A : Mat ℤ p n)
    (c : Vec ℚ n) (D : Bounds (Fin n)) :=
  let y := (call solve (overQ (system A D.lo D.hi))
    (intVec ℚ (rhs (0 : Vec ℤ p) D.lo D.hi)) c).y
  ((fun i : Fin n ↦ y ((i.castAdd n).natAdd (p+p))),
   (fun i : Fin n ↦ y ((i.natAdd n).natAdd (p+p))))

private theorem intervalsFromDual_aux_system (solve : LPSolver) (ok : LPCorrect solve)
    (A : Mat ℤ p n) (c : Vec ℚ n) (D : Bounds (Fin n)) (z : Vec ℝ n)
    (hz : realMat A *ᵥ z = 0 ∧ D.holds z)
    (ho : ∀ w, realMat A *ᵥ w = 0 ∧ D.holds w → toReal c ⬝ᵥ w ≤ toReal c ⬝ᵥ z) :
    let st := intervalsFromDual_aux_prices solve A c D
    let C := intervalsFromDual_aux_cut D st.1 st.2
    (∀ x, C.holds x → D.holds x) ∧ ∀ x, realMat A *ᵥ x = 0 ∧ D.holds x →
      (toReal c ⬝ᵥ x = toReal c ⬝ᵥ z ↔ C.holds x) := by
  let M := system A D.lo D.hi
  let b := rhs (0 : Vec ℤ p) D.lo D.hi
  let st := intervalsFromDual_aux_prices solve A c D
  have h (x) : region M b x ↔ realMat A *ᵥ x = 0 ∧ D.holds x := by
    rw [system_iff,show intVec ℝ (0 : Vec ℤ p) = 0 by ext; simp [intVec]]
    rfl
  have e (w) (hw : realMat A *ᵥ w = 0 ∧ D.holds w) :
      toReal c ⬝ᵥ w = toReal c ⬝ᵥ z ↔
      (∀ i, st.1 i ≠ 0 → (realMat (limits D.lo) *ᵥ w) i = intVec ℝ (ends D.lo) i) ∧
      ∀ i, st.2 i ≠ 0 → (realMat (limits D.hi) *ᵥ w) i = intVec ℝ (ends D.hi) i := by
    have he := intervalsFromDual_aux_dual solve ok M b c z ((h z).mpr hz)
      (fun x hx ↦ ho x ((h x).mp hx)) w ((h w).mpr hw)
    dsimp only at he
    rw [he]
    have minus (R : Mat ℤ n n) : realMat (-R) = -realMat R := by ext; simp [realMat]
    have neg : realMat (-A) = -realMat A := by ext; simp [realMat]
    have left {a d : ℕ} (R : Mat ℤ a n) (S : Mat ℤ d n) (i : Fin a) :
        (realMat (stack R S) *ᵥ w) (i.castAdd d) = (realMat R *ᵥ w) i := by
      simp [realMat,mulVec]
    have right {a d : ℕ} (R : Mat ℤ a n) (S : Mat ℤ d n) (i : Fin d) :
        (realMat (stack R S) *ᵥ w) (i.natAdd a) = (realMat S *ᵥ w) i := by
      simp [realMat,mulVec]
    simp only [M,b,system,rhs,Fin.forall_fin_add,left,right,Fin.append_left,
      Fin.append_right,intVec,neg,minus,neg_mulVec,hw.1,neg_zero,Pi.zero_apply,Int.cast_zero,
      implies_true,true_and,Pi.neg_apply,Int.cast_neg,neg_inj]
    rfl
  have hh := intervalsFromDual_aux_cut_iff D st.1 st.2 hz.2 ((e z hz).mp rfl)
  exact ⟨fun x hx ↦ ((hh x).mp hx).1,fun x hx ↦ by rw [e x hx,hh,and_iff_right hx.2]⟩

end DualIntervals

namespace DualIntervals

open LP Circuits Certificates Finset

private def intervalsFromDual_aux_join (U : Bounds (Fin e)) (V : Bounds (Fin n)) :
    Bounds (Fin (e+n)) := ⟨Fin.append U.lo V.lo,Fin.append U.hi V.hi⟩

private theorem intervalsFromDual_aux_join_iff (U : Bounds (Fin e)) (V : Bounds (Fin n))
    (x : Vec ℝ e) (y : Vec ℝ n) :
    (intervalsFromDual_aux_join U V).holds (Fin.append x y) ↔ U.holds x ∧ V.holds y := by
  simp only [intervalsFromDual_aux_join,Bounds.holds,RealIntervals,Fin.forall_fin_add,
    Fin.append_left,Fin.append_right]
  exact and_and_and_comm

private def intervalsFromDual_aux_first (C : Bounds (Fin (e+n))) : Bounds (Fin e) :=
  ⟨fun i ↦ C.lo (i.castAdd n), fun i ↦ C.hi (i.castAdd n)⟩

private def intervalsFromDual_aux_last (C : Bounds (Fin (e+n))) : Bounds (Fin n) :=
  ⟨fun i ↦ C.lo (i.natAdd e), fun i ↦ C.hi (i.natAdd e)⟩

private theorem intervalsFromDual_aux_unpack (C : Bounds (Fin (e+n))) :
    intervalsFromDual_aux_join (intervalsFromDual_aux_first C) (intervalsFromDual_aux_last C) =
      C := by
  cases C
  simp [intervalsFromDual_aux_join,intervalsFromDual_aux_first,intervalsFromDual_aux_last,
    Fin.append_castAdd_natAdd]

variable (P : TableGraph G n e k) (m : Problem n) (B : Bounds (Fin n))
  (J : Fin k → Bounds (Fin 3)) (a : RationalPair n e k)

private def intervalsFromDual_aux_anchor : ℕ := Sum.elim (fun _ ↦ 0) Fin.val m

private def intervalsFromDual_aux_matrix : Mat ℤ (e+n) (e+n) :=
  let arc := Matrix.of fun i : Fin e ↦ Fin.append
    (fun j : Fin e ↦ if m.isRight ∧ i = j then (1 : ℤ) else 0)
    (fun v : Fin n ↦ if m.isRight then
      (if P.D.tail i = v then (1 : ℤ) else 0) - (if P.D.head i = v then 1 else 0) else 0)
  let node := Matrix.of fun i : Fin n ↦ Fin.append (0 : Vec ℤ e)
    (fun j : Fin n ↦ if (¬m.isRight ∨ i.val = intervalsFromDual_aux_anchor m) ∧ i = j
      then (1 : ℤ) else 0)
  stack arc node

omit [AddCommGroup G] [Fintype G] in
private theorem intervalsFromDual_aux_matrix_eq (x : Vec ℝ e) (y : Vec ℝ n) :
    realMat (intervalsFromDual_aux_matrix P m) *ᵥ Fin.append x y = 0 ↔ equations P m (x,y) := by
  cases m with
  | inl b =>
    simp [intervalsFromDual_aux_matrix,equations,realMat,mulVec,dotProduct,funext_iff,
      Fin.forall_fin_add,Fin.sum_univ_add,ite_mul]
  | inr v =>
    simp [intervalsFromDual_aux_matrix,intervalsFromDual_aux_anchor,equations,realMat,
      mulVec,dotProduct,funext_iff,Fin.forall_fin_add,Fin.sum_univ_add,ite_mul,
      sub_mul,sum_sub_distrib,Fin.val_inj,ite_and]
    grind

private def intervalsFromDual_aux_cost : Vec ℚ (e+n) :=
  Fin.append
    (fun i ↦ -P.price.val i + if m.isRight then 0
      else a.balance.val (P.D.tail i) - a.balance.val (P.D.head i))
    (fun v : Fin n ↦ if m.isRight then ∑ j, ∑ i,
      (a.terminal j).val i * ((if P.terminals j i = v then (1 : ℚ) else 0) -
        (if P.terminals j (i-1) = v then 1 else 0)) else 0)

omit [AddCommGroup G] [Fintype G] in
private theorem intervalsFromDual_aux_cost_eq (x : Vec ℝ e) (y : Vec ℝ n) :
    toReal (intervalsFromDual_aux_cost P m a) ⬝ᵥ Fin.append x y =
      (match m with
      | .inl b => a.prices.1 ⬝ᵥ intVec ℝ b
      | .inr _ => 0) - base P m a.prices (x,y) := by
  cases m with
  | inl b =>
    simp [toReal,intervalsFromDual_aux_cost,base,dotProduct,Fin.sum_univ_add,ratVec,
      RationalPair.prices,add_mul,sum_add_distrib]
    ring
  | inr v =>
    simp only [toReal,intervalsFromDual_aux_cost,base,dotProduct,Fin.sum_univ_add,ratVec,
      RationalPair.prices,Fin.append_left,Fin.append_right,Sum.isRight_inr,ite_true,
      add_zero,Rat.cast_neg,neg_mul,sum_neg_distrib,Rat.cast_sum,sum_mul]
    rw [sum_comm (s := (univ : Finset (Fin n)))]
    have he (j : Fin k) :
        (∑ w, ∑ i, (((a.terminal j).val i *
          ((if P.terminals j i = w then (1 : ℚ) else 0) -
           (if P.terminals j (i-1) = w then 1 else 0)) : ℚ) : ℝ) * y w) =
        -(∑ i, ((a.terminal j).val i : ℝ) *
          (y (P.terminals j (i-1)) - y (P.terminals j i))) := by
      rw [sum_comm,← sum_neg_distrib]
      apply sum_congr rfl
      intro i _
      simp [mul_sub,sub_mul,sum_sub_distrib,ite_mul,mul_ite,apply_ite (fun q : ℚ ↦ (q : ℝ))]
    simp only [he,sum_neg_distrib]
    ring

private def intervalsFromDual_aux_ordinary (solve : LPSolver) :=
  let D := intervalsFromDual_aux_join (box P) (vertices m B)
  let st := intervalsFromDual_aux_prices solve (intervalsFromDual_aux_matrix P m)
    (intervalsFromDual_aux_cost P m a) D
  intervalsFromDual_aux_cut D st.1 st.2

private theorem intervalsFromDual_aux_ordinary_ok (solve : LPSolver) (ok : LPCorrect solve)
    (hz : PrimalDual P m B J a.point a.prices) :
    let C := intervalsFromDual_aux_ordinary P m B a solve
    intervalsFromDual_aux_base P m B a.point a.prices
      (intervalsFromDual_aux_first C) (intervalsFromDual_aux_last C) := by
  let z := a.point
  let A := intervalsFromDual_aux_matrix P m
  let c := intervalsFromDual_aux_cost P m a
  let D := intervalsFromDual_aux_join (box P) (vertices m B)
  let C := intervalsFromDual_aux_ordinary P m B a solve
  let U := intervalsFromDual_aux_first C
  let V := intervalsFromDual_aux_last C
  have hf (x y) : realMat A *ᵥ Fin.append x y = 0 ∧ D.holds (Fin.append x y) ↔
      OrdinaryPart P m B (x,y) := by
    rw [intervalsFromDual_aux_matrix_eq,intervalsFromDual_aux_join_iff]; rfl
  have hm := min_base P m B a.prices J z hz
  have ho : ∀ w, realMat A *ᵥ w = 0 ∧ D.holds w →
      toReal c ⬝ᵥ w ≤ toReal c ⬝ᵥ Fin.append z.x z.φ := by
    intro w
    rw [← Fin.append_castAdd_natAdd (f := w),hf,intervalsFromDual_aux_cost_eq,
      intervalsFromDual_aux_cost_eq]
    exact fun h ↦ sub_le_sub_left (hm _ h) _
  have hp := ((product_iff P m B J z).mp hz.1).1
  obtain ⟨hs,he⟩ := intervalsFromDual_aux_system solve ok A c D _ ((hf _ _).mpr hp) ho
  have hc (x y) : C.holds (Fin.append x y) ↔ U.holds x ∧ V.holds y := by
    have h := intervalsFromDual_aux_join_iff U V x y
    rw [intervalsFromDual_aux_unpack] at h
    exact h
  have eq (v) (hv : OrdinaryPart P m B v) : base P m a.prices v =
      base P m a.prices (z.x,z.φ) ↔ U.holds v.1 ∧ V.holds v.2 := by
    have h : toReal (intervalsFromDual_aux_cost P m a) ⬝ᵥ Fin.append v.1 v.2 =
        toReal (intervalsFromDual_aux_cost P m a) ⬝ᵥ Fin.append z.x z.φ ↔
        C.holds (Fin.append v.1 v.2) := he _ ((hf _ _).mpr hv)
    rw [intervalsFromDual_aux_cost_eq,intervalsFromDual_aux_cost_eq,sub_right_inj,hc] at h
    exact h
  have inc (x y) (hx : U.holds x) (hy : V.holds y) :=
    (intervalsFromDual_aux_join_iff _ _ x y).mp (hs _ ((hc x y).mpr ⟨hx,hy⟩))
  obtain ⟨hx,hy⟩ := (eq _ hp).mp rfl
  exact ⟨fun x h ↦ (inc x _ h hy).1, fun y h ↦ (inc _ y hx h).2, eq⟩

end DualIntervals

namespace DualIntervals

open LP Certificates Intervals

private theorem intervalsFromDual_aux_prev {Ω : Type*} {E : Env Ω} {i : Ω → Fin 3}
    (hi : SP E (fun u ↦ .idx (i u).val)) : SP E (fun u ↦ .idx (i u - 1).val) := by
  refine ((hi.eq (Run.zero E)).ite (Run.const E 2) (hi.sub (Run.one E))).congr fun u ↦ ?_
  generalize i u = j
  fin_cases j <;> rfl

section
universe w
variable {Ω : Type w} {E : Env Ω} {r t p : Ω → ℕ}
  {D : ∀ u, Bounds (Fin (r u))} {F : ∀ u, Bounds (Fin (t u))}
  {l h : ∀ u, Vec ℤ (r u)}

private theorem intervalsFromDual_aux_closed_code
    (hl : SP E (fun u ↦ .integerVector (l u))) (hh : SP E (fun u ↦ .integerVector (h u))) :
    SP E (fun u ↦ (intervalsFromDual_aux_closed (l u) (h u)).input) :=
  (hl.len.vec fun D a hi ↦ (Run.yes D).both ((hl.pull a).entry hi)).both
    (hh.len.vec fun D a hi ↦ (Run.yes D).both ((hh.pull a).entry hi))

private theorem intervalsFromDual_aux_test_code
    (hd : SP E (fun u ↦ (D u).input)) (hl : SP E (fun u ↦ .integerVector (l u))) :
    SP E (fun u ↦ .bit (decide ((D u).holds (intVec ℝ (l u))))) := by
  have low := hl.len.all (R := fun u i ↦ ((D u).lo i).isSome = true →
    (((D u).lo i).getD 0 : ℚ) ≤ l u i) fun _ a hi ↦
      (((hd.fst.pull a).get hi).fst.holds).imp
        ((((hd.fst.pull a).get hi).snd).leQ ((hl.pull a).entry hi))
  have high := hl.len.all (R := fun u i ↦ ((D u).hi i).isSome = true →
    (l u i : ℚ) ≤ ((D u).hi i).getD 0) fun _ a hi ↦
      (((hd.snd.pull a).get hi).fst.holds).imp
        (((hl.pull a).entry hi).leQ (((hd.snd.pull a).get hi).snd))
  refine (low.conj high).iff fun u ↦ ?_
  unfold Bounds.holds RealIntervals
  apply and_congr <;> apply forall_congr' <;> intro i
  · cases (D u).lo i <;> simp [intVec]
  · cases (D u).hi i <;> simp [intVec]

private theorem intervalsFromDual_aux_join_code
    (hd : SP E (fun u ↦ (D u).input)) (hf : SP E (fun u ↦ (F u).input)) :
    SP E (fun u ↦ (intervalsFromDual_aux_join (D u) (F u)).input) :=
  (Run.concat (U := fun _ ↦ Option ℤ) (encode := fun _ ↦ Value.endpoint)
    (x := fun u ↦ (D u).lo) (y := fun u ↦ (F u).lo) hd.fst hf.fst).both
    (Run.concat (U := fun _ ↦ Option ℤ) (encode := fun _ ↦ Value.endpoint)
      (x := fun u ↦ (D u).hi) (y := fun u ↦ (F u).hi) hd.snd hf.snd)

private theorem intervalsFromDual_aux_pin_code {a b : Ω → Option ℤ} {v : Ω → ℚ}
    (ha : SP E (fun u ↦ .endpoint (a u))) (hb : SP E (fun u ↦ .endpoint (b u)))
    (hv : SP E (fun u ↦ .rat (v u))) :
    SP E (fun u ↦ .endpoint (intervalsFromDual_aux_pin (a u) (b u) (v u))) := by
  refine (((hv.eqQ (Run.zeroQ E)).neg.conj hb.fst.holds).ite hb ha).congr fun u ↦ ?_
  unfold intervalsFromDual_aux_pin
  split <;> rfl

private theorem intervalsFromDual_aux_solve_code {solve : LPSolver} (prog : LPProgram.{w} solve)
    {A : ∀ u, Mat ℤ (p u) (r u)} {c : ∀ u, Vec ℚ (r u)}
    (ha : SP E (fun u ↦ .integerMatrix (A u))) (hc : SP E (fun u ↦ .rats (c u)))
    (hd : SP E (fun u ↦ (D u).input)) :
    SP E (fun u ↦
      let st := intervalsFromDual_aux_prices solve (A u) (c u) (D u)
      (intervalsFromDual_aux_cut (D u) st.1 st.2).input) := by
  have ⟨hm,hb⟩ := systemCode ha (zeroProgram ha.len) hd.fst hd.snd
  have hy := (call_program (M := fun u ↦ overQ (system (A u) (D u).lo (D u).hi))
    (b := fun u ↦ intVec ℚ (rhs (0 : Vec ℤ (p u)) (D u).lo (D u).hi)) prog hm hb hc).snd.fst
  have off := ha.len.add ha.len
  refine (hc.len.vec fun _ a hi ↦ ?_).both (hc.len.vec fun _ a hi ↦ ?_)
  · have v := (hy.pull a).entry (j := fun i : Steps r ↦
        (i.2.natAdd (r i.1)).natAdd (p i.1+p i.1)) ((off.pull a).add ((hc.len.pull a).add hi))
    exact intervalsFromDual_aux_pin_code ((hd.fst.pull a).get hi) ((hd.snd.pull a).get hi) v
  · have v := (hy.pull a).entry (j := fun i : Steps r ↦
        (i.2.castAdd (r i.1)).natAdd (p i.1+p i.1)) ((off.pull a).add hi)
    exact intervalsFromDual_aux_pin_code ((hd.snd.pull a).get hi) ((hd.fst.pull a).get hi) v

end

end DualIntervals

namespace DualIntervals

open LP Certificates

/-- Scan the finite entries on the supporting plane and take both extrema
of each coordinate. More than one label may attain the same minimum. -/
private theorem intervalsFromDual_aux_scan {Ω : Type*} {E : Env Ω}
    {H : Ω → Type} {m : Ω → ℕ} {g : ∀ u, Fin (m u) ≃ H u}
    {T : ∀ u, Table (H u)} {w : ∀ u, Fractions (T u).size}
    {J : Ω → Bounds (Fin 3)} {r : Ω → Vec ℚ 3} {b : Ω → ℚ} {l h : Ω → Triple}
    (ht : SP E (fun u ↦ menu (g u) (T u) (w u)))
    (hj : SP E (fun u ↦ (J u).input)) (hr : SP E (fun u ↦ .rats (r u)))
    (hb : SP E (fun u ↦ .rat (b u)))
    (hw : ∀ u i, (w u).val i = ((T u).row i).c)
    (he : ∀ u, intervalsFromDual_aux_extrema (T u) (J u) (toReal (r u)) (b u) (l u) (h u)) :
    SP E (fun u ↦ (intervalsFromDual_aux_closed (l u) (h u)).input) := by
  let S := fun u ↦ intervalsFromDual_aux_lower (T u) (J u) (toReal (r u)) (b u)
  have active : SP E (fun u ↦ .vec (T u).size fun i ↦ .bit (decide (S u i))) := by
    refine ht.fst.len.vec fun _ a hi ↦ ?_
    have row := ((ht.fst.pull a).get hi).fst
    have cost := (ht.snd.fractionValues.pull a).entry hi
    have test := intervalsFromDual_aux_test_code (hj.pull a) row
    refine (test.conj ((cost.subQ ((hr.pull a).dot row)).eqQ (hb.pull a))).iff fun i ↦ ?_
    apply and_congr_right
    intro _
    rw [hw,← Rat.cast_inj (α := ℝ),Rat.cast_sub,← cast_dot]
    simp [toReal,ratVec,intVec,dotProduct]
  apply intervalsFromDual_aux_closed_code
  · refine (Run.const E 3).vector fun D a hi ↦ ?_
    have col := (ht.fst.len.pull a).vector
      (x := fun i j ↦ (((T i.1).row j).q i.2 : ℚ)) fun _ d ht' ↦
        (((ht.fst.pull (d.trans a)).get ht').fst).entry (hi.pull d)
    refine col.cheapestQ (R := fun i t ↦ S i.1 t)
      (fun _ d j ↦ (active.pull (d.trans a)).get j) fun i ↦ ?_
    obtain ⟨j,hj,eq⟩ := ((he i.1).2 i.2).1
    exact ⟨⟨j,hj,by rw [eq]⟩,fun t ht ↦ Int.cast_le.mpr (((he i.1).1 t ht).1 _)⟩
  · refine (Run.const E 3).vector fun D a hi ↦ ?_
    have col := (ht.fst.len.pull a).vector
      (x := fun i j ↦ -(((T i.1).row j).q i.2 : ℚ)) fun _ d ht' ↦
        ((((ht.fst.pull (d.trans a)).get ht').fst).entry (hi.pull d)).negQ
    have out := col.cheapestQ (z := fun i ↦ -(h i.1 i.2 : ℚ)) (R := fun i t ↦ S i.1 t)
      (fun _ d j ↦ (active.pull (d.trans a)).get j) ?_
    · exact out.negQ.congr fun _ ↦ by simp
    intro i
    obtain ⟨j,hj,eq⟩ := ((he i.1).2 i.2).2
    exact ⟨⟨j,hj,by rw [eq]⟩,fun t ht ↦ neg_le_neg (Int.cast_le.mpr (((he i.1).1 t ht).2 _))⟩

private structure intervalsFromDual_aux_input where
  H : Type
  [group : AddCommGroup H]
  [finite : Fintype H]
  n : ℕ
  e : ℕ
  k : ℕ
  g : Fin (@Fintype.card H finite) ≃ H
  P : TableGraph H n e k
  m : Problem n
  B : Bounds (Fin n)
  J : Fin k → Bounds (Fin 3)
  a : RationalPair n e k
  graph : GraphProblem P m
  dual : PrimalDual P m B J a.point a.prices

end DualIntervals

attribute [local instance] DualIntervals.intervalsFromDual_aux_input.group
  DualIntervals.intervalsFromDual_aux_input.finite

namespace DualIntervals

local notation "Inputs" => intervalsFromDual_aux_input

private def intervalsFromDual_aux_src (u : Inputs) :=
  tighteningInput u.g u.P u.m u.B u.J u.a

private def intervalsFromDual_aux_size (u : Inputs) := u.P.dimensions + Fintype.card u.H

private def intervalsFromDual_aux_tail (u : Inputs) :=
  match u.m with
  | .inl b => Value.integerVector b
  | .inr v => .pair (.idx v.val) u.B.input

private def intervalsFromDual_aux_read (u : Inputs) :=
  Value.pair (.pair (.bit u.m.isRight) (.pair (u.P.input u.g)
    (.pair (.vec u.k fun j ↦ (u.J j).input) (intervalsFromDual_aux_tail u))))
    (.pair (.pair (.fractions u.a.x) (.pair (.fractions u.a.φ)
      (.pair (.vec u.k fun j ↦ .fractions (u.a.mean j)) (.fractions u.a.price))))
      (.pair (.fractions u.a.balance) (.vec u.k fun j ↦ .fractions (u.a.terminal j))))

private theorem intervalsFromDual_aux_read_eq (u : Inputs) :
    intervalsFromDual_aux_src u = intervalsFromDual_aux_read u := by
  unfold intervalsFromDual_aux_src intervalsFromDual_aux_read tighteningInput intervalsFromDual_aux_tail
  cases u.m <;> rfl

variable {E : Env Inputs}

private theorem intervalsFromDual_aux_extra_code (arg : SP E intervalsFromDual_aux_read) :
    SP E (fun u ↦ .pair (.idx (intervalsFromDual_aux_anchor u.m)) (vertices u.m u.B).input) := by
  refine arg.fst.fst.holds.branchOn ?_ ?_
  · intro D a
    refine (arg.fst.snd.snd.snd.pull a).congr fun i ↦ ?_
    have h := i.2
    unfold intervalsFromDual_aux_tail
    cases e : i.1.m with
    | inl => simp [e] at h
    | inr => rfl
  · intro D a
    have none : SP D (fun _ ↦ Value.endpoint .none) :=
      (Run.no D).both ((Run.zeroQ D).congr fun _ ↦ by simp)
    have arr := (arg.fst.snd.fst.fst.pull a).vec
      (x := fun _ _ ↦ Value.endpoint .none) fun _ l _ ↦ none.pull l
    refine ((Run.zero D).both (arr.both arr)).congr fun i ↦ ?_
    have h := i.2
    cases e : i.1.m with
    | inl => rfl
    | inr => simp [e] at h

end DualIntervals

namespace DualIntervals
open LP Certificates
local notation "Inputs" => intervalsFromDual_aux_input
variable {E : Env Inputs}

private theorem intervalsFromDual_aux_matrix_code (arg : SP E intervalsFromDual_aux_read) :
    SP E (fun u ↦ .integerMatrix (intervalsFromDual_aux_matrix u.P u.m)) := by
  have arc := arg.fst.snd.fst.snd.snd.fst.fst
  have nn := arg.fst.snd.fst.fst
  have mode := arg.fst.fst.holds
  have anchor := (intervalsFromDual_aux_extra_code arg).fst
  have row {k n : ℕ} (f : Fin k → Vec ℤ n) (i : Fin k) : Matrix.of f i = f i := rfl
  unfold intervalsFromDual_aux_matrix
  apply stackProgram
  · refine arc.len.vec fun D a hi ↦ ?_
    simp only [row]
    apply appendProgram
    · refine (arc.len.pull a).vector fun F b hj ↦ ?_
      exact ((((mode.pull a).pull b).conj ((hi.pull b).eqFin hj)).ite
        (Run.oneQ F) (Run.zeroQ F)).congr fun i ↦ by simp [apply_ite Value.rat]
    · have edge := (arc.pull a).get hi
      refine (nn.pull a).vector fun F b hv ↦ ?_
      have left := ((edge.fst.pull b).eqFin hv).iteQ (Run.oneQ F) (Run.zeroQ F)
      have right := ((edge.snd.pull b).eqFin hv).iteQ (Run.oneQ F) (Run.zeroQ F)
      exact ((mode.pull (b.trans a)).iteQ (left.subQ right) (Run.zeroQ F)).congr
        fun _ ↦ by simp [apply_ite (fun t : ℤ ↦ (t : ℚ))]
  · refine nn.vec fun D a hi ↦ ?_
    simp only [row]
    apply appendProgram (zeroProgram (arc.len.pull a))
    have hs := (mode.neg.pull a).disj (hi.eq (anchor.pull a))
    refine (nn.pull a).vector fun F b hj ↦ ?_
    exact (((hs.pull b).conj ((hi.pull b).eqFin hj)).ite (Run.oneQ F)
      (Run.zeroQ F)).congr fun i ↦ by simp [apply_ite Value.rat]

private theorem intervalsFromDual_aux_cost_code (arg : SP E intervalsFromDual_aux_read) :
    SP E (fun u ↦ .rats (intervalsFromDual_aux_cost u.P u.m u.a)) := by
  have arcs := arg.fst.snd.fst.snd.snd.fst
  have tables := arg.fst.snd.fst.snd.snd.snd
  have bal := arg.snd.snd.fst.fractionValues
  have prices := arg.snd.snd.snd
  have nn := arg.fst.snd.fst.fst
  have mode := arg.fst.fst.holds
  unfold intervalsFromDual_aux_cost
  apply Run.concat (U := fun _ ↦ ℚ) (encode := fun _ ↦ Value.rat)
  · refine arcs.fst.len.vector fun D a hi ↦ ?_
    have edge := (arcs.fst.pull a).get hi
    have diff := ((bal.pull a).entry edge.fst).subQ ((bal.pull a).entry edge.snd)
    exact ((arcs.snd.snd.fractionValues.pull a).entry hi).negQ.addQ
      ((mode.pull a).iteQ (Run.zeroQ D) diff)
  · refine nn.vector fun D a hv ↦ ?_
    refine (mode.pull a).iteQ ((tables.len.pull a).sumQ fun F b hj ↦ ?_) (Run.zeroQ D)
    have ends := ((tables.pull (b.trans a)).get hj).fst
    have mult := ((prices.pull (b.trans a)).get hj).fractionValues
    refine ends.len.sumQ fun L d hi ↦ ?_
    have left := (((ends.pull d).get hi).eqFin (hv.pull (d.trans b))).iteQ
      (Run.oneQ L) (Run.zeroQ L)
    have right := (((ends.pull d).get (intervalsFromDual_aux_prev hi)).eqFin
      (hv.pull (d.trans b))).iteQ (Run.oneQ L) (Run.zeroQ L)
    exact ((mult.pull d).entry hi).mulQ (left.subQ right)

private theorem intervalsFromDual_aux_output_code {solve : LPSolver} (prog : LPProgram.{1} solve)
    (arg : SP E intervalsFromDual_aux_read) :
    SP E (fun u ↦
      let C := intervalsFromDual_aux_ordinary u.P u.m u.B u.a solve
      .pair (intervalsFromDual_aux_first (e := u.e) (n := u.n) C).input
        (intervalsFromDual_aux_last (e := u.e) (n := u.n) C).input) := by
  have arcs := arg.fst.snd.fst.snd.snd.fst
  have bounds := intervalsFromDual_aux_closed_code arcs.snd.fst.fst arcs.snd.fst.snd
  have hd := intervalsFromDual_aux_join_code bounds (intervalsFromDual_aux_extra_code arg).snd
  have hc := intervalsFromDual_aux_solve_code prog (intervalsFromDual_aux_matrix_code arg)
    (intervalsFromDual_aux_cost_code arg) hd
  have ne := arcs.fst.len
  have nn := arg.fst.snd.fst.fst
  let e := intervalsFromDual_aux_input.e
  let n := intervalsFromDual_aux_input.n
  refine Run.both (P := fun _ _ ↦ True) (Q := fun _ _ ↦ True)
    ((ne.vec fun _ l hi ↦ ?_).both (ne.vec fun _ l hi ↦ ?_))
    ((nn.vec fun _ l hi ↦ ?_).both (nn.vec fun _ l hi ↦ ?_))
  · exact (hc.fst.pull l).get (i := fun i : Steps e ↦ i.2.castAdd (n i.1)) hi
  · exact (hc.snd.pull l).get (i := fun i : Steps e ↦ i.2.castAdd (n i.1)) hi
  · exact (hc.fst.pull l).get (i := fun i : Steps n ↦ i.2.natAdd (e i.1)) ((ne.pull l).add hi)
  · exact (hc.snd.pull l).get (i := fun i : Steps n ↦ i.2.natAdd (e i.1)) ((ne.pull l).add hi)

end DualIntervals

namespace DualIntervals
open LP Certificates
local notation "Inputs" => intervalsFromDual_aux_input

private def intervalsFromDual_aux_fees (u : Inputs) (j : Fin u.k) : Vec ℚ 3 :=
  fun i ↦ if u.m.isRight then (u.a.terminal j).val i else u.a.balance.val (u.P.terminals j i)

private def intervalsFromDual_aux_value (u : Inputs) (j : Fin u.k) : ℚ :=
  u.a.price.val j - intervalsFromDual_aux_fees u j ⬝ᵥ (u.a.mean j).val

private theorem intervalsFromDual_aux_rate_cast (u : Inputs) (j : Fin u.k) :
    toReal (intervalsFromDual_aux_fees u j) = fee u.P u.m u.a.prices j ∧
    (intervalsFromDual_aux_value u j : ℝ) =
      term u.P u.m u.a.prices j (u.a.point.q j) (u.a.point.price j) := by
  have h : toReal (intervalsFromDual_aux_fees u j) = fee u.P u.m u.a.prices j := by
    ext i
    unfold intervalsFromDual_aux_fees
    cases u.m <;> rfl
  refine ⟨h,?_⟩
  rw [intervalsFromDual_aux_value,Rat.cast_sub,← cast_dot,h]
  rfl

private theorem intervalsFromDual_aux_tables_code {E : Env Inputs}
    (arg : SP E intervalsFromDual_aux_read)
    {l h : ∀ u : Inputs, Fin u.k → Triple}
    (hw : ∀ u j, intervalsFromDual_aux_trace u.P u.m u.J u.a.point u.a.prices j (l u j) (h u j)) :
    SP E (fun u ↦ .vec u.k fun j ↦ (intervalsFromDual_aux_closed (l u j) (h u j)).input) := by
  have tables := arg.fst.snd.fst.snd.snd.snd
  have data := arg.snd
  refine tables.len.vec fun D a hj ↦ ?_
  have table := (tables.pull a).get hj
  have price := ((data.snd.snd.pull a).get hj).fractionValues
  have bal := data.snd.fst.fractionValues.pull a
  have hr : SP D (fun i ↦ .rats (intervalsFromDual_aux_fees i.1 i.2)) := by
    refine (Run.const D 3).vector fun F b hi ↦ ?_
    exact (arg.fst.fst.holds.pull (b.trans a)).iteQ ((price.pull b).entry hi)
      ((bal.pull b).entry ((table.fst.pull b).get hi))
  have hb := ((data.fst.snd.snd.snd.fractionValues.pull a).entry hj).subQ
    (hr.dot (((data.fst.snd.snd.fst.pull a).get hj).fractionValues))
  refine intervalsFromDual_aux_scan (Ω := Steps intervalsFromDual_aux_input.k) (H := fun i ↦ i.1.H) (g := fun i ↦ i.1.g)
    (T := fun i ↦ i.1.P.table i.2) (w := fun i ↦ i.1.P.prices i.2)
    (J := fun i ↦ i.1.J i.2) (b := fun i ↦ intervalsFromDual_aux_value i.1 i.2)
    table.snd ((arg.fst.snd.snd.fst.pull a).get hj) hr hb (fun i ↦ i.1.P.displayed i.2) ?_
  intro i
  rw [(intervalsFromDual_aux_rate_cast i.1 i.2).1,(intervalsFromDual_aux_rate_cast i.1 i.2).2]
  exact (hw i.1 i.2).2.2.2.2

private theorem intervalsFromDual_aux_program {solve : LPSolver} (ok : LPCorrect solve)
    (prog : LPProgram.{1} solve) {E : Env Inputs} (arg : SP E intervalsFromDual_aux_read) :
    ∃ y, SP E y ∧ ∀ u, RefinedIntervals u.P u.m u.B u.J u.a.point u.a.prices (y u) := by
  choose l h hw using fun u : Inputs ↦ intervalsFromDual_aux_window u.P u.m u.B u.J
    u.a.point u.a.prices u.graph u.dual
  have ordinary := intervalsFromDual_aux_output_code prog arg
  have tables := intervalsFromDual_aux_tables_code arg hw
  refine ⟨_,ordinary.fst.both (ordinary.snd.both tables),fun u ↦ ⟨_,_,_,rfl,?_⟩⟩
  exact intervalsFromDual_aux_combine u.P u.m u.B u.J u.a.point u.a.prices u.dual
    (intervalsFromDual_aux_ordinary_ok u.P u.m u.B u.J u.a solve ok u.dual) (hw u)

end DualIntervals

namespace DualIntervals

open Certificates

section
variable {Ω : Type*} {N r : Ω → ℕ}
private theorem intervalsFromDual_aux_bounds_words {B : ∀ u, Bounds (Fin (r u))}
    (hr : Time N r) : Time N fun u ↦ (B u).input.words :=
  WordCost.pair (WordCost.vec hr (.const 3))
    (WordCost.vec hr (.const 3))

end

omit [AddCommGroup G] in
private theorem intervalsFromDual_aux_table_size (T : Table G) :
    T.size ≤ T.domain.card * Fintype.card G := by
  let f (i : Fin T.size) : ↥T.domain × G := (⟨(T.row i).q,T.row_mem i⟩,(T.row i).h)
  have inj : Function.Injective f := by
    intro i j e
    exact T.distinct (congrArg (fun v : ↥T.domain × G ↦ (v.1.val,v.2)) e)
  simpa using Fintype.card_le_of_injective f inj

omit [AddCommGroup G] [Fintype G] in
private theorem intervalsFromDual_aux_k (P : TableGraph G n e k) : k ≤ P.dimensions := by
  have h : ∑ _ : Fin k, 1 ≤ ∑ i, (P.table i).domain.card := by
    apply Finset.sum_le_sum
    intro i _
    exact Finset.card_pos.mpr ⟨_,(P.table i).row_mem ⟨0,(P.table i).nonempty⟩⟩
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at h
  unfold TableGraph.dimensions
  omega

local notation "Inputs" => intervalsFromDual_aux_input
local notation "N" => intervalsFromDual_aux_size
local notation "pWords" => WordCost.pair
local notation "vWords" => WordCost.vec

private theorem intervalsFromDual_aux_words : Time N fun u ↦ (intervalsFromDual_aux_src u).words := by
  have hn : Time N (fun u ↦ u.n) := Small.base.mono fun u ↦ by
    unfold intervalsFromDual_aux_size TableGraph.dimensions; omega
  have he : Time N (fun u ↦ u.e) := Small.base.mono fun u ↦ by
    unfold intervalsFromDual_aux_size TableGraph.dimensions; omega
  have hk : Time N (fun u ↦ u.k) := Small.base.mono fun u ↦
    (intervalsFromDual_aux_k u.P).trans (Nat.le_add_right _ _)
  have hm : Time N (fun u ↦ Fintype.card u.H) :=
    Small.base.mono fun _ ↦ Nat.le_add_left _ _
  have hr : Time (fun i : Steps (fun u : Inputs ↦ u.k) ↦ N i.1)
      (fun i ↦ (i.1.P.table i.2).size) := by
    refine (Small.base.mul (hm.pull Sigma.fst)).mono fun i ↦
      (intervalsFromDual_aux_table_size _).trans (Nat.mul_le_mul_right _ ?_)
    have h := Finset.single_le_sum (f := fun j ↦ (i.1.P.table j).domain.card)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i.2)
    unfold intervalsFromDual_aux_size TableGraph.dimensions
    omega
  have tail : Time N (fun u ↦ (intervalsFromDual_aux_tail u).words) := by
    have b : Time N (fun u ↦ u.B.input.words) := intervalsFromDual_aux_bounds_words hn
    refine (((hn.add hn).add b).add (.const 2)).mono fun u ↦ ?_
    unfold intervalsFromDual_aux_tail
    split
    · simp [Value.integerVector]; omega
    · rename_i v
      rw [Value.words,Value.words]
      omega
  have labels : Time N (fun u ↦ (Value.pair (.fixedTable u.g)
      (.pair (.labels u.g u.P.D.gain) (.groupIndex u.g u.P.target))).words) := by
    have cells := ((hm.mul hm).add hm).add (.const 1)
    have grid := ((hm.mul cells).add hm).add (.const 1)
    have gain := ((he.mul hm).add he).add (.const 1)
    exact ((grid.add ((gain.add hm).add (.const 1))).add (.const 1)).mono fun u ↦
      labelWords ⟨_,u.H,u.group,u.g,u.P.D.gain,u.P.target⟩
  have tables : Time N (fun u ↦ (Value.vec u.k (u.P.tableInput u.g)).words) := by
    refine vWords hk (pWords (vWords (.const 3) ?_)
      (pWords (vWords hr (pWords (.const 7) ?_)) (WordCost.fractions hr)))
    · exact ((hn.pull Sigma.fst).pull Sigma.fst).mono fun i ↦
        (i.1.1.P.terminals i.1.2 i.2).isLt
    · exact ((hm.pull Sigma.fst).pull Sigma.fst).mono fun i ↦
        (i.1.1.g.symm ((i.1.1.P.table i.1.2).row i.2).h).isLt
  have graph : Time N (fun u ↦ (u.P.input u.g).words) := by
    refine pWords (hn.add (.const 1)) (pWords labels (pWords (pWords (vWords he (pWords ?_ ?_))
      (pWords (pWords (vWords he (.const 1)) (vWords he (.const 1)))
        (WordCost.fractions he))) tables))
    · exact (hn.pull Sigma.fst).mono fun i ↦ (i.1.P.D.tail i.2).isLt
    · exact (hn.pull Sigma.fst).mono fun i ↦ (i.1.P.D.head i.2).isLt
  simp only [intervalsFromDual_aux_read_eq]
  exact pWords (pWords (.const 1) (pWords graph
    (pWords (vWords hk (intervalsFromDual_aux_bounds_words (.const 3))) tail)))
    (pWords (pWords (WordCost.fractions he)
      (pWords (WordCost.fractions hn)
        (pWords (vWords hk (WordCost.fractions (.const 3)))
          (WordCost.fractions hk))))
      (pWords (WordCost.fractions hn)
        (vWords hk (WordCost.fractions (.const 3)))))

end DualIntervals

namespace DualIntervals
open Certificates
local notation "Inputs" => intervalsFromDual_aux_input

private def intervalsFromDual_aux_accept (u : Inputs) :=
  RefinedIntervals u.P u.m u.B u.J u.a.point u.a.prices

private theorem intervalsFromDual_aux_empty (u : Inputs) (hn : u.n = 0)
    (y : Value) (hy : intervalsFromDual_aux_accept u y) :
    y = .pair (.fractions u.a.x) (.pair (.fractions u.a.φ) (.vec u.k fun j ↦ (u.J j).input)) := by
  obtain ⟨U,V,W',rfl,_⟩ := hy
  have arc (i : Fin u.e) : False := by have := (u.P.D.head i).isLt; omega
  have table (j : Fin u.k) : False := by have := (u.P.terminals j 0).isLt; omega
  have empty {r : ℕ} (D : Bounds (Fin r)) (v : Fractions r) (h : ∀ i : Fin r, False) :
      D.input = Value.fractions v := by
    unfold Bounds.input Value.fractions Value.ends Value.integerVector Value.rats
    congr 2 <;> funext i <;> exact (h i).elim
  rw [empty U u.a.x arc,empty V u.a.φ (fun i ↦ by have := i.isLt; omega)]
  congr 3
  funext j
  exact (table j).elim

private theorem intervalsFromDual_aux_run :
    ∃ (q : ICode) (d f : ℕ), ∀ u : Inputs,
      Runs q d f (intervalsFromDual_aux_size u) (intervalsFromDual_aux_src u)
        (intervalsFromDual_aux_accept u) := by
  obtain ⟨solve,ok,prog⟩ := lpProgram.{1}
    OAI.Optimization.LinearProgramming.strongly_polynomial_optimization
  have words : Time intervalsFromDual_aux_size (fun i ↦ (intervalsFromDual_aux_read i).words) := by
    simpa only [intervalsFromDual_aux_read_eq] using intervalsFromDual_aux_words
  let E := make intervalsFromDual_aux_size intervalsFromDual_aux_read words
  obtain ⟨y,hy,ha⟩ := intervalsFromDual_aux_program ok prog (show SP E intervalsFromDual_aux_read
    from Run.arg _)
  have h : Act E y := by
    have arg : Act E intervalsFromDual_aux_read := Act.arg E rfl
    apply arg.snd.snd.fst.fst.len.byZero
    · let F := E.on fun i ↦ i.n = 0
      have a : Act F (fun i ↦ intervalsFromDual_aux_read i.1) := Act.arg F rfl
      have e (i : {u : Inputs // u.n = 0}) := intervalsFromDual_aux_empty i.1 i.2 _ (ha i.1)
      simp only [e]
      exact a.snd.fst.fst.pair (a.snd.fst.snd.fst.pair a.fst.snd.snd.fst)
    · let F := E.on fun i ↦ ¬i.n = 0
      have a : Act F (fun i ↦ intervalsFromDual_aux_read i.1) := Act.arg F rfl
      exact Act.begin (E := F) (fun _ ↦ rfl) a a.snd.snd.fst
        (fun i ↦ Nat.pos_of_ne_zero i.2) (hy.pull (E.on_lift _))
  simp only [intervalsFromDual_aux_read_eq]
  exact Act.finish (accept := intervalsFromDual_aux_accept) h ha

private theorem intervalsFromDual_aux_scale (m s t d : ℕ) :
    (s + m + t + 2)^d ≤ (m+1)^d * (s+t+2)^d := by
  rw [← mul_pow]
  apply Nat.pow_le_pow_left
  nlinarith

end DualIntervals

open DualIntervals in
/-- Claim 4.A (Intervals from the dual). In the proof of Lemma 4.6 assume restricted
domains and an optimal primal-dual pair. The tightened bounds select exactly the integral
assignments of LP value. Construct these intervals in strongly polynomial time from
rational LP data, retaining the given optimum and its mean traces. The trace boxes
select precisely the tilted minimizers on W, as needed by the second LP. The degrees are
computable from the group order and the coefficient may depend on the group. -/
theorem intervalsFromDual :
    (∀ (P : TableGraph G n e k) mode B J z π, GraphProblem P mode → PrimalDual P mode B J z π →
      ∃ U V W', SelectsOptima P mode B J z π U V W') ∧
    ∃ (q : ICode) (time bits : ℕ → ℕ), Computable time ∧ Computable bits ∧
    ∀ (H : Type) [AddCommGroup H] [Fintype H], ∃ C : ℕ,
      let d := time (Fintype.card H)
      let f := bits (Fintype.card H)
      ∀ {n e k : ℕ} (g : Fin (Fintype.card H) ≃ H) (P : TableGraph H n e k)
        mode B J (a : RationalPair n e k), GraphProblem P mode →
        PrimalDual P mode B J a.point a.prices →
        Runs q d f P.dimensions (tighteningInput g P mode B J a)
          (RefinedIntervals P mode B J a.point a.prices) C := by
  refine ⟨intervalsFromDual_aux_real, ?_⟩
  obtain ⟨q,d,f,run⟩ := intervalsFromDual_aux_run
  refine ⟨q,fun _ ↦ d,fun _ ↦ f,Computable.const _,Computable.const _,?_⟩
  intro H _ _
  let m := Fintype.card H
  refine ⟨max ((m+1)^d) ((m+1)^f),?_⟩
  dsimp only
  intro n e k g P mode B J a hp hz
  obtain ⟨t,y,he,hc,ht,hb,hy⟩ := run ⟨H,n,e,k,g,P,mode,B,J,a,hp,hz⟩
  refine ⟨t,y,he,hc,?_,?_,hy⟩
  · rw [one_mul] at ht
    exact ht.trans ((intervalsFromDual_aux_scale m P.dimensions 0 d).trans
      (Nat.mul_le_mul_right _ (le_max_left _ _)))
  · rw [one_mul] at hb
    exact hb.trans ((intervalsFromDual_aux_scale m P.dimensions (tighteningInput g P mode B J a).width f).trans
      (Nat.mul_le_mul_right _ (le_max_right _ _)))

/-! ### The two linear programs of Lemma 4.6

The common columns are the ordinary arc variables, the three trace coordinates
per table and the potentials. The rows used in just one mode are zero in the
other. The first LP adds the table distributions, and the second keeps only the
common columns with the bounds returned by Claim 4.A.
-/

namespace OrdinaryOptimization

open DualIntervals LP Circuits Certificates Intervals Finset

private abbrev optimizationWithoutLabel_aux_edges (e k : ℕ) :=
  Fin e ⊕ (Fin k × Fin 3)
private abbrev optimizationWithoutLabel_aux_cols (n e k : ℕ) :=
  optimizationWithoutLabel_aux_edges e k ⊕ Fin n
private abbrev optimizationWithoutLabel_aux_rows (n e k : ℕ) :=
  ((Fin n ⊕ Fin k) ⊕ optimizationWithoutLabel_aux_edges e k) ⊕ Fin n

local notation "Arcs" => optimizationWithoutLabel_aux_edges
local notation "Cols" => optimizationWithoutLabel_aux_cols
local notation "Rows" => optimizationWithoutLabel_aux_rows

private def optimizationWithoutLabel_aux_vec {K : Type} (x : Vec K e) (φ : Vec K n)
    (q : Fin k → Vec K 3) : Cols n e k → K :=
  Sum.elim (Sum.elim x (Function.uncurry q)) φ

variable (P : TableGraph G n e k) (m : Problem n)

/-- The flow columns for the tables end at a new vertex of balance zero. -/
private def optimizationWithoutLabel_aux_flow : Matrix (Fin n ⊕ Fin k) (Arcs e k) ℤ :=
  let s : Arcs e k → Fin n ⊕ Fin k := Sum.elim (fun i ↦ Sum.inl (P.D.tail i))
    (fun p : Fin k × Fin 3 ↦ Sum.inl (P.terminals p.1 p.2))
  let t := Sum.elim (fun i ↦ Sum.inl (P.D.head i))
    (fun p : Fin k × Fin 3 ↦ Sum.inr p.1)
  fun v a ↦ (if s a = v then 1 else 0) - (if t a = v then 1 else 0)

/-- The variable on each ordinary or table arc equals a potential difference. -/
private def optimizationWithoutLabel_aux_pot : Matrix (Arcs e k) (Fin n) ℤ :=
  let s := Sum.elim P.D.tail (fun p : Fin k × Fin 3 ↦ P.terminals p.1 p.2)
  let t := Sum.elim P.D.head (fun p : Fin k × Fin 3 ↦ P.terminals p.1 (p.2-1))
  fun a v ↦ (if s a = v then 1 else 0) - (if t a = v then 1 else 0)

private def optimizationWithoutLabel_aux_A : Matrix (Rows n e k) (Cols n e k) ℤ :=
  let F := (optimizationWithoutLabel_aux_flow P).fromCols (0 : Matrix _ (Fin n) ℤ)
  let D := (1 : Matrix (Arcs e k) (Arcs e k) ℤ).fromCols (optimizationWithoutLabel_aux_pot P)
  let L : Matrix (Fin n) (Cols n e k) ℤ := fun i ↦
    if ¬m.isRight ∨ i.val = intervalsFromDual_aux_anchor m then Pi.single (.inr i) 1 else 0
  ((if m.isRight then 0 else F).fromRows (if m.isRight then D else 0)).fromRows L

private def optimizationWithoutLabel_aux_rhs : Rows n e k → ℤ :=
  Sum.elim (Sum.elim (Sum.elim (Sum.elim id (fun _ ↦ 0) m) 0) 0) 0

theorem incidenceOfFunctions {I J : Type} [Fintype I] [Fintype J]
    [DecidableEq I] (s t : J → I) :
    TotallyUnimodular (fun i j ↦ (if s j = i then 1 else 0) - (if t j = i then 1 else 0) :
      Matrix I J ℤ) := by
  let a := Fintype.equivFin I
  let b := Fintype.equivFin J
  let D : Digraph (Fintype.card I) (Fintype.card J) := ⟨a ∘ t ∘ b.symm,a ∘ s ∘ b.symm⟩
  have eq : D.incidence.submatrix a b = (fun i j ↦ (if s j = i then 1 else 0) -
      (if t j = i then 1 else 0) : Matrix I J ℤ) := by
    ext i j
    simp [D,Digraph.incidence]
  rw [← eq]
  exact (incidence_tu D).submatrix a b

private theorem optimizationWithoutLabel_aux_zero_rows {I J K : Type} [DecidableEq J]
    {A : Matrix I J ℤ} (h : TotallyUnimodular A) :
    TotallyUnimodular (A.fromRows (0 : Matrix K J ℤ)) := by
  apply h.fromRows_unitlike
  rintro ⟨j⟩ _
  exact ⟨j,0,by ext; simp [Pi.single_apply]⟩

omit [AddCommGroup G] [Fintype G] in
private theorem optimizationWithoutLabel_aux_tu :
    TotallyUnimodular (optimizationWithoutLabel_aux_A P m) := by
  have hf : TotallyUnimodular (optimizationWithoutLabel_aux_flow P) :=
    incidenceOfFunctions _ _
  have hd : TotallyUnimodular (optimizationWithoutLabel_aux_pot P) :=
    (incidenceOfFunctions
      (Sum.elim P.D.tail (fun p : Fin k × Fin 3 ↦ P.terminals p.1 p.2))
      (Sum.elim P.D.head (fun p : Fin k × Fin 3 ↦ P.terminals p.1 (p.2-1)))).transpose
  unfold optimizationWithoutLabel_aux_A
  dsimp only
  refine Matrix.IsTotallyUnimodular.fromRows_unitlike ?_ ?_
  · cases m with
    | inl b =>
      apply optimizationWithoutLabel_aux_zero_rows
      apply (transpose_isTotallyUnimodular_iff _).mp
      simp only [Sum.isRight_inl,Bool.false_eq_true,ite_false,transpose_fromCols,transpose_zero]
      exact optimizationWithoutLabel_aux_zero_rows hf.transpose
    | inr v =>
      have swap {I J K : Type} {A : Matrix I K ℤ} {B : Matrix J K ℤ}
          (h : TotallyUnimodular (A.fromRows B)) : TotallyUnimodular (B.fromRows A) := by
        have eq : (A.fromRows B).submatrix (Equiv.sumComm J I) id = B.fromRows A := by
          ext (i|i) j <;> rfl
        rw [← eq]
        exact h.submatrix _ _
      have hu : TotallyUnimodular
          ((1 : Matrix (Arcs e k) (Arcs e k) ℤ).fromCols (optimizationWithoutLabel_aux_pot P)) := by
        apply (transpose_isTotallyUnimodular_iff _).mp
        rw [transpose_fromCols,transpose_one]
        exact swap ((fromRows_one_isTotallyUnimodular_iff _).mpr hd.transpose)
      exact swap (optimizationWithoutLabel_aux_zero_rows (K := Fin n ⊕ Fin k) hu)
  · intro _ i
    split
    · exact ⟨.inr i,1,rfl⟩
    · exact ⟨.inr i,0,by ext; simp [Pi.single_apply]⟩

local notation "A₀" => optimizationWithoutLabel_aux_A
local notation "b₀" => optimizationWithoutLabel_aux_rhs
local notation "pack" => optimizationWithoutLabel_aux_vec

private def optimizationWithoutLabel_aux_out {K : Type} [CommRing K]
    (x : Vec K e) (q : Fin k → Vec K 3) (v : Fin n) :=
  (∑ i, if P.D.tail i = v then x i else 0) - (∑ i, if P.D.head i = v then x i else 0) +
    ∑ j, ∑ a, if P.terminals j a = v then q j a else 0

local notation "outflow" => optimizationWithoutLabel_aux_out

omit [AddCommGroup G] [Fintype G] in
private theorem optimizationWithoutLabel_aux_entries :
    A₀ P m = (fun i j ↦ Sum.elim
      (Sum.elim
        (fun v ↦ if m.isRight then 0 else Sum.elim
          (optimizationWithoutLabel_aux_flow P v) (fun _ ↦ 0) j)
        (fun a ↦ if m.isRight then Sum.elim (fun d ↦ if a = d then 1 else 0)
          (optimizationWithoutLabel_aux_pot P a) j else 0))
      (fun v ↦ if ¬m.isRight ∨ v.val = intervalsFromDual_aux_anchor m then
        if j = .inr v then 1 else 0 else 0) i) := by
  ext (r|w) j
  · rcases r with v|a <;> cases j <;> cases m <;> rfl
  · change (if ¬m.isRight ∨ w.val = intervalsFromDual_aux_anchor m then
      (Pi.single (Sum.inr w : Cols n e k) 1 : Cols n e k → ℤ) else 0) j =
        if ¬m.isRight ∨ w.val = intervalsFromDual_aux_anchor m then
          if j = .inr w then 1 else 0 else 0
    split <;> simp [Pi.single_apply]

omit [AddCommGroup G] [Fintype G] in
private theorem optimizationWithoutLabel_aux_flow_value (b : Vec ℤ n)
    (x : Vec ℝ e) (φ : Vec ℝ n) (q : Fin k → Vec ℝ 3) :
    realMat (A₀ P (.inl b)) *ᵥ pack x φ q =
      Sum.elim (Sum.elim (Sum.elim (outflow P x q) (fun j ↦ -(∑ i, q j i))) 0) φ := by
  ext (((v|j)|a)|i) <;>
    simp only [realMat,mulVec,dotProduct,Matrix.map_apply] <;>
      simp [optimizationWithoutLabel_aux_entries,optimizationWithoutLabel_aux_flow,
        optimizationWithoutLabel_aux_out,optimizationWithoutLabel_aux_vec,
        Fintype.sum_sum_type,Fintype.sum_prod_type,ite_mul,sub_mul,sum_sub_distrib] <;> ring_nf
  rw [sum_comm]
  simp

omit [AddCommGroup G] [Fintype G] in
private theorem optimizationWithoutLabel_aux_pot_value (v : Fin n)
    (x : Vec ℝ e) (φ : Vec ℝ n) (q : Fin k → Vec ℝ 3) :
    realMat (A₀ P (.inr v)) *ᵥ pack x φ q =
      Sum.elim (Sum.elim (0 : Fin n ⊕ Fin k → ℝ) (Sum.elim
        (fun i ↦ x i + (φ (P.D.tail i) - φ (P.D.head i)))
        (fun p : Fin k × Fin 3 ↦ q p.1 p.2 +
          (φ (P.terminals p.1 p.2) - φ (P.terminals p.1 (p.2-1))))))
        (fun i ↦ if i = v then φ i else 0) := by
  have cast (i : Fin n) : (∑ x, (↑(if i = x then (1 : ℤ) else 0) : ℝ) * φ x) = φ i := by
    rw [sum_eq_single i] <;> simp
    intro j hj
    simp [Ne.symm hj]
  ext ((a|i)|j)
  · simp only [realMat,mulVec,dotProduct,Matrix.map_apply]
    simp [optimizationWithoutLabel_aux_entries,optimizationWithoutLabel_aux_vec]
  · cases i <;>
      simp only [realMat,mulVec,dotProduct,Matrix.map_apply] <;>
      simp [optimizationWithoutLabel_aux_entries,optimizationWithoutLabel_aux_pot,
        optimizationWithoutLabel_aux_vec,Fintype.sum_sum_type,ite_mul,sub_mul,
        sum_sub_distrib,Function.uncurry] <;> exact congrArg₂ (· - ·) (cast _) (cast _)
  · by_cases h : j = v <;>
      simp only [realMat,mulVec,dotProduct,Matrix.map_apply] <;>
      simp [optimizationWithoutLabel_aux_entries,intervalsFromDual_aux_anchor,
        optimizationWithoutLabel_aux_vec,Fin.val_inj,h,ite_mul]

private def optimizationWithoutLabel_aux_duals (y : Rows n e k → ℝ) : Prices n k :=
  (fun i ↦ y (.inl (.inl (.inl i))),fun j a ↦ y (.inl (.inr (.inr (j,a)))))

omit [AddCommGroup G] [Fintype G] in
private theorem optimizationWithoutLabel_aux_tilt_zero (z : RelaxationPoint n e k) :
    tilted P m 0 z = ratVec ℝ P.price.val ⬝ᵥ z.x + ∑ j, z.price j := by
  cases m <;> simp [tilted]

omit [AddCommGroup G] [Fintype G] in
private theorem optimizationWithoutLabel_aux_out_dot (x : Vec ℝ e) (q : Fin k → Vec ℝ 3)
    (r : Vec ℝ n) :
    r ⬝ᵥ outflow P x q = (∑ i, (r (P.D.tail i) - r (P.D.head i)) * x i) +
      ∑ j, ∑ a, r (P.terminals j a) * q j a := by
  simp only [dotProduct,optimizationWithoutLabel_aux_out,mul_add,mul_sub,Finset.mul_sum,sum_add_distrib,
    sum_sub_distrib,sub_mul]
  rw [sum_comm,sum_comm (f := fun v i ↦ r v * (if P.D.head i = v then x i else 0)),
    sum_comm (s := (univ : Finset (Fin n)))]
  simp [mul_ite,sum_comm (s := (univ : Finset (Fin n))) (t := (univ : Finset (Fin 3)))]

variable (B : Bounds (Fin n)) (J : Fin k → Bounds (Fin 3))

omit [AddCommGroup G] [Fintype G] in
private theorem optimizationWithoutLabel_aux_correction (z : RelaxationPoint n e k)
    (hz : ProductDomain P m B J z) (y : Rows n e k → ℝ) :
    tilted P m (optimizationWithoutLabel_aux_duals y) z =
      tilted P m 0 z + y ⬝ᵥ ((fun i ↦ ((b₀ m i : ℤ) : ℝ)) -
        realMat (A₀ P m) *ᵥ pack z.x z.φ z.q) := by
  rw [optimizationWithoutLabel_aux_tilt_zero]
  cases m with
  | inl b =>
    have sum (j) : ∑ a, z.q j a = 0 := by
      have hc : Convex ℝ {p : Vec ℝ 3 × ℝ | ∑ a, p.1 a = 0} := by
        rintro u (hu : ∑ a, u.1 a = 0) v (hv : ∑ a, v.1 a = 0) s t _ _ _
        simp [sum_add_distrib,← mul_sum,hu,hv]
      refine convexHull_min ?_ hc (hz.2.2.2 j)
      rintro _ ⟨q,⟨hq,_⟩,rfl⟩
      have h := (P.table j).lattice hq
      simp only [W,Set.mem_ofPred_eq] at h
      simp [Fin.sum_univ_succ,intVec,← Int.cast_add,h,← add_assoc]
    rw [optimizationWithoutLabel_aux_flow_value,hz.2.2.1]
    let r : Vec ℝ n := fun i ↦ y (.inl (.inl (.inl i)))
    have hr := optimizationWithoutLabel_aux_out_dot P z.x z.q r
    simp [tilted,optimizationWithoutLabel_aux_duals,optimizationWithoutLabel_aux_rhs,dotProduct,Fintype.sum_sum_type,sum,
      mul_sub,sum_sub_distrib,intVec,sub_mul]
    simp [r,dotProduct,sub_mul,sum_sub_distrib] at hr
    linarith
  | inr v =>
    rw [optimizationWithoutLabel_aux_pot_value]
    obtain ⟨ha,_,he⟩ := hz.2.2.1
    have hv (j) : (if j = v then z.φ j else 0) = 0 := by split <;> simp_all only
    have he' (i) : z.x i + (z.φ (P.D.tail i) - z.φ (P.D.head i)) = 0 := by rw [he]; ring
    simp [tilted,optimizationWithoutLabel_aux_duals,optimizationWithoutLabel_aux_rhs,dotProduct,
      Fintype.sum_sum_type,Fintype.sum_prod_type,he',hv]
    simp only [← sum_neg_distrib]
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro i _
    ring

omit [AddCommGroup G] [Fintype G] in
private theorem optimizationWithoutLabel_aux_solution {z : RelaxationPoint n e k} {π : Prices n k}
    (hz : PrimalDual P m B J z π) :
    realMat (A₀ P m) *ᵥ pack z.x z.φ z.q = fun i ↦ ((b₀ m i : ℤ) : ℝ) := by
  ext i
  have h := optimizationWithoutLabel_aux_correction P m B J z hz.1 (Pi.single i 1)
  rw [hz.2.1, single_dotProduct,one_mul,Pi.sub_apply] at h
  linarith

omit [AddCommGroup G] [Fintype G] in
private theorem optimizationWithoutLabel_aux_linked (x : Vec ℤ e) (φ : Vec ℤ n) (q : Fin k → Triple)
    (he : realMat (A₀ P m) *ᵥ pack (intVec ℝ x) (intVec ℝ φ) (fun j ↦ intVec ℝ (q j)) =
      fun i ↦ ((b₀ m i : ℤ) : ℝ)) :
    Linked P φ x q m ∧ ∀ j, q j ∈ W := by
  cases m with
  | inl b =>
    rw [optimizationWithoutLabel_aux_flow_value] at he
    refine ⟨⟨?_,?_⟩,?_⟩
    · ext i
      apply Int.cast_injective (α := ℝ)
      exact congrFun he (.inr i)
    · unfold FlowBalance
      ext v
      apply Int.cast_injective (α := ℝ)
      simpa [optimizationWithoutLabel_aux_rhs,optimizationWithoutLabel_aux_out,intVec,
        ArcEndpoints.outflow,contribution,sum_apply] using congrFun he (.inl (.inl (.inl v)))
    · intro j
      have h := congrFun he (.inl (.inl (.inr j)))
      simp [optimizationWithoutLabel_aux_rhs,intVec,Fin.sum_univ_succ] at h
      simp [W]
      exact_mod_cast (show ((q j 0 : ℝ) + q j 1 + q j 2) = 0 by linarith)
  | inr v =>
    rw [optimizationWithoutLabel_aux_pot_value] at he
    have hq : q = Q P φ := by
      ext j i
      have h := congrFun he (.inl (.inr (.inr (j,i))))
      simp [optimizationWithoutLabel_aux_rhs,intVec] at h
      exact_mod_cast (show (q j i : ℝ) = (φ (P.terminals j (i-1)) : ℝ) -
        φ (P.terminals j i) by linarith)
    refine ⟨⟨?_,?_,hq⟩,?_⟩
    · simpa [optimizationWithoutLabel_aux_rhs,intVec] using congrFun he (.inr v)
    · ext i
      have h := congrFun he (.inl (.inr (.inl i)))
      simp [optimizationWithoutLabel_aux_rhs,intVec] at h
      exact_mod_cast (show (x i : ℝ) = (φ (P.D.head i) : ℝ) - φ (P.D.tail i) by linarith)
    · intro j
      rw [hq]
      change (φ (P.terminals j 2) - φ (P.terminals j 0)) +
        (φ (P.terminals j 0) - φ (P.terminals j 1)) +
        (φ (P.terminals j 1) - φ (P.terminals j 2)) = 0
      abel

private theorem optimizationWithoutLabel_aux_point (φ : Vec ℤ n) (X : TableAssignment G e k)
    (h : Restricted P m B J φ X) : ProductDomain P m B J (point P φ X) := by
  refine (product_iff P m B J _).mpr ⟨point_part P m B J φ X h,fun j ↦ ?_⟩
  exact subset_convexHull ℝ _ ⟨_,⟨(h.1.2.2.2 j).mem,h.2.2 j⟩,rfl⟩

private theorem optimizationWithoutLabel_aux_success (g : Fin (Fintype.card G) ≃ G)
    (a : RationalPair n e k) (ha : PrimalDual P m B J a.point a.prices)
    (U : Bounds (Fin e)) (V : Bounds (Fin n)) (W' : Fin k → Bounds (Fin 3))
    (hs : SelectsOptima P m B J a.point a.prices U V W')
    (φ : Vec ℤ n) (X : TableAssignment G e k) (c : Fractions 1)
    (hlink : Linked P φ X.x X.q m)
    (ht : TightIntegral U V W' φ X)
    (ho : ∀ j, (P.table j).offers (X.q j) (X.h j) (X.c j))
    (hc : ∀ j, X.c j = traceCost (P.table j) (X.q j)) (hv : (c.val 0 : ℝ) = tilted P m 0 a.point) :
    OrdinaryReply g P m B J (withResult (ordinaryOutput g m φ X c a.balance a.terminal)) := by
  have h := hs.2.1 _ ht.1
  have hx : Restricted P m B J φ X :=
    ⟨⟨hlink,fun i ↦ Int.cast_le (R := ℝ) |>.mp (h.1 i),
      fun i ↦ Int.cast_le (R := ℝ) |>.mp (h.2 i),ho⟩,fun e ↦ hs.2.2.1 e _ ht.2.1,
      fun j ↦ hs.2.2.2.1 j _ (ht.2.2 j)⟩
  have eq := (hs.2.2.2.2.2 _ _ hx).mpr ht
  have he : (P.cost X : ℝ) = tilted P m 0 a.point := by
    simpa only [TableGraph.cost,integralCost,hc] using eq
  refine .inr ⟨φ,X,c,a.balance,a.terminal,hx,Rat.cast_injective (α := ℝ) (hv.trans he.symm),rfl,?_,?_,?_⟩
  · have hp := optimizationWithoutLabel_aux_point P m B J φ X hx
    have hpoint : ratVec ℝ X.c = fun j ↦ (traceCost (P.table j) (X.q j) : ℝ) := by
      ext j; simp [ratVec,hc]
    rw [hpoint]
    change PrimalDual P m B J (point P φ X) a.prices
    refine ⟨hp,fun σ ↦ ?_,fun w hw ↦ ?_⟩
    · rw [point_value _ _ _ _ _ hx.1,point_value _ _ _ _ _ hx.1]
    · rw [point_value _ _ _ _ _ hx.1]
      exact eq.trans_le (ha.2.2 w hw)
  · intro ψ Y hy
    have hh := ha.2.2 _ (optimizationWithoutLabel_aux_point P m B J ψ Y hy)
    rw [point_value _ _ _ _ _ hy.1,← he,Rat.cast_le] at hh
    exact hh.trans (add_le_add_right (Finset.sum_le_sum fun j _ ↦ (hy.1.2.2.2 j).cost_le) _)
  · intro Y _ hy _ hm
    simp only [TableGraph.cost,hy,hm,hc]

private def optimizationWithoutLabel_aux_bounds (U : Bounds (Fin e)) (V : Bounds (Fin n))
    (W' : Fin k → Bounds (Fin 3)) : Bounds (Cols n e k) :=
  ⟨pack U.lo V.lo (fun j ↦ (W' j).lo), pack U.hi V.hi (fun j ↦ (W' j).hi)⟩

private theorem optimizationWithoutLabel_aux_bounds_iff (U : Bounds (Fin e)) (V : Bounds (Fin n))
    (W' : Fin k → Bounds (Fin 3)) (x : Vec ℝ e) (φ : Vec ℝ n) (q : Fin k → Vec ℝ 3) :
    (optimizationWithoutLabel_aux_bounds U V W').holds (pack x φ q) ↔ Tight U V W' x φ q := by
  simp only [optimizationWithoutLabel_aux_bounds,Tight,Bounds.holds,RealIntervals,
    optimizationWithoutLabel_aux_vec,Sum.forall,Prod.forall,Sum.elim_inl,Sum.elim_inr,
    Function.uncurry,forall_and]
  tauto

section
variable {I K : Type} [Fintype K] {p d : ℕ} (r : I ≃ Fin p) (t : K ≃ Fin d)
  (A : Matrix I K ℤ) (b : I → ℤ) (D : Bounds K)

private theorem optimizationWithoutLabel_aux_region (w : Vec ℝ d) :
    region (system (A.submatrix r.symm t.symm) (D.lo ∘ t.symm) (D.hi ∘ t.symm))
      (rhs (b ∘ r.symm) (D.lo ∘ t.symm) (D.hi ∘ t.symm)) w ↔
    realMat A *ᵥ (w ∘ t) = (fun i ↦ (b i : ℝ)) ∧ D.holds (w ∘ t) := by
  rw [system_iff]
  unfold Bounds.holds RealIntervals
  apply and_congr
  · rw [funext_iff,funext_iff,← r.forall_congr_right]
    apply forall_congr'
    intro i
    simp only [realMat,mulVec,dotProduct,intVec,Matrix.map_apply,submatrix_apply,
      Function.comp_apply,Equiv.symm_apply_apply]
    rw [← Equiv.sum_comp t]
    simp
  · rw [← t.forall_congr_right (q := fun j ↦ ∀ a, (D.lo ∘ t.symm) j = some a → (a : ℝ) ≤ w j),
        ← t.forall_congr_right (q := fun j ↦ ∀ a, (D.hi ∘ t.symm) j = some a → w j ≤ (a : ℝ))]
    simp

/-- On the second call of Lemma 2.1 all cost coefficients vanish. Its vertex
selection on the bounded feasible region gives integral coordinates. -/
private theorem optimizationWithoutLabel_aux_integral (solve : LPSolver) (ok : LPCorrect solve)
    (htu : TotallyUnimodular A)
    (w : K → ℝ) (hw : realMat A *ᵥ w = (fun i ↦ (b i : ℝ))) (hd : D.holds w) :
    let reply := Displacement.status solve (A.submatrix r.symm t.symm) (b ∘ r.symm)
      (D.lo ∘ t.symm) (D.hi ∘ t.symm) (zeros d)
    ∃ (v : Fractions d) (y : Value) (u : K → ℤ),
      reply = package true true (.pair (.fractions v) y) ∧
      (∀ i, v.val (t i) = u i) ∧
      realMat A *ᵥ (fun i ↦ (u i : ℝ)) = (fun i ↦ (b i : ℝ)) ∧ D.holds (fun i ↦ (u i : ℝ)) := by
  let M := A.submatrix r.symm t.symm
  let C := system M (D.lo ∘ t.symm) (D.hi ∘ t.symm)
  let f := rhs (b ∘ r.symm) (D.lo ∘ t.symm) (D.hi ∘ t.symm)
  have h := correct ok C (whole f) (opposite (zeros d))
  rw [whole_val,opposite_val,zeros_val,neg_zero] at h
  have he : ∀ v, region C f v ↔ realMat A *ᵥ (v ∘ t) = (fun i ↦ (b i : ℝ)) ∧
      D.holds (v ∘ t) := optimizationWithoutLabel_aux_region r t A b D
  have hf : region C f (w ∘ t.symm) := (he _).mpr (by simpa [Function.comp_def] using And.intro hw hd)
  have cast : toReal (intVec ℚ f) = intVec ℝ f := cast_int f
  rcases h with ⟨y,_,hy,he,hlt⟩|⟨_,_,_,_,_,hlt⟩|⟨x,y,hx,feas,_⟩
  · exact (farkas (A := C) hy he hlt (z := w ∘ t.symm) (by rw [cast];exact hf)).elim
  · simp at hlt
  · have hh := Displacement.integralReply (A := M) (b := b ∘ r.symm)
      (l := D.lo ∘ t.symm) (u := D.hi ∘ t.symm) (w := zeros d)
      ok (htu.submatrix _ _) (v := x) (y := .fractions y) (t := true) hx
    have hr := real_feasible (A := C) feas
    rw [cast] at hr
    have hq := (he _).mp hr
    refine ⟨x,_,Displacement.point d (.fractions x) ∘ t,hx,fun i ↦ (congrFun hh _).symm,?_⟩
    rw [← hh,cast_int] at hq
    exact hq

end

section
variable {p d : ℕ} (A : Mat ℤ p d) (b : Vec ℤ p) (l h : Vec (Option ℤ) d)

/-- The sign convention in (4.3) uses the multiplier of the negative
orientation minus that of the positive orientation. -/
private def optimizationWithoutLabel_aux_diff (y : Vec ℝ (p+p+(d+d))) : Vec ℝ p :=
  fun i ↦ y ((i.natAdd p).castAdd (d+d)) - y ((i.castAdd p).castAdd (d+d))

private theorem optimizationWithoutLabel_aux_bound
    (y : Vec ℝ (p+p+(d+d))) (hy : 0 ≤ y) (w : Vec ℝ d) (hw : RealIntervals l h w) :
    -(y ⬝ᵥ (intVec ℝ (rhs b l h) - realMat (system A l h) *ᵥ w)) ≤
      optimizationWithoutLabel_aux_diff y ⬝ᵥ (intVec ℝ b - realMat A *ᵥ w) := by
  let C := stack (-(limits l)) (limits h)
  let f := Fin.append (-(ends l)) (ends h)
  have hc : region C f w := by
    unfold C f
    rw [stackReal,negative]
    apply And.intro <;> intro i
    · cases e : l i <;> simp [lower,ends,intVec,e]
      exact hw.1 i _ e
    · cases e : h i <;> simp [lower,ends,intVec,e]
      exact hw.2 i _ e
  let u := intVec ℝ (rhs b l h) - realMat (system A l h) *ᵥ w
  have e1 (i : Fin p) : u ((i.castAdd p).castAdd (d+d)) =
      intVec ℝ b i - (realMat A *ᵥ w) i := by
    simp only [u,Pi.sub_apply,rhs,system,realMat,mulVec,Matrix.map_apply,stack_left,
      intVec,Fin.append_left]
  have e2 (i : Fin p) : u ((i.natAdd p).castAdd (d+d)) =
      -(intVec ℝ b i - (realMat A *ᵥ w) i) := by
    have neg : realMat (-A) = -realMat A := by ext; simp [realMat]
    unfold u
    rw [Pi.sub_apply]
    have hv : (realMat (system A l h) *ᵥ w) ((i.natAdd p).castAdd (d+d)) =
        (realMat (-A) *ᵥ w) i := by simp only [system,realMat,mulVec,map_apply,stack_left,stack_right]
    rw [hv,neg,neg_mulVec]
    simp only [rhs,intVec,Fin.append_left,Fin.append_right,Pi.neg_apply,Int.cast_neg]
    ring
  have e3 (i : Fin (d+d)) : 0 ≤ u (i.natAdd (p+p)) := by
    have hi := sub_nonneg.mpr (hc i)
    simpa only [u,C,f,Pi.sub_apply,rhs,system,realMat,mulVec,map_apply,stack_right,
      intVec,Fin.append_right] using hi
  change -(y ⬝ᵥ u) ≤ _
  rw [dotProduct,Fin.sum_univ_add,Fin.sum_univ_add]
  apply le_trans (neg_le_neg (le_add_of_nonneg_right
    (sum_nonneg (fun i _ ↦ mul_nonneg (hy (i.natAdd (p+p))) (e3 i)))))
  rw [← sum_add_distrib,← sum_neg_distrib,dotProduct]
  exact le_of_eq (sum_congr rfl fun i _ ↦ by
    simp only [e1,e2,optimizationWithoutLabel_aux_diff,Pi.sub_apply]
    ring)

private theorem optimizationWithoutLabel_aux_ray (c : Fractions d)
    (bounded : ∀ i, c.val i ≠ 0 → (l i).isSome ∧ (h i).isSome)
    (v : Vec ℚ d) (hv : overQ (system A l h) *ᵥ v ≤ 0) :
    c.val ⬝ᵥ v = 0 := by
  have ht := real_direction (A := system A l h) hv
  have hd (i : Fin d) (a b : ℤ) (ha : l i = some a) (hb : h i = some b) :
      v i = 0 := by
    have lo := ht ((i.castAdd d).natAdd (p+p))
    have hi := ht ((i.natAdd d).natAdd (p+p))
    have ne : realMat (-(limits l)) = -realMat (limits l) := by ext; simp [realMat]
    have e₁ : (realMat (system A l h) *ᵥ toReal v) ((i.castAdd d).natAdd (p+p)) =
        (realMat (-(limits l)) *ᵥ toReal v) i := by
      simp only [system,realMat,mulVec,map_apply,stack_right,stack_left]
    have e₂ : (realMat (system A l h) *ᵥ toReal v) ((i.natAdd d).natAdd (p+p)) =
        (realMat (limits h) *ᵥ toReal v) i := by
      simp only [system,realMat,mulVec,map_apply,stack_right]
    rw [e₁,ne,neg_mulVec,Pi.neg_apply,lower] at lo
    rw [e₂,lower] at hi
    simp [ha,hb,toReal,ratVec] at lo hi
    exact le_antisymm hi lo
  apply sum_eq_zero
  intro i _
  by_cases e : c.val i = 0
  · exact mul_eq_zero_of_left e _
  obtain ⟨hl,hh⟩ := bounded i e
  obtain ⟨a,ha⟩ := Option.isSome_iff_exists.mp hl
  obtain ⟨b,hb⟩ := Option.isSome_iff_exists.mp hh
  exact mul_eq_zero_of_right _ (hd i a b ha hb)

end

section
variable {I K : Type} [Fintype I] [Fintype K] {p d : ℕ}
  (r : I ≃ Fin p) (t : K ≃ Fin d) (A : Matrix I K ℤ) (b : I → ℤ) (D : Bounds K)

/-- The first LP returns either a certificate of infeasibility or a bound
valid for every point satisfying just the coordinate intervals. The price term
accounts for the residual of the equalities at such a point. -/
private theorem optimizationWithoutLabel_aux_lp (solve : LPSolver) (ok : LPCorrect solve)
    (c : Fractions d) (hc : ∀ i, c.val (t i) ≠ 0 → (D.lo i).isSome ∧ (D.hi i).isSome) :
    let reply := Displacement.status solve (A.submatrix r.symm t.symm) (b ∘ r.symm)
      (D.lo ∘ t.symm) (D.hi ∘ t.symm) c
    (∃ v, reply = package false false v ∧
      ¬∃ w, realMat A *ᵥ w = (fun i ↦ (b i : ℝ)) ∧ D.holds w) ∨
    ∃ (x : Fractions d) (y : Fractions (p+p+(d+d))),
      reply = package true true (.pair (.fractions x) (.fractions y)) ∧
      realMat A *ᵥ (toReal x.val ∘ t) = (fun i ↦ (b i : ℝ)) ∧ D.holds (toReal x.val ∘ t) ∧
      ∀ w, D.holds w → (toReal c.val ∘ t) ⬝ᵥ (toReal x.val ∘ t) ≤
        (toReal c.val ∘ t) ⬝ᵥ w + (optimizationWithoutLabel_aux_diff (toReal y.val) ∘ r) ⬝ᵥ
          ((fun i ↦ (b i : ℝ)) - realMat A *ᵥ w) := by
  let M := A.submatrix r.symm t.symm
  let l := D.lo ∘ t.symm
  let h := D.hi ∘ t.symm
  let C := system M l h
  let f := rhs (b ∘ r.symm) l h
  have res := correct ok C (whole f) (opposite c)
  rw [whole_val,opposite_val] at res
  have he : ∀ v, region C f v ↔ realMat A *ᵥ (v ∘ t) = (fun i ↦ (b i : ℝ)) ∧
      D.holds (v ∘ t) := optimizationWithoutLabel_aux_region r t A b D
  have cast : toReal (intVec ℚ f) = intVec ℝ f := cast_int f
  rcases res with ⟨y,ey,hy,eq,hlt⟩|⟨_,v,_,_,hv,hlt⟩|⟨x,y,ex,feas,hy,eq,ev,_⟩
  · refine .inl ⟨_,ey,?_⟩
    rintro ⟨w,hw,hd⟩
    apply farkas (A := C) hy eq hlt (z := w ∘ t.symm)
    rw [cast]
    exact (he _).mpr (by simpa [Function.comp_def] using And.intro hw hd)
  · have hz := optimizationWithoutLabel_aux_ray M l h c (fun i ↦ by
      simpa [l,h] using hc (t.symm i)) v.val hv
    simp [neg_dotProduct,hz] at hlt
  · have hr := real_feasible (A := C) feas
    rw [cast] at hr
    refine .inr ⟨x,y,ex,((he _).mp hr).1,((he _).mp hr).2,fun w hw ↦ ?_⟩
    have hp : 0 ≤ toReal y.val := by rw [← real_zero,cast_le]; exact hy
    have hh : RealIntervals l h (w ∘ t.symm) :=
      ⟨fun i ↦ hw.1 _,fun i ↦ hw.2 _⟩
    have gap := optimizationWithoutLabel_aux_bound M (b ∘ r.symm) l h (toReal y.val) hp _ hh
    have ey : (realMat C)ᵀ *ᵥ toReal y.val = -toReal c.val := by
      refine (cast_mul Cᵀ y.val).trans ?_
      change toReal ((overQ C)ᵀ *ᵥ y.val) = _
      rw [eq]; ext; simp [toReal,ratVec]
    have ev' : -(toReal c.val ⬝ᵥ toReal x.val) = toReal y.val ⬝ᵥ intVec ℝ f := by
      rw [dotProduct_comm (toReal y.val),← cast,cast_dot,cast_dot,← ev,neg_dotProduct,Rat.cast_neg]
    change -(toReal y.val ⬝ᵥ (intVec ℝ f - realMat C *ᵥ (w ∘ t.symm))) ≤ _ at gap
    rw [dotProduct_sub,← ev',dotProduct_mulVec,← mulVec_transpose,ey,neg_dotProduct] at gap
    have obj (u : Vec ℝ d) : (toReal c.val ∘ t) ⬝ᵥ (u ∘ t) = toReal c.val ⬝ᵥ u :=
      Equiv.sum_comp t (fun i ↦ toReal c.val i * u i)
    have ob : (toReal c.val ∘ t) ⬝ᵥ w = toReal c.val ⬝ᵥ (w ∘ t.symm) := by
      simpa [Function.comp_def] using obj (w ∘ t.symm)
    rw [obj,ob]
    have e : (optimizationWithoutLabel_aux_diff (toReal y.val) ∘ r) ⬝ᵥ
        ((fun i ↦ (b i : ℝ)) - realMat A *ᵥ w) =
        optimizationWithoutLabel_aux_diff (toReal y.val) ⬝ᵥ
        (intVec ℝ (b ∘ r.symm) - realMat M *ᵥ (w ∘ t.symm)) := by
      rw [dotProduct,dotProduct,← Equiv.sum_comp r]
      apply sum_congr rfl
      intro i _
      simp only [Function.comp_apply,Pi.sub_apply,intVec,Equiv.symm_apply_apply,
        M,realMat,mulVec,dotProduct,map_apply,submatrix_apply]
      rw [← Equiv.sum_comp t]
      simp
    rw [e]
    linarith
end

/-- Repeating the first entry pads the menus to a common length. -/
private def optimizationWithoutLabel_aux_pad (T : Table G) (i : ℕ) : Fin T.size :=
  if h : i < T.size then ⟨i,h⟩ else ⟨0,T.nonempty⟩

private def optimizationWithoutLabel_aux_total := ∑ j, (P.table j).size
local notation "lengths" => optimizationWithoutLabel_aux_total
local notation "pad" => optimizationWithoutLabel_aux_pad

private def optimizationWithoutLabel_aux_row (j : Fin k) (i : Fin (lengths P)) :=
  (P.table j).row (pad (P.table j) i.val)

local notation "entry" => optimizationWithoutLabel_aux_row

private def optimizationWithoutLabel_aux_allowed (j : Fin k) (i : Fin (lengths P)) :=
  (J j).holds (intVec ℝ (entry P j i).q) ∧
    (entry P j i).c = traceCost (P.table j) (entry P j i).q

local notation "allowed" => optimizationWithoutLabel_aux_allowed

private def optimizationWithoutLabel_aux_weights (j : Fin k)
    (w : Vec ℝ (lengths P)) (x : Vec ℝ 3 × ℝ) :=
  (∀ i, 0 ≤ w i) ∧ (∀ i, w i ≤ if allowed P J j i then 1 else 0) ∧
  ∑ i, w i = 1 ∧ (∑ i, w i • (intVec ℝ (entry P j i).q, ((entry P j i).c : ℝ))) = x

local notation "weights" => optimizationWithoutLabel_aux_weights

omit [AddCommGroup G] [Fintype G] in
/-- A table point belongs to the restricted convex hull precisely when it
has a distribution supported on cheapest admissible rows. -/
private theorem optimizationWithoutLabel_aux_distribution (j : Fin k) (x : Vec ℝ 3 × ℝ) :
    (∃ w, weights P J j w x) ↔ x ∈ convexHull ℝ
      ((fun q ↦ (intVec ℝ q, (traceCost (P.table j) q : ℝ))) ''
      {q | q ∈ (P.table j).domain ∧ (J j).holds (intVec ℝ q)}) := by
  let f (i : Fin (lengths P)) := (intVec ℝ (entry P j i).q, ((entry P j i).c : ℝ))
  constructor
  · rintro ⟨w,hl,hu,hs,he⟩
    let s := univ.filter (allowed P J j)
    have zero (i) (_ : i ∈ univ) (h : i ∉ s) : w i = 0 := by
      have hi : ¬ allowed P J j i := by simpa [s] using h
      exact le_antisymm (by simpa [hi] using hu i) (hl i)
    have one : ∑ i ∈ s, w i = 1 := (sum_subset (subset_univ s) zero).trans hs
    have e : ∑ i ∈ s, w i • f i = x :=
      (sum_subset (subset_univ s) (fun i hi hn ↦ by rw [zero i hi hn,zero_smul])).trans he
    rw [← e,← centerMass_eq_of_sum_1 _ _ one]
    apply centerMass_mem_convexHull _ (fun i _ ↦ hl i) (by simp [one])
    intro i hi
    have a := (mem_filter.mp hi).2
    exact ⟨_,⟨(P.table j).row_mem _,a.1⟩,Prod.ext rfl (congrArg Rat.cast a.2.symm)⟩
  · intro hx
    let D := {x | ∃ w, weights P J j w x}
    have cv : Convex ℝ D := by
      rintro u ⟨w,hw,hw',sw,ew⟩ v ⟨z,hz,hz',sz,ez⟩ a b ha hb hab
      refine ⟨a • w + b • z,fun i ↦ add_nonneg (mul_nonneg ha (hw i))
        (mul_nonneg hb (hz i)),fun i ↦ ?_,?_,?_⟩
      · refine (add_le_add (mul_le_mul_of_nonneg_left (hw' i) ha)
          (mul_le_mul_of_nonneg_left (hz' i) hb)).trans_eq ?_
        rw [← add_mul,hab,one_mul]
      · simp [sum_add_distrib,← mul_sum,sw,sz,hab]
      · rw [← ew,← ez]
        simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_smul,mul_smul,
          sum_add_distrib,smul_sum]
    refine convexHull_min ?_ cv hx
    rintro _ ⟨q,⟨hq,hj⟩,rfl⟩
    obtain ⟨g,i,hi⟩ := Table.cost_mem hq
    have le : (P.table j).size ≤ lengths P := single_le_sum
      (f := fun j ↦ (P.table j).size) (fun _ _ ↦ Nat.zero_le _) (mem_univ j)
    let a := i.castLE le
    have ha : entry P j a = ⟨q,g,traceCost (P.table j) q⟩ := by
      simpa [optimizationWithoutLabel_aux_row,optimizationWithoutLabel_aux_pad,a,i.isLt] using hi
    have he : allowed P J j a := by unfold optimizationWithoutLabel_aux_allowed; rw [ha]; exact ⟨hj,rfl⟩
    refine ⟨Pi.single a 1,fun t ↦ ?_,fun t ↦ ?_,?_,?_⟩
    · simp [Pi.single_apply]; split <;> norm_num
    · by_cases h : t = a
      · simp [h,he]
      · simp only [Pi.single_apply,ite_eq_right h]; split <;> norm_num
    · simp [Pi.single_apply]
    · simp [Pi.single_apply,ite_smul,ha]

private abbrev optimizationWithoutLabel_aux_fullRows (n e k : ℕ) :=
  Rows n e k ⊕ (Fin k ⊕ (Fin k × Fin 3))
private abbrev optimizationWithoutLabel_aux_fullCols (n e k t : ℕ) :=
  Cols n e k ⊕ (Fin k × Fin t)
local notation "FR" => optimizationWithoutLabel_aux_fullRows
local notation "FC" => optimizationWithoutLabel_aux_fullCols

private def optimizationWithoutLabel_aux_base (j : Fin k) :=
  ((P.table j).row ⟨0,(P.table j).nonempty⟩).q

local notation "baseQ" => optimizationWithoutLabel_aux_base

/-- Subtract the first trace from each menu entry and move that reference to
the right-hand side. Thus the table coefficients are differences of coordinates
from a single domain, whose widths are bounded by Lemma 4.5. -/
private def optimizationWithoutLabel_aux_full : Matrix (FR n e k) (FC n e k (lengths P)) ℤ :=
  Sum.elim (fun r ↦ Sum.elim (A₀ P m r) 0) (Sum.elim
    (fun j ↦ Sum.elim 0 fun a ↦ if a.1 = j then 1 else 0)
    (fun p ↦ Sum.elim (fun c ↦ if c = .inl (.inr p) then 1 else 0)
      fun a ↦ if a.1 = p.1 then baseQ P p.1 p.2 - (entry P p.1 a.2).q p.2 else 0))

private def optimizationWithoutLabel_aux_target : FR n e k → ℤ :=
  Sum.elim (b₀ m) (Sum.elim (fun _ ↦ 1) (Function.uncurry (baseQ P)))

/-- Fix the mass of every excluded or nonminimal row to zero. An empty
restricted domain then contradicts the unit sum equation for its table. -/
private def optimizationWithoutLabel_aux_limits : Bounds (FC n e k (lengths P)) :=
  let D := vertices m B
  ⟨Sum.elim (pack (some ∘ P.lo) D.lo (fun _ _ ↦ none)) (fun _ ↦ some 0),
   Sum.elim (pack (some ∘ P.hi) D.hi (fun _ _ ↦ none))
     (fun a ↦ some (if allowed P J a.1 a.2 then 1 else 0))⟩

local notation "fullA" => optimizationWithoutLabel_aux_full
local notation "fullB" => optimizationWithoutLabel_aux_target
local notation "fullD" => optimizationWithoutLabel_aux_limits

private def optimizationWithoutLabel_aux_expand (x : Vec ℝ e) (φ : Vec ℝ n) (q : Fin k → Vec ℝ 3)
    (w : Fin k → Vec ℝ (lengths P)) : FC n e k (lengths P) → ℝ :=
  Sum.elim (pack x φ q) (Function.uncurry w)

local notation "expandPt" => optimizationWithoutLabel_aux_expand

variable (x : Vec ℝ e) (φ : Vec ℝ n) (q : Fin k → Vec ℝ 3) (w : Fin k → Vec ℝ (lengths P))

omit [AddCommGroup G] [Fintype G] in
private theorem optimizationWithoutLabel_aux_box :
    (fullD P m B J).holds (expandPt P x φ q w) ↔
      intVec ℝ P.lo ≤ x ∧ x ≤ intVec ℝ P.hi ∧ (vertices m B).holds φ ∧
      (∀ j i, 0 ≤ w j i) ∧ (∀ j i, w j i ≤ if allowed P J j i then 1 else 0) := by
  have cast (p : Prop) [Decidable p] : Int.cast (R := ℝ) (if p then (1 : ℤ) else 0) =
      if p then 1 else 0 := by split <;> simp
  simp [optimizationWithoutLabel_aux_limits,optimizationWithoutLabel_aux_expand,
    optimizationWithoutLabel_aux_vec,Function.uncurry,Bounds.holds,RealIntervals,
    Sum.forall,Prod.forall,Pi.le_def,intVec,cast]
  tauto

omit [AddCommGroup G] [Fintype G] in
private theorem optimizationWithoutLabel_aux_eqns :
    realMat (fullA P m) *ᵥ expandPt P x φ q w =
      Sum.elim (realMat (A₀ P m) *ᵥ pack x φ q) (Sum.elim
        (fun j ↦ ∑ i, w j i)
        (fun p : Fin k × Fin 3 ↦ q p.1 p.2 +
          ∑ i, ((baseQ P p.1 p.2 : ℝ) - (entry P p.1 i).q p.2) * w p.1 i)) := by
  have sel (j : Fin k) (f : Fin (lengths P) → ℤ) :
      (∑ a : Fin k × Fin (lengths P), (↑(if a.1 = j then f a.2 else 0) : ℝ) * w a.1 a.2) =
      ∑ i, (f i : ℝ) * w j i := by
    rw [Fintype.sum_prod_type,sum_eq_single j]
    · simp
    · intro i _ hi
      simp [hi]
    · simp
  ext (r|j) <;> rw [mulVec,dotProduct,Fintype.sum_sum_type] <;>
    simp only [realMat,Matrix.map_apply,Int.coe_castRingHom]
  · simp [optimizationWithoutLabel_aux_full,optimizationWithoutLabel_aux_expand,
      mulVec,dotProduct]
  · cases j with
    | inl j =>
      simpa [optimizationWithoutLabel_aux_full,optimizationWithoutLabel_aux_expand,
        Function.uncurry] using sel j (fun _ ↦ 1)
    | inr p =>
      simp only [optimizationWithoutLabel_aux_full,optimizationWithoutLabel_aux_expand,Function.uncurry,
        Sum.elim_inl,Sum.elim_inr]
      congr 1
      · rw [sum_eq_single (.inl (.inr p))]
        · simp [optimizationWithoutLabel_aux_vec,Function.uncurry]
        · intro i _ hi
          simp [hi]
        · simp
      · simpa only [Int.cast_sub] using sel p.1
          (fun i ↦ baseQ P p.1 p.2 - (entry P p.1 i).q p.2)

private def optimizationWithoutLabel_aux_obj : FC n e k (lengths P) → ℚ :=
  Sum.elim (pack P.price.val 0 0) (fun a ↦ (entry P a.1 a.2).c)

private def optimizationWithoutLabel_aux_pay (j : Fin k) :=
  ∑ i, ((entry P j i).c : ℝ) * w j i

local notation "objQ" => optimizationWithoutLabel_aux_obj
local notation "pay" => optimizationWithoutLabel_aux_pay

omit [AddCommGroup G] [Fintype G] in
private theorem optimizationWithoutLabel_aux_value :
    (fun i ↦ (objQ P i : ℝ)) ⬝ᵥ expandPt P x φ q w =
      ratVec ℝ P.price.val ⬝ᵥ x + ∑ j, pay P w j := by
  simp [optimizationWithoutLabel_aux_obj,optimizationWithoutLabel_aux_pay,
    optimizationWithoutLabel_aux_expand,optimizationWithoutLabel_aux_vec,Function.uncurry,
    ratVec,dotProduct,Fintype.sum_sum_type,Fintype.sum_prod_type]

omit [AddCommGroup G] [Fintype G] in
private theorem optimizationWithoutLabel_aux_tail_eq (j : Fin k) (hs : ∑ i, w j i = 1)
    (p : ℝ) :
    (∑ i, w j i • (intVec ℝ (entry P j i).q, ((entry P j i).c : ℝ))) = (q j,p) ↔
    (∀ a, q j a + ∑ i, ((baseQ P j a : ℝ) - (entry P j i).q a) * w j i = baseQ P j a) ∧
    pay P w j = p := by
  rw [Prod.ext_iff,funext_iff]
  simp only [Prod.fst_sum,Prod.snd_sum,Prod.smul_fst,Prod.smul_snd,
    smul_eq_mul,optimizationWithoutLabel_aux_pay]
  apply and_congr
  · apply forall_congr'
    intro a
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply,smul_eq_mul,intVec,sub_mul,sum_sub_distrib,← mul_sum,hs,mul_one]
    simp only [mul_comm]
    constructor <;> intro h <;> linarith
  · simp [mul_comm]

/-- Lift each independent table distribution. Its simplex and mean rows
are satisfied even before imposing the linking equations. -/
private theorem optimizationWithoutLabel_aux_lift (z : RelaxationPoint n e k)
    (hz : ProductDomain P m B J z) :
    ∃ v, (fullD P m B J).holds v ∧
      (fun i ↦ (objQ P i : ℝ)) ⬝ᵥ v = tilted P m 0 z ∧
      ∀ y : FR n e k → ℝ, tilted P m (optimizationWithoutLabel_aux_duals (y ∘ Sum.inl)) z =
        tilted P m 0 z + y ⬝ᵥ ((fun i ↦ (fullB P m i : ℝ)) - realMat (fullA P m) *ᵥ v) := by
  choose w hw using fun j ↦ (optimizationWithoutLabel_aux_distribution P J j _).mpr (hz.2.2.2 j)
  have he (j) := (optimizationWithoutLabel_aux_tail_eq P z.q w j (hw j).2.2.1
    (z.price j)).mp (hw j).2.2.2
  refine ⟨expandPt P z.x z.φ z.q w,(optimizationWithoutLabel_aux_box P m B J _ _ _ _).mpr
    ⟨hz.1,hz.2.1,((product_iff P m B J z).mp hz).1.2.2,fun j ↦ (hw j).1,fun j ↦ (hw j).2.1⟩,
    ?_,fun y ↦ ?_⟩
  · rw [optimizationWithoutLabel_aux_value,optimizationWithoutLabel_aux_tilt_zero]
    exact congrArg (_ + ·) (sum_congr rfl fun j _ ↦ (he j).2)
  · rw [optimizationWithoutLabel_aux_correction P m B J z hz,optimizationWithoutLabel_aux_eqns]
    have hs (j) := (hw j).2.2.1
    have ht (j a) := (he j).1 a
    simp [optimizationWithoutLabel_aux_target,Function.uncurry,dotProduct,Fintype.sum_sum_type,hs,ht]

omit [AddCommGroup G] [Fintype G] in
private theorem optimizationWithoutLabel_aux_project
    (hd : (fullD P m B J).holds (expandPt P x φ q w))
    (he : realMat (fullA P m) *ᵥ expandPt P x φ q w = fun i ↦ (fullB P m i : ℝ)) :
    let z : RelaxationPoint n e k := ⟨x,φ,q,pay P w⟩
    ProductDomain P m B J z ∧ ∀ π, tilted P m π z = tilted P m 0 z := by
  let z : RelaxationPoint n e k := ⟨x,φ,q,pay P w⟩
  obtain ⟨hl,hu,hv,hw,hw'⟩ := (optimizationWithoutLabel_aux_box P m B J _ _ _ _).mp hd
  rw [optimizationWithoutLabel_aux_eqns] at he
  have ha : realMat (A₀ P m) *ᵥ pack x φ q = fun i ↦ (b₀ m i : ℝ) :=
    funext fun i ↦ congrFun he (.inl i)
  have hp : ProductDomain P m B J z := by
    refine ⟨hl,hu,?_,fun j ↦ (optimizationWithoutLabel_aux_distribution P J j _).mp ?_⟩
    · cases m with
      | inl b =>
        rw [optimizationWithoutLabel_aux_flow_value] at ha
        exact funext fun i ↦ by simpa [optimizationWithoutLabel_aux_rhs,z] using congrFun ha (.inr i)
      | inr a =>
        rw [optimizationWithoutLabel_aux_pot_value] at ha
        refine ⟨by simpa [optimizationWithoutLabel_aux_rhs,z] using congrFun ha (.inr a),hv,fun i ↦ ?_⟩
        have h := congrFun ha (.inl (.inr (.inl i)))
        simp [optimizationWithoutLabel_aux_rhs] at h
        change x i = φ _ - φ _
        linarith
    · have hs : ∑ i, w j i = 1 := by
        simpa [optimizationWithoutLabel_aux_target] using congrFun he (.inr (.inl j))
      exact ⟨w j,hw j,hw' j,hs,(optimizationWithoutLabel_aux_tail_eq P q w j hs _).mpr
        ⟨fun i ↦ congrFun he (.inr (.inr (j,i))),rfl⟩⟩
  refine ⟨hp,fun π ↦ ?_⟩
  let y : Rows n e k → ℝ :=
    Sum.elim (Sum.elim (Sum.elim π.1 0) (Sum.elim 0 (Function.uncurry π.2))) 0
  have ht := optimizationWithoutLabel_aux_correction P m B J z hp y
  change realMat (A₀ P m) *ᵥ pack z.x z.φ z.q = _ at ha
  rw [ha,sub_self,dotProduct_zero,add_zero] at ht
  exact ht

private theorem optimizationWithoutLabel_aux_fail
    (hf : ¬∃ w, realMat (fullA P m) *ᵥ w = (fun i ↦ (fullB P m i : ℝ)) ∧
      (fullD P m B J).holds w) : ¬∃ φ X, Restricted P m B J φ X := by
  rintro ⟨ψ,X,hx⟩
  obtain ⟨v,hv,_,he⟩ := optimizationWithoutLabel_aux_lift P m B J _
    (optimizationWithoutLabel_aux_point P m B J ψ X hx)
  apply hf
  refine ⟨v,funext fun i ↦ ?_,hv⟩
  have ht := he (Pi.single i 1)
  rw [point_value _ _ _ _ _ hx.1,point_value _ _ _ _ _ hx.1,
    single_dotProduct,one_mul,Pi.sub_apply] at ht
  linarith

private theorem optimizationWithoutLabel_aux_dual (y : FR n e k → ℝ)
    (hd : (fullD P m B J).holds (expandPt P x φ q w))
    (he : realMat (fullA P m) *ᵥ expandPt P x φ q w = fun i ↦ (fullB P m i : ℝ))
    (ho : ∀ v, (fullD P m B J).holds v →
      (fun i ↦ (objQ P i : ℝ)) ⬝ᵥ expandPt P x φ q w ≤
      (fun i ↦ (objQ P i : ℝ)) ⬝ᵥ v + y ⬝ᵥ
        ((fun i ↦ (fullB P m i : ℝ)) - realMat (fullA P m) *ᵥ v)) :
    PrimalDual P m B J ⟨x,φ,q,pay P w⟩ (optimizationWithoutLabel_aux_duals (y ∘ Sum.inl)) := by
  have hp := optimizationWithoutLabel_aux_project P m B J x φ q w hd he
  refine ⟨hp.1,hp.2,fun z hz ↦ ?_⟩
  obtain ⟨v,hv,ev,eq⟩ := optimizationWithoutLabel_aux_lift P m B J z hz
  rw [eq,← ev,optimizationWithoutLabel_aux_tilt_zero]
  simpa only [optimizationWithoutLabel_aux_value] using ho v hv

private def optimizationWithoutLabel_aux_sum {I K : Type} {p d : ℕ}
    (a : I ≃ Fin p) (b : K ≃ Fin d) : (I ⊕ K) ≃ Fin (p+d) :=
  (Equiv.sumCongr a b).trans finSumFinEquiv

local infixr:66 " ⊞ₒ " => optimizationWithoutLabel_aux_sum
private abbrev optimizationWithoutLabel_aux_id (n : ℕ) := Equiv.refl (Fin n)
local notation "ix" => optimizationWithoutLabel_aux_id

private def optimizationWithoutLabel_aux_r (n e k : ℕ) :=
  ((ix n ⊞ₒ ix k) ⊞ₒ (ix e ⊞ₒ (@finProdFinEquiv k 3))) ⊞ₒ ix n
private def optimizationWithoutLabel_aux_t (n e k : ℕ) :=
  (ix e ⊞ₒ (@finProdFinEquiv k 3)) ⊞ₒ ix n
local notation "r₀" => optimizationWithoutLabel_aux_r
local notation "t₀" => optimizationWithoutLabel_aux_t

private def optimizationWithoutLabel_aux_r' (n e k : ℕ) :=
  r₀ n e k ⊞ₒ (ix k ⊞ₒ (@finProdFinEquiv k 3))
private def optimizationWithoutLabel_aux_t' (n e k t : ℕ) :=
  t₀ n e k ⊞ₒ (@finProdFinEquiv k t)
local notation "r₁" => optimizationWithoutLabel_aux_r'
local notation "t₁" => optimizationWithoutLabel_aux_t'

private abbrev optimizationWithoutLabel_aux_p (n e k : ℕ) :=
  n+k+(e+k*3)+n+(k+k*3)
private abbrev optimizationWithoutLabel_aux_d (n e k t : ℕ) :=
  e+k*3+n+k*t
local notation "nr" => optimizationWithoutLabel_aux_p
local notation "nc" => optimizationWithoutLabel_aux_d

section
variable {p d s : ℕ}

private def optimizationWithoutLabel_aux_sub (v : Fractions d) (i : Fin s → Fin d) : Fractions s :=
  ⟨v.num ∘ i,v.den ∘ i,fun _ ↦ v.pos _⟩

/-- Compute each expected cost with the product of the two common
denominators. The same construction yields the overall optimum value. -/
private def optimizationWithoutLabel_aux_mult (v : Fractions d) (u : Fractions d)
    (i : Fin s → Fin p → Fin d) : Fractions s :=
  ⟨fun a ↦ ∑ j, clearVec v (i a j) * clearVec u (i a j),fun _ ↦ factor v * factor u,
    fun _ ↦ Nat.mul_pos (positive _) (positive _)⟩

private theorem optimizationWithoutLabel_aux_mult_val (v : Fractions d) (u : Fractions d)
    (i : Fin s → Fin p → Fin d) (a : Fin s) :
    (optimizationWithoutLabel_aux_mult v u i).val a = ∑ j, v.val (i a j) * u.val (i a j) := by
  have eq (x : Fractions d) (j : Fin d) :
      (clearVec x j : ℚ) = (factor x : ℚ) * x.val j := congrFun (cleared x) _
  simp only [optimizationWithoutLabel_aux_mult,Fractions.val,Int.cast_sum,Int.cast_mul,
    Nat.cast_mul,sum_div,eq]
  apply sum_congr rfl
  intro j _
  have hv := (posQ v).ne'
  have hu := (posQ u).ne'
  field_simp

private def optimizationWithoutLabel_aux_price (y : Fractions (p+p+(d+d))) (i : Fin s → Fin p) :
    Fractions s :=
  ⟨fun a ↦ clearVec y (((i a).natAdd p).castAdd (d+d)) -
    clearVec y (((i a).castAdd p).castAdd (d+d)),fun _ ↦ factor y,fun _ ↦ positive _⟩

private theorem optimizationWithoutLabel_aux_price_val (y : Fractions (p+p+(d+d)))
    (i : Fin s → Fin p) (a : Fin s) :
    toReal (optimizationWithoutLabel_aux_price y i).val a =
      optimizationWithoutLabel_aux_diff (toReal y.val) (i a) := by
  have eq (j) : (clearVec y j : ℚ) = (factor y : ℚ) * y.val j := congrFun (cleared y) _
  have he : (optimizationWithoutLabel_aux_price y i).val a = y.val (((i a).natAdd p).castAdd (d+d)) -
      y.val (((i a).castAdd p).castAdd (d+d)) := by
    simp only [optimizationWithoutLabel_aux_price,Fractions.val,Int.cast_sub,eq]
    have := (posQ y).ne'
    field_simp
  simp [toReal,ratVec,he,optimizationWithoutLabel_aux_diff]
end

local notation "subF" => optimizationWithoutLabel_aux_sub
local notation "multF" => optimizationWithoutLabel_aux_mult
local notation "priceF" => optimizationWithoutLabel_aux_price
local notation "dimX" => nc n e k (lengths P)
local notation "dimY" => nr n e k + nr n e k + (dimX + dimX)
local notation "coords" => t₁ n e k (lengths P)

private def optimizationWithoutLabel_aux_pair (c v : Fractions dimX) (y : Fractions (dimY)) :
    RationalPair n e k :=
  ⟨subF v (fun i ↦ coords (.inl (.inl (.inl i)))),
   subF v (fun i ↦ coords (.inl (.inr i))),
   fun j ↦ subF v (fun a ↦ coords (.inl (.inl (.inr (j,a))))),
   multF c v (fun j i ↦ coords (.inr (j,i))),
   priceF y (fun i ↦ r₁ n e k (.inl (.inl (.inl (.inl i))))),
   fun j ↦ priceF y (fun i ↦ r₁ n e k (.inl (.inl (.inr (.inr (j,i))))))⟩

private def optimizationWithoutLabel_aux_first (solve : LPSolver) (c : Fractions dimX) :=
  Displacement.status solve ((fullA P m).submatrix (r₁ n e k).symm (coords).symm)
    (fullB P m ∘ (r₁ n e k).symm)
    ((fullD P m B J).lo ∘ (coords).symm) ((fullD P m B J).hi ∘ (coords).symm) c

private theorem optimizationWithoutLabel_aux_first_ok (solve : LPSolver) (ok : LPCorrect solve)
    (c : Fractions dimX) (hc : c.val ∘ coords = objQ P) :
    let ans := optimizationWithoutLabel_aux_first P m B J solve c
    (∃ v, ans = package false false v ∧ ¬∃ ψ X, Restricted P m B J ψ X) ∨
    ∃ (v : Fractions dimX) (y : Fractions (dimY)),
      ans = package true true (.pair (.fractions v) (.fractions y)) ∧
      let a := optimizationWithoutLabel_aux_pair P c v y
      PrimalDual P m B J a.point a.prices ∧
        ((multF c v (fun _ : Fin 1 ↦ id)).val 0 : ℝ) = tilted P m 0 a.point := by
  have bound (i) : c.val (coords i) ≠ 0 →
      ((fullD P m B J).lo i).isSome ∧ ((fullD P m B J).hi i).isSome := by
    rw [show c.val (coords i) = _ from congrFun hc i]
    rcases i with (((i|i)|i)|i) <;> simp [optimizationWithoutLabel_aux_obj,
      optimizationWithoutLabel_aux_limits,optimizationWithoutLabel_aux_vec,Function.uncurry]
  rcases optimizationWithoutLabel_aux_lp (r₁ n e k) coords (fullA P m) (fullB P m)
    (fullD P m B J) solve ok c bound with ⟨v,hv,hf⟩|⟨v,y,hv,he,hd,ho⟩
  · exact .inl ⟨v,hv,optimizationWithoutLabel_aux_fail P m B J hf⟩
  refine .inr ⟨v,y,hv,?_⟩
  let a := optimizationWithoutLabel_aux_pair P c v y
  let u := fun (j : Fin k) (i : Fin (lengths P)) ↦ toReal v.val (coords (.inr (j,i)))
  let f := optimizationWithoutLabel_aux_diff (toReal y.val) ∘ (r₁ n e k)
  have hx : toReal v.val ∘ coords = expandPt P a.point.x a.point.φ a.point.q u := by
    ext (((i|⟨j,i⟩)|i)|⟨j,i⟩) <;> rfl
  have hy : a.prices = optimizationWithoutLabel_aux_duals (f ∘ Sum.inl) := by
    apply Prod.ext
    · exact funext fun i ↦ optimizationWithoutLabel_aux_price_val y _ i
    · exact funext fun j ↦ funext fun i ↦ optimizationWithoutLabel_aux_price_val y _ i
  have hp : a.point.price = pay P u := by
    ext j
    change (↑((multF c v (fun j i ↦ coords (.inr (j,i)))).val j) : ℝ) = _
    rw [optimizationWithoutLabel_aux_mult_val,Rat.cast_sum]
    apply sum_congr rfl
    intro i _
    rw [Rat.cast_mul,show c.val (coords (.inr (j,i))) = (entry P j i).c from congrFun hc _]
    rfl
  have hcc : toReal c.val ∘ coords = fun i ↦ (objQ P i : ℝ) :=
    funext fun i ↦ congrArg Rat.cast (congrFun hc i)
  rw [hx] at hd he
  rw [hx,hcc] at ho
  refine And.intro ?_ ?_
  swap
  · rw [optimizationWithoutLabel_aux_mult_val]
    change ((c.val ⬝ᵥ v.val : ℚ) : ℝ) = tilted P m 0 a.point
    rw [← cast_dot,dotProduct,← Equiv.sum_comp coords]
    change (toReal c.val ∘ coords) ⬝ᵥ (toReal v.val ∘ coords) = _
    rw [hcc,hx,optimizationWithoutLabel_aux_value,optimizationWithoutLabel_aux_tilt_zero,hp]
  change PrimalDual P m B J a.point a.prices
  rw [hy]
  have hh := optimizationWithoutLabel_aux_dual P m B J _ _ _ u f hd he ho
  rw [← hp] at hh
  exact hh

private def optimizationWithoutLabel_aux_second (solve : LPSolver) (U : Bounds (Fin e))
    (V : Bounds (Fin n)) (W' : Fin k → Bounds (Fin 3)) :=
  let D := optimizationWithoutLabel_aux_bounds U V W'
  Displacement.status solve ((A₀ P m).submatrix (r₀ n e k).symm (t₀ n e k).symm)
    (b₀ m ∘ (r₀ n e k).symm) (D.lo ∘ (t₀ n e k).symm) (D.hi ∘ (t₀ n e k).symm)
    (zeros (e+k*3+n))

omit [AddCommGroup G] [Fintype G] in
private theorem optimizationWithoutLabel_aux_pick (T : Table G) (q : Triple) (hq : q ∈ T.domain) :
    ∃ i, (T.row i).q = q ∧ (T.row i).c = traceCost T q := by
  obtain ⟨_,i,hi⟩ := Table.cost_mem hq
  exact ⟨i,by rw [hi]; exact ⟨rfl,rfl⟩⟩

private def optimizationWithoutLabel_aux_assign (x : Vec ℤ e) (q : Fin k → Triple)
    (hq : ∀ j, q j ∈ (P.table j).domain) : TableAssignment G e k :=
  ⟨x,q,fun j ↦ ((P.table j).row (pick (optimizationWithoutLabel_aux_pick _ _ (hq j)))).h,
    fun j ↦ traceCost (P.table j) (q j)⟩

private theorem optimizationWithoutLabel_aux_second_ok (solve : LPSolver) (ok : LPCorrect solve)
    (g : Fin (Fintype.card G) ≃ G) (a : RationalPair n e k)
    (ha : PrimalDual P m B J a.point a.prices) (c : Fractions 1)
    (hc : (c.val 0 : ℝ) = tilted P m 0 a.point)
    (U : Bounds (Fin e)) (V : Bounds (Fin n)) (W' : Fin k → Bounds (Fin 3))
    (hs : SelectsOptima P m B J a.point a.prices U V W') :
    ∃ (v : Fractions (e+k*3+n)) (y : Value) (x : Vec ℤ e) (φ : Vec ℤ n) (q : Fin k → Triple)
        (hq : ∀ j, q j ∈ (P.table j).domain),
      optimizationWithoutLabel_aux_second P m solve U V W' =
        package true true (.pair (.fractions v) y) ∧
      (∀ i, v.val (t₀ n e k i) = ((pack x φ q i : ℤ) : ℚ)) ∧
      OrdinaryReply g P m B J (withResult (ordinaryOutput g m φ
        (optimizationWithoutLabel_aux_assign P x q hq) c a.balance a.terminal)) := by
  obtain ⟨v,y,u,hv,hu,he,hd⟩ := optimizationWithoutLabel_aux_integral
    (r₀ n e k) (t₀ n e k) (A₀ P m) (b₀ m) (optimizationWithoutLabel_aux_bounds U V W')
    solve ok (optimizationWithoutLabel_aux_tu P m) _ (optimizationWithoutLabel_aux_solution P m B J ha)
    ((optimizationWithoutLabel_aux_bounds_iff U V W' _ _ _).mpr hs.1)
  let x := fun i ↦ u (.inl (.inl i))
  let φ := fun i ↦ u (.inr i)
  let q := fun j i ↦ u (.inl (.inr (j,i)))
  have h : (fun i ↦ (u i : ℝ)) = pack (intVec ℝ x) (intVec ℝ φ) (fun j ↦ intVec ℝ (q j)) := by
    ext ((i|⟨j,i⟩)|i) <;> rfl
  rw [h] at he hd
  obtain ⟨hl,hw⟩ := optimizationWithoutLabel_aux_linked P m x φ q he
  have ht := (optimizationWithoutLabel_aux_bounds_iff U V W' _ _ _).mp hd
  have hq (j) : q j ∈ (P.table j).domain :=
    (((hs.2.2.2.2.1 j _ (hw j)).mp (ht.2.2 j)).2).1
  refine ⟨v,y,x,φ,q,hq,hv,?_,optimizationWithoutLabel_aux_success P m B J g a ha
    U V W' hs _ _ c hl ht ?_ (fun _ ↦ rfl) hc⟩
  · rintro ((i|⟨j,i⟩)|i) <;> exact hu _
  · intro j
    have hp := pick_spec (optimizationWithoutLabel_aux_pick _ _ (hq j))
    refine ⟨pick (optimizationWithoutLabel_aux_pick _ _ (hq j)),?_⟩
    let t := (P.table j).row (pick (optimizationWithoutLabel_aux_pick _ _ (hq j)))
    exact (congrArg₂ (fun a b ↦ Entry.mk a t.h b) hp.1 hp.2)

section
universe w
variable {Ω : Type w} {E : Env Ω} {r s t : Ω → ℕ}
  {I K : Ω → Type} {a : ∀ u, I u ≃ Fin (r u)} {b : ∀ u, K u ≃ Fin (s u)}

private def optimizationWithoutLabel_aux_arr {I : Type} {p : ℕ} (a : I ≃ Fin p)
    (f : I → Value) := Value.vec p fun i ↦ f (a.symm i)

local notation "arr" => optimizationWithoutLabel_aux_arr

private theorem optimizationWithoutLabel_aux_both {f : ∀ u, (I u ⊕ K u) → Value}
    (hx : SP E (fun u ↦ arr (a u) fun i ↦ f u (.inl i)))
    (hy : SP E (fun u ↦ arr (b u) fun i ↦ f u (.inr i))) :
    SP E (fun u ↦ arr (a u ⊞ₒ b u) (f u)) := by
  refine (Run.concat (U := fun _ ↦ Value) (encode := fun _ ↦ id)
    (x := fun u i ↦ f u (.inl ((a u).symm i)))
    (y := fun u i ↦ f u (.inr ((b u).symm i))) hx hy).congr fun u ↦ ?_
  unfold optimizationWithoutLabel_aux_arr
  congr 1
  funext i
  cases i using Fin.addCases <;> simp [optimizationWithoutLabel_aux_sum]

private theorem optimizationWithoutLabel_aux_grid
    {f : ∀ u, (Fin (r u) × Fin (s u)) → Value}
    (hr : SP E (fun u ↦ .idx (r u))) (hs : SP E (fun u ↦ .idx (s u)))
    (body : ∀ D : Env (Steps fun u ↦ r u * s u), Lift D E Sigma.fst →
      SP D (fun i ↦ .idx (finProdFinEquiv.symm i.2).1.val) →
      SP D (fun i ↦ .idx (finProdFinEquiv.symm i.2).2.val) →
      SP D (fun i ↦ f i.1 (finProdFinEquiv.symm i.2))) :
    SP E (fun u ↦ arr finProdFinEquiv (f u)) := by
  refine (hr.mul hs).vec fun D l hi ↦ body D l ?_ ((hs.pull l).unpackVertex (hr.pull l) hi)
  let R := fun u : Steps (fun u ↦ r u * s u) ↦ fun j : Fin (r u.1) ↦
    ∃ i : Fin (s u.1), Height.pack j i = u.2
  have hex : ∀ u, ∃ j, R u j := fun u ↦ ⟨(finProdFinEquiv.symm u.2).1,
    (finProdFinEquiv.symm u.2).2,finProdFinEquiv.apply_symm_apply _⟩
  refine ((hr.pull l).selectIndex (R := R) hex ?_).congr fun u ↦ ?_
  · intro F v hj
    exact (hs.pull (v.trans l)).any
      (R := fun i j ↦ Height.pack i.2 j = i.1.2)
      fun _ w hk ↦ ((hs.pull (w.trans (v.trans l))).packIndex
        (hj.pull w) hk).eqFin (hi.pull (w.trans v))
  · obtain ⟨i,he⟩ := pick_spec (hex u)
    have eq := congrArg finProdFinEquiv.symm he
    rw [Height.pack,Equiv.symm_apply_apply] at eq
    exact congrArg (fun a ↦ Value.idx a.1.val) eq

/-- Both calls use the program of Lemma 2.1 on the two orientations of
each equality and the existing coordinate bounds. Negate the cost to minimize. -/
private theorem optimizationWithoutLabel_aux_status {A : ∀ u, Mat ℤ (r u) (s u)}
    {d : ∀ u, Vec ℤ (r u)} {l h : ∀ u, Vec (Option ℤ) (s u)}
    {v : ∀ u, Fractions (s u)} {solve : LPSolver} (prog : LPProgram.{w} solve)
    (ha : SP E (fun u ↦ .integerMatrix (A u))) (hb : SP E (fun u ↦ .integerVector (d u)))
    (hl : SP E (fun u ↦ .ends (l u))) (hh : SP E (fun u ↦ .ends (h u)))
    (hv : SP E (fun u ↦ .fractions (v u))) :
    SP E (fun u ↦ Displacement.status solve (A u) (d u) (l u) (h u) (v u)) := by
  obtain ⟨hc,hf⟩ := systemCode ha hb hl hh
  exact resultProgram prog hc
    (w := fun u ↦ whole (rhs (d u) (l u) (h u)))
    (v := fun u ↦ opposite (v u))
    (hf.both (hf.len.vector (x := fun _ _ ↦ ((1 : ℕ) : ℚ)) fun D _ _ ↦ (Run.oneQ D).congr fun _ ↦ by simp))
    ((negProgram hv.fst).both hv.snd)

end

private structure optimizationWithoutLabel_aux_data where
  H : Type
  [group : AddCommGroup H]
  [finite : Fintype H]
  n : ℕ
  e : ℕ
  k : ℕ
  g : Fin (@Fintype.card H finite) ≃ H
  P : TableGraph H n e k
  m : Problem n
  B : Bounds (Fin n)
  J : Fin k → Bounds (Fin 3)
  graph : GraphProblem P m

attribute [local instance] optimizationWithoutLabel_aux_data.group optimizationWithoutLabel_aux_data.finite
local notation "Data₀" => optimizationWithoutLabel_aux_data
local notation "arr" => optimizationWithoutLabel_aux_arr
local notation "bothA" => optimizationWithoutLabel_aux_both
local notation "grid" => optimizationWithoutLabel_aux_grid

private def optimizationWithoutLabel_aux_tail (u : Data₀) :=
  match u.m with
  | .inl b => Value.integerVector b
  | .inr v => .pair (.idx v.val) u.B.input

private def optimizationWithoutLabel_aux_src (u : Data₀) :=
  Value.pair (u.P.input u.g) (.pair (.vec u.k fun j ↦ (u.J j).input)
    (optimizationWithoutLabel_aux_tail u))

private def optimizationWithoutLabel_aux_read (u : Data₀) :=
  Value.pair (.bit u.m.isRight) (optimizationWithoutLabel_aux_src u)

private def optimizationWithoutLabel_aux_size (u : Data₀) := u.P.dimensions + Fintype.card u.H

local notation "src₀" => optimizationWithoutLabel_aux_src
local notation "rd" => optimizationWithoutLabel_aux_read
local notation "sz" => optimizationWithoutLabel_aux_size

variable {Ω : Type 1} {E : Env Ω} {u : Ω → Data₀}

private theorem optimizationWithoutLabel_aux_extra (arg : SP E (fun i ↦ rd (u i))) :
    SP E (fun i ↦ .pair (.idx (intervalsFromDual_aux_anchor (u i).m))
      (.pair (vertices (u i).m (u i).B).input
        (.integerVector (Sum.elim id (fun _ ↦ 0) (u i).m)))) := by
  refine arg.fst.holds.branchOn ?_ ?_
  · intro D a
    have tail := arg.snd.snd.snd.pull a
    have h : SP D (fun i ↦ .pair (.idx (intervalsFromDual_aux_anchor (u i.1).m))
        (vertices (u i.1).m (u i.1).B).input) := by
      refine tail.congr fun i ↦ ?_
      have h := i.2
      unfold optimizationWithoutLabel_aux_tail
      cases e : (u i.1).m with
      | inl => simp [e] at h
      | inr => rfl
    refine (h.fst.both (h.snd.both (zeroProgram (arg.snd.fst.fst.pull a)))).congr fun i ↦ ?_
    have h := i.2
    cases e : (u i.1).m <;> simp_all only [Sum.isRight_inl,Bool.false_eq_true,Sum.elim_inr]
  · intro D a
    have none : SP D (fun _ ↦ Value.endpoint .none) :=
      (Run.no D).both ((Run.zeroQ D).congr fun _ ↦ by simp)
    have ar := (arg.snd.fst.fst.pull a).vec
      (x := fun _ _ ↦ Value.endpoint .none) fun _ l _ ↦ none.pull l
    refine ((Run.zero D).both ((ar.both ar).both (arg.snd.snd.snd.pull a))).congr fun i ↦ ?_
    have h := i.2
    unfold optimizationWithoutLabel_aux_tail
    cases e : (u i.1).m with
    | inl => rfl
    | inr => simp [e] at h

private theorem optimizationWithoutLabel_aux_rhs_code (arg : SP E (fun i ↦ rd (u i))) :
    SP E (fun i ↦ arr (r₀ (u i).n (u i).e (u i).k) fun a ↦ .rat (b₀ (u i).m a)) := by
  have nv := arg.snd.fst.fst
  have ne := arg.snd.fst.snd.snd.fst.fst.len
  have nk := arg.snd.fst.snd.snd.snd.len
  have hz := fun {Ω : Type 1} {D : Env Ω} {n : Ω → ℕ} (h : SP D (fun i ↦ .idx (n i))) ↦
    h.vec (x := fun _ _ ↦ Value.rat ((0 : ℤ) : ℚ)) fun F _ _ ↦ (Run.zeroQ F).congr fun _ ↦ by simp
  unfold optimizationWithoutLabel_aux_r
  apply bothA
  · apply bothA
    · apply bothA
      · exact (optimizationWithoutLabel_aux_extra arg).snd.snd
      · exact hz nk
    · apply bothA
      · exact hz ne
      · exact hz (nk.mul (Run.const E 3))
  · exact hz nv

private theorem optimizationWithoutLabel_aux_indicate {p : Ω → Prop} [DecidablePred p]
    (h : SP E (fun i ↦ .bit (decide (p i)))) :
    SP E (fun i ↦ .rat (if p i then 1 else 0)) := h.iteQ (Run.oneQ E) (Run.zeroQ E)

private theorem optimizationWithoutLabel_aux_signed (b : Bool) (i j v : Fin n) :
    Value.rat (if b then (if i = v then 1 else 0) - (if j = v then 1 else 0) else 0) =
    Value.rat (↑(if b then (if i = v then (1 : ℤ) else 0) -
        (if j = v then 1 else 0) else 0) : ℚ) := by
  split_ifs <;> norm_num

set_option maxHeartbeats 1600000 in
private theorem optimizationWithoutLabel_aux_matrix (arg : SP E (fun i ↦ rd (u i))) :
    SP E (fun i ↦ arr (r₀ (u i).n (u i).e (u i).k) fun r ↦
      arr (t₀ (u i).n (u i).e (u i).k) fun t ↦ .rat (A₀ (u i).P (u i).m r t)) := by
  have nv := arg.snd.fst.fst
  have arcs := arg.snd.fst.snd.snd.fst.fst
  have tables := arg.snd.fst.snd.snd.snd
  have md := arg.fst.holds
  have an := (optimizationWithoutLabel_aux_extra arg).fst
  have tri := Run.const E 3
  simp only [optimizationWithoutLabel_aux_entries]
  unfold optimizationWithoutLabel_aux_r optimizationWithoutLabel_aux_t
  apply bothA
  · apply bothA
    · apply bothA
      · refine nv.vec fun D a hv ↦ ?_
        apply bothA
        · apply bothA
          · refine (arcs.len.pull a).vec fun F b hi ↦ ?_
            have edge := (arcs.pull (b.trans a)).get hi
            have s := optimizationWithoutLabel_aux_indicate (edge.fst.eqFin (hv.pull b))
            have t := optimizationWithoutLabel_aux_indicate (edge.snd.eqFin (hv.pull b))
            exact ((md.pull (b.trans a)).iteQ (Run.zeroQ F) (s.subQ t)).congr fun i ↦ by
              simp [optimizationWithoutLabel_aux_id,optimizationWithoutLabel_aux_flow,
                apply_ite (fun t : ℤ ↦ (t : ℚ))]
          · refine grid (tables.len.pull a) (tri.pull a) fun F b hj hi ↦ ?_
            have v := (((tables.pull (b.trans a)).get hj).fst).get hi
            exact ((md.pull (b.trans a)).iteQ (Run.zeroQ F)
              (optimizationWithoutLabel_aux_indicate (v.eqFin (hv.pull b)))).congr fun i ↦ by
                simp [optimizationWithoutLabel_aux_id,optimizationWithoutLabel_aux_flow,
                  apply_ite (fun t : ℤ ↦ (t : ℚ))]
        · exact (nv.pull a).vec fun F _ _ ↦ (Run.zeroQ F).congr fun _ ↦ by simp
      · refine tables.len.vec fun D a hj ↦ ?_
        apply bothA
        · apply bothA
          · exact (arcs.len.pull a).vec fun F _ _ ↦ (Run.zeroQ F).congr fun _ ↦ by
              simp [optimizationWithoutLabel_aux_flow]
          · refine grid (tables.len.pull a) (tri.pull a) fun F b hi _ ↦ ?_
            exact ((md.pull (b.trans a)).iteQ (Run.zeroQ F)
              (optimizationWithoutLabel_aux_indicate (hi.eqFin (hj.pull b))).negQ).congr
                fun i ↦ by simp [optimizationWithoutLabel_aux_id,optimizationWithoutLabel_aux_flow,
                  apply_ite (fun t : ℤ ↦ (t : ℚ))]
        · exact (nv.pull a).vec fun F _ _ ↦ (Run.zeroQ F).congr fun _ ↦ by simp
    · apply bothA
      · refine arcs.len.vec fun D a hi ↦ ?_
        apply bothA
        · apply bothA
          · refine (arcs.len.pull a).vec fun F b hj ↦ ?_
            exact ((md.pull (b.trans a)).iteQ
              (optimizationWithoutLabel_aux_indicate ((hi.pull b).eqFin hj)) (Run.zeroQ F)).congr
              fun _ ↦ by simp [optimizationWithoutLabel_aux_id,apply_ite (fun t : ℤ ↦ (t : ℚ))]
          · exact grid (tables.len.pull a) (tri.pull a) fun F _ _ _ ↦
              (Run.zeroQ F).congr fun _ ↦ by simp
        · have edge := (arcs.pull a).get hi
          refine (nv.pull a).vec fun F b hv ↦ ?_
          have s := optimizationWithoutLabel_aux_indicate ((edge.fst.pull b).eqFin hv)
          have t := optimizationWithoutLabel_aux_indicate ((edge.snd.pull b).eqFin hv)
          exact ((md.pull (b.trans a)).iteQ (s.subQ t) (Run.zeroQ F)).congr fun _ ↦ by
            exact optimizationWithoutLabel_aux_signed _ _ _ _
      · refine grid tables.len tri fun D a hj hi ↦ ?_
        apply bothA
        · apply bothA
          · exact (arcs.len.pull a).vec fun F _ _ ↦ (Run.zeroQ F).congr fun _ ↦ by simp
          · refine grid (tables.len.pull a) (tri.pull a) fun F b hl ht ↦ ?_
            have eq := ((hj.pull b).eqFin hl).conj ((hi.pull b).eqFin ht)
            exact ((md.pull (b.trans a)).iteQ (optimizationWithoutLabel_aux_indicate eq)
              (Run.zeroQ F)).congr fun _ ↦ by
                simp [Prod.ext_iff,apply_ite (fun t : ℤ ↦ (t : ℚ))]
        · have tab := ((tables.pull a).get hj).fst
          have head := tab.get hi
          have tail := tab.get (intervalsFromDual_aux_prev hi)
          refine (nv.pull a).vec fun F b hv ↦ ?_
          have s := optimizationWithoutLabel_aux_indicate ((head.pull b).eqFin hv)
          have t := optimizationWithoutLabel_aux_indicate ((tail.pull b).eqFin hv)
          exact ((md.pull (b.trans a)).iteQ (s.subQ t) (Run.zeroQ F)).congr fun _ ↦ by
            exact optimizationWithoutLabel_aux_signed _ _ _ _
  · refine nv.vec fun D a hi ↦ ?_
    apply bothA
    · exact ((arcs.len.add (tables.len.mul tri)).pull a).vec fun F _ _ ↦
        (Run.zeroQ F).congr fun _ ↦ by simp
    · have test := (md.neg.pull a).disj (hi.eq (an.pull a))
      refine (nv.pull a).vec fun F b hj ↦ ?_
      exact ((test.pull b).iteQ (optimizationWithoutLabel_aux_indicate
        (hj.eqFin (hi.pull b))) (Run.zeroQ F)).congr fun _ ↦ by
          simp [optimizationWithoutLabel_aux_id,apply_ite (fun t : ℤ ↦ (t : ℚ))]

private theorem optimizationWithoutLabel_aux_length (arg : SP E (fun i ↦ rd (u i))) :
    SP E (fun i ↦ .idx (lengths (u i).P)) :=
  let tabs := arg.snd.fst.snd.snd.snd
  tabs.len.sumIdx (x := fun i j ↦ ((u i).P.table j).size) fun _ a hj ↦
    ((tabs.pull a).get hj).snd.fst.len

section
variable {H : Ω → Type} {r : Ω → ℕ} {g : ∀ i, Fin (r i) ≃ H i}
  {T : ∀ i, Table (H i)} {v : ∀ i, Fractions (T i).size} {j : ∀ i, Fin (T i).size}

private theorem optimizationWithoutLabel_aux_pad_code (ht : SP E (fun i ↦ menu (g i) (T i) (v i)))
    {a : Ω → ℕ} (hi : SP E (fun i ↦ .idx (a i))) :
    SP E (fun i ↦ .idx (pad (T i) (a i)).val) := by
  refine ((hi.lt ht.fst.len).ite hi (Run.zero E)).congr fun i ↦ ?_
  unfold optimizationWithoutLabel_aux_pad
  split <;> simp_all only

private theorem optimizationWithoutLabel_aux_match {x y : Ω → Triple}
    (hx : SP E (fun i ↦ .integerVector (x i))) (hy : SP E (fun i ↦ .integerVector (y i))) :
    SP E (fun i ↦ .bit (decide (x i = y i))) := by
  refine (hx.len.all (R := fun i t ↦ (x i t : ℚ) = y i t)
    fun _ a hj ↦ ((hx.pull a).entry hj).eqQ ((hy.pull a).entry hj)).iff fun i ↦ ?_
  simp [funext_iff]

private theorem optimizationWithoutLabel_aux_best (ht : SP E (fun i ↦ menu (g i) (T i) (v i)))
    (hv : ∀ i t, (v i).val t = ((T i).row t).c)
    (hj : SP E (fun i ↦ .idx (j i).val)) :
    SP E (fun i ↦ .bit (decide (((T i).row (j i)).c =
      traceCost (T i) ((T i).row (j i)).q))) := by
  have row := (ht.fst.get hj).fst
  have values := ht.snd.fractionValues
  have price := values.entry hj
  refine (ht.fst.len.all (R := fun i t ↦ ((T i).row t).q = ((T i).row (j i)).q →
      (v i).val (j i) ≤ (v i).val t)
    fun _ a hi ↦ (optimizationWithoutLabel_aux_match (((ht.fst.pull a).get hi).fst)
      (row.pull a)).imp ((price.pull a).leQ ((values.pull a).entry hi))).iff fun i ↦ ?_
  simp only [hv]
  have h : (T i).offers ((T i).row (j i)).q ((T i).row (j i)).h ((T i).row (j i)).c := ⟨_,rfl⟩
  constructor
  · intro hall
    obtain ⟨_,t,he⟩ := Table.cost_mem h.mem
    exact le_antisymm (by simpa [he] using hall t (by rw [he])) h.cost_le
  · intro he t eq
    have hs : (T i).offers ((T i).row t).q ((T i).row t).h ((T i).row t).c := ⟨_,rfl⟩
    rw [he,← eq]
    exact hs.cost_le

end

set_option maxHeartbeats 1200000 in
private theorem optimizationWithoutLabel_aux_full_matrix (arg : SP E (fun i ↦ rd (u i))) :
    SP E (fun i ↦ arr (r₁ (u i).n (u i).e (u i).k) fun r ↦
      arr (t₁ (u i).n (u i).e (u i).k (lengths (u i).P)) fun t ↦
        .rat (fullA (u i).P (u i).m r t)) := by
  have nv := arg.snd.fst.fst
  have arcs := arg.snd.fst.snd.snd.fst.fst
  have tabs := arg.snd.fst.snd.snd.snd
  have nk := tabs.len
  have len := optimizationWithoutLabel_aux_length arg
  have tri := Run.const E 3
  have mat := optimizationWithoutLabel_aux_matrix arg
  unfold optimizationWithoutLabel_aux_r' optimizationWithoutLabel_aux_t'
  apply bothA
  · refine mat.len.vec fun D a hi ↦ ?_
    apply bothA
    · exact (mat.pull a).get hi
    · exact ((nk.mul len).pull a).vec fun F _ _ ↦ (Run.zeroQ F).congr fun _ ↦ by simp
        [optimizationWithoutLabel_aux_full]
  · apply bothA
    · refine nk.vec fun D a hj ↦ ?_
      apply bothA
      · exact (((arcs.len.add (nk.mul tri)).add nv).pull a).vec fun F _ _ ↦
          (Run.zeroQ F).congr fun _ ↦ by simp [optimizationWithoutLabel_aux_full]
      · refine grid (nk.pull a) (len.pull a) fun F b hl _ ↦ ?_
        exact (optimizationWithoutLabel_aux_indicate (hl.eqFin (hj.pull b))).congr
          fun _ ↦ by simp [optimizationWithoutLabel_aux_full,optimizationWithoutLabel_aux_id,
            apply_ite (fun x : ℤ ↦ (x : ℚ))]
    · refine grid nk tri fun D a hj hi ↦ ?_
      apply bothA
      · unfold optimizationWithoutLabel_aux_t
        apply bothA
        · apply bothA
          · exact (arcs.len.pull a).vec fun F _ _ ↦ (Run.zeroQ F).congr
              fun _ ↦ by simp [optimizationWithoutLabel_aux_full]
          · refine grid (nk.pull a) (tri.pull a) fun F b hl ht ↦ ?_
            exact (optimizationWithoutLabel_aux_indicate
              ((hl.eqFin (hj.pull b)).conj (ht.eqFin (hi.pull b)))).congr fun _ ↦ by
                simp [optimizationWithoutLabel_aux_full,Prod.ext_iff,apply_ite (fun x : ℤ ↦ (x : ℚ))]
        · exact (nv.pull a).vec fun F _ _ ↦ (Run.zeroQ F).congr
            fun _ ↦ by simp [optimizationWithoutLabel_aux_full]
      · have menu := ((tabs.pull a).get hj).snd
        have z := (menu.fst.get (i := fun i ↦ ⟨0,((u i.1).P.table (finProdFinEquiv.symm i.2).1).nonempty⟩) (Run.zero D)).fst.entry hi
        refine grid (nk.pull a) (len.pull a) fun F b hl ht ↦ ?_
        have p := optimizationWithoutLabel_aux_pad_code (menu.pull b) ht
        have v := (((menu.fst.pull b).get p).fst).entry (hi.pull b)
        exact ((hl.eqFin (hj.pull b)).iteQ ((z.pull b).subQ v) (Run.zeroQ F)).congr fun _ ↦ by
          simp [optimizationWithoutLabel_aux_full,optimizationWithoutLabel_aux_base,
            optimizationWithoutLabel_aux_row,apply_ite (fun x : ℤ ↦ (x : ℚ))]
          rfl

private theorem optimizationWithoutLabel_aux_target_code (arg : SP E (fun i ↦ rd (u i))) :
    SP E (fun i ↦ arr (r₁ (u i).n (u i).e (u i).k) fun r ↦
      .rat (fullB (u i).P (u i).m r)) := by
  have tabs := arg.snd.fst.snd.snd.snd
  unfold optimizationWithoutLabel_aux_r'
  apply bothA
  · exact optimizationWithoutLabel_aux_rhs_code arg
  · apply bothA
    · exact tabs.len.vec fun D _ _ ↦ (Run.oneQ D).congr fun _ ↦ by simp
        [optimizationWithoutLabel_aux_target]
    · refine grid tabs.len (Run.const E 3) fun D a hj hi ↦ ?_
      have menu := ((tabs.pull a).get hj).snd
      exact (menu.fst.get (i := fun i ↦ ⟨0,((u i.1).P.table (finProdFinEquiv.symm i.2).1).nonempty⟩) (Run.zero D)).fst.entry hi

private def optimizationWithoutLabel_aux_boundPair {I : Type} (D : Bounds I) (i : I) :=
  Value.pair (.endpoint (D.lo i)) (.endpoint (D.hi i))

local notation "bp" => optimizationWithoutLabel_aux_boundPair

private theorem optimizationWithoutLabel_aux_zip {s : Ω → ℕ} {D : ∀ i, Bounds (Fin (s i))}
    (hd : SP E (fun i ↦ (D i).input)) :
    SP E (fun i ↦ arr (ix (s i)) (bp (D i))) :=
  hd.fst.len.vec fun _ a hi ↦ ((hd.fst.pull a).get hi).both ((hd.snd.pull a).get hi)

private theorem optimizationWithoutLabel_aux_unzip {s : Ω → ℕ} {I : Ω → Type}
    {D : ∀ i, Bounds (I i)} {a : ∀ i, I i ≃ Fin (s i)}
    (hd : SP E (fun i ↦ arr (a i) (bp (D i)))) :
    SP E (fun i ↦ .ends ((D i).lo ∘ (a i).symm)) ∧
      SP E (fun i ↦ .ends ((D i).hi ∘ (a i).symm)) :=
  ⟨hd.len.vec fun _ l hi ↦ ((hd.pull l).get hi).fst,
   hd.len.vec fun _ l hi ↦ ((hd.pull l).get hi).snd⟩

private theorem optimizationWithoutLabel_aux_full_box (arg : SP E (fun i ↦ rd (u i))) :
    SP E (fun i ↦ arr (t₁ (u i).n (u i).e (u i).k (lengths (u i).P))
      (bp (fullD (u i).P (u i).m (u i).B (u i).J))) := by
  have arcs := arg.snd.fst.snd.snd.fst.snd.fst
  have tabs := arg.snd.fst.snd.snd.snd
  have len := optimizationWithoutLabel_aux_length arg
  unfold optimizationWithoutLabel_aux_t' optimizationWithoutLabel_aux_t
  apply bothA
  · apply bothA
    · apply bothA
      · exact optimizationWithoutLabel_aux_zip (D := fun i ↦
          intervalsFromDual_aux_closed (u i).P.lo (u i).P.hi)
          (intervalsFromDual_aux_closed_code arcs.fst arcs.snd)
      · have none : SP E (fun _ ↦ Value.endpoint .none) :=
          (Run.no E).both ((Run.zeroQ E).congr fun _ ↦ by simp)
        exact (tabs.len.mul (Run.const E 3)).vec fun _ a _ ↦ (none.both none).pull a
    · exact optimizationWithoutLabel_aux_zip (D := fun i ↦ vertices (u i).m (u i).B)
        (optimizationWithoutLabel_aux_extra arg).snd.fst
  · refine grid tabs.len len fun D a hj hi ↦ ?_
    have menu := ((tabs.pull a).get hj).snd
    have p := optimizationWithoutLabel_aux_pad_code menu hi
    have test := intervalsFromDual_aux_test_code ((arg.snd.snd.fst.pull a).get hj)
      (menu.fst.get p).fst
    have valid := test.conj (optimizationWithoutLabel_aux_best menu
      (fun i ↦ (u i.1).P.displayed _) p)
    have yes := Run.yes D
    exact ((yes.both (Run.zeroQ D)).both
      (yes.both (optimizationWithoutLabel_aux_indicate valid))).congr fun i ↦ by
        simp [optimizationWithoutLabel_aux_boundPair,optimizationWithoutLabel_aux_limits,
          optimizationWithoutLabel_aux_allowed,optimizationWithoutLabel_aux_row,Value.endpoint]
        have cast (p : Prop) (d d' : Decidable p) :
            @ite ℚ p d 1 0 = (↑(@ite ℤ p d' 1 0) : ℚ) := by
          have : d = d' := Subsingleton.elim _ _
          subst d'
          split <;> simp
        exact @cast _ _ _

private theorem optimizationWithoutLabel_aux_second_code {solve : LPSolver}
    (prog : LPProgram.{1} solve) (arg : SP E (fun i ↦ rd (u i)))
    {U : ∀ i, Bounds (Fin (u i).e)} {V : ∀ i, Bounds (Fin (u i).n)}
    {W' : ∀ i, Fin (u i).k → Bounds (Fin 3)}
    (hd : SP E (fun i ↦ .pair (U i).input
      (.pair (V i).input (.vec (u i).k fun j ↦ (W' i j).input)))) :
    SP E (fun i ↦ optimizationWithoutLabel_aux_second (u i).P (u i).m solve (U i) (V i) (W' i)) := by
  have box : SP E (fun i ↦ arr (t₀ (u i).n (u i).e (u i).k)
      (bp (optimizationWithoutLabel_aux_bounds (U i) (V i) (W' i)))) := by
    unfold optimizationWithoutLabel_aux_t
    apply bothA
    · apply bothA
      · exact optimizationWithoutLabel_aux_zip (D := U) hd.fst
      · refine grid hd.snd.snd.len (Run.const E 3) fun _ a hj hi ↦ ?_
        have w := (hd.snd.snd.pull a).get hj
        exact (w.fst.get hi).both (w.snd.get hi)
    · exact optimizationWithoutLabel_aux_zip (D := V) hd.snd.fst
  obtain ⟨l,h⟩ := optimizationWithoutLabel_aux_unzip box
  unfold optimizationWithoutLabel_aux_second
  apply optimizationWithoutLabel_aux_status prog
  · exact optimizationWithoutLabel_aux_matrix arg
  · exact optimizationWithoutLabel_aux_rhs_code arg
  · exact l
  · exact h
  · exact (zeroProgram l.len).both
      (l.len.vector (x := fun _ _ ↦ ((1 : ℕ) : ℚ)) fun D _ _ ↦ (Run.oneQ D).congr fun _ ↦ by simp)

private def optimizationWithoutLabel_aux_component {s : ℕ} (v : Fractions s) (i : Fin s) :=
  (v.num i, v.den i)

private def optimizationWithoutLabel_aux_coeff : FC n e k (lengths P) → ℤ × ℕ :=
  Sum.elim (pack (optimizationWithoutLabel_aux_component P.price)
    (fun _ ↦ (0,1)) (fun _ _ ↦ (0,1)))
    (fun p ↦ optimizationWithoutLabel_aux_component (P.prices p.1) (pad (P.table p.1) p.2))

private def optimizationWithoutLabel_aux_cost : Fractions dimX :=
  let f := optimizationWithoutLabel_aux_coeff P
  ⟨fun i ↦ (f ((coords).symm i)).1,fun i ↦ (f ((coords).symm i)).2,by
    intro i
    generalize (coords).symm i = a
    rcases a with (((i|i)|i)|i)
    · exact P.price.pos i
    · exact Nat.one_pos
    · exact Nat.one_pos
    · exact (P.prices i.1).pos _⟩

local notation "cost₁" => optimizationWithoutLabel_aux_cost

omit [AddCommGroup G] [Fintype G] in
private theorem optimizationWithoutLabel_aux_cost_eq :
    (cost₁ P).val ∘ coords = objQ P := by
  ext (((i|i)|i)|i) <;>
    simp [optimizationWithoutLabel_aux_cost,Fractions.val,optimizationWithoutLabel_aux_coeff,
      optimizationWithoutLabel_aux_vec,optimizationWithoutLabel_aux_component,Function.uncurry,
      optimizationWithoutLabel_aux_obj,optimizationWithoutLabel_aux_row]
  exact P.displayed _ _

private theorem optimizationWithoutLabel_aux_cost_code (arg : SP E (fun i ↦ rd (u i))) :
    SP E (fun i ↦ .fractions (cost₁ (u i).P)) := by
  have tabs := arg.snd.fst.snd.snd.snd
  have arcs := arg.snd.fst.snd.snd.fst.snd.snd
  have cols : SP E (fun i ↦ arr (t₁ (u i).n (u i).e (u i).k (lengths (u i).P))
      fun t ↦ .pair (.rat (optimizationWithoutLabel_aux_coeff (u i).P t).1)
        (.rat (optimizationWithoutLabel_aux_coeff (u i).P t).2)) := by
    unfold optimizationWithoutLabel_aux_t' optimizationWithoutLabel_aux_t
    apply bothA
    · apply bothA
      · apply bothA
        · exact arcs.fst.len.vec fun _ a hi ↦ ((arcs.fst.pull a).entry hi).both
            ((arcs.snd.pull a).entry hi)
        · exact (tabs.len.mul (Run.const E 3)).vec fun D _ _ ↦
            ((Run.zeroQ D).both (Run.oneQ D)).congr fun _ ↦ by
              simp [optimizationWithoutLabel_aux_coeff,optimizationWithoutLabel_aux_vec,Function.uncurry]
      · exact arg.snd.fst.fst.vec fun D _ _ ↦
          ((Run.zeroQ D).both (Run.oneQ D)).congr fun _ ↦ by
            simp [optimizationWithoutLabel_aux_coeff,optimizationWithoutLabel_aux_vec]
    · refine grid tabs.len (optimizationWithoutLabel_aux_length arg) fun D a hj hi ↦ ?_
      have menu := ((tabs.pull a).get hj).snd
      have j := optimizationWithoutLabel_aux_pad_code menu hi
      exact (menu.snd.fst.entry j).both (menu.snd.snd.entry j)
  exact (cols.len.vec fun _ a hi ↦ ((cols.pull a).get hi).fst).both
    (cols.len.vec fun _ a hi ↦ ((cols.pull a).get hi).snd)

private theorem optimizationWithoutLabel_aux_first_code {solve : LPSolver}
    (prog : LPProgram.{1} solve) (arg : SP E (fun i ↦ rd (u i))) :
    SP E (fun i ↦ optimizationWithoutLabel_aux_first (u i).P (u i).m (u i).B
      (u i).J solve (cost₁ (u i).P)) := by
  obtain ⟨l,h⟩ := optimizationWithoutLabel_aux_unzip (optimizationWithoutLabel_aux_full_box arg)
  unfold optimizationWithoutLabel_aux_first
  apply optimizationWithoutLabel_aux_status prog
  · exact optimizationWithoutLabel_aux_full_matrix arg
  · exact optimizationWithoutLabel_aux_target_code arg
  · exact l
  · exact h
  · exact optimizationWithoutLabel_aux_cost_code arg

section
variable {d p s : Ω → ℕ} {v c : ∀ i, Fractions (d i)}

private theorem optimizationWithoutLabel_aux_sub_code {j : ∀ i, Fin (s i) → Fin (d i)}
    (hv : SP E (fun i ↦ .fractions (v i)))
    (hj : SP E (fun i ↦ .vec (s i) fun a ↦ .idx (j i a).val)) :
    SP E (fun i ↦ .fractions (subF (v i) (j i))) := by
  exact (hj.len.vec fun _ l hi ↦ (hv.fst.pull l).entry ((hj.pull l).get hi)).both
    (hj.len.vec fun _ l hi ↦ (hv.snd.pull l).entry ((hj.pull l).get hi))

private theorem optimizationWithoutLabel_aux_mult_code {j : ∀ i, Fin (s i) → Fin (p i) → Fin (d i)}
    (hv : SP E (fun i ↦ .fractions (v i))) (hc : SP E (fun i ↦ .fractions (c i)))
    (hj : SP E (fun i ↦ .vec (s i) fun a ↦ .vec (p i) fun b ↦ .idx (j i a b).val)) :
    SP E (fun i ↦ .fractions (multF (v i) (c i) (j i))) := by
  have num : SP E (fun i ↦ .rats fun a ↦ ∑ b, (clearVec (v i) (j i a b) : ℚ) *
      clearVec (c i) (j i a b)) := by
    refine hj.len.vector fun D l hi ↦ ?_
    have row := (hj.pull l).get hi
    refine row.len.sumQ fun _ m' hb ↦ ?_
    have addr := (row.pull m').get hb
    exact (((clearProgram hv).pull (m'.trans l)).entry addr).mulQ
      (((clearProgram hc).pull (m'.trans l)).entry addr)
  have den := (factors hv).mulQ (factors hc)
  exact (num.both (hj.len.vec (x := fun i _ ↦ .rat ((factor (v i) : ℚ) * factor (c i)))
    fun _ l _ ↦ den.pull l)).congr fun _ ↦ by
      simp [Value.fractions,Value.integerVector,optimizationWithoutLabel_aux_mult,Value.rats]

private theorem optimizationWithoutLabel_aux_price_code
    {y : ∀ i, Fractions (p i+p i+(d i+d i))} {j : ∀ i, Fin (s i) → Fin (p i)}
    (hy : SP E (fun i ↦ .fractions (y i))) (hp : SP E (fun i ↦ .idx (p i)))
    (hj : SP E (fun i ↦ .vec (s i) fun a ↦ .idx (j i a).val)) :
    SP E (fun i ↦ .fractions (priceF (y i) (j i))) := by
  have num := clearProgram hy
  refine Run.both (P := fun _ _ ↦ True) (Q := fun _ _ ↦ True) ?_
    (hj.len.vec fun _ l _ ↦ (factors hy).pull l)
  refine hj.len.vec fun _ l hi ↦ ?_
  have addr := (hj.pull l).get hi
  have a := (num.pull l).entry (j := fun i : Steps s ↦
    ((j i.1 i.2).natAdd (p i.1)).castAdd (d i.1+d i.1)) ((hp.pull l).add addr)
  have b := (num.pull l).entry (j := fun i : Steps s ↦
    ((j i.1 i.2).castAdd (p i.1)).castAdd (d i.1+d i.1)) addr
  exact (a.subQ b).congr fun _ ↦ by simp [optimizationWithoutLabel_aux_price]
end

private def optimizationWithoutLabel_aux_primal (a : RationalPair n e k) :=
  Value.pair (.pair (.fractions a.x) (.pair (.fractions a.φ)
    (.pair (.vec k fun j ↦ .fractions (a.mean j)) (.fractions a.price))))
    (.pair (.fractions a.balance) (.vec k fun j ↦ .fractions (a.terminal j)))

private abbrev optimizationWithoutLabel_aux_nx (i : Data₀) := nc i.n i.e i.k (lengths i.P)
private abbrev optimizationWithoutLabel_aux_ny (i : Data₀) := nr i.n i.e i.k + nr i.n i.e i.k +
  (optimizationWithoutLabel_aux_nx i + optimizationWithoutLabel_aux_nx i)

local notation "nx" => optimizationWithoutLabel_aux_nx
local notation "ny" => optimizationWithoutLabel_aux_ny
local notation "rp" => optimizationWithoutLabel_aux_primal

set_option maxHeartbeats 900000 in
private theorem optimizationWithoutLabel_aux_pair_code (arg : SP E (fun i ↦ rd (u i)))
    {v : ∀ i, Fractions (nx (u i))} {y : ∀ i, Fractions (ny (u i))}
    (hv : SP E (fun i ↦ .fractions (v i))) (hy : SP E (fun i ↦ .fractions (y i))) :
    SP E (fun i ↦ rp (optimizationWithoutLabel_aux_pair (u i).P (cost₁ (u i).P) (v i) (y i))) := by
  have nn := arg.snd.fst.fst
  have ne := arg.snd.fst.snd.snd.fst.fst.len
  have nk := arg.snd.fst.snd.snd.snd.len
  have tri := Run.const E 3
  have m := ne.add (nk.mul tri)
  have len := optimizationWithoutLabel_aux_length arg
  have hr := (((nn.add nk).add m).add nn).add (nk.add (nk.mul tri))
  have c := optimizationWithoutLabel_aux_cost_code arg
  unfold optimizationWithoutLabel_aux_primal optimizationWithoutLabel_aux_pair
  dsimp only
  apply Run.both (P := fun _ _ ↦ True) (Q := fun _ _ ↦ True)
  · apply Run.both (P := fun _ _ ↦ True) (Q := fun _ _ ↦ True)
    · apply optimizationWithoutLabel_aux_sub_code hv
      exact ne.vec fun _ _ hi ↦ hi
    · apply Run.both (P := fun _ _ ↦ True) (Q := fun _ _ ↦ True)
      · apply optimizationWithoutLabel_aux_sub_code hv
        exact nn.vec fun _ a hi ↦ (m.pull a).add hi
      · apply Run.both (P := fun _ _ ↦ True) (Q := fun _ _ ↦ True)
        · refine nk.vec fun D a hj ↦ ?_
          apply optimizationWithoutLabel_aux_sub_code (hv.pull a)
          exact (tri.pull a).vec fun _ b hi ↦ (ne.pull (b.trans a)).add
            ((tri.pull (b.trans a)).packIndex (hj.pull b) hi)
        · apply optimizationWithoutLabel_aux_mult_code c hv
          exact nk.vec fun D a hj ↦ (len.pull a).vec fun _ b hi ↦
            ((m.add nn).pull (b.trans a)).add ((len.pull (b.trans a)).packIndex (hj.pull b) hi)
  · apply Run.both (P := fun _ _ ↦ True) (Q := fun _ _ ↦ True)
    · apply optimizationWithoutLabel_aux_price_code hy hr
      exact nn.vec fun _ _ hi ↦ hi
    · refine nk.vec fun D a hj ↦ ?_
      apply optimizationWithoutLabel_aux_price_code (hy.pull a) (hr.pull a)
      exact (tri.pull a).vec fun _ b hi ↦ ((nn.add nk).pull (b.trans a)).add
        ((ne.pull (b.trans a)).add ((tri.pull (b.trans a)).packIndex (hj.pull b) hi))

private theorem optimizationWithoutLabel_aux_trim {n : Ω → ℕ} {a : ∀ i, Fin (n i)}
    {x : ∀ i, Vec ℤ (n i)} (ha : SP E (fun i ↦ .idx (a i).val))
    (hx : SP E (fun i ↦ .integerVector (x i))) :
    SP E (fun i ↦ .integerVector ((List.ofFn (x i)).eraseIdx (a i).val).get) := by
  let len := fun i ↦ ((List.ofFn (x i)).eraseIdx (a i).val).length
  have e (i) : len i = n i - 1 := by simp [len,List.length_eraseIdx_of_lt]
  have hlen : SP E (fun i ↦ .idx (len i)) :=
    (hx.len.sub (Run.one E)).congr fun i ↦ by rw [e]
  let j := fun i : Steps len ↦ (⟨if i.2.val < (a i.1).val then i.2.val else i.2.val + 1,by
    have h := i.2.isLt
    have := e i.1
    split <;> omega⟩ : Fin (n i.1))
  refine hlen.vector fun D l hi ↦ ?_
  have h := (hi.lt (ha.pull l)).iteIdx hi (hi.add (Run.one D))
  refine ((hx.pull l).entry (j := j) h).congr fun i ↦ ?_
  simp only [List.get_eq_getElem,List.getElem_eraseIdx,j]
  split <;> simp

private theorem optimizationWithoutLabel_aux_reply {s : Ω → ℕ} {v : ∀ i, Fractions (s i)}
    (hv : SP E (fun i ↦ .fractions (v i))) : SP E (fun i ↦ priceReply (v i)) := by
  have h := hv.fst.len.all (R := fun i j ↦ (v i).val j = 0)
    fun D a hi ↦ ((hv.fractionValues.pull a).entry hi).eqQ (Run.zeroQ D)
  have hz := h.iff (B := fun i ↦ (v i).val = 0) (fun i ↦ by simp [funext_iff])
  exact hz.ite ((Run.yes E).both (Run.no E)) ((Run.no E).both hv)

private theorem optimizationWithoutLabel_aux_labels (arg : SP E (fun i ↦ rd (u i)))
    {x : ∀ i, Vec ℤ (u i).e} {q : ∀ i, Fin (u i).k → Triple}
    (hq : ∀ i j, q i j ∈ ((u i).P.table j).domain)
    (h : SP E (fun i ↦ .vec (u i).k fun j ↦ .integerVector (q i j))) :
    SP E (fun i ↦ .labels (u i).g
      (optimizationWithoutLabel_aux_assign (u i).P (x i) (q i) (hq i)).h) := by
  have tabs := arg.snd.fst.snd.snd.snd
  refine tabs.len.vec fun D a hj ↦ ?_
  have menu := ((tabs.pull a).get hj).snd
  have tr := (h.pull a).get hj
  have p := menu.fst.len.selectIndex
    (R := fun i t ↦ (((u i.1).P.table i.2).row t).q = q i.1 i.2 ∧
      (((u i.1).P.table i.2).row t).c = traceCost ((u i.1).P.table i.2) (q i.1 i.2))
    (fun i ↦ optimizationWithoutLabel_aux_pick _ _ (hq i.1 i.2)) ?_
  · exact (menu.fst.get p).snd
  · intro F b hi
    have test := optimizationWithoutLabel_aux_match (((menu.fst.pull b).get hi).fst) (tr.pull b)
    have best := optimizationWithoutLabel_aux_best (menu.pull b)
      (fun i ↦ (u i.1.1).P.displayed _) hi
    exact (test.conj best).iff fun i ↦ and_congr_right fun e ↦ by rw [e]

set_option maxHeartbeats 900000 in
private theorem optimizationWithoutLabel_aux_output (arg : SP E (fun i ↦ rd (u i)))
    {x : ∀ i, Vec ℤ (u i).e} {q : ∀ i, Fin (u i).k → Triple} {φ : ∀ i, Vec ℤ (u i).n}
    {c : Ω → Fractions 1} {a : ∀ i, RationalPair (u i).n (u i).e (u i).k}
    (hc : SP E (fun i ↦ .fractions (c i))) (ha : SP E (fun i ↦ rp (a i)))
    {v : ∀ i, Fractions ((u i).e+(u i).k*3+(u i).n)}
    (hv : SP E (fun i ↦ .fractions (v i))) (hq : ∀ i j, q i j ∈ ((u i).P.table j).domain)
    (he : ∀ i t, (v i).val (t₀ (u i).n (u i).e (u i).k t) =
      ((pack (x i) (φ i) (q i) t : ℤ) : ℚ)) :
    SP E (fun i ↦ withResult (ordinaryOutput (u i).g (u i).m (φ i)
      (optimizationWithoutLabel_aux_assign (u i).P (x i) (q i) (hq i)) (c i)
        (a i).balance (a i).terminal)) := by
  have nn := arg.snd.fst.fst
  have ne := arg.snd.fst.snd.snd.fst.fst.len
  have nk := arg.snd.fst.snd.snd.snd.len
  have tri := Run.const E 3
  have vals := hv.fractionValues
  have hx : SP E (fun i ↦ .integerVector (x i)) := by
    refine ne.vec fun D l hi ↦ ?_
    exact ((vals.pull l).entry (j := fun i ↦ t₀ (u i.1).n (u i.1).e (u i.1).k
      (.inl (.inl i.2))) hi).congr fun i ↦ congrArg Value.rat (he _ _)
  have hp : SP E (fun i ↦ .integerVector (φ i)) := by
    refine nn.vec fun D l hi ↦ ?_
    exact ((vals.pull l).entry (j := fun i ↦ t₀ (u i.1).n (u i.1).e (u i.1).k
      (.inr i.2)) (((ne.add (nk.mul tri)).pull l).add hi)).congr fun i ↦ congrArg Value.rat (he _ _)
  have ht : SP E (fun i ↦ .vec (u i).k fun j ↦ .integerVector (q i j)) := by
    refine nk.vec fun D l hj ↦ (tri.pull l).vec fun F b hi ↦ ?_
    have addr := (ne.pull (b.trans l)).add ((tri.pull (b.trans l)).packIndex (hj.pull b) hi)
    exact ((vals.pull (b.trans l)).entry (j := fun i ↦ t₀ (u i.1.1).n (u i.1.1).e
      (u i.1.1).k (.inl (.inr (i.1.2,i.2)))) addr).congr fun i ↦ congrArg Value.rat (he _ _)
  have tail := ht.both (optimizationWithoutLabel_aux_labels (x := x) arg hq ht)
  have cost := optimizationWithoutLabel_aux_reply hc
  have bal := optimizationWithoutLabel_aux_reply ha.snd.fst
  have term := nk.vec (x := fun i j ↦ priceReply ((a i).terminal j))
    fun _ l hj ↦ optimizationWithoutLabel_aux_reply ((ha.snd.snd.pull l).get hj)
  have an := (optimizationWithoutLabel_aux_extra arg).fst
  refine (Run.yes E).both (Q := fun _ _ ↦ True) ?_
  refine arg.fst.holds.branchOn ?_ ?_
  · intro D b
    let anchor := fun i : {i // (u i).m.isRight = true} ↦ (u i.1).m.getRight i.2
    have idx : SP D (fun i ↦ .idx (anchor i).val) := by
      refine (an.pull b).congr fun i ↦ ?_
      unfold anchor intervalsFromDual_aux_anchor
      generalize_proofs h
      revert h
      cases (u i.1).m <;> simp
    have y := optimizationWithoutLabel_aux_trim idx (hp.pull b)
    refine ((y.both (tail.pull b)).both ((cost.both term).pull b)).congr fun i ↦ ?_
    have h : (u i.1).m = .inr (anchor i) := (Sum.inr_getRight _ _).symm
    rw [h]
    rfl
  · intro D b
    refine (((hx.both tail).both (cost.both bal)).pull b).congr fun i ↦ ?_
    have h := i.2
    cases e : (u i.1).m with
    | inl => rfl
    | inr => simp [e] at h

private def optimizationWithoutLabel_aux_accept (i : Data₀) :=
  OrdinaryReply i.g i.P i.m i.B i.J

local notation "accept₀" => optimizationWithoutLabel_aux_accept

/-- Invoke the interval program of Claim 4.A before removing the literal registers. -/
private theorem optimizationWithoutLabel_aux_tighten {solve : LPSolver} (ok : LPCorrect solve)
    (prog : LPProgram.{1} solve) (arg : SP E (fun i ↦ rd (u i)))
    (hn : Time E.N (fun i ↦ sz (u i)))
    {a : ∀ i, RationalPair (u i).n (u i).e (u i).k}
    (ha : SP E (fun i ↦ rp (a i)))
    (h : ∀ i, PrimalDual (u i).P (u i).m (u i).B (u i).J (a i).point (a i).prices) :
    ∃ y, SP E y ∧ ∀ i, RefinedIntervals (u i).P (u i).m (u i).B (u i).J
      (a i).point (a i).prices (y i) := by
  let f (i : Ω) : intervalsFromDual_aux_input :=
    ⟨(u i).H,(u i).n,(u i).e,(u i).k,(u i).g,(u i).P,(u i).m,(u i).B,(u i).J,
      a i,(u i).graph,h i⟩
  have words : Time intervalsFromDual_aux_size (fun i ↦ (intervalsFromDual_aux_read i).words) := by
    simpa only [intervalsFromDual_aux_read_eq] using intervalsFromDual_aux_words
  let F := make intervalsFromDual_aux_size intervalsFromDual_aux_read words
  obtain ⟨y,hy,hs⟩ := intervalsFromDual_aux_program ok prog
    (show SP F intervalsFromDual_aux_read from Run.arg _)
  refine ⟨y ∘ f,(SilentProgram.of_run words hy).call f hn ((arg.both ha).congr ?_),fun i ↦ hs (f i)⟩
  intro i
  simp only [optimizationWithoutLabel_aux_read,optimizationWithoutLabel_aux_src,
    optimizationWithoutLabel_aux_tail,optimizationWithoutLabel_aux_primal,
    intervalsFromDual_aux_read,intervalsFromDual_aux_tail,f]
  split <;> simp_all only

set_option maxHeartbeats 1200000 in
private theorem optimizationWithoutLabel_aux_finish {solve : LPSolver} (ok : LPCorrect solve)
    (prog : LPProgram.{1} solve) (arg : SP E (fun i ↦ rd (u i)))
    (hn : Time E.N (fun i ↦ sz (u i)))
    {a : ∀ i, RationalPair (u i).n (u i).e (u i).k} {c : Ω → Fractions 1}
    (ha : SP E (fun i ↦ rp (a i))) (hc : SP E (fun i ↦ .fractions (c i)))
    (h : ∀ i, PrimalDual (u i).P (u i).m (u i).B (u i).J (a i).point (a i).prices ∧
      ((c i).val 0 : ℝ) = tilted (u i).P (u i).m 0 (a i).point) :
    ∃ y, SP E y ∧ ∀ i, accept₀ (u i) (y i) := by
  obtain ⟨z,hz,hs⟩ := optimizationWithoutLabel_aux_tighten ok prog arg hn ha (fun i ↦ (h i).1)
  unfold RefinedIntervals at hs
  choose U V W he ht using hs
  have res := optimizationWithoutLabel_aux_second_code prog arg (hz.congr he)
  choose v b x φ q hq hv hu hr using fun i ↦ optimizationWithoutLabel_aux_second_ok
    (u i).P (u i).m (u i).B (u i).J solve ok (u i).g (a i) (h i).1 (c i) (h i).2
      (U i) (V i) (W i) (ht i)
  simp only [hv] at res
  exact ⟨_,optimizationWithoutLabel_aux_output arg hc ha res.snd.fst hq hu,hr⟩

private def optimizationWithoutLabel_aux_yes (solve : LPSolver) (i : Data₀) :=
  ∃ (v : Fractions (nx i)) (y : Fractions (ny i)),
    optimizationWithoutLabel_aux_first i.P i.m i.B i.J solve (cost₁ i.P) =
      package true true (.pair (.fractions v) (.fractions y)) ∧
    let a := optimizationWithoutLabel_aux_pair i.P (cost₁ i.P) v y
    PrimalDual i.P i.m i.B i.J a.point a.prices ∧
      ((multF (cost₁ i.P) v (fun _ : Fin 1 ↦ id)).val 0 : ℝ) = tilted i.P i.m 0 a.point

set_option maxHeartbeats 1200000 in
private theorem optimizationWithoutLabel_aux_program {solve : LPSolver} (ok : LPCorrect solve)
    (prog : LPProgram.{1} solve) (arg : SP E (fun i ↦ rd (u i)))
    (hn : Time E.N (fun i ↦ sz (u i))) :
    ∃ y, SP E y ∧ ∀ i, accept₀ (u i) (y i) := by
  let R (i : Ω) := optimizationWithoutLabel_aux_yes solve (u i)
  have alt (i : Ω) := optimizationWithoutLabel_aux_first_ok (u i).P (u i).m (u i).B
    (u i).J solve ok (cost₁ (u i).P) (optimizationWithoutLabel_aux_cost_eq (u i).P)
  have res := optimizationWithoutLabel_aux_first_code prog arg
  have hx : SP E (fun i ↦ .pair (.bit (decide (R i))) (.bit (decide (R i)))) ∧
      ∀ i, ¬R i → accept₀ (u i) noResult := by
    have no (i : Ω) (hi : ¬R i) := (alt i).resolve_right hi
    constructor
    · have eq (i) : ∃ z, optimizationWithoutLabel_aux_first (u i).P (u i).m (u i).B
          (u i).J solve (cost₁ (u i).P) = package (decide (R i)) (decide (R i)) z := by
        by_cases hi : R i
        · simp only [decide_eq_true hi]
          obtain ⟨_,_,he,_⟩ := hi
          exact ⟨_,he⟩
        · simp only [decide_eq_false hi]
          obtain ⟨_,he,_⟩ := no i hi
          exact ⟨_,he⟩
      choose z hz using eq
      simp only [hz] at res
      exact res.fst
    · intro i hi
      obtain ⟨_,_,hf⟩ := no i hi
      exact .inl ⟨rfl,hf⟩
  have success : ∃ y, SP (E.on R) y ∧ ∀ i, accept₀ (u i.1) (y i) := by
    have a := E.on_lift R
    have hd := arg.pull a
    have hr := res.pull a
    have c := optimizationWithoutLabel_aux_cost_code hd
    choose v y hv ht using fun i : Subtype R ↦
      (show optimizationWithoutLabel_aux_yes solve (u i.1) from i.2)
    simp only [hv] at hr
    have hp := optimizationWithoutLabel_aux_pair_code hd hr.snd.fst hr.snd.snd
    have hc := optimizationWithoutLabel_aux_mult_code
      (j := fun i (_ : Fin 1) ↦ id) c hr.snd.fst
      ((Run.one (E.on R)).vec fun _ l _ ↦ (c.fst.len.pull l).vec fun _ _ hi ↦ hi)
    exact optimizationWithoutLabel_aux_finish ok prog hd (hn.pull Subtype.val) hp hc ht
  obtain ⟨y,hy,ha⟩ := success
  refine ⟨fun i ↦ if h : R i then y ⟨i,h⟩ else noResult,?_,fun i ↦ ?_⟩
  · apply hx.1.fst.branch
    · exact hy.congr fun i ↦ by rw [dite_eq_left i.2]
    · exact ((Run.no _).both (Run.no _)).congr fun i ↦ by rw [dite_eq_right i.2]; rfl
  · dsimp only
    split
    · exact ha _
    · exact hx.2 i ‹_›

/-- With neither arcs nor tables there is no positive price denominator. The
remaining test is zero balance, or admission of the zero anchored potential. -/
private def optimizationWithoutLabel_aux_emptyTest (m : Problem n) (B : Bounds (Fin n)) :=
  match m with
  | .inl b => b = 0
  | .inr _ => B.holds 0

private def optimizationWithoutLabel_aux_emptyOut (mode : Bool) :=
  let empty := Value.vec 0 (fun _ ↦ .bit false)
  let free := Value.pair (.bit true) (.bit false)
  withResult (.pair (.pair empty (.pair empty empty)) (.pair free (if mode then empty else free)))

local notation "emptyTest" => optimizationWithoutLabel_aux_emptyTest
local notation "emptyOut" => optimizationWithoutLabel_aux_emptyOut

private theorem optimizationWithoutLabel_aux_empty_ok (i : Data₀) (he : i.e = 0) (hk : i.k = 0) :
    accept₀ i (if emptyTest i.m i.B then emptyOut i.m.isRight else noResult) := by
  obtain ⟨G,n,e,k,g,P,m,B,J,hp⟩ := i
  change e = 0 at he
  change k = 0 at hk
  subst e k
  let X : TableAssignment G 0 0 := ⟨0,0,0,0⟩
  have uniq (Y : TableAssignment G 0 0) : Y = X := by
    cases Y
    unfold X
    congr 1 <;> exact Subsingleton.elim _ _
  have hn (a : Fin n) (h : m = .inr a) : n ≤ 1 := by
    have hc := hp.2
    rw [h] at hc
    change P.D.Connected at hc
    unfold ArcEndpoints.Connected at hc
    have hb : (SimpleGraph.fromRel fun u v ↦ ∃ j, P.D.tail j = u ∧ P.D.head j = v) = ⊥ := by
      ext u v; simp [SimpleGraph.fromRel]
    rw [hb] at hc
    simpa using Fintype.card_le_one_iff_subsingleton.mpr
      (SimpleGraph.preconnected_bot_iff_subsingleton.mp hc.preconnected)
  change OrdinaryReply g P m B J (if emptyTest m B then emptyOut m.isRight else noResult)
  split
  next ht =>
    have hx : Restricted P m B J 0 X := by
      refine ⟨⟨?_,fun j ↦ j.elim0,fun j ↦ j.elim0,fun j ↦ j.elim0⟩,?_,fun j ↦ j.elim0⟩
      · cases m with
        | inl b =>
          change b = 0 at ht
          exact ⟨rfl,by simp [FlowBalance,ArcEndpoints.outflow,ht]; rfl⟩
        | inr a => exact ⟨rfl,funext fun j ↦ j.elim0,funext fun j ↦ j.elim0⟩
      · cases m with
        | inl => simp
        | inr =>
          intro _
          change B.holds 0 at ht
          rw [show intVec ℝ (0 : Vec ℤ n) = 0 by ext; simp [intVec]]
          exact ht
    refine .inr ⟨0,X,zeros 1,zeros n,fun _ ↦ zeros 3,hx,?_,?_,?_,
      fun _ Y _ ↦ (congrArg P.cost (uniq Y)).symm.le,fun Y _ _ _ _ ↦ congrArg P.cost (uniq Y)⟩
    · simp [TableGraph.cost,IP.evaluate]
    · have ev {f : Fin 0 → Value} : Value.vec 0 f = .vec 0 (fun _ ↦ .bit false) :=
        Value.vec_eq rfl fun j _ _ ↦ j.elim0
      cases m with
      | inl b =>
        simp only [optimizationWithoutLabel_aux_emptyOut,ordinaryOutput,priceReply,
          zeros_val,ite_true,Sum.isRight_inl,Bool.false_eq_true,ite_false,tableOutput,
          Value.integerVector,Value.rats,Value.labels,ev]
      | inr a =>
        have le := hn a rfl
        have ez : Value.integerVector ((List.ofFn (0 : Vec ℤ n)).eraseIdx a.val).get =
            .vec 0 (fun _ ↦ .bit false) := by
          apply Value.vec_eq
          · simp [List.length_eraseIdx_of_lt,a.isLt,Nat.sub_eq_zero_of_le le]
          · exact fun _ j _ ↦ j.elim0
        simp only [optimizationWithoutLabel_aux_emptyOut,ordinaryOutput,priceReply,
          zeros_val,ite_true,Sum.isRight_inr,tableOutput,ez,Value.labels,ev]
    · have h := optimizationWithoutLabel_aux_point P m B J 0 X hx
      have eq : ratVec ℝ X.c = fun j ↦ (traceCost (P.table j) (X.q j) : ℝ) := funext fun j ↦ j.elim0
      rw [eq]
      refine ⟨h,fun π ↦ ?_,fun z _ ↦ ?_⟩
      · change tilted P m π (point P 0 X) = tilted P m 0 (point P 0 X)
        rw [point_value _ _ _ _ _ hx.1,point_value _ _ _ _ _ hx.1]
      · cases m <;> simp [tilted,dotProduct,ratVec]
  next ht =>
    refine .inl ⟨rfl,?_⟩
    rintro ⟨φ,Y,hy⟩
    apply ht
    cases m with
    | inl b =>
      have h : FlowBalance P b Y.x Y.q := hy.1.1.2
      change b = 0
      rw [← h]
      ext; simp [ArcEndpoints.outflow,contribution]
    | inr a =>
      have le := hn a rfl
      have z : intVec ℝ φ = 0 := by
        ext j
        have eq : j = a := Fin.ext (by omega)
        rw [eq]
        simp [intVec,show φ a = 0 from hy.1.1.1]
      change B.holds 0
      rw [← z]
      exact hy.2.1 rfl

private theorem optimizationWithoutLabel_aux_empty_code (mode : Bool)
    (hm : ∀ i, (u i).m.isRight = mode) (arg : Seed.SP E (fun i ↦ src₀ (u i))) :
    Seed.SP E (fun i ↦ if emptyTest (u i).m (u i).B then emptyOut (u i).m.isRight else noResult) := by
  have test : Seed.SP E (fun i ↦ .bit (decide (emptyTest (u i).m (u i).B))) := by
    cases mode with
    | false =>
      let b := fun i ↦ Sum.elim id (fun _ ↦ 0) (u i).m
      have hb : Seed.SP E (fun i ↦ .integerVector (b i)) := by
        refine arg.snd.snd.congr fun i ↦ ?_
        have h := hm i
        unfold optimizationWithoutLabel_aux_tail b
        cases e : (u i).m with
        | inl => rfl
        | inr => simp [e] at h
      have check := hb.len.all (R := fun i j ↦ b i j = 0) fun D a hj ↦ by
        have v := (hb.pull a).get hj
        exact (v.eqQ (v.subQ v)).iff fun _ ↦ by simp
      refine check.iff fun i ↦ ?_
      have h := hm i
      unfold b optimizationWithoutLabel_aux_emptyTest
      cases e : (u i).m with
      | inl => simp [funext_iff]
      | inr => simp [e] at h
    | true =>
      have hd : Seed.SP E (fun i ↦ .pair (.idx (intervalsFromDual_aux_anchor (u i).m))
          (u i).B.input) := by
        refine arg.snd.snd.congr fun i ↦ ?_
        have h := hm i
        unfold optimizationWithoutLabel_aux_tail
        cases e : (u i).m with
        | inl => simp [e] at h
        | inr => rfl
      have low := hd.snd.fst.len.all (R := fun i j ↦ ((u i).B.lo j).isSome = true →
          (((u i).B.lo j).getD 0 : ℚ) ≤ 0) fun _ a hj ↦ by
        have v := (hd.snd.fst.pull a).get hj
        exact (v.fst.holds.imp (v.snd.leQ (v.snd.subQ v.snd))).iff fun _ ↦ by simp
      have high := hd.snd.snd.len.all (R := fun i j ↦ ((u i).B.hi j).isSome = true →
          0 ≤ (((u i).B.hi j).getD 0 : ℚ)) fun _ a hj ↦ by
        have v := (hd.snd.snd.pull a).get hj
        exact (v.fst.holds.imp ((v.snd.subQ v.snd).leQ v.snd)).iff fun _ ↦ by simp
      refine (low.conj high).iff fun i ↦ ?_
      have h := hm i
      unfold optimizationWithoutLabel_aux_emptyTest
      cases e : (u i).m with
      | inl => simp [e] at h
      | inr =>
        unfold Bounds.holds RealIntervals
        apply and_congr <;> apply forall_congr' <;> intro j
        · cases (u i).B.lo j <;> simp
        · cases (u i).B.hi j <;> simp
  have z : Seed.SP E (fun _ ↦ .vec 0 fun _ ↦ .bit false) :=
    (Seed.Run.zero E).vec fun D _ _ ↦ Seed.Run.no D
  have free := (Seed.Run.yes E).both (Seed.Run.no E)
  have success : Seed.SP E (fun _ ↦ emptyOut mode) := by
    cases mode
    · exact (Seed.Run.yes E).both ((z.both (z.both z)).both (free.both free))
    · exact (Seed.Run.yes E).both ((z.both (z.both z)).both (free.both z))
  exact (test.ite success ((Seed.Run.no E).both (Seed.Run.no E))).congr fun i ↦ by rw [hm]; rfl

local notation "N₀" => optimizationWithoutLabel_aux_size
local notation "pWords" => WordCost.pair
local notation "vWords" => WordCost.vec

private theorem optimizationWithoutLabel_aux_words : Time N₀ fun u ↦ (optimizationWithoutLabel_aux_src u).words := by
  have hn : Time N₀ (fun u ↦ u.n) := Small.base.mono fun u ↦ by
    unfold optimizationWithoutLabel_aux_size TableGraph.dimensions; omega
  have he : Time N₀ (fun u ↦ u.e) := Small.base.mono fun u ↦ by
    unfold optimizationWithoutLabel_aux_size TableGraph.dimensions; omega
  have hk : Time N₀ (fun u ↦ u.k) := Small.base.mono fun u ↦
    (intervalsFromDual_aux_k u.P).trans (Nat.le_add_right _ _)
  have hm : Time N₀ (fun u ↦ Fintype.card u.H) :=
    Small.base.mono fun _ ↦ Nat.le_add_left _ _
  have hr : Time (fun i : Steps (fun u : Data₀ ↦ u.k) ↦ N₀ i.1)
      (fun i ↦ (i.1.P.table i.2).size) := by
    refine (Small.base.mul (hm.pull Sigma.fst)).mono fun i ↦
      (intervalsFromDual_aux_table_size _).trans (Nat.mul_le_mul_right _ ?_)
    have h := Finset.single_le_sum (f := fun j ↦ (i.1.P.table j).domain.card)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i.2)
    unfold optimizationWithoutLabel_aux_size TableGraph.dimensions
    omega
  have tail : Time N₀ (fun u ↦ (optimizationWithoutLabel_aux_tail u).words) := by
    have b : Time N₀ (fun u ↦ u.B.input.words) := intervalsFromDual_aux_bounds_words hn
    refine (((hn.add hn).add b).add (.const 2)).mono fun u ↦ ?_
    unfold optimizationWithoutLabel_aux_tail
    split
    · simp [Value.integerVector]; omega
    · rename_i v
      rw [Value.words,Value.words]
      omega
  have labels : Time N₀ (fun u ↦ (Value.pair (.fixedTable u.g)
      (.pair (.labels u.g u.P.D.gain) (.groupIndex u.g u.P.target))).words) := by
    have cells := ((hm.mul hm).add hm).add (.const 1)
    have square := ((hm.mul cells).add hm).add (.const 1)
    have gain := ((he.mul hm).add he).add (.const 1)
    exact ((square.add ((gain.add hm).add (.const 1))).add (.const 1)).mono fun u ↦
      labelWords ⟨_,u.H,u.group,u.g,u.P.D.gain,u.P.target⟩
  have tables : Time N₀ (fun u ↦ (Value.vec u.k (u.P.tableInput u.g)).words) := by
    refine vWords hk (pWords (vWords (.const 3) ?_)
      (pWords (vWords hr (pWords (.const 7) ?_)) (WordCost.fractions hr)))
    · exact ((hn.pull Sigma.fst).pull Sigma.fst).mono fun i ↦
        (i.1.1.P.terminals i.1.2 i.2).isLt
    · exact ((hm.pull Sigma.fst).pull Sigma.fst).mono fun i ↦
        (i.1.1.g.symm ((i.1.1.P.table i.1.2).row i.2).h).isLt
  have graph : Time N₀ (fun u ↦ (u.P.input u.g).words) := by
    refine pWords (hn.add (.const 1)) (pWords labels (pWords (pWords (vWords he (pWords ?_ ?_))
      (pWords (pWords (vWords he (.const 1)) (vWords he (.const 1)))
        (WordCost.fractions he))) tables))
    · exact (hn.pull Sigma.fst).mono fun i ↦ (i.1.P.D.tail i.2).isLt
    · exact (hn.pull Sigma.fst).mono fun i ↦ (i.1.P.D.head i.2).isLt
  exact pWords graph (pWords (vWords hk (intervalsFromDual_aux_bounds_words (.const 3))) tail)

private theorem optimizationWithoutLabel_aux_empty_act (mode : Bool)
    (hm : ∀ i, (u i).m.isRight = mode)
    (es : E.src = fun i ↦ src₀ (u i)) (hs : ∀ i, E.oracle i = silent) :
    Act E (fun i ↦ if emptyTest (u i).m (u i).B then emptyOut (u i).m.isRight else noResult) := by
  have ha : Act E (fun i ↦ src₀ (u i)) := Act.arg E es
  obtain ⟨_,tab⟩ := ha.fst.snd.fst.fst
  have raw : Act E E.src := es.symm ▸ ha
  obtain ⟨_,same⟩ := raw
  have padded := same.pair (tab.pair same)
  have init := padded.comp (Seed.Integral.start (fun i ↦ Fintype.card_pos (α := (u i).H)) padded.out)
  have seed := (init.comp init.out.first).pair same
  have h : Seed.SP E (fun i ↦ src₀ (u i)) := by rw [← es]; exact Seed.Run.arg E
  obtain ⟨_,run⟩ := Seed.Integral.discrete hs (optimizationWithoutLabel_aux_empty_code mode hm h)
  exact ⟨_,seed.comp run⟩

private theorem optimizationWithoutLabel_aux_assemble (mode : Bool)
    (hm : ∀ i, (u i).m.isRight = mode) (es : E.src = fun i ↦ src₀ (u i))
    (hs : ∀ i, E.oracle i = silent) (hn : Time E.N (fun i ↦ sz (u i))) :
    ∃ y, Act E y ∧ ∀ i, accept₀ (u i) (y i) := by
  obtain ⟨solve,ok,prog⟩ := lpProgram.{1}
    OAI.Optimization.LinearProgramming.strongly_polynomial_optimization
  have arg : SP E (fun i ↦ rd (u i)) := by
    have h : SP E (fun i ↦ src₀ (u i)) := by rw [← es]; exact Run.arg E
    have b : SP E (fun _ ↦ .bit mode) := by cases mode; exact Run.no E; exact Run.yes E
    exact (b.both h).congr fun i ↦ by unfold optimizationWithoutLabel_aux_read; rw [hm]
  obtain ⟨y,hy,ha⟩ := optimizationWithoutLabel_aux_program ok prog arg hn
  let z (i : Ω) :=
    if (u i).e = 0 ∧ (u i).k = 0 then
      (if emptyTest (u i).m (u i).B then emptyOut (u i).m.isRight else noResult)
    else y i
  refine ⟨z,?_,fun i ↦ ?_⟩
  · have h : Act E (fun i ↦ src₀ (u i)) := Act.arg E es
    apply h.fst.snd.snd.fst.fst.len.byZero
    · let D := E.on fun i ↦ (u i).e = 0
      have h' : Act D (fun i ↦ src₀ (u i.1)) := Act.arg D (funext fun i ↦ congrFun es _)
      apply h'.fst.snd.snd.snd.len.byZero
      · let F := D.on fun i ↦ (u i.1).k = 0
        have eq (i : {i : {i // (u i).e = 0} // (u i.1).k = 0}) :
            z i.1.1 = (if emptyTest (u i.1.1).m (u i.1.1).B then
              emptyOut (u i.1.1).m.isRight else noResult) :=
          ite_eq_left ⟨i.1.2,i.2⟩
        simp only [eq]
        exact optimizationWithoutLabel_aux_empty_act (E := F) (u := fun i ↦ u i.1.1)
          mode (fun i ↦ hm _) (funext fun i ↦ congrFun es _) (fun i ↦ hs _)
      · let F := D.on fun i ↦ ¬ (u i.1).k = 0
        have ef : F.src = fun i ↦ src₀ (u i.1.1) := funext fun i ↦ congrFun es _
        have hf : Act F (fun i ↦ src₀ (u i.1.1)) := Act.arg F ef
        let first := fun i : {i : {i // (u i).e = 0} // ¬ (u i.1).k = 0} ↦
          (⟨0,Nat.pos_of_ne_zero i.2⟩ : Fin (u i.1.1).k)
        have zero : Act F (fun _ ↦ .idx 0) := (hf.fst.fst.pair hf.fst.fst).reg .sub .sub
          (fun _ ↦ by simp [WithLiterals.Prim.eval]) (fun _ ↦ by simp [Prim.eval])
        have row : Act F (fun i ↦ (u i.1.1).P.tableInput (u i.1.1).g (first i)) :=
          (hf.fst.snd.snd.snd.pair zero).reg .get .get
            (fun i ↦ by simp [WithLiterals.Prim.eval,first]; exact Nat.pos_of_ne_zero i.2)
            (fun i ↦ by simp [Prim.eval,first]; exact Nat.pos_of_ne_zero i.2)
        exact Act.begin (E := F) (fun i ↦ hs _) (ef.symm ▸ hf) row.snd.snd
          (fun i ↦ ((u i.1.1).P.table (first i)).nonempty)
          ((hy.pull ((D.on_lift _).trans (E.on_lift _))).congr fun i ↦
            (ite_eq_right (fun h ↦ i.2 h.2)).symm)
    · let D := E.on fun i ↦ ¬ (u i).e = 0
      have ed : D.src = fun i ↦ src₀ (u i.1) := funext fun i ↦ congrFun es _
      have hd : Act D (fun i ↦ src₀ (u i.1)) := Act.arg D ed
      exact Act.begin (E := D) (fun i ↦ hs _) (ed.symm ▸ hd) hd.fst.snd.snd.fst.snd.snd
        (fun i ↦ Nat.pos_of_ne_zero i.2)
        ((hy.pull (E.on_lift _)).congr fun i ↦ (ite_eq_right (fun h ↦ i.2 h.1)).symm)
  · unfold z
    split
    next e => exact optimizationWithoutLabel_aux_empty_ok _ e.1 e.2
    exact ha i

private theorem optimizationWithoutLabel_aux_run (mode : Bool) :
    ∃ (q : ICode) (d f : ℕ), ∀ i : Data₀, i.m.isRight = mode →
      Runs q d f (sz i) (src₀ i) (accept₀ i) := by
  let S := {i : Data₀ // i.m.isRight = mode}
  let size : S → ℕ := fun i ↦ sz i.1
  let src : S → Value := fun i ↦ src₀ i.1
  have words : Time size (fun i ↦ (src i).words) := optimizationWithoutLabel_aux_words.pull Subtype.val
  let D := make size src words
  obtain ⟨y,hy,ha⟩ := optimizationWithoutLabel_aux_assemble (E := D) (u := fun i : S ↦ i.1)
    mode (fun i ↦ i.2) rfl (fun _ ↦ rfl) Small.base
  obtain ⟨q,d,f,h⟩ := Act.finish (accept := fun i : S ↦ accept₀ i.1) hy ha
  exact ⟨q,d,f,fun i hi ↦ h ⟨i,hi⟩⟩

private theorem optimizationWithoutLabel_aux_budget {q : ICode} {d f D F s m : ℕ}
    {x : Value} {accept : Value → Prop} (hd : d ≤ D) (hf : f ≤ F)
    (h : Runs q d f (s+m) x accept) :
    Runs q D F s x accept (max ((m+1)^D) ((m+1)^F)) := by
  obtain ⟨t,y,he,hc,ht,hb,hy⟩ := h
  refine ⟨t,y,he,hc,?_,?_,hy⟩
  · rw [one_mul] at ht
    exact (ht.trans (Nat.pow_le_pow_right (by omega) hd)).trans
      ((intervalsFromDual_aux_scale m s 0 D).trans (Nat.mul_le_mul_right _ (le_max_left _ _)))
  · rw [one_mul] at hb
    exact (hb.trans (Nat.pow_le_pow_right (by omega) hf)).trans
      ((intervalsFromDual_aux_scale m s x.width F).trans (Nat.mul_le_mul_right _ (le_max_right _ _)))

end OrdinaryOptimization

open OrdinaryOptimization in
/-- Lemma 4.6 (Optimization without a label constraint). For flows and potentials,
return an integral optimum, its cost and the optimal balance or trace multipliers.
Any minimizing labels at the selected traces work. The flow problem has no vertex bounds.
Both programs use degrees computable from the order and a common coefficient for each G. -/
theorem optimizationWithoutLabel :
    ∃ (flow potential : ICode) (time bits : ℕ → ℕ), Computable time ∧ Computable bits ∧
    ∀ (G : Type) [AddCommGroup G] [Fintype G], ∃ C : ℕ,
      let d := time (Fintype.card G)
      let f := bits (Fintype.card G)
      ∀ {n e k : ℕ} (g : Fin (Fintype.card G) ≃ G) (P : TableGraph G n e k)
        (J : Fin k → Bounds (Fin 3)), P.Valid →
        (∀ b, Runs flow d f P.dimensions (flowInput g P J b)
          (OrdinaryReply g P (.inl b) ⟨fun _ ↦ none, fun _ ↦ none⟩ J) C) ∧
        (P.D.Connected → ∀ a B, Runs potential d f P.dimensions (potentialInput g P J a B)
          (OrdinaryReply g P (.inr a) B J) C) := by
  obtain ⟨flow,d,f,hf⟩ := optimizationWithoutLabel_aux_run false
  obtain ⟨potential,d',f',hp⟩ := optimizationWithoutLabel_aux_run true
  let D := max d d'
  let F := max f f'
  refine ⟨flow,potential,fun _ ↦ D,fun _ ↦ F,Computable.const _,Computable.const _,?_⟩
  intro G _ _
  let m := Fintype.card G
  refine ⟨max ((m+1)^D) ((m+1)^F),?_⟩
  dsimp only
  intro n e k g P J h
  constructor
  · intro b
    exact optimizationWithoutLabel_aux_budget (le_max_left d d') (le_max_left f f')
      (hf ⟨G,n,e,k,g,P,.inl b,⟨fun _ ↦ none,fun _ ↦ none⟩,J,⟨h,trivial⟩⟩ rfl)
  · intro hc a B
    exact optimizationWithoutLabel_aux_budget (le_max_right d d') (le_max_right f f')
      (hp ⟨G,n,e,k,g,P,.inr a,B,J,⟨h,hc⟩⟩ rfl)

end GroupOptimization.GroupConstrainedIP
