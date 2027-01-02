import GroupOptimization.DeltaModularIP.Shared.Binary.Width
import GroupOptimization.DeltaModularIP.Shared.Trace.Foundations
import GroupOptimization.DeltaModularIP.Shared.IntegerProgramming.Packing

/-! # Unit squares and binary cuts in the square grid -/

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Binary

abbrev Vertex (n : ℕ) := Fin (n + 1) × Fin (n + 1)

abbrev Edge (n : ℕ) := (Fin n × Fin (n + 1)) ⊕ (Fin (n + 1) × Fin n)

variable {n : ℕ}

/-- The four edges of the unit square at (i,j). -/
def sides (i j : Fin n) : Set (Edge n) :=
  {Sum.inl (i,j.castSucc), Sum.inl (i,j.succ), Sum.inr (i.castSucc,j), Sum.inr (i.succ,j)}

def Mixed (S : Set (Edge n)) (i j : Fin n) : Prop :=
  (∃ e ∈ sides i j, e ∈ S) ∧ (∃ e ∈ sides i j, e ∉ S)

def rows (S : Set (Edge n)) : Set (Fin n) := {i | ∃ j, Mixed S i j}

def cols (S : Set (Edge n)) : Set (Fin n) := {j | ∃ i, Mixed S i j}

def difference (n : ℕ) : (Vertex n → ZMod 2) →ₗ[ZMod 2] (Edge n → ZMod 2) where
  toFun x := Sum.elim
    (fun e ↦ x (e.1.castSucc,e.2) - x (e.1.succ,e.2))
    (fun e ↦ x (e.1,e.2.castSucc) - x (e.1,e.2.succ))
  map_add' _ _ := by funext e; cases e <;> simp <;> abel
  map_smul' _ _ := by funext e; cases e <;> simp [mul_sub]

def gradient (n : ℕ) := LinearMap.range (difference n)

end GroupOptimization.DeltaModularIP.Shared.Grid

/-! # Common color on lines without mixed squares

On a row of unmixed squares, the first family of edges has constant
color by induction along the row. The second family is constant along
an unmixed column. Any such row and column agree at their intersection.
-/

set_option autoImplicit false

namespace GroupOptimization.DeltaModularIP.Shared.Grid

variable {n : ℕ} {S : Set (Edge n)} {i j : Fin n}

private theorem same_square {e f : Edge n} (h : ¬ Mixed S i j)
    (he : e ∈ sides i j) (hf : f ∈ sides i j) : e ∈ S ↔ f ∈ S := by
  constructor
  · intro hS
    by_contra hn
    exact h ⟨⟨e, he, hS⟩, f, hf, hn⟩
  · intro hS
    by_contra hn
    exact h ⟨⟨f, hf, hS⟩, e, he, hn⟩

theorem row_color (hi : i ∉ rows S) (b : Fin (n+1)) :
    Sum.inl (i, b) ∈ S ↔ Sum.inl (i, 0) ∈ S := by
  induction b using Fin.induction with
  | zero => rfl
  | succ j ih =>
    exact (same_square (i := i) (j := j) (fun h => hi ⟨j, h⟩)
      (by simp [sides]) (by simp [sides])).trans ih

theorem col_color (hj : j ∉ cols S) (a : Fin (n+1)) :
    Sum.inr (a, j) ∈ S ↔ Sum.inr (0, j) ∈ S := by
  induction a using Fin.induction with
  | zero => rfl
  | succ i ih =>
    exact (same_square (i := i) (j := j) (fun h => hj ⟨i, h⟩)
      (by simp [sides]) (by simp [sides])).trans ih

theorem common_color (hi : i ∉ rows S) (hj : j ∉ cols S) :
    Sum.inl (i, 0) ∈ S ↔ Sum.inr (0, j) ∈ S := by
  rw [← row_color hi j.castSucc, ← col_color hj i.castSucc]
  exact same_square (i := i) (j := j) (fun h => hi ⟨j, h⟩)
    (by simp [sides]) (by simp [sides])

end GroupOptimization.DeltaModularIP.Shared.Grid

/-! # Counting the edges of the opposite color

The two edge families can be counted separately. An edge in the first
family with the opposite color needs a mixed row, and one in the second
needs a mixed column. Each such line contributes at most n+1 edges.
-/

set_option autoImplicit false

namespace GroupOptimization.DeltaModularIP.Shared.Grid

variable {n : ℕ} {S : Set (Edge n)}

private theorem off_line (A : Set (Fin n)) (h : Nat.card A < n) : ∃ i, i ∉ A := by
  by_contra! hn
  rw [Set.eq_univ_of_forall hn] at h
  simp at h

private theorem opposite_card (T : Set (Edge n)) (hi : ∀ i j, Sum.inl (i, j) ∈ T → i ∈ rows S)
    (hj : ∀ i j, Sum.inr (i, j) ∈ T → j ∈ cols S) :
    Nat.card T ≤ (Nat.card (rows S) + Nat.card (cols S)) * (n+1) := by
  let f : (↥(rows S) × Fin (n+1)) ⊕ (Fin (n+1) × ↥(cols S)) → Edge n :=
    Sum.map (fun e => (e.1.val, e.2)) (fun e => (e.1, e.2.val))
  have hs : T ⊆ Set.range f := by
    rintro (⟨i,j⟩ | ⟨i,j⟩) he
    · exact ⟨.inl (⟨i, hi i j he⟩, j), rfl⟩
    · exact ⟨.inr (i, ⟨j, hj i j he⟩), rfl⟩
  refine (Nat.card_mono (Set.finite_range f) hs).trans ?_
  have h := Nat.card_le_card_of_surjective (Set.rangeFactorization f)
    Set.rangeFactorization_surjective
  rw [Nat.card_sum, Nat.card_prod, Nat.card_prod, Nat.card_fin, mul_comm (n+1), ← add_mul] at h
  exact h

theorem card_edges (n : ℕ) : Nat.card (Edge n) = 2 * (n * (n+1)) := by
  rw [Nat.card_sum,Nat.card_prod,Nat.card_prod,Nat.card_fin,Nat.card_fin]
  ring

/-- Each edge in the minority color needs a mixed line in the relevant
direction, unless that color already contains both kinds of pure lines.
Counting the color outside the pure lines suffices in either case. -/
theorem small_side (S : Set (Edge n)) (k : ℕ) (hr : Nat.card (rows S) ≤ k)
    (hc : Nat.card (cols S) ≤ k) :
    min (Nat.card S) (Nat.card ↥(Sᶜ : Set (Edge n))) ≤ (2 * k) * (n+1) := by
  classical
  by_cases hn : n ≤ k
  · have h := Set.ncard_add_ncard_compl S
    rw [← Nat.card_coe_set_eq,← Nat.card_coe_set_eq,card_edges] at h
    rw [mul_assoc]
    have := Nat.mul_le_mul_right (n+1) hn
    omega
  obtain ⟨i, hi⟩ := off_line (rows S) (by omega)
  obtain ⟨j, hj⟩ := off_line (cols S) (by omega)
  have hrow (u : Fin n) (v : Fin (n+1)) (hu : u ∉ rows S) :
      Sum.inl (u, v) ∈ S ↔ Sum.inl (i, 0) ∈ S :=
    (row_color hu v).trans ((common_color hu hj).trans (common_color hi hj).symm)
  have hcol (u : Fin (n+1)) (v : Fin n) (hv : v ∉ cols S) :
      Sum.inr (u, v) ∈ S ↔ Sum.inl (i, 0) ∈ S :=
    (col_color hv u).trans (common_color hi hv).symm
  refine le_trans ?_ (Nat.mul_le_mul_right (n+1)
    (show Nat.card (rows S) + Nat.card (cols S) ≤ 2*k by omega))
  by_cases h : Sum.inl (i, 0) ∈ S
  · exact (min_le_right _ _).trans (opposite_card Sᶜ
      (fun u v he => by_contra fun hu => he ((hrow u v hu).mpr h))
      (fun u v he => by_contra fun hv => he ((hcol u v hv).mpr h)))
  · exact (min_le_left _ _).trans (opposite_card S
      (fun u v he => by_contra fun hu => h ((hrow u v hu).mp he))
      (fun u v he => by_contra fun hv => h ((hcol u v hv).mp he)))

/-- If each axis has few mixed lines, a half-sized color class cannot exist. -/
theorem bisection :
    open Binary in
    ∀ (n k : ℕ) (S : Set (Edge n)), Nat.card S = n * (n+1) →
      Nat.card (rows S) ≤ k → Nat.card (cols S) ≤ k → n ≤ 2 * k := by
  intro n k S hs hr hc
  have h := Set.ncard_add_ncard_compl S
  rw [← Nat.card_coe_set_eq,← Nat.card_coe_set_eq,card_edges] at h
  have he := small_side S k hr hc
  exact Nat.le_of_mul_le_mul_right (by omega : n * (n+1) ≤ 2*k*(n+1)) (Nat.succ_pos n)

end GroupOptimization.DeltaModularIP.Shared.Grid

/-! # Quantitative grid exclusion and the large-width step

The parameter n counts unit squares along one side. The N-grid
uses N = n + 1 vertices in that direction.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Binary Cap Saturation Triangular

/-- Grid exclusion, separately quantified at all caps. -/
def ExcludedBound : Prop :=
  ∀ D : ℕ, 1 ≤ D → ∀ n : ℕ, 3 ≤ n → ∃ w : ℕ,
    ∀ {ι : Type} [Fintype ι] (L : Submodule ℚ (ι → ℚ)),
      rho L ≤ D → ¬ HasMinor (modTwo L) (gradient n) → branchWidth (modTwo L) ≤ w

/-- The same finite rational space works in the two polarities. -/
def LargeGrids : Prop :=
  ¬ BoundedDistance →
    ∃ (D : ℕ) (g : ℕ → ℕ), 2 ≤ D ∧ Monotone g ∧ (∀ t, 0 < g t) ∧
    ∀ k n : ℕ, 3 ≤ n → ∃ (ι : Type) (_ : Fintype ι) (L : Submodule ℚ (ι → ℚ)),
      rho L ≤ D ∧
      ∀ U ∈ ({modTwo L, dual (modTwo L)} : Set (Submodule (ZMod 2) (ι → ZMod 2))),
        k ≤ regularDistance U ∧ tau U ≤ Nat.log 2 D ∧ Minimum.Controlled U g ∧
          k ≤ branchWidth U ∧ HasMinor U (gradient n)

end GroupOptimization.DeltaModularIP.Shared.Grid

/-! # Preserving excluded minors under bounded changes -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Replication

def repeated {K E : Type} [Field K] (U : Submodule K (E → K)) (r : ℕ) :
    Submodule K (Fin r × E → K) :=
  ⨅ i : Fin r, U.comap (read K (Prod.mk i))

end GroupOptimization.DeltaModularIP.Shared.Grid

end

/-! # Binary cut profiles for preserving linkage and a fixed minor exclusion -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

variable {K X Y Z I : Type} [Field K]

def localized (A : Trace.Side K X Z) (P : Set X) : Submodule K (Z → K) :=
  (A.space ⊓ LinearMap.ker (restrictCoords K Pᶜ)).map A.trace

def interaction (A : Trace.Side K X Z) (B : Trace.Side K Y Z) (P : Set X) (Q : Set Y) :=
  finrank K ↥(localized A P ⊓ localized B Q)

def pinRead (U : Submodule K (X → K)) (P : Set X) (f : I → X) :=
  Replication.copies (U ⊓ LinearMap.ker (restrictCoords K P)) f

def outputs (A : Trace.Side K X Z) (P : Set X) (f : I → X) :
    Set ((I → K) × (Z → K)) :=
  {w | ∃ x ∈ A.space, (∀ i ∈ P, x i = 0) ∧ x ∘ f = w.1 ∧ A.trace x = w.2}

def minorData (I : Type) (A : Trace.Side K X Z) (H : Set I) :
    Set (Set ((H → K) × (Z → K))) :=
  {W | ∃ (P : Set X) (f : H → X), Injective f ∧ (∀ i, f i ∉ P) ∧ outputs A P f = W}

def cutData [Fintype Z] (A : Trace.Side K X Z) :
    Set (Set (Z → K) × Set (Z → K) × Fin (Nat.card Z + 1)) :=
  {d | ∃ P : Set X, ↑(localized A P) = d.1 ∧ ↑(localized A Pᶜ) = d.2.1 ∧
    cutOrder A.privateSpace P = d.2.2.val}

end GroupOptimization.DeltaModularIP.Shared.Grid

end

/-! # Disjoint square subgrids along the diagonal -/

namespace GroupOptimization.DeltaModularIP.Shared.Grid.Packing

open Function

variable {n r : ℕ}

private theorem limit (i : Fin r) (x : Fin (n+1)) :
    i.val * (n+1) + x.val < r * (n+1) := by
  have le := Nat.mul_le_mul_right (n+1) (show i.val+1 ≤ r from i.isLt)
  rw [Nat.succ_mul] at le
  omega

def point (i : Fin r) (x : Fin (n+1)) : Fin (r*(n+1)-1+1) :=
  ⟨i.val * (n+1) + x.val,by have := limit i x; omega⟩

def segment (i : Fin r) (x : Fin n) : Fin (r*(n+1)-1) :=
  ⟨i.val * (n+1) + x.val,by
    have := limit i x.succ
    rw [Fin.val_succ] at this
    omega⟩

private theorem ordered {i j : Fin r} (lt : i < j) (x y : Fin (n+1)) :
    point i x < point j y := by
  have le := Nat.mul_le_mul_right (n+1) (show i.val+1 ≤ j.val from lt)
  rw [Nat.succ_mul] at le
  change i.val * (n+1) + x.val < j.val * (n+1) + y.val
  omega

theorem point_eq {i j : Fin r} {x y : Fin (n+1)} (eq : point i x = point j y) :
    i = j ∧ x = y := by
  rcases lt_trichotomy i j with lt|rfl|gt
  · exact ((ordered lt x y).ne eq).elim
  · exact ⟨rfl,Fin.ext (Nat.add_left_cancel (congrArg Fin.val eq))⟩
  exact ((ordered gt y x).ne eq.symm).elim

theorem segment_eq {i j : Fin r} {x y : Fin n} (eq : segment i x = segment j y) :
    x = y :=
  Fin.castSucc_injective n (point_eq
    (show point i x.castSucc = point j y.castSucc from congrArg Fin.castSucc eq)).2

def vertex (x : Fin r × Vertex n) : Vertex (r*(n+1)-1) :=
  (point x.1 x.2.1,point x.1 x.2.2)

def edge (x : Fin r × Edge n) : Edge (r*(n+1)-1) :=
  Sum.elim (fun a ↦ Sum.inl (segment x.1 a.1,point x.1 a.2))
    (fun a ↦ Sum.inr (point x.1 a.1,segment x.1 a.2)) x.2

theorem vertex_inj : Injective (vertex (r := r) (n := n)) := by
  rintro ⟨i,x,y⟩ ⟨j,a,b⟩ eq
  obtain ⟨fst,snd⟩ := Prod.mk.inj eq
  exact Prod.ext (point_eq fst).1 (Prod.ext (point_eq fst).2 (point_eq snd).2)

theorem edge_inj : Injective (edge (r := r) (n := n)) := by
  rintro ⟨i,⟨x,y⟩|⟨x,y⟩⟩ ⟨j,⟨a,b⟩|⟨a,b⟩⟩ eq
  · obtain ⟨fst,snd⟩ := Prod.mk.inj (Sum.inl.inj eq)
    exact Prod.ext (point_eq snd).1
      (congrArg Sum.inl (Prod.ext (segment_eq fst) (point_eq snd).2))
  · cases eq
  · cases eq
  obtain ⟨fst,snd⟩ := Prod.mk.inj (Sum.inr.inj eq)
  exact Prod.ext (point_eq fst).1
    (congrArg Sum.inr (Prod.ext (point_eq fst).2 (segment_eq snd)))

theorem read_edge (p : Vertex (r*(n+1)-1) → ZMod 2) (i : Fin r) (e : Edge n) :
    difference _ p (edge (i,e)) =
      difference n (fun v ↦ p (vertex (i,v))) e := by
  cases e <;> rfl

end GroupOptimization.DeltaModularIP.Shared.Grid.Packing

/-! # Independent copies of the gradient space

Restriction of a potential gives a gradient on each block. Conversely,
vertex-disjointness permits extending independently chosen potentials
to one potential on the large grid.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Replication Packing

theorem packing :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    ∀ n r : ℕ, 1 ≤ r → ∃ f : Fin r × Edge n → Edge (r*(n+1)-1),
      Injective f ∧ copies (gradient (r*(n+1)-1)) f = repeated (gradient n) r := by
  intro n r _
  refine ⟨edge,edge_inj,?_⟩
  ext z
  rw [repeated,Submodule.mem_iInf]
  constructor
  · rintro ⟨_,⟨p,rfl⟩,rfl⟩
    intro i
    exact ⟨fun v ↦ p (vertex (i,v)),funext fun e ↦ (read_edge p i e).symm⟩
  intro hz
  have localGrad (i : Fin r) : ∃ p : Vertex n → ZMod 2,
      difference n p = fun e ↦ z (i,e) := hz i
  choose p hp using localGrad
  let q : Fin r × Vertex n → ZMod 2 := fun x ↦ p x.1 x.2
  let P := Function.extend vertex q 0
  have agree (i : Fin r) : (fun v ↦ P (vertex (i,v))) = p i :=
    funext fun v ↦ vertex_inj.extend_apply q 0 (i,v)
  refine ⟨difference _ P,⟨P,rfl⟩,?_⟩
  funext x
  obtain ⟨i,e⟩ := x
  change difference _ P (edge (i,e)) = z (i,e)
  rw [read_edge,agree,hp]

end GroupOptimization.DeltaModularIP.Shared.Grid

/-! # Terminal sets and branch-width in a represented space -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

variable {K E : Type} [Field K]

def FullyLinked (U : Submodule K (E → K)) (T : Set E) : Prop :=
  ∀ S : Set E, min (Nat.card ↥(T ∩ S)) (Nat.card ↥(T \ S)) ≤ cutOrder U S

end GroupOptimization.DeltaModularIP.Shared.Grid

end

/-! # Critical exterior labels and the two crossing partitions -/


/-! # Replacing one shore while retaining linkage and exclusion -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

variable {K I E : Type} [Field K]

structure Fewest [Fintype E] (V : Submodule K (I → K)) (U : Submodule K (E → K))
    (T : Set E) : Prop where
  omitted : ¬ HasMinor U V
  linked : FullyLinked U T
  least : ∀ {F : Type} [Fintype F] (W : Submodule K (F → K)) (R : Set F),
    ¬ HasMinor W V → Nat.card R = Nat.card T → FullyLinked W R → Nat.card E ≤ Nat.card F

end GroupOptimization.DeltaModularIP.Shared.Grid

end

/-! # A binary grid theorem from controlled linked sets -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

def OmitBoth {E : Type} [Fintype E] (n : ℕ) (U : Submodule (ZMod 2) (E → ZMod 2)) : Prop :=
  ¬ HasMinor U (gradient n) ∧ ¬ HasMinor (dual U) (gradient n)

def LinkedBound : Prop :=
  ∀ (n : ℕ) (g : ℕ → ℕ), 4 ≤ n → Monotone g → (∀ t, 0 < g t) → ∃ b : ℕ,
    ∀ {E : Type} [Fintype E] (U : Submodule (ZMod 2) (E → ZMod 2)) (T : Set E),
      OmitBoth n U → Minimum.Controlled U g → FullyLinked U T → Nat.card T ≤ b

def BinaryGrid : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∃ w : ℕ,
    ∀ {E : Type} [Fintype E] (U : Submodule (ZMod 2) (E → ZMod 2)),
      ¬ HasMinor U (gradient n) → branchWidth U ≤ w

end GroupOptimization.DeltaModularIP.Shared.Grid

end

/-! # Finite interfaces for terminal-free shores over finite fields -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

abbrev Report (K I : Type) (q : ℕ) :=
  Set (Set (Fin q → K) × Set (Fin q → K) × Fin (Nat.card (Fin q) + 1)) ×
    ∀ H : Set I, Set (Set ((H → K) × (Fin q → K)))

def report {K X : Type} [Field K] (I : Type) {q : ℕ} (A : Trace.Side K X (Fin q)) :
    Report K I q := (cutData A, minorData I A)

theorem shortSide :
    ∀ {K I : Type} [Field K] [Fintype K] [Fintype I] (q : ℕ), ∃ b : ℕ,
      ∀ {X : Type} [Fintype X] (A : Trace.Side K X (Fin q)),
        ∃ (X' : Type) (_ : Fintype X') (A' : Trace.Side K X' (Fin q)),
          Nat.card X' ≤ b ∧ cutData A' = cutData A ∧ minorData I A' = minorData I A := by
  intro K I _ _ _ q
  let R (d : Report K I q) := ∃ (X : Type) (_ : Fintype X) (A : Trace.Side K X (Fin q)),
    report I A = d
  have cases (d : {d : Report K I q // R d}) := d.property
  choose X j A eq using cases
  have fin : (Set.range (fun d ↦ Nat.card (X d))).Finite := Set.finite_range _
  obtain ⟨b,hb⟩ := fin.bddAbove
  refine ⟨b,?_⟩
  intro Y inst B
  let d : {d : Report K I q // R d} := ⟨report I B, Y,inst,B,rfl⟩
  have same : report I (A d) = report I B := eq d
  exact ⟨X d,j d,A d,hb ⟨d,rfl⟩,congrArg Prod.fst same,congrArg Prod.snd same⟩

end GroupOptimization.DeltaModularIP.Shared.Grid

end
