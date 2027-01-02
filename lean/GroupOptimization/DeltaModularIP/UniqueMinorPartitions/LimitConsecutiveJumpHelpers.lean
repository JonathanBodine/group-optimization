import GroupOptimization.DeltaModularIP.Shared.Cross.Pattern
import GroupOptimization.DeltaModularIP.UniqueMinorPartitions.Definitions

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Function Matrix Module
open scoped Classical
open UniqueMinor

namespace UniqueMinor

variable {p : ℕ}

/-! ### Lemma D.42, Step 3. Recurrent configurations and their limits

Use a copy of ℤ for the sites of each cluster and another for its ties. In path
coordinates these are 2i and 2j + 1. The origin and increasing direction here refer
to the original path. The indexing supplied by alignment in Step 4(e) is separate.
-/

/-- Lemma D.42 (Limits). A site or tie role after identifying coincident offsets.
The first coordinate names its cluster and the second its index within that cluster. -/
abbrev ReadingRole (p : ℕ) := Fin p × ℤ

/-- Lemma D.42 (Limits). A list of t configurations in one path. In configuration i
the origin of cluster P is at site origin i P. Only roles in the current ball use
the site and tie maps. The application chooses a finite set of b labels. -/
structure ReadingList (p s r k b t : ℕ) where
  n : ℕ
  N : ℕ
  path : PathData n (Fin s) (Fin r)
  strands : Strands (readingArray path) (Fin k) N
  origin : Fin t → Fin p → ℤ
  site : Fin t → ReadingRole p → Fin n
  tie : Fin t → ReadingRole p → Fin (n - 1)
  label : Fin t → Fin b

/-- Lemma D.42 (Limits). A compatible family of colors. The q centers of the common
configuration are given in path coordinates. M records both readings within one
configuration. A stores the cross entries Ā⁰, Ā¹ via their jump, and the borders.
In lt and side the first role occurs earlier (.lt), in the same configuration (.eq)
or later (.gt) than the second role. A sample witnesses each radius and length. -/
structure ReadingLimit (p : ℕ) where
  s : ℕ
  r : ℕ
  k : ℕ
  b : ℕ
  q : ℕ
  center : Fin q → Fin p × ℤ
  label : Fin b
  A : Data (ReadingRole p) (ReadingRole p) (Fin s) (Fin r)
  M : Bool → Matrix (ReadingRole p) (ReadingRole p) (ZMod 2)
  strand : ReadingRole p → Fin k
  lt : Ordering → ReadingRole p → Bool → ReadingRole p → Bool → Prop
  side : Ordering → ReadingRole p → Bool → ReadingRole p → Option Bool
  sample : ∀ (_R t : ℕ), ReadingList p s r k b t

namespace ReadingLimit

variable (D : ReadingLimit p)

/-- Lemma D.42 (Limits). The offsets of size at most R about the listed centers.
Different descriptions of the same position give just one element of the ball. -/
def ball (R : ℕ) : Set (Fin p × ℤ) :=
  {z | ∃ m, (D.center m).1 = z.1 ∧ |z.2 - (D.center m).2| ≤ (R : ℤ)}

/-- Lemma D.42 (Limits). The even positions of the ball, written as site roles. -/
def sites (R : ℕ) : Set (ReadingRole p) :=
  {x | (x.1, 2 * x.2) ∈ D.ball R}

/-- Lemma D.42 (Limits). The odd positions of the ball, written as tie roles. -/
def ties (R : ℕ) : Set (ReadingRole p) :=
  {y | (y.1, 2 * y.2 + 1) ∈ D.ball R}

/-- Lemma D.42 (Limits). The balls avoid both end strips and are at distance at
least two from one another. Within each ball translation preserves distances in
a cluster and different clusters are beyond the cutoff 2R + 2. For the finitely
many centers, exact translations can be read at a sufficiently large radius and
then restricted to R. -/
def Separated (R t : ℕ) : Prop :=
  let W := D.sample R t
  let pos := fun i (z : Fin p × ℤ) ↦ 2 * W.origin i z.1 + z.2
  ∀ i, ∀ z ∈ D.ball R,
    (R : ℤ) ≤ pos i z ∧ pos i z + R ≤ 2 * ((W.n : ℤ) - 1) ∧
    (∀ j, i ≠ j → ∀ z' ∈ D.ball R, 2 ≤ |pos i z - pos j z'|) ∧
    ∀ z' ∈ D.ball R, z.1 ≠ z'.1 → 2 * (R : ℤ) + 2 < |pos i z - pos i z'|

/-- Lemma D.42 (Limits). Read off the single and ordered-pair colors on a list.
The contact code is absent for a constant column, true before the contact and
false after it. Both readings have the same cross entry by separation. -/
def Homogeneous (R t : ℕ) : Prop :=
  let W := D.sample R t
  let L := W.strands
  ∀ i, W.label i = D.label ∧
    (∀ y ∈ D.ties R, ((W.tie i y).val : ℤ) = W.origin i y.1 + y.2 ∧
      W.path.YOut.col (W.tie i y) = D.A.YOut.col y) ∧
    ∀ x ∈ D.sites R, ((W.site i x).val : ℤ) = W.origin i x.1 + x.2 ∧
      W.path.YIn.row (W.site i x) = D.A.YIn.row x ∧
      ∀ a : Bool, let u := (W.site i x, a)
        L.strand u = D.strand x ∧
        ∀ j, (∀ x' ∈ D.sites R, D.strand x = D.strand x' → ∀ b,
          D.lt (compare i j) x a x' b ↔ L.pos u < L.pos (W.site j x', b)) ∧
          ∀ y ∈ D.ties R, let c := W.tie j y
            readingArray W.path u c =
              (if i < j then D.A.A₀ x y else if j < i then D.A.A₁ x y else D.M a x y) ∧
            D.side (compare i j) x a y =
              if L.Contact (D.strand x) c then some (decide (L.pos u < L.gap (D.strand x) c))
              else none

/-- Lemma D.42 (Limits). The same data restrict to homogeneous separated lists
of every length at each positive radius, with the fixed bounds of Step 1. Each
cluster contains a center. The lists themselves witness unbounded family size
with bounded usage, since no position occurs in two configurations of a list. -/
def Recurrent (h kTr : ℕ) : Prop :=
  1 ≤ h ∧ StrandBound h kTr ∧ D.k ≤ 2 * kTr ∧ Surjective (fun m ↦ (D.center m).1) ∧
  ∀ R t : ℕ, 1 ≤ R →
    let W := D.sample R t
    3 ≤ W.n ∧ AdmissiblePath h W.path ∧ ReadingStrands W.strands ∧
    D.Separated R t ∧ D.Homogeneous R t

/-- Lemma D.42 (Structure of limits). Site x and tie y are consecutive in one cluster. -/
def Own (x y : ReadingRole p) : Prop :=
  x.1 = y.1 ∧ (x.2 = y.2 ∨ x.2 = y.2 + 1)

/-- Lemma D.42, Step 4(d) (Arcs). P ◁ Q means there is an arc from Q to P.
The first alternative has its column in Q, the second its row in Q. -/
def Earlier (P Q : Fin p) : Prop :=
  P ≠ Q ∧ ∃ (i j : ℤ) (a : Bool),
    (D.A.jump (P, i) (Q, j) = 1 ∧ D.M a (P, i) (Q, j) = D.A.A₀ (P, i) (Q, j)) ∨
    (D.A.jump (Q, i) (P, j) = 1 ∧ D.M a (Q, i) (P, j) = D.A.A₁ (Q, i) (P, j))

/-- Lemma D.42, Step 4(e) (Classes). The indexing of Lemma D.41 assigns u to
sites and v to ties. Edges require a common class and index difference one. -/
def Aligned (classes : Setoid (Fin p)) (u v : Fin p → ℤ → ℤ) : Prop :=
  (∀ P, ConsecutiveIndex (u P) (v P)) ∧
  ∀ P Q i j, D.A.jump (P, i) (Q, j) = 1 ↔ classes.r P Q ∧ |u P i - v Q j| = 1

/-- Lemma D.42, Step 4(f) (First readings). Use the order of the bit-zero
readings in two successive configurations to orient the strand of x. -/
def forward (x : ReadingRole p) : Bool := decide (D.lt .lt x false x false)

/-- Lemma D.42, Step 4(f) (First readings). Compare two readings along the
direction of progression. Reversing the arguments also reverses their time order. -/
def Before (d : Bool) (o : Ordering) (x : ReadingRole p) (a : Bool)
    (x' : ReadingRole p) (b : Bool) : Prop :=
  if d then D.lt o x a x' b else D.lt o.swap x' b x a

/-- Lemma D.42, Step 4(f) (First readings). The bit nearer the earlier segments. -/
def first (x : ReadingRole p) : Bool := decide (D.Before (D.forward x) .eq x true x false)

/-- Lemma D.42, Step 4(f) (Bracketing). The entire preceding segment and the
entire following segment are strictly on opposite sides of the middle contact. -/
def Bracketed (x y : ReadingRole p) : Prop :=
  ∀ a, D.side .lt x a y = some (D.forward x) ∧ D.side .gt x a y = some (!D.forward x)

/-- Lemma D.42, Step 4(g) (Gaps). The segment of x precedes that of x' in the
direction of progression of x. Check adjacency on the full strand in every
configuration containing both roles, including rows outside the recorded ball. -/
def AdjacentSegments (x x' : ReadingRole p) : Prop :=
  D.strand x = D.strand x' ∧ (∀ a b, D.Before (D.forward x) .eq x a x' b) ∧
  ∀ R t : ℕ, 1 ≤ R → x ∈ D.sites R → x' ∈ D.sites R →
    let W := D.sample R t
    ∀ i, ∃ a b, Facing W.strands (W.site i x, a) (W.site i x', b)

/-- Lemma D.42, Step 4(g) (Gaps). The tie differs across the outer gap
between the last reading of x and the first reading of x'. -/
def ChangesAtGap (x x' y : ReadingRole p) : Prop :=
  D.M (!D.first x) x y ≠ D.M (D.first x') x' y

end ReadingLimit
end UniqueMinor

section

open Shared

variable {p h kTr : ℕ} (D : ReadingLimit p) (recD : D.Recurrent h kTr)

def limitConsecutiveJump_aux_pattern :
    Cross.Pattern (ReadingRole p) (ReadingRole p) (Fin D.s) (Fin D.r) :=
  ⟨⟨D.M false, D.M false + D.M true, D.A.YIn, D.A.YOutᵀ⟩, D.A.A₀, D.A.A₁⟩

theorem limitConsecutiveJump_aux_inner (x y : ReadingRole p) (b : Bool) :
    Timed.reading (limitConsecutiveJump_aux_pattern D).inner x y b = D.M b x y := by
  cases b
  · rfl
  change D.M false x y + (D.M false x y + D.M true x y) = _
  rw [← add_assoc,CharTwo.add_self_eq_zero,zero_add]

theorem limitConsecutiveJump_aux_outer :
    Cross.outer (limitConsecutiveJump_aux_pattern D) = asTimed D.A := by
  unfold Cross.outer limitConsecutiveJump_aux_pattern asTimed
  congr 1
  funext x y
  change D.A.A₀ x y + (D.A.A₀ x y + D.A.jump x y) = _
  rw [← add_assoc,CharTwo.add_self_eq_zero,zero_add]

theorem limitConsecutiveJump_aux_hits (x y : ReadingRole p) :
    Cross.hits (limitConsecutiveJump_aux_pattern D) x y ↔ D.A.jump x y = 1 := by
  exact (show ∀ a b : ZMod 2, a ≠ a + b ↔ b = 1 by decide) _ _

include recD

theorem limitConsecutiveJump_aux_radius {I J : Type} [Fintype I] [Fintype J]
    (a : I → ReadingRole p) (b : J → ReadingRole p) :
    ∃ R : ℕ, 1 ≤ R ∧ (∀ i, a i ∈ D.sites R) ∧ ∀ j, b j ∈ D.ties R := by
  choose c eq using recD.2.2.2.1
  let f (i : I) := |2*(a i).2 - (D.center (c (a i).1)).2|.toNat
  let g (j : J) := |2*(b j).2 + 1 - (D.center (c (b j).1)).2|.toNat
  refine ⟨Finset.univ.sup f + Finset.univ.sup g + 1,by omega,?_,?_⟩
  · intro i
    refine ⟨c (a i).1,eq _,?_⟩
    have := Finset.le_sup (f := f) (Finset.mem_univ i)
    dsimp only [f] at this ⊢
    omega
  intro j
  refine ⟨c (b j).1,eq _,?_⟩
  have := Finset.le_sup (f := g) (Finset.mem_univ j)
  dsimp only [g] at this ⊢
  omega

/-- An arbitrary timed selection of roles within each copy has the prescribed
diagonal readings and the two cross blocks. -/
theorem limitConsecutiveJump_aux_consistent :
    Cross.consistent (limitConsecutiveJump_aux_pattern D) := by
  intro I J _ _ a b x y t
  obtain ⟨R,pos,sites,ties⟩ := limitConsecutiveJump_aux_radius D recD a b
  let W := D.sample R t
  obtain ⟨_,path,_,_,hom⟩ := recD.2.2.2.2 R t pos
  let rows := fun z : Fin t × I ↦ W.site z.1 (a z.2)
  let cols := fun z : Fin t × J ↦ W.tie z.1 (b z.2)
  have eq : Timed.table (asTimed W.path) rows cols (x ∘ Prod.snd) (y ∘ Prod.snd) =
      Border.tile (Cross.sample (limitConsecutiveJump_aux_pattern D) a b x y) t := by
    apply (Border.Chart.mk.injEq _ _ _ _ _ _).mpr
    refine ⟨?_,?_,?_⟩
    · funext ⟨u,i⟩ ⟨v,j⟩
      let bit := decide (y j ≤ x i)
      have e := (((((hom u).2.2 _ (sites i)).2.2 bit).2 v).2 _ (ties j)).1
      change readingArray W.path (W.site u (a i),bit) (W.tie v (b j)) =
        if u < v then D.A.A₀ (a i) (b j) else if v < u then D.A.A₁ (a i) (b j)
        else Timed.reading (limitConsecutiveJump_aux_pattern D).inner (a i) (b j) bit
      rw [limitConsecutiveJump_aux_inner]
      exact e
    · funext ⟨u,i⟩
      exact ((hom u).2.2 _ (sites i)).2.1
    · funext ⟨v,j⟩
      exact ((hom v).2.1 _ (ties j)).2
  refine ⟨t,le_rfl,?_⟩
  rw [← eq]
  exact admissibleTimed W.path path.1.2.2 _ _ _ _

theorem limitConsecutiveJump_aux_spatial (x y : ReadingRole p) :
    Cross.spatial (limitConsecutiveJump_aux_pattern D) x y ↔ ReadingLimit.Own x y := by
  obtain ⟨R,pos,s,t⟩ := limitConsecutiveJump_aux_radius D recD (fun _ : Unit ↦ x) (fun _ : Unit ↦ y)
  let W := D.sample R 1
  obtain ⟨_,path,_,sep,hom⟩ := recD.2.2.2.2 R 1 pos
  have hx := (hom 0).2.2 x (s ())
  have hy := (hom 0).2.1 y (t ())
  have read (b : Bool) : readingArray W.path (W.site 0 x,b) (W.tie 0 y) = D.M b x y := by
    simpa only [lt_self_iff_false,ite_false] using ((((hx.2.2 b).2 0).2 y (t ())).1)
  have diag : (limitConsecutiveJump_aux_pattern D).inner.jump x y =
      W.path.jump (W.site 0 x) (W.tie 0 y) := by
    change D.M false x y + D.M true x y = _
    rw [← read,← read]
    simp [readingArray,Data.A₁,← add_assoc,CharTwo.add_self_eq_zero]
  have site : ((W.site 0 x).val : ℤ) = W.origin 0 x.1 + x.2 := hx.1
  have tie : ((W.tie 0 y).val : ℤ) = W.origin 0 y.1 + y.2 := hy.1
  have dist := (sep 0 (x.1,2*x.2) (s ())).2.2.2 (y.1,2*y.2+1) (t ())
  change x.1 ≠ y.1 → 2 * (R : ℤ) + 2 <
    |2*W.origin 0 x.1 + 2*x.2 - (2*W.origin 0 y.1 + (2*y.2+1))| at dist
  have jump : W.path.jump = Ψ W.n := path.2
  rw [Cross.spatial,diag,jump]
  simp only [Ψ,Matrix.of_apply,ite_eq_left_iff,zero_ne_one,imp_false,not_not, ReadingLimit.Own]
  by_cases eq : x.1 = y.1
  · rw [eq] at site
    omega
  have := dist eq
  rw [abs_eq_max_neg] at this
  omega

theorem limitConsecutiveJump_aux_line (P : Fin p) :
    Cross.line (limitConsecutiveJump_aux_pattern D).inner (Prod.mk P) (Prod.mk P) := by
  intro i j
  exact (limitConsecutiveJump_aux_spatial D recD (P,i) (P,j)).trans
    (and_iff_right rfl)

theorem limitConsecutiveJump_aux_order :
    Cross.ordered (limitConsecutiveJump_aux_pattern D) :=
  Cross.order _ (limitConsecutiveJump_aux_consistent D recD)

end
end GroupOptimization.DeltaModularIP
end
