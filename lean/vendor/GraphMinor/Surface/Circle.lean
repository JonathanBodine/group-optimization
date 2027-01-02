-- Trimmed from upstream commit 6b9cb9dd for this release.
module

public import GraphMinor.Surface.Defs
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Topological Circle, Circular Order, and Crossing Pairs

This file establishes the topological and combinatorial properties of the unit circle `Circle`
and of points ordered around a circle that are used in Graph Minors VI, Section 2–5:
- Open arcs on `Circle` (`Circle.openArc`) and the decomposition of `Circle \ {x, y}` for $x \ne y$
  into two disjoint open path-connected arcs (via `Circle.path` from
  `Mathlib.Analysis.SpecialFunctions.Complex.Circle`).
- Circular coordinate embeddings `CircleCoord` (with the canonical instance on `Circle` given by
  `Complex.arg : Circle → ℝ`), the betweenness relation `onOpenArc`, and the crossing relation
  `circleCrosses` ("$\{a, c\}$ crosses $\{b, d\}$", Graph Minors VI, Section 2, page 117).
- Symmetry, disjointness, non-crossing equivalence transitivity, and the four-point crossing
  lemma used in Graph Minors VI, (2.1)–(2.4).
-/

@[expose] public section

namespace GraphMinor.Surface

open Set Function Complex Real Topology

universe u

/-! ## 1. Open Arcs on `Circle` -/

/-- The open counterclockwise arc on `Circle` from $x$ to $y$, defined as the image of $(0, 1)$
under `Circle.path x y`.
Route: `Circle.path` in `Mathlib.Analysis.SpecialFunctions.Complex.Circle`. -/
noncomputable def circleOpenArc (x y : Circle) : Set Circle :=
  Circle.path x y '' Ioo 0 1

/-- For $x \ne y$ on `Circle`, the two open arcs `circleOpenArc x y` and `circleOpenArc y x` are
disjoint.
Route: `Circle.disjoint_path_image_Ioc` from Mathlib. -/
theorem disjoint_circleOpenArc {x y : Circle} (h : x ≠ y) :
    Disjoint (circleOpenArc x y) (circleOpenArc y x) := by
  refine (Circle.disjoint_path_image_Ioc h).mono ?_ ?_ <;>
    exact image_mono Ioo_subset_Ioc_self

/-- For $x \ne y$ on `Circle`, the complement of the closed arc `range (Circle.path x y)` is
the reverse open arc `circleOpenArc y x`.
Route: `Circle.compl_range_path` from Mathlib. -/
theorem compl_range_circlePath {x y : Circle} (h : x ≠ y) :
    (range (Circle.path x y))ᶜ = circleOpenArc y x :=
  Circle.compl_range_path h

/-- For $x \ne y$ on `Circle`, `circleOpenArc x y` is open in `Circle`.
Route: its complement is the compact (hence closed) set `range (Circle.path y x)`. -/
theorem isOpen_circleOpenArc {x y : Circle} (h : x ≠ y) :
    IsOpen (circleOpenArc x y) := by
  rw [← compl_range_circlePath h.symm, isOpen_compl_iff]
  exact (isCompact_range (Circle.path y x).continuous).isClosed

/-- For $x \ne y$ on `Circle`, `circleOpenArc x y` is nonempty. -/
theorem nonempty_circleOpenArc {x y : Circle} (h : x ≠ y) :
    (circleOpenArc x y).Nonempty := by
  rw [← compl_range_circlePath h.symm, nonempty_compl]
  exact (Circle.range_path_ssubset_univ y x).ne

/-- For $x \ne y$ on `Circle`, `circleOpenArc x y` is path-connected.
Route: continuous image of the convex (hence path-connected) interval `Ioo (0 : unitInterval) 1`. -/
theorem isPathConnected_circleOpenArc (x y : Circle) :
    IsPathConnected (circleOpenArc x y) := by
  have hIoo : (Ioo (0 : unitInterval) 1).Nonempty := by
    refine ⟨⟨2⁻¹, by constructor <;> linarith⟩, ?_⟩
    simp only [mem_Ioo, ← unitInterval.coe_pos, ← unitInterval.coe_lt_one]
    constructor <;> linarith
  have hconv : Convex ℝ (Subtype.val '' (Ioo (0 : unitInterval) 1)) := by
    have heq : Subtype.val '' (Ioo (0 : unitInterval) 1) = Ioo (0 : ℝ) 1 := by
      ext r
      simp only [mem_image, mem_Ioo, Subtype.exists]
      exact ⟨fun ⟨a, ⟨h0, h1⟩, ⟨ha0, ha1⟩, hr⟩ => hr ▸ ⟨ha0, ha1⟩,
        fun ⟨hr0, hr1⟩ => ⟨r, ⟨hr0.le, hr1.le⟩, ⟨hr0, hr1⟩, rfl⟩⟩
    rw [heq]
    exact convex_Ioo 0 1
  have hpc : IsPathConnected (Ioo (0 : unitInterval) 1) := by
    rw [IsInducing.subtypeVal.isPathConnected_iff]
    exact hconv.isPathConnected (hIoo.image _)
  exact hpc.image (Circle.path x y).continuous

/-- For $x \ne y$ on `Circle`, `({x, y} : Set Circle)ᶜ` is the union of `circleOpenArc x y` and
`circleOpenArc y x`.
Route: `Circle.compl_range_path` and `Circle.range_path_inter_range_path` from Mathlib. -/
theorem compl_pair_eq_union_circleOpenArc {x y : Circle} (h : x ≠ y) :
    ({x, y} : Set Circle)ᶜ = circleOpenArc x y ∪ circleOpenArc y x := by
  rw [← Circle.range_path_inter_range_path h, compl_inter,
    compl_range_circlePath h, compl_range_circlePath h.symm, union_comm]

/-! ## 2. Circular Coordinates and Crossing Pairs on a Circle -/

/-- A circular coordinate on a type $C$ is an injective map $\alpha \colon C \to \mathbb{R}$,
representing the angular order on $C \setminus \{c_0\}$ (or `Complex.arg` on `Circle`). -/
structure CircleCoord (C : Type u) where
  /-- The injective coordinate map into $\mathbb{R}$. -/
  angle : C → ℝ
  /-- Distinct points of $C$ have distinct coordinates. -/
  injective : Injective angle

/-- The canonical `CircleCoord` on `Circle` given by `Complex.arg : Circle → (-π, π]`.
Route: `Circle.injective_arg` from `Mathlib.Analysis.SpecialFunctions.Complex.Circle`. -/
noncomputable def circleStdCoord : CircleCoord Circle where
  angle z := arg (z : ℂ)
  injective := Circle.injective_arg

/-- Given a `CircleCoord` $\alpha$ on $C$, a point $x \in C$ lies on the open coordinate arc
between $a$ and $c$ if $\min(\alpha(a), \alpha(c)) < \alpha(x) < \max(\alpha(a), \alpha(c))$. -/
def onOpenArc {C : Type u} (coord : CircleCoord C) (a c x : C) : Prop :=
  min (coord.angle a) (coord.angle c) < coord.angle x ∧
    coord.angle x < max (coord.angle a) (coord.angle c)

/-- Four points $a, b, c, d \in C$ satisfy '$\{a, c\}$ *crosses* $\{b, d\}$' if $a, b, c, d$ are
all distinct and $b, d$ lie in different components of $C \setminus \{a, c\}$ (one lies in the
open arc between $a$ and $c$, and the other lies outside).
Graph Minors VI, Section 2 (page 117): "If $a, b, c, d$ are distinct points of $C$ occurring in
that order, we say that $\{a, c\}$ *crosses* $\{b, d\}$." -/
def circleCrosses {C : Type u} (coord : CircleCoord C) (a c b d : C) : Prop :=
  a ≠ c ∧ b ≠ d ∧ a ≠ b ∧ a ≠ d ∧ c ≠ b ∧ c ≠ d ∧
    (onOpenArc coord a c b ↔ ¬ onOpenArc coord a c d)

private lemma onOpenArc_iff_lt {C : Type u} (coord : CircleCoord C) {a c x : C} :
    onOpenArc coord a c x ↔
      (coord.angle a < coord.angle x ∧ coord.angle x < coord.angle c) ∨
      (coord.angle c < coord.angle x ∧ coord.angle x < coord.angle a) := by
  unfold onOpenArc
  rcases le_total (coord.angle a) (coord.angle c) with hac | hca
  · rw [min_eq_left hac, max_eq_right hac]
    constructor
    · intro ⟨h1, h2⟩; exact Or.inl ⟨h1, h2⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨h1, h2⟩
      · exact absurd (h1.trans h2) (not_lt_of_ge hac)
  · rw [min_eq_right hca, max_eq_left hca]
    constructor
    · intro ⟨h1, h2⟩; exact Or.inr ⟨h1, h2⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact absurd (h1.trans h2) (not_lt_of_ge hca)
      · exact ⟨h1, h2⟩

/-! ## 3. Topological Characterization of Circle Arcs and Crossing via `angleDiff` -/

/-- If $F = A \cup B$ is the union of two disjoint open preconnected subsets $A, B \subseteq X$,
then for every $z \in A$, the connected component of $F$ containing $z$ is $A$.
Route: $A$ is preconnected in $F$ and clopen in $F$. -/
theorem connectedComponentIn_eq_left_of_union_disjoint_open {X : Type*} [TopologicalSpace X]
    {A B : Set X} (hA_open : IsOpen A) (hB_open : IsOpen B)
    (hdisj : Disjoint A B) (hA_conn : IsPreconnected A) {z : X} (hz : z ∈ A) :
    connectedComponentIn (A ∪ B) z = A := by
  apply Subset.antisymm
  · have hcc_conn : IsPreconnected (connectedComponentIn (A ∪ B) z) :=
      isPreconnected_connectedComponentIn
    have hcc_sub : connectedComponentIn (A ∪ B) z ⊆ A ∪ B :=
      connectedComponentIn_subset (A ∪ B) z
    have hz_cc : z ∈ connectedComponentIn (A ∪ B) z :=
      mem_connectedComponentIn (Or.inl hz)
    by_contra hnot
    obtain ⟨w, hw_cc, hw_notA⟩ := not_subset.mp hnot
    have hw_B : w ∈ B := (hcc_sub hw_cc).resolve_left hw_notA
    rcases hcc_conn A B hA_open hB_open hcc_sub ⟨z, hz_cc, hz⟩ ⟨w, hw_cc, hw_B⟩ with
      ⟨u, _, huA, huB⟩
    exact hdisj.ne_of_mem huA huB rfl
  · exact hA_conn.subset_connectedComponentIn hz subset_union_left

/-- For $x \ne y$ on `Circle` and $z \in \operatorname{circleOpenArc} x y$, the connected component
of `({x, y} : Set Circle)ᶜ` containing $z$ is `circleOpenArc x y`. -/
theorem connectedComponentIn_compl_pair_eq_left {x y z : Circle} (hxy : x ≠ y)
    (hz : z ∈ circleOpenArc x y) :
    connectedComponentIn ({x, y} : Set Circle)ᶜ z = circleOpenArc x y := by
  rw [compl_pair_eq_union_circleOpenArc hxy]
  exact connectedComponentIn_eq_left_of_union_disjoint_open
    (isOpen_circleOpenArc hxy) (isOpen_circleOpenArc hxy.symm)
    (disjoint_circleOpenArc hxy) (isPathConnected_circleOpenArc x y).isConnected.isPreconnected hz

/-- For $x \ne y$ on `Circle` and $z \in \operatorname{circleOpenArc} y x$, the connected component
of `({x, y} : Set Circle)ᶜ` containing $z$ is `circleOpenArc y x`. -/
theorem connectedComponentIn_compl_pair_eq_right {x y z : Circle} (hxy : x ≠ y)
    (hz : z ∈ circleOpenArc y x) :
    connectedComponentIn ({x, y} : Set Circle)ᶜ z = circleOpenArc y x := by
  have heq : ({x, y} : Set Circle) = {y, x} := pair_comm x y
  rw [heq]
  exact connectedComponentIn_compl_pair_eq_left hxy.symm hz

/-- For any basepoint $c \in \text{Circle}$, `Circle.angleDiff c : Circle → [0, 2π)` is injective
and defines a circular coordinate `circleCoordFrom c`.
Route: `Circle.exp_angleDiff_mul`. -/
noncomputable def circleCoordFrom (c : Circle) : CircleCoord Circle where
  angle z := c.angleDiff z
  injective z₁ z₂ h := by
    have h1 := congrArg (fun θ => Circle.exp θ * c) h
    simpa only [Circle.exp_angleDiff_mul] using h1

/-- A point $z \in \text{Circle}$ lies in the open counterclockwise arc `circleOpenArc x y`
($x \ne y$) if and only if $0 < x.\operatorname{angleDiff}(z) < x.\operatorname{angleDiff}(y)$.
Route: explicit affine parameter $t = x.\operatorname{angleDiff}(z) / x.\operatorname{angleDiff}(y)$
along `Circle.path x y` combined with `disjoint_circleOpenArc`. -/
theorem mem_circleOpenArc_iff_angleDiff {x y z : Circle} (hxy : x ≠ y) :
    z ∈ circleOpenArc x y ↔ 0 < x.angleDiff z ∧ x.angleDiff z < x.angleDiff y := by
  have haux : ∀ {a b w : Circle} (hab : a ≠ b),
      0 < a.angleDiff w → a.angleDiff w < a.angleDiff b → w ∈ circleOpenArc a b := by
    intro a b w hab hpos hlt
    have hab_pos : 0 < a.angleDiff b := Circle.angleDiff_pos hab
    let t_real : ℝ := a.angleDiff w / a.angleDiff b
    have ht0 : 0 < t_real := div_pos hpos hab_pos
    have ht1 : t_real < 1 := (div_lt_one hab_pos).mpr hlt
    let t : unitInterval := ⟨t_real, ht0.le, ht1.le⟩
    refine ⟨t, ⟨unitInterval.coe_pos.mp ht0, unitInterval.coe_lt_one.mp ht1⟩, ?_⟩
    rw [Circle.path_apply]
    have hseg : Path.segment a.val.arg (a.angleDiff b + a.val.arg) t =
        a.angleDiff w + a.val.arg := by
      simp only [Path.segment, Path.coe_mk_mk, AffineMap.lineMap_apply,
        vsub_eq_sub, smul_eq_mul, vadd_eq_add]
      have hmul : (t : ℝ) * a.angleDiff b = a.angleDiff w := div_mul_cancel₀ _ hab_pos.ne'
      linarith
    rw [hseg, Circle.exp_add, Circle.exp_arg, Circle.exp_angleDiff_mul]
  constructor
  · intro hz
    have hzx : x ≠ z := by
      rintro rfl
      have hnot : x ∉ circleOpenArc x y := by
        rw [← compl_range_circlePath hxy.symm, mem_compl_iff, not_not]
        exact (Circle.path y x).target_mem_range
      exact hnot hz
    have hzy : y ≠ z := by
      rintro rfl
      have hnot : y ∉ circleOpenArc x y := by
        rw [← compl_range_circlePath hxy.symm, mem_compl_iff, not_not]
        exact (Circle.path y x).source_mem_range
      exact hnot hz
    refine ⟨Circle.angleDiff_pos hzx, ?_⟩
    by_contra! hle
    have hlt : x.angleDiff y < x.angleDiff z :=
      lt_of_le_of_ne hle ((circleCoordFrom x).injective.ne hzy)
    have hyz_pos : 0 < y.angleDiff z := Circle.angleDiff_pos hzy
    have hyz_lt : y.angleDiff z < y.angleDiff x := by
      grind [Circle.angleDiff, Circle.arg_eq_arg,
        Complex.neg_pi_lt_arg x.val, Complex.arg_le_pi x.val,
        Complex.neg_pi_lt_arg y.val, Complex.arg_le_pi y.val,
        Complex.neg_pi_lt_arg z.val, Complex.arg_le_pi z.val]
    have hz_yx : z ∈ circleOpenArc y x := haux hxy.symm hyz_pos hyz_lt
    exact (disjoint_circleOpenArc hxy).ne_of_mem hz hz_yx rfl
  · rintro ⟨hpos, hlt⟩
    exact haux hxy hpos hlt

theorem onOpenArc_circleStdCoord_iff_angleDiff {a c b : Circle}
    (hab : a ≠ b) (hcb : c ≠ b) :
    onOpenArc circleStdCoord a c b ↔
      (if a.val.arg ≤ c.val.arg then a.angleDiff b < a.angleDiff c
       else a.angleDiff c < a.angleDiff b) := by
  rw [onOpenArc_iff_lt]
  dsimp only [circleStdCoord]
  grind [Circle.angleDiff, Circle.arg_eq_arg,
    Complex.neg_pi_lt_arg a.val, Complex.arg_le_pi a.val,
    Complex.neg_pi_lt_arg c.val, Complex.arg_le_pi c.val,
    Complex.neg_pi_lt_arg b.val, Complex.arg_le_pi b.val]

theorem circleCrosses_circleStdCoord_iff_angleDiff {a c b d : Circle} :
    circleCrosses circleStdCoord a c b d ↔
      a ≠ c ∧ b ≠ d ∧ a ≠ b ∧ a ≠ d ∧ c ≠ b ∧ c ≠ d ∧
      (a.angleDiff b < a.angleDiff c ↔ ¬ a.angleDiff d < a.angleDiff c) := by
  simp only [circleCrosses]
  constructor <;> rintro ⟨hac, hbd, hab, had, hcb, hcd, hcross⟩ <;>
    refine ⟨hac, hbd, hab, had, hcb, hcd, ?_⟩
  · rw [onOpenArc_circleStdCoord_iff_angleDiff hab hcb,
      onOpenArc_circleStdCoord_iff_angleDiff had hcd] at hcross
    have hcb_ne : a.angleDiff c ≠ a.angleDiff b := (circleCoordFrom a).injective.ne hcb
    have hcd_ne : a.angleDiff c ≠ a.angleDiff d := (circleCoordFrom a).injective.ne hcd
    grind [-Circle.angleDiff]
  · rw [onOpenArc_circleStdCoord_iff_angleDiff hab hcb,
      onOpenArc_circleStdCoord_iff_angleDiff had hcd]
    have hcb_ne : a.angleDiff c ≠ a.angleDiff b := (circleCoordFrom a).injective.ne hcb
    have hcd_ne : a.angleDiff c ≠ a.angleDiff d := (circleCoordFrom a).injective.ne hcd
    grind [-Circle.angleDiff]

/-- On `Circle`, four distinct points $a, b, c, d$ have $b$ and $d$ in different connected
components of `({a, c} : Set Circle)ᶜ` if and only if `circleCrosses circleStdCoord a c b d`. -/
theorem connectedComponentIn_compl_pair_ne_iff_circleCrosses {a c b d : Circle}
    (hac : a ≠ c) (hbd : b ≠ d) (hab : a ≠ b) (had : a ≠ d) (hcb : c ≠ b) (hcd : c ≠ d) :
    connectedComponentIn ({a, c} : Set Circle)ᶜ b ≠
      connectedComponentIn ({a, c} : Set Circle)ᶜ d ↔
      circleCrosses circleStdCoord a c b d := by
  have hb_mem : b ∈ circleOpenArc a c ∪ circleOpenArc c a := by
    rw [← compl_pair_eq_union_circleOpenArc hac]
    simp [hab.symm, hcb.symm]
  have hd_mem : d ∈ circleOpenArc a c ∪ circleOpenArc c a := by
    rw [← compl_pair_eq_union_circleOpenArc hac]
    simp [had.symm, hcd.symm]
  have hne_arcs : circleOpenArc a c ≠ circleOpenArc c a := by
    obtain ⟨z, hz⟩ := nonempty_circleOpenArc hac
    intro heq
    exact (disjoint_circleOpenArc hac).ne_of_mem hz (heq ▸ hz) rfl
  have hcc_iff : (connectedComponentIn ({a, c} : Set Circle)ᶜ b ≠
      connectedComponentIn ({a, c} : Set Circle)ᶜ d) ↔
      (b ∈ circleOpenArc a c ↔ d ∉ circleOpenArc a c) := by
    rcases hb_mem with hb1 | hb2 <;> rcases hd_mem with hd1 | hd2
    · rw [connectedComponentIn_compl_pair_eq_left hac hb1,
        connectedComponentIn_compl_pair_eq_left hac hd1]
      simp [hb1, hd1]
    · rw [connectedComponentIn_compl_pair_eq_left hac hb1,
        connectedComponentIn_compl_pair_eq_right hac hd2]
      have hd1 : d ∉ circleOpenArc a c :=
        fun h => (disjoint_circleOpenArc hac).ne_of_mem h hd2 rfl
      simp [hne_arcs, hb1, hd1]
    · rw [connectedComponentIn_compl_pair_eq_right hac hb2,
        connectedComponentIn_compl_pair_eq_left hac hd1]
      have hb1 : b ∉ circleOpenArc a c :=
        fun h => (disjoint_circleOpenArc hac).ne_of_mem h hb2 rfl
      simp [hne_arcs.symm, hb1, hd1]
    · rw [connectedComponentIn_compl_pair_eq_right hac hb2,
        connectedComponentIn_compl_pair_eq_right hac hd2]
      have hb1 : b ∉ circleOpenArc a c :=
        fun h => (disjoint_circleOpenArc hac).ne_of_mem h hb2 rfl
      have hd1 : d ∉ circleOpenArc a c :=
        fun h => (disjoint_circleOpenArc hac).ne_of_mem h hd2 rfl
      simp [hb1, hd1]
  rw [hcc_iff, mem_circleOpenArc_iff_angleDiff hac, mem_circleOpenArc_iff_angleDiff hac,
    circleCrosses_circleStdCoord_iff_angleDiff]
  have hb_pos := Circle.angleDiff_pos hab
  have hd_pos := Circle.angleDiff_pos had
  grind [-Circle.angleDiff]

/-- A topological embedding commutes with `connectedComponentIn`. -/
theorem isEmbedding_image_connectedComponentIn {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {f : X → Y} (hf : IsEmbedding f) {s : Set X} {x : X} (hx : x ∈ s) :
    f '' connectedComponentIn s x = connectedComponentIn (f '' s) (f x) := by
  refine (hf.continuous.continuousOn.image_connectedComponentIn_subset hx).antisymm ?_
  let K := connectedComponentIn (f '' s) (f x)
  have hK_sub : K ⊆ f '' s := connectedComponentIn_subset (f '' s) (f x)
  have hK_range : K ⊆ range f := hK_sub.trans (image_subset_range f s)
  have hK_eq : f '' (f ⁻¹' K) = K := image_preimage_eq_of_subset hK_range
  have hpre_conn : IsPreconnected (f ⁻¹' K) := by
    rw [← hf.isInducing.isPreconnected_image, hK_eq]
    exact isPreconnected_connectedComponentIn
  have hx_pre : x ∈ f ⁻¹' K := mem_connectedComponentIn (mem_image_of_mem f hx)
  have hpre_sub : f ⁻¹' K ⊆ s := by
    rw [← preimage_image_eq s hf.injective]
    exact preimage_mono hK_sub
  change K ⊆ _
  rw [← hK_eq]
  exact image_mono (hpre_conn.subset_connectedComponentIn hx_pre hpre_sub)

/-! ## 4. Segments of `Circle` with respect to a Finite Set -/

/-- For $V \subseteq \text{Circle}$ and $v \in V$, `nextSegment V v` is the open segment of
$\text{Circle} \setminus V$ immediately following $v$ in the counterclockwise direction. -/
def nextSegment (V : Set Circle) (v : Circle) : Set Circle :=
  {z : Circle | z ≠ v ∧ ∀ w ∈ V \ {v}, v.angleDiff z < v.angleDiff w}

theorem nextSegment_singleton (v : Circle) : nextSegment {v} v = {v}ᶜ := by
  ext z
  simp [nextSegment]

theorem exists_min_on_finite {S : Set Circle} (hS : S.Finite) (hne : S.Nonempty)
    (f : Circle → ℝ) : ∃ m ∈ S, ∀ w ∈ S, f m ≤ f w := by
  obtain ⟨m, hm, hmin⟩ := hS.toFinset.exists_min_image f (hS.toFinset_nonempty.mpr hne)
  exact ⟨m, hS.mem_toFinset.mp hm, fun w hw => hmin w (hS.mem_toFinset.mpr hw)⟩

theorem nextSegment_eq_circleOpenArc_of_min {V : Set Circle} {v v_next : Circle}
    (hv_next : v_next ∈ V \ {v})
    (hmin : ∀ w ∈ V \ {v}, v.angleDiff v_next ≤ v.angleDiff w) :
    nextSegment V v = circleOpenArc v v_next := by
  have hne : v ≠ v_next := Ne.symm hv_next.2
  ext z
  rw [mem_circleOpenArc_iff_angleDiff hne]
  simp only [nextSegment, mem_ofPred_eq]
  constructor
  · rintro ⟨hzv, hzw⟩
    exact ⟨Circle.angleDiff_pos (Ne.symm hzv), hzw v_next hv_next⟩
  · rintro ⟨hpos, hlt⟩
    refine ⟨?_, fun w hw => lt_of_lt_of_le hlt (hmin w hw)⟩
    rintro rfl
    simp [Circle.angleDiff] at hpos

theorem angleDiff_exp_mul {v : Circle} {θ : ℝ} (h0 : 0 < θ) (h2pi : θ < 2 * Real.pi) :
    v.angleDiff (Circle.exp θ * v) = θ := by
  let z := Circle.exp θ * v
  have hexp : Circle.exp (v.angleDiff z) = Circle.exp θ :=
    mul_right_cancel (Circle.exp_angleDiff_mul (x := v) (y := z))
  have hinj := Circle.exp_injOn_Ioc (a := 0) (b := 2 * Real.pi) (by linarith)
  have hzv : v ≠ z := by
    intro h
    have h1 : Circle.exp θ = Circle.exp (2 * Real.pi) := by
      rw [Circle.exp_two_pi, ← mul_left_inj v, one_mul]
      exact h.symm
    have hθ_mem : θ ∈ Ioc 0 (2 * Real.pi) := ⟨h0, h2pi.le⟩
    have h2pi_mem : 2 * Real.pi ∈ Ioc 0 (2 * Real.pi) := ⟨Real.two_pi_pos, le_rfl⟩
    exact h2pi.ne (hinj hθ_mem h2pi_mem h1)
  have hz_mem : v.angleDiff z ∈ Ioc 0 (2 * Real.pi) :=
    ⟨Circle.angleDiff_pos hzv, (Circle.angleDiff_lt_two_pi v z).le⟩
  have hθ_mem : θ ∈ Ioc 0 (2 * Real.pi) := ⟨h0, h2pi.le⟩
  exact hinj hz_mem hθ_mem hexp

/-- The open arc of length $L \in (0, 2\pi]$ starting at $v \in \text{Circle}$. -/
def arcOfLength (v : Circle) (L : ℝ) : Set Circle :=
  {z : Circle | 0 < v.angleDiff z ∧ v.angleDiff z < L}

/-- Any open arc `arcOfLength v L` with $0 < L \le 2\pi$ is homeomorphic to `Ioo (0 : ℝ) 1`. -/
noncomputable def homeomorphIooArcOfLength (v : Circle) {L : ℝ} (hL0 : 0 < L)
    (hL2pi : L ≤ 2 * Real.pi) : Ioo (0 : ℝ) 1 ≃ₜ arcOfLength v L where
  toFun t := ⟨Circle.exp (L * t.1) * v, by
    have ht0 : 0 < L * t.1 := mul_pos hL0 t.2.1
    have htL : L * t.1 < L := by nlinarith [t.2.2]
    have ht2pi : L * t.1 < 2 * Real.pi := htL.trans_le hL2pi
    simp only [arcOfLength, mem_ofPred_eq, angleDiff_exp_mul ht0 ht2pi]
    exact ⟨ht0, htL⟩⟩
  invFun z := ⟨v.angleDiff z.1 / L,
    div_pos z.2.1 hL0, (div_lt_one hL0).mpr z.2.2⟩
  left_inv t := by
    ext
    have ht0 : 0 < L * t.1 := mul_pos hL0 t.2.1
    have htL : L * t.1 < L := by nlinarith [t.2.2]
    have ht2pi : L * t.1 < 2 * Real.pi := htL.trans_le hL2pi
    dsimp only
    rw [angleDiff_exp_mul ht0 ht2pi, mul_div_cancel_left₀ t.1 hL0.ne']
  right_inv z := by
    ext
    dsimp only
    rw [mul_div_cancel₀ _ hL0.ne', Circle.exp_angleDiff_mul]
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact (Circle.exp.continuous.comp (continuous_const.mul continuous_subtype_val)).mul
      continuous_const
  continuous_invFun := by
    rw [continuous_def]
    intro U hU
    let e : Ioo (0 : ℝ) 1 ≃ arcOfLength v L :=
      { toFun := fun t => ⟨Circle.exp (L * t.1) * v, by
          have ht0 : 0 < L * t.1 := mul_pos hL0 t.2.1
          have htL : L * t.1 < L := by nlinarith [t.2.2]
          have ht2pi : L * t.1 < 2 * Real.pi := htL.trans_le hL2pi
          simp only [arcOfLength, mem_ofPred_eq, angleDiff_exp_mul ht0 ht2pi]
          exact ⟨ht0, htL⟩⟩
        invFun := fun z => ⟨v.angleDiff z.1 / L,
          div_pos z.2.1 hL0, (div_lt_one hL0).mpr z.2.2⟩
        left_inv := fun t => by
          ext
          have ht0 : 0 < L * t.1 := mul_pos hL0 t.2.1
          have htL : L * t.1 < L := by nlinarith [t.2.2]
          have ht2pi : L * t.1 < 2 * Real.pi := htL.trans_le hL2pi
          dsimp only
          rw [angleDiff_exp_mul ht0 ht2pi, mul_div_cancel_left₀ t.1 hL0.ne']
        right_inv := fun z => by
          ext
          dsimp only
          rw [mul_div_cancel₀ _ hL0.ne', Circle.exp_angleDiff_mul] }
    change IsOpen (e.symm ⁻¹' U)
    rw [← Equiv.image_eq_preimage_symm]
    have hU_real : IsOpen (Subtype.val '' U) := isOpen_Ioo.isOpenMap_subtype_val U hU
    have hU_mul : IsOpen ((fun t : ℝ => L * t) '' (Subtype.val '' U)) :=
      (Homeomorph.mulLeft₀ L hL0.ne').isOpenMap _ hU_real
    have hU_exp : IsOpen (Circle.exp '' ((fun t : ℝ => L * t) '' (Subtype.val '' U))) :=
      isLocalHomeomorph_circleExp.isOpenMap _ hU_mul
    have hU_rot : IsOpen ((fun z : Circle => z * v) ''
        (Circle.exp '' ((fun t : ℝ => L * t) '' (Subtype.val '' U)))) :=
      (Homeomorph.mulRight v).isOpenMap _ hU_exp
    have heq : e '' U = Subtype.val ⁻¹' ((fun z : Circle => z * v) ''
        (Circle.exp '' ((fun t : ℝ => L * t) '' (Subtype.val '' U)))) := by
      ext z
      simp only [mem_image, Subtype.exists, mem_preimage, exists_and_right, exists_eq_right]
      constructor
      · rintro ⟨t, htIoo, htU, htz⟩
        refine ⟨Circle.exp (L * t), ⟨L * t, ⟨t, ⟨htIoo, htU⟩, rfl⟩, rfl⟩, ?_⟩
        exact congrArg Subtype.val htz
      · rintro ⟨_, ⟨_, ⟨t, ⟨htIoo, htU⟩, rfl⟩, rfl⟩, htz⟩
        refine ⟨t, htIoo, htU, Subtype.ext htz⟩
    rw [heq]
    exact hU_rot.preimage continuous_subtype_val

theorem nonempty_homeomorph_Ioo_nextSegment {V : Set Circle} (hV : V.Finite) {v : Circle}
    (hv : v ∈ V) : Nonempty (Ioo (0 : ℝ) 1 ≃ₜ nextSegment V v) := by
  rcases (V \ {v}).eq_empty_or_nonempty with hemp | hne
  · have hV_eq : V = {v} := Subset.antisymm (sdiff_eq_empty.mp hemp) (singleton_subset_iff.mpr hv)
    have hseg : nextSegment V v = arcOfLength v (2 * Real.pi) := by
      rw [hV_eq, nextSegment_singleton]
      ext z
      simp only [mem_compl_iff, mem_singleton_iff, arcOfLength, mem_ofPred_eq]
      exact ⟨fun h => ⟨Circle.angleDiff_pos (Ne.symm h), Circle.angleDiff_lt_two_pi v z⟩,
        fun ⟨hpos, _⟩ h => by subst h; simp [Circle.angleDiff] at hpos⟩
    rw [hseg]
    exact ⟨homeomorphIooArcOfLength v Real.two_pi_pos le_rfl⟩
  · obtain ⟨v_next, hv_next, hmin⟩ := exists_min_on_finite (hV.sdiff) hne (Circle.angleDiff v)
    have hne_v : v ≠ v_next := Ne.symm hv_next.2
    have hseg : nextSegment V v = arcOfLength v (v.angleDiff v_next) := by
      rw [nextSegment_eq_circleOpenArc_of_min hv_next hmin]
      ext z
      rw [mem_circleOpenArc_iff_angleDiff hne_v]
      rfl
    rw [hseg]
    exact ⟨homeomorphIooArcOfLength v (Circle.angleDiff_pos hne_v)
      (Circle.angleDiff_lt_two_pi v v_next).le⟩

end GraphMinor.Surface
