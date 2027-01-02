import GroupOptimization.DeltaModularIP.Defs
import GroupOptimization.DeltaModularIP.Shared.DirectedWalls
import GroupOptimization.Digraph.FenceClosure

/-!
# Appendix H. The directed grid theorem for intersecting brambles

The definitions of paths, brambles, fences, grids, walls and butterfly minors are those
of the directed graph results in `GroupOptimization.Statements`. An (a,b)-fence has
`2 * a` rows and `b` columns. Row and column indices start at zero.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP

open DirectedPaths FenceClosure FenceTraversals LinkageWall BrambleWall
open OrderedReturns OuterReturns

universe u

/-- Lemma H.4(ii). The vertices of the box O starting at row i + 1 and column j + 1.
Zero-based indices put the first selected row at i and the first selected column at j.
Crop the columns to the selected rows and the rows to the two extreme columns. -/
def fenceBox {V : Type u} {Γ : Digraph V} {a b : ℕ}
    (F : AlternatingFence Γ (2 * a) b) (s i j : ℕ) : Set V :=
  let rows := {x | ∃ k : Fin (2 * a), k.val ∈ Set.Ico i (i + 2 * s) ∧
    x ∈ (F.rows.paths k).verts}
  let extremes := {x | ∃ l : Fin b, (l.val = j ∨ l.val + 1 = j + s) ∧
    x ∈ (F.cols.paths l).verts}
  {x | (∃ l : Fin b, l.val ∈ Set.Ico j (j + s) ∧ x ∈ contactHull (F.cols.paths l) rows) ∨
       (∃ k : Fin (2 * a), k.val ∈ Set.Ico i (i + 2 * s) ∧
         x ∈ contactHull (F.rows.paths k) extremes)}

section

variable {V : Type u} {Γ Δ : Digraph V}

/-- The digraph with loops removed, as in the reduction after Theorem 13.1. -/
private def gridLoopless (Γ : Digraph V) : SimpleDigraph V :=
  ⟨⟨fun x y ↦ Γ.Adj x y ∧ x ≠ y⟩, fun _ e ↦ e.2 rfl⟩

variable (h : ∀ x y, x ≠ y → Γ.Adj x y → Δ.Adj x y)

/-- A directed path uses no loops, so its list survives a change of the loop set. -/
private def transferGridPath (P : DirPath Γ) : DirPath Δ where
  verts := P.verts
  nonempty := P.nonempty
  nodup := P.nodup
  chain := by
    apply List.isChain_iff_getElem.mpr
    intro i hi
    exact h _ _ (fun eq ↦ Nat.ne_of_lt (Nat.lt_succ_self i) (P.nodup.getElem_inj_iff.mp eq))
      (List.isChain_iff_getElem.mp P.chain i hi)

/-- Transfer a linkage without changing its vertices, arcs or endpoint sets. -/
private def transferGridLinkage {r : ℕ} (P : Linkage Γ r) : Linkage Δ r where
  paths i := transferGridPath h (P.paths i)
  disjoint := P.disjoint

include h in
/-- The same paths witness well-linkedness after changing the loop set. -/
private theorem transferWellLinked [DecidableEq V] {X : Finset V}
    (hw : WellLinked Γ X) : WellLinked Δ X := by
  intro S T hS hT he
  obtain ⟨P, hs, ht⟩ := hw S T hS hT he
  exact ⟨transferGridLinkage h P, hs, ht⟩

/-- The head and tail linkages survive the same change of loops as Q. -/
private theorem transferAnchored [DecidableEq V] {X : Finset V} {r : ℕ} {Q : Linkage Γ r}
    (ha : AnchoredAt Q X) : AnchoredAt (transferGridLinkage h Q) X := by
  obtain ⟨⟨H, hH, hQ⟩, ⟨T, hT, hX⟩⟩ := ha
  exact ⟨⟨transferGridLinkage h H, hH, hQ⟩, ⟨transferGridLinkage h T, hT, hX⟩⟩

end

/-- Lemma H.1 (Menger's theorem). If deleting fewer than m vertices always leaves an
S-to-T walk, there is an S-to-T linkage of order m. The sets may overlap. -/
theorem mengersTheorem {V : Type u} [Fintype V] [DecidableEq V] (Γ : Digraph V)
    (S T : Finset V) (m : ℕ)
    (h : ∀ X : Finset V, X.card < m → ∃ s ∈ S, ∃ t ∈ T, WalkAvoiding Γ s t X) :
    ∃ P : Linkage Γ m, P.starts ⊆ S ∧ P.ends ⊆ T := by
  exact (setMenger Γ S T m).2 h

/-- Lemma H.2 (Ordering a minimal linkage). The integer value φ is nondecreasing on
each path of 𝒮 and increases strictly on arcs outside Ξ. Each X a meets each path
at most once. Values ≤ a stay ≤ a along arcs of Ξ unless they enter X a.
The extension of φ to vertices off the union of Ξ and the paths is arbitrary. -/
theorem orderingAMinimalLinkage {V : Type u} [Fintype V] [DecidableEq V]
    (Γ Ξ : Digraph V) (hΞ : Ξ ≤ Γ) (r : ℕ) (_hr : 1 ≤ r)
    (𝒮 : Linkage Γ r) (hmin : RelMinimal 𝒮 Ξ) :
    ∃ (φ : V → ℤ) (X : ℤ → Finset V),
      (∀ x y, 𝒮.arcGraph.Adj x y → φ x ≤ φ y) ∧
      (∀ x y, 𝒮.arcGraph.Adj x y → ¬ Ξ.Adj x y → φ x < φ y) ∧
      ∀ a : ℤ, (∀ v ∈ X a, 𝒮.UsesVertex v) ∧
        (∀ i, ((𝒮.paths i).verts.toFinset ∩ X a).card ≤ 1) ∧ (X a).card ≤ r ∧
        (∀ x y, Ξ.Adj x y → y ∉ X a → φ x ≤ a → φ y ≤ a) ∧
        SublevelIsSuffix Ξ φ a (X a) := by
  obtain ⟨b, hb, step, cut⟩ := residualOrdering Γ r 𝒮 Ξ hΞ hmin
  refine ⟨residualTime b, residualCut b, ?_, ?_, ?_⟩
  · intro x y e
    obtain ⟨_, hxy, hy, _⟩ := step x y e
    exact hxy.trans hy
  · intro x y e he
    obtain ⟨_, _, hy, strict⟩ := step x y e
    exact (strict he).trans_le hy
  · intro a
    obtain ⟨size, used, one, suffix⟩ := cut a
    refine ⟨used, one, size, ?_, suffix⟩
    intro x y e hy hx
    have hle : b (.inl y) ≤ a := (hb.2 (.inr x) (.inl y) (Or.inr e)).trans hx
    exact le_of_not_gt fun h ↦ hy (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle, h⟩)

/-- Lemma H.3 (Fence from ordered traversals). For s ≥ 2 there are k_s, w_s such that if each of
k_s longitudinal paths Πⱼ meets all w_s traversals Cᵢ in order of i, the Cᵢ and the contact hulls Π₀
contain an (s,s)-fence with tops and bottoms inherited separately from hull starts and ends. -/
theorem fenceFromOrderedTraversals (s : ℕ) (hs : 2 ≤ s) :
    ∃ k w : ℕ, ∀ (V : Type u) [Fintype V] [DecidableEq V] (Γ : Digraph V)
      («Π» : Linkage Γ k) (C : Linkage Γ w), OrderedTraversals «Π» C →
      ∃ «Π₀» : Linkage Γ k, IsContactHullFamily «Π» C «Π₀» ∧
        ∃ F : AlternatingFence Γ (2 * s) s,
          F.arcGraph ≤ «Π₀».arcGraph ⊔ C.arcGraph ∧
          (∀ x, F.UsesVertex x → «Π₀».UsesVertex x ∨ C.UsesVertex x) ∧
          F.cols.starts ⊆ «Π₀».starts ∧ F.cols.ends ⊆ «Π₀».ends := by
  obtain ⟨k, w, _, _, _, _, fence⟩ := FenceTraversals.explicit.{u} s hs
  exact ⟨k, w, fence⟩

section

variable {V : Type u} {Γ : Digraph V} {a b s : ℕ}

open private start_mem finish_mem unique_row onePath missed cleanRow cleanPath interior_mem
  shiftEmb raw pos start_pos finish_pos Window.core Window.core_subset_box
  Window.top Window.bottom Window.first Window.last Window.colPrior Window.above Window.below
  Window.bridge Window.exterior Window.port_maps Window.boardOfLinkage boardModel grid_loopless
  from GroupOptimization.Digraph.FenceClosure

/-- On a row, the two extreme columns already span all the selected contacts. -/
private theorem closingAFence_aux_box (F : AlternatingFence Γ (2 * a) b)
    (i j : ℕ) (width : j + s ≤ b) :
    CroppedBox F s i j ⊆ fenceBox F s i j := by
  rintro x (⟨k, hk, l, p, r, hl, hr, h₁, hx, h₂⟩ | hc)
  · let P := F.rows.paths k
    let E := {y | ∃ z : Fin b, (z.val = j ∨ z.val + 1 = j + s) ∧ y ∈ (F.cols.paths z).verts}
    have bracket (v : Fin P.verts.length) (hv : P.verts.get v ∈ blockVertices F.cols j s) :
        ∃ u w : Fin P.verts.length, u ≤ v ∧ v ≤ w ∧ P.verts.get u ∈ E ∧ P.verts.get w ∈ E := by
      obtain ⟨z, ⟨hz, hz'⟩, mem⟩ := hv
      by_cases endcol : z.val = j ∨ z.val + 1 = j + s
      · exact ⟨v, v, le_rfl, le_rfl, ⟨z, endcol, mem⟩, ⟨z, endcol, mem⟩⟩
      let A : Fin b := ⟨j, by omega⟩
      let B : Fin b := ⟨j + s - 1, by omega⟩
      have ha := F.rowOrder k A z (by change j < z.val; omega)
      have hb := F.rowOrder k z B (by change z.val < j + s - 1; omega)
      obtain ⟨u, hu⟩ := List.mem_iff_get.mp ((F.onRow k A).sublist.subset (start_mem _))
      obtain ⟨w, hw⟩ := List.mem_iff_get.mp ((F.onRow k B).sublist.subset (start_mem _))
      have left : P.verts.get u ∈ (F.contact k A).verts := hu.symm ▸ start_mem _
      have right : P.verts.get w ∈ (F.contact k B).verts := hw.symm ▸ start_mem _
      have mid := F.allCommon k z _ (P.verts.get_mem v) mem
      have eu : P.verts.get u ∈ E := ⟨A, Or.inl rfl, (F.onCol ..).sublist.subset left⟩
      have ew : P.verts.get w ∈ E :=
        ⟨B, Or.inr (by change j + s - 1 + 1 = j + s; omega), (F.onCol ..).sublist.subset right⟩
      by_cases hp : k.val % 2 = 0
      · rw [ite_eq_left hp] at ha hb
        exact ⟨u, w, (ha _ _ left mid).le, (hb _ _ mid right).le, eu, ew⟩
      · rw [ite_eq_right hp] at ha hb
        exact ⟨w, u, (hb _ _ right mid).le, (ha _ _ mid left).le, ew, eu⟩
    obtain ⟨u, _, hu, _, eu, _⟩ := bracket l h₁
    obtain ⟨_, w, _, hw, _, ew⟩ := bracket r h₂
    exact Or.inr ⟨k, hk, u, p, w, hu.trans hl, hr.trans hw, eu, hx, ew⟩
  · exact Or.inl hc

variable [DecidableEq V]

/-- Count a walk together with both endpoint columns. Off the columns the
congestion bound suffices. On a column an exterior walk can only contribute
through one of its endpoints. In the box case the two columns add at most
two to the congestion, so even seven walks through a vertex are allowed. -/
private theorem closingAFence_aux_survivor {r : ℕ} (F : AlternatingFence Γ r b)
    (W : Fin s → DirWalk Γ) (A B : Fin s → Fin b)
    (ia : Function.Injective A) (ib : Function.Injective B)
    (ha : ∀ i, (W i).finish = (F.cols.paths (A i)).start)
    (hb : ∀ i, (W i).start = (F.cols.paths (B i)).finish)
    (cong : CongestionAtMost W 9)
    (kind : (∀ i, ∀ x ∈ (W i).verts.tail.dropLast, ¬ F.UsesVertex x) ∨ CongestionAtMost W 7)
    (X : Finset V) (hx : X.card * 9 < s) :
    ∃ i, (W i).Avoids X ∧ (F.cols.paths (A i)).toDirWalk.Avoids X ∧
      (F.cols.paths (B i)).toDirWalk.Avoids X := by
  let walks (v : V) := Finset.univ.filter fun i ↦ v ∈ (W i).verts
  let cols (f : Fin s → Fin b) (v : V) :=
    Finset.univ.filter fun i ↦ v ∈ (F.cols.paths (f i)).verts
  obtain ⟨i, hi⟩ := missed X (fun v ↦ walks v ∪ (cols A v ∪ cols B v)) (b := 9) (by
    intro v _
    have hc : (cols A v ∪ cols B v).card ≤ 2 :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add (onePath F.cols A ia v) (onePath F.cols B ib v))
    rcases kind with ext | small
    · by_cases hv : F.cols.UsesVertex v
      · have sub : walks v ⊆ cols A v ∪ cols B v := by
          intro k hk
          by_cases hs : v = (W k).start
          · apply Finset.mem_union_right
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hs, hb]; exact finish_mem _⟩
          by_cases he : v = (W k).finish
          · apply Finset.mem_union_left
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [he, ha]; exact start_mem _⟩
          exact (ext k v (interior_mem _ (Finset.mem_filter.mp hk).2 hs he) (Or.inr hv)).elim
        rw [Finset.union_eq_right.mpr sub]
        exact hc.trans (by decide)
      · have sub : cols A v ∪ cols B v ⊆ walks v := by
          intro k hk
          rcases Finset.mem_union.mp hk with h | h <;>
            exact (hv ⟨_, (Finset.mem_filter.mp h).2⟩).elim
        rw [Finset.union_eq_left.mpr sub]
        exact cong v
    · exact (Finset.card_union_le _ _).trans (Nat.add_le_add (small v) hc)) hx
  refine ⟨i, ?_, ?_, ?_⟩ <;> intro v hv h <;> apply hi v h
  · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩)
  · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩))
  · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩))

/-- Reserve two blocks of transfer rows within the given rectangle. The
surviving seven pieces give the Menger condition between the bottom and
top contacts of the middle rows. -/
private theorem closingAFence_aux_close [Fintype V] {t : ℕ} (ht : 1 ≤ t)
    (hs : 9 * ((t - 1) * (2 * t - 1) + 1) ≤ s)
    (F : AlternatingFence Γ (2 * a) b) (i j : ℕ)
    (height : i + 2 * s ≤ 2 * a) (width : j + s ≤ b)
    (W : Fin s → DirWalk Γ)
    (endpoints : ∀ k, (W k).start ∈ F.cols.ends ∧ (W k).finish ∈ F.cols.starts)
    (ib : Function.Injective fun k ↦ (W k).start) (ia : Function.Injective fun k ↦ (W k).finish)
    (cong : CongestionAtMost W 9)
    (avoid : (∀ k, ∀ x ∈ (W k).verts.tail.dropLast, ¬ F.UsesVertex x) ∨
      (CongestionAtMost W 7 ∧ ∀ k, ∀ x ∈ (W k).verts, x ∉ fenceBox F s i j)) :
    HasButterflyMinor (F.withReturns W) (CylindricalGrid t) := by
  let q := (t - 1) * (2 * t - 1) + 1
  let m := 10 * t + 2
  let o := i + i % 2
  have par : o % 2 = 0 := by dsimp [o]; omega
  have hq : t ≤ q := by
    have := Nat.le_mul_of_pos_right (t - 1) (show 0 < 2 * t - 1 by omega)
    dsimp [q]
    omega
  change 9 * q ≤ s at hs
  have hm : 1 < m := by dsimp [m]; omega
  have room : o + 2 * q + m + 2 * q ≤ i + 2 * s := by dsimp [o, m]; omega
  let L : Window (2 * a) b m q := {
    row := shiftEmb (o + 2 * q) (by omega)
    col := shiftEmb j (by omega)
    parity := by intro k; change (o + 2 * q + k.val) % 2 = k.val % 2; omega }
  have row (k : Fin m) : (L.row k).val = o + 2 * q + k.val := rfl
  have col (l : Fin q) : (L.col l).val = j + l.val := rfl
  have sub : Window.core L F ⊆ fenceBox F s i j := by
    apply Set.Subset.trans _ (closingAFence_aux_box F i j width)
    apply Window.core_subset_box L F
    · intro k
      rw [row, Set.mem_Ico]
      have : i ≤ o := Nat.le_add_right ..
      omega
    · intro l
      rw [col, Set.mem_Ico]
      omega
  have sup : Window.core L F ⊆ {v | F.UsesVertex v} := by
    rintro v ⟨ij, hh | hv⟩
    · exact Or.inl ⟨_, hh.1⟩
    · exact Or.inr ⟨_, hv.1⟩
  have chooseB (k) : ∃ z, (W k).start = (F.cols.paths z).finish := by
    obtain ⟨z, _, hz⟩ := Finset.mem_image.mp (endpoints k).1
    exact ⟨z, hz.symm⟩
  have chooseA (k) : ∃ z, (W k).finish = (F.cols.paths z).start := by
    obtain ⟨z, _, hz⟩ := Finset.mem_image.mp (endpoints k).2
    exact ⟨z, hz.symm⟩
  choose B hb using chooseB
  choose A ha using chooseA
  have ib' : Function.Injective B := fun k l h ↦ ib ((hb k).trans ((h ▸ hb l).symm))
  have ia' : Function.Injective A := fun k l h ↦ ia ((ha k).trans ((h ▸ ha l).symm))
  let S := Finset.univ.image (Window.bottom L F hm)
  let T := Finset.univ.image (Window.top L F hm)
  obtain ⟨U, ubs, uts⟩ := mengersTheorem (Window.exterior L F hm (raw F W)) S T q (by
    intro X hx
    obtain ⟨z, cj⟩ := cleanPath F.cols L.col L.col.injective X hx
    obtain ⟨w, cw, ca, cb⟩ := closingAFence_aux_survivor F W A B ia' ib' ha hb cong
      (avoid.imp_right And.left) X (by omega)
    let pl := if L.col z ≤ B w then 0 else 1
    let ph := if A w ≤ L.col z then 0 else 1
    obtain ⟨high, _, hhi, highpar, ch⟩ := cleanRow F (o := o) (p := ph) (by omega) par
      (by dsimp [ph]; split <;> decide) X hx
    obtain ⟨low, hlo, _, lowpar, cl⟩ := cleanRow F (o := o + 2 * q + m) (p := pl) (by omega)
      (by dsimp [m]; omega) (by dsimp [pl]; split <;> decide) X hx
    have hl (k : Fin m) : L.row k < low := Fin.mk_lt_mk.mpr (by omega)
    have hh (k : Fin m) : high < L.row k := Fin.mk_lt_mk.mpr (by omega)
    refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ z),
      _, Finset.mem_image_of_mem _ (Finset.mem_univ z),
      Window.bridge L F hm W z (B w) (A w) w (hb w) (ha w) ?_ cw cj cb ca low high cl ch hl hh lowpar highpar⟩
    intro v hv
    rcases avoid with clean | ⟨_, clean⟩
    · by_cases hs' : v = (W w).start
      · rw [hs', hb]
        apply Window.below L F hm (finish_mem _)
        have lead := Window.colPrior F (hl (Window.last hm)) (j := B w) (finish_mem _) (finish_mem _)
        apply lt_of_lt_of_le lead
        rw [finish_pos]
        have bound := List.idxOf_lt_length_of_mem ((F.onCol low (B w)).sublist.subset (finish_mem _))
        unfold pos
        omega
      by_cases he : v = (W w).finish
      · rw [he, ha]
        apply Window.above L F hm (start_mem _)
        have lead := Window.colPrior F (hh (Window.first hm)) (j := A w) (finish_mem _) (start_mem _)
        exact lt_of_le_of_lt (by rw [start_pos]; exact Nat.zero_le _) lead
      exact fun h ↦ clean w v (interior_mem _ hv hs' he) (sup h)
    · exact fun h ↦ clean w v hv (sub h))
  obtain ⟨tops, bots, it, ibot, starts, ends⟩ := Window.port_maps L F hm U ubs uts
  obtain ⟨M⟩ := Window.boardOfLinkage L F hm W U tops bots starts ends
  obtain ⟨N⟩ := boardModel ht (le_refl m) (by dsimp [m]; omega)
    (fun x y ↦ ∃ k, bots k = x ∧ tops k = y) tops bots it ibot (fun k ↦ ⟨k, rfl, rfl⟩)
    (Nat.lt_succ_self _)
  exact (M.comp N).hasButterflyMinor (grid_loopless t)

/-- Lemma H.4 (Closing a fence). For the stated bound on s, the union with the returns
has a cylindrical grid of order t as a butterfly minor in both cases. The square fence
has s exterior returns of congestion at most nine. In the second case s disjoint returns
avoid the indicated box of the larger fence. -/
theorem closingAFence (t s : ℕ) (ht : 1 ≤ t)
    (hs : let qₜ := (t - 1) * (2 * t - 1) + 1
          max (9 * qₜ) (5 * t + 2) ≤ s)
    {V : Type u} [Fintype V] [DecidableEq V] (Γ : Digraph V) :
    (∀ (F : AlternatingFence Γ (2 * s) s) (W : Fin s → DirWalk Γ),
      CongestionAtMost W 9 → ExteriorReturns F W →
      HasButterflyMinor (F.withReturns W) (CylindricalGrid t)) ∧
    (∀ (a b : ℕ) (F : AlternatingFence Γ (2 * a) b) (i j : ℕ),
      j + s ≤ b → Even i → 2 * s + 2 ≤ i → i + 2 * s + (2 * s + 2) ≤ 2 * a →
      ∀ R : Linkage Γ s, R.starts ⊆ F.cols.ends → R.ends ⊆ F.cols.starts →
        (∀ x, R.UsesVertex x → x ∉ fenceBox F s i j) →
        HasButterflyMinor (F.withReturns fun l ↦ (R.paths l).toDirWalk)
          (CylindricalGrid t)) := by
  have size := (max_le_iff.mp hs).1
  constructor
  · rintro F W cong ⟨ends, ib, ia, out⟩
    exact closingAFence_aux_close ht size F 0 0 (by omega) (by omega)
      W ends ib ia cong (Or.inl out)
  · intro a b F i j width _ _ height R bs ts clean
    have disj : CongestionAtMost (fun k ↦ (R.paths k).toDirWalk) 1 :=
      fun x ↦ onePath R id Function.injective_id x
    refine closingAFence_aux_close ht size F i j (by omega) width
      (fun k ↦ (R.paths k).toDirWalk) ?_ ?_ ?_ (fun x ↦ (disj x).trans (by decide))
      (Or.inr ⟨fun x ↦ (disj x).trans (by decide), fun k x hx ↦ clean x ⟨k, hx⟩⟩)
    · intro k
      exact ⟨bs (Finset.mem_image_of_mem _ (Finset.mem_univ k)),
        ts (Finset.mem_image_of_mem _ (Finset.mem_univ k))⟩
    · intro k l he
      change (R.paths k).start = (R.paths l).start at he
      exact unique_row R (start_mem _) (show (R.paths k).start ∈ _ by rw [he]; exact start_mem _)
    · intro k l he
      change (R.paths k).finish = (R.paths l).finish at he
      exact unique_row R (finish_mem _) (show (R.paths k).finish ∈ _ by rw [he]; exact finish_mem _)

end

/-- Lemma H.5 (Fences with well-linked ends). For a (3n,3n)-fence with well-linked
ends, there is a linkage of order n from the last n bottoms to the first n tops whose
union with the fence has the cylindrical grid of order k as a butterfly minor.
The fence has 6n rows. -/
theorem fencesWithWellLinkedEnds (k : ℕ) (hk : 1 ≤ k) :
    ∃ n : ℕ, 1 ≤ n ∧ ∀ (V : Type u) [Fintype V] [DecidableEq V] (Γ : Digraph V)
      (F : AlternatingFence Γ (6 * n) (3 * n)),
      WellLinked Γ (F.cols.starts ∪ F.cols.ends) →
      ∃ R : Linkage Γ n, FullReturn F R ∧
        HasButterflyMinor (F.withReturns fun i ↦ (R.paths i).toDirWalk) (CylindricalGrid k) := by
  obtain ⟨_, _, _, _, _, n, _, _, _, hn, close⟩ := LinkedFence.explicit.{u} k hk
  refine ⟨n, hn, ?_⟩
  intro V _ _ Γ F linked
  obtain ⟨R, full, minor, _⟩ := close V Γ F linked
  exact ⟨R, full, minor⟩

/-- Lemma H.6 (Returns between the outer thirds). A (3p,c)-fence and any linkage of
order at least m from the last third of the bottoms to the first third of the tops
contain the cylindrical grid of order k as a butterfly minor when p ≥ m.
The fence has 6p rows. The linkage may meet it anywhere. -/
theorem returnsBetweenTheOuterThirds (k : ℕ) (hk : 1 ≤ k) :
    ∃ m : ℕ, 1 ≤ m ∧ ∀ (V : Type u) [Fintype V] (Γ : Digraph V)
      (p c r : ℕ), m ≤ p → 1 ≤ c → m ≤ r →
      ∀ (F : AlternatingFence Γ (6 * p) c) (R : Linkage Γ r), OuterThirdReturns F R →
        HasButterflyMinor (F.withReturns fun i ↦ (R.paths i).toDirWalk) (CylindricalGrid k) := by
  classical
  obtain ⟨m, _, hm, close⟩ := OuterReturns.explicit.{u} k hk
  refine ⟨m, hm, ?_⟩
  intro V _ Γ p c r hp _ hr F R outer
  exact close V Γ p c r hp hr F R outer

/-- Lemma H.7 (From grids to walls). A butterfly minor isomorphic to the cylindrical
grid of order 2q gives a subdivision of the elementary cylindrical wall of order q. -/
theorem fromGridsToWalls {V : Type u} [Finite V] (Γ : Digraph V) (q : ℕ) (_hq : 2 ≤ q)
    (h : HasButterflyMinor Γ (CylindricalGrid (2 * q))) :
    Nonempty (WallSubdivision Γ q) := by
  exact wallOfDoubledMinor h

section

open Elementary

/-- A bound at height a with initial value max 128 q. The elementary tower
adds two to its argument at height zero. -/
private structure denseIntersectionsGiveAWall_aux_bound (q x a : ℕ) : Prop where
  le : x ≤ Elementary.tower a (max 128 q - 2)

namespace denseIntersectionsGiveAWall_aux_bound

local notation "B" => denseIntersectionsGiveAWall_aux_bound

variable {q x y a b : ℕ}

private theorem value (q a : ℕ) : Elementary.tower a (max 128 q - 2) = SignedCycles.tow a (max 128 q) := by
  induction a with
  | zero => rw [Elementary.tower]; change _ = max 128 q; omega
  | succ a ih =>
    rw [Elementary.tower, ih]
    exact (Function.iterate_succ_apply' (fun n : ℕ ↦ 2 ^ n) _ _).symm

private theorem base (q : ℕ) : B q q 0 := ⟨by rw [Elementary.tower]; omega⟩

private theorem c (q n : ℕ) (hn : n ≤ 128 := by decide) : B q n 0 :=
  ⟨by rw [Elementary.tower]; omega⟩

private theorem lift (h : B q x a) (e : a ≤ b) : B q x b :=
  ⟨h.le.trans (tower_height e _)⟩

private theorem mono (h : B q x a) (e : y ≤ x) : B q y a := ⟨e.trans h.le⟩

private theorem mx (h : B q x a) (g : B q y b) : B q (max x y) (max a b) :=
  ⟨max_le (h.lift (le_max_left ..)).le (g.lift (le_max_right ..)).le⟩

private theorem add (h : B q x a) (g : B q y b) : B q (x+y) (max a b+1) :=
  ⟨(Nat.add_le_add (h.lift (le_max_left ..)).le (g.lift (le_max_right ..)).le).trans
    (twice _)⟩

private theorem mul (h : B q x a) (g : B q y b) : B q (x*y) (max a b+2) :=
  ⟨(Nat.mul_le_mul (h.lift (le_max_left ..)).le (g.lift (le_max_right ..)).le).trans
    (Elementary.square _ _)⟩

private theorem pow (h : B q x a) (g : B q y b) : B q (x^y) (max a b+3) :=
  ⟨power _ _ (h.lift (le_max_left ..)).le (g.lift (le_max_right ..)).le⟩

private theorem sub (h : B q x a) (n : ℕ) : B q (x-n) a := h.mono (Nat.sub_le ..)

private theorem fact (h : B q x a) : B q x.factorial (a+3) := by
  simpa only [max_self] using (h.pow h).mono (Nat.factorial_le_pow x)

private theorem choose (h : B q x a) (n : ℕ) : B q (x.choose n) (a+3) := by
  simpa only [zero_le, max_eq_right] using ((c q 2).pow h).mono (Nat.choose_le_two_pow x n)

private theorem pairs (h : B q x a) (g : B q y b) : B q (Elementary.pairs x y) (max a b+6) :=
  ((h.add (c q 1)).pow ((h.mul g).add (c q 1))).lift (by omega)

private theorem thin (h : B q x a) (g : B q y b) : B q (Elementary.thin x y) (max a b+7) :=
  ((c q 4).pairs ((h.mx g).add (c q 1))).lift (by omega)

private theorem comparisons {z d : ℕ} (h : B q x a) (g : B q y b) (k : B q z d) :
    B q (Elementary.comparisons x y z) (max (max a b) d+12) :=
  (k.mx ((((c q 3).pow h).pow h).pairs g)).lift (by omega)

private theorem gridSample (h : B q x a) : B q (Elementary.gridSample x) (a+18) := by
  have g := h.sub 1
  exact ((h.mul ((g.thin (g.thin h)).add (c q 1))).add (c q 1)).lift (by omega)

private theorem gridCols (h : B q x a) : B q (Elementary.gridCols x) (a+29) := by
  have n := h.gridSample
  have r := (((n.pow h).mul (((c q 2).pow n).pow n)).mul
    ((h.mul (h.add (c q 1))).mul (((c q 2).mul n).add (c q 1)))).add (c q 2)
  exact r.lift (by omega)

private theorem gridRows (h : B q x a) : B q (Elementary.gridRows x) (a+35) :=
  ((h.gridCols.fact.mul h.gridSample).add (c q 2)).lift (by omega)

private theorem fence (h : B q x a) : B q (Elementary.fence x) (a+9) := by
  have r := ((h.sub 1).mul (((c q 2).mul h).sub 1)).add (c q 1)
  exact ((((c q 11).mul r).add (((c q 10).mul h).add (c q 2))).add (c q 4)).lift (by omega)

/-- Keep the heights of the two grid dimensions and the fence size separate
when bounding the sampling and spacing constants. -/
private theorem linked {z : ℕ} (u : B q x 49) (w : B q y 43) (p : B q z 11) :
    B q (Elementary.linked x y z) 97 := by
  have one := c q 1
  have two := c q 2
  have four := c q 4
  have deg := (two.mul u).mul (w.add p)
  have g := deg.add (u.add p)
  have r := g.add (((two.mul p).add two).mul p)
  have N := (((two.mul w).mul ((u.add p).choose x)).mul ((u.add p).choose z))
  have len := (c q 3).mx ((((two.mul w).mul r).add u).mx
    ((w.mul ((two.mul r).add one)).add p))
  have h := (deg.comparisons len (u.add p)).mul (two.pow g)
  have height := (p.add one).mul ((two.mul p).add (c q 8))
  have width := (h.add two).mx ((r.add one).mul p)
  have e := (two.mul ((two.mul N).add four)).mul r
  have gap := ((two.mul ((two.mul r).add four)).add one).add ((e.add one).mul (height.add four))
  have total := ((r.add one).add ((e.add one).mul width)).add (((two.mul N).add four).mul gap)
  exact total.lift (by decide)

private theorem linkSize (h : B q x 2) : B q (Elementary.linkSize x) 97 := by
  have d := (h.fence.add (c q 1)).mul (h.fence.add (c q 1))
  exact d.gridRows.linked d.gridCols h.fence

private theorem returns (h : B q x 0) : B q (Elementary.returns x) 101 :=
  ((c q 7).mul ((c q 12).mul (((c q 2).mul h).linkSize))).lift (by omega)

private theorem traverseRows (h : B q x a) : B q (Elementary.traverseRows x) (a+21) := by
  have t := (h.add (c q 1)).mul (h.add (c q 1))
  exact ((t.mul ((t.thin (t.thin t)).add (c q 1))).add (c q 1)).lift (by omega)

private theorem traverseCols (h : B q x a) : B q (Elementary.traverseCols x) (a+30) := by
  have t := (h.add (c q 1)).mul (h.add (c q 1))
  have n := h.traverseRows
  exact (((((c q 2).pow n).pow n).mul
    ((t.mul (t.add (c q 1))).mul (((c q 2).mul n).add (c q 1)))).add (c q 1)).lift (by omega)

/-- The reserves lie on either side of the selected traversals.
The last comparison selects the columns used to obtain those traversals. -/
private theorem contacts (q : ℕ) : B q (contactRows q) 153 ∧ B q (contactCols q) 153 := by
  have p := (base q).returns
  have r := ((c q 3).mul p).traverseRows
  have w := (p.add (((c q 3).mul p).traverseCols)).add p
  have z := (c q 2).mul (r.mul w)
  have cols := (((c q 3).mul w).add r).add (c q 3)
  have k := (z.comparisons cols (c q 1)).mul (((c q 2).mul z).add (c q 1))
  exact ⟨z.lift (by decide), k.lift (by decide)⟩

end denseIntersectionsGiveAWall_aux_bound

private theorem denseIntersectionsGiveAWall_aux_contacts (q : ℕ) :
    max (contactRows q) (contactCols q) ≤ SignedCycles.tow 216 (max 128 q) := by
  rw [← denseIntersectionsGiveAWall_aux_bound.value]
  obtain ⟨z, k⟩ := denseIntersectionsGiveAWall_aux_bound.contacts q
  exact ((z.mx k).lift (by decide : max 153 153 ≤ 216)).le

end

/-- Lemma H.8 (Dense intersections give a wall). Suppose Q is anchored at a well-linked
set and P is minimal relative to Q. If z paths of P all meet the same ξp or more paths
of Q, there is a subdivision of the elementary cylindrical wall of order q. -/
theorem denseIntersectionsGiveAWall (q : ℕ) (hq : 2 ≤ q) :
    ∃ z ξ : ℕ, 1 ≤ z ∧ 1 ≤ ξ ∧ max z ξ ≤ SignedCycles.tow 216 (max 128 q) ∧
      ∀ (V : Type u) [Fintype V] [DecidableEq V] (Γ : Digraph V)
        (𝒳 : Finset V) (p r : ℕ) (Q : Linkage Γ r) (P : Linkage Γ p),
        WellLinked Γ 𝒳 → AnchoredAt Q 𝒳 → 1 ≤ p → RelMinimal P Q.arcGraph →
        CommonContacts P Q z (ξ * p) → Nonempty (WallSubdivision Γ q) := by
  obtain ⟨z, ξ, ez, eξ, hz, hξ, wall⟩ := LinkageWall.explicit.{u} q hq
  refine ⟨z, ξ, hz, hξ, ?_, ?_⟩
  · rw [ez, eξ]
    exact denseIntersectionsGiveAWall_aux_contacts q
  intro V _ _ Γ X p r Q P linked anchored hp minimal common
  have keep : ∀ x y, x ≠ y → Γ.Adj x y → (gridLoopless Γ).val.Adj x y :=
    fun _ _ ne e ↦ ⟨e, ne⟩
  have w := wall V (gridLoopless Γ) X p r (transferGridLinkage keep P)
    (transferGridLinkage keep Q) hp (transferWellLinked keep linked)
    (transferAnchored keep anchored) minimal common
  exact w.map fun W ↦ W.map (Function.Embedding.refl V) fun e ↦ e.1

section

open Elementary denseIntersectionsGiveAWall_aux_bound
local notation "B" => denseIntersectionsGiveAWall_aux_bound

/-- The two route selections use the number of wall arcs and the number of
terminal cycles, respectively. Only the height bounds on z and ξ are needed. -/
private theorem brambleDichotomy_aux_hitting (q z ξ : ℕ)
    (hz : B q z 216) (hk : B q ξ 216) : B q (Elementary.hitting q z ξ) 320 := by
  have routes {x a : ℕ} (ht : B q x a) : B q (Elementary.routes z ξ x) (max 216 a + 13) := by
    have m := (((c q 4).mul hz).add (c q 2)).mul ((c q 1).add (hk.mul ((c q 4).pow hz)))
    have r := ht.sub 1
    exact ((m.pow r).mul r.fact).lift (by omega)
  have inter {p t a b : ℕ} (hp : B q p a) (ht : B q t b) :
      B q (BrambleWall.intersectionBound z ξ p (1 / (2 * (t : ℝ)))) (max 216 (max a b) + 7) := by
    rw [Elementary.intersection]
    exact ((hk.mul hp).mul (((c q 4).mul ht).pow hz)).lift (by omega)
  have stride {x y a b : ℕ} (hn : B q x a) (hm : B q y b) :
      B q (Elementary.stride z x y) (max 216 (max a b) + 6) :=
    ((c q 1).add ((((c q 4).mul hz).mul hn).add hm)).lift (by omega)
  have h := base q
  have one := c q 1
  have two := c q 2
  have v := ((h.mul (two.mul h)).mul two).mono (vertex_count q)
  have e := (v.mul v).mono (arc_count q)
  have a := stride v ((two.mul ((two.mul e).add one)).mul (routes e))
  have m := (v.add ((v.pow (c q 3)).mul (inter a v))).add one
  have p := stride m (two.mul (routes m))
  have b := inter p m
  have u := (m.add ((m.pow two).mul b)).add one
  have d := one.add (u.mul ((two.mul p).add ((b.add one).mul a)))
  exact ((two.mul d).mul (d.add one)).lift (by decide)

end

/-- Lemma H.9 (Bramble dichotomy). A sufficiently large intersecting bramble forces a
wall subdivision or a well-linked set with an anchored linkage Q and a linkage P minimal
relative to Q for which z paths of P all meet at least ξp common paths of Q. -/
theorem brambleDichotomy (q z ξ : ℕ) (hq : 2 ≤ q) (hz : 1 ≤ z) (hξ : 1 ≤ ξ) :
    ∃ T : ℕ, (max z ξ ≤ SignedCycles.tow 216 (max 128 q) →
        T ≤ SignedCycles.tow 500 (max 128 q)) ∧
      ∀ (V : Type u) [Fintype V] [DecidableEq V] (Γ : Digraph V)
        (ℬ : Finset (Finset V)), SimpleIsIntersectingBramble Γ ℬ → SimpleHittingNumberGe ℬ T →
        Nonempty (WallSubdivision Γ q) ∨
        ∃ (𝒳 : Finset V) (p r : ℕ) (Q : Linkage Γ r) (P : Linkage Γ p),
          WellLinked Γ 𝒳 ∧ AnchoredAt Q 𝒳 ∧ 1 ≤ p ∧ RelMinimal P Q.arcGraph ∧
          CommonContacts P Q z (ξ * p) := by
  obtain ⟨T, eT, _, dichotomy⟩ := BrambleWall.explicit.{u} q z ξ hq hz hξ
  refine ⟨T, ?_, ?_⟩
  · intro bound
    rw [← denseIntersectionsGiveAWall_aux_bound.value] at bound
    rw [eT, ← denseIntersectionsGiveAWall_aux_bound.value]
    obtain ⟨bz, bξ⟩ := max_le_iff.mp bound
    exact ((brambleDichotomy_aux_hitting q z ξ ⟨bz⟩ ⟨bξ⟩).lift (by decide : 320 ≤ 500)).le
  intro V _ _ Γ ℬ bramble order
  have hb : SimpleIsIntersectingBramble (gridLoopless Γ).val ℬ := by
    refine ⟨fun B hB ↦ ⟨(bramble.1 B hB).1, ?_⟩, bramble.2⟩
    intro x hx y hy
    obtain ⟨P, start, finish, inside⟩ := (bramble.1 B hB).2 x hx y hy
    exact ⟨transferGridPath (fun _ _ ne e ↦ ⟨e, ne⟩) P, start, finish, inside⟩
  rcases dichotomy V (gridLoopless Γ) ℬ hb order with w | ⟨X, p, r, P, Q, hp, hw, ha, hm, hc⟩
  · exact Or.inl (w.map fun W ↦ W.map (Function.Embedding.refl V) fun e ↦ e.1)
  · have keep : ∀ x y, x ≠ y → (gridLoopless Γ).val.Adj x y → Γ.Adj x y :=
      fun _ _ _ e ↦ e.1
    exact Or.inr ⟨X, p, r, transferGridLinkage keep Q, transferGridLinkage keep P,
      transferWellLinked keep hw, transferAnchored keep ha, hp, hm, hc⟩

end GroupOptimization.DeltaModularIP
