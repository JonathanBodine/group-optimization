module

public import GroupOptimization.Elementary.Outer
public import GroupOptimization.Elementary.Traversal
public import GroupOptimization.Statements.LinkageWall
import all GroupOptimization.EP.MinimalLinkageWall
import all GroupOptimization.Digraph.OrderedTraversalFence

/-!
# The LinkageWall contact constants

Keep the witnesses from the sample and traversal steps of
GroupOptimization.EP.MinimalLinkageWall. The two small-interval alternatives and the
butterfly wall lifting are imported unchanged. We state the contact
conclusion only, since the other LinkageWall conclusions use no size parameter.
-/

namespace GroupOptimization.Elementary

@[expose] public section

def returns (q : ℕ) := 7*(12*linkSize (2*q))

def rows (n : ℕ) := traverseRows (3*n)

def reserve (n : ℕ) := n + traverseCols (3*n) + n

def contactRows (q : ℕ) :=
  let n := returns q
  2*(rows n * reserve n)

def contactCols (q : ℕ) :=
  let n := returns q
  let z := contactRows q
  comparisons z (3*reserve n + rows n + 3) 1 * (2*z+1)

namespace Small

variable {α : Type*} {s f : α → ℕ}

theorem returns (h : Small s f) : Small s (fun i ↦ Elementary.returns (f i)) :=
  (const 7).mul ((const 12).mul (((const 2).mul h).linkSize))

theorem rows (h : Small s f) : Small s (fun i ↦ Elementary.rows (f i)) :=
  ((const 3).mul h).traverseRows

theorem reserve (h : Small s f) : Small s (fun i ↦ Elementary.reserve (f i)) :=
  (h.add (((const 3).mul h).traverseCols)).add h

theorem contactRows (h : Small s f) : Small s (fun i ↦ Elementary.contactRows (f i)) :=
  (const 2).mul (h.returns.rows.mul h.returns.reserve)

theorem contactCols (h : Small s f) : Small s (fun i ↦ Elementary.contactCols (f i)) :=
  have p := h.returns
  have z := h.contactRows
  have cols := (((const 3).mul p.reserve).add p.rows).add (const 3)
  (z.comparisons cols (const 1)).mul (((const 2).mul z).add (const 1))

end Small
end
end GroupOptimization.Elementary

namespace GroupOptimization.LinkageWall

open GroupOptimization.DirectedPaths GroupOptimization.FenceClosure
open GroupOptimization.FenceTraversals (OrderedTraversals IsContactHullFamily at_arc arc_adj arcs_le pos pos_get lookup
  infix_offset unique_row ordered_pos start_pos finish_pos start_mem finish_mem Hits extremePositions
  slice_exact restrictL sortFn)
open GroupOptimization.OrderedReturns (IsOrdering IsClip RamseySize)
open scoped Classical

universe u

open GroupOptimization.Elementary

private theorem sizedSample {rows cols : ℕ} (hcols : 3 ≤ cols) :
    ∃ K, K = comparisons (2*rows) cols 1 * (2*(2*rows)+1) ∧ 0 < K ∧ ∀ {V : Type u} [Fintype V] [DecidableEq V] {D : Digraph V} {p r : ℕ}
      (P : Linkage D p) (Q : Linkage D r) (b : V ⊕ V → ℤ), 1 ≤ p →
      IsOrdering P Q.arcGraph b → CommonContacts P Q (2*rows) (K*p) →
      Nonempty (Sample P Q b rows cols) := by
  classical
  let z := 2*rows
  let N := comparisons z cols 1
  obtain ⟨hN,ram⟩ := comparison z cols 1
  refine ⟨N*(2*z+1),rfl,Nat.mul_pos hN (by omega),?_⟩
  intro V _ _ D p r P Q b hp ord contacts
  obtain ⟨I,J,hI,hJ,met⟩ := contacts
  let row := I.orderEmbOfFin hI
  let col := J.orderEmbOfFin rfl
  have hit (i : Fin z) (j : Fin J.card) := met _ (I.orderEmbOfFin_mem hI i)
    _ (J.orderEmbOfFin_mem rfl j)
  choose x xr xc using hit
  let d := residualTime b
  let cuts j := Finset.univ.biUnion (fun i : Fin z ↦ residualCut b (d (x i j)))
  let bad (j l : Fin J.card) := ¬ (Q.paths (col l)).toDirWalk.Avoids (cuts j)
  have small (j) : (Finset.univ.filter (bad j)).card ≤ z*p := by
    apply (bad_paths (restrictL Q col.toEmbedding) (cuts j)).trans
    simpa only [Finset.card_univ,Fintype.card_fin] using
      Finset.card_biUnion_le_card_mul Finset.univ _ p (fun i _ ↦ (ord.2.2 (d (x i j))).1)
  have enough : N*(2*(z*p)+1) ≤ (Finset.univ : Finset (Fin J.card)).card := by
    simp only [Finset.card_univ,Fintype.card_fin]
    apply le_trans _ hJ
    rw [Nat.mul_assoc N (2*z+1) p,Nat.add_mul,Nat.one_mul,Nat.mul_assoc 2 z p]
    exact Nat.mul_le_mul_left _ (by omega)
  obtain ⟨B,_,hB,clean⟩ := independent bad _ N Finset.univ enough (fun j _ ↦ small j)
  let sel := B.orderEmbOfFin hB
  let times (i : Fin z) (j : Fin N) := d (x i (sel j))
  obtain ⟨pick,_,eq⟩ := ram (fun j l i k ↦ compare (times i j) (times k l))
  let f i (j : Fin cols) := times i (pick j)
  have hom : Homogeneous f := fun _ _ _ _ h h' i k ↦
    congrFun (congrFun ((eq _ _ h).trans (eq _ _ h').symm) i) k
  have inj (i) : Function.Injective (f i) := by
    intro j k same
    exact pick.injective (sel.injective (col.injective (same_column ord (xr i _) (xc i _)
      (xr i _) (xc i _) same)))
  obtain ⟨perm,inc,eh,mono⟩ := orient f (by omega) (m := rows) (by rfl) inj hom
  let src := perm.toEmbedding.trans (pick.toEmbedding.trans sel.toEmbedding)
  refine ⟨{ row := inc.trans row.toEmbedding, col := src.trans col.toEmbedding,
            mark := fun i j ↦ x (inc i) (src j), onRow := fun i j ↦ xr _ _,
            onCol := fun i j ↦ xc _ _, sorted := mono,
            homogeneous := fun _ _ _ _ h h' i k ↦ eh _ _ _ _ h h' (inc i) (inc k), cuts := ?_ }⟩
  intro i j l ne
  apply stable_of_avoids ord _ (fun arc ↦ ⟨col (src j),arc⟩)
  have miss := not_not.mp (clean (src l) (B.orderEmbOfFin_mem hB _) (src j)
    (B.orderEmbOfFin_mem hB _) (src.injective.ne ne.symm))
  intro v hv hc
  exact miss v hv (Finset.mem_biUnion.mpr ⟨inc i,Finset.mem_univ _,hc⟩)

private theorem sizedSelection (k w : ℕ) (hk : 0<k) (hw : 0<w) :
    ∃ z K : ℕ, z = 2*(k*w) ∧ K = comparisons z (colsNeeded k w) 1 * (2*z+1) ∧ 0<z ∧ 0<K ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V] {D : Digraph V} {p r : ℕ}
        (P : Linkage D p) (Q : Linkage D r), 1 ≤ p → RelMinimal P Q.arcGraph →
        CommonContacts P Q z (K*p) → Nonempty (Traversals Q k w) := by
  obtain ⟨K,eK,hK,build⟩ := sizedSample.{u} (rows := k*w) (cols := colsNeeded k w)
    (by dsimp [colsNeeded]; omega)
  refine ⟨2*(k*w),K,rfl,eK,Nat.mul_pos (by decide) (Nat.mul_pos hk hw),hK,?_⟩
  intro V _ _ D p r P Q hp minimal contacts
  obtain ⟨b,ord⟩ := residualOrdering D _ P Q.arcGraph (arcs_le _) minimal
  obtain ⟨S⟩ := build P Q b hp ord contacts
  rcases interval_choice hk hw (low S) (high S) (fun i ↦ (time_bounds S i (firstCol k w)).2) with
    ⟨pick,hs⟩ | ⟨pick,t,hs⟩
  · exact from_disjoint S ord pick hs
  · exact from_common S ord hk pick t hs

public theorem explicit (q : ℕ) (hq : 2 ≤ q) :
    ∃ z K : ℕ, z = contactRows q ∧ K = contactCols q ∧ 0 < z ∧ 0 < K ∧
      ∀ (V : Type u) [Fintype V] [DecidableEq V] (D : SimpleDigraph V)
        (A : Finset V) (p r : ℕ) (P : Linkage D.val p) (Q : Linkage D.val r),
        1 ≤ p → WellLinked D.val A → AnchoredAt Q A → RelMinimal P Q.arcGraph →
        CommonContacts P Q z (K * p) → Nonempty (WallSubdivision D.val q) := by
  obtain ⟨m,em,hm,grid⟩ := OuterReturns.explicit.{u} (2*q) (by omega)
  let n := 7*m
  obtain ⟨k,w,ek,ew,hk,hw,fence⟩ := FenceTraversals.explicit.{u} (3*n) (by dsimp [n]; omega)
  obtain ⟨z,K,ez,eK,hz,hK,select'⟩ := sizedSelection.{u} k (reserveCount n w) hk
    (by dsimp [reserveCount]; omega)
  have en : n = returns q := by rw [← show 7*m = n from rfl, em]; rfl
  have er : z = contactRows q := by rw [ez, ek, ew, en]; rfl
  have ec : K = contactCols q := by rw [eK, er, ek, ew, en]; rfl
  refine ⟨z,K,er,ec,hz,hK,?_⟩
  intro V _ _ D A p r P Q hp linked anc minimal contacts
  obtain ⟨T⟩ := select' P Q hp minimal contacts
  have setup := fence V D.val T.L (restrictL T.C (center n w).toEmbedding) (middle_ordered T)
  rw [show 2*(3*n) = 6*n by omega] at setup
  obtain ⟨H,hull,F,_,_,tops,bots⟩ := setup
  obtain ⟨R,outer⟩ := outer_returns (m := m) rfl anc linked T H hull F tops bots
  have minor := grid V D.val n (3*n) m (by dsimp [n]; omega) le_rfl F R outer
  obtain ⟨S⟩ := wallOfDoubledMinor minor
  exact ⟨S.map ⟨Subtype.val,Subtype.val_injective⟩ (by
    rintro x y ((e | e) | ⟨i,e⟩)
    · exact arcs_le F.rows e
    · exact arcs_le F.cols e
    · exact arc_adj e)⟩

end GroupOptimization.LinkageWall
