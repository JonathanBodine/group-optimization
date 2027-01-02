import GroupOptimization.DeltaModularIP.DeepDisksAndGraphicAmalgams.FlatDividingSubwalls.Stable
import GroupOptimization.DeltaModularIP.Shared.WallGraph.Ground
import GroupOptimization.DeltaModularIP.DeepDisksAndGraphicAmalgams.RegularPatchesHelpers

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared

section

open Binary Relations WallGraph Subdivision Grid GroupOptimization.DeltaModularIP.Shared.Wall Tracks
open scoped Classical




section

-- Retaining the channels lets the same assembly compute the branch
-- sets by first-contact reachability.
theorem flatDividingSubwalls_aux_crissWith {M V : Type} (a b : M → V) (p : ℕ)
    (R C : Fin p → Set V) (F : Requests p → Set V) {result : Prop}
    (make : let A := fun i ↦ (F (i,i) ∪ R i) ∪ C i
            (∀ i, Tied a b Set.univ (A i)) → Pairwise (fun i j ↦ Disjoint (A i) (A j)) →
            (∀ i, Contacts a b (F i) (A i.1) (A i.2)) →
            Pairwise (fun i j ↦ Disjoint (F i) (F j)) →
            (∀ i j, i.1 ≠ j → i.2 ≠ j → Disjoint (F i) (A j)) → result)
    (rowT : ∀ i, Tied a b Set.univ (R i)) (colT : ∀ i, Tied a b Set.univ (C i))
    (rows : Pairwise (fun i j ↦ Disjoint (R i) (R j)))
    (cols : Pairwise (fun i j ↦ Disjoint (C i) (C j)))
    (sep : ∀ i j, Disjoint (R i) (C j))
    (boxes : Pairwise (fun i j ↦ Disjoint (F i) (F j)))
    (connects : ∀ i, Contacts a b (F i) (R i.1) (C i.2))
    (rowMiss : ∀ i j, i.1 ≠ j → Disjoint (F i) (R j))
    (colMiss : ∀ i j, i.2 ≠ j → Disjoint (F i) (C j)) : result := by
  let U (i) := (F (i,i) ∪ R i) ∪ C i
  have held (i) : Tied a b Set.univ (U i) := by
    obtain ⟨t,hr,z,hz,hc⟩ := connects (i,i)
    exact (t.merge (rowT i) hr).merge (colT i) ⟨z,.inl hz,hc⟩
  apply make held
  · intro i j diff
    have ne : (i,i) ≠ (j,j) := fun e ↦ diff (congrArg Prod.fst e)
    simp only [U,Set.disjoint_union_left,Set.disjoint_union_right]
    exact ⟨⟨⟨⟨boxes ne,(rowMiss (j,j) _ diff.symm).symm⟩,(colMiss (j,j) _ diff.symm).symm⟩,
      ⟨⟨rowMiss (i,i) _ diff,rows diff⟩,(sep j i).symm⟩⟩,
      ⟨⟨colMiss (i,i) _ diff,sep i j⟩,cols diff⟩⟩
  · intro i
    obtain ⟨t,⟨x,hx,hr⟩,y,hy,hc⟩ := connects i
    exact ⟨t,⟨x,hx,.inl (.inr hr)⟩,y,hy,.inr hc⟩
  · exact boxes
  intro i j dr dc
  have ne : i ≠ (j,j) := fun e ↦ dr (congrArg Prod.fst e)
  exact Set.disjoint_union_right.mpr
    ⟨Set.disjoint_union_right.mpr ⟨boxes ne,rowMiss i j dr⟩,colMiss i j dc⟩

end

section

private theorem flatDividingSubwalls_aux_directSameIndex {p w : ℕ} {x : Fin p → ℕ} (arr : Lineup x w) {i j : Fin p}
    (left : x i ≤ x j + w + 3) (right : x j ≤ x i + w + 3) : i = j := by
  rcases lt_trichotomy i j with lt | eq | lt
  · have := arr.1 i j lt
    omega
  · exact eq
  have := arr.1 j i lt
  omega

theorem flatDividingSubwalls_aux_arrayWith (touch : (
    open GroupOptimization.DeltaModularIP.Shared.WallGraph in
    open Finset Matrix Module Function Cap Saturation in
    open WallRegion Clique Compass in
    open Interior in
    ∀ {M V : Type} (a b : M → V) (X : Set M) (h : ℕ) (W : Drawing a b X h)
      (E E' : Set V) (x y u v w : ℕ) (A B F A' B' F' : Set V),
      Cell W E x y w A B F → Cell W E' u v w A' B' F' →
      (u = x+w+4 → v = y → (A ∩ A').Nonempty) ∧
      (v = y+w+4 → u = x → (B ∩ B').Nonempty))) (link : (
    open GroupOptimization.DeltaModularIP.Shared.WallGraph in
    open Finset Matrix Module Function Cap Saturation in
    open WallRegion Clique Compass in
    open Interior in
    ∀ {M V : Type} (a b : M → V) (p : ℕ) (R : Fin p → Set V),
      (∀ i, Tied a b Set.univ (R i)) →
      (∀ i j : Fin p, i.val + 1 = j.val → (R i ∩ R j).Nonempty) →
        Tied a b Set.univ (⋃ i, R i)))
    {M V : Type} (a b : M → V) (X : Set M) (h : ℕ) (W : Drawing a b X h)
    (p w : ℕ) (x y : Fin p → ℕ) (E : Requests p → Set V)
    (cols : Lineup x w) (rows : Lineup y w) (off : Pairwise (fun i j ↦ Disjoint (E i) (E j)))
    (A B F : Requests p → Set V)
    (cell : ∀ i, Cell W (E i) (x i.2) (y i.1) w (A i) (B i) (F i)) {result : Prop}
    (make :
      let R := fun i ↦ ⋃ j, A (i,j)
      let C := fun j ↦ ⋃ i, B (i,j)
      (∀ i, Tied a b Set.univ (R i)) → (∀ i, Tied a b Set.univ (C i)) →
      Pairwise (fun i j ↦ Disjoint (R i) (R j)) → Pairwise (fun i j ↦ Disjoint (C i) (C j)) →
      (∀ i j, Disjoint (R i) (C j)) → Pairwise (fun i j ↦ Disjoint (F i) (F j)) →
      (∀ i, Contacts a b (F i) (R i.1) (C i.2)) →
      (∀ i j, i.1 ≠ j → Disjoint (F i) (R j)) →
      (∀ i j, i.2 ≠ j → Disjoint (F i) (C j)) → result) : result := by
  let R (i : Fin p) := ⋃ j, A (i,j)
  let C (j : Fin p) := ⋃ i, B (i,j)
  have common (i j : Requests p) (v : V) (hi : v ∈ A i ∪ B i) (hj : v ∈ A j ∪ B j) :
      i = j ∨ v ∈ Set.range W.nodes := by
    by_cases eq : i = j
    · exact .inl eq
    right
    by_contra outside
    exact Set.disjoint_left.mp (off eq) (((cell i).support hi).resolve_left outside)
      (((cell j).support hj).resolve_left outside)
  have rowRow (i j : Requests p) (v : V) (hi : v ∈ A i) (hj : v ∈ A j) : i.1 = j.1 := by
    rcases common i j v (.inl hi) (.inl hj) with rfl | ⟨z, rfl⟩
    · rfl
    have l := (cell i).rowSpan z hi
    have r := (cell j).rowSpan z hj
    apply flatDividingSubwalls_aux_directSameIndex rows <;> omega
  have colCol (i j : Requests p) (v : V) (hi : v ∈ B i) (hj : v ∈ B j) : i.2 = j.2 := by
    rcases common i j v (.inr hi) (.inr hj) with rfl | ⟨z, rfl⟩
    · rfl
    have l := (cell i).colSpan z hi
    have r := (cell j).colSpan z hj
    apply flatDividingSubwalls_aux_directSameIndex cols <;> omega
  have rowCol (i j : Requests p) (v : V) (hi : v ∈ A i) (hj : v ∈ B j) : False := by
    have eq : i = j := by
      rcases common i j v (.inl hi) (.inr hj) with eq | ⟨z, rfl⟩
      · exact eq
      have l := (cell i).rowSpan z hi
      have r := (cell j).colSpan z hj
      exact Prod.ext (flatDividingSubwalls_aux_directSameIndex rows (by omega) (by omega)) (flatDividingSubwalls_aux_directSameIndex cols (by omega) (by omega))
    subst j
    exact Set.disjoint_left.mp (cell i).separate hi hj
  refine make ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i
    apply link a b p (fun j ↦ A (i,j)) (fun j ↦ (cell (i,j)).across)
    intro j k next
    exact (touch a b X h W _ _ _ _ _ _ _ _ _ _ _ _ _
      (cell (i,j)) (cell (i,k))).1 (cols.2 j k next) rfl
  · intro j
    apply link a b p (fun i ↦ B (i,j)) (fun i ↦ (cell (i,j)).along)
    intro i k next
    exact (touch a b X h W _ _ _ _ _ _ _ _ _ _ _ _ _
      (cell (i,j)) (cell (k,j))).2 (rows.2 i k next) rfl
  · intro i j ne
    refine Set.disjoint_left.mpr fun v hv hv' ↦ ?_
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hv
    obtain ⟨l, hl⟩ := Set.mem_iUnion.mp hv'
    exact ne (rowRow (i,k) (j,l) v hk hl)
  · intro i j ne
    refine Set.disjoint_left.mpr fun v hv hv' ↦ ?_
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hv
    obtain ⟨l, hl⟩ := Set.mem_iUnion.mp hv'
    exact ne (colCol (k,i) (l,j) v hk hl)
  · intro i j
    refine Set.disjoint_left.mpr fun v hv hv' ↦ ?_
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hv
    obtain ⟨l, hl⟩ := Set.mem_iUnion.mp hv'
    exact rowCol (i,k) (l,j) v hk hl
  · intro i j ne
    refine Set.disjoint_left.mpr fun v hv hv' ↦ ?_
    obtain ⟨z, rfl⟩ := (cell i).ordinary hv
    have l := (cell i).bounds z hv
    have r := (cell j).bounds z hv'
    simp only [rect, Perimeter.box, Set.mem_ofPred_eq] at l r
    exact ne (Prod.ext (flatDividingSubwalls_aux_directSameIndex rows (by omega) (by omega)) (flatDividingSubwalls_aux_directSameIndex cols (by omega) (by omega)))
  · intro i
    obtain ⟨tied, ⟨u, uf, ua⟩, ⟨v, vf, vb⟩⟩ := (cell i).joins
    exact ⟨tied, ⟨u, uf, Set.mem_iUnion.mpr ⟨i.2, ua⟩⟩,
      ⟨v, vf, Set.mem_iUnion.mpr ⟨i.1, vb⟩⟩⟩
  · intro i j ne
    refine Set.disjoint_left.mpr fun v hv hv' ↦ ?_
    obtain ⟨z, rfl⟩ := (cell i).ordinary hv
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hv'
    have l := (cell i).bounds z hv
    have r := (cell (j,k)).rowSpan z hk
    dsimp only at r
    simp only [rect, Perimeter.box, Set.mem_ofPred_eq] at l
    exact ne (flatDividingSubwalls_aux_directSameIndex rows (by omega) (by omega))
  intro i j ne
  refine Set.disjoint_left.mpr fun v hv hv' ↦ ?_
  obtain ⟨z, rfl⟩ := (cell i).ordinary hv
  obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hv'
  have l := (cell i).bounds z hv
  have r := (cell (k,j)).colSpan z hk
  dsimp only at r
  simp only [rect, Perimeter.box, Set.mem_ofPred_eq] at l
  exact ne (flatDividingSubwalls_aux_directSameIndex cols (by omega) (by omega))

end


end

section

open Binary Relations WallGraph Subdivision Grid GroupOptimization.DeltaModularIP.Shared.Wall Tracks
open scoped Classical

/-!
Extend the WallGraph coordinate and connectivity proofs to order three
(height two). The wall interior still contains column 3 on row 2.
-/

private def flatDividingSubwalls_aux_ShortCorners : Prop :=
  ∀ h, 3 ≤ h → h%2 = 1 →
    (∀ i, ∃! v, corner h i v) ∧
    (∀ i v, corner h i v → rimSite v) ∧
    (∀ i j v, corner h i v → corner h j v → i = j)

private def flatDividingSubwalls_aux_ShortTranslate : Prop :=
  ∀ {M V : Type} (a b : M → V) (X : Set M) (h : ℕ) (W : Drawing a b X h)
    (g i j : ℕ), 3 ≤ g → g%2 = 1 → 1 ≤ i → 1 ≤ j → i+2*g < 2*h → j+g < h →
      (i+j)%2 = 0 → ∃ R : Drawing a b X g, Aligned W R i j

private def flatDividingSubwalls_aux_ShortTestRange : Prop :=
  ∀ {M V : Type} (a b : M → V) (X : Set M) (h g i j : ℕ) (W : Drawing a b X h)
    (R : Drawing a b X g), 3 ≤ g → g%2 = 1 → Aligned W R i j →
      Set.range R.nodes = cloth W (test h i j g)

private def flatDividingSubwalls_aux_ShortCoreAnchors : Prop :=
  ∀ {M V : Type} (a b : M → V) (X : Set M) (h g i j : ℕ) (W : Drawing a b X h)
    (R : Drawing a b X g), 3 ≤ g → g%2 = 1 → Aligned W R i j →
      core R ⊆ pad W (centerBox h i j g)

private def flatDividingSubwalls_aux_ShortTestEnds : Prop :=
  ∀ {M V : Type} (a b : M → V) (X : Set M) (h g i j : ℕ) (W : Drawing a b X h)
    (R : Drawing a b X g), 3 ≤ g → g%2 = 1 → Aligned W R i j →
    ∀ k v, endPoint R k v ↔ ∃ u : Site h, W.nodes (.inl u) = v ∧
      col u = i + ![2,2*g,2*g-1,1] k ∧ Tracks.row u = j + ![1,1,g,g] k

section

private theorem flatDividingSubwalls_aux_shortCorners : flatDividingSubwalls_aux_ShortCorners := by
  intro h high odd
  refine ⟨?_, ?_, ?_⟩
  · intro i
    have ok : Point h (![2,2*h,2*h-1,1] i) (![1,1,h,h] i) := by
      fin_cases i <;> simp [Point, odd] <;> omega
    obtain ⟨v, x, y⟩ := (wallPoints h).2.1 _ _ ok
    refine ⟨v, ⟨x, y⟩, ?_⟩
    rintro w ⟨u, z⟩
    exact (wallPoints h).2.2 w v (u.trans x.symm) (z.trans y.symm)
  · intro i v hv
    fin_cases i <;> simp [corner, rimSite] at hv ⊢ <;> omega
  intro i j v hi hj
  fin_cases i <;> fin_cases j <;> simp [corner] at hi hj ⊢ <;> omega

end



section

open WallRegion

variable {g h i j : ℕ} {p : Site g → Site h} {l : Link g → Link h}
    {D : Link h → ℕ} {M V : Type} {a b : M → V} {X : Set M}

private theorem flatDividingSubwalls_aux_shortNeighbor_inside (place : Placed i j p l) {u : Site g} (inner : ¬ rimSite u)
    {v : Site h} (near : far 1 (p u) v) : v ∈ Set.range p := by
  have bounds := (wallPoints g).1 u
  have inside : Point g (col v - i) (Tracks.row v - j) := by
    unfold far within close at near
    rw [place.column,place.level] at near
    unfold rimSite at inner
    unfold Point at bounds ⊢
    split <;> omega
  obtain ⟨w,x,y⟩ := (wallPoints g).2.1 _ _ inside
  refine ⟨w,(wallPoints h).2.2 _ _ ?_ ?_⟩
  · rw [place.column,x]
    unfold Point at inside
    omega
  rw [place.level,y]
  unfold Point at inside
  omega

private def flatDividingSubwalls_aux_ShortOnLink (e : Link h) : Tracks.Mark D → Prop :=
  Sum.elim (fun v ↦ lo h e = v ∨ hi h e = v) (fun k ↦ k.1 = e)

private theorem flatDividingSubwalls_aux_shortOn_link (k : Steps D) :
    flatDividingSubwalls_aux_ShortOnLink k.1 (source (lo h) D k) ∧ flatDividingSubwalls_aux_ShortOnLink k.1 (target (hi h) D k) := by
  constructor
  · unfold source
    cases k.2 using Fin.cases <;> simp [flatDividingSubwalls_aux_ShortOnLink]
  unfold target
  cases k.2 using Fin.lastCases <;> simp [flatDividingSubwalls_aux_ShortOnLink]

private theorem flatDividingSubwalls_aux_shortLink_inside (place : Placed i j p l) {e : Link h}
    {v : Tracks.Mark (D ∘ l)} (inner : v ∉ rim (D ∘ l))
    (on : flatDividingSubwalls_aux_ShortOnLink e (node D p l v)) : e ∈ Set.range l := by
  rcases v with u|⟨f,k⟩
  · change ¬ rimSite u at inner
    change lo h e = p u ∨ hi h e = p u at on
    have near := (wallSteps h _ _).mp ⟨e,rfl,rfl⟩
    apply (fill _ _ _ _ p l place).2
    · apply flatDividingSubwalls_aux_shortNeighbor_inside place inner
      rcases on with eq|eq <;> rw [← eq] <;> unfold far within close <;> omega
    apply flatDividingSubwalls_aux_shortNeighbor_inside place inner
    rcases on with eq|eq <;> rw [← eq] <;> unfold far within close <;> omega
  exact ⟨f,on⟩

private theorem flatDividingSubwalls_aux_shortStep_inside (place : Placed i j p l) (W : Drawing a b X h)
    (k : Steps W.d) (v : Tracks.Mark (W.d ∘ l)) (inner : v ∉ rim (W.d ∘ l))
    (atNode : W.nodes (node W.d p l v) = a (W.steps k) ∨
      W.nodes (node W.d p l v) = b (W.steps k)) :
    k ∈ Set.range (step W.d l) := by
  have on : flatDividingSubwalls_aux_ShortOnLink k.1 (node W.d p l v) := by
    obtain ⟨src,tgt⟩ := flatDividingSubwalls_aux_shortOn_link k
    rcases W.reads k with ⟨left,right⟩ | ⟨right,left⟩ <;>
      rcases atNode with eq|eq <;> first | rw [left] at eq | rw [right] at eq
    all_goals rwa [W.vertices eq]
  have inc := flatDividingSubwalls_aux_shortLink_inside place inner on
  rcases k with ⟨e,n⟩
  change e ∈ Set.range l at inc
  obtain ⟨f,rfl⟩ := inc
  exact ⟨⟨f,n⟩,rfl⟩

theorem flatDividingSubwalls_aux_shortTranslate : flatDividingSubwalls_aux_ShortTranslate := by
  intro M V a b X h W g i j _ _ left bottom right top parity
  obtain ⟨p,l,placed⟩ := place h g i j left bottom right top parity
  obtain ⟨steps,nodes,src,tgt,_⟩ := WallRegion.restrict h g i j W.d p l placed
  let R : Drawing a b X g := {
    d := W.d ∘ l
    nodes := W.nodes ∘ node W.d p l
    steps := W.steps ∘ step W.d l
    vertices := W.vertices.comp nodes
    edges := W.edges.comp steps
    sub := fun k ↦ W.sub _
    reads := by
      intro k
      have read := W.reads (step W.d l k)
      rw [src,tgt] at read
      exact read }
  refine ⟨R,?_,?_,?_,?_,⟨p,l,placed,rfl,rfl,rfl,fun _ ↦ rfl⟩,?_⟩
  · rintro _ ⟨v,rfl⟩
    exact ⟨node W.d p l v,rfl⟩
  · rintro _ ⟨k,rfl⟩
    exact ⟨step W.d l k,rfl⟩
  · exact fun u ↦ ⟨p u,placed.column u,placed.level u,rfl⟩
  · intro e
    refine ⟨l e,?_,?_,?_,?_,fun k ↦ ⟨k,rfl⟩⟩ <;>
      simp only [placed.left,placed.right,placed.column,placed.level]
  rintro _ ⟨k,rfl⟩ hit
  have inc : k ∈ Set.range (step W.d l) := by
    rcases hit with ⟨⟨v,eq⟩,inner⟩|⟨⟨v,eq⟩,inner⟩
    · exact flatDividingSubwalls_aux_shortStep_inside placed W k v (fun hv ↦ inner ⟨v,hv,eq⟩) (.inl eq)
    exact flatDividingSubwalls_aux_shortStep_inside placed W k v (fun hv ↦ inner ⟨v,hv,eq⟩) (.inr eq)
  obtain ⟨t,rfl⟩ := inc
  rcases R.reads t with ⟨one,two⟩|⟨one,two⟩ <;> exact ⟨⟨_,one.symm⟩,⟨_,two.symm⟩⟩

end

section

open GroupOptimization.DeltaModularIP.Shared.Wall Tracks

private theorem flatDividingSubwalls_aux_shortTestSites {h g i j : ℕ} {p : Site g → Site h} {l : Link g → Link h}
    (place : WallRegion.Placed i j p l) (odd : g%2 = 1) :
    Set.range p = test h i j g := by
  ext v
  constructor
  · rintro ⟨u, rfl⟩
    have point := (wallPoints g).1 u
    simp only [test, Set.mem_ofPred_eq, place.column, place.level]
    simp only [Point, odd, one_ne_zero, ite_false] at point
    omega
  intro mem
  obtain ⟨u, x, y⟩ := (wallPoints g).2.1 (col v - i) (Tracks.row v - j) (by
    simp only [test, Set.mem_ofPred_eq] at mem
    simp only [Point, odd, one_ne_zero, ite_false]
    omega)
  simp only [test, Set.mem_ofPred_eq] at mem
  exact ⟨u, (wallPoints h).2.2 _ _ (by rw [place.column]; omega) (by rw [place.level]; omega)⟩

/-- Internal subdivision vertices are retained precisely on links whose
two ends lie in the translated test set. -/
theorem flatDividingSubwalls_aux_shortTestRange : flatDividingSubwalls_aux_ShortTestRange := by
  intro M V a b X h g i j W R _ odd align
  obtain ⟨p, l, placed, nodes, _⟩ := align.copy
  rw [nodes, ← flatDividingSubwalls_aux_shortTestSites placed odd]
  apply Set.Subset.antisymm
  · rintro _ ⟨u | ⟨e, k⟩, rfl⟩
    · exact ⟨.inl (p u), Set.mem_range_self _, rfl⟩
    exact ⟨.inr ⟨l e, k⟩, ⟨⟨_, (placed.left e).symm⟩, ⟨_, (placed.right e).symm⟩⟩, rfl⟩
  rintro _ ⟨u | ⟨e, k⟩, mem, rfl⟩
  · obtain ⟨v, rfl⟩ := (show u ∈ Set.range p from mem)
    exact ⟨.inl v, rfl⟩
  change lo h e ∈ Set.range p ∧ hi h e ∈ Set.range p at mem
  obtain ⟨f, rfl⟩ := (WallRegion.fill h g i j p l placed).2 e mem.1 mem.2
  exact ⟨.inr ⟨f, k⟩, rfl⟩

theorem flatDividingSubwalls_aux_shortCoreAnchors : flatDividingSubwalls_aux_ShortCoreAnchors := by
  intro M V a b X h g i j W R high _ align v mem
  obtain ⟨u | ⟨e, k⟩, rfl⟩ := mem.1
  · have interior : ¬ rimSite u := fun r ↦ mem.2 ⟨.inl u, r, rfl⟩
    obtain ⟨z, x, y, eq⟩ := align.sites u
    refine ⟨.inl z, ?_, eq.symm⟩
    change z ∈ centerBox h i j g
    have point := (wallPoints g).1 u
    unfold Point at point
    unfold rimSite at interior
    simp only [centerBox, rect, Perimeter.box, Set.mem_ofPred_eq]
    omega
  have interior : ¬ rimLink e := fun r ↦ mem.2 ⟨.inr ⟨e, k⟩, r, rfl⟩
  obtain ⟨f, x, y, x', y', matchNodes⟩ := align.links e
  obtain ⟨t, eq⟩ := matchNodes k
  refine ⟨.inr ⟨f, t⟩, ?_, eq.symm⟩
  change lo h f ∈ centerBox h i j g ∨ hi h f ∈ centerBox h i j g
  have low := (wallPoints g).1 (lo g e)
  have up := (wallPoints g).1 (hi g e)
  unfold Point at low up
  unfold rimLink at interior
  simp only [centerBox, rect, Perimeter.box, Set.mem_ofPred_eq]
  rcases (wallSteps g _ _).mp ⟨e, rfl, rfl⟩ with hor | vert <;> omega

private theorem flatDividingSubwalls_aux_shortTestEnds : flatDividingSubwalls_aux_ShortTestEnds := by
  intro M V a b X h g i j W R high odd align k v
  constructor
  · rintro ⟨u, ⟨x, y⟩, rfl⟩
    obtain ⟨z, cx, cy, eq⟩ := align.sites u
    exact ⟨z, eq.symm, by rw [cx, x], by rw [cy, y]⟩
  rintro ⟨z, rfl, x, y⟩
  obtain ⟨u, c, _⟩ := (flatDividingSubwalls_aux_shortCorners g high odd).1 k
  obtain ⟨w, cx, cy, eq⟩ := align.sites u
  have same : w = z := (wallPoints h).2.2 _ _ (by rw [cx, c.1, x]) (by rw [cy, c.2, y])
  exact ⟨u, c, by rw [eq, same]⟩

end
end

section

open Binary Relations WallGraph Subdivision Grid GroupOptimization.DeltaModularIP.Shared.Wall Tracks
open scoped Classical

/-!
Height-two tests. We retain the WallGraph bars, wings, tile extensions
and assembly rules, with the weaker lower bound on each central test.
-/

structure flatDividingSubwalls_aux_ShortFit (h x y w i j g d : ℕ) : Prop extends Square h x y w where
  smallX : x + 8 + d ≤ i
  smallY : y + 8 + d ≤ j
  bigX : i + 2*g + 8 + d ≤ x+w
  bigY : j + g + 8 + d ≤ y+w
  parity : (i+j)%2 = 0
  high : 3 ≤ g
  odd : g%2 = 1

private def flatDividingSubwalls_aux_ShortStraight : Prop :=
  ∀ h x y w i j g d, flatDividingSubwalls_aux_ShortFit h x y w i j g d → ∀ v z : Site h,
    v ∈ centerBox h i j g → middle x y w z →
    (col z ≤ i ∨ i+2*g < col z ∨ Tracks.row z ≤ j ∨ j+g < Tracks.row z) →
      AcrossH x y w v z ∨ AcrossV x y w v z

private def flatDividingSubwalls_aux_ShortTurned : Prop :=
  ∀ h x y w i j g d, flatDividingSubwalls_aux_ShortFit h x y w i j g d → ∀ v z : Site h,
    v ∈ centerBox h i j g → middle x y w z →
    ((col z = i+1 ∧ Tracks.row z = j+1) ∨ (col z = i+2*g ∧ Tracks.row z = j+g)) →
      AcrossH x y w v z

private def flatDividingSubwalls_aux_ShortBarriers : Prop :=
  ∀ h x y w i j g d, flatDividingSubwalls_aux_ShortFit h x y w i j g d → ∀ v z : Site h,
    v ∈ centerBox h i j g → middle x y w z → z ∉ test h i j g →
      AcrossH x y w v z ∨ AcrossV x y w v z

private def flatDividingSubwalls_aux_ShortRays : Prop :=
  ∀ {M V : Type} (a b : M → V) (X : Set M) (h g : ℕ) (W : Drawing a b X h)
    (R : Drawing a b X g) (d x y w i j : ℕ), flatDividingSubwalls_aux_ShortFit h x y w i j g d → Aligned W R i j →
    let L := fun k ↦ cloth W (ray h i j g x y w k)
    (∀ k, Tied a b Set.univ (L k)) ∧ Pairwise (fun i j ↦ Disjoint (L i) (L j)) ∧
    (∀ k v, v ∈ Set.range R.nodes → (v ∈ L k ↔ endPoint R k v)) ∧
    (∀ z, W.nodes z ∈ L 3 ∪ L 1 → laneH x y w (owner W.d z)) ∧
    (∀ z, W.nodes z ∈ L 0 ∪ L 2 → laneV x y w (owner W.d z)) ∧
    (∃ v : Site h, col v = x ∧ W.nodes (.inl v) ∈ L 3) ∧
    (∃ v : Site h, col v = x+w ∧ W.nodes (.inl v) ∈ L 1) ∧
    (∃ v : Site h, Tracks.row v = y ∧ W.nodes (.inl v) ∈ L 0) ∧
    (∃ v : Site h, Tracks.row v = y+w ∧ W.nodes (.inl v) ∈ L 2)

structure flatDividingSubwalls_aux_ShortTestArray {p : ℕ} (h g d t l w : ℕ) (x y : Fin p → ℕ) : Prop where
  horizontal : Lineup x w
  vertical : Lineup y w
  fits : ∀ r c, flatDividingSubwalls_aux_ShortFit h (x c) (y r) w (x c + 8 + d) (y r + 8 + d) g d
  coverX : ∀ c, t ≤ x c ∧ x c + w + 4 ≤ t + 2*l
  coverY : ∀ r, t ≤ y r ∧ y r + w + 4 ≤ t + l
  evenX : ∀ c, Even (x c + 8 + d)
  evenY : ∀ r, Even (y r + 8 + d)

section

variable {h x y w : ℕ} {v z : Site h}

private theorem flatDividingSubwalls_aux_shortVertical_bar (sq : Square h x y w) (mv : middle x y w v)
    (mz : middle x y w z) (c : ℕ)
    (sep : (col v < c ∧ c+1 < col z) ∨ (col z < c ∧ c+1 < col v)) :
    AcrossV x y w v z := by
  obtain ⟨left,top,right,bottom,wide⟩ := sq
  unfold middle at mv mz
  refine ⟨rect h c (c+1) y (y+w),rect h x (c-1) (y+4) (y+w-4),
    rect h (c+2) (x+w) (y+4) (y+w-4),?_,⟨?_,?_,?_,?_⟩,⟨?_,?_,?_,?_,?_,?_⟩⟩
  · apply Set.disjoint_left.mpr
    intro u hu hu'
    simp only [rect,Perimeter.box,Set.mem_ofPred_eq,Set.mem_union] at hu hu'
    omega
  · apply rectConnected <;> omega
  · intro u hu
    simp only [rect,Perimeter.box,Set.mem_ofPred_eq] at hu
    unfold sideV
    omega
  · obtain ⟨u,cu,ru⟩ := atSite h c y (by omega) (by omega) (by omega) (by omega)
    exact ⟨u,⟨by omega,by omega,by omega,by omega⟩,ru⟩
  · obtain ⟨u,cu,ru⟩ := atSite h c (y+w) (by omega) (by omega) (by omega) (by omega)
    exact ⟨u,⟨by omega,by omega,by omega,by omega⟩,ru⟩
  · apply rectConnected <;> omega
  · apply rectConnected <;> omega
  · intro u hu
    simp only [rect,Perimeter.box,Set.mem_ofPred_eq,Set.mem_union] at hu
    unfold sideH
    omega
  · obtain ⟨u,cu,ru⟩ := atSite h x (y+4) (by omega) (by omega) (by omega) (by omega)
    exact ⟨u,.inl ⟨by omega,by omega,by omega,by omega⟩,cu⟩
  · obtain ⟨u,cu,ru⟩ := atSite h (x+w) (y+4) (by omega) (by omega) (by omega) (by omega)
    exact ⟨u,.inr ⟨by omega,by omega,by omega,by omega⟩,cu⟩
  simp only [rect,Perimeter.box,Set.mem_ofPred_eq]
  omega

private theorem flatDividingSubwalls_aux_shortHorizontal_bar (sq : Square h x y w) (mv : middle x y w v)
    (mz : middle x y w z) (c : ℕ)
    (sep : (Tracks.row v < c ∧ c < Tracks.row z) ∨ (Tracks.row z < c ∧ c < Tracks.row v)) :
    AcrossH x y w v z := by
  obtain ⟨left,top,right,bottom,wide⟩ := sq
  unfold middle at mv mz
  refine ⟨rect h x (x+w) c c,rect h (x+4) (x+w-4) y (c-1),
    rect h (x+4) (x+w-4) (c+1) (y+w),?_,⟨?_,?_,?_,?_⟩,⟨?_,?_,?_,?_,?_,?_⟩⟩
  · apply Set.disjoint_left.mpr
    intro u hu hu'
    simp only [rect,Perimeter.box,Set.mem_ofPred_eq,Set.mem_union] at hu hu'
    omega
  · apply rectConnected <;> omega
  · intro u hu
    simp only [rect,Perimeter.box,Set.mem_ofPred_eq] at hu
    unfold sideH
    omega
  · obtain ⟨u,cu,ru⟩ := atSite h x c (by omega) (by omega) (by omega) (by omega)
    exact ⟨u,⟨by omega,by omega,by omega,by omega⟩,cu⟩
  · obtain ⟨u,cu,ru⟩ := atSite h (x+w) c (by omega) (by omega) (by omega) (by omega)
    exact ⟨u,⟨by omega,by omega,by omega,by omega⟩,cu⟩
  · apply rectConnected <;> omega
  · apply rectConnected <;> omega
  · intro u hu
    simp only [rect,Perimeter.box,Set.mem_ofPred_eq,Set.mem_union] at hu
    unfold sideV
    omega
  · obtain ⟨u,cu,ru⟩ := atSite h (x+4) y (by omega) (by omega) (by omega) (by omega)
    exact ⟨u,.inl ⟨by omega,by omega,by omega,by omega⟩,ru⟩
  · obtain ⟨u,cu,ru⟩ := atSite h (x+4) (y+w) (by omega) (by omega) (by omega) (by omega)
    exact ⟨u,.inr ⟨by omega,by omega,by omega,by omega⟩,ru⟩
  simp only [rect,Perimeter.box,Set.mem_ofPred_eq]
  omega

private theorem flatDividingSubwalls_aux_shortStraight : flatDividingSubwalls_aux_ShortStraight := by
  intro h x y w i j g d fit v z hv hz outside
  obtain ⟨sq,smallX,smallY,bigX,bigY,_,high,_⟩ := fit
  simp only [centerBox,rect,Perimeter.box,Set.mem_ofPred_eq] at hv
  have mv : middle x y w v := by unfold middle; omega
  rcases outside with left | right | top | bottom
  · exact .inr (flatDividingSubwalls_aux_shortVertical_bar sq mv hz (i+1) (by omega))
  · exact .inr (flatDividingSubwalls_aux_shortVertical_bar sq mv hz (i+2*g-1) (by omega))
  · exact .inl (flatDividingSubwalls_aux_shortHorizontal_bar sq mv hz (j+1) (by omega))
  exact .inl (flatDividingSubwalls_aux_shortHorizontal_bar sq mv hz (j+g) (by omega))

end

section

open GroupOptimization.DeltaModularIP.Shared.Wall Tracks

/-- The two horizontal segments are joined by the wall link in column
`c` between rows `r` and `r+1`. -/
private theorem flatDividingSubwalls_aux_shortStepTied {h x y w c r : ℕ} (sq : Square h x y w)
    (left : x < c) (right : c < x+w) (top : y ≤ r) (bottom : r+1 ≤ y+w)
    (odd : (c+r)%2 = 1) :
    BoxGrid.Tied (lo h) (hi h)
      (rect h x c (r+1) (r+1) ∪ rect h c (x+w) r r) := by
  obtain ⟨xl, yt, xr, yb, _⟩ := sq
  obtain ⟨p, cp, rp⟩ := atSite h c r (by omega) (by omega) (by omega) (by omega)
  obtain ⟨q, cq, rq⟩ := atSite h c (r+1) (by omega) (by omega) (by omega) (by omega)
  have hp : p ∈ rect h c (x+w) r r := ⟨by omega, by omega, by omega, by omega⟩
  have hq : q ∈ rect h x c (r+1) (r+1) := ⟨by omega, by omega, by omega, by omega⟩
  obtain ⟨e, src, dst⟩ := (wallSteps h p q).mpr
    (.inr ⟨cp.trans cq.symm, by omega, by omega⟩)
  intro b eq
  have bridge : b p = b q := by
    rw [← src, ← dst]
    exact eq e (Or.inr (src.symm ▸ hp)) (Or.inl (dst.symm ▸ hq))
  have same (v) (hv : v ∈ rect h x c (r+1) (r+1) ∪ rect h c (x+w) r r) : b p = b v := by
    rcases hv with hv | hv
    · exact bridge.trans (rectConnected h x c (r+1) (r+1) xl left (by omega)
        (by omega) le_rfl (by omega) b (fun i a z ↦ eq i (.inl a) (.inl z)) q hq v hv)
    exact rectConnected h c (x+w) r r (by omega) right xr (by omega) le_rfl (by omega) b
      (fun i a z ↦ eq i (.inr a) (.inr z)) p hp v hv
  exact fun u hu v hv ↦ (same u hu).symm.trans (same v hv)

/-- Wings in opposite quadrants avoid both horizontal segments. -/
private theorem flatDividingSubwalls_aux_shortStepped {h x y w c r : ℕ} (sq : Square h x y w)
    (left : x+6 ≤ c) (right : c+6 ≤ x+w) (top : y+4 ≤ r) (bottom : r+5 ≤ y+w)
    (odd : (c+r)%2 = 1) (v z : Site h)
    (hold : (v ∈ rect h (x+4) (c-1) y r ∧ z ∈ rect h (c+1) (x+w-4) (r+1) (y+w)) ∨
      (v ∈ rect h (c+1) (x+w-4) (r+1) (y+w) ∧ z ∈ rect h (x+4) (c-1) y r)) :
    AcrossH x y w v z := by
  have tied := flatDividingSubwalls_aux_shortStepTied (c := c) (r := r) sq (by omega) (by omega) (by omega) (by omega) odd
  obtain ⟨xl, yt, xr, yb, _⟩ := sq
  refine ⟨_, _, _, ?_, ⟨tied, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, hold⟩⟩
  · apply Set.disjoint_left.mpr
    intro t ht hm
    simp only [Set.mem_union, rect, Perimeter.box, Set.mem_ofPred_eq] at ht hm
    omega
  · intro t ht
    simp only [Set.mem_union, rect, Perimeter.box, Set.mem_ofPred_eq] at ht
    unfold sideH
    omega
  · obtain ⟨t, a, b⟩ := atSite h x (r+1) xl (by omega) (by omega) (by omega)
    exact ⟨t, Or.inl ⟨by omega, by omega, by omega, by omega⟩, a⟩
  · obtain ⟨t, a, b⟩ := atSite h (x+w) r (by omega) xr (by omega) (by omega)
    exact ⟨t, Or.inr ⟨by omega, by omega, by omega, by omega⟩, a⟩
  · exact rectConnected h _ _ _ _ (by omega) (by omega) (by omega) yt (by omega) (by omega)
  · exact rectConnected h _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) yb
  · intro t ht
    simp only [Set.mem_union, rect, Perimeter.box, Set.mem_ofPred_eq] at ht
    unfold sideV
    omega
  · obtain ⟨t, a, b⟩ := atSite h (x+4) y (by omega) (by omega) yt (by omega)
    exact ⟨t, Or.inl ⟨by omega, by omega, by omega, by omega⟩, b⟩
  obtain ⟨t, a, b⟩ := atSite h (c+1) (y+w) (by omega) (by omega) (by omega) yb
  exact ⟨t, Or.inr ⟨by omega, by omega, by omega, by omega⟩, b⟩

private theorem flatDividingSubwalls_aux_shortTurned : flatDividingSubwalls_aux_ShortTurned := by
  intro h x y w i j g d fit v z hv _ corner
  obtain ⟨sq, sx, sy, bx, by', parity, high, odd⟩ := fit
  simp only [centerBox, rect, Perimeter.box, Set.mem_ofPred_eq] at hv
  rcases corner with tl | br
  · apply flatDividingSubwalls_aux_shortStepped (c := i+2) (r := j+1) sq (by omega) (by omega) (by omega) (by omega) (by omega)
    right
    simp only [rect, Perimeter.box, Set.mem_ofPred_eq]
    omega
  apply flatDividingSubwalls_aux_shortStepped (c := i+2*g-1) (r := j+g-1) sq (by omega) (by omega) (by omega) (by omega) (by omega)
  left
  simp only [rect, Perimeter.box, Set.mem_ofPred_eq]
  omega

end

section

variable {h g d x y w i j : ℕ} {M V : Type} {a b : M → V} {X : Set M}
    {W : Drawing a b X h} {R : Drawing a b X g}

theorem flatDividingSubwalls_aux_shortOwner_inside {S : Set (Site h)} {z : Tracks.Mark W.d}
    (mem : W.nodes z ∈ cloth W S) : owner W.d z ∈ S := by
  apply ((anchorRead a b X h W z).2 S).1.mp mem
  cases z with
  | inl => rfl
  | inr => exact .inl rfl

private theorem flatDividingSubwalls_aux_shortRay_overlap (fit : flatDividingSubwalls_aux_ShortFit h x y w i j g d) (k : Fin 4)
    {u : Site h} (hu : u ∈ test h i j g) :
    u ∈ ray h i j g x y w k ↔ col u = i + ![2,2*g,2*g-1,1] k ∧
      Tracks.row u = j + ![1,1,g,g] k := by
  obtain ⟨_,_,_,_,_,_,_,_⟩ := fit
  simp only [test,Set.mem_ofPred_eq] at hu
  fin_cases k <;> simp [ray,rect,Perimeter.box] <;> omega

private theorem flatDividingSubwalls_aux_shortRay_end (fit : flatDividingSubwalls_aux_ShortFit h x y w i j g d) (align : Aligned W R i j)
    (k : Fin 4) (v : V) (inside : v ∈ Set.range R.nodes) :
    v ∈ cloth W (ray h i j g x y w k) ↔ endPoint R k v := by
  rw [flatDividingSubwalls_aux_shortTestEnds a b X h g i j W R fit.high fit.odd align]
  rw [flatDividingSubwalls_aux_shortTestRange a b X h g i j W R fit.high fit.odd align] at inside
  constructor
  · rintro ⟨u|⟨e,t⟩,mem,rfl⟩
    · exact ⟨u,rfl,(flatDividingSubwalls_aux_shortRay_overlap fit k (flatDividingSubwalls_aux_shortOwner_inside inside)).mp mem⟩
    have both := ((anchorRead a b X h W (.inr ⟨e,t⟩)).2 _).1.mp inside
    have low := (flatDividingSubwalls_aux_shortRay_overlap fit k (both (lo h e) (.inl rfl))).mp mem.1
    have high := (flatDividingSubwalls_aux_shortRay_overlap fit k (both (hi h e) (.inr rfl))).mp mem.2
    have step := (wallSteps h _ _).mp ⟨e,rfl,rfl⟩
    omega
  rintro ⟨u,rfl,c,r⟩
  exact ⟨.inl u,(flatDividingSubwalls_aux_shortRay_overlap fit k (flatDividingSubwalls_aux_shortOwner_inside inside)).mpr ⟨c,r⟩,rfl⟩

private theorem flatDividingSubwalls_aux_shortDistinct_rays (fit : flatDividingSubwalls_aux_ShortFit h x y w i j g d) :
    Pairwise (fun k l ↦ Disjoint (cloth W (ray h i j g x y w k))
      (cloth W (ray h i j g x y w l))) := by
  have large := fit.high
  intro k l ne
  apply Set.disjoint_left.mpr
  rintro v hk hl
  obtain ⟨z,rfl⟩ := Set.image_subset_range _ _ hk
  have one := flatDividingSubwalls_aux_shortOwner_inside hk
  have two := flatDividingSubwalls_aux_shortOwner_inside hl
  fin_cases k <;> fin_cases l <;> try exact (ne rfl).elim
  all_goals simp [ray,rect,Perimeter.box] at one two
  all_goals omega

theorem flatDividingSubwalls_aux_shortRays : flatDividingSubwalls_aux_ShortRays := by
  intro M V a b X h g W R d x y w i j fit align
  refine ⟨?_,flatDividingSubwalls_aux_shortDistinct_rays fit,flatDividingSubwalls_aux_shortRay_end fit align,?_,?_,?_,?_,?_,?_⟩
  all_goals obtain ⟨⟨left,top,right,bottom,wide⟩,sx,sy,bx,by',_,high,_⟩ := fit
  · intro k
    apply (clothTied a b X h W _ _).1
    fin_cases k <;> simp only [ray] <;> apply rectConnected <;> omega
  · rintro z (mem|mem) <;> have own := flatDividingSubwalls_aux_shortOwner_inside mem <;>
      simp [ray,rect,Perimeter.box] at own <;> unfold laneH <;> omega
  · rintro z (mem|mem) <;> have own := flatDividingSubwalls_aux_shortOwner_inside mem <;>
      simp [ray,rect,Perimeter.box] at own <;> unfold laneV <;> omega
  · obtain ⟨u,c,r⟩ := atSite h x (j+g) left (by omega) (by omega) (by omega)
    refine ⟨u,c,.inl u,?_,rfl⟩
    change u ∈ ray h i j g x y w 3
    simp [ray,rect,Perimeter.box,c,r]
    omega
  · obtain ⟨u,c,r⟩ := atSite h (x+w) (j+1) (by omega) right (by omega) (by omega)
    refine ⟨u,c,.inl u,?_,rfl⟩
    change u ∈ ray h i j g x y w 1
    simp [ray,rect,Perimeter.box,c,r]
    omega
  · obtain ⟨u,c,r⟩ := atSite h (i+2) y (by omega) (by omega) top (by omega)
    refine ⟨u,r,.inl u,?_,rfl⟩
    change u ∈ ray h i j g x y w 0
    simp [ray,rect,Perimeter.box,c,r]
    omega
  obtain ⟨u,c,r⟩ := atSite h (i+2*g-1) (y+w) (by omega) (by omega) (by omega) bottom
  refine ⟨u,r,.inl u,?_,rfl⟩
  change u ∈ ray h i j g x y w 2
  simp [ray,rect,Perimeter.box,c,r]
  omega

end

section

open Tracks

theorem flatDividingSubwalls_aux_routed (extensions : flatDividingSubwalls_aux_ShortRays)
    {M V : Type} {a b : M → V} {X : Set M} {h g d x y w i j : ℕ}
    {W : Drawing a b X h} {R : Drawing a b X g}
    (fit : flatDividingSubwalls_aux_ShortFit h x y w i j g d) (aligned : Aligned W R i j)
    {Y E S T : Set V} (confined : Y ∩ Set.range W.nodes ⊆ Set.range R.nodes)
    (usesY : Y ⊆ Set.range W.nodes ∪ E)
    (sy : S ⊆ Y) (ty : T ⊆ Y) (apart : Disjoint S T)
    (first : joinsCorners R S 0 2) (second : joinsCorners R T 1 3) :
    let L := fun k ↦ cloth W (ray h i j g x y w k)
    Disjoint (T ∪ (L 3 ∪ L 1)) (S ∪ (L 0 ∪ L 2)) ∧
    Strand W E (laneH x y w) col x (x+w) (T ∪ (L 3 ∪ L 1)) ∧
    Strand W E (laneV x y w) Tracks.row y (y+w) (S ∪ (L 0 ∪ L 2)) := by
  obtain ⟨ts,s0,s2⟩ := first
  obtain ⟨tt,t1,t3⟩ := second
  let L := fun k ↦ cloth W (ray h i j g x y w k)
  obtain ⟨tied, separate, ends, hor, vert, left, right, top, bottom⟩ :=
    extensions a b X h g W R d x y w i j fit aligned
  have wall (k) : L k ⊆ Set.range W.nodes := Set.image_subset_range _ _
  have attach (U : Set V) (k : Fin 4) (hit : ∃ v ∈ U, endPoint R k v) :
      (U ∩ L k).Nonempty ∧ Y ∩ L k ⊆ U := by
    obtain ⟨v, hv, p, hp, ep⟩ := hit
    refine ⟨⟨v, hv, (ends k v ⟨_, ep⟩).mpr ⟨p, hp, ep⟩⟩, ?_⟩
    rintro z ⟨zy, zl⟩
    obtain ⟨q, hq, eq⟩ := (ends k z (confined ⟨zy, wall k zl⟩)).mp zl
    have same := ((flatDividingSubwalls_aux_shortCorners g fit.high fit.odd).1 k).unique hq hp
    rw [← eq, same, ep]
    exact hv
  obtain ⟨m0, a0⟩ := attach S 0 s0
  obtain ⟨m2, a2⟩ := attach S 2 s2
  obtain ⟨m1, a1⟩ := attach T 1 t1
  obtain ⟨m3, a3⟩ := attach T 3 t3
  have extend (U : Set V) (k l : Fin 4) (conn : Tied a b Set.univ U)
      (mk : (U ∩ L k).Nonempty) (ml : (U ∩ L l).Nonempty) :
      Tied a b Set.univ (U ∪ (L k ∪ L l)) := by
    obtain ⟨v, vu, vl⟩ := ml
    rw [← Set.union_assoc]
    exact (conn.merge (tied k) mk).merge (tied l) ⟨v, .inl vu, vl⟩
  have avoid (U Z : Set V) (k : Fin 4) (sub : U ⊆ Y)
      (off : Disjoint U Z) (touch : Y ∩ L k ⊆ Z) : Disjoint U (L k) :=
    Set.disjoint_left.mpr fun _ hu hl ↦ Set.disjoint_left.mp off hu (touch ⟨sub hu, hl⟩)
  have clear : Disjoint (T ∪ (L 3 ∪ L 1)) (S ∪ (L 0 ∪ L 2)) := by
    apply Set.disjoint_union_left.mpr
    refine ⟨Set.disjoint_union_right.mpr ⟨apart.symm, Set.disjoint_union_right.mpr
      ⟨avoid T S 0 ty apart.symm a0, avoid T S 2 ty apart.symm a2⟩⟩,
      Set.disjoint_union_right.mpr ⟨?_, ?_⟩⟩
    · exact (Set.disjoint_union_right.mpr ⟨avoid S T 3 sy apart a3, avoid S T 1 sy apart a1⟩).symm
    exact Set.disjoint_union_left.mpr
      ⟨Set.disjoint_union_right.mpr ⟨separate (by decide), separate (by decide)⟩,
        Set.disjoint_union_right.mpr ⟨separate (by decide), separate (by decide)⟩⟩
  have uses (U : Set V) (sub : U ⊆ Y) (k l : Fin 4) :
      U ∪ (L k ∪ L l) ⊆ Set.range W.nodes ∪ E := by
    apply Set.union_subset
    · exact sub.trans usesY
    exact (Set.union_subset (wall k) (wall l)).trans Set.subset_union_left
  have lanes (z) (mem : W.nodes z ∈ Y) :
      laneH x y w (owner W.d z) ∧ laneV x y w (owner W.d z) := by
    have inside := confined ⟨mem, Set.mem_range_self _⟩
    have patch := (coordinates a b X h g i j W R aligned).2.1 inside
    rw [patchRead] at patch
    have xl := fit.smallX
    have xr := fit.bigX
    have yt := fit.smallY
    have yb := fit.bigY
    unfold laneH laneV
    omega
  obtain ⟨u, ux, ul⟩ := left
  obtain ⟨v, vx, vr⟩ := right
  obtain ⟨p, py, pt⟩ := top
  obtain ⟨q, qy, qb⟩ := bottom
  refine ⟨clear, ⟨extend T 3 1 tt m3 m1, uses T ty 3 1, ?_,
    ⟨u, ux, .inr (.inl ul)⟩, ⟨v, vx, .inr (.inr vr)⟩⟩,
    extend S 0 2 ts m0 m2, uses S sy 0 2, ?_,
    ⟨p, py, .inr (.inl pt)⟩, ⟨q, qy, .inr (.inr qb)⟩⟩
  · exact fun z hz ↦ hz.elim (fun hit ↦ (lanes z (ty hit)).1) (hor z)
  exact fun z hz ↦ hz.elim (fun hit ↦ (lanes z (sy hit)).2) (vert z)

end

section

private theorem flatDividingSubwalls_aux_shortBarriers_of_cases (rows : flatDividingSubwalls_aux_ShortStraight) (flatDividingSubwalls_aux_shortCorners : flatDividingSubwalls_aux_ShortTurned) : flatDividingSubwalls_aux_ShortBarriers := by
  intro h x y w i j g d fit v z inside middle off
  by_cases out : col z ≤ i ∨ i+2*g < col z ∨ Tracks.row z ≤ j ∨ j+g < Tracks.row z
  · exact rows h x y w i j g d fit v z inside middle out
  apply Or.inl
  apply flatDividingSubwalls_aux_shortCorners h x y w i j g d fit v z inside middle
  simp only [test,Set.mem_ofPred_eq] at off
  omega

end


section

theorem flatDividingSubwalls_aux_shortBarriers : flatDividingSubwalls_aux_ShortBarriers := flatDividingSubwalls_aux_shortBarriers_of_cases flatDividingSubwalls_aux_shortStraight flatDividingSubwalls_aux_shortTurned

end
end

section

open Binary Relations WallGraph Subdivision Grid GroupOptimization.DeltaModularIP.Shared.Wall Tracks
open scoped Classical

private def flatDividingSubwalls_aux_ManyArrays : Prop :=
  ∀ n p g d : ℕ, 3 ≤ g → g%2 = 1 → ∃ l, ∀ h t, 1 ≤ t → t+l < h → (t+d)%2 = 0 →
    ∃ (w : ℕ) (x : Fin p → ℕ) (y : Fin (n+1) → Fin p → ℕ),
      (∀ k, flatDividingSubwalls_aux_ShortTestArray h g d t l w x (y k)) ∧ ∀ k m, k < m → ∀ i j, y k i + w < y m j

section

/-- Even stride keeps every translation parity-preserving. Each array
uses its own block of row positions in the same progression. -/
theorem flatDividingSubwalls_aux_manyArrays : flatDividingSubwalls_aux_ManyArrays := by
  intro n p g d high odd
  let s := g+d+14
  let w := 2*(g+d+12)
  let l := 2+2*(s*((n+1)*p))
  refine ⟨l, ?_⟩
  intro h t pos space parity
  let axis (k : Fin (n+1)) (i : Fin p) := t+2+2*(s*(k.val*p+i.val))
  have lineup (k : Fin (n+1)) : Lineup (axis k) w := by
    constructor
    · intro i j lt
      have le := Nat.mul_le_mul_left s
        (show k.val*p+i.val+1 ≤ k.val*p+j.val by omega)
      rw [Nat.mul_succ] at le
      unfold axis w
      dsimp [s] at le ⊢
      omega
    intro i j next
    unfold axis w
    rw [← next, ← Nat.add_assoc (k.val*p) i.val, Nat.mul_succ]
    dsimp [s]
    omega
  have cover (k : Fin (n+1)) (i : Fin p) :
      t+2 ≤ axis k i ∧ axis k i + w + 4 ≤ t + l := by
    have offset := Nat.mul_le_mul_right p (show k.val+1 ≤ n+1 by omega)
    rw [Nat.succ_mul] at offset
    have le := Nat.mul_le_mul_left s (show k.val*p+i.val+1 ≤ (n+1)*p by omega)
    rw [Nat.mul_succ] at le
    unfold axis w l
    dsimp [s] at le ⊢
    omega
  refine ⟨w, axis 0, axis, ?_, ?_⟩
  · intro k
    refine ⟨lineup 0, lineup k, ?_, ?_, ?_, ?_, ?_⟩
    · intro r c
      obtain ⟨xl, xr⟩ := cover 0 c
      obtain ⟨yt, yb⟩ := cover k r
      refine ⟨⟨by omega, by omega, by omega, by omega, by unfold w; omega⟩,
        le_rfl, le_rfl, ?_, ?_, ?_, high, odd⟩
      · unfold w
        omega
      · unfold w
        omega
      unfold axis
      omega
    · intro c
      have := cover 0 c
      omega
    · intro r
      have := cover k r
      omega
    · intro c; rw [Nat.even_iff]; unfold axis; omega
    intro r; rw [Nat.even_iff]; unfold axis; omega
  intro k m km i j
  have offset := Nat.mul_le_mul_right p (show k.val+1 ≤ m.val by omega)
  rw [Nat.succ_mul] at offset
  have le := Nat.mul_le_mul_left s (show k.val*p+i.val+1 ≤ m.val*p+j.val by omega)
  rw [Nat.mul_succ] at le
  unfold axis w
  dsimp [s] at le ⊢
  omega

end

section

open Tracks

theorem flatDividingSubwalls_aux_directSameLine {p d w : ℕ} {x : Fin p → ℕ} (line : Lineup x w)
    {i j : Fin p} {u v : ℕ} (left : x i + d < u) (right : u ≤ x i + w)
    (left' : x j + d < v) (right' : v ≤ x j + w) (near : close d u v) : i = j := by
  unfold close at near
  rcases lt_trichotomy i j with lt | eq | lt
  · have := line.1 i j lt
    omega
  · exact eq
  have := line.1 j i lt
  omega

-- Graph Minors XIII (9.1) and (9.2) on an array in the isolated patch.
-- A local bypass and a cross both give the required crossing of a tile.
end

end


end GroupOptimization.DeltaModularIP.Shared

namespace GroupOptimization.DeltaModularIP.Disk

open Module Function Filter GroupSFM.Machine
open scoped Classical
open PlaneWall (Sphere)

variable {K U E F I J O R C : Type} [Field K] {n r h : ℕ}

variable {G : Graph U E}

section

open Shared.Subdivision (Nodes source target)
open Shared.Wall (Site Link lo hi)
open Shared.Tracks (col wallPoints wallSteps Mark owner)
open Shared
open Set

private theorem flatDividingSubwalls_aux_trace (P : Path G) {x y : U} (ends : P.between x y)
    (hne : x ≠ y) :
    ∃ (d : ℕ) (f : Fin d ↪ U) (g : Fin (d+1) ↪ E),
      Set.range f = P.internal ∧ Set.range g = Set.range P.e ∧
      ∀ j, G.joins (g j) (Fin.cases x f j) (Fin.lastCases y f j) := by
  obtain ⟨_|d,v,e,step⟩ := P
  · exact (hne (ends.1.symm.trans ends.2)).elim
  let f : Fin d ↪ U := ⟨fun i ↦ v i.castSucc.succ,
    fun _ _ h ↦ Fin.castSucc_injective _ (Fin.succ_injective _ (v.injective h))⟩
  refine ⟨d,f,e,?_,rfl,?_⟩
  · ext u
    constructor
    · rintro ⟨i,rfl⟩
      refine ⟨⟨_,rfl⟩,?_⟩
      rintro (h | h) <;> have := congrArg Fin.val (v.injective h) <;> simp at this
      omega
    · rintro ⟨⟨i,rfl⟩,ni⟩
      cases i using Fin.lastCases
      · exact (ni (.inr rfl)).elim
      rename_i j
      cases j using Fin.cases
      · exact (ni (.inl rfl)).elim
      rename_i j
      exact ⟨j,rfl⟩
  intro j
  have start : Fin.cases x f j = v j.castSucc := by
    cases j using Fin.cases
    · exact ends.1.symm
    rfl
  have finish : Fin.lastCases y f j = v j.succ := by
    cases j using Fin.lastCases
    · rw [Fin.lastCases_last,Fin.succ_last]
      exact ends.2.symm
    rw [Fin.lastCases_castSucc]
    rfl
  rw [start,finish]
  exact step j

structure flatDividingSubwalls_aux_index (H : Wall G r) (W : WallGraph.Drawing G.tail G.head univ r) where
  s : Site r ≃ Point r
  t : Link r ≃ ↥(H.omittedᶜ)
  coords : ∀ i, (s i).val = (col i,Tracks.row i)
  ends : ∀ i, (t i).val.val = (s (lo r i),s (hi r i))
  nodes : ∀ i, W.nodes (.inl i) = H.vertex (s i)
  mid : ∀ i, range (fun j : Fin (W.d i) ↦ W.nodes (.inr ⟨i,j⟩)) = (H.route (t i)).internal
  steps : ∀ i, range (fun j : Fin (W.d i + 1) ↦ W.steps ⟨i,j⟩) = range (H.route (t i)).e

theorem flatDividingSubwalls_aux_draw (H : Wall G r) (all : H.omitted = ∅) :
    ∃ W : WallGraph.Drawing G.tail G.head univ r, Nonempty (flatDividingSubwalls_aux_index H W) := by
  obtain ⟨s,t,coords,ends⟩ := regularSquare_aux_coords H all
  have path (i : Link r) := flatDividingSubwalls_aux_trace (H.route (t i))
    (x := H.vertex (s (lo r i))) (y := H.vertex (s (hi r i)))
    (by have h := H.ends (t i); unfold Path.between at h; rw [ends] at h; exact h)
    (fun eq ↦ (Shared.WallGraph.simpleWall r).1.1 i
      (s.injective (H.vertex.injective eq)))
  choose d f g hf hg step using path
  let v : Mark d → U := Sum.elim (H.vertex ∘ s) fun z ↦ f z.1 z.2
  let e : Subdivision.Steps d → E := fun z ↦ g z.1 z.2
  have int (i : Link r) (j) : f i j ∈ (H.route (t i)).internal := by rw [← hf]; exact ⟨j,rfl⟩
  have edge (i : Link r) (j) : g i j ∈ Set.range (H.route (t i)).e := by rw [← hg]; exact ⟨j,rfl⟩
  have vb : Injective v := by
    · rintro (p|⟨i,j⟩) (q|⟨k,l⟩) h
      · exact congrArg Sum.inl (s.injective (H.vertex.injective h))
      · exact (Set.disjoint_left.mp (H.fresh _) (int k l) ⟨s p,h⟩).elim
      · exact (Set.disjoint_left.mp (H.fresh _) (int i j) ⟨s q,h.symm⟩).elim
      by_cases eq : i = k
      · subst k
        rw [show j = l from (f i).injective h]
      have mem := int i j
      rw [show f i j = f k l from h] at mem
      exact (Set.disjoint_left.mp (H.apart (t.injective.ne eq)) mem (int k l)).elim
  have eb : Injective e := by
    · rintro ⟨i,j⟩ ⟨k,l⟩ h
      by_cases eq : i = k
      · subst k
        rw [show j = l from (g i).injective h]
      have mem := edge i j
      rw [show g i j = g k l from h] at mem
      exact (Set.disjoint_left.mp (H.separate (t.injective.ne eq)) mem (edge k l)).elim
  have reads (i : Subdivision.Steps d) : G.joins (e i) (v (source (lo r) d i))
      (v (target (hi r) d i)) := by
    obtain ⟨i,j⟩ := i
    have l : v (source (lo r) d ⟨i,j⟩) = Fin.cases (H.vertex (s (lo r i))) (f i) j := by
      cases j using Fin.cases <;> rfl
    have u : v (target (hi r) d ⟨i,j⟩) = Fin.lastCases (H.vertex (s (hi r i))) (f i) j := by
      cases j using Fin.lastCases <;> simp [v,target]
    rw [l,u]
    exact step i j
  exact ⟨⟨d,v,e,vb,eb,fun _ ↦ trivial,reads⟩,⟨s,t,coords,ends,fun _ ↦ rfl,hf,hg⟩⟩

end

section

open Shared
open Shared.Wall (Site Link lo hi)
open Shared.Tracks (col Mark)
open Set

variable {H : Wall G r} {M : WallGraph.Drawing G.tail G.head univ r}

theorem flatDividingSubwalls_aux_ranges (a : flatDividingSubwalls_aux_index H M) :
    range M.nodes = H.vertices ∧ range M.steps = H.steps := by
  constructor
  · ext x
    constructor
    · rintro ⟨p|⟨i,j⟩,rfl⟩
      · exact .inl ⟨_,(a.nodes p).symm⟩
      exact .inr (mem_iUnion.mpr ⟨a.t i,(a.mid i).subset ⟨j,rfl⟩⟩)
    rintro (⟨p,rfl⟩|mem)
    · obtain ⟨i,rfl⟩ := a.s.surjective p
      exact ⟨_,a.nodes i⟩
    obtain ⟨f,hf⟩ := mem_iUnion.mp mem
    obtain ⟨i,rfl⟩ := a.t.surjective f
    obtain ⟨j,hj⟩ := (a.mid i).symm.subset hf
    exact ⟨.inr ⟨i,j⟩,hj⟩
  ext x
  constructor
  · rintro ⟨⟨i,j⟩,rfl⟩
    exact mem_iUnion.mpr ⟨a.t i,(a.steps i).subset ⟨j,rfl⟩⟩
  intro mem
  obtain ⟨f,hf⟩ := mem_iUnion.mp mem
  obtain ⟨i,rfl⟩ := a.t.surjective f
  obtain ⟨j,hj⟩ := (a.steps i).symm.subset hf
  exact ⟨⟨i,j⟩,hj⟩

private theorem flatDividingSubwalls_aux_image (W : Wall G r) (s : Site r ≃ Point r)
    (t : Link r ≃ ↥(W.omittedᶜ)) (coords : ∀ i, (s i).val = (col i,Tracks.row i))
    (ends : ∀ i, (t i).val.val = (s (lo r i),s (hi r i))) (d : Link r → ℕ) (f : Mark d → U)
    (nodes : ∀ i, f (.inl i) = W.vertex (s i))
    (mid : ∀ i, range (fun j : Fin (d i) ↦ f (.inr ⟨i,j⟩)) = (W.route (t i)).internal) :
    range f = W.vertices ∧ f '' WallGraph.rim d = W.rim := by
  have side (i : Link r) :
      WallGraph.rimLink i ↔
        let x := (t i).val.val.1.val
        let y := (t i).val.val.2.val
        (x.2 = y.2 ∧ (x.2 = 1 ∨ x.2 = r)) ∨ y.1 ≤ 2 ∨ 2*r ≤ x.1+1 := by
    have adj := (t i).val.property
    simp only [WallGraph.rimLink,ends,coords,Prod.ext_iff] at adj ⊢
    omega
  constructor
  · ext x
    constructor
    · rintro ⟨p|⟨i,j⟩,rfl⟩
      · exact .inl ⟨_,(nodes p).symm⟩
      exact .inr (mem_iUnion.mpr ⟨t i,(mid i).subset ⟨j,rfl⟩⟩)
    rintro (⟨p,rfl⟩|mem)
    · obtain ⟨i,rfl⟩ := s.surjective p
      exact ⟨_,nodes i⟩
    obtain ⟨e,hx⟩ := mem_iUnion.mp mem
    obtain ⟨i,rfl⟩ := t.surjective e
    obtain ⟨j,hj⟩ := (mid i).symm.subset hx
    exact ⟨.inr ⟨i,j⟩,hj⟩
  ext x
  constructor
  · rintro ⟨p|⟨i,j⟩,border,rfl⟩
    · refine .inl ⟨s p,?_,(nodes p).symm⟩
      change (s p).val.2 = 1 ∨ (s p).val.2 = r ∨ _
      rw [coords]
      exact border
    exact .inr ⟨t i,(mid i).subset ⟨j,rfl⟩,(side i).mp border⟩
  rintro (⟨p,hp,rfl⟩|⟨e,he,hr⟩)
  · obtain ⟨i,rfl⟩ := s.surjective p
    refine ⟨.inl i,?_,nodes i⟩
    change (s i).val.2 = 1 ∨ (s i).val.2 = r ∨ _ at hp
    rw [coords] at hp
    exact hp
  obtain ⟨i,rfl⟩ := t.surjective e
  obtain ⟨j,hj⟩ := (mid i).symm.subset he
  exact ⟨.inr ⟨i,j⟩,(side i).mpr hr,hj⟩

end

section

open Shared
open Shared.Wall (Site Link lo hi)
open Shared.Tracks (col Mark)
open Set

variable {H : Wall G r} {M : WallGraph.Drawing G.tail G.head univ r}
  {R : WallGraph.Drawing G.tail G.head univ (h+1)}

-- The coordinate placement determines the copied paths, including
-- their subdivision vertices and their contribution to the rim.
theorem flatDividingSubwalls_aux_copyAt (a : flatDividingSubwalls_aux_index H M) (he : Even h) {x y : ℕ}
    (alg : WallGraph.Aligned M R x y) {W : Wall G (h+1)} (sub : subwall H W)
    (coord : ∀ p : Point (h+1), ∃ q : Point r,
      q.val = (p.val.1+x,p.val.2+y) ∧ W.vertex p = H.vertex q) :
    range R.nodes = W.vertices ∧ WallGraph.outline R = W.rim ∧
      ∀ c, W.corners c → ∀ i, WallGraph.endPoint R i (c i) := by
  obtain ⟨s,t,coords,ends⟩ := regularSquare_aux_coords W sub.1.2.2
  obtain ⟨p,l,place,vs,_,rim,atSite⟩ := alg.copy
  have nodes (i) : M.nodes (.inl (p i)) = W.vertex (s i) := by
    obtain ⟨q,hq,eq⟩ := coord (s i)
    rw [a.nodes,eq]
    apply congrArg H.vertex
    apply Subtype.ext
    rw [a.coords,place.column,place.level,hq,coords]
    simp only [add_comm]
  have route (i) : W.route (t i) = H.route (a.t (l i)) := by
    obtain ⟨_,_,_,_,_,_,_,copy⟩ := sub.2
    obtain ⟨e,he⟩ := copy (t i)
    have b := W.ends (t i)
    have d := H.ends (a.t (l i))
    unfold Path.between at b d
    rw [ends,he] at b
    rw [a.ends,place.left,place.right] at d
    simp only [← a.nodes,nodes] at d
    have eq : e = a.t (l i) := Subtype.ext (Subtype.ext (Prod.ext
      (H.vertex.injective ((H.ends e).1.symm.trans
        (b.1.trans (d.1.symm.trans (H.ends _).1))))
      (H.vertex.injective ((H.ends e).2.symm.trans
        (b.2.trans (d.2.symm.trans (H.ends _).2))))))
    exact eq ▸ he
  have mid (i : Link (h+1)) :
      range (fun j : Fin (M.d (l i)) ↦ M.nodes (.inr ⟨l i,j⟩)) = (W.route (t i)).internal := by
    rw [route]
    exact a.mid (l i)
  have img := flatDividingSubwalls_aux_image W s t coords ends (M.d ∘ l)
    (M.nodes ∘ WallRegion.node M.d p l) nodes mid
  refine ⟨vs.trans img.1,rim.trans img.2,?_⟩
  intro c hc i
  obtain ⟨u,hu,eq⟩ := hc i
  obtain ⟨v,rfl⟩ := s.surjective u
  refine ⟨v,?_,(atSite v).trans ((nodes v).trans hu.symm)⟩
  have odd : ¬Even (h+1) := by simp [Nat.even_add_one,he]
  rw [coords] at eq
  fin_cases i <;> simp [WallGraph.corner,odd] at eq ⊢ <;> exact eq

end

section

open Set Shared

variable {H : Wall G r} {M : WallGraph.Drawing G.tail G.head univ r}
  {R : WallGraph.Drawing G.tail G.head univ (h+1)} {X : Set U}

theorem flatDividingSubwalls_aux_connected {S : Set U} (tied : WallGraph.Tied G.tail G.head univ S)
    (ne : S.Nonempty) : G.connected S univ := by
  refine ⟨ne,?_⟩
  intro u hu v hv
  obtain ⟨n,p,⟨_,step⟩,start,stop,stay⟩ := WallGraph.travel _ _ _ _ tied u hu v hv
  have walk (i) : G.reaches S univ u (p i) := by
    induction i using Fin.induction with
    | zero => rw [start]; exact ⟨hu,hu,.refl⟩
    | succ j prev =>
      exact ⟨hu,stay ⟨_,rfl⟩,prev.2.2.tail ⟨prev.2.1,stay ⟨_,rfl⟩,step j⟩⟩
  exact stop ▸ walk (Fin.last _)

theorem flatDividingSubwalls_aux_tied (P : Path G) : WallGraph.Tied G.tail G.head univ (range P.v) := by
  intro w constant x hx y hy
  have same (i) : w (P.v 0) = w (P.v i) := by
    induction i using Fin.induction with
    | zero => rfl
    | succ j prev =>
      exact prev.trans (constant _ ⟨_,rfl⟩ _ ⟨_,rfl⟩ ⟨_,trivial,P.step j⟩)
  obtain ⟨i,rfl⟩ := hx
  obtain ⟨j,rfl⟩ := hy
  exact (same i).symm.trans (same j)

-- A path inside the compass cannot reach a deleted vertex along a
-- restored edge. Its preceding vertex would lie on the subwall, and
-- every step from the interior then stays on that subwall.
end



end GroupOptimization.DeltaModularIP.Disk
end
