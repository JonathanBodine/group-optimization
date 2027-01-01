import GeneralDeltaChallenges.Paper3WallPacking
import GeneralDeltaIP.WallGraphPair.Results

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

open Binary Relations WallGraph Subdivision Grid GroupOptimization.GeneralDeltaIP.Wall Tracks
open scoped Classical

/-!
Extend the WallGraph coordinate and connectivity proofs to order three
(height two). The wall interior still contains column 3 on row 2.
-/

def ShortCorners : Prop :=
  ∀ h, 3 ≤ h → h%2 = 1 →
    (∀ i, ∃! v, corner h i v) ∧
    (∀ i v, corner h i v → rimSite v) ∧
    (∀ i j v, corner h i v → corner h j v → i = j)

def ShortCoreTied : Prop :=
  ∀ {M V : Type} (a b : M → V) (X : Set M) (h : ℕ) (W : Drawing a b X h),
    3 ≤ h → h%2 = 1 → (core W).Nonempty ∧ Tied a b X (core W)

def ShortDrawingTied : Prop :=
  ∀ {M V : Type} (a b : M → V) (X : Set M) (h : ℕ) (W : Drawing a b X h),
    3 ≤ h → h%2 = 1 → (outline W).Nonempty ∧ Tied a b X (Set.range W.nodes)

def ShortGround : Prop :=
  ∀ {M V : Type} (a b : M → V) (X : Set M) (h : ℕ) (W : Drawing a b X h)
    (D : Set V), 3 ≤ h → h%2 = 1 → Disjoint (Set.range W.nodes) D → Grounded W D

def ShortTranslate : Prop :=
  ∀ {M V : Type} (a b : M → V) (X : Set M) (h : ℕ) (W : Drawing a b X h)
    (g i j : ℕ), 3 ≤ g → g%2 = 1 → 1 ≤ i → 1 ≤ j → i+2*g < 2*h → j+g < h →
      (i+j)%2 = 0 → ∃ R : Drawing a b X g, Aligned W R i j

def ShortTestRange : Prop :=
  ∀ {M V : Type} (a b : M → V) (X : Set M) (h g i j : ℕ) (W : Drawing a b X h)
    (R : Drawing a b X g), 3 ≤ g → g%2 = 1 → Aligned W R i j →
      Set.range R.nodes = cloth W (test h i j g)

def ShortCoreAnchors : Prop :=
  ∀ {M V : Type} (a b : M → V) (X : Set M) (h g i j : ℕ) (W : Drawing a b X h)
    (R : Drawing a b X g), 3 ≤ g → g%2 = 1 → Aligned W R i j →
      core R ⊆ pad W (centerBox h i j g)

def ShortTestEnds : Prop :=
  ∀ {M V : Type} (a b : M → V) (X : Set M) (h g i j : ℕ) (W : Drawing a b X h)
    (R : Drawing a b X g), 3 ≤ g → g%2 = 1 → Aligned W R i j →
    ∀ k v, endPoint R k v ↔ ∃ u : Site h, W.nodes (.inl u) = v ∧
      col u = i + ![2,2*g,2*g-1,1] k ∧ row u = j + ![1,1,g,g] k

section

theorem shortCorners : ShortCorners := by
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

variable {M V : Type} {a b : M → V} {X : Set M} {h : ℕ}

theorem shortMember (W : Drawing a b X h) (v : Tracks.Mark W.d) :
    W.nodes v ∈ core W ↔ v ∉ rim W.d := by
  constructor
  · exact fun h m ↦ h.2 ⟨_, m, rfl⟩
  intro off
  refine ⟨Set.mem_range_self _, ?_⟩
  rintro ⟨u, hu, eq⟩
  exact off (W.vertices eq ▸ hu)

theorem shortCoreTied : ShortCoreTied := by
  intro M V a b X h W high _
  let S := Perimeter.box (col (r := h)) row 3 (2*h-2) 2 (h-1)
  have interior (v : Site h) : ¬ rimSite v ↔ v ∈ S := by
    have hv := (wallPoints h).1 v
    unfold Point at hv
    simp only [S, Perimeter.box, Set.mem_ofPred_eq, rimSite]
    omega
  constructor
  · obtain ⟨v, x, y⟩ := (wallPoints h).2.1 3 2 (by unfold Point; split_ifs <;> omega)
    refine ⟨_, (shortMember W (.inl v)).mpr ((interior v).mpr ?_)⟩
    simp only [S, Perimeter.box, Set.mem_ofPred_eq]
    omega
  refine liftTied W _ S {i | ¬ rimLink i} (fun _ hx ↦ hx.1)
    (fun v ↦ (shortMember W (.inl v)).trans (interior v)) (fun i j ↦ shortMember W (.inr ⟨i,j⟩))
    ?_ ?_ (rectConnected h 3 (2*h-2) 2 (h-1) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega))
  · intro i left _
    have off := (interior _).mpr left
    simp only [Set.mem_ofPred_eq, rimLink]
    unfold rimSite at off
    tauto
  intro i keep
  have low := (wallPoints h).1 (lo h i)
  have up := (wallPoints h).1 (hi h i)
  unfold Point at low up
  change ¬ rimLink i at keep
  unfold rimLink at keep
  simp only [S, Perimeter.box, Set.mem_ofPred_eq]
  rcases (wallSteps h _ _).mp ⟨i, rfl, rfl⟩ with hor | vert <;> omega

theorem shortDrawingTied : ShortDrawingTied := by
  intro M V a b X h W high odd
  obtain ⟨v, hv, _⟩ := (shortCorners h high odd).1 0
  refine ⟨⟨_, .inl v, (shortCorners h high odd).2.1 0 v hv, rfl⟩, ?_⟩
  refine liftTied W _ Set.univ Set.univ le_rfl
    (fun _ ↦ iff_of_true (Set.mem_range_self _) trivial)
    (fun _ _ ↦ iff_of_true (Set.mem_range_self _) trivial)
    (fun _ _ _ ↦ trivial) (fun _ _ ↦ .inl trivial) ?_
  have eq : (Set.univ : Set (Site h)) = Perimeter.box col row 1 (2*h) 1 h := by
    ext u
    obtain ⟨l, r, b, t, _⟩ := (wallPoints h).1 u
    exact iff_of_true trivial ⟨l, r, b, t⟩
  rw [eq]
  exact Perimeter.rectTied h 1 _ 1 _ le_rfl (by omega) le_rfl le_rfl (by omega) le_rfl

end

section

theorem shortGround : ShortGround := by
  intro M V a b X h W D high odd clear
  have sub : core W ⊆ (D ∪ outline W)ᶜ := by
    rintro v ⟨hv,no⟩ (del | out)
    · exact Set.disjoint_left.mp clear hv del
    exact no out
  have comp : Component a b Set.univ (D ∪ outline W)ᶜ (core W) (room W D) :=
    makeComponent a b _ _ _ sub ((shortCoreTied a b X h W high odd).2.more (Set.subset_univ _))
  have wall : Set.range W.nodes ⊆ yard W D := by
    intro v hv
    by_cases onRim : v ∈ outline W
    · exact .inl onRim
    exact .inr (comp.contains ⟨hv,onRim⟩)
  have diff : yard W D \ outline W = room W D := by
    ext u
    exact ⟨fun h ↦ h.1.resolve_left h.2,fun h ↦ ⟨.inr h,fun o ↦ comp.within h (.inr o)⟩⟩
  refine ⟨comp,wall,diff,?_,fun _ hu ↦ .inl hu,
    (onWall W).trans (endsInside a b X h W (by omega)),?_,?_⟩
  · apply Set.disjoint_left.mpr
    rintro v (rim | inside) vd
    · exact Set.disjoint_left.mp clear (onWall W rim) vd
    exact comp.within inside (.inl vd)
  · rw [diff]
    have step (u) (hu : u ∈ room W D) (v) (edge : Adj a b Set.univ u v) :
        v ∈ yard W D ∪ D := by
      by_cases mem : v ∈ D ∪ outline W
      · exact mem.elim Or.inr (fun h ↦ .inl (.inl h))
      exact .inl (.inr (comp.extend u hu v mem edge))
    intro e touch
    have next : Adj a b Set.univ (a e) (b e) := ⟨e,trivial,.inl ⟨rfl,rfl⟩⟩
    exact touch.elim (fun h ↦ ⟨.inl (.inr h),step _ h _ next⟩)
      (fun h ↦ ⟨step _ h _ next.flip,.inl (.inr h)⟩)
  intro K boundary closed
  have carry (u) (hu : u ∈ yard W D) (hk : u ∈ K) (v) (hv : v ∈ yard W D)
      (edge : Adj a b Set.univ u v) : v ∈ K := by
    rcases edge with ⟨e,_,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
    · exact (closed e hu hv).mp hk
    exact (closed e hv hu).mpr hk
  obtain ⟨⟨corner,hc⟩,joined⟩ := shortDrawingTied a b X h W high odd
  have inK := (joined.more (Set.subset_univ _)).closed K (onWall W hc) (boundary hc)
    (fun u hu hk v hv ↦ carry u (wall hu) hk v (wall hv))
  obtain ⟨z,hz⟩ := (shortCoreTied a b X h W high odd).1
  exact Set.union_subset boundary (comp.tied.closed K (comp.contains hz) (inK hz.1)
    (fun u hu hk v hv ↦ carry u (.inr hu) hk v (.inr hv)))

end

section

open WallRegion

variable {g h i j : ℕ} {p : Site g → Site h} {l : Link g → Link h}
    {D : Link h → ℕ} {M V : Type} {a b : M → V} {X : Set M}

theorem shortNeighbor_inside (place : Placed i j p l) {u : Site g} (inner : ¬ rimSite u)
    {v : Site h} (near : far 1 (p u) v) : v ∈ Set.range p := by
  have bounds := (wallPoints g).1 u
  have inside : Point g (col v - i) (row v - j) := by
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

def ShortOnLink (e : Link h) : Tracks.Mark D → Prop :=
  Sum.elim (fun v ↦ lo h e = v ∨ hi h e = v) (fun k ↦ k.1 = e)

theorem shortOn_link (k : Steps D) :
    ShortOnLink k.1 (source (lo h) D k) ∧ ShortOnLink k.1 (target (hi h) D k) := by
  constructor
  · unfold source
    cases k.2 using Fin.cases <;> simp [ShortOnLink]
  unfold target
  cases k.2 using Fin.lastCases <;> simp [ShortOnLink]

theorem shortLink_inside (place : Placed i j p l) {e : Link h}
    {v : Tracks.Mark (D ∘ l)} (inner : v ∉ rim (D ∘ l))
    (on : ShortOnLink e (node D p l v)) : e ∈ Set.range l := by
  rcases v with u|⟨f,k⟩
  · change ¬ rimSite u at inner
    change lo h e = p u ∨ hi h e = p u at on
    have near := (wallSteps h _ _).mp ⟨e,rfl,rfl⟩
    apply (fill _ _ _ _ p l place).2
    · apply shortNeighbor_inside place inner
      rcases on with eq|eq <;> rw [← eq] <;> unfold far within close <;> omega
    apply shortNeighbor_inside place inner
    rcases on with eq|eq <;> rw [← eq] <;> unfold far within close <;> omega
  exact ⟨f,on⟩

theorem shortStep_inside (place : Placed i j p l) (W : Drawing a b X h)
    (k : Steps W.d) (v : Tracks.Mark (W.d ∘ l)) (inner : v ∉ rim (W.d ∘ l))
    (atNode : W.nodes (node W.d p l v) = a (W.steps k) ∨
      W.nodes (node W.d p l v) = b (W.steps k)) :
    k ∈ Set.range (step W.d l) := by
  have on : ShortOnLink k.1 (node W.d p l v) := by
    obtain ⟨src,tgt⟩ := shortOn_link k
    rcases W.reads k with ⟨left,right⟩ | ⟨right,left⟩ <;>
      rcases atNode with eq|eq <;> first | rw [left] at eq | rw [right] at eq
    all_goals rwa [W.vertices eq]
  have inc := shortLink_inside place inner on
  rcases k with ⟨e,n⟩
  change e ∈ Set.range l at inc
  obtain ⟨f,rfl⟩ := inc
  exact ⟨⟨f,n⟩,rfl⟩

theorem shortTranslate : ShortTranslate := by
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
    · exact shortStep_inside placed W k v (fun hv ↦ inner ⟨v,hv,eq⟩) (.inl eq)
    exact shortStep_inside placed W k v (fun hv ↦ inner ⟨v,hv,eq⟩) (.inr eq)
  obtain ⟨t,rfl⟩ := inc
  rcases R.reads t with ⟨one,two⟩|⟨one,two⟩ <;> exact ⟨⟨_,one.symm⟩,⟨_,two.symm⟩⟩

end

section

open GroupOptimization.GeneralDeltaIP.Wall Tracks

theorem shortTestSites {h g i j : ℕ} {p : Site g → Site h} {l : Link g → Link h}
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
  obtain ⟨u, x, y⟩ := (wallPoints g).2.1 (col v - i) (row v - j) (by
    simp only [test, Set.mem_ofPred_eq] at mem
    simp only [Point, odd, one_ne_zero, ite_false]
    omega)
  simp only [test, Set.mem_ofPred_eq] at mem
  exact ⟨u, (wallPoints h).2.2 _ _ (by rw [place.column]; omega) (by rw [place.level]; omega)⟩

/-- Internal subdivision vertices are retained precisely on links whose
two ends lie in the translated test set. -/
theorem shortTestRange : ShortTestRange := by
  intro M V a b X h g i j W R _ odd align
  obtain ⟨p, l, placed, nodes, _⟩ := align.copy
  rw [nodes, ← shortTestSites placed odd]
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

theorem shortCoreAnchors : ShortCoreAnchors := by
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

theorem shortTestEnds : ShortTestEnds := by
  intro M V a b X h g i j W R high odd align k v
  constructor
  · rintro ⟨u, ⟨x, y⟩, rfl⟩
    obtain ⟨z, cx, cy, eq⟩ := align.sites u
    exact ⟨z, eq.symm, by rw [cx, x], by rw [cy, y]⟩
  rintro ⟨z, rfl, x, y⟩
  obtain ⟨u, c, _⟩ := (shortCorners g high odd).1 k
  obtain ⟨w, cx, cy, eq⟩ := align.sites u
  have same : w = z := (wallPoints h).2.2 _ _ (by rw [cx, c.1, x]) (by rw [cy, c.2, y])
  exact ⟨u, c, by rw [eq, same]⟩

end

end GroupOptimization.GeneralDeltaIP.Paper.S3
