import GeneralDeltaIP.Paper3.WallSmall
noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

open Binary Relations WallGraph Subdivision Grid GroupOptimization.GeneralDeltaIP.Wall Tracks
open scoped Classical

/-!
Height-two tests. We retain the WallGraph bars, wings, tile extensions
and assembly rules, with the weaker lower bound on each central test.
-/

structure ShortFit (h x y w i j g d : ℕ) : Prop extends Square h x y w where
  smallX : x + 8 + d ≤ i
  smallY : y + 8 + d ≤ j
  bigX : i + 2*g + 8 + d ≤ x+w
  bigY : j + g + 8 + d ≤ y+w
  parity : (i+j)%2 = 0
  high : 3 ≤ g
  odd : g%2 = 1

def ShortBadTile : Prop :=
  ∀ {M V : Type} (a b : M → V) (X : Set M) (h g : ℕ) (W : Drawing a b X h)
    (R : Drawing a b X g) (B D : Set V) (d x y w i j : ℕ),
    ShortFit h x y w i j g d → Aligned W R i j → Secure W B D d → Set.range R.nodes ⊆ B →
    ¬ Good W R D → Tile W (vents W D (Set.range R.nodes)) x y w

def ShortStraight : Prop :=
  ∀ h x y w i j g d, ShortFit h x y w i j g d → ∀ v z : Site h,
    v ∈ centerBox h i j g → middle x y w z →
    (col z ≤ i ∨ i+2*g < col z ∨ row z ≤ j ∨ j+g < row z) →
      AcrossH x y w v z ∨ AcrossV x y w v z

def ShortTurned : Prop :=
  ∀ h x y w i j g d, ShortFit h x y w i j g d → ∀ v z : Site h,
    v ∈ centerBox h i j g → middle x y w z →
    ((col z = i+1 ∧ row z = j+1) ∨ (col z = i+2*g ∧ row z = j+g)) →
      AcrossH x y w v z

def ShortBarriers : Prop :=
  ∀ h x y w i j g d, ShortFit h x y w i j g d → ∀ v z : Site h,
    v ∈ centerBox h i j g → middle x y w z → z ∉ test h i j g →
      AcrossH x y w v z ∨ AcrossV x y w v z

def ShortEscaping : Prop :=
  ∀ {M V : Type} (a b : M → V) (X : Set M) (h g : ℕ) (W : Drawing a b X h)
    (R : Drawing a b X g) (B D : Set V) (d x y w i j : ℕ),
    ShortFit h x y w i j g d → Aligned W R i j → Secure W B D d → Set.range R.nodes ⊆ B →
    ¬ Divides W R D → Tile W (vents W D (Set.range R.nodes)) x y w

def ShortRays : Prop :=
  ∀ {M V : Type} (a b : M → V) (X : Set M) (h g : ℕ) (W : Drawing a b X h)
    (R : Drawing a b X g) (d x y w i j : ℕ), ShortFit h x y w i j g d → Aligned W R i j →
    let L := fun k ↦ cloth W (ray h i j g x y w k)
    (∀ k, Tied a b Set.univ (L k)) ∧ Pairwise (fun i j ↦ Disjoint (L i) (L j)) ∧
    (∀ k v, v ∈ Set.range R.nodes → (v ∈ L k ↔ endPoint R k v)) ∧
    (∀ z, W.nodes z ∈ L 3 ∪ L 1 → laneH x y w (owner W.d z)) ∧
    (∀ z, W.nodes z ∈ L 0 ∪ L 2 → laneV x y w (owner W.d z)) ∧
    (∃ v : Site h, col v = x ∧ W.nodes (.inl v) ∈ L 3) ∧
    (∃ v : Site h, col v = x+w ∧ W.nodes (.inl v) ∈ L 1) ∧
    (∃ v : Site h, row v = y ∧ W.nodes (.inl v) ∈ L 0) ∧
    (∃ v : Site h, row v = y+w ∧ W.nodes (.inl v) ∈ L 2)

def ShortCrossed : Prop :=
  ∀ {M V : Type} (a b : M → V) (X : Set M) (h g : ℕ) (W : Drawing a b X h)
    (R : Drawing a b X g) (D : Set V) (d x y w i j : ℕ),
    ShortFit h x y w i j g d → Aligned W R i j → Grounded R D → Confined W R D →
    Cross R (yard R D) → Tile W (vents W D (Set.range R.nodes)) x y w

structure ShortTestArray {p : ℕ} (h g d t l w : ℕ) (x y : Fin p → ℕ) : Prop where
  horizontal : Lineup x w
  vertical : Lineup y w
  fits : ∀ r c, ShortFit h (x c) (y r) w (x c + 8 + d) (y r + 8 + d) g d
  coverX : ∀ c, t ≤ x c ∧ x c + w + 4 ≤ t + 2*l
  coverY : ∀ r, t ≤ y r ∧ y r + w + 4 ≤ t + l

section


variable {h x y w : ℕ} {v z : Site h}

theorem shortVertical_bar (sq : Square h x y w) (mv : middle x y w v)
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

theorem shortHorizontal_bar (sq : Square h x y w) (mv : middle x y w v)
    (mz : middle x y w z) (c : ℕ)
    (sep : (row v < c ∧ c < row z) ∨ (row z < c ∧ c < row v)) :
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

theorem shortStraight : ShortStraight := by
  intro h x y w i j g d fit v z hv hz outside
  obtain ⟨sq,smallX,smallY,bigX,bigY,_,high,_⟩ := fit
  simp only [centerBox,rect,Perimeter.box,Set.mem_ofPred_eq] at hv
  have mv : middle x y w v := by unfold middle; omega
  rcases outside with left | right | top | bottom
  · exact .inr (shortVertical_bar sq mv hz (i+1) (by omega))
  · exact .inr (shortVertical_bar sq mv hz (i+2*g-1) (by omega))
  · exact .inl (shortHorizontal_bar sq mv hz (j+1) (by omega))
  exact .inl (shortHorizontal_bar sq mv hz (j+g) (by omega))

end

section

open GroupOptimization.GeneralDeltaIP.Wall Tracks

/-- The two horizontal segments are joined by the wall link in column
`c` between rows `r` and `r+1`. -/
theorem shortStepTied {h x y w c r : ℕ} (sq : Square h x y w)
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
theorem shortStepped {h x y w c r : ℕ} (sq : Square h x y w)
    (left : x+6 ≤ c) (right : c+6 ≤ x+w) (top : y+4 ≤ r) (bottom : r+5 ≤ y+w)
    (odd : (c+r)%2 = 1) (v z : Site h)
    (hold : (v ∈ rect h (x+4) (c-1) y r ∧ z ∈ rect h (c+1) (x+w-4) (r+1) (y+w)) ∨
      (v ∈ rect h (c+1) (x+w-4) (r+1) (y+w) ∧ z ∈ rect h (x+4) (c-1) y r)) :
    AcrossH x y w v z := by
  have tied := shortStepTied (c := c) (r := r) sq (by omega) (by omega) (by omega) (by omega) odd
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

theorem shortTurned : ShortTurned := by
  intro h x y w i j g d fit v z hv _ corner
  obtain ⟨sq, sx, sy, bx, by', parity, high, odd⟩ := fit
  simp only [centerBox, rect, Perimeter.box, Set.mem_ofPred_eq] at hv
  rcases corner with tl | br
  · apply shortStepped (c := i+2) (r := j+1) sq (by omega) (by omega) (by omega) (by omega) (by omega)
    right
    simp only [rect, Perimeter.box, Set.mem_ofPred_eq]
    omega
  apply shortStepped (c := i+2*g-1) (r := j+g-1) sq (by omega) (by omega) (by omega) (by omega) (by omega)
  left
  simp only [rect, Perimeter.box, Set.mem_ofPred_eq]
  omega

end

section


variable {h g d x y w i j : ℕ} {M V : Type} {a b : M → V} {X : Set M}
    {W : Drawing a b X h} {R : Drawing a b X g}

theorem shortOwner_inside {S : Set (Site h)} {z : Tracks.Mark W.d}
    (mem : W.nodes z ∈ cloth W S) : owner W.d z ∈ S := by
  apply ((anchorRead a b X h W z).2 S).1.mp mem
  cases z with
  | inl => rfl
  | inr => exact .inl rfl

theorem shortRay_overlap (fit : ShortFit h x y w i j g d) (k : Fin 4)
    {u : Site h} (hu : u ∈ test h i j g) :
    u ∈ ray h i j g x y w k ↔ col u = i + ![2,2*g,2*g-1,1] k ∧
      row u = j + ![1,1,g,g] k := by
  obtain ⟨_,_,_,_,_,_,_,_⟩ := fit
  simp only [test,Set.mem_ofPred_eq] at hu
  fin_cases k <;> simp [ray,rect,Perimeter.box] <;> omega

theorem shortRay_end (fit : ShortFit h x y w i j g d) (align : Aligned W R i j)
    (k : Fin 4) (v : V) (inside : v ∈ Set.range R.nodes) :
    v ∈ cloth W (ray h i j g x y w k) ↔ endPoint R k v := by
  rw [shortTestEnds a b X h g i j W R fit.high fit.odd align]
  rw [shortTestRange a b X h g i j W R fit.high fit.odd align] at inside
  constructor
  · rintro ⟨u|⟨e,t⟩,mem,rfl⟩
    · exact ⟨u,rfl,(shortRay_overlap fit k (shortOwner_inside inside)).mp mem⟩
    have both := ((anchorRead a b X h W (.inr ⟨e,t⟩)).2 _).1.mp inside
    have low := (shortRay_overlap fit k (both (lo h e) (.inl rfl))).mp mem.1
    have high := (shortRay_overlap fit k (both (hi h e) (.inr rfl))).mp mem.2
    have step := (wallSteps h _ _).mp ⟨e,rfl,rfl⟩
    omega
  rintro ⟨u,rfl,c,r⟩
  exact ⟨.inl u,(shortRay_overlap fit k (shortOwner_inside inside)).mpr ⟨c,r⟩,rfl⟩

theorem shortDistinct_rays (fit : ShortFit h x y w i j g d) :
    Pairwise (fun k l ↦ Disjoint (cloth W (ray h i j g x y w k))
      (cloth W (ray h i j g x y w l))) := by
  have large := fit.high
  intro k l ne
  apply Set.disjoint_left.mpr
  rintro v hk hl
  obtain ⟨z,rfl⟩ := Set.image_subset_range _ _ hk
  have one := shortOwner_inside hk
  have two := shortOwner_inside hl
  fin_cases k <;> fin_cases l <;> try exact (ne rfl).elim
  all_goals simp [ray,rect,Perimeter.box] at one two
  all_goals omega

theorem shortRays : ShortRays := by
  intro M V a b X h g W R d x y w i j fit align
  refine ⟨?_,shortDistinct_rays fit,shortRay_end fit align,?_,?_,?_,?_,?_,?_⟩
  all_goals obtain ⟨⟨left,top,right,bottom,wide⟩,sx,sy,bx,by',_,high,_⟩ := fit
  · intro k
    apply (clothTied a b X h W _ _).1
    fin_cases k <;> simp only [ray] <;> apply rectConnected <;> omega
  · rintro z (mem|mem) <;> have own := shortOwner_inside mem <;>
      simp [ray,rect,Perimeter.box] at own <;> unfold laneH <;> omega
  · rintro z (mem|mem) <;> have own := shortOwner_inside mem <;>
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

theorem shortCrossed_of_rays (extensions : ShortRays) : ShortCrossed := by
  intro M V a b X h g W R D d x y w i j fit aligned shortGround confined cross
  obtain ⟨S, sy, T, ty, apart, ⟨ts, s0, s2⟩, ⟨tt, t1, t3⟩⟩ := cross
  let L := fun k ↦ cloth W (ray h i j g x y w k)
  obtain ⟨tied, separate, ends, hor, vert, left, right, top, bottom⟩ :=
    extensions a b X h g W R d x y w i j fit aligned
  have wall (k) : L k ⊆ Set.range W.nodes := Set.image_subset_range _ _
  have attach (U : Set V) (k : Fin 4) (hit : ∃ v ∈ U, endPoint R k v) :
      (U ∩ L k).Nonempty ∧ yard R D ∩ L k ⊆ U := by
    obtain ⟨v, hv, p, hp, ep⟩ := hit
    refine ⟨⟨v, hv, (ends k v ⟨_, ep⟩).mpr ⟨p, hp, ep⟩⟩, ?_⟩
    rintro z ⟨zy, zl⟩
    obtain ⟨q, hq, eq⟩ := (ends k z (confined ⟨zy, wall k zl⟩)).mp zl
    have same := ((shortCorners g fit.high fit.odd).1 k).unique hq hp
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
  have avoid (U Z : Set V) (k : Fin 4) (sub : U ⊆ yard R D)
      (off : Disjoint U Z) (touch : yard R D ∩ L k ⊆ Z) : Disjoint U (L k) :=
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
  have uses (U : Set V) (sub : U ⊆ yard R D) (k l : Fin 4) :
      U ∪ (L k ∪ L l) ⊆ Set.range W.nodes ∪ vents W D (Set.range R.nodes) := by
    apply Set.union_subset
    · exact sub.trans ((ventYard a b X h g W R D shortGround confined).trans
        (Set.union_subset_union aligned.sub le_rfl))
    exact (Set.union_subset (wall k) (wall l)).trans Set.subset_union_left
  have lanes (z) (mem : W.nodes z ∈ yard R D) :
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
  refine ⟨_, _, clear, ⟨extend T 3 1 tt m3 m1, uses T ty 3 1, ?_,
    ⟨u, ux, .inr (.inl ul)⟩, ⟨v, vx, .inr (.inr vr)⟩⟩,
    extend S 0 2 ts m0 m2, uses S sy 0 2, ?_,
    ⟨p, py, .inr (.inl pt)⟩, ⟨q, qy, .inr (.inr qb)⟩⟩
  · exact fun z hz ↦ hz.elim (fun hit ↦ (lanes z (ty hit)).1) (hor z)
  exact fun z hz ↦ hz.elim (fun hit ↦ (lanes z (sy hit)).2) (vert z)

end

section

theorem shortBarriers_of_cases (rows : ShortStraight) (shortCorners : ShortTurned) : ShortBarriers := by
  intro h x y w i j g d fit v z inside middle off
  by_cases out : col z ≤ i ∨ i+2*g < col z ∨ row z ≤ j ∨ j+g < row z
  · exact rows h x y w i j g d fit v z inside middle out
  apply Or.inl
  apply shortCorners h x y w i j g d fit v z inside middle
  simp only [test,Set.mem_ofPred_eq] at off
  omega

end

section

theorem shortEscaping_of_barriers (split : ShortBarriers) (carry : CarryAcross) : ShortEscaping := by
  intro M V a b X h g W R B D d x y w i j fit aligned safe incl bad
  unfold Divides at bad
  push Not at bad
  obtain ⟨u,hu,_,⟨⟨n,rfl⟩,alive⟩,edge,outside⟩ := bad
  obtain ⟨m,rfl⟩ := aligned.sub hu.1
  have closeBy := safe.2 m (incl hu.1) n alive edge
  have first := shortCoreAnchors a b X h g i j W R fit.high fit.odd aligned hu
  obtain ⟨v,lv,inside⟩ := ((anchorRead a b X h W m).2 _).2.mp first
  rw [shortTestRange a b X h g i j W R fit.high fit.odd aligned,
    ((anchorRead a b X h W n).2 _).1] at outside
  push Not at outside
  obtain ⟨z,lz,off⟩ := outside
  have mid : middle x y w z := by
    have atLeft := (anchorRead a b X h W m).1 v lv
    have atRight := (anchorRead a b X h W n).1 z lz
    have := fit.smallX
    have := fit.smallY
    have := fit.bigX
    have := fit.bigY
    simp only [centerBox,rect,Perimeter.box,Set.mem_ofPred_eq] at inside
    unfold far within close at closeBy atLeft atRight
    unfold middle
    omega
  obtain ⟨J,tied,first,last,sub⟩ := useBridge W hu.1 edge
  exact carry a b X h W _ x y w v z m n J (vents_disjoint W D _) lv lz tied first last sub
    (split h x y w i j g d fit v z inside mid off)

end

section

theorem shortBarriers : ShortBarriers := shortBarriers_of_cases shortStraight shortTurned

theorem shortEscaping : ShortEscaping := shortEscaping_of_barriers shortBarriers carryAcross

theorem shortCrossed : ShortCrossed := shortCrossed_of_rays shortRays

theorem shortBadTile : ShortBadTile := by
  intro M V a b X h g W R B D d x y w i j fit placed safe sub bad
  by_cases sep : Divides W R D
  · have clear := safe.1.mono_left sub
    have base := shortGround a b X g R D fit.high fit.odd clear
    have confined := confine a b X h g W R D base placed.sub placed.stays sep
    exact shortCrossed a b X h g W R D d x y w i j fit placed base confined
      (by_contra fun no ↦ bad ⟨clear,sep,no⟩)
  exact shortEscaping a b X h g W R B D d x y w i j fit placed safe sub sep

end

end GroupOptimization.GeneralDeltaIP.Paper.S3
