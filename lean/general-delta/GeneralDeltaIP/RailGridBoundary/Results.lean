import GeneralDeltaChallenges.RailGridLines

/-! # Disjoint intervals on the boundary of the grid -/

namespace GroupOptimization.GeneralDeltaIP.RailGrid

open Function SquareTest Records

variable {F : Type} {n p : ℕ} {dir : Bool} {f : Node p → Rim n} {g : F → Bool → Rim n}

private theorem splitSides (line : Lines f dir) (b c : Bool) (ne : b ≠ c) :
    (∀ i j, f (endpoint i b) < f (endpoint j c)) ∨
    ∀ i j, f (endpoint i c) < f (endpoint j b) := by
  cases b <;> cases c <;> first | contradiction | exact line.split | exact line.split.symm

private theorem nodeInj (line : Lines f dir) : Injective f := by
  rintro ⟨i,b,a⟩ ⟨j,c,d⟩ eq
  by_cases bc : b = c
  · subst c
    have inj : Injective (fun u ↦ f (endpoint u b)) := by
      intro u v same
      change f (endpoint u b) = f (endpoint v b) at same
      rcases lt_trichotomy (ord u) (ord v) with lt | e | gt
      · have h := line.order b u v lt
        simp [Rails.before,same] at h
      · exact finProdFinEquiv.injective e
      · have h := line.order b v u gt
        simp [Rails.before,same] at h
    have same : (i,a) = (j,d) := inj eq
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj same
    rfl
  rcases splitSides line b c bc with lt | gt
  · exact ((lt (i,a) (j,d)).ne eq).elim
  · exact ((gt (j,d) (i,a)).ne eq.symm).elim

private def interior (f : Node p → Rim n) (e : Rail p) :=
  Set.Ioo (min (f (nose e false)) (f (nose e true))) (max (f (nose e false)) (f (nose e true)))

private theorem outside (line : Lines f dir) (e : Rail p) (u : Node p) :
    f u ∉ interior f e := by
  obtain ⟨i,b,k⟩ := e
  obtain ⟨j,c,d⟩ := u
  let l : Rung p := (i,k.castSucc)
  let r : Rung p := (i,k.succ)
  let s : Rung p := (j,d)
  intro inside
  change min (f (endpoint l b)) (f (endpoint r b)) < f (endpoint s c) ∧
    f (endpoint s c) < max (f (endpoint l b)) (f (endpoint r b)) at inside
  obtain ⟨lo,hi⟩ := inside
  by_cases bc : b = c
  · subst c
    have step : (ord r).val = (ord l).val + 1 := by
      simp [l,r,ord,finProdFinEquiv]
      omega
    have alt : ord s ≤ ord l ∨ ord r ≤ ord s := by omega
    have weak (u v : Rung p) (uv : ord u ≤ ord v) :
        if (if b then !dir else dir) then f (endpoint u b) ≤ f (endpoint v b)
          else f (endpoint v b) ≤ f (endpoint u b) := by
      rcases uv.eq_or_lt with eq | lt
      · have e : u = v := finProdFinEquiv.injective eq
        subst v
        simp
      have ordUV := line.order b u v lt
      cases h : (if b then !dir else dir) <;>
        simp only [Rails.before,h,Bool.false_eq_true,↓reduceIte] at ordUV ⊢ <;> exact ordUV.le
    have lr : ord l ≤ ord r := by omega
    rcases alt with sl | rs
    · have left := weak s l sl
      have right := weak s r (sl.trans lr)
      cases h : (if b then !dir else dir) <;>
        simp only [h,Bool.false_eq_true,↓reduceIte] at left right
      · exact hi.not_ge (max_le left right)
      · exact lo.not_ge (le_min left right)
    · have left := weak l s (lr.trans rs)
      have right := weak r s rs
      cases h : (if b then !dir else dir) <;>
        simp only [h,Bool.false_eq_true,↓reduceIte] at left right
      · exact lo.not_ge (le_min left right)
      · exact hi.not_ge (max_le left right)
  rcases splitSides line b c bc with lt | gt
  · exact hi.not_ge (max_le (lt l s).le (lt r s).le)
  · exact lo.not_ge (le_min (gt s l).le (gt s r).le)

private theorem disjointInterior (line : Lines f dir) (i j : Rail p) (ne : i ≠ j) :
    Disjoint (interior f i) (interior f j) := by
  let l := fun e ↦ min (f (nose e false)) (f (nose e true))
  let r := fun e ↦ max (f (nose e false)) (f (nose e true))
  have lo (e d : Rail p) : l e ∉ interior f d := by
    unfold l
    rcases min_choice (f (nose e false)) (f (nose e true)) with h|h <;>
      rw [h] <;> exact outside line _ _
  have hi (e d : Rail p) : r e ∉ interior f d := by
    unfold r
    rcases max_choice (f (nose e false)) (f (nose e true)) with h|h <;>
      rw [h] <;> exact outside line _ _
  apply Set.disjoint_left.mpr
  intro x a b
  change l i < x ∧ x < r i at a
  change l j < x ∧ x < r j at b
  have left : l i = l j := le_antisymm
    (le_of_not_gt fun lt ↦ lo i j ⟨lt,a.1.trans b.2⟩)
    (le_of_not_gt fun lt ↦ lo j i ⟨lt,b.1.trans a.2⟩)
  have right : r i = r j := le_antisymm
    (le_of_not_gt fun lt ↦ hi j i ⟨a.1.trans b.2,lt⟩)
    (le_of_not_gt fun lt ↦ hi i j ⟨b.1.trans a.2,lt⟩)
  have same (c : Bool) : nose i c = nose j false ∨ nose i c = nose j true := by
    have bound : f (nose i c) = l i ∨ f (nose i c) = r i := by
      rcases le_total (f (nose i false)) (f (nose i true)) with le|le
      · cases c <;> simp [l,r,min_eq_left le,max_eq_right le]
      · cases c <;> simp [l,r,min_eq_right le,max_eq_left le]
    rw [left,right] at bound
    have matchEnds : f (nose i c) = f (nose j false) ∨ f (nose i c) = f (nose j true) := by
      rcases bound with h|h <;> rw [h]
      · exact min_choice _ _
      · exact max_choice _ _
    exact matchEnds.imp (fun h ↦ nodeInj line h) (fun h ↦ nodeInj line h)
  apply ne
  have s := same false
  have t := same true
  rcases i with ⟨u,c,v⟩
  rcases j with ⟨w,d,z⟩
  simp only [nose,Bool.false_eq_true,↓reduceIte,Prod.mk.injEq,Fin.ext_iff,
    Fin.val_castSucc,Fin.val_succ] at s t ⊢
  grind

private theorem onRail (j : Node p) : ∃ e : Rail p, f j ∈ railRange f e := by
  rcases j with ⟨i,b,a⟩
  have start (k : Fin 2) : f (i,b,k.castSucc) ∈ railRange f (i,b,k) :=
    ⟨min_le_left _ _, le_max_left _ _⟩
  have stop (k : Fin 2) : f (i,b,k.succ) ∈ railRange f (i,b,k) :=
    ⟨min_le_right _ _, le_max_right _ _⟩
  fin_cases a
  · exact ⟨_, start 0⟩
  · exact ⟨_, start 1⟩
  · exact ⟨_, stop 1⟩

theorem boundaryOf (betweenSlots : BetweenSlots) (safeInj : SafeInj) : Boundary := by
  intro F n p f dir g line pins
  have nodes (i) : safe 1 (f i) := by
    have := line.margin i
    unfold safe at *
    omega
  have inside {x} {i} (mem : x ∈ interior f i) : x ∈ railRange f i :=
    ⟨mem.1.le,mem.2.le⟩
  have railSafe {x} {i} (mem : x ∈ interior f i) : safe 1 x := by
    rcases i with ⟨u,b,k⟩
    exact betweenSlots (line.sideEq u b k.castSucc k.succ) (nodes _) (nodes _) (inside mem)
  have pinSafe {x} {i} (mem : x ∈ pinRange g i) : safe 1 x :=
    betweenSlots (pins.sideEq i) (pins.margin i false) (pins.margin i true) mem
  constructor
  · exact fun i _ eq ↦ nodeInj line (safeInj (nodes i) eq)
  · intro i j ne
    apply Set.disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,eq⟩
    obtain rfl := safeInj (railSafe (i := i) hx) eq.symm
    exact Set.disjoint_left.mp (disjointInterior line i j ne) hx hy
  · rintro i j ⟨x,hx,eq⟩
    obtain rfl := safeInj (nodes j) eq.symm
    exact outside line i j hx
  · intro i j ne
    apply Set.disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,eq⟩
    obtain rfl := safeInj (pinSafe (i := i) hx) eq.symm
    exact Set.disjoint_left.mp (pins.distinct i j ne) hx hy
  · rintro i j ⟨x,hx,eq⟩
    obtain rfl := safeInj (nodes j) eq.symm
    obtain ⟨e,mem⟩ := onRail (f := f) j
    exact Set.disjoint_left.mp (pins.avoid i e) hx mem
  · intro i j
    apply Set.disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,eq⟩
    obtain rfl := safeInj (pinSafe (i := i) hx) eq.symm
    exact Set.disjoint_left.mp (pins.avoid i j) hx (inside (i := j) hy)

end GroupOptimization.GeneralDeltaIP.RailGrid
