import GroupOptimization.DeltaModularIP.DeepDisksAndGraphicAmalgams.FlatDividingSubwalls.Registers

noncomputable section

namespace GroupOptimization.DeltaModularIP.Disk

open Module Function Filter GroupSFM.Machine
open scoped Classical
open PlaneWall (Sphere)

variable {K U E F I J O R C : Type} [Field K] {n r h : ℕ}

variable {G : Graph U E}

section

open Set Shared Shared.WallGraph Shared.Tracks
open Shared.Wall (Site Link lo hi)

variable {g b : ℕ} {D : Set (Site r)}

private theorem flatDividingSubwalls_aux_lanes.hub (C : flatDividingSubwalls_aux_lanes r g b D) (q : Site g) :
    ∃ v ∈ C.cell q, col v = C.x (col q) ∧ Tracks.row v = C.y (Tracks.row q) := by
  obtain ⟨l,u⟩ := C.columns (col q)
  obtain ⟨t,z⟩ := C.rows (Tracks.row q)
  obtain ⟨v,hv,x,y⟩ := C.spot q _ _ l (by omega) t z
  exact ⟨v,⟨hv,.inr (.inl y)⟩,x,y⟩

private theorem flatDividingSubwalls_aux_lanes.connected (C : flatDividingSubwalls_aux_lanes r g b D) (q : Site g) :
    BoxGrid.Tied (lo r) (hi r) (C.cell q) := by
  obtain ⟨xl,xr,yt,yb⟩ := C.bounds q
  obtain ⟨l,u⟩ := C.columns (col q)
  obtain ⟨t,z⟩ := C.rows (Tracks.row q)
  by_cases clear : Disjoint (flatDividingSubwalls_aux_tile b q) D
  · have he : C.cell q = flatDividingSubwalls_aux_tile b q :=
      Subset.antisymm (fun _ h ↦ h.1) (fun _ h ↦ ⟨h,.inl clear⟩)
    rw [he]
    unfold flatDividingSubwalls_aux_tile
    apply rectConnected <;> omega
  obtain ⟨v,hv,x,y⟩ := C.hub q
  intro w hw
  have move {S : Set (Site r)} (sub : S ⊆ C.cell q)
      (conn : BoxGrid.Tied (lo r) (hi r) S) {a} (aS : a ∈ S) (vS : v ∈ S) :
      w a = w v := conn w (fun e h k ↦ hw e (sub h) (sub k)) _ aS _ vS
  have same (a) (ha : a ∈ C.cell q) : w a = w v := by
    obtain ⟨⟨a₁,a₂,a₃,a₄⟩,hh⟩ := ha
    rcases hh.resolve_left clear with h|⟨h,k⟩
    · apply move (S := rect r (b*col q) (b*(col q+1)-1) (C.y (Tracks.row q)) (C.y (Tracks.row q)))
      · rintro i ⟨j,k,s,e⟩
        exact ⟨⟨j,k,by omega,by omega⟩,.inr (.inl (by omega))⟩
      · apply rectConnected <;> omega
      · exact ⟨a₁,a₂,by omega,by omega⟩
      exact ⟨by omega,by omega,by omega,by omega⟩
    apply move (S := rect r (C.x (col q)) (C.x (col q)+1) (b*Tracks.row q) (b*(Tracks.row q+1)-1))
    · rintro i ⟨j,k',s,e⟩
      exact ⟨⟨by omega,by omega,s,e⟩,.inr (.inr ⟨j,k'⟩)⟩
    · apply rectConnected <;> omega
    · exact ⟨h,k,a₃,a₄⟩
    exact ⟨by omega,by omega,by omega,by omega⟩
  exact fun a ha d hd ↦ (same _ ha).trans (same _ hd).symm

theorem flatDividingSubwalls_aux_tile.unique {v : Site r} {q z : Site g}
    (a : v ∈ flatDividingSubwalls_aux_tile b q) (c : v ∈ flatDividingSubwalls_aux_tile b z) (pos : 0 < b) : q = z := by
  obtain ⟨a₁,a₂,a₃,a₄⟩ := a
  obtain ⟨c₁,c₂,c₃,c₄⟩ := c
  have eq {x y j : ℕ} (l : b*x ≤ j) (u : j ≤ b*(x+1)-1)
      (l' : b*y ≤ j) (u' : j ≤ b*(y+1)-1) : x = y := by
    rw [Nat.mul_succ] at u u'
    rcases lt_trichotomy x y with h|h|h
    · have k := Nat.mul_le_mul_left b (show x+1 ≤ y from h)
      rw [Nat.mul_succ] at k
      omega
    · exact h
    have k := Nat.mul_le_mul_left b (show y+1 ≤ x from h)
    rw [Nat.mul_succ] at k
    omega
  exact (wallPoints g).2.2 _ _ (eq a₁ a₂ c₁ c₂) (eq a₃ a₄ c₃ c₄)

private theorem flatDividingSubwalls_aux_lanes.touch (C : flatDividingSubwalls_aux_lanes r g b D) (q s : Site g)
    (e : Link g) (a : lo g e = q) (z : hi g e = s) :
    ∃ j, lo r j ∈ C.cell q ∧ hi r j ∈ C.cell s := by
  have step := (wallSteps g q s).mp ⟨e,a,z⟩
  obtain ⟨l,u⟩ := C.columns (col q)
  obtain ⟨t,v⟩ := C.rows (Tracks.row q)
  obtain ⟨l',u'⟩ := C.columns (col s)
  obtain ⟨t',v'⟩ := C.rows (Tracks.row s)
  rcases step with ⟨hx,hy⟩|⟨hx,hy,_⟩
  · rw [← hy] at t' v'
    obtain ⟨i,hi,ix,iy⟩ := C.spot q (b*col s-1) _ (by rw [← hx]; omega) (by rw [← hx]; omega) t v
    obtain ⟨j,hj,jx,jy⟩ := C.spot s (b*col s) (C.y (Tracks.row q)) le_rfl
      (by omega) (by rw [← hy]; exact t) (by rw [← hy]; exact v)
    have h : 0 < b*col s := by rw [← hx]; omega
    obtain ⟨k,ka,kb⟩ := (wallSteps r i j).mpr (.inl ⟨by omega,by omega⟩)
    rw [hy] at jy
    exact ⟨k,ka.symm ▸ (show i ∈ C.cell q from ⟨hi,.inr (.inl iy)⟩),
      kb.symm ▸ (show j ∈ C.cell s from ⟨hj,.inr (.inl jy)⟩)⟩
  obtain ⟨x,xa,xb,xh⟩ : ∃ x, C.x (col q) ≤ x ∧ x ≤ C.x (col q)+1 ∧
      (x+(b*Tracks.row s-1))%2 = 1 := by
    by_cases h : (C.x (col q)+(b*Tracks.row s-1))%2 = 1
    · exact ⟨_,le_rfl,Nat.le_succ _,h⟩
    exact ⟨C.x (col q)+1,by omega,le_rfl,by omega⟩
  obtain ⟨i,hi,ix,iy⟩ := C.spot q x (b*Tracks.row s-1)
    (by omega) (by omega) (by rw [← hy]; omega) (by rw [← hy]; omega)
  obtain ⟨j,hj,jx,jy⟩ := C.spot s x (b*Tracks.row s)
    (by rw [← hx]; omega) (by rw [← hx]; omega) le_rfl (by omega)
  have h : 0 < b*Tracks.row s := by rw [← hy]; omega
  obtain ⟨k,ka,kb⟩ := (wallSteps r i j).mpr (.inr ⟨by omega,by omega,by omega⟩)
  refine ⟨k,?_,?_⟩
  · rw [ka]
    exact ⟨hi,.inr (.inr ⟨by omega,by omega⟩)⟩
  rw [kb]
  rw [hx] at xa xb
  exact ⟨hj,.inr (.inr ⟨by omega,by omega⟩)⟩

end

section

open Set Shared Shared.WallGraph Shared.Tracks
open Shared.Wall (Site Link lo hi)

variable {g b k : ℕ} {D : Set (Site r)} {J : Type}

private theorem flatDividingSubwalls_aux_cleanPair (A : U → ℕ) {T : Set U} (fin : T.Finite)
    (few : T.ncard ≤ k) (l : ℕ) :
    ∃ x, l ≤ x ∧ x+1 < l+2*(k+1) ∧ ∀ v ∈ T, x ≤ A v → A v ≤ x+1 → False := by
  by_contra! h
  have hits (i : Fin (k+1)) : ∃ v ∈ T, l+2*i.val ≤ A v ∧ A v ≤ l+2*i.val+1 :=
    by simpa only [and_true] using h (l+2*i.val) (by omega) (by omega)
  choose v mem bounds using hits
  have inj : Injective v := by
    intro i j eq
    have a := bounds i
    rw [eq] at a
    have c := bounds j
    exact Fin.ext (by omega)
  have n := ncard_le_ncard (show range v ⊆ T from range_subset_iff.mpr mem) fin
  rw [ncard_range_of_injective inj,Nat.card_fin] at n
  omega

theorem flatDividingSubwalls_aux_lanes.exists (few : D.ncard ≤ k) (wide : 2*(k+1) ≤ b)
    (room : b*(g+1) ≤ r) : Nonempty (flatDividingSubwalls_aux_lanes r g b D) := by
  choose x xmin xmax offX using fun i ↦ flatDividingSubwalls_aux_cleanPair col D.toFinite few (b*i)
  choose y ymin ymax offY using fun i ↦ flatDividingSubwalls_aux_cleanPair Tracks.row D.toFinite few (b*i)
  refine ⟨⟨by omega,room,x,y,?_,?_,offX,?_⟩⟩
  · intro i
    rw [Nat.mul_succ]
    exact ⟨xmin i,(xmax i).trans_le (Nat.add_le_add_left wide _)⟩
  · intro j
    rw [Nat.mul_succ]
    exact ⟨ymin j,by have := ymax j; omega⟩
  intro j v hv h
  exact offY j v hv (by omega) (by omega)

def flatDividingSubwalls_aux_lanes.mesh (C : flatDividingSubwalls_aux_lanes r g b D)
    (M : WallGraph.Drawing G.tail G.head univ r)
    {f : U → J} (tags : ∀ x y, f x = f y → flatDividingSubwalls_aux_tags M x = flatDividingSubwalls_aux_tags M y) :
    flatDividingSubwalls_aux_mesh g G f where
  block q := flatDividingSubwalls_aux_liftSites M (C.cell q)
  live q := by
    obtain ⟨v,hv,_⟩ := C.hub q
    exact ⟨_,(flatDividingSubwalls_aux_liftSites.atNode _ (.inl v)).mpr hv⟩
  tied q := flatDividingSubwalls_aux_liftSites.tied (C.connected q)
  dis := by
    intro q z ne
    apply flatDividingSubwalls_aux_liftSites.disjoint
    exact Set.disjoint_left.mpr fun _ a c ↦ ne (flatDividingSubwalls_aux_tile.unique a.1 c.1 (by have := C.width; omega))
  edge e := by
    obtain ⟨j,l,h⟩ := C.touch _ _ e rfl rfl
    exact flatDividingSubwalls_aux_liftSites.bridge j l h
  read q := flatDividingSubwalls_aux_liftSites.read tags _

end

section

open Set Shared Shared.WallGraph Shared.Tracks
open Shared.Wall (Site Link lo hi)

variable {g b s : ℕ}

theorem flatDividingSubwalls_aux_quotient (b x : ℕ) (pos : 0 < b) :
    b*(x/b) ≤ x ∧ x < b*(x/b+1) := by
  constructor
  · exact Nat.mul_div_le x b
  rw [mul_comm]
  exact (Nat.div_lt_iff_lt_mul pos).mp (by omega)

theorem flatDividingSubwalls_aux_tile.locate (v : Site r) (pos : 0 < b)
    (room : r < b*(g+2)) (deep : inside v (b*(s+5))) :
    ∃ q : Site g, v ∈ flatDividingSubwalls_aux_tile b q ∧ inside q s := by
  obtain ⟨lx,rx,ly,ry⟩ := deep
  have xl : s+5 ≤ col v/b := (Nat.le_div_iff_mul_le pos).mpr (by rwa [mul_comm])
  have yl : s+5 ≤ Tracks.row v/b := (Nat.le_div_iff_mul_le pos).mpr (by rwa [mul_comm])
  have xu : col v/b+(s+5) < 2*(g+2) := by
    refine Nat.lt_of_mul_lt_mul_left (show b * _ < b * _ from ?_)
    rw [Nat.mul_add,mul_left_comm b 2]
    have := Nat.mul_div_le (col v) b
    omega
  have yu : Tracks.row v/b+(s+5) < g+2 := by
    refine Nat.lt_of_mul_lt_mul_left (show b * _ < b * _ from ?_)
    rw [Nat.mul_add]
    have := Nat.mul_div_le (Tracks.row v) b
    omega
  obtain ⟨q,h,k⟩ := (wallPoints g).2.1 (col v/b) (Tracks.row v/b) (by unfold Tracks.Point; split_ifs <;> omega)
  obtain ⟨a,c⟩ := flatDividingSubwalls_aux_quotient b (col v) pos
  obtain ⟨d,e⟩ := flatDividingSubwalls_aux_quotient b (Tracks.row v) pos
  refine ⟨q,?_,by unfold inside; omega⟩
  simp only [flatDividingSubwalls_aux_tile,rect,Perimeter.box,Set.mem_setOf_eq,h,k]
  omega

theorem flatDividingSubwalls_aux_tile.near {v w : Site r} {q z : Site g} (pos : 0 < b)
    (h : v ∈ flatDividingSubwalls_aux_tile b q) (k : w ∈ flatDividingSubwalls_aux_tile b z)
    (small : far s q z) : far (b*(s+1)) v w := by
  have le {a d i j : ℕ} (l : b*i ≤ a) (u : d ≤ b*(j+1)-1) (hd : j ≤ i+s) :
      d ≤ a+b*(s+1) := by
    have hh := Nat.mul_le_mul_left b (show j+1 ≤ i+(s+1) by omega)
    rw [Nat.mul_add b i] at hh
    omega
  obtain ⟨a,c,d,e⟩ := h
  obtain ⟨a',c',d',e'⟩ := k
  exact ⟨⟨le a' c small.1.1,le a c' small.1.2⟩,le d' e small.2.1,le d e' small.2.2⟩

end

section

open Set Shared Shared.WallGraph Shared.Tracks
open Shared.Wall (Site Link lo hi)

variable {b s p u m : ℕ} {Γ : Graph (Fin u) (Fin m)} {J : Type}

private theorem flatDividingSubwalls_aux_tile.same {a z : Site r} {g : ℕ} {q : Site g}
    (pos : 0 < b) (h : a ∈ flatDividingSubwalls_aux_tile b q) (k : z ∈ flatDividingSubwalls_aux_tile b q) :
    far b a z := by
  simpa using flatDividingSubwalls_aux_tile.near (s := 0) pos h k (by unfold far within close; omega)

-- Graph Minors XIII (7.4), with the centres omitted as in (7.6).
-- The integer coordinates used below are those of the first end of
-- the subdivided link. No choice depends on the length of a link.
private theorem flatDividingSubwalls_aux_spacedChords (M : WallGraph.Drawing Γ.tail Γ.head univ r)
    {f : Fin u → J} (tags : ∀ x y, f x = f y → flatDividingSubwalls_aux_tags M x = flatDividingSubwalls_aux_tags M y)
    (D : Set (Site r)) (wide : 2*(D.ncard+1) ≤ b)
    (high : b*(2*spacing p+1) ≤ r)
    (q : CliqueEdge p × Bool → Site r) (S : CliqueEdge p → Set (Fin u))
    (deep : ∀ i, inside (q i) (b*(spacing p+5)))
    (sep : ∀ i j, far (b*(spacing p+1)) (q i) (q j) → i = j)
    (avoid : ∀ i v, v ∈ D → ¬ far b (q i) v)
    (conn : ∀ e, Tied Γ.tail Γ.head univ (S e))
    (contact : ∀ e y, ∃ v ∈ S e, flatDividingSubwalls_aux_own M v = some (q (e,y)))
    (only : ∀ e v, v ∈ S e → ∀ z, flatDividingSubwalls_aux_own M v = some z → z ∈ D ∨ ∃ y, z = q (e,y))
    (apart : Pairwise (fun e j ↦ Disjoint (S e) (S j)))
    (read : ∀ e, flatDividingSubwalls_aux_respects f (S e)) :
    ∃ A B, Model Γ (clique p) (flatDividingSubwalls_aux_extendBranch Γ A B) ∧
      (∀ i, flatDividingSubwalls_aux_respects f (A i)) ∧ ∀ e, flatDividingSubwalls_aux_respects f (B e) := by
  let g := r/b-1
  have pos : 0 < b := by omega
  have bound : 2*spacing p+1 ≤ r/b := (Nat.le_div_iff_mul_le pos).mpr (by rwa [mul_comm])
  have eq : r/b = g+1 := by unfold g; omega
  obtain ⟨up,down⟩ := flatDividingSubwalls_aux_quotient b r pos
  rw [eq] at up down
  obtain ⟨C⟩ := flatDividingSubwalls_aux_lanes.exists (D := D) le_rfl wide up
  choose w mem good using fun i ↦ flatDividingSubwalls_aux_tile.locate (g := g) (q i) pos down (deep i)
  refine (C.mesh M tags).assemble w S (by omega) good ?_ conn ?_ ?_ apart read
  · exact fun i j near ↦ sep i j (flatDividingSubwalls_aux_tile.near pos (mem i) (mem j) near)
  · intro e y
    obtain ⟨v,hv,owner⟩ := contact e y
    refine ⟨v,hv,q (e,y),⟨mem _,.inl ?_⟩,owner⟩
    exact Set.disjoint_left.mpr fun z hz hd ↦ avoid (e,y) z hd (flatDividingSubwalls_aux_tile.same pos (mem _) hz)
  rintro e t ⟨v,hv,z,hz,owner⟩
  rcases only e v hv z owner with h|⟨y,rfl⟩
  · exact False.elim (Set.disjoint_left.mp (C.clear _) hz h)
  exact ⟨y,flatDividingSubwalls_aux_tile.unique hz.1 (mem _) pos⟩

end

section

open Set

variable {c d : ℕ} {P : flatDividingSubwalls_aux_inp r → flatDividingSubwalls_aux_mem → Prop}

-- Graph Minors XIII (7.5). The first intersection starting at
-- the end in the wall has the largest rank counted from the centre.
private def flatDividingSubwalls_aux_highest (a : ∀ i : flatDividingSubwalls_aux_inp r, Fin i.u → ℕ) (i : flatDividingSubwalls_aux_inp r) (k : ℕ) :=
  (Finset.univ.filter (fun j : Fin i.u ↦ j.val < k)).sup
    (fun j ↦ min (a i j) (flatDividingSubwalls_aux_origin i))

private theorem flatDividingSubwalls_aux_highest.le (a : ∀ i : flatDividingSubwalls_aux_inp r, Fin i.u → ℕ) (i k) :
    flatDividingSubwalls_aux_highest a i k ≤ flatDividingSubwalls_aux_origin i :=
  Finset.sup_le fun _ _ ↦ min_le_right ..

private theorem flatDividingSubwalls_aux_highest.step (a : ∀ i : flatDividingSubwalls_aux_inp r, Fin i.u → ℕ) (i) (v : Fin i.u) :
    flatDividingSubwalls_aux_highest a i (v.val+1) = max (min (a i v) (flatDividingSubwalls_aux_origin i)) (flatDividingSubwalls_aux_highest a i v.val) := by
  have eq : Finset.univ.filter (fun j : Fin i.u ↦ j.val < v.val+1) =
      insert v (Finset.univ.filter (fun j : Fin i.u ↦ j.val < v.val)) := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,Fin.ext_iff]
    omega
  unfold flatDividingSubwalls_aux_highest
  rw [eq,Finset.sup_insert]

private theorem flatDividingSubwalls_aux_highest.eq (a : ∀ i : flatDividingSubwalls_aux_inp r, Fin i.u → ℕ) (i) (v : Fin i.u)
    (bound : a i v ≤ flatDividingSubwalls_aux_origin i) (top : ∀ j, a i j ≤ a i v) :
    flatDividingSubwalls_aux_highest a i i.u = a i v := by
  refine le_antisymm (Finset.sup_le fun j _ ↦ (min_le_left ..).trans (top j)) ?_
  apply le_trans (min_eq_left bound).ge
  exact Finset.le_sup (f := fun j ↦ min (a i j) (flatDividingSubwalls_aux_origin i))
    (Finset.mem_filter.mpr ⟨Finset.mem_univ v,v.isLt⟩)

private theorem flatDividingSubwalls_aux_archive.highest (A : flatDividingSubwalls_aux_archive c d P) (gap : c < d)
    (a : ∀ i : flatDividingSubwalls_aux_inp r, Fin i.u → ℕ)
    (read : flatDividingSubwalls_aux_key (flatDividingSubwalls_aux_rowAt P .vertices) (fun z ↦ a z.1 z.2)) :
    ∃ Q, flatDividingSubwalls_aux_pass r P Q ∧ flatDividingSubwalls_aux_archive (c+1) d Q ∧ (∀ i w, Q i w → P i w) ∧
      flatDividingSubwalls_aux_key Q (fun i ↦ flatDividingSubwalls_aux_highest a i i.u) := by
  refine A.remember gap _ (fun i ↦ flatDividingSubwalls_aux_highest.le a i i.u) ?_
  have size : flatDividingSubwalls_aux_key (flatDividingSubwalls_aux_rowAt P .vertices) (fun z ↦ flatDividingSubwalls_aux_origin z.1) := by
    exact flatDividingSubwalls_aux_key.base Sigma.fst (fun _ _ p ↦ A.stable.heap _ _ p.1)
  have value : flatDividingSubwalls_aux_key (flatDividingSubwalls_aux_rowAt P .vertices) (fun z ↦ min (a z.1 z.2) (flatDividingSubwalls_aux_origin z.1)) := by
    apply ((read.le size).choose read size).congr
    intro z
    split <;> omega
  have v := value.inFold (flatDividingSubwalls_aux_highest a)
  have u := flatDividingSubwalls_aux_key.foldRead A.stable .vertices (flatDividingSubwalls_aux_highest a)
  apply flatDividingSubwalls_aux_pass.fold A.stable .vertices (flatDividingSubwalls_aux_highest a) (by simp [flatDividingSubwalls_aux_highest])
    (fun _ _ _ ↦ flatDividingSubwalls_aux_highest.le ..)
  apply ((v.le u).choose u v).congr
  rintro ⟨i,j⟩
  dsimp only
  refine Eq.trans ?_ (flatDividingSubwalls_aux_highest.step a i j).symm
  split <;> omega

end

section

open Set

variable {c d : ℕ} {P : flatDividingSubwalls_aux_inp r → flatDividingSubwalls_aux_mem → Prop} {I : Type}

private theorem flatDividingSubwalls_aux_archive.highestMany (A : flatDividingSubwalls_aux_archive c d P)
    (a : I → ∀ i : flatDividingSubwalls_aux_inp r, Fin i.u → ℕ)
    (read : ∀ k, flatDividingSubwalls_aux_key (flatDividingSubwalls_aux_rowAt P .vertices) (fun z ↦ a k z.1 z.2))
    (L : Finset I) (room : c+L.card ≤ d) :
    ∃ Q, flatDividingSubwalls_aux_pass r P Q ∧ flatDividingSubwalls_aux_archive (c+L.card) d Q ∧ (∀ i w, Q i w → P i w) ∧
      ∀ k ∈ L, flatDividingSubwalls_aux_key Q (fun i ↦ flatDividingSubwalls_aux_highest (a k) i i.u) := by
  induction L using Finset.induction_on with
  | empty =>
    simp only [Finset.card_empty,add_zero]
    exact ⟨P,flatDividingSubwalls_aux_pass.fixed flatDividingSubwalls_aux_fast.idle (fun _ _ q ↦ q),A,fun _ _ q ↦ q,by simp⟩
  | @insert j L fresh ih =>
    rw [Finset.card_insert_of_notMem fresh,← add_assoc] at room ⊢
    obtain ⟨Q,run,g,keep,prev⟩ := ih (by omega)
    obtain ⟨T,pass,b,old,last⟩ := g.highest room (a j)
      ((read j).pull id (fun _ _ q ↦ ⟨keep _ _ q.1,q.2⟩))
    refine ⟨T,run.seq pass,b,fun _ _ q ↦ keep _ _ (old _ _ q),?_⟩
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl|h
    · exact last
    exact (prev k h).pull id old

private def flatDividingSubwalls_aux_hitPosition (a : I → ∀ i : flatDividingSubwalls_aux_inp r, Fin i.u → ℕ)
    (j : I × I) (i : flatDividingSubwalls_aux_inp r) (v : Fin i.u) :=
  if 0 < a j.2 i v then a j.1 i v else 0

def flatDividingSubwalls_aux_firstContact (a : I → ∀ i : flatDividingSubwalls_aux_inp r, Fin i.u → ℕ)
    (j : I × I) (i : flatDividingSubwalls_aux_inp r) := flatDividingSubwalls_aux_highest (flatDividingSubwalls_aux_hitPosition a j) i i.u

private def flatDividingSubwalls_aux_placeOn (a : I → ∀ i : flatDividingSubwalls_aux_inp r, Fin i.u → ℕ)
    (j : I × I) (i : flatDividingSubwalls_aux_inp r) (v : Fin i.u) :=
  if a j.1 i v = flatDividingSubwalls_aux_firstContact a j i then a j.2 i v else 0

def flatDividingSubwalls_aux_placeHit (a : I → ∀ i : flatDividingSubwalls_aux_inp r, Fin i.u → ℕ)
    (j : I × I) (i : flatDividingSubwalls_aux_inp r) := flatDividingSubwalls_aux_highest (flatDividingSubwalls_aux_placeOn a j) i i.u

-- For each pair of arms store the first meeting, in both orders
-- of traversal of the two paths. No vertex numbers are guessed.
private theorem flatDividingSubwalls_aux_archive.intersections [Finite I] (A : flatDividingSubwalls_aux_archive c d P)
    (a : I → ∀ i : flatDividingSubwalls_aux_inp r, Fin i.u → ℕ)
    (read : ∀ k, flatDividingSubwalls_aux_key (flatDividingSubwalls_aux_rowAt P .vertices) (fun z ↦ a k z.1 z.2)) :
    ∃ c' d' Q, flatDividingSubwalls_aux_pass r P Q ∧ flatDividingSubwalls_aux_archive c' d' Q ∧ (∀ i w, Q i w → P i w) ∧
      (∀ j, flatDividingSubwalls_aux_key Q (flatDividingSubwalls_aux_firstContact a j)) ∧ (∀ j, flatDividingSubwalls_aux_key Q (flatDividingSubwalls_aux_placeHit a j)) := by
  let _ := Fintype.ofFinite I
  let L : Finset (I × I) := Finset.univ
  obtain ⟨R,pre,g,sub⟩ := A.grow (c+2*L.card)
  have first (j : I × I) : flatDividingSubwalls_aux_key (flatDividingSubwalls_aux_rowAt R .vertices)
      (fun z ↦ flatDividingSubwalls_aux_hitPosition a j z.1 z.2) := by
    have key := (((flatDividingSubwalls_aux_key.const 0).lt (read j.2)).choose (read j.1) (flatDividingSubwalls_aux_key.const 0))
    apply (key.pull (Q := flatDividingSubwalls_aux_rowAt R .vertices) id (fun _ _ q ↦ ⟨sub _ _ q.1,q.2⟩)).congr
    intro z
    simp only [flatDividingSubwalls_aux_hitPosition,id_eq]
  obtain ⟨T,scan,b,old,hits⟩ := g.highestMany _ first L (by omega)
  have seen (j) : flatDividingSubwalls_aux_key T (flatDividingSubwalls_aux_firstContact a j) := hits j (Finset.mem_univ j)
  have second (j : I × I) : flatDividingSubwalls_aux_key (flatDividingSubwalls_aux_rowAt T .vertices)
      (fun z ↦ flatDividingSubwalls_aux_placeOn a j z.1 z.2) := by
    have key (k) : flatDividingSubwalls_aux_key (flatDividingSubwalls_aux_rowAt T .vertices) (fun z ↦ a k z.1 z.2) :=
      (read k).pull id (fun _ _ q ↦ ⟨sub _ _ (old _ _ q.1),q.2⟩)
    apply (((key j.1).eq ((seen j).pull Sigma.fst (fun _ _ q ↦ q.1))).choose
      (key j.2) (flatDividingSubwalls_aux_key.const 0)).congr
    intro z
    simp only [flatDividingSubwalls_aux_placeOn]
    split_ifs <;> rfl
  obtain ⟨Q,pass,h,keep,places⟩ := b.highestMany _ second L (by omega)
  exact ⟨_,_,Q,pre.seq (scan.seq pass),h,fun _ _ q ↦ sub _ _ (old _ _ (keep _ _ q)),
    fun j ↦ (seen j).pull id keep,fun j ↦ places j (Finset.mem_univ j)⟩

end

section

open Set Shared Shared.WallGraph

variable {I J : Type} {c d p t : ℕ} {P : flatDividingSubwalls_aux_inp r → flatDividingSubwalls_aux_mem → Prop}

structure flatDividingSubwalls_aux_orderKnown (f : U → J) (a : I → U → ℕ)
    (h z : I × I → ℕ) : Prop where
  onArm : ∀ i, flatDividingSubwalls_aux_respects f {v | 0 < a i v}
  last : ∀ j : I × I, flatDividingSubwalls_aux_respects f {v | h j ≤ a j.1 v}
  lower : ∀ j : I × I, flatDividingSubwalls_aux_respects f {v | z j ≤ a j.2 v}
  upper : ∀ j : I × I, flatDividingSubwalls_aux_respects f {v | a j.2 v ≤ z j}

set_option maxHeartbeats 800000 in
theorem flatDividingSubwalls_aux_archive.ordered [Finite I] (A : flatDividingSubwalls_aux_archive c d P)
    (M : ∀ i : flatDividingSubwalls_aux_inp r, WallGraph.Drawing i.G.tail i.G.head univ (r+1))
    (tags : ∀ k, flatDividingSubwalls_aux_pred (flatDividingSubwalls_aux_rowAt P .vertices) (fun z ↦ flatDividingSubwalls_aux_tags (M z.1) z.2 = k))
    (a : I → ∀ i : flatDividingSubwalls_aux_inp r, Fin i.u → ℕ)
    (read : ∀ k, flatDividingSubwalls_aux_key (flatDividingSubwalls_aux_rowAt P .vertices) (fun z ↦ a k z.1 z.2))
    (ok : ∀ i w, P i w → ∀ {J : Type} (f : Fin i.u → J),
      (∀ x y, f x = f y → flatDividingSubwalls_aux_tags (M i) x = flatDividingSubwalls_aux_tags (M i) y) →
      flatDividingSubwalls_aux_orderKnown f (fun j ↦ a j i) (fun j ↦ flatDividingSubwalls_aux_firstContact a j i) (fun j ↦ flatDividingSubwalls_aux_placeHit a j i) →
      ∃ B C, Model i.G (clique p) (flatDividingSubwalls_aux_extendBranch i.G B C) ∧
        (∀ j, flatDividingSubwalls_aux_respects f (B j)) ∧ ∀ j, flatDividingSubwalls_aux_respects f (C j)) :
    flatDividingSubwalls_aux_schedule r P (flatDividingSubwalls_aux_accepted p t h) := by
  obtain ⟨_,_,Q,pass,b,keep,hits,places⟩ := A.intersections a read
  let f (i : flatDividingSubwalls_aux_inp r) (v : Fin i.u) :=
    (flatDividingSubwalls_aux_tags (M i) v,{j | 0 < a j i v},
      {j : I × I | flatDividingSubwalls_aux_firstContact a j i ≤ a j.1 i v},
      {j : I × I | flatDividingSubwalls_aux_placeHit a j i ≤ a j.2 i v},
      {j : I × I | a j.2 i v ≤ flatDividingSubwalls_aux_placeHit a j i})
  apply pass.schedule.seq
  apply b.byConnectors f
  · rintro ⟨k,S,F,L,T⟩
    have rA (j) : flatDividingSubwalls_aux_key (flatDividingSubwalls_aux_rowAt Q .vertices) (fun z ↦ a j z.1 z.2) :=
      (read j).pull id (fun _ _ q ↦ ⟨keep _ _ q.1,q.2⟩)
    have rH (j) : flatDividingSubwalls_aux_key (flatDividingSubwalls_aux_rowAt Q .vertices) (fun z ↦ flatDividingSubwalls_aux_firstContact a j z.1) :=
      (hits j).pull Sigma.fst (fun _ _ q ↦ q.1)
    have rZ (j) : flatDividingSubwalls_aux_key (flatDividingSubwalls_aux_rowAt Q .vertices) (fun z ↦ flatDividingSubwalls_aux_placeHit a j z.1) :=
      (places j).pull Sigma.fst (fun _ _ q ↦ q.1)
    have u := flatDividingSubwalls_aux_pred.pattern (Q := flatDividingSubwalls_aux_rowAt Q .vertices)
      (fun j z ↦ 0 < a j z.1 z.2) (fun j ↦ (flatDividingSubwalls_aux_key.const 0).lt (rA j)) S
    have v := flatDividingSubwalls_aux_pred.pattern (Q := flatDividingSubwalls_aux_rowAt Q .vertices)
      (fun j z ↦ flatDividingSubwalls_aux_firstContact a j z.1 ≤ a j.1 z.1 z.2) (fun j ↦ (rH j).le (rA j.1)) F
    have l := flatDividingSubwalls_aux_pred.pattern (Q := flatDividingSubwalls_aux_rowAt Q .vertices)
      (fun j z ↦ flatDividingSubwalls_aux_placeHit a j z.1 ≤ a j.2 z.1 z.2) (fun j ↦ (rZ j).le (rA j.2)) L
    have w := flatDividingSubwalls_aux_pred.pattern (Q := flatDividingSubwalls_aux_rowAt Q .vertices)
      (fun j z ↦ a j.2 z.1 z.2 ≤ flatDividingSubwalls_aux_placeHit a j z.1) (fun j ↦ (rA j.2).le (rZ j)) T
    have m : flatDividingSubwalls_aux_pred (flatDividingSubwalls_aux_rowAt Q .vertices) (fun z ↦ flatDividingSubwalls_aux_tags (M z.1) z.2 = k) :=
      (tags k).pull id (fun _ _ q ↦ ⟨keep _ _ q.1,q.2⟩)
    exact (m.and (u.and (v.and (l.and w)))).congr fun _ ↦ by simp only [f,Prod.mk.injEq]
  intro i w hw
  apply ok i w (keep i w hw) (f i) (fun _ _ eq ↦ congrArg Prod.fst eq)
  exact ⟨fun j _ _ eq ↦ (Set.ext_iff.mp (congrArg (fun u ↦ u.2.1) eq) j).mp,
    fun j _ _ eq ↦ (Set.ext_iff.mp (congrArg (fun u ↦ u.2.2.1) eq) j).mp,
    fun j _ _ eq ↦ (Set.ext_iff.mp (congrArg (fun u ↦ u.2.2.2.1) eq) j).mp,
    fun j _ _ eq ↦ (Set.ext_iff.mp (congrArg (fun u ↦ u.2.2.2.2) eq) j).mp⟩

end

section

open Set Shared Shared.WallGraph

variable {a : U → ℕ} {T : Path G}

theorem flatDividingSubwalls_aux_rankedArm.mem (H : flatDividingSubwalls_aux_rankedArm T a) (v : U) :
    0 < a v ↔ v ∈ range T.v := by
  constructor
  · exact fun pos ↦ Classical.byContradiction fun no ↦ pos.ne' (H.2 v no)
  rintro ⟨j,rfl⟩
  rw [H.1]
  omega

theorem flatDividingSubwalls_aux_rankedArm.unique (H : flatDividingSubwalls_aux_rankedArm T a) {v w : U}
    (pos : 0 < a v) (eq : a v = a w) : v = w := by
  obtain ⟨i,rfl⟩ := (H.mem v).mp pos
  obtain ⟨j,rfl⟩ := (H.mem w).mp (eq ▸ pos)
  rw [H.1,H.1] at eq
  exact congrArg T.v (Fin.ext (by omega))

private theorem flatDividingSubwalls_aux_rankedArm.bound {i : flatDividingSubwalls_aux_inp r} {T : Path i.G}
    {a : Fin i.u → ℕ} (H : flatDividingSubwalls_aux_rankedArm T a) (v) : a v ≤ flatDividingSubwalls_aux_origin i := by
  have len : T.len+1 ≤ i.u := by simpa using Fintype.card_le_of_injective _ T.v.injective
  by_cases hv : v ∈ range T.v
  · obtain ⟨j,rfl⟩ := hv
    rw [H.1]
    unfold flatDividingSubwalls_aux_origin
    omega
  rw [H.2 _ hv]
  exact Nat.zero_le _

private theorem flatDividingSubwalls_aux_rankedArm.interval (H : flatDividingSubwalls_aux_rankedArm T a) (S : Set U)
    (sub : S ⊆ range T.v)
    (full : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ range T.v, a x ≤ a z → a z ≤ a y → z ∈ S) :
    Tied G.tail G.head univ S := by
  intro w hw
  have same (i j : Fin (T.len+1)) (h : i ≤ j) (hi : T.v i ∈ S) (hj : T.v j ∈ S) :
      w (T.v i) = w (T.v j) := by
    induction j using Fin.induction with
    | zero =>
      have e : i = 0 := le_antisymm h (Fin.zero_le i)
      rw [e]
    | succ j ih =>
      by_cases e : i = j.succ
      · rw [e]
      have lt : i.val < j.val+1 := (show i < j.succ from lt_of_le_of_ne h e)
      have ge : i ≤ j.castSucc := show i.val ≤ j.val from Nat.le_of_lt_succ lt
      have prev : T.v j.castSucc ∈ S := by
        apply full _ hi _ hj _ (mem_range_self _)
        · rw [H.1,H.1]; exact Nat.succ_le_succ (Nat.le_of_lt_succ lt)
        rw [H.1,H.1]; exact Nat.succ_le_succ (Nat.le_succ j.val)
      exact (ih ge prev).trans (hw _ prev _ hj ⟨_,trivial,T.step j⟩)
  intro x hx y hy
  obtain ⟨i,rfl⟩ := sub hx
  obtain ⟨j,rfl⟩ := sub hy
  rcases le_total i j with h|h
  · exact same _ _ h hx hy
  exact (same _ _ h hy hx).symm

end

section

open Set Shared Shared.WallGraph

variable {I J : Type}

-- A first contact determines two cuts. The tail on the approaching
-- path touches the other path in exactly the marked vertex.
structure flatDividingSubwalls_aux_cut (f : U → J) (P R : Path G) (x : U → ℕ) where
  point : U
  tail : Set U
  start : point ∈ tail
  finish : P.v (Fin.last _) ∈ tail
  sub : tail ⊆ range P.v
  contact : point ∈ range R.v
  away : P.v 0 ∉ range R.v → P.v 0 ∉ tail
  first : ∀ v ∈ tail, v ∈ range R.v → v = point
  tied : Tied G.tail G.head univ tail
  read : flatDividingSubwalls_aux_respects f tail
  low : flatDividingSubwalls_aux_respects f {v | x point ≤ x v}
  high : flatDividingSubwalls_aux_respects f {v | x v ≤ x point}

theorem flatDividingSubwalls_aux_orderKnown.cut {i : flatDividingSubwalls_aux_inp r}
    {a : I → ∀ i : flatDividingSubwalls_aux_inp r, Fin i.u → ℕ} {f : Fin i.u → J}
    (known : flatDividingSubwalls_aux_orderKnown f (fun j ↦ a j i) (fun j ↦ flatDividingSubwalls_aux_firstContact a j i)
      (fun j ↦ flatDividingSubwalls_aux_placeHit a j i))
    {j k : I} {P R : Path i.G} (A : flatDividingSubwalls_aux_rankedArm P (a j i)) (B : flatDividingSubwalls_aux_rankedArm R (a k i))
    (meet : (range P.v ∩ range R.v).Nonempty) :
    Nonempty (flatDividingSubwalls_aux_cut f P R (a k i)) := by
  let S := range P.v ∩ range R.v
  obtain ⟨x,hx,maximal⟩ := Finset.exists_max_image S.toFinset (a j i)
    (by simpa using meet)
  obtain ⟨xp,xr⟩ := Set.mem_toFinset.mp hx
  have top (v) (p : v ∈ range P.v) (q : v ∈ range R.v) : a j i v ≤ a j i x :=
    maximal v (Set.mem_toFinset.mpr ⟨p,q⟩)
  have pos := (A.mem _).mpr xp
  have hit : flatDividingSubwalls_aux_firstContact a (j,k) i = a j i x := by
    have eq : flatDividingSubwalls_aux_hitPosition a (j,k) i x = a j i x := ite_eq_left ((B.mem _).mpr xr)
    refine (flatDividingSubwalls_aux_highest.eq _ i x (eq.trans_le (A.bound _)) ?_).trans eq
    intro v
    rw [eq]
    unfold flatDividingSubwalls_aux_hitPosition
    dsimp only
    split
    · rename_i h
      by_cases p : v ∈ range P.v
      · exact top v p ((B.mem _).mp h)
      rw [A.2 v p]
      exact Nat.zero_le _
    exact Nat.zero_le _
  have place : flatDividingSubwalls_aux_placeHit a (j,k) i = a k i x := by
    have eq : flatDividingSubwalls_aux_placeOn a (j,k) i x = a k i x := ite_eq_left hit.symm
    refine (flatDividingSubwalls_aux_highest.eq _ i x (eq.trans_le (B.bound _)) ?_).trans eq
    intro v
    rw [eq]
    unfold flatDividingSubwalls_aux_placeOn
    dsimp only
    split
    · rename_i h
      rw [A.unique pos (h.trans hit).symm]
    exact Nat.zero_le _
  let T := {v | a j i x ≤ a j i v}
  have sub : T ⊆ range P.v := fun v hv ↦ (A.mem _).mp (pos.trans_le hv)
  refine ⟨⟨x,T,le_refl (a j i x),?_,sub,xr,?_,?_,A.interval _ sub ?_,?_,?_,?_⟩⟩
  · obtain ⟨u,rfl⟩ := xp
    change a j i _ ≤ a j i _
    rw [A.1,A.1]
    simp only [Fin.val_last]
    omega
  · intro away mem
    have eq : x = P.v 0 := A.unique pos (le_antisymm mem (by rw [A.1]; simp only [Fin.val_zero]; omega))
    exact away (eq ▸ xr)
  · intro v hv hr
    exact (A.unique pos (le_antisymm hv (top v (sub hv) hr))).symm
  · exact fun _ h _ _ _ _ le _ ↦ le_trans h le
  · have h := known.last (j,k)
    dsimp only at h
    rw [hit] at h
    exact h
  · have h := known.lower (j,k)
    dsimp only at h
    rw [place] at h
    exact h
  have h := known.upper (j,k)
  dsimp only at h
  rw [place] at h
  exact h

end

section

open Set Shared Shared.WallGraph

variable {J : Type} {f : U → J} {x : U → ℕ} {R : Path G} {k : ℕ}

-- Pair consecutive contacts on a single busy arm. The busy arm's
-- own end in the wall must not be used by a connecting segment.
def flatDividingSubwalls_aux_band (R : Path G) (x : U → ℕ) (a b : U) :=
  {v ∈ range R.v | x a ≤ x v ∧ x v ≤ x b}

def flatDividingSubwalls_aux_splice {P Q : Path G} (A : flatDividingSubwalls_aux_cut f P R x) (B : flatDividingSubwalls_aux_cut f Q R x) :=
  A.tail ∪ flatDividingSubwalls_aux_band R x A.point B.point ∪ B.tail

theorem flatDividingSubwalls_aux_splice.read {P Q : Path G} (A : flatDividingSubwalls_aux_cut f P R x)
    (B : flatDividingSubwalls_aux_cut f Q R x) (known : flatDividingSubwalls_aux_respects f (range R.v)) :
    flatDividingSubwalls_aux_respects f (flatDividingSubwalls_aux_splice A B) := by
  apply flatDividingSubwalls_aux_respects.union _ B.read
  apply flatDividingSubwalls_aux_respects.union A.read
  exact fun v w eq h ↦ ⟨known _ _ eq h.1,A.low _ _ eq h.2.1,B.high _ _ eq h.2.2⟩

theorem flatDividingSubwalls_aux_splice.connected {P Q : Path G} (A : flatDividingSubwalls_aux_cut f P R x)
    (B : flatDividingSubwalls_aux_cut f Q R x) (rank : flatDividingSubwalls_aux_rankedArm R x) (ord : x A.point ≤ x B.point) :
    Tied G.tail G.head univ (flatDividingSubwalls_aux_splice A B) := by
  have tied : Tied G.tail G.head univ (flatDividingSubwalls_aux_band R x A.point B.point) :=
    rank.interval _ (fun _ h ↦ h.1)
      (fun _ h _ g _ s l u ↦ ⟨s,h.2.1.trans l,u.trans g.2.2⟩)
  exact (A.tied.merge tied ⟨_,A.start,A.contact,le_rfl,ord⟩).merge B.tied
    ⟨_,.inr ⟨B.contact,ord,le_rfl⟩,B.start⟩

private theorem flatDividingSubwalls_aux_splice.along {P Q : Path G} {A : flatDividingSubwalls_aux_cut f P R x}
    {B : flatDividingSubwalls_aux_cut f Q R x} (ord : x A.point ≤ x B.point)
    {v} (mem : v ∈ flatDividingSubwalls_aux_splice A B) (onR : v ∈ range R.v) :
    x A.point ≤ x v ∧ x v ≤ x B.point := by
  rcases mem with (l|m)|u
  · rw [A.first v l onR]
    exact ⟨le_rfl,ord⟩
  · exact m.2
  rw [B.first v u onR]
  exact ⟨ord,le_rfl⟩

private theorem flatDividingSubwalls_aux_splice.off {P Q : Path G} {A : flatDividingSubwalls_aux_cut f P R x}
    {B : flatDividingSubwalls_aux_cut f Q R x} {v} (mem : v ∈ flatDividingSubwalls_aux_splice A B) (away : v ∉ range R.v) :
    v ∈ A.tail ∨ v ∈ B.tail := by
  rcases mem with (l|m)|u
  · exact .inl l
  · exact False.elim (away m.1)
  exact .inr u

def flatDividingSubwalls_aux_double (i : Fin k) (b : Bool) : Fin (2*k) :=
  ⟨2*i.val + b.toNat,by cases b <;> simp <;> omega⟩

theorem flatDividingSubwalls_aux_double.ordered (i : Fin k) :
    flatDividingSubwalls_aux_double i false < flatDividingSubwalls_aux_double i true := by
  simp [Fin.lt_def,flatDividingSubwalls_aux_double]

theorem flatDividingSubwalls_aux_double.before {i j : Fin k} (h : i < j) :
    flatDividingSubwalls_aux_double i true < flatDividingSubwalls_aux_double j false := by
  simp only [Fin.lt_def,flatDividingSubwalls_aux_double,Bool.toNat_true,Bool.toNat_false]
  omega

theorem flatDividingSubwalls_aux_splice.pairs {P : Fin (2*k) → Path G}
    (A : ∀ i, flatDividingSubwalls_aux_cut f (P i) R x) (ord : StrictMono fun i ↦ x (A i).point)
    (dis : Pairwise fun i j ↦ Disjoint (A i).tail (A j).tail) :
    Pairwise (fun i j : Fin k ↦ Disjoint
      (flatDividingSubwalls_aux_splice (A (flatDividingSubwalls_aux_double i false)) (A (flatDividingSubwalls_aux_double i true)))
      (flatDividingSubwalls_aux_splice (A (flatDividingSubwalls_aux_double j false)) (A (flatDividingSubwalls_aux_double j true)))) := by
  intro i j ne
  apply Set.disjoint_left.mpr
  intro v a b
  by_cases hv : v ∈ range R.v
  · obtain ⟨a₁,a₂⟩ := flatDividingSubwalls_aux_splice.along (ord (flatDividingSubwalls_aux_double.ordered i)).le a hv
    obtain ⟨b₁,b₂⟩ := flatDividingSubwalls_aux_splice.along (ord (flatDividingSubwalls_aux_double.ordered j)).le b hv
    rcases lt_or_gt_of_ne ne with lt|lt
    · exact (ord (flatDividingSubwalls_aux_double.before lt)).not_ge (b₁.trans a₂)
    exact (ord (flatDividingSubwalls_aux_double.before lt)).not_ge (a₁.trans b₂)
  have diff (s t : Bool) : flatDividingSubwalls_aux_double i s ≠ flatDividingSubwalls_aux_double j t := by
    cases s <;> cases t <;> simp only [flatDividingSubwalls_aux_double,ne_eq,Fin.mk.injEq,Bool.toNat_true,
      Bool.toNat_false] <;> omega
  rcases flatDividingSubwalls_aux_splice.off a hv with a|a <;> rcases flatDividingSubwalls_aux_splice.off b hv with b|b <;>
    exact Set.disjoint_left.mp (dis (diff _ _)) a b

end

section

open Set Shared Shared.WallGraph Shared.Tracks
open Shared.Wall (Site)

variable {I J : Type} {k l b s : ℕ}

theorem flatDividingSubwalls_aux_sortedHits [Finite I] (n : ℕ) (size : n ≤ Nat.card I)
    (a : I → ℕ) (inj : Injective a) : ∃ f : Fin n → I, StrictMono (a ∘ f) := by
  let _ := Fintype.ofFinite I
  have many : n ≤ (Finset.univ.image a).card := by
    rw [Finset.card_image_of_injective _ inj,Finset.card_univ,← Nat.card_eq_fintype_card]
    exact size
  obtain ⟨S,sub,num⟩ := Finset.exists_subset_card_eq many
  have get (j : Fin n) : ∃ i, a i = S.orderEmbOfFin num j := by
    obtain ⟨i,_,eq⟩ := Finset.mem_image.mp (sub (S.orderEmbOfFin_mem num j))
    exact ⟨i,eq⟩
  choose f eq using get
  exact ⟨f,fun i j lt ↦ by simp only [comp_apply,eq]; exact (S.orderEmbOfFin num).strictMono lt⟩

-- The ends of a chord are named by their sites, including when
-- one of the vertices is internal to a subdivided link.
structure flatDividingSubwalls_aux_chords (M : WallGraph.Drawing G.tail G.head univ r)
    (f : U → J) (D : Set (Site r)) (k b s : ℕ) where
  sites : Fin k × Bool → Site r
  sets : Fin k → Set U
  deep : ∀ i, inside (sites i) (b*(s+5))
  sep : ∀ i j, far (b*(s+1)) (sites i) (sites j) → i = j
  avoid : ∀ i v, v ∈ D → ¬ far b (sites i) v
  conn : ∀ e, Tied G.tail G.head univ (sets e)
  contact : ∀ e y, ∃ v ∈ sets e, flatDividingSubwalls_aux_own M v = some (sites (e,y))
  only : ∀ e v, v ∈ sets e → ∀ z, flatDividingSubwalls_aux_own M v = some z → z ∈ D ∨ ∃ y, z = sites (e,y)
  apart : Pairwise (fun e j ↦ Disjoint (sets e) (sets j))
  read : ∀ e, flatDividingSubwalls_aux_respects f (sets e)

theorem flatDividingSubwalls_aux_chords.assemble {p u m : ℕ} {Γ : Graph (Fin u) (Fin m)}
    {M : WallGraph.Drawing Γ.tail Γ.head univ r} {f : Fin u → J} {D : Set (Site r)}
    (C : flatDividingSubwalls_aux_chords M f D (p.choose 2) b (spacing p))
    (tags : ∀ x y, f x = f y → flatDividingSubwalls_aux_tags M x = flatDividingSubwalls_aux_tags M y)
    (wide : 2*(D.ncard+1) ≤ b) (high : b*(2*spacing p+1) ≤ r) :
    ∃ A B, Model Γ (clique p) (flatDividingSubwalls_aux_extendBranch Γ A B) ∧
      (∀ i, flatDividingSubwalls_aux_respects f (A i)) ∧ ∀ e, flatDividingSubwalls_aux_respects f (B e) := by
  let j := flatDividingSubwalls_aux_pairNumber p
  refine flatDividingSubwalls_aux_spacedChords M tags D wide high (fun i ↦ C.sites (j i.1,i.2)) (C.sets ∘ j)
    (fun i ↦ C.deep _) ?_ (fun i ↦ C.avoid _) (fun e ↦ C.conn _) (fun e ↦ C.contact _)
    (fun e ↦ C.only _) (fun _ _ ne ↦ C.apart (j.injective.ne ne)) (fun e ↦ C.read _)
  intro i k h
  have eq := C.sep _ _ h
  exact Prod.ext (j.injective (congrArg Prod.fst eq)) (Prod.mk.inj eq).2

-- In (7.5) only the centres may be shared by arms of a single
-- star. Arms of different stars may intersect arbitrarily.
private structure flatDividingSubwalls_aux_fans (M : WallGraph.Drawing G.tail G.head univ r)
    (D : Set (Site r)) (k l b s : ℕ) where
  center : Fin k ↪ U
  path : Fin k → Fin l → Path G
  site : Fin k → Fin l → Site r
  start : ∀ i j, (path i j).v 0 = center i
  finish : ∀ i j, flatDividingSubwalls_aux_own M ((path i j).v (Fin.last _)) = some (site i j)
  deep : ∀ i j, inside (site i j) (b*(s+5))
  only : ∀ i j v, v ∈ range (path i j).v → ∀ z, flatDividingSubwalls_aux_own M v = some z →
    z ∈ D ∨ (z = site i j ∧ v = (path i j).v (Fin.last _))
  apart : ∀ i, Pairwise (fun j t ↦ Disjoint (range (path i j).v \ {center i})
    (range (path i t).v \ {center i}))
  spaced : ∀ i j t, far (2*(b*(s+1))) (site i j) (site i t) → j = t

variable {M : WallGraph.Drawing G.tail G.head univ r} {D : Set (Site r)}

private def flatDividingSubwalls_aux_fans.clean (A : flatDividingSubwalls_aux_fans M D k l b s) (i : Fin k) :=
  {j | (∀ z ∈ D, ¬ far b (A.site i j) z) ∧
    ∀ v, v ≠ i → A.center v ∉ range (A.path i j).v}

private theorem flatDividingSubwalls_aux_fans.rare (A : flatDividingSubwalls_aux_fans M D k l b s) (i : Fin k) (z : Site r)
    {d : ℕ} (small : d ≤ b*(s+1)) :
    {j | far d (A.site i j) z}.ncard ≤ 1 := by
  apply ncard_le_one_iff_subsingleton.mpr
  intro a h c g
  apply A.spaced i
  change far d _ _ at h g
  unfold far within close at *
  omega

private theorem flatDividingSubwalls_aux_fans.plenty (A : flatDividingSubwalls_aux_fans M D k l b s) (i : Fin k) :
    l ≤ (A.clean i).ncard + D.ncard + k := by
  let B (v : D) := {j | far b (A.site i j) v.val}
  let C (t : Fin k) := {j | t ≠ i ∧ A.center t ∈ range (A.path i j).v}
  have few : (⋃ v, B v).ncard ≤ D.ncard := by
    refine (ncard_iUnion_le_of_fintype B).trans ?_
    have small : b ≤ b*(s+1) := Nat.le_mul_of_pos_right _ (by omega)
    simpa [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq] using
      (Finset.sum_le_sum (s := Finset.univ) (f := fun v ↦ (B v).ncard) (g := fun _ ↦ 1)
        fun v _ ↦ A.rare i v.val small)
  have few' : (⋃ t, C t).ncard ≤ k := by
    have one (t) : (C t).ncard ≤ 1 := by
      apply ncard_le_one_iff_subsingleton.mpr
      intro j h u g
      by_contra ne
      have off : A.center t ∉ ({A.center i} : Set U) := A.center.injective.ne h.1
      exact Set.disjoint_left.mp (A.apart i ne) ⟨h.2,off⟩ ⟨g.2,off⟩
    refine (ncard_iUnion_le_of_fintype C).trans ?_
    simpa using (Finset.sum_le_sum (s := Finset.univ) (f := fun t ↦ (C t).ncard)
      (g := fun _ ↦ 1) fun t _ ↦ one t)
  have sub : (univ : Set (Fin l)) ⊆ A.clean i ∪ (⋃ v, B v) ∪ (⋃ t, C t) := by
    intro j _
    by_cases h : j ∈ A.clean i
    · exact .inl (.inl h)
    simp only [flatDividingSubwalls_aux_fans.clean,mem_setOf_eq] at h
    by_cases h' : ∀ z ∈ D, ¬ far b (A.site i j) z
    · have g : ¬ ∀ v, v ≠ i → A.center v ∉ range (A.path i j).v := fun c ↦ h ⟨h',c⟩
      push Not at g
      obtain ⟨v,ne,mem⟩ := g
      exact .inr (mem_iUnion.mpr ⟨v,ne,mem⟩)
    push Not at h'
    obtain ⟨z,hz,near⟩ := h'
    exact .inl (.inr (mem_iUnion.mpr ⟨⟨z,hz⟩,near⟩))
  have le := (ncard_le_ncard sub).trans (ncard_union_le ..)
  rw [ncard_univ,Nat.card_fin] at le
  exact le.trans (Nat.add_le_add ((ncard_union_le ..).trans (Nat.add_le_add_left few _)) few')

end

section

open Set Shared Shared.WallGraph Shared.Tracks
open Shared.Wall (Site)

variable {J : Type} {k l b s : ℕ} {M : WallGraph.Drawing G.tail G.head univ r}
  {D : Set (Site r)} {f : U → J}

private structure flatDividingSubwalls_aux_fans.marked (A : flatDividingSubwalls_aux_fans M D k l b s) (f : U → J) : Prop where
  read : ∀ i j, flatDividingSubwalls_aux_respects f (range (A.path i j).v)
  cut : ∀ i j, ∃ x, flatDividingSubwalls_aux_rankedArm (A.path i j) x ∧
    ∀ a c, (range (A.path a c).v ∩ range (A.path i j).v).Nonempty →
      Nonempty (flatDividingSubwalls_aux_cut f (A.path a c) (A.path i j) x)

private def flatDividingSubwalls_aux_fans.meets (A : flatDividingSubwalls_aux_fans M D k l b s) (i u : Fin k) (v : Fin l) :=
  {j ∈ A.clean i | (range (A.path i j).v ∩ range (A.path u v).v).Nonempty ∧
    (A.path u v).v (Fin.last _) ∉ range (A.path i j).v}

theorem flatDividingSubwalls_aux_double.inj {i j : Fin k} {a b : Bool}
    (eq : flatDividingSubwalls_aux_double i a = flatDividingSubwalls_aux_double j b) : (i,a) = (j,b) := by
  have h := congrArg Fin.val eq
  cases a <;> cases b <;> simp only [flatDividingSubwalls_aux_double,Bool.toNat_true,Bool.toNat_false] at h
  all_goals simp only [Prod.mk.injEq] <;> first | omega | exact ⟨Fin.ext (by omega),trivial⟩

end

section

open Set Shared Shared.WallGraph Shared.Tracks
open Shared.Wall (Site)

variable {J : Type} {k l b s : ℕ} {M : WallGraph.Drawing G.tail G.head univ r}
  {D : Set (Site r)} {f : U → J}

-- The busy-path case of Graph Minors XIII (7.5). It suffices to
-- work on one of the two arms of a previously chosen path, at the
-- cost of counting them separately in the sparse case.
private theorem flatDividingSubwalls_aux_fans.busy (A : flatDividingSubwalls_aux_fans M D k l b s) (mark : A.marked f)
    (i u : Fin k) (v : Fin l) (ne : i ≠ u) (clean : v ∈ A.clean u)
    (many : 2*k ≤ (A.meets i u v).ncard) :
    Nonempty (flatDividingSubwalls_aux_chords M f D k b s) := by
  let B := A.meets i u v
  let R := A.path u v
  obtain ⟨x,rank,cut⟩ := mark.cut u v
  let C (j : B) := (cut i j.val j.property.2.1).some
  have dis : Pairwise fun a b : B ↦ Disjoint (C a).tail (C b).tail := by
    have sub (j : B) : (C j).tail ⊆ range (A.path i j.val).v \ {A.center i} := by
      intro w hw
      refine ⟨(C j).sub hw,?_⟩
      rintro (eq : w = A.center i)
      have no : (A.path i j.val).v 0 ∉ range R.v := by
        rw [A.start]
        exact clean.2 i ne
      exact (C j).away no (by rw [A.start,← eq]; exact hw)
    exact fun a b diff ↦ (A.apart i (Subtype.val_injective.ne diff)).mono (sub a) (sub b)
  have inj : Injective fun j : B ↦ x (C j).point := by
    intro a b eq
    have same := rank.unique ((rank.mem _).mpr (C a).contact) eq
    by_contra diff
    exact Set.disjoint_left.mp (dis diff) (C a).start (same.symm ▸ (C b).start)
  obtain ⟨y,ord⟩ := flatDividingSubwalls_aux_sortedHits (2*k) (by rw [Nat.card_coe_set_eq]; exact many) _ inj
  let m (j) := (y j).val
  let Z (j) := C (y j)
  have mono : StrictMono fun j ↦ x (Z j).point := ord
  have yi : Injective y := fun _ _ eq ↦ ord.injective (congrArg (fun j ↦ x (C j).point) eq)
  have distinct : Injective m := Subtype.val_injective.comp yi
  have after (j) : x (Z j).point < x (R.v (Fin.last _)) := by
    obtain ⟨t,h⟩ := (Z j).contact
    change R.v t = _ at h
    have diff : t ≠ Fin.last _ := by
      intro last
      rw [last] at h
      exact (y j).property.2.2 (h.symm ▸ (Z j).sub (Z j).start)
    rw [← h,rank.1,rank.1]
    have lt := lt_of_le_of_ne (Fin.le_last _) diff
    exact Nat.succ_lt_succ lt
  let j (e : Fin k) (a) := m (flatDividingSubwalls_aux_double e a)
  refine ⟨⟨fun z ↦ A.site i (j z.1 z.2),
    fun e ↦ flatDividingSubwalls_aux_splice (Z (flatDividingSubwalls_aux_double e false)) (Z (flatDividingSubwalls_aux_double e true)),
    fun _ ↦ A.deep _ _,?_,fun z ↦ (y (flatDividingSubwalls_aux_double z.1 z.2)).property.1.1,
    fun e ↦ flatDividingSubwalls_aux_splice.connected _ _ rank (mono (flatDividingSubwalls_aux_double.ordered e)).le,
    ?_,?_,flatDividingSubwalls_aux_splice.pairs (P := fun t ↦ A.path i (m t)) Z mono
      (fun _ _ diff ↦ dis (yi.ne diff)),fun _ ↦ flatDividingSubwalls_aux_splice.read _ _ (mark.read u v)⟩⟩
  · rintro ⟨e,d⟩ ⟨e',d'⟩ near
    apply flatDividingSubwalls_aux_double.inj
    apply distinct
    apply A.spaced i
    change far _ (A.site i (m (flatDividingSubwalls_aux_double e d))) (A.site i (m (flatDividingSubwalls_aux_double e' d'))) at near
    unfold far within close at *
    omega
  · intro e a
    cases a
    · exact ⟨_,.inl (.inl (Z (flatDividingSubwalls_aux_double e false)).finish),A.finish _ _⟩
    exact ⟨_,.inr (Z (flatDividingSubwalls_aux_double e true)).finish,A.finish _ _⟩
  intro e w hw z hz
  have one (a) (sub : w ∈ (Z (flatDividingSubwalls_aux_double e a)).tail) :
      z ∈ D ∨ ∃ a, z = A.site i (j e a) := by
    rcases A.only i (j e a) w ((Z _).sub sub) z hz with h|h
    · exact .inl h
    exact .inr ⟨a,h.1⟩
  rcases hw with (h|h)|h
  · exact one false h
  · rcases A.only u v w h.1 z hz with ok|⟨_,eq⟩
    · exact .inl ok
    exact False.elim ((after (flatDividingSubwalls_aux_double e true)).not_ge (eq ▸ h.2.2))
  exact one true h

end

section

open Set

variable {k l n : ℕ}

-- The counting step of (7.5). Each already selected arm forbids at
-- most n choices at a new centre. Choose two arms there in one step.
private theorem flatDividingSubwalls_aux_pickTwo (D : Fin k → Set (Fin l))
    (R : Fin k → Fin l → Fin k → Fin l → Prop)
    (symm : ∀ i x j y, R i x j y → R j y i x)
    (room : ∀ i, 2*k*n+2 ≤ (D i).ncard)
    (cost : ∀ i j, i ≠ j → ∀ y ∈ D j, {x ∈ D i | ¬ R i x j y}.ncard ≤ n) :
    ∃ a : Fin k → Bool → Fin l, (∀ i b, a i b ∈ D i) ∧ (∀ i, Injective (a i)) ∧
      ∀ i j, i ≠ j → ∀ b c, R i (a i b) j (a j c) := by
  have each (i) : (D i).Nonempty :=
    (ncard_pos (D i).toFinite).mp (by have := room i; omega)
  choose z hz using each
  suffices build : ∀ T : Finset (Fin k), ∃ a : Fin k → Bool → Fin l,
      (∀ i b, a i b ∈ D i) ∧ (∀ i ∈ T, Injective (a i)) ∧
      ∀ i ∈ T, ∀ j ∈ T, i ≠ j → ∀ b c, R i (a i b) j (a j c) by
    simpa using build Finset.univ
  intro T
  induction T using Finset.induction_on with
  | empty => exact ⟨fun i _ ↦ z i,fun i _ ↦ hz i,by simp,by simp⟩
  | @insert i T fresh ih =>
    obtain ⟨a,ha,inj,pair⟩ := ih
    let bad (t : Fin k × Bool) := {x ∈ D i | t.1 ∈ T ∧ ¬ R i x t.1 (a t.1 t.2)}
    have bound (t : Fin k × Bool) : (bad t).ncard ≤ n := by
      by_cases h : t.1 ∈ T
      · refine (ncard_le_ncard (show bad t ⊆ {x ∈ D i | ¬ R i x t.1 (a t.1 t.2)}
          from fun _ hx ↦ ⟨hx.1,hx.2.2⟩)).trans ?_
        exact cost i t.1 (by rintro eq; exact fresh (eq.symm ▸ h)) _ (ha _ _)
      simp [bad,h]
    let B := ⋃ t, bad t
    have count : B.ncard ≤ 2*k*n := by
      refine (ncard_iUnion_le_of_fintype bad).trans ?_
      simpa [mul_comm k 2] using (Finset.sum_le_sum (s := Finset.univ)
        (f := fun t ↦ (bad t).ncard) (g := fun _ ↦ n) fun t _ ↦ bound t)
    have enough : ¬ (D i \ B).Subsingleton := by
      intro only
      have low := ncard_le_one_iff_subsingleton.mpr only
      have all : D i ⊆ (D i \ B) ∪ B := fun x h ↦ by
        by_cases t : x ∈ B
        · exact .inr t
        exact .inl ⟨h,t⟩
      have := (ncard_le_ncard all).trans (ncard_union_le ..)
      have large := room i
      omega
    unfold Set.Subsingleton at enough
    push Not at enough
    obtain ⟨x,hx,y,hy,ne⟩ := enough
    let v (b : Bool) := if b then y else x
    have mem (b) : v b ∈ D i \ B := by cases b; exact hx; exact hy
    have good (j) (hj : j ∈ T) (b c) : R i (v b) j (a j c) := by
      by_contra no
      exact (mem b).2 (mem_iUnion.mpr ⟨(j,c),(mem b).1,hj,no⟩)
    refine ⟨update a i v,?_,?_,?_⟩
    · intro j b
      by_cases h : j = i
      · subst j; rw [update_self]; exact (mem b).1
      rw [update_of_ne h]
      exact ha _ _
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl|h
      · rw [update_self]
        intro b c eq
        cases b <;> cases c
        · rfl
        · exact False.elim (ne eq)
        · exact False.elim (ne eq.symm)
        rfl
      rw [update_of_ne (show j ≠ i from fun e ↦ fresh (e ▸ h))]
      exact inj j h
    intro j hj t ht diff b c
    rcases Finset.mem_insert.mp hj with eq|hj
    · subst j
      rw [update_self,update_of_ne diff.symm]
      exact good _ ((Finset.mem_insert.mp ht).resolve_left diff.symm) _ _
    have ji : j ≠ i := fun e ↦ fresh (e ▸ hj)
    rw [update_of_ne ji]
    rcases Finset.mem_insert.mp ht with eq|ht
    · subst t
      rw [update_self]
      exact symm _ _ _ _ (good j hj _ _)
    rw [update_of_ne (show t ≠ i from fun e ↦ fresh (e ▸ ht))]
    exact pair j hj t ht diff b c

end

section

open Set Shared Shared.WallGraph Shared.Tracks
open Shared.Wall (Site)

variable {J : Type} {k l b s : ℕ} {M : WallGraph.Drawing G.tail G.head univ r}
  {D : Set (Site r)} {f : U → J}

private def flatDividingSubwalls_aux_fans.compatible (A : flatDividingSubwalls_aux_fans M D k l b s)
    (i : Fin k) (x : Fin l) (j : Fin k) (y : Fin l) :=
  Disjoint (range (A.path i x).v) (range (A.path j y).v) ∧
    ¬ far (b*(s+1)) (A.site i x) (A.site j y)

private theorem flatDividingSubwalls_aux_fans.cost (A : flatDividingSubwalls_aux_fans M D k l b s) (i j : Fin k)
    (ne : i ≠ j) (v : Fin l) (clean : v ∈ A.clean j)
    (few : (A.meets i j v).ncard < 2*k) :
    {x ∈ A.clean i | ¬ A.compatible i x j v}.ncard ≤ 2*k+1 := by
  let near := {x | far (b*(s+1)) (A.site i x) (A.site j v)}
  have le : near.ncard ≤ 1 := A.rare _ _ le_rfl
  let u := (A.path j v).v (Fin.last _)
  let atEnd := {x | u ∈ range (A.path i x).v}
  have miss : u ∉ ({A.center i} : Set U) := by
    intro h
    exact clean.2 i ne ⟨Fin.last _,h⟩
  have low : atEnd.ncard ≤ 1 := by
    apply ncard_le_one_iff_subsingleton.mpr
    intro a h c g
    by_contra diff
    exact Set.disjoint_left.mp (A.apart i diff) ⟨h,miss⟩ ⟨g,miss⟩
  have sub : {x ∈ A.clean i | ¬ A.compatible i x j v} ⊆ (A.meets i j v ∪ atEnd) ∪ near := by
    rintro x ⟨hx,no⟩
    by_cases close : x ∈ near
    · exact .inr close
    by_cases last : x ∈ atEnd
    · exact .inl (.inr last)
    have notdis : ¬ Disjoint (range (A.path i x).v) (range (A.path j v).v) :=
      fun d ↦ no ⟨d,close⟩
    exact .inl (.inl ⟨hx,Set.not_disjoint_iff_nonempty_inter.mp notdis,last⟩)
  exact (ncard_le_ncard sub).trans ((ncard_union_le ..).trans
    (Nat.add_le_add ((ncard_union_le ..).trans (by omega)) le))

def flatDividingSubwalls_aux_fanSize (k : ℕ) := 2*k*(2*k+1)+2+2*k

-- Graph Minors XIII (7.5), the disjoint case. Each arm already
-- selected excludes fewer than 2k intersections, at most one other
-- arm through its end and at most one end too close to that end.
private theorem flatDividingSubwalls_aux_fans.pack (A : flatDividingSubwalls_aux_fans M D k (flatDividingSubwalls_aux_fanSize k) b s)
    (mark : A.marked f) (few : D.ncard ≤ k) :
    Nonempty (flatDividingSubwalls_aux_chords M f D k b s) := by
  by_cases busy : ∃ i j, i ≠ j ∧ ∃ v ∈ A.clean j, 2*k ≤ (A.meets i j v).ncard
  · obtain ⟨i,j,ne,v,clean,many⟩ := busy
    exact A.busy mark i j v ne clean many
  have useCost (i j) (ne : i ≠ j) (v) (h : v ∈ A.clean j) :=
    A.cost i j ne v h (lt_of_not_ge fun too ↦ busy ⟨i,j,ne,v,h,too⟩)
  have sym (i x j y) (ok : A.compatible i x j y) : A.compatible j y i x := by
    refine ⟨ok.1.symm,fun bad ↦ ok.2 ?_⟩
    unfold far within close at bad ⊢
    exact ⟨⟨bad.1.2,bad.1.1⟩,bad.2.2,bad.2.1⟩
  have room (i) : 2*k*(2*k+1)+2 ≤ (A.clean i).ncard := by
    have h := A.plenty i
    change 2*k*(2*k+1)+2+2*k ≤ (A.clean i).ncard + D.ncard + k at h
    omega
  obtain ⟨a,clean,inj,ok⟩ := flatDividingSubwalls_aux_pickTwo A.clean A.compatible sym room useCost
  let B (i) (y) := range (A.path i (a i y)).v
  have vertex i y : A.center i ∈ B i y := ⟨0,A.start _ _⟩
  refine ⟨⟨fun z ↦ A.site z.1 (a z.1 z.2),fun i ↦ B i false ∪ B i true,fun _ ↦ A.deep _ _,
    ?_,fun _ ↦ (clean _ _).1,fun i ↦ (flatDividingSubwalls_aux_tied _).merge (flatDividingSubwalls_aux_tied _) ⟨_,vertex i _,vertex i _⟩,
    ?_,?_,?_,fun _ ↦ (mark.read _ _).union (mark.read _ _)⟩⟩
  · rintro ⟨i,x⟩ ⟨j,y⟩ near
    by_cases eq : i = j
    · subst j
      refine Prod.ext rfl ?_
      change x = y
      apply inj i
      apply A.spaced i
      change far _ (A.site i (a i x)) (A.site i (a i y)) at near
      unfold far within close at near ⊢
      omega
    exact False.elim ((ok i j eq x y).2 near)
  · intro i y
    cases y
    · exact ⟨_,.inl (mem_range_self _),A.finish i (a i false)⟩
    exact ⟨_,.inr (mem_range_self _),A.finish i (a i true)⟩
  · intro i v hv z hz
    obtain ⟨y,hy⟩ : ∃ y, v ∈ B i y := hv.elim (fun h ↦ ⟨false,h⟩) (fun h ↦ ⟨true,h⟩)
    exact (A.only i (a i y) v hy z hz).imp_right fun h ↦ ⟨y,h.1⟩
  intro i j ne
  exact disjoint_union_left.mpr
    ⟨disjoint_union_right.mpr ⟨(ok i j ne _ _).1,(ok i j ne _ _).1⟩,
      disjoint_union_right.mpr ⟨(ok i j ne _ _).1,(ok i j ne _ _).1⟩⟩

end

section

open Set Shared Shared.WallGraph Shared.Tracks
open Shared.Wall (Site lo)

variable {H : Wall G r} {M : WallGraph.Drawing G.tail G.head univ r}

theorem flatDividingSubwalls_aux_index.ownerOf (a : flatDividingSubwalls_aux_index H M) {v : U} {z : Site r}
    (eq : flatDividingSubwalls_aux_own M v = some z) : H.owns (a.s z) v := by
  obtain ⟨p,rfl,rfl⟩ := flatDividingSubwalls_aux_ownSome eq
  rcases p with t|⟨e,j⟩
  · exact .inl (a.nodes _)
  exact .inr ⟨a.t e,congrArg Prod.fst (a.ends e),(a.mid e).subset ⟨j,rfl⟩⟩

theorem flatDividingSubwalls_aux_index.locate (a : flatDividingSubwalls_aux_index H M) {v : U} (h : v ∈ H.vertices) :
    ∃ z, flatDividingSubwalls_aux_own M v = some z := by
  obtain ⟨x,rfl⟩ := (flatDividingSubwalls_aux_ranges a).1.symm.subset h
  exact ⟨_,flatDividingSubwalls_aux_ownAt _⟩

private def flatDividingSubwalls_aux_defect (M : WallGraph.Drawing G.tail G.head univ r) (X : Set U) :=
  {z | ∃ v ∈ X, flatDividingSubwalls_aux_own M v = some z}

private theorem flatDividingSubwalls_aux_defect.size [Finite U] (M : WallGraph.Drawing G.tail G.head univ r)
    (X : Set U) : (flatDividingSubwalls_aux_defect M X).ncard ≤ X.ncard := by
  have sub : some '' (flatDividingSubwalls_aux_defect M X) ⊆ flatDividingSubwalls_aux_own M '' X := by
    rintro _ ⟨z,h,rfl⟩
    exact h
  rw [← Set.ncard_image_of_injective (flatDividingSubwalls_aux_defect M X) (show Injective (@some (Site r))
    from fun _ _ h ↦ Option.some.inj h)]
  exact (ncard_le_ncard sub).trans ncard_image_le

end

section

open Set Shared Shared.WallGraph Shared.Tracks
open Shared.Wall (Site)

variable {c d k l m b s p t : ℕ} {P : flatDividingSubwalls_aux_inp r → flatDividingSubwalls_aux_mem → Prop}
  {X : ∀ i : flatDividingSubwalls_aux_inp r, Set (Fin i.u)}

private def flatDividingSubwalls_aux_stock.ranks (L : flatDividingSubwalls_aux_stock l m k P X) (j : Fin k × Fin l) :=
  (L.entry j.1).rank j.2

-- Recover the ownership and spacing witnesses for the saved arms
-- while preserving their order columns for the cuts of (7.5).
private theorem flatDividingSubwalls_aux_stock.fans (L : flatDividingSubwalls_aux_stock l m k P X)
    (R : flatDividingSubwalls_aux_registers c d P X) (i w) (run : P i w)
    (deep : b*(s+5) ≤ m) (wide : 2*(b*(s+1)) ≤ m) :
    ∃ A : flatDividingSubwalls_aux_fans (R.M i) (flatDividingSubwalls_aux_defect (R.M i) (X i)) k l b s,
      ∀ j v, flatDividingSubwalls_aux_rankedArm (A.path j v) (L.ranks (j,v) i) := by
  choose center u T one arm sep dis rank margin using fun j ↦ (L.entry j).spec i w run
  have cover : X i = range center := by
    rw [L.cover i w run]
    ext x
    simp only [mem_iUnion,one,mem_singleton_iff,mem_range]
    exact exists_congr fun _ ↦ eq_comm
  have inj : Injective center := by
    have card : (center '' univ).ncard = (univ : Set (Fin k)).ncard := by
      rw [image_univ,← cover,L.size i w run,ncard_univ,Nat.card_fin]
    exact fun _ _ eq ↦ (injOn_of_ncard_image_eq card) trivial trivial eq
  let a := R.idx i
  choose site owner using fun j v ↦ a.locate (arm j v).1
  have owns j v := a.ownerOf (owner j v)
  refine ⟨⟨⟨center,inj⟩,T,site,fun j v ↦ (arm j v).2.2.1.1,?_,?_,?_,dis,?_⟩,rank⟩
  · intro j v
    rw [(arm j v).2.2.1.2]
    exact owner j v
  · intro j v
    have h := margin j v _ (owns j v)
    rw [a.coords] at h
    unfold inside
    omega
  · intro j v x hx z hz
    by_cases start : x = (T j v).v 0
    · left
      refine ⟨x,?_,hz⟩
      rw [start,(arm j v).2.2.1.1,cover]
      exact mem_range_self j
    have last : x = (T j v).v (Fin.last _) := by
      by_contra no
      have internal : x ∈ (T j v).internal := ⟨hx,by simp [start,no]⟩
      obtain ⟨y,hy,_⟩ := flatDividingSubwalls_aux_ownSome hz
      exact Set.disjoint_left.mp (arm j v).2.2.2.1 internal ((flatDividingSubwalls_aux_ranges a).1.subset ⟨y,hy⟩)
    right
    rw [last,(arm j v).2.2.1.2,owner] at hz
    exact ⟨(Option.some.inj hz).symm,last⟩
  intro j v t near
  by_contra ne
  have apart := sep j ne _ _ (owns j v) (owns j t)
  rw [wallDist,a.coords,a.coords] at apart
  unfold Nat.dist at apart
  unfold far within close at near
  omega

end

section

open Set Shared Shared.WallGraph Shared.Tracks

variable {c d k l m b s p t : ℕ} {P : flatDividingSubwalls_aux_inp r → flatDividingSubwalls_aux_mem → Prop}
  {X : ∀ i : flatDividingSubwalls_aux_inp r, Set (Fin i.u)}

-- Graph Minors XIII (7.7). Read the surviving paths and their first
-- contacts, then use (7.5), (7.6), (7.4) to obtain a clique minor.
private theorem flatDividingSubwalls_aux_stock.marked (L : flatDividingSubwalls_aux_stock l m k P X)
    (R : flatDividingSubwalls_aux_registers c d P X) (i : flatDividingSubwalls_aux_inp r) {J : Type} {f : Fin i.u → J}
    (known : flatDividingSubwalls_aux_orderKnown f (fun j ↦ L.ranks j i) (fun j ↦ flatDividingSubwalls_aux_firstContact L.ranks j i)
      (fun j ↦ flatDividingSubwalls_aux_placeHit L.ranks j i))
    (A : flatDividingSubwalls_aux_fans (R.M i) (flatDividingSubwalls_aux_defect (R.M i) (X i)) k l b s)
    (ranks : ∀ j v, flatDividingSubwalls_aux_rankedArm (A.path j v) (L.ranks (j,v) i)) : A.marked f := by
  constructor
  · intro j v u w eq mem
    exact ((ranks j v).mem _).mp (known.onArm (j,v) _ _ eq (((ranks j v).mem _).mpr mem))
  intro j v
  exact ⟨_,ranks j v,fun t u meet ↦ known.cut (j := (t,u)) (k := (j,v))
    (ranks t u) (ranks j v) meet⟩

def flatDividingSubwalls_aux_pitch (p : ℕ) := 2*(p.choose 2+1)

def flatDividingSubwalls_aux_clearance (p : ℕ) := flatDividingSubwalls_aux_pitch p * (2*spacing p+5)

theorem flatDividingSubwalls_aux_registers.stop (R : flatDividingSubwalls_aux_registers c d P X) (many : 0 < p.choose 2)
    (L : flatDividingSubwalls_aux_stock (flatDividingSubwalls_aux_fanSize (p.choose 2)) (flatDividingSubwalls_aux_clearance p) (p.choose 2) P X) :
    flatDividingSubwalls_aux_schedule r P (flatDividingSubwalls_aux_accepted p t h) := by
  apply R.bank.ordered R.M R.tags L.ranks (fun j ↦ (L.entry j.1).arms j.2)
  intro i w run J f tags known
  have deep : flatDividingSubwalls_aux_pitch p * (spacing p+5) ≤ flatDividingSubwalls_aux_clearance p :=
    Nat.mul_le_mul_left _ (by omega)
  have wide : 2*(flatDividingSubwalls_aux_pitch p*(spacing p+1)) ≤ flatDividingSubwalls_aux_clearance p := by
    rw [mul_left_comm]
    exact Nat.mul_le_mul_left _ (by omega)
  obtain ⟨A,ranks⟩ := L.fans R i w run deep wide
  have few := (flatDividingSubwalls_aux_defect.size (R.M i) (X i)).trans (L.size i w run).le
  obtain ⟨C⟩ := A.pack (L.marked R i known A ranks) few
  refine C.assemble tags (Nat.mul_le_mul_left _ (Nat.succ_le_succ few)) ?_
  have hh := A.deep ⟨0,many⟩ ⟨0,by unfold flatDividingSubwalls_aux_fanSize; omega⟩
  have high : flatDividingSubwalls_aux_pitch p * (2*spacing p+1) ≤ 2*(flatDividingSubwalls_aux_pitch p*(spacing p+5)) := by
    rw [mul_left_comm 2 (flatDividingSubwalls_aux_pitch p)]
    exact Nat.mul_le_mul_left _ (by omega)
  unfold inside at hh
  omega

end

-- Graph Minors XIII (9.2), in the form needed in (9.3) and (9.4).
-- The algorithm records the order on each arm for the eventual use
-- of (7.5) if the number of centres reaches the bound of (7.7).
section

variable {P Q : flatDividingSubwalls_aux_inp r → flatDividingSubwalls_aux_mem → Prop}

-- Iterating a linear scan once per vertex costs O((u+1)(u+m+1)).
-- Use a fresh bound for the temporary words on each iteration.
private theorem flatDividingSubwalls_aux_sweep.repeatVertices (J : flatDividingSubwalls_aux_inp r → ℕ → flatDividingSubwalls_aux_mem → Prop)
    (start : ∀ i w, P i w → J i 0 (update w 22 0))
    (data : ∀ i j w, J i j w → flatDividingSubwalls_aux_heap i w)
    (scan : flatDividingSubwalls_aux_sweep (Sigma.fst : flatDividingSubwalls_aux_rowIndex r .vertices → flatDividingSubwalls_aux_inp r)
      (fun z w ↦ J z.1 z.2.val w ∧ w 22 = z.2.val)
      (fun z w ↦ J z.1 (z.2.val+1) (update w 22 (z.2.val+1)) ∧ w 22 = z.2.val ∧ w 2 = 1))
    (stop : ∀ i w, J i i.u w → Q i w) : flatDividingSubwalls_aux_schedule r P Q := by
  obtain ⟨A,c,d,run⟩ := scan
  obtain ⟨C,e,g,boot⟩ := flatDividingSubwalls_aux_fast.minus 22 2 2
  obtain ⟨B,f,h,inc⟩ := flatDividingSubwalls_aux_fast.plus 22 22 2
  let code := flatDividingSubwalls_aux_seq C (flatDividingSubwalls_aux_skip 4 2 (flatDividingSubwalls_aux_repeatLT 22 4 (flatDividingSubwalls_aux_seq A B)))
  refine ⟨code,c+f+e+2,d+g+h+1,?_⟩
  intro i n m lo bound p
  have pos : 2 ≤ n := by unfold flatDividingSubwalls_aux_origin at lo; omega
  let cap := n^(d+g+h+1)
  have le : n ≤ cap := Nat.le_self_pow (by omega) _
  have more (j) (hj : j ≤ d+g+h+1) : n^j ≤ cap := Nat.pow_le_pow_right (by omega) hj
  have first := (boot pos bound (more g (by omega))).1
  simp only [tsub_self] at first
  let I (j : ℕ) (w : flatDividingSubwalls_aux_mem) := flatDividingSubwalls_aux_bound n w ∧ J i j w ∧ w 22 = j
  have init : I 0 (update m 22 0) :=
    ⟨ruralDivisions_aux_boundedWrite bound (Nat.zero_le _),start i m p,by simp⟩
  let N := i.u+i.m+1
  have step (j) (lt : j < i.u) (w) (old : I j w) :
      ∃ z, flatDividingSubwalls_aux_runs (flatDividingSubwalls_aux_seq A B) cap w (c*N+f) z ∧ I (j+1) z := by
    let k : flatDividingSubwalls_aux_rowIndex r .vertices := ⟨i,⟨j,lt⟩⟩
    obtain ⟨z,s,sz,next,atJ,unit⟩ := run k lo old.1 old.2
    change z 22 = j at atJ
    have go := (inc pos sz (more h (by omega))).1
    dsimp only at go
    rw [atJ,unit] at go
    exact ⟨_,ruralDivisions_aux_runs.seq (flatDividingSubwalls_aux_more s (more _ (by omega))) go,
      ruralDivisions_aux_boundedWrite sz (by unfold flatDividingSubwalls_aux_origin at lo; omega),next,by simp⟩
  obtain ⟨w,done,b,endJ,_⟩ := flatDividingSubwalls_aux_counted (x := 22) (y := 4) init
    (fun j _ w hw ↦ ⟨hw.1.up le,hw.2.2,(data i j w hw.2.1).loaded.size .vertices,
      (data i j w hw.2.1).loaded.unit⟩) step
  refine ⟨w,ruralDivisions_aux_runs.mono (ruralDivisions_aux_runs.seq first done) ?_,
    b.up le,stop i w endJ⟩
  rw [Nat.add_comm i.m i.u,mul_assoc (c+f+e+2),mul_comm (c+f+e+2),Nat.succ_mul]
  change e + (i.u*(c*N+f+1)+1) ≤ (i.u*N+N)*(c+f+e+2)
  have hn : 1 ≤ N := Nat.succ_pos _
  have h₁ : c*N+f+1 ≤ N*(c+f+e+2) := by
    have := Nat.mul_le_mul_right (f+1) hn
    nlinarith
  have h₂ : e+1 ≤ N*(c+f+e+2) := by
    have := Nat.mul_le_mul_right (c+f+e+2) hn
    omega
  rw [add_mul,mul_assoc i.u]
  have := Nat.mul_le_mul_left i.u h₁
  omega

end

section

open Set

variable {u m : ℕ} {Γ : Graph (Fin u) (Fin m)}
  {S X Y : Set (Fin u)} {A : Set (Fin m)} {F : Fin u → ℕ}

-- Graph Minors XIII (9.2), construction of the witness forest.
-- A forbidden vertex stores 0 and an unreached vertex stores 1.
-- Otherwise store the parent index plus two. Roots point to themselves.
private def flatDividingSubwalls_aux_follows (P : Path Γ) (S : Set (Fin u)) (A : Set (Fin m))
    (X : Set (Fin u)) (F : Fin u → ℕ) :=
  range P.v ⊆ S ∧ range P.e ⊆ A ∧ P.v (Fin.last _) ∈ X ∧
    F (P.v (Fin.last _)) = (P.v (Fin.last _)).val+2 ∧
    ∀ j : Fin P.len, F (P.v j.castSucc) = (P.v j.succ).val+2 ∧ P.v j.castSucc ∉ X

private theorem flatDividingSubwalls_aux_follows.label {P : Path Γ} (p : flatDividingSubwalls_aux_follows P S A X F)
    (v) (h : v ∈ range P.v) : 2 ≤ F v ∧ F v ≤ u+1 := by
  obtain ⟨j,rfl⟩ := h
  cases j using Fin.lastCases with
  | last => rw [p.2.2.2.1]; omega
  | cast j => rw [(p.2.2.2.2 j).1]; omega

private theorem flatDividingSubwalls_aux_follows.change {P : Path Γ} (p : flatDividingSubwalls_aux_follows P S A X F)
    {D : Fin u → ℕ} (same : ∀ v ∈ range P.v, D v = F v) :
    flatDividingSubwalls_aux_follows P S A X D :=
  ⟨p.1,p.2.1,p.2.2.1,(same _ (mem_range_self _)).trans p.2.2.2.1,fun j ↦
    ⟨(same _ (mem_range_self _)).trans (p.2.2.2.2 j).1,(p.2.2.2.2 j).2⟩⟩

private theorem flatDividingSubwalls_aux_follows.add {P : Path Γ} (p : flatDividingSubwalls_aux_follows P S A X F)
    {v : Fin u} (inS : v ∈ S) (out : v ∉ X) (fresh : v ∉ range P.v)
    {e} (he : e ∈ A) (edge : Γ.joins e v (P.v 0)) (ptr : F v = (P.v 0).val+2) :
    ∃ Q : Path Γ, Q.v 0 = v ∧ flatDividingSubwalls_aux_follows Q S A X F := by
  let x : Fin (P.len+1+1) → Fin u := Fin.cases v P.v
  let y : Fin (P.len+1) → Fin m := Fin.cases e P.e
  have xv : Injective x := by
    intro i j
    cases i using Fin.cases <;> cases j using Fin.cases <;>
      simp only [x,Fin.cases_zero,Fin.cases_succ]
    · exact fun _ ↦ trivial
    · exact fun eq ↦ False.elim (fresh ⟨_,eq.symm⟩)
    · exact fun eq ↦ False.elim (fresh ⟨_,eq⟩)
    exact fun eq ↦ congrArg Fin.succ (P.v.injective eq)
  have step (i) : Γ.joins (y i) (x i.castSucc) (x i.succ) := by
    cases i using Fin.cases with
    | zero => exact edge
    | succ j =>
      simp only [x,y,Fin.cases_succ,Fin.castSucc_succ]
      exact P.step j
  have ye : Injective y := by
    intro i j eq
    have a := step i
    rw [eq] at a
    rcases a with ⟨s,t⟩|⟨s,t⟩ <;> rcases step j with ⟨d,f⟩|⟨d,f⟩ <;>
      have l := congrArg Fin.val (xv (s.symm.trans d)) <;>
      have r := congrArg Fin.val (xv (t.symm.trans f)) <;>
      simp only [Fin.val_castSucc,Fin.val_succ] at l r <;> omega
  let Q : Path Γ := ⟨_,⟨x,xv⟩,⟨y,ye⟩,step⟩
  have last : Q.v (Fin.last _) = P.v (Fin.last _) := by
    change x (Fin.last (P.len+1)) = _
    rw [← Fin.succ_last]
    exact Fin.cases_succ ..
  refine ⟨Q,rfl,?_,?_,last.symm ▸ p.2.2.1,by rw [last]; exact p.2.2.2.1,?_⟩
  · rintro _ ⟨j,rfl⟩
    change x j ∈ S
    cases j using Fin.cases with
    | zero => exact inS
    | succ j => simp only [x,Fin.cases_succ]; exact p.1 (mem_range_self _)
  · rintro _ ⟨j,rfl⟩
    change y j ∈ A
    cases j using Fin.cases with
    | zero => exact he
    | succ j => simp only [y,Fin.cases_succ]; exact p.2.1 (mem_range_self _)
  intro j
  change F (x j.castSucc) = (x j.succ).val+2 ∧ x j.castSucc ∉ X
  cases j using Fin.cases with
  | zero => exact ⟨ptr,out⟩
  | succ j =>
    simp only [x,Fin.cases_succ,Fin.castSucc_succ]
    exact p.2.2.2.2 j

end

section

open Set

variable {u m : ℕ} {Γ : Graph (Fin u) (Fin m)}
  {S X Y : Set (Fin u)} {A : Set (Fin m)} {F : Fin u → ℕ}

private structure flatDividingSubwalls_aux_parents (Γ : Graph (Fin u) (Fin m)) (S : Set (Fin u))
    (A : Set (Fin m)) (X Y : Set (Fin u)) (F : Fin u → ℕ) : Prop where
  root : X ⊆ Y
  unseen : ∀ v ∉ Y, F v = if v ∈ S then 1 else 0
  path : ∀ v ∈ Y, ∃ P : Path Γ, P.v 0 = v ∧ flatDividingSubwalls_aux_follows P S A X F

private def flatDividingSubwalls_aux_springs (S X : Set (Fin u)) (v : Fin u) :=
  if v ∈ X then v.val+2 else if v ∈ S then 1 else 0

private theorem flatDividingSubwalls_aux_parents.start (Γ : Graph (Fin u) (Fin m))
    (A : Set (Fin m)) (sub : X ⊆ S) : flatDividingSubwalls_aux_parents Γ S A X X (flatDividingSubwalls_aux_springs S X) := by
  refine ⟨Subset.rfl,fun v hv ↦ if_neg hv,?_⟩
  intro v h
  let P : Path Γ := ⟨0,⟨fun _ ↦ v,fun i j _ ↦ Fin.ext (by omega)⟩,
    ⟨Fin.elim0,fun e ↦ Fin.elim0 e⟩,fun e ↦ Fin.elim0 e⟩
  refine ⟨P,rfl,?_,?_,h,if_pos h,fun e ↦ Fin.elim0 e⟩
  · rintro _ ⟨j,rfl⟩
    exact sub h
  rintro _ ⟨j,rfl⟩
  exact Fin.elim0 j

private theorem flatDividingSubwalls_aux_parents.live (p : flatDividingSubwalls_aux_parents Γ S A X Y F) (v) : 2 ≤ F v ↔ v ∈ Y := by
  by_cases h : v ∈ Y
  · obtain ⟨P,eq,path⟩ := p.path _ h
    exact iff_of_true (path.label v ⟨0,eq⟩).1 h
  rw [p.unseen _ h]
  split <;> exact iff_of_false (by decide) h

private theorem flatDividingSubwalls_aux_parents.waiting (p : flatDividingSubwalls_aux_parents Γ S A X Y F) (v) :
    F v = 1 ↔ v ∈ S ∧ v ∉ Y := by
  by_cases h : v ∈ Y
  · have := (p.live v).mpr h
    exact iff_of_false (by omega) (fun z ↦ z.2 h)
  rw [p.unseen _ h]
  simp [h]

private theorem flatDividingSubwalls_aux_parents.small (p : flatDividingSubwalls_aux_parents Γ S A X Y F) (v) : F v ≤ u+1 := by
  by_cases h : v ∈ Y
  · obtain ⟨P,eq,path⟩ := p.path _ h
    exact (path.label v ⟨0,eq⟩).2
  rw [p.unseen _ h]
  split <;> omega

private def flatDividingSubwalls_aux_graft (A : Set (Fin m)) (e : Fin m) (v w : Fin u) (F : Fin u → ℕ) :=
  if e ∈ A ∧ 2 ≤ F v ∧ F w = 1 then update F w (v.val+2) else F

private theorem flatDividingSubwalls_aux_parents.graft (p : flatDividingSubwalls_aux_parents Γ S A X Y F)
    {e : Fin m} {v w} (step : Γ.joins e v w) :
    flatDividingSubwalls_aux_parents Γ S A X (flatDividingSubwalls_aux_spread S A e v w Y) (flatDividingSubwalls_aux_graft A e v w F) := by
  unfold flatDividingSubwalls_aux_graft flatDividingSubwalls_aux_spread
  by_cases fresh : e ∈ A ∧ 2 ≤ F v ∧ F w = 1
  · obtain ⟨hw,out⟩ := (p.waiting w).mp fresh.2.2
    have hv := (p.live v).mp fresh.2.1
    have edge := fresh.1
    rw [if_pos fresh,if_pos (show e ∈ A ∧ v ∈ Y ∧ w ∈ S from ⟨edge,hv,hw⟩)]
    have same (x) (h : x ∈ Y) : update F w (v.val+2) x = F x :=
      update_of_ne (show x ≠ w from fun eq ↦ out (eq ▸ h)) _ _
    have preserve (x) (h : x ∈ Y) :
        ∃ P : Path Γ, P.v 0 = x ∧ flatDividingSubwalls_aux_follows P S A X (update F w (v.val+2)) ∧
          w ∉ range P.v := by
      obtain ⟨P,start,path⟩ := p.path _ h
      have inY : range P.v ⊆ Y := fun z hz ↦ (p.live _).mp (path.label _ hz).1
      exact ⟨P,start,path.change (fun _ h ↦ same _ (inY h)),fun h ↦ out (inY h)⟩
    refine ⟨p.root.trans (subset_insert _ _),?_,?_⟩
    · intro x no
      rw [update_of_ne (show x ≠ w from fun h ↦ no (.inl h))]
      exact p.unseen _ (fun h ↦ no (.inr h))
    rintro x (rfl|h)
    · obtain ⟨P,start,path,miss⟩ := preserve _ hv
      exact path.add hw (fun a ↦ out (p.root a)) miss edge
        (by rw [start]; exact step.symm) (by rw [update_self,start])
    obtain ⟨P,start,path,_⟩ := preserve _ h
    exact ⟨_,start,path⟩
  rw [if_neg fresh]
  split
  · rename_i old
    obtain ⟨he,hv,hw⟩ := old
    have seen : w ∈ Y := by
      by_contra no
      exact fresh ⟨he,(p.live v).mpr hv,(p.waiting w).mpr ⟨hw,no⟩⟩
    rwa [insert_eq_of_mem seen]
  exact p

end

section

open Set

variable {u m : ℕ} {Γ : Graph (Fin u) (Fin m)}
  {S X Y : Set (Fin u)} {A : Set (Fin m)} {F : Fin u → ℕ}

-- Both orientations are tested during a single visit to an edge.
-- At most one of its two ends can acquire a parent in that visit.
private def flatDividingSubwalls_aux_child (v w : Fin u) (F : Fin u → ℕ) := if 2 ≤ F v then w else v

private def flatDividingSubwalls_aux_previous (v w : Fin u) (F : Fin u → ℕ) := if 2 ≤ F v then v else w

private def flatDividingSubwalls_aux_newLink (A : Set (Fin m)) (e : Fin m) (v w : Fin u) (F : Fin u → ℕ) :=
  let x := flatDividingSubwalls_aux_previous v w F
  let y := flatDividingSubwalls_aux_child v w F
  if e ∈ A ∧ 2 ≤ F x ∧ F y = 1 then x.val + 2 else F y

private def flatDividingSubwalls_aux_linkUp (A : Set (Fin m)) (e : Fin m) (v w : Fin u) (F : Fin u → ℕ) :=
  update F (flatDividingSubwalls_aux_child v w F) (flatDividingSubwalls_aux_newLink A e v w F)

private theorem flatDividingSubwalls_aux_linkUp.eq (A : Set (Fin m)) (e : Fin m) (v w : Fin u) (F : Fin u → ℕ) :
    flatDividingSubwalls_aux_linkUp A e v w F = flatDividingSubwalls_aux_graft A e w v (flatDividingSubwalls_aux_graft A e v w F) := by
  by_cases seen : 2 ≤ F v
  · have live : 2 ≤ flatDividingSubwalls_aux_graft A e v w F v := by
      unfold flatDividingSubwalls_aux_graft
      split
      · rename_i h
        have ne : v ≠ w := by intro eq; have := h.2.2; subst w; omega
        rw [update_of_ne ne]
        exact seen
      exact seen
    have no : flatDividingSubwalls_aux_graft A e w v (flatDividingSubwalls_aux_graft A e v w F) = flatDividingSubwalls_aux_graft A e v w F :=
      if_neg (fun h ↦ (show flatDividingSubwalls_aux_graft A e v w F v ≠ 1 by omega) h.2.2)
    rw [no]
    simp only [flatDividingSubwalls_aux_linkUp,flatDividingSubwalls_aux_newLink,flatDividingSubwalls_aux_previous,flatDividingSubwalls_aux_child,if_pos seen,flatDividingSubwalls_aux_graft]
    split <;> simp
  have no : flatDividingSubwalls_aux_graft A e v w F = F := if_neg (fun h ↦ seen h.2.1)
  rw [no]
  simp only [flatDividingSubwalls_aux_linkUp,flatDividingSubwalls_aux_newLink,flatDividingSubwalls_aux_previous,flatDividingSubwalls_aux_child,if_neg seen,flatDividingSubwalls_aux_graft]
  split <;> simp

private def flatDividingSubwalls_aux_sprout (Γ : Graph (Fin u) (Fin m)) (A : Set (Fin m))
    (F : Fin u → ℕ) : ℕ → Fin u → ℕ
  | 0 => F
  | j+1 =>
    let T := flatDividingSubwalls_aux_sprout Γ A F j
    if h : j < m then
      let e : Fin m := ⟨j,h⟩
      flatDividingSubwalls_aux_linkUp A e (Γ.tail e) (Γ.head e) T
    else T

private def flatDividingSubwalls_aux_forest (Γ : Graph (Fin u) (Fin m)) (S : Set (Fin u))
    (A : Set (Fin m)) (X : Set (Fin u)) : ℕ → Fin u → ℕ
  | 0 => flatDividingSubwalls_aux_springs S X
  | j+1 => flatDividingSubwalls_aux_sprout Γ A (flatDividingSubwalls_aux_forest Γ S A X j) m

private theorem flatDividingSubwalls_aux_parents.sprout (p : flatDividingSubwalls_aux_parents Γ S A X Y F) (j : ℕ) :
    flatDividingSubwalls_aux_parents Γ S A X (flatDividingSubwalls_aux_round Γ S A Y j) (flatDividingSubwalls_aux_sprout Γ A F j) := by
  induction j with
  | zero => exact p
  | succ j ih =>
    rw [flatDividingSubwalls_aux_round,flatDividingSubwalls_aux_sprout]
    dsimp only
    split
    · rename_i lt
      let e : Fin m := ⟨j,lt⟩
      have edge : Γ.joins e (Γ.tail e) (Γ.head e) := .inl ⟨rfl,rfl⟩
      rw [flatDividingSubwalls_aux_linkUp.eq]
      exact (ih.graft edge).graft edge.symm
    exact ih

private theorem flatDividingSubwalls_aux_forest.ok (Γ : Graph (Fin u) (Fin m)) (A : Set (Fin m))
    (sub : X ⊆ S) (j) :
    flatDividingSubwalls_aux_parents Γ S A X (flatDividingSubwalls_aux_rounds Γ S A X j) (flatDividingSubwalls_aux_forest Γ S A X j) := by
  induction j with
  | zero => exact flatDividingSubwalls_aux_parents.start Γ A sub
  | succ j ih => exact ih.sprout _

private theorem flatDividingSubwalls_aux_forest.terminal (Γ : Graph (Fin u) (Fin m)) (A : Set (Fin m))
    (sub : X ⊆ S) :
    flatDividingSubwalls_aux_parents Γ S A X (flatDividingSubwalls_aux_reached Γ S A X) (flatDividingSubwalls_aux_forest Γ S A X u) := by
  rw [← flatDividingSubwalls_aux_roundsFinal Γ A sub]
  exact flatDividingSubwalls_aux_forest.ok Γ A sub _

end

section

variable {c d : ℕ} {P : flatDividingSubwalls_aux_inp r → flatDividingSubwalls_aux_mem → Prop}

-- One mutable column after the previously archived data.
private def flatDividingSubwalls_aux_buffer (P : flatDividingSubwalls_aux_inp r → flatDividingSubwalls_aux_mem → Prop) (c : ℕ) (i : flatDividingSubwalls_aux_inp r)
    (F : Fin i.u → ℕ) (w : flatDividingSubwalls_aux_mem) :=
  P i w ∧ ∀ j : Fin i.u, w (flatDividingSubwalls_aux_slot c i+j.val) = F j

private theorem flatDividingSubwalls_aux_buffer.reg (a : flatDividingSubwalls_aux_archive c d P) {i : flatDividingSubwalls_aux_inp r} {F w}
    (p : flatDividingSubwalls_aux_buffer P c i F w) {j v : ℕ} (tmp : 16 ≤ j ∧ j < 38) (le : v ≤ w 38) :
    flatDividingSubwalls_aux_buffer P c i F (update w j v) := by
  refine ⟨a.reg p.1 (.inr tmp) le,?_⟩
  intro k
  have := flatDividingSubwalls_aux_slot.big c i
  rw [update_of_ne (by omega)]
  exact p.2 k

private theorem flatDividingSubwalls_aux_buffer.write (a : flatDividingSubwalls_aux_archive c d P) (gap : c < d) {i : flatDividingSubwalls_aux_inp r} {F w}
    (p : flatDividingSubwalls_aux_buffer P c i F w) (j : Fin i.u) (v : ℕ) (le : v ≤ w 38) :
    flatDividingSubwalls_aux_buffer P c i (update F j v) (update w (flatDividingSubwalls_aux_slot c i+j.val) v) := by
  have lo := flatDividingSubwalls_aux_slot.big c i
  have hi : flatDividingSubwalls_aux_slot c i + j.val < w 38 :=
    (Nat.add_lt_add_left j.isLt _).trans ((flatDividingSubwalls_aux_slot.ends c i .vertices).trans_le
      ((flatDividingSubwalls_aux_slot.mono gap i).trans (a.size _ _ p.1).room))
  constructor
  · apply a.retain _ _ _ p.1 ((a.size _ _ p.1).set (by omega) hi le)
    intro k perm
    unfold flatDividingSubwalls_aux_permanent at perm
    exact update_of_ne (by omega) _ _
  intro k
  by_cases eq : k = j
  · subst k; simp
  rw [update_of_ne (by omega),update_of_ne eq]
  exact p.2 k

private theorem flatDividingSubwalls_aux_buffer.tick (a : flatDividingSubwalls_aux_archive c d P) (gap : c < d) {i : flatDividingSubwalls_aux_inp r} {F w}
    (p : flatDividingSubwalls_aux_buffer P c i F w) (j : Fin i.u) (v k : ℕ)
    (le : v ≤ w 38) (step : k+1 ≤ w 38) :
    flatDividingSubwalls_aux_buffer P c i (update F j v) (flatDividingSubwalls_aux_tick w (flatDividingSubwalls_aux_slot c i+j.val) v k) := by
  have lo := flatDividingSubwalls_aux_slot.big c i
  have first := flatDividingSubwalls_aux_buffer.reg a p (j := 19) (v := 0) (by decide) (Nat.zero_le _)
  have next := flatDividingSubwalls_aux_buffer.write a gap first j v (by simpa using le)
  exact flatDividingSubwalls_aux_buffer.reg a next (by decide)
    (by simpa [show 38 ≠ flatDividingSubwalls_aux_slot c i + j.val by omega] using step)

private theorem flatDividingSubwalls_aux_buffer.key {Ω : Type} {Q : Ω → flatDividingSubwalls_aux_mem → Prop}
    (a : flatDividingSubwalls_aux_archive c d P) (gap : c < d) (π : Ω → flatDividingSubwalls_aux_inp r)
    (F : ∀ z, Fin (π z).u → ℕ) (get : ∀ z w, Q z w → flatDividingSubwalls_aux_buffer P c (π z) (F z) w)
    (j : ∀ z, Fin (π z).u) (key : flatDividingSubwalls_aux_key Q (fun z ↦ (j z).val)) :
    flatDividingSubwalls_aux_key Q (fun z ↦ F z (j z)) := by
  apply ((flatDividingSubwalls_aux_key.slot c π (fun _ _ h ↦ a.stable.heap _ _ (get _ _ h).1)).add key).peek
  intro z w p
  have h := get z w p
  have low := flatDividingSubwalls_aux_slot.big c (π z)
  have high : flatDividingSubwalls_aux_slot c (π z) + (j z).val < w 38 :=
    (Nat.add_lt_add_left (j z).isLt _).trans ((flatDividingSubwalls_aux_slot.ends c (π z) .vertices).trans_le
      ((flatDividingSubwalls_aux_slot.mono gap _).trans (a.size _ _ h.1).room))
  exact ⟨high,by omega,by omega,by omega,h.2 _⟩

end

section

variable {Ω : Type} {Q : Ω → flatDividingSubwalls_aux_mem → Prop} {c d : ℕ}
    {P : flatDividingSubwalls_aux_inp r → flatDividingSubwalls_aux_mem → Prop}

private theorem flatDividingSubwalls_aux_key.pick {x y : Ω → ℕ} {R : Ω → Prop} [DecidablePred R]
    (test : flatDividingSubwalls_aux_pred Q R) (l : flatDividingSubwalls_aux_key Q x) (h : flatDividingSubwalls_aux_key Q y) :
    flatDividingSubwalls_aux_key Q (fun z ↦ if R z then x z else y z) := by
  apply (test.choose l h).congr
  intro z
  split_ifs <;> rfl

-- Compute the address and new value in a single change of parent.
private theorem flatDividingSubwalls_aux_buffer.link (a : flatDividingSubwalls_aux_archive c d P) (gap : c < d)
    (π : Ω → flatDividingSubwalls_aux_inp r) (F : ∀ z, Fin (π z).u → ℕ)
    (get : ∀ z w, Q z w → flatDividingSubwalls_aux_buffer P c (π z) (F z) w)
    (A : ∀ z, Set (Fin (π z).m)) (e : ∀ z, Fin (π z).m)
    (v w : ∀ z, Fin (π z).u)
    (edge : flatDividingSubwalls_aux_pred Q (fun z ↦ e z ∈ A z))
    (l : flatDividingSubwalls_aux_key Q (fun z ↦ (v z).val)) (h : flatDividingSubwalls_aux_key Q (fun z ↦ (w z).val)) :
    flatDividingSubwalls_aux_key Q (fun z ↦ flatDividingSubwalls_aux_slot c (π z) + (flatDividingSubwalls_aux_child (v z) (w z) (F z)).val) ∧
    flatDividingSubwalls_aux_key Q (fun z ↦ flatDividingSubwalls_aux_newLink (A z) (e z) (v z) (w z) (F z)) := by
  have read := flatDividingSubwalls_aux_buffer.key a gap π F get
  have seen := (flatDividingSubwalls_aux_key.const 2).le (read v l)
  let x (z) := flatDividingSubwalls_aux_previous (v z) (w z) (F z)
  let y (z) := flatDividingSubwalls_aux_child (v z) (w z) (F z)
  have parent : flatDividingSubwalls_aux_key Q (fun z ↦ (x z).val) := by
    apply (flatDividingSubwalls_aux_key.pick seen l h).congr
    intro z
    unfold x flatDividingSubwalls_aux_previous
    split <;> rfl
  have child : flatDividingSubwalls_aux_key Q (fun z ↦ (y z).val) := by
    apply (flatDividingSubwalls_aux_key.pick seen h l).congr
    intro z
    unfold y flatDividingSubwalls_aux_child
    split <;> rfl
  have yes := edge.and (((flatDividingSubwalls_aux_key.const 2).le (read x parent)).and
    ((read y child).eq (flatDividingSubwalls_aux_key.const 1)))
  have off := flatDividingSubwalls_aux_key.slot c π (Q := Q) (fun _ _ p ↦ a.stable.heap _ _ (get _ _ p).1)
  exact ⟨off.add child,flatDividingSubwalls_aux_key.pick yes (parent.add (flatDividingSubwalls_aux_key.const 2)) (read y child)⟩

end

section

variable {c d : ℕ} {P : flatDividingSubwalls_aux_inp r → flatDividingSubwalls_aux_mem → Prop}
  {A : ∀ i : flatDividingSubwalls_aux_inp r, Set (Fin i.m)}
  {X S : ∀ i : flatDividingSubwalls_aux_inp r, Set (Fin i.u)}

private theorem flatDividingSubwalls_aux_newLink.small {u m : ℕ} (A : Set (Fin m)) (e : Fin m) (v w : Fin u)
    (F : Fin u → ℕ) (h : ∀ x, F x ≤ u+1) : flatDividingSubwalls_aux_newLink A e v w F ≤ u+1 := by
  unfold flatDividingSubwalls_aux_newLink
  dsimp only
  split
  · have := (flatDividingSubwalls_aux_previous v w F).isLt
    omega
  exact h _

-- Each scan updates the parent column in place, in increasing
-- edge order, with exactly the same new vertices as the reach test.
private theorem flatDividingSubwalls_aux_archive.growForest (a : flatDividingSubwalls_aux_archive c d P) (gap : c < d)
    (edges : flatDividingSubwalls_aux_maskKey P .edges A) (sub : ∀ i, X i ⊆ S i) :
    flatDividingSubwalls_aux_schedule r (flatDividingSubwalls_aux_withColumn P c .vertices (fun z ↦ flatDividingSubwalls_aux_springs (S z.1) (X z.1) z.2))
      (flatDividingSubwalls_aux_withColumn P c .vertices (fun z ↦ flatDividingSubwalls_aux_forest z.1.G (S z.1) (A z.1) (X z.1) z.1.u z.2)) := by
  let V := flatDividingSubwalls_aux_rowIndex r .vertices
  let π : V → flatDividingSubwalls_aux_inp r := Sigma.fst
  let F (i : flatDividingSubwalls_aux_inp r) := flatDividingSubwalls_aux_forest i.G (S i) (A i) (X i)
  let D (z : V) := flatDividingSubwalls_aux_sprout (π z).G (A (π z)) (F (π z) z.2.val)
  let J (i) (k) (w) := flatDividingSubwalls_aux_buffer P c i (F i k) w
  let K (z : V) (k) (w : flatDividingSubwalls_aux_mem) := flatDividingSubwalls_aux_buffer P c (π z) (D z k) w ∧ w 22 = z.2.val
  apply flatDividingSubwalls_aux_sweep.repeatVertices J
  · intro i w p
    exact flatDividingSubwalls_aux_buffer.reg a (F := flatDividingSubwalls_aux_springs (S i) (X i)) p (by decide) (Nat.zero_le _)
  · exact fun _ _ _ h ↦ a.stable.heap _ _ h.1
  · let T := flatDividingSubwalls_aux_atPort π .edges
    let index (z : T) : flatDividingSubwalls_aux_rowIndex r .edges := ⟨π z.1,z.2⟩
    let Q := flatDividingSubwalls_aux_cursor π K .edges
    have localRead (z : T) (w) (p : Q z w) : flatDividingSubwalls_aux_rowAt P .edges (index z) w :=
      ⟨p.1.1.1,p.2⟩
    let Γ (z : T) := (π z.1).G
    let v (z : T) := (Γ z).tail z.2
    let u (z : T) := (Γ z).head z.2
    let H (z : T) := D z.1 z.2.val
    let child (z : T) := flatDividingSubwalls_aux_child (v z) (u z) (H z)
    let next (z : T) := flatDividingSubwalls_aux_newLink (A (π z.1)) z.2 (v z) (u z) (H z)
    obtain ⟨dst,src⟩ := flatDividingSubwalls_aux_buffer.link (Q := Q) a gap (fun z : T ↦ π z.1) H
      (fun _ _ q ↦ q.1.1) (fun z ↦ A (π z.1)) Sigma.snd v u
      (flatDividingSubwalls_aux_pred.pull edges index localRead) (a.stable.tail.pull index localRead)
      (a.stable.head.pull index localRead)
    have low (z : T) : 38 < flatDividingSubwalls_aux_slot c (π z.1) + (child z).val :=
      (flatDividingSubwalls_aux_slot.big _ _).trans_le (Nat.le_add_right _ _)
    have small (z : T) : next z ≤ flatDividingSubwalls_aux_origin (π z.1) := by
      have h := (flatDividingSubwalls_aux_forest.ok (π z.1).G (A (π z.1)) (sub _) z.1.2.val).sprout z.2.val
      exact (flatDividingSubwalls_aux_newLink.small _ _ _ _ _ h.small).trans (by unfold flatDividingSubwalls_aux_origin; omega)
    apply flatDividingSubwalls_aux_sweep.scan π .edges K _ _ dst src
    · rintro z w ⟨p,idx⟩
      have h := flatDividingSubwalls_aux_buffer.reg a (F := F z.1 z.2.val) p (j := 20) (v := 0)
        (by decide) (Nat.zero_le _)
      exact ⟨flatDividingSubwalls_aux_buffer.reg a h (by decide) (Nat.zero_le _),by simp [idx]⟩
    · exact fun _ _ _ h ↦ a.stable.heap _ _ h.1.1
    · intro z w q
      have lo := low z
      have hi := (flatDividingSubwalls_aux_slot.ends c (π z.1) .vertices).trans_le
        ((flatDividingSubwalls_aux_slot.mono gap _).trans (a.size _ _ q.1.1.1).room)
      have lt := (child z).isLt
      change flatDividingSubwalls_aux_slot c (π z.1) + (π z.1).u < w 38 at hi
      generalize hd : flatDividingSubwalls_aux_slot c (π z.1) + (flatDividingSubwalls_aux_child (v z) (u z) (H z)).val = addr
      change flatDividingSubwalls_aux_slot c (π z.1) + (child z).val = addr at hd
      exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,
        (small z).trans (a.stable.heap _ _ q.1.1.1).gap⟩
    · intro z w q
      have h := (a.stable.heap _ _ q.1.1.1).gap
      have n : z.2.val < (π z.1).m := z.2.isLt
      have st : z.2.val + 1 ≤ w 38 := by unfold flatDividingSubwalls_aux_origin at h; omega
      have live := flatDividingSubwalls_aux_buffer.tick a gap q.1.1 (child z) (next z) _ ((small z).trans h) st
      have eq : D z.1 (z.2.val+1) = update (H z) (child z) (next z) := by
        unfold D
        rw [flatDividingSubwalls_aux_sprout]
        dsimp only
        rw [dif_pos n]
        rfl
      refine ⟨eq.symm ▸ live,?_⟩
      have ne : 22 ≠ flatDividingSubwalls_aux_slot c (π z.1)+(child z).val := by have := low z; omega
      change flatDividingSubwalls_aux_tick w (flatDividingSubwalls_aux_slot c (π z.1)+(child z).val) (next z) _ 22 = _
      simpa [flatDividingSubwalls_aux_tick,ne] using q.1.2
    · rintro z w ⟨p,idx⟩
      have h := (a.stable.heap _ _ p.1).gap
      have lt : z.2.val < (π z).u := z.2.isLt
      refine ⟨?_,idx,(a.base _ _ p.1).unit⟩
      exact flatDividingSubwalls_aux_buffer.reg a p (by decide) (by unfold flatDividingSubwalls_aux_origin at h; omega)
  exact fun _ _ h ↦ h

end

section

variable {c d : ℕ} {P : flatDividingSubwalls_aux_inp r → flatDividingSubwalls_aux_mem → Prop}
  {A : ∀ i : flatDividingSubwalls_aux_inp r, Set (Fin i.m)}
  {X S : ∀ i : flatDividingSubwalls_aux_inp r, Set (Fin i.u)}

private theorem flatDividingSubwalls_aux_archive.parents (a : flatDividingSubwalls_aux_archive c d P) (gap : c < d)
    (edges : flatDividingSubwalls_aux_maskKey P .edges A) (allow : flatDividingSubwalls_aux_maskKey P .vertices S)
    (seed : flatDividingSubwalls_aux_maskKey P .vertices X) (sub : ∀ i, X i ⊆ S i) :
    ∃ Q, flatDividingSubwalls_aux_schedule r P Q ∧ flatDividingSubwalls_aux_archive (c+1) d Q ∧ (∀ i w, Q i w → P i w) ∧
      ∀ {Ω : Type} {T : Ω → flatDividingSubwalls_aux_mem → Prop} (π : Ω → flatDividingSubwalls_aux_inp r)
        (keep : ∀ z w, T z w → Q (π z) w) (j : ∀ z, Fin (π z).u),
        flatDividingSubwalls_aux_key T (fun z ↦ (j z).val) →
          flatDividingSubwalls_aux_key T (fun z ↦ flatDividingSubwalls_aux_forest (π z).G (S (π z)) (A (π z)) (X (π z)) (π z).u (j z)) := by
  let F (z : flatDividingSubwalls_aux_rowIndex r .vertices) := flatDividingSubwalls_aux_forest z.1.G (S z.1) (A z.1) (X z.1) z.1.u z.2
  let Q := flatDividingSubwalls_aux_withColumn P c .vertices F
  have b : flatDividingSubwalls_aux_archive (c+1) d Q := a.append _ _
  refine ⟨Q,?_,b,fun _ _ q ↦ q.1,?_⟩
  · have init : flatDividingSubwalls_aux_key (flatDividingSubwalls_aux_rowAt P .vertices) (fun z ↦ flatDividingSubwalls_aux_springs (S z.1) (X z.1) z.2) :=
      flatDividingSubwalls_aux_pred.choose seed ((a.stable.row .vertices).add (flatDividingSubwalls_aux_key.const 2))
        (flatDividingSubwalls_aux_pred.choose allow (flatDividingSubwalls_aux_key.const 1) (flatDividingSubwalls_aux_key.const 0))
    have low (z : flatDividingSubwalls_aux_rowIndex r .vertices) : flatDividingSubwalls_aux_springs (S z.1) (X z.1) z.2 ≤ flatDividingSubwalls_aux_origin z.1 :=
      ((flatDividingSubwalls_aux_parents.start z.1.G (A z.1) (sub z.1)).small z.2).trans
        (by unfold flatDividingSubwalls_aux_origin; omega)
    exact (a.fill gap init low).schedule.seq (a.growForest gap edges sub)
  intro Ω T π keep j key
  exact flatDividingSubwalls_aux_column.read (t := .vertices) (c := c) (v := F) π
    (fun _ _ h ↦ b.stable.heap _ _ (keep _ _ h)) (fun _ _ h ↦
      (flatDividingSubwalls_aux_slot.mono gap _).trans (b.size _ _ (keep _ _ h)).room)
    (fun _ _ h ↦ (keep _ _ h).2) j key

end

section

open Set

variable {u m : ℕ} {Γ : Graph (Fin u) (Fin m)}
  {S X : Set (Fin u)} {A : Set (Fin m)} {F : Fin u → ℕ}

-- Follow parent pointers from a designated vertex to a root. The
-- root's self-pointer pads the sequence to exactly u entries.
private def flatDividingSubwalls_aux_crawl (P : Path G) (k : ℕ) :=
  P.v ⟨min k P.len,by omega⟩

private theorem flatDividingSubwalls_aux_crawl.zero (P : Path G) : flatDividingSubwalls_aux_crawl P 0 = P.v 0 := by
  exact congrArg P.v (Fin.ext (by simp))

private theorem flatDividingSubwalls_aux_crawl.step {P : Path Γ} (path : flatDividingSubwalls_aux_follows P S A X F) (k : ℕ) :
    F (flatDividingSubwalls_aux_crawl P k) - 2 = (flatDividingSubwalls_aux_crawl P (k+1)).val := by
  by_cases h : k < P.len
  · let j : Fin P.len := ⟨k,h⟩
    have a : flatDividingSubwalls_aux_crawl P k = P.v j.castSucc :=
      congrArg P.v (Fin.ext (min_eq_left h.le))
    have b : flatDividingSubwalls_aux_crawl P (k+1) = P.v j.succ :=
      congrArg P.v (Fin.ext (min_eq_left h))
    rw [a,b,(path.2.2.2.2 j).1,Nat.add_sub_cancel]
  have rest (n) (le : P.len ≤ n) : flatDividingSubwalls_aux_crawl P n = P.v (Fin.last _) :=
    congrArg P.v (Fin.ext (min_eq_right le))
  rw [rest k (by omega),rest (k+1) (by omega),path.2.2.2.1,Nat.add_sub_cancel]

def flatDividingSubwalls_aux_pathRank (P : Path G) (v : U) :=
  if mem : v ∈ range P.v then mem.choose.val+1 else 0

theorem flatDividingSubwalls_aux_pathRank.ranked (P : Path G) : flatDividingSubwalls_aux_rankedArm P (flatDividingSubwalls_aux_pathRank P) := by
  constructor
  · intro j
    have mem : P.v j ∈ range P.v := mem_range_self _
    rw [flatDividingSubwalls_aux_pathRank,dif_pos mem,P.v.injective mem.choose_spec]
  exact fun v h ↦ dif_neg h

-- Ignore a repeated write at the root. The resulting column gives
-- the exact position on the simple path and zero away from it.
private def flatDividingSubwalls_aux_prefixRanks (P : Path G) (k : ℕ) (v : U) :=
  if flatDividingSubwalls_aux_pathRank P v ≤ k then flatDividingSubwalls_aux_pathRank P v else 0

private theorem flatDividingSubwalls_aux_prefixRanks.zero (P : Path G) : flatDividingSubwalls_aux_prefixRanks P 0 = fun _ ↦ 0 := by
  funext v
  unfold flatDividingSubwalls_aux_prefixRanks
  split <;> omega

private theorem flatDividingSubwalls_aux_prefixRanks.done (P : Path Γ) : flatDividingSubwalls_aux_prefixRanks P u = flatDividingSubwalls_aux_pathRank P := by
  funext v
  apply if_pos
  by_cases h : v ∈ range P.v
  · obtain ⟨j,rfl⟩ := h
    rw [(flatDividingSubwalls_aux_pathRank.ranked P).1]
    exact le_trans (show j.val+1 ≤ P.len+1 from j.isLt) (flatDividingSubwalls_aux_pathWords.short P)
  rw [(flatDividingSubwalls_aux_pathRank.ranked P).2 _ h]
  exact Nat.zero_le _

private theorem flatDividingSubwalls_aux_prefixRanks.next [DecidableEq U] (P : Path G) (k : ℕ) :
    flatDividingSubwalls_aux_prefixRanks P (k+1) = update (flatDividingSubwalls_aux_prefixRanks P k) (flatDividingSubwalls_aux_crawl P k)
      (if flatDividingSubwalls_aux_prefixRanks P k (flatDividingSubwalls_aux_crawl P k) = 0 then k+1 else flatDividingSubwalls_aux_prefixRanks P k (flatDividingSubwalls_aux_crawl P k)) := by
  have key := flatDividingSubwalls_aux_pathRank.ranked P
  funext v
  by_cases eq : v = flatDividingSubwalls_aux_crawl P k
  · subst v
    rw [update_self]
    unfold flatDividingSubwalls_aux_prefixRanks flatDividingSubwalls_aux_crawl
    rw [key.1]
    dsimp only
    rcases le_or_gt k P.len with h|h
    · simp [min_eq_left h]
    simp [min_eq_right h.le,show P.len+1 ≤ k+1 by omega,show P.len+1 ≤ k from h]
  rw [update_of_ne eq]
  have diff : flatDividingSubwalls_aux_pathRank P v ≠ k+1 := by
    intro h
    obtain ⟨j,rfl⟩ := (key.mem _).mp (show 0 < flatDividingSubwalls_aux_pathRank P v by omega)
    rw [key.1] at h
    exact eq (congrArg P.v (Fin.ext (by dsimp only; omega)))
  unfold flatDividingSubwalls_aux_prefixRanks
  split_ifs <;> omega

end

section

variable {c d : ℕ} {P : flatDividingSubwalls_aux_inp r → flatDividingSubwalls_aux_mem → Prop}
  {L : ∀ i : flatDividingSubwalls_aux_inp r, Path i.G}

private theorem flatDividingSubwalls_aux_key.agree {Ω : Type} {Q : Ω → flatDividingSubwalls_aux_mem → Prop} {x y : Ω → ℕ}
    (a : flatDividingSubwalls_aux_key Q x) (eq : ∀ i w, Q i w → x i = y i) : flatDividingSubwalls_aux_key Q y := by
  obtain ⟨f,hf,ok⟩ := a
  exact ⟨f,hf,fun i M w p stk ↦ by rw [ok i M w p stk,eq i M p]⟩

private theorem flatDividingSubwalls_aux_archive.traceRanks (a : flatDividingSubwalls_aux_archive c d P) (gap : c < d)
    (visit : flatDividingSubwalls_aux_key (flatDividingSubwalls_aux_rowAt P .vertices)
      (fun z ↦ (flatDividingSubwalls_aux_crawl (L z.1) z.2.val).val)) :
    flatDividingSubwalls_aux_pass r P (flatDividingSubwalls_aux_withColumn P c .vertices
      (fun z ↦ flatDividingSubwalls_aux_pathRank (L z.1) z.2)) := by
  have clear := a.fill gap (t := .vertices) (flatDividingSubwalls_aux_key.const 0) (fun _ ↦ Nat.zero_le _)
  let J (i : flatDividingSubwalls_aux_inp r) k := flatDividingSubwalls_aux_buffer P c i (flatDividingSubwalls_aux_prefixRanks (L i) k)
  let Q := flatDividingSubwalls_aux_scanAt J .vertices
  let v (z : flatDividingSubwalls_aux_rowIndex r .vertices) := flatDividingSubwalls_aux_crawl (L z.1) z.2.val
  let loc (z : flatDividingSubwalls_aux_rowIndex r .vertices) := flatDividingSubwalls_aux_slot c z.1 + (v z).val
  let old (z : flatDividingSubwalls_aux_rowIndex r .vertices) := flatDividingSubwalls_aux_prefixRanks (L z.1) z.2.val (v z)
  let val (z : flatDividingSubwalls_aux_rowIndex r .vertices) := if old z = 0 then z.2.val+1 else old z
  have sub (z w) (p : Q z w) : flatDividingSubwalls_aux_rowAt P .vertices z w := ⟨p.1.1,p.2⟩
  have get : flatDividingSubwalls_aux_key Q loc := ((flatDividingSubwalls_aux_key.slot c (Q := flatDividingSubwalls_aux_rowAt P .vertices)
    Sigma.fst (fun _ _ p ↦ a.stable.heap _ _ p.1)).add visit).pull id sub
  have read : flatDividingSubwalls_aux_key Q old := flatDividingSubwalls_aux_buffer.key a gap Sigma.fst
    (fun z ↦ flatDividingSubwalls_aux_prefixRanks (L z.1) z.2.val) (fun _ _ p ↦ p.1) v (visit.pull id sub)
  have put : flatDividingSubwalls_aux_key Q val := flatDividingSubwalls_aux_key.pick (read.eq (flatDividingSubwalls_aux_key.const 0))
    (((a.stable.row .vertices).pull id sub).add (flatDividingSubwalls_aux_key.const 1)) read
  have bounds (z w) (p : Q z w) : 38 < loc z ∧ loc z < w 38 ∧
      val z ≤ w 38 ∧ z.2.val+1 ≤ w 38 := by
    have lo := flatDividingSubwalls_aux_slot.big c z.1
    have hi := (flatDividingSubwalls_aux_slot.ends c z.1 .vertices).trans_le
      ((flatDividingSubwalls_aux_slot.mono gap _).trans (a.size _ _ p.1.1).room)
    have lt : loc z < w 38 := (Nat.add_lt_add_left (v z).isLt _).trans hi
    have bound := (a.size _ _ p.1.1).bound (loc z) (by unfold loc; omega) (.inr (by unfold loc; omega))
    have pos : z.2.val < z.1.u := z.2.isLt
    have ge := (a.stable.heap _ _ p.1.1).gap
    have next : z.2.val+1 ≤ w 38 := by unfold flatDividingSubwalls_aux_origin at ge; omega
    refine ⟨lo.trans_le (Nat.le_add_right _ _),lt,?_,next⟩
    unfold val
    split
    · exact next
    exact (p.1.2 (v z)).symm.trans_le bound
  apply clear.seq
  apply flatDividingSubwalls_aux_pass.scan .vertices J loc val get put
  · intro i w p
    unfold J
    rw [flatDividingSubwalls_aux_prefixRanks.zero]
    have first := flatDividingSubwalls_aux_buffer.reg a (F := fun _ ↦ 0) p (j := 20) (v := 0) (by decide) (Nat.zero_le _)
    exact flatDividingSubwalls_aux_buffer.reg a first (by decide) (Nat.zero_le _)
  · exact fun _ _ _ p ↦ a.stable.heap _ _ p.1
  · intro z w p
    obtain ⟨lo,hi,le,_⟩ := bounds _ _ p
    exact ⟨by omega,by omega,by omega,by omega,by omega,hi,le⟩
  · intro z w p
    obtain ⟨_,_,le,st⟩ := bounds _ _ p
    unfold J
    rw [flatDividingSubwalls_aux_prefixRanks.next]
    exact flatDividingSubwalls_aux_buffer.tick a gap p.1 (v z) (val z) _ le st
  intro i w p
  change flatDividingSubwalls_aux_buffer P c i (flatDividingSubwalls_aux_prefixRanks (L i) i.u) w at p
  rw [flatDividingSubwalls_aux_prefixRanks.done] at p
  exact p

end

section

open Set

variable {c d : ℕ} {P : flatDividingSubwalls_aux_inp r → flatDividingSubwalls_aux_mem → Prop}
  {A : ∀ i : flatDividingSubwalls_aux_inp r, Set (Fin i.m)}
  {X S Y : ∀ i : flatDividingSubwalls_aux_inp r, Set (Fin i.u)}

-- Choose the last marked vertex. Existence is required only on
-- the current branch of the computation.
private theorem flatDividingSubwalls_aux_archive.lastMarked (a : flatDividingSubwalls_aux_archive c d P) (gap : c < d)
    (mask : flatDividingSubwalls_aux_maskKey P .vertices Y) (yes : ∀ i w, P i w → (Y i).Nonempty) :
    ∃ Q, ∃ v : ∀ i : flatDividingSubwalls_aux_inp r, Fin i.u, flatDividingSubwalls_aux_pass r P Q ∧ flatDividingSubwalls_aux_archive (c+1) d Q ∧
      (∀ i w, Q i w → P i w) ∧ flatDividingSubwalls_aux_key Q (fun i ↦ (v i).val) ∧
      ∀ i w, Q i w → v i ∈ Y i := by
  let f (i : flatDividingSubwalls_aux_inp r) (v : Fin i.u) := if v ∈ Y i then v.val+1 else 0
  have read : flatDividingSubwalls_aux_key (flatDividingSubwalls_aux_rowAt P .vertices) (fun z ↦ f z.1 z.2) :=
    flatDividingSubwalls_aux_key.pick mask ((a.stable.row .vertices).add (flatDividingSubwalls_aux_key.const 1)) (flatDividingSubwalls_aux_key.const 0)
  obtain ⟨Q,pass,b,keep,top⟩ := a.highest gap f read
  have pick (i : flatDividingSubwalls_aux_inp r) : ∃ v : Fin i.u, ∀ w, Q i w →
      v ∈ Y i ∧ flatDividingSubwalls_aux_highest f i i.u = v.val+1 := by
    by_cases h : (Y i).Nonempty
    · obtain ⟨v,hv,maximal⟩ := Set.exists_max_image (Y i) Fin.val (Y i).toFinite h
      have val : f i v = v.val+1 := if_pos hv
      refine ⟨v,fun _ _ ↦ ⟨hv,(flatDividingSubwalls_aux_highest.eq f i v ?_ ?_).trans val⟩⟩
      · rw [val]; unfold flatDividingSubwalls_aux_origin; omega
      intro j
      rw [val]
      unfold f
      split
      · exact Nat.succ_le_succ (maximal _ ‹_›)
      exact Nat.zero_le _
    exact ⟨i.G.tail (flatDividingSubwalls_aux_edge i),fun w p ↦ (h (yes i w (keep i w p))).elim⟩
  choose v hv using pick
  refine ⟨Q,v,pass,b,keep,?_,fun _ _ p ↦ (hv _ _ p).1⟩
  apply (top.sub (flatDividingSubwalls_aux_key.const 1)).agree
  intro i w p
  rw [(hv i w p).2,Nat.add_sub_cancel]

-- Record all vertices of a path in order, then invert the list
-- into a rank column indexed by vertices.
private theorem flatDividingSubwalls_aux_archive.indexPath (a : flatDividingSubwalls_aux_archive c d P) (gap : c+2 ≤ d)
    (L : ∀ i : flatDividingSubwalls_aux_inp r, Path i.G)
    (F : ∀ i : flatDividingSubwalls_aux_inp r, Fin i.u → ℕ)
    (ok : ∀ i w, P i w → flatDividingSubwalls_aux_follows (L i) (S i) (A i) (X i) (F i))
    (start : flatDividingSubwalls_aux_key P (fun i ↦ ((L i).v 0).val))
    (read : ∀ {T : flatDividingSubwalls_aux_rowIndex r .vertices → flatDividingSubwalls_aux_mem → Prop},
      (∀ z w, T z w → P z.1 w) → ∀ j : ∀ z : flatDividingSubwalls_aux_rowIndex r .vertices, Fin z.1.u,
        flatDividingSubwalls_aux_key T (fun z ↦ (j z).val) → flatDividingSubwalls_aux_key T (fun z ↦ F z.1 (j z))) :
    ∃ Q, flatDividingSubwalls_aux_pass r P Q ∧ flatDividingSubwalls_aux_archive (c+2) d Q ∧ (∀ i w, Q i w → P i w) ∧
      flatDividingSubwalls_aux_key (flatDividingSubwalls_aux_rowAt Q .vertices) (fun z ↦ flatDividingSubwalls_aux_pathRank (L z.1) z.2) := by
  let f (i : flatDividingSubwalls_aux_inp r) k := (flatDividingSubwalls_aux_crawl (L i) k).val
  let visit (z : flatDividingSubwalls_aux_rowIndex r .vertices) := f z.1 z.2.val
  let Q := flatDividingSubwalls_aux_withColumn P c .vertices visit
  have b : flatDividingSubwalls_aux_archive (c+1) d Q := a.append _ _
  have walk : flatDividingSubwalls_aux_pass r P Q := by
    apply a.prefix (by omega) f
    · intro i k
      unfold f flatDividingSubwalls_aux_origin
      omega
    · exact start.congr fun i ↦ by simp only [f,flatDividingSubwalls_aux_crawl.zero]
    intro T sub key
    have prev := read (T := T) (fun _ _ q ↦ (sub _ _ q).1)
      (fun z ↦ flatDividingSubwalls_aux_crawl (L z.1) z.2.val) key
    exact (prev.sub (flatDividingSubwalls_aux_key.const 2)).agree
      fun _ _ q ↦ flatDividingSubwalls_aux_crawl.step (ok _ _ (sub _ _ q).1) _
  have get : flatDividingSubwalls_aux_key (flatDividingSubwalls_aux_rowAt Q .vertices) visit :=
    flatDividingSubwalls_aux_column.read (c := c) (t := .vertices) (v := visit) (Q := flatDividingSubwalls_aux_rowAt Q .vertices) Sigma.fst
      (fun _ _ p ↦ b.stable.heap _ _ p.1)
      (fun z _ p ↦ (flatDividingSubwalls_aux_slot.mono (show c+1 ≤ d by omega) z.1).trans (b.size _ _ p.1).room)
      (fun _ _ p ↦ p.1.2) Sigma.snd (b.stable.row .vertices)
  let num (z : flatDividingSubwalls_aux_rowIndex r .vertices) := flatDividingSubwalls_aux_pathRank (L z.1) z.2
  let R := flatDividingSubwalls_aux_withColumn Q (c+1) .vertices num
  have g : flatDividingSubwalls_aux_archive (c+2) d R := b.append _ _
  refine ⟨R,walk.seq (b.traceRanks (L := L) gap get),g,fun _ _ p ↦ p.1.1,?_⟩
  exact flatDividingSubwalls_aux_column.read (c := c+1) (t := .vertices) (v := num) (Q := flatDividingSubwalls_aux_rowAt R .vertices)
    Sigma.fst (fun _ _ p ↦ g.stable.heap _ _ p.1)
    (fun _ _ p ↦ (flatDividingSubwalls_aux_slot.mono gap _).trans (g.size _ _ p.1).room)
    (fun _ _ p ↦ p.1.2) Sigma.snd (g.stable.row .vertices)

end

section

open Set

variable {c d : ℕ} {P : flatDividingSubwalls_aux_inp r → flatDividingSubwalls_aux_mem → Prop}
  {A : ∀ i : flatDividingSubwalls_aux_inp r, Set (Fin i.m)}
  {X S Y : ∀ i : flatDividingSubwalls_aux_inp r, Set (Fin i.u)}

-- Root the forest in X and follow a reached member of Y backwards.
-- The first root encountered is the only vertex of X on the path.
private theorem flatDividingSubwalls_aux_archive.route (a : flatDividingSubwalls_aux_archive c d P)
    (edges : flatDividingSubwalls_aux_maskKey P .edges A) (allow : flatDividingSubwalls_aux_maskKey P .vertices S)
    (seed : flatDividingSubwalls_aux_maskKey P .vertices X) (dest : flatDividingSubwalls_aux_maskKey P .vertices Y)
    (sub : ∀ i, X i ⊆ S i)
    (yes : ∀ i w, P i w → (flatDividingSubwalls_aux_reached i.G (S i) (A i) (X i) ∩ Y i).Nonempty) :
    ∃ Q, ∃ L : ∀ i : flatDividingSubwalls_aux_inp r, Path i.G,
      flatDividingSubwalls_aux_schedule r P Q ∧ flatDividingSubwalls_aux_archive (c+4) (d+(c+4)) Q ∧ (∀ i w, Q i w → P i w) ∧
      flatDividingSubwalls_aux_key (flatDividingSubwalls_aux_rowAt Q .vertices) (fun z ↦ flatDividingSubwalls_aux_pathRank (L z.1) z.2) ∧
      ∀ i w, Q i w → (L i).v 0 ∈ Y i ∧ (L i).v (Fin.last _) ∈ X i ∧
        range (L i).v ⊆ S i ∧ range (L i).e ⊆ A i ∧
        ∀ v ∈ range (L i).v, v ∈ X i → v = (L i).v (Fin.last _) := by
  obtain ⟨T,up,b,pre⟩ := a.grow (c+4)
  obtain ⟨R,run,g,old,get⟩ := b.parents (by omega) (edges.restrict pre)
    (allow.restrict pre) (seed.restrict pre) sub
  have toP : ∀ i w, R i w → P i w := fun _ _ h ↦ pre _ _ (old _ _ h)
  let F (i : flatDividingSubwalls_aux_inp r) := flatDividingSubwalls_aux_forest i.G (S i) (A i) (X i) i.u
  let D (i : flatDividingSubwalls_aux_inp r) := flatDividingSubwalls_aux_reached i.G (S i) (A i) (X i)
  have tree (i : flatDividingSubwalls_aux_inp r) : flatDividingSubwalls_aux_parents i.G (S i) (A i) (X i) (D i) (F i) :=
    flatDividingSubwalls_aux_forest.terminal i.G (A i) (sub i)
  have live : flatDividingSubwalls_aux_maskKey R .vertices D := by
    have read := get (T := flatDividingSubwalls_aux_rowAt R .vertices) Sigma.fst (fun _ _ h ↦ h.1)
      Sigma.snd (g.stable.row .vertices)
    exact ((flatDividingSubwalls_aux_key.const 2).le read).congr fun z ↦ (tree z.1).live _
  have marks : flatDividingSubwalls_aux_maskKey R .vertices (fun i ↦ D i ∩ Y i) :=
    flatDividingSubwalls_aux_pred.and live (dest.restrict toP)
  obtain ⟨B,v,scan,e,keep,key,hv⟩ := g.lastMarked (by omega) marks
    (fun i w q ↦ yes i w (toP i w q))
  have pick (i : flatDividingSubwalls_aux_inp r) : ∃ L : Path i.G, ∀ w, B i w →
      L.v 0 = v i ∧ flatDividingSubwalls_aux_follows L (S i) (A i) (X i) (F i) := by
    by_cases used : ∃ w, B i w
    · obtain ⟨w,p⟩ := used
      obtain ⟨L,path⟩ := (tree i).path _ (hv i w p).1
      exact ⟨L,fun _ _ ↦ path⟩
    let empty : Path i.G := ⟨0,⟨fun _ ↦ v i,fun _ _ _ ↦ Fin.ext (by omega)⟩,
      ⟨Fin.elim0,fun j ↦ Fin.elim0 j⟩,fun j ↦ Fin.elim0 j⟩
    exact ⟨empty,fun w h ↦ (used ⟨w,h⟩).elim⟩
  choose L path using pick
  obtain ⟨Q,follow,z,back,rank⟩ := e.indexPath (S := S) (A := A) (X := X) (by omega)
    L F (fun _ _ p ↦ (path _ _ p).2)
    (key.agree fun _ _ p ↦ congrArg Fin.val (path _ _ p).1.symm)
    (fun inc j read ↦ get Sigma.fst (fun _ _ p ↦ keep _ _ (inc _ _ p)) j read)
  refine ⟨Q,L,(up.schedule.seq run).seq (scan.seq follow).schedule,z,
    fun _ _ p ↦ toP _ _ (keep _ _ (back _ _ p)),rank,?_⟩
  intro i w q
  obtain ⟨eq,hp⟩ := path i w (back _ _ q)
  refine ⟨eq.symm ▸ (hv i w (back _ _ q)).2,hp.2.2.1,hp.1,hp.2.1,?_⟩
  rintro _ ⟨j,rfl⟩ hx
  cases j using Fin.lastCases with
  | last => rfl
  | cast j => exact ((hp.2.2.2.2 j).2 hx).elim

end

section

open Set

variable {A : Set E} {X Y S : Set U}

-- An S-path between X and Y can be found by two searches. The
-- first one ends at the first root in X. The second, in the induced
-- vertex set of the first path, has no internal vertex in either set.
structure flatDividingSubwalls_aux_passage (S : Set U) (A : Set E) (X Y : Set U) (L : Path G) : Prop where
  start : L.v 0 ∈ X
  finish : L.v (Fin.last _) ∈ Y
  inner : L.internal ⊆ S
  edges : range L.e ⊆ A

def flatDividingSubwalls_aux_joinable (G : Graph U E) (S : Set U) (A : Set E) (X Y : Set U) :=
  ∃ x ∈ X, ∃ y ∈ Y, G.reaches (S ∪ X ∪ Y) A x y

private theorem flatDividingSubwalls_aux_onPath (L : Path G) (sub : range L.v ⊆ S) (edges : range L.e ⊆ A)
    (j : Fin (L.len+1)) : G.reaches S A (L.v 0) (L.v j) := by
  induction j using Fin.induction with
  | zero => exact ⟨sub (mem_range_self _),sub (mem_range_self _),.refl⟩
  | succ j ih =>
    have hv := sub (mem_range_self (f := L.v) j.succ)
    exact ⟨ih.1,hv,ih.2.2.tail ⟨ih.2.1,hv,_,edges (mem_range_self _),L.step j⟩⟩

theorem flatDividingSubwalls_aux_passage.all {L : Path G} (p : flatDividingSubwalls_aux_passage S A X Y L) :
    range L.v ⊆ S ∪ X ∪ Y := by
  intro v hv
  by_cases h : v ∈ ({L.v 0,L.v (Fin.last _)} : Set U)
  · rcases h with eq|eq
    · exact .inl (.inr (eq.symm ▸ p.start))
    exact .inr ((mem_singleton_iff.mp eq).symm ▸ p.finish)
  exact .inl (.inl (p.inner ⟨hv,h⟩))

theorem flatDividingSubwalls_aux_passage.joinable {L : Path G} (p : flatDividingSubwalls_aux_passage S A X Y L) :
    flatDividingSubwalls_aux_joinable G S A X Y :=
  ⟨_,p.start,_,p.finish,flatDividingSubwalls_aux_onPath L p.all p.edges _⟩

private theorem flatDividingSubwalls_aux_joinable.iff {u m : ℕ} {Γ : Graph (Fin u) (Fin m)}
    {S X Y : Set (Fin u)} {A : Set (Fin m)} :
    flatDividingSubwalls_aux_joinable Γ S A X Y ↔ (flatDividingSubwalls_aux_reached Γ (S ∪ X ∪ Y) A X ∩ Y).Nonempty := by
  constructor
  · rintro ⟨x,hx,y,hy,h⟩
    exact ⟨y,⟨x,hx,h⟩,hy⟩
  rintro ⟨y,⟨x,hx,h⟩,hy⟩
  exact ⟨x,hx,y,hy,h⟩

end

section

open Set

variable {c d : ℕ} {P : flatDividingSubwalls_aux_inp r → flatDividingSubwalls_aux_mem → Prop}
  {A : ∀ i : flatDividingSubwalls_aux_inp r, Set (Fin i.m)}
  {X S Y : ∀ i : flatDividingSubwalls_aux_inp r, Set (Fin i.u)}
  {L : ∀ i : flatDividingSubwalls_aux_inp r, Path i.G}

def flatDividingSubwalls_aux_indexed (P : flatDividingSubwalls_aux_inp r → flatDividingSubwalls_aux_mem → Prop) (L : ∀ i : flatDividingSubwalls_aux_inp r, Path i.G) :=
  flatDividingSubwalls_aux_key (flatDividingSubwalls_aux_rowAt P .vertices) (fun z ↦ flatDividingSubwalls_aux_pathRank (L z.1) z.2)

theorem flatDividingSubwalls_aux_indexed.pull {Q : flatDividingSubwalls_aux_inp r → flatDividingSubwalls_aux_mem → Prop} (p : flatDividingSubwalls_aux_indexed P L)
    (keep : ∀ i w, Q i w → P i w) : flatDividingSubwalls_aux_indexed Q L :=
  flatDividingSubwalls_aux_key.pull p id (fun _ _ h ↦ ⟨keep _ _ h.1,h.2⟩)

theorem flatDividingSubwalls_aux_indexed.mask (p : flatDividingSubwalls_aux_indexed P L) :
    flatDividingSubwalls_aux_maskKey P .vertices (fun i ↦ range (L i).v) :=
  ((flatDividingSubwalls_aux_key.const 0).lt p).congr fun z ↦ (flatDividingSubwalls_aux_pathRank.ranked (L z.1)).mem _

theorem flatDividingSubwalls_aux_archive.joinable (a : flatDividingSubwalls_aux_archive c d P)
    (edges : flatDividingSubwalls_aux_maskKey P .edges A) (allow : flatDividingSubwalls_aux_maskKey P .vertices S)
    (seed : flatDividingSubwalls_aux_maskKey P .vertices X) (dest : flatDividingSubwalls_aux_maskKey P .vertices Y) :
    flatDividingSubwalls_aux_trial r P (fun i ↦ flatDividingSubwalls_aux_joinable i.G (S i) (A i) (X i) (Y i)) := by
  let V (i : flatDividingSubwalls_aux_inp r) := S i ∪ X i ∪ Y i
  have space : flatDividingSubwalls_aux_maskKey P .vertices V := (flatDividingSubwalls_aux_pred.or allow seed).or dest
  obtain ⟨Q,up,b,pre⟩ := a.grow (c+3)
  obtain ⟨T,run,g,old,mask⟩ := b.reach (by omega) (edges.restrict pre)
    (space.restrict pre) (seed.restrict pre) (fun _ _ h ↦ .inl (.inr h))
  have keep : ∀ i w, T i w → P i w := fun _ _ h ↦ pre _ _ (old _ _ h)
  have test := flatDividingSubwalls_aux_trial.someRow g.stable (flatDividingSubwalls_aux_pred.and mask (dest.restrict keep))
  apply (test.prepend (up.schedule.seq run) keep).congr
  intro i
  exact (flatDividingSubwalls_aux_joinable.iff (Γ := i.G) (S := S i) (A := A i) (X := X i) (Y := Y i)).symm

theorem flatDividingSubwalls_aux_archive.passage (a : flatDividingSubwalls_aux_archive c d P)
    (edges : flatDividingSubwalls_aux_maskKey P .edges A) (allow : flatDividingSubwalls_aux_maskKey P .vertices S)
    (seed : flatDividingSubwalls_aux_maskKey P .vertices X) (dest : flatDividingSubwalls_aux_maskKey P .vertices Y)
    (yes : ∀ i w, P i w → flatDividingSubwalls_aux_joinable i.G (S i) (A i) (X i) (Y i)) :
    ∃ e f Q, ∃ L : ∀ i : flatDividingSubwalls_aux_inp r, Path i.G,
      flatDividingSubwalls_aux_schedule r P Q ∧ flatDividingSubwalls_aux_archive e f Q ∧ (∀ i w, Q i w → P i w) ∧
      flatDividingSubwalls_aux_indexed Q L ∧ ∀ i w, Q i w → flatDividingSubwalls_aux_passage (S i) (A i) (X i) (Y i) (L i) := by
  let V (i : flatDividingSubwalls_aux_inp r) := S i ∪ X i ∪ Y i
  have space : flatDividingSubwalls_aux_maskKey P .vertices V := (flatDividingSubwalls_aux_pred.or allow seed).or dest
  obtain ⟨Q,M,run,b,pre,read,one⟩ := a.route edges space seed dest
    (fun _ _ h ↦ .inl (.inr h)) (fun _ _ h ↦ flatDividingSubwalls_aux_joinable.iff.mp (yes _ _ h))
  let W (i : flatDividingSubwalls_aux_inp r) := range (M i).v
  have mask : flatDividingSubwalls_aux_maskKey Q .vertices W := flatDividingSubwalls_aux_indexed.mask (L := M) read
  have root : flatDividingSubwalls_aux_maskKey Q .vertices (fun i ↦ Y i ∩ W i) :=
    flatDividingSubwalls_aux_pred.and (dest.restrict pre) mask
  have back (i w) (q : Q i w) :
      (flatDividingSubwalls_aux_reached i.G (W i) (A i) (Y i ∩ W i) ∩ X i).Nonempty := by
    obtain ⟨s,t,_,es,_⟩ := one i w q
    exact ⟨_,⟨_,⟨s,mem_range_self _⟩,flatDividingSubwalls_aux_onPath (M i) Subset.rfl es _⟩,t⟩
  obtain ⟨T,L,step,g,keep,key,two⟩ := b.route (edges.restrict pre) mask root
    (seed.restrict pre) (fun _ ↦ inter_subset_right) back
  refine ⟨_,_,T,L,run.seq step,g,fun _ _ p ↦ pre _ _ (keep _ _ p),key,?_⟩
  intro i w q
  obtain ⟨_,_,verts,_,last⟩ := one i w (keep _ _ q)
  obtain ⟨s,t,sub,es,first⟩ := two i w q
  refine ⟨s,t.1,?_,es⟩
  rintro v ⟨hv,h⟩
  have hv' := sub hv
  rcases verts hv' with (mem|hx)|hy
  · exact mem
  · exact (h (.inl ((last v hv' hx).trans (last _ (sub (mem_range_self _)) s).symm))).elim
  exact (h (.inr (first v hv ⟨hy,hv'⟩))).elim

end

section

open Set

variable {A : Set E} {D X Y S T : Set U} {L R : Path G}

theorem flatDividingSubwalls_aux_joinable.symm (p : flatDividingSubwalls_aux_joinable G S A X Y) :
    flatDividingSubwalls_aux_joinable G S A Y X := by
  obtain ⟨x,hx,y,hy,h⟩ := p
  exact ⟨y,hy,x,hx,flatDividingSubwalls_aux_widen (by rw [union_right_comm]) (deepDiskOrApexGrid_aux_rev h)⟩

-- Graph Minors XIII (9.2), (1)–(4). Take a maximal family of
-- disjoint paths between distinct inside sets. For an unused inside
-- set, an escape either reaches the outside or first hits the family.
theorem flatDividingSubwalls_aux_joinable.stop (p : flatDividingSubwalls_aux_joinable G S A X Y) (D : Set U) :
    flatDividingSubwalls_aux_joinable G (S \ D) A (D ∪ X) Y := by
  obtain ⟨x,hx,y,hy,h⟩ := p
  refine ⟨x,.inr hx,y,hy,flatDividingSubwalls_aux_widen ?_ h⟩
  rintro z ((hz|hz)|hz)
  · by_cases hd : z ∈ D
    · exact .inl (.inr (.inl hd))
    exact .inl (.inl ⟨hz,hd⟩)
  · exact .inl (.inr (.inr hz))
  exact .inr hz

theorem flatDividingSubwalls_aux_passage.backwards (p : flatDividingSubwalls_aux_passage S A T X L)
    (j : Fin (L.len+1)) (mem : L.v j ∈ S ∪ X) :
    G.reaches (S ∪ X) A (L.v (Fin.last _)) (L.v j) := by
  induction j using Fin.reverseInduction with
  | last => exact ⟨mem,mem,.refl⟩
  | cast j ih =>
    have next : L.v j.succ ∈ S ∪ X := by
      by_cases eq : L.v j.succ = L.v (Fin.last _)
      · exact .inr (eq.symm ▸ p.finish)
      refine .inl (p.inner ⟨mem_range_self _,?_⟩)
      rintro (h|h)
      · have := L.v.injective h
        exact Fin.succ_ne_zero _ this
      exact eq h
    have old := ih next
    exact ⟨old.1,mem,old.2.2.tail ⟨next,mem,_,p.edges (mem_range_self _),(L.step j).symm⟩⟩

private theorem flatDividingSubwalls_aux_passage.meeting {T' : Set U} (p : flatDividingSubwalls_aux_passage S A T X L)
    (q : flatDividingSubwalls_aux_passage S A T' Y R) {v : U} (h : v ∈ range L.v) (k : v ∈ range R.v)
    (mem : v ∈ S ∪ X ∪ Y) : flatDividingSubwalls_aux_joinable G S A X Y := by
  have reach {B C : Set U} {W : Path G} (u : flatDividingSubwalls_aux_passage S A C B W)
      (inc : B ⊆ S ∪ X ∪ Y) (hit : v ∈ range W.v) :
      G.reaches (S ∪ X ∪ Y) A (W.v (Fin.last _)) v := by
    have sub : S ∪ B ⊆ S ∪ X ∪ Y :=
      union_subset (fun _ hv ↦ .inl (.inl hv)) inc
    obtain ⟨j,hj⟩ := hit
    cases j using Fin.cases with
    | zero =>
      subst v
      exact deepDiskOrApexGrid_aux_rev (flatDividingSubwalls_aux_onPath W (by
        intro z hz
        by_cases eq : z = W.v 0
        · exact eq.symm ▸ mem
        by_cases last : z = W.v (Fin.last _)
        · exact inc (last.symm ▸ u.finish)
        exact sub (.inl (u.inner ⟨hz,fun b ↦ b.elim eq last⟩))) u.edges _)
    | succ j =>
      subst v
      refine flatDividingSubwalls_aux_widen sub (u.backwards _ ?_)
      by_cases eq : W.v j.succ = W.v (Fin.last _)
      · exact .inr (eq.symm ▸ u.finish)
      exact .inl (u.inner ⟨mem_range_self _,fun b ↦
        b.elim (fun h ↦ Fin.succ_ne_zero _ (W.v.injective h)) eq⟩)
  exact ⟨_,p.finish,_,q.finish,deepDiskOrApexGrid_aux_then
    (reach p (fun _ hx ↦ .inl (.inr hx)) h)
    (deepDiskOrApexGrid_aux_rev (reach q subset_union_right k))⟩

-- If two arms meet away from their initial vertices, joining the
-- two suffixes contradicts maximality of the family.
private theorem flatDividingSubwalls_aux_passage.onlyStart {T' : Set U} (p : flatDividingSubwalls_aux_passage S A T X L)
    (q : flatDividingSubwalls_aux_passage S A T' Y R) (maximal : ¬ flatDividingSubwalls_aux_joinable G S A X Y)
    {v : U} (h : v ∈ range L.v) (k : v ∈ range R.v) : v = L.v 0 := by
  by_contra ne
  apply maximal
  refine p.meeting q h k (.inl ?_)
  by_cases eq : v = L.v (Fin.last _)
  · exact .inr (eq.symm ▸ p.finish)
  exact .inl (p.inner ⟨h,fun b ↦ b.elim ne eq⟩)

end

section

open Set

variable {c d : ℕ} {P : flatDividingSubwalls_aux_inp r → flatDividingSubwalls_aux_mem → Prop}
  {A : ∀ i : flatDividingSubwalls_aux_inp r, Set (Fin i.m)}
  {S : ∀ i : flatDividingSubwalls_aux_inp r, Set (Fin i.u)}

-- Each iteration appends the new rank column without changing any
-- previous one. The index set is fixed before the instance is read.
theorem flatDividingSubwalls_aux_archive.passages {J : Type} (a : flatDividingSubwalls_aux_archive c d P)
    {X Y : J → ∀ i : flatDividingSubwalls_aux_inp r, Set (Fin i.u)}
    (edges : flatDividingSubwalls_aux_maskKey P .edges A) (allow : flatDividingSubwalls_aux_maskKey P .vertices S)
    (seed : ∀ j, flatDividingSubwalls_aux_maskKey P .vertices (X j)) (dest : ∀ j, flatDividingSubwalls_aux_maskKey P .vertices (Y j))
    (yes : ∀ j i w, P i w → flatDividingSubwalls_aux_joinable i.G (S i) (A i) (X j i) (Y j i)) (K : Finset J) :
    ∃ e f Q, flatDividingSubwalls_aux_schedule r P Q ∧ flatDividingSubwalls_aux_archive e f Q ∧ (∀ i w, Q i w → P i w) ∧
      ∀ j ∈ K, ∃ L : ∀ i : flatDividingSubwalls_aux_inp r, Path i.G, flatDividingSubwalls_aux_indexed Q L ∧
        ∀ i w, Q i w → flatDividingSubwalls_aux_passage (S i) (A i) (X j i) (Y j i) (L i) := by
  induction K using Finset.induction_on with
  | empty =>
    exact ⟨c,d,P,(flatDividingSubwalls_aux_pass.fixed flatDividingSubwalls_aux_fast.idle (fun _ _ h ↦ h)).schedule,
      a,fun _ _ h ↦ h,by simp⟩
  | @insert j K _ ih =>
    obtain ⟨b,e,Q,run,g,keep,paths⟩ := ih
    obtain ⟨u,v,R,L,step,t,old,key,path⟩ :=
      g.passage (edges.restrict keep) (allow.restrict keep) ((seed j).restrict keep)
        ((dest j).restrict keep) (fun _ _ q ↦ yes _ _ _ (keep _ _ q))
    refine ⟨u,v,R,run.seq step,t,fun _ _ q ↦ keep _ _ (old _ _ q),?_⟩
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl|h
    · exact ⟨L,key,path⟩
    obtain ⟨M,rank,p⟩ := paths k h
    exact ⟨M,rank.pull old,fun _ _ q ↦ p _ _ (old _ _ q)⟩

end

section

open Set

variable {I : Type} {m : ℕ}

-- The data at the free ends of the arms in Graph Minors XIII (9.2).
-- Their distances are measured in the original wall, including when
-- the ends belong to subdivisions of elementary links.
structure flatDividingSubwalls_aux_leaves (H : Wall G (r+1)) (m : ℕ) (B : I → Set U) : Prop where
  onWall : ∀ j, B j ⊆ H.vertices
  gap : Pairwise fun j k ↦ ∀ x ∈ B j, ∀ y ∈ B k, flatDividingSubwalls_aux_gap H m x y
  deep : ∀ j v, v ∈ B j → ∀ q, H.owns q v → m ≤ q.val.1 ∧ q.val.1+m ≤ 2*(r+1) ∧
    m ≤ q.val.2 ∧ q.val.2+m ≤ r+1

structure flatDividingSubwalls_aux_bundle (H : Wall G (r+1)) (m : ℕ) (A : Set E) (L : I → Path G) : Prop where
  leaves : flatDividingSubwalls_aux_leaves H m (fun j ↦ {(L j).v (Fin.last _)})
  proper : ∀ j, (L j).v 0 ≠ (L j).v (Fin.last _)
  clear : ∀ j, Disjoint (L j).internal H.vertices
  edges : ∀ j, range (L j).e ⊆ A \ H.steps
  only : Pairwise fun j k ↦ ∀ v ∈ range (L j).v, v ∈ range (L k).v → v = (L j).v 0

theorem flatDividingSubwalls_aux_leaves.bundle {H : Wall G (r+1)} {B T : I → Set U} {A : Set E}
    {D : Set U} {L : I → Path G} (b : flatDividingSubwalls_aux_leaves H m B)
    (apart : ∀ j, Disjoint (T j) (B j))
    (paths : ∀ j, flatDividingSubwalls_aux_passage (H.verticesᶜ \ D) (A \ H.steps) (T j) (B j) (L j))
    (stop : Pairwise fun j k ↦ ¬ flatDividingSubwalls_aux_joinable G (H.verticesᶜ \ D) (A \ H.steps) (B j) (B k)) :
    flatDividingSubwalls_aux_bundle H m A L := by
  have sub (j : I) : {(L j).v (Fin.last _)} ⊆ B j := singleton_subset_iff.mpr (paths j).finish
  refine ⟨⟨fun j ↦ (sub j).trans (b.onWall j),?_,?_⟩,?_,?_,fun j ↦ (paths j).edges,?_⟩
  · exact fun _ _ ne _ x _ y ↦ b.gap ne _ (sub _ x) _ (sub _ y)
  · exact fun j v h ↦ b.deep j v (sub j h)
  · exact fun j eq ↦ Set.disjoint_left.mp (apart j) (paths j).start (eq.symm ▸ (paths j).finish)
  · exact fun j ↦ Set.disjoint_left.mpr fun _ h ↦ ((paths j).inner h).1
  exact fun j k ne _ h h' ↦ (paths j).onlyStart (paths k) (stop ne) h h'

end

section

open Set

variable {I : Type} {m l c d p t : ℕ} {P : flatDividingSubwalls_aux_inp r → flatDividingSubwalls_aux_mem → Prop}
  {A : ∀ i : flatDividingSubwalls_aux_inp r, Set (Fin i.m)}
  {L : I → ∀ i : flatDividingSubwalls_aux_inp r, Path i.G}

theorem flatDividingSubwalls_aux_indexed.first {M : ∀ i : flatDividingSubwalls_aux_inp r, Path i.G}
    (key : flatDividingSubwalls_aux_indexed P M) : flatDividingSubwalls_aux_maskKey P .vertices (fun i ↦ {(M i).v 0}) := by
  apply (flatDividingSubwalls_aux_key.eq key (flatDividingSubwalls_aux_key.const 1)).congr
  intro z
  have rank := flatDividingSubwalls_aux_pathRank.ranked (M z.1)
  change flatDividingSubwalls_aux_pathRank (M z.1) z.2 = 1 ↔ z.2 = (M z.1).v 0
  have one : flatDividingSubwalls_aux_pathRank (M z.1) ((M z.1).v 0) = 1 := rank.1 0
  exact ⟨fun h ↦ (rank.unique (one.symm ▸ Nat.zero_lt_one) (one.trans h.symm)).symm,
    fun h ↦ (congrArg (flatDividingSubwalls_aux_pathRank (M z.1)) h).trans one⟩

def flatDividingSubwalls_aux_hub (L : I → ∀ i : flatDividingSubwalls_aux_inp r, Path i.G)
    (j : Fin l ↪ I) (i : flatDividingSubwalls_aux_inp r) := ∃ v, ∀ k, v = (L (j k) i).v 0

private def flatDividingSubwalls_aux_bundle.save (key : ∀ j, flatDividingSubwalls_aux_indexed P (L j))
    (arms : ∀ i w, P i w → flatDividingSubwalls_aux_bundle i.H m (A i) (fun j ↦ L j i))
    (j : Fin l ↪ I) (pos : 0 < l) :
    flatDividingSubwalls_aux_saved l m (fun i w ↦ P i w ∧ flatDividingSubwalls_aux_hub L j i) A where
  center i := {(L (j ⟨0,pos⟩) i).v 0}
  rank k i := flatDividingSubwalls_aux_pathRank (L (j k) i)
  read := (key _).first.restrict (fun _ _ q ↦ q.1)
  arms k := (key (j k)).pull (fun _ _ q ↦ q.1)
  spec := by
    rintro i w ⟨q,v,eq⟩
    have b := arms i w q
    let T (k) := L (j k) i
    let u (k) := (T k).v (Fin.last _)
    refine ⟨v,u,T,by rw [eq ⟨0,pos⟩],?_,?_,?_,fun k ↦ flatDividingSubwalls_aux_pathRank.ranked _,?_⟩
    · intro k
      exact ⟨b.leaves.onWall _ (mem_singleton _),fun h ↦ b.proper (j k) ((eq k).symm.trans h),
        ⟨(eq k).symm,rfl⟩,b.clear _,b.edges _⟩
    · exact fun _ _ ne ↦ b.leaves.gap (j.injective.ne ne) _ (mem_singleton _) _ (mem_singleton _)
    · intro a d ne
      exact Set.disjoint_left.mpr fun x h k ↦ h.2
        ((b.only (j.injective.ne ne) x h.1 k.1).trans (eq a).symm)
    exact fun k ↦ b.leaves.deep (j k) _ (mem_singleton _)

-- Test all choices of incident arms in (9.2)(3) by intersecting
-- the rank-one masks. On failure each starting vertex occurs < l times.
theorem flatDividingSubwalls_aux_archive.hubs [Finite I] (a : flatDividingSubwalls_aux_archive c d P)
    (key : ∀ j, flatDividingSubwalls_aux_indexed P (L j))
    (arms : ∀ i w, P i w → flatDividingSubwalls_aux_bundle i.H m (A i) (fun j ↦ L j i))
    (pos : 0 < l)
    (found : ∀ {Q}, flatDividingSubwalls_aux_archive c d Q → (∀ i w, Q i w → P i w) →
      flatDividingSubwalls_aux_saved l m Q A → flatDividingSubwalls_aux_schedule r Q (flatDividingSubwalls_aux_accepted p t h))
    (miss : ∀ {Q}, flatDividingSubwalls_aux_archive c d Q → (∀ i w, Q i w → P i w) →
      (∀ i w, Q i w → ∀ j : Fin l ↪ I, ¬ flatDividingSubwalls_aux_hub L j i) →
      flatDividingSubwalls_aux_schedule r Q (flatDividingSubwalls_aux_accepted p t h)) :
    flatDividingSubwalls_aux_schedule r P (flatDividingSubwalls_aux_accepted p t h) := by
  have test (j : Fin l ↪ I) : flatDividingSubwalls_aux_trial r P (flatDividingSubwalls_aux_hub L j) :=
    flatDividingSubwalls_aux_trial.someRow a.stable (flatDividingSubwalls_aux_pred.finite (P := flatDividingSubwalls_aux_rowAt P .vertices)
      (fun k z ↦ z.2 = (L (j k) z.1).v 0) (fun k ↦ (key (j k)).first))
  apply flatDividingSubwalls_aux_schedule.select a.stable.scratch (flatDividingSubwalls_aux_hub L) test
  · intro j
    exact found (a.condition _) (fun _ _ q ↦ q.1) (flatDividingSubwalls_aux_bundle.save key arms j pos)
  exact miss (a.condition _) (fun _ _ q ↦ q.1) (fun _ _ q ↦ q.2)

end

section

open Set

variable {I : Type} {m k : ℕ} {H : Wall G (r+1)} {A : Set E} {B : I → Set U}

private theorem flatDividingSubwalls_aux_leaves.disjoint (b : flatDividingSubwalls_aux_leaves H m B) :
    Pairwise fun j k ↦ Disjoint (B j) (B k) := by
  intro j k ne
  refine Set.disjoint_left.mpr fun v h g ↦ ?_
  obtain ⟨q,owner⟩ : ∃ q, H.owns q v := by
    rcases b.onWall _ h with ⟨q,rfl⟩|path
    · exact ⟨_,.inl rfl⟩
    obtain ⟨e,mem⟩ := mem_iUnion.mp path
    exact ⟨_,.inr ⟨e,rfl,mem⟩⟩
  have bad := b.gap ne _ h _ g _ _ owner owner
  simp [wallDist,Nat.dist] at bad

def flatDividingSubwalls_aux_occupied (L : Fin k → Path G) := ⋃ j, range (L j).v

structure flatDividingSubwalls_aux_matching (H : Wall G (r+1)) (A : Set E) (B : I → Set U)
    (e : Fin k × Bool ↪ I) (L : Fin k → Path G) : Prop where
  path : ∀ j, flatDividingSubwalls_aux_passage H.verticesᶜ (A \ H.steps) (B (e (j,false))) (B (e (j,true))) (L j)
  dis : Pairwise fun j l ↦ Disjoint (range (L j).v) (range (L l).v)

theorem flatDividingSubwalls_aux_matching.unused {e : Fin k × Bool ↪ I} {L : Fin k → Path G}
    (a : flatDividingSubwalls_aux_matching H A B e L) (b : flatDividingSubwalls_aux_leaves H m B) {j} (free : j ∉ range e) :
    Disjoint (flatDividingSubwalls_aux_occupied L) (B j) := by
  refine Set.disjoint_left.mpr fun v h hv ↦ ?_
  obtain ⟨k,hk⟩ := mem_iUnion.mp h
  rcases (a.path k).all hk with (off|left)|right
  · exact off (b.onWall _ hv)
  · exact Set.disjoint_left.mp (b.disjoint (fun eq ↦ free ⟨(k,false),eq⟩)) left hv
  exact Set.disjoint_left.mp (b.disjoint (fun eq ↦ free ⟨(k,true),eq⟩)) right hv

abbrev flatDividingSubwalls_aux_nextPair (e : Fin k × Bool ↪ I) :=
  {u : Bool ↪ I // ∀ y, u y ∉ range e}

def flatDividingSubwalls_aux_addPair {e : Fin k × Bool ↪ I} (u : flatDividingSubwalls_aux_nextPair e) :
    Fin (k+1) × Bool ↪ I where
  toFun z := Fin.cases (u.val z.2) (fun j ↦ e (j,z.2)) z.1
  inj' := by
    rintro ⟨i,b⟩ ⟨j,c⟩
    cases i using Fin.cases <;> cases j using Fin.cases <;>
      simp only [Fin.cases_zero,Fin.cases_succ]
    · exact fun eq ↦ Prod.ext rfl (u.val.injective eq)
    · exact fun eq ↦ (u.property b ⟨_,eq.symm⟩).elim
    · exact fun eq ↦ (u.property c ⟨_,eq⟩).elim
    intro eq
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (e.injective eq)
    rfl

theorem flatDividingSubwalls_aux_matching.add {e : Fin k × Bool ↪ I} {L : Fin k → Path G}
    (a : flatDividingSubwalls_aux_matching H A B e L) (b : flatDividingSubwalls_aux_leaves H m B) (u : flatDividingSubwalls_aux_nextPair e)
    {T : Path G} (p : flatDividingSubwalls_aux_passage (H.verticesᶜ \ flatDividingSubwalls_aux_occupied L) (A \ H.steps)
      (B (u.val false)) (B (u.val true)) T) :
    flatDividingSubwalls_aux_matching H A B (flatDividingSubwalls_aux_addPair u) (Fin.cases T L) := by
  have dis (j) : Disjoint (range (L j).v) (range T.v) := by
    refine Set.disjoint_left.mpr fun v hv h ↦ ?_
    have old : v ∈ flatDividingSubwalls_aux_occupied L := mem_iUnion.mpr ⟨j,hv⟩
    rcases p.all h with (no|left)|right
    · exact no.2 old
    · exact Set.disjoint_left.mp (a.unused b (u.property _)) old left
    exact Set.disjoint_left.mp (a.unused b (u.property _)) old right
  constructor
  · intro i
    cases i using Fin.cases with
    | zero => exact ⟨p.start,p.finish,fun _ h ↦ (p.inner h).1,p.edges⟩
    | succ j =>
      simp only [flatDividingSubwalls_aux_addPair,Embedding.coeFn_mk,Fin.cases_succ]
      exact a.path j
  intro i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp only [Fin.cases_zero,Fin.cases_succ]
  · exact fun ne ↦ (ne rfl).elim
  · exact fun _ ↦ (dis _).symm
  · exact fun _ ↦ dis _
  exact fun ne ↦ a.dis (fun eq ↦ ne (congrArg Fin.succ eq))

end
end GroupOptimization.DeltaModularIP.Disk
end
