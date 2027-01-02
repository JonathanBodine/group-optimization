import GroupOptimization.DeltaModularIP.Shared.Switch.TestBasis

/-! # Connected cells in a rectangular array -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Tracks

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open BoxGrid Subdivision Switch

variable {E V W R J I : Type} {a z : E → V} {X Y : V → ℕ}
    {m n p k h d s t : ℕ} {f : ℕ → ℕ → ℕ} {u v : R → ℕ}

def cell (X Y : V → ℕ) (i j : ℕ) := {v | X v = i ∧ Y v = j}

structure Mesh (a z : E → V) (m n : ℕ) (X Y : V → ℕ) : Prop where
  bound : ∀ v, X v ≤ m ∧ Y v ≤ n
  full : ∀ i ≤ m, ∀ j ≤ n, (cell X Y i j).Nonempty
  tied : ∀ i ≤ m, ∀ j ≤ n, Tied a z (cell X Y i j)
  across : ∀ i < m, ∀ j ≤ n, Bridge a z (cell X Y i j) (cell X Y (i+1) j)
  along : ∀ i ≤ m, ∀ j < n, Bridge a z (cell X Y i j) (cell X Y i (j+1))

/-- A selection of a nonempty interval for each output position in each row.
At a fixed position, intervals in consecutive rows have a common column. -/
structure Bands (m n p : ℕ) (f : ℕ → ℕ → ℕ) : Prop where
  mono : ∀ x ≤ m, ∀ x' ≤ m, ∀ y ≤ n, x ≤ x' → f x y ≤ f x' y
  bound : ∀ x ≤ m, ∀ y ≤ n, f x y ≤ p
  full : ∀ i ≤ p, ∀ y ≤ n, ∃ x ≤ m, f x y = i
  join : ∀ i ≤ p, ∀ y < n, ∃ x ≤ m, f x y = i ∧ f x (y+1) = i

def bridgeTo [Fintype J] (i j : ℕ) : Option J :=
  if h : j ≠ 0 ∧ i%2 = 1 ∧ i/2 < Fintype.card J then
    some ((Fintype.equivFin J).symm ⟨i/2,h.2.2⟩)
  else none

def lane [Fintype J] (j : J) := 2 * ((Fintype.equivFin J) j).val + 1

end GroupOptimization.DeltaModularIP.Shared.Tracks

end

/-! # Transposition and interval coarsening of rectangular meshes -/

namespace GroupOptimization.DeltaModularIP.Shared.Tracks

open BoxGrid Relations

theorem reverse :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Subdivision Switch in
    ∀ {V E : Type} (a z : E → V) (m n : ℕ) (X Y : V → ℕ),
      Mesh a z m n X Y → Mesh a z n m Y X := by
  intro V E a z m n X Y mesh
  have swap (i j : ℕ) : cell Y X i j = cell X Y j i := by
    ext v
    exact and_comm
  refine ⟨fun v ↦ (mesh.bound v).symm,?_,?_,?_,?_⟩
  · intro i hi j hj
    rw [swap]
    exact mesh.full j hj i hi
  · intro i hi j hj
    rw [swap]
    exact mesh.tied j hj i hi
  · intro i hi j hj
    rw [swap,swap]
    exact mesh.along j hj i hi
  · intro i hi j hj
    rw [swap,swap]
    exact mesh.across j hj i hi

variable {E V : Type} {a z : E → V} {X Y : V → ℕ}
    {m n p i j x y : ℕ} {f : ℕ → ℕ → ℕ}

private theorem part (eq : f x j = i) :
    cell X Y x j ⊆ cell (fun v ↦ f (X v) (Y v)) Y i j := by
  rintro v ⟨hx,hj⟩
  exact ⟨by simpa only [hx,hj] using eq,hj⟩

private theorem enlarge {A B S T : Set V} (edge : Bridge a z A B) (left : A ⊆ S)
    (right : B ⊆ T) : Bridge a z S T := by
  obtain ⟨e,⟨h,k⟩ | ⟨h,k⟩⟩ := edge
  · exact ⟨e,.inl ⟨left h,right k⟩⟩
  · exact ⟨e,.inr ⟨right h,left k⟩⟩

/-- A transition between successive bands occurs on a single horizontal edge. -/
private theorem transition (b : Bands m n p f) (hi : i < p) (hj : j ≤ n) :
    ∃ x < m, f x j = i ∧ f (x+1) j = i+1 := by
  obtain ⟨x,hx,left⟩ := b.full i hi.le j hj
  obtain ⟨y,hy,right⟩ := b.full (i+1) hi j hj
  have le : x ≤ y := by
    by_contra! lt
    have := b.mono y hy x hx j hj lt.le
    omega
  induction y, le using Nat.le_induction with
  | base => omega
  | succ y le ih =>
    have lo := b.mono x hx y (by omega) j hj le
    have up := b.mono y (by omega) (y+1) hy j hj (Nat.le_succ _)
    by_cases eq : f y j = i
    · exact ⟨y,hy,eq,right⟩
    exact ih (by omega) (by omega)

/-- A potential constant along internal edges propagates from the first old
cell through every old cell belonging to the same band. -/
private theorem along_band (mesh : Mesh a z m n X Y) (b : Bands m n p f) (hj : j ≤ n)
    (w : Bits V) (constant : ∀ e, a e ∈ cell (fun v ↦ f (X v) (Y v)) Y i j →
      z e ∈ cell (fun v ↦ f (X v) (Y v)) Y i j → w (a e) = w (z e))
    (hx : x ≤ m) (first : f x j = i) (u : V) (hu : u ∈ cell X Y x j)
    (le : x ≤ y) (hy : y ≤ m) (last : f y j = i) :
    ∀ v ∈ cell X Y y j, w u = w v := by
  have tied (r : ℕ) (hr : r ≤ m) (eq : f r j = i) :=
    mesh.tied r hr j hj w (fun e ha hz ↦ constant e (part eq ha) (part eq hz))
  induction y, le using Nat.le_induction with
  | base => exact tied x hx first u hu
  | succ y le ih =>
    have eq : f y j = i := by
      have lo := b.mono x hx y (by omega) j hj le
      have up := b.mono y (by omega) (y+1) hy j hj (Nat.le_succ _)
      omega
    intro v hv
    obtain ⟨e,⟨ha,hz⟩ | ⟨ha,hz⟩⟩ := mesh.across y hy j hj
    · exact (ih (by omega) eq _ ha).trans ((constant e (part eq ha) (part last hz)).trans
        (tied _ hy last _ hz v hv))
    · exact (ih (by omega) eq _ hz).trans ((constant e (part last ha) (part eq hz)).symm.trans
        (tied _ hy last _ ha v hv))

theorem coarsen :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Subdivision Switch in
    ∀ {V E : Type} (a z : E → V) (m n p : ℕ) (X Y : V → ℕ) (f : ℕ → ℕ → ℕ),
      Mesh a z m n X Y → Bands m n p f →
        Mesh a z p n (fun v ↦ f (X v) (Y v)) Y := by
  intro V E a z m n p X Y f mesh b
  refine ⟨fun v ↦ ⟨b.bound _ (mesh.bound v).1 _ (mesh.bound v).2,(mesh.bound v).2⟩,
    ?_,?_,?_,?_⟩
  · intro i hi j hj
    obtain ⟨x,hx,eq⟩ := b.full i hi j hj
    exact (mesh.full x hx j hj).mono (part eq)
  · intro i _ j hj w constant u hu v hv
    have hu' : f (X u) j = i := hu.2 ▸ hu.1
    have hv' : f (X v) j = i := hv.2 ▸ hv.1
    rcases le_total (X u) (X v) with le | le
    · exact along_band mesh b hj w constant (mesh.bound u).1 hu' u ⟨rfl,hu.2⟩ le
        (mesh.bound v).1 hv' v ⟨rfl,hv.2⟩
    · exact (along_band mesh b hj w constant (mesh.bound v).1 hv' v ⟨rfl,hv.2⟩ le
        (mesh.bound u).1 hu' u ⟨rfl,hu.2⟩).symm
  · intro i hi j hj
    obtain ⟨x,hx,left,right⟩ := transition b hi hj
    exact enlarge (mesh.across x hx j hj) (part left) (part right)
  · intro i hi j hj
    obtain ⟨x,hx,left,right⟩ := b.join i hi j hj
    exact enlarge (mesh.along x hx j hj) (part left) (part right)

end GroupOptimization.DeltaModularIP.Shared.Tracks

/-! # Directing the ordered lanes to prescribed pairs -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Tracks

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open BoxGrid Subdivision Switch

variable {E V W R J I : Type} {a z : E → V} {X Y : V → ℕ}
    {m n p k h d s t : ℕ} {f : ℕ → ℕ → ℕ} {u v : R → ℕ}

def Gap (x y d : ℕ) := x+d ≤ y ∨ y+d ≤ x

def Spaced (v : R → ℕ) (k : ℕ) :=
  ∀ i j, i ≠ j → Gap (v i) (v j) k

end GroupOptimization.DeltaModularIP.Shared.Tracks

end

/-! # Steering consecutive lanes while preserving overlap between rows -/

namespace GroupOptimization.DeltaModularIP.Shared.Tracks

open scoped Classical

private def shift (p d t x : ℕ) := min (min p x) (max t (x - d))

private theorem common {m p d t t' l : ℕ} (fit : d + p ≤ m) (hl : l ≤ p)
    (a : t ≤ t' + 1) (b : t' ≤ t + 1) :
    ∃ x ≤ m, shift p d t x = l ∧ shift p d t' x = l := by
  unfold shift
  by_cases small : l ≤ t ∧ l ≤ t'
  · exact ⟨l,by omega,by omega,by omega⟩
  exact ⟨l+d,by omega,by omega,by omega⟩

theorem steer :
    open Finset Matrix Module Binary Function Cap Saturation in
    open BoxGrid Subdivision Switch in
    ∀ {R : Type} [Fintype R] (m n p : ℕ) (u v w : R → ℕ),
      p ≤ m → (∀ i, p ≤ u i ∧ u i + p ≤ m ∧ v i ≤ n ∧ w i < p) →
      Spaced v (2*p + 2) →
      ∃ f, Bands m n p f ∧ ∀ i, f (u i) (v i) = w i ∧ f (u i + 1) (v i) = w i + 1 := by
  intro R _ m n p u v w fit targets spaced
  let dist (y : ℕ) (i : R) := y - v i + (v i - y)
  let f (x y : ℕ) := if h : ∃ i, dist y i ≤ p then
      shift p (u h.choose - w h.choose) (dist y h.choose) x
    else min p x
  have row (y : ℕ) (i : R) (hi : dist y i ≤ p) (x : ℕ) :
      f x y = shift p (u i - w i) (dist y i) x := by
    have h : ∃ j, dist y j ≤ p := ⟨i,hi⟩
    have eq : h.choose = i := by
      by_contra ne
      have gap := spaced _ _ ne
      have near := h.choose_spec
      unfold Gap at gap
      unfold dist at near hi
      omega
    unfold f
    rw [dite_eq_left h,eq]
  have reach (l : ℕ) (hl : l ≤ p) (y z : ℕ) (a : y ≤ z + 1) (b : z ≤ y + 1) :
      ∃ x ≤ m, f x y = l ∧ f x z = l := by
    by_cases hit : ∃ i, dist y i < p ∨ dist z i < p
    · obtain ⟨i,hi⟩ := hit
      have near : dist y i ≤ dist z i + 1 ∧ dist z i ≤ dist y i + 1 := by
        unfold dist
        omega
      have bound := (targets i).2.1
      obtain ⟨x,hx,h1,h2⟩ := common (d := u i - w i) (m := m) (by omega) hl near.1 near.2
      exact ⟨x,hx,(row y i (by omega) x).trans h1,(row z i (by omega) x).trans h2⟩
    have plain (r : ℕ) (far : ∀ i, p ≤ dist r i) : f l r = l := by
      unfold f
      split
      · rename_i h
        have := far h.choose
        unfold shift
        omega
      exact min_eq_right hl
    exact ⟨l,hl.trans fit,plain y (fun i ↦ le_of_not_gt fun h ↦ hit ⟨i,.inl h⟩),
      plain z (fun i ↦ le_of_not_gt fun h ↦ hit ⟨i,.inr h⟩)⟩
  refine ⟨f,⟨?_,?_,?_,?_⟩,?_⟩
  · intro x _ x' _ y _ le
    unfold f
    split
    · unfold shift
      omega
    omega
  · intro x _ y _
    unfold f
    split
    · unfold shift
      omega
    omega
  · intro l hl y _
    obtain ⟨x,hx,eq,_⟩ := reach l hl y y (by omega) (by omega)
    exact ⟨x,hx,eq⟩
  · intro l hl y _
    exact reach l hl y (y+1) (by omega) le_rfl
  intro i
  have zero : dist (v i) i = 0 := by simp [dist]
  have here := row (v i) i (by omega)
  rw [here,here,zero]
  have := targets i
  unfold shift
  omega

end GroupOptimization.DeltaModularIP.Shared.Tracks

/-! # Bounded integer offsets for rectangular partitions -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Tracks

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open BoxGrid Subdivision Switch

variable {E V W R J I : Type} {a z : E → V} {X Y : V → ℕ}
    {m n p k h d s t : ℕ} {f : ℕ → ℕ → ℕ} {u v : R → ℕ}

def close (d x y : ℕ) := x ≤ y + d ∧ y ≤ x + d

def within (d x y u v : ℕ) := close d x u ∧ close d y v

def slope (b : ℕ) (f : ℕ → ℕ → ℕ) :=
  (∀ x y, f x y ≤ b) ∧
  ∀ x y x' y', within 1 x y x' y' → close 1 (f x y) (f x' y')

def Spread (u v : R → ℕ) (b : ℕ) :=
  ∀ i j, within b (u i) (v i) (u j) (v j) → i = j

def band (p b : ℕ) (f : ℕ → ℕ → ℕ) (x y : ℕ) := min p ((x + f x y)/8 - b)

end GroupOptimization.DeltaModularIP.Shared.Tracks

end

/-! # Integer tents with independently adjustable peaks -/

namespace GroupOptimization.DeltaModularIP.Shared.Tracks

open Finset

/-- Truncate the distance from below at one when the peak is lowered. -/
private def radius (c : Bool) (x y u v : ℕ) : ℕ :=
  max (if c then 0 else 1) (max (max (x-u) (u-x)) (max (y-v) (v-y)))

private theorem radius_le {c : Bool} {x y u v d : ℕ} :
    radius c x y u v ≤ d ↔ (if c then 0 else 1) ≤ d ∧ within d x y u v := by
  unfold radius within close
  omega

private theorem radius_step (c : Bool) {x y x' y' : ℕ} (u v : ℕ)
    (near : within 1 x y x' y') :
    radius c x' y' u v ≤ radius c x y u v + 1 := by
  have h := radius_le.mp (le_refl (radius c x y u v))
  apply radius_le.mpr
  unfold within close at *
  omega

private theorem radius_off (c : Bool) {x y u v : ℕ} (ne : x ≠ u ∨ y ≠ v) :
    radius c x y u v = max (max (x-u) (u-x)) (max (y-v) (v-y)) := by
  unfold radius
  apply max_eq_right
  split <;> omega

theorem tents :
    open Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open BoxGrid Subdivision Switch in
    ∀ {R : Type} [Fintype R] (b : ℕ) (u v t : R → ℕ), Spread u v (b+2) →
      (∀ i, 0 < t i ∧ t i ≤ b) →
        ∃ f : (R → Bool) → ℕ → ℕ → ℕ, (∀ c, slope b (f c)) ∧
        (∀ c i, f c (u i) (v i) = if c i then t i else t i - 1) ∧
        (∀ c i x y, within 1 x y (u i) (v i) → (x ≠ u i ∨ y ≠ v i) →
          f c x y = t i - 1) ∧
        ∀ c c' x y, (∀ i, x = u i → y = v i → c i = c' i) → f c x y = f c' x y := by
  intro R _ b u v t spread ht
  let h (c : R → Bool) (x y : ℕ) (i : R) := t i - radius (c i) x y (u i) (v i)
  let f (c : R → Bool) (x y : ℕ) := univ.sup (h c x y)
  have step (c : R → Bool) (x y x' y' : ℕ) (near : within 1 x y x' y') :
      f c x y ≤ f c x' y' + 1 := by
    refine Finset.sup_le fun i _ ↦ le_trans ?_
      (Nat.add_le_add_right (Finset.le_sup (f := h c x' y') (mem_univ i)) 1)
    have := radius_step (c i) (u i) (v i) near
    unfold h
    omega
  have local_eq (c : R → Bool) (i : R) (x y : ℕ) (near : within 1 x y (u i) (v i)) :
      f c x y = h c x y i := by
    refine le_antisymm (Finset.sup_le fun j _ ↦ ?_) (Finset.le_sup (mem_univ i))
    by_cases pos : 0 < h c x y j
    · have dist : radius (c j) x y (u j) (v j) ≤ b :=
        (Nat.sub_pos_iff_lt.mp pos).le.trans (ht j).2
      have hit := (radius_le.mp dist).2
      have eq : i = j := by
        apply spread
        unfold within close at *
        omega
      exact eq ▸ le_rfl
    exact (Nat.le_of_not_gt pos).trans (Nat.zero_le _)
  refine ⟨f,?_,?_,?_,?_⟩
  · intro c
    refine ⟨fun x y ↦ Finset.sup_le fun i _ ↦ (Nat.sub_le _ _).trans (ht i).2,?_⟩
    intro x y x' y' near
    exact ⟨step c x y x' y' near,step c x' y' x y ⟨near.1.symm,near.2.symm⟩⟩
  · intro c i
    rw [local_eq c i _ _ (by unfold within close; omega)]
    cases eq : c i <;> simp [h,radius,eq]
  · intro c i x y near ne
    rw [local_eq c i x y near]
    have eq : radius (c i) x y (u i) (v i) = 1 := by
      rw [radius_off _ ne]
      unfold within close at near
      omega
    exact congrArg (t i - ·) eq
  · intro c c' x y same
    apply congrArg (fun g : R → ℕ ↦ univ.sup g)
    funext i
    unfold h
    by_cases center : x = u i ∧ y = v i
    · rw [same i center.1 center.2]
    push Not at center
    have ne : x ≠ u i ∨ y ≠ v i := or_iff_not_imp_left.mpr fun eq ↦ center (not_not.mp eq)
    rw [radius_off _ ne,radius_off _ ne]

end GroupOptimization.DeltaModularIP.Shared.Tracks

/-! # Contracting an arbitrary subdivision to a prescribed step on each path -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Tracks

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations BoxGrid Subdivision Switch

variable {E V W R J I : Type} {a z : E → V} {X Y : V → ℕ}
    {m n p k h d s t : ℕ} {f : ℕ → ℕ → ℕ} {u v : R → ℕ}

variable {D : E → ℕ} {c : (i : E) → Fin (D i + 1)}

def pull (a z : E → V) (D : E → ℕ) (c : (i : E) → Fin (D i + 1)) :
    Nodes V D → V :=
  Sum.elim id fun t ↦ if t.2.val < (c t.1).val then a t.1 else z t.1

def Collapse (a z : E → V) (l r : I → W) (p : V → W) :=
  Surjective p ∧ (∀ w, Tied a z (p ⁻¹' {w})) ∧
    ∀ i, Bridge a z (p ⁻¹' {l i}) (p ⁻¹' {r i})

end GroupOptimization.DeltaModularIP.Shared.Tracks

end

/-! # Collapsing a subdivided graph around one selected step per path -/

namespace GroupOptimization.DeltaModularIP.Shared.Tracks

open BoxGrid Subdivision Relations

variable {E V : Type} {a z : E → V} {D : E → ℕ} {c : (i : E) → Fin (D i + 1)}

private theorem pull_source (a z : E → V) (i : E) (j : Fin (D i + 1)) :
    pull a z D c (source a D ⟨i,j⟩) = if j ≤ c i then a i else z i := by
  cases j using Fin.cases with
  | zero => simp [source,pull]
  | succ j => simp [source,pull,Fin.le_def]

private theorem pull_target (a z : E → V) (i : E) (j : Fin (D i + 1)) :
    pull a z D c (target z D ⟨i,j⟩) = if j < c i then a i else z i := by
  cases j using Fin.lastCases with
  | last => simp [target,pull,not_lt_of_ge (Fin.le_last (c i))]
  | cast j => simp [target,pull,Fin.lt_def]

/-- Follow the prefix towards the initial vertex or the suffix towards the final
vertex. Neither walk crosses the selected step. -/
private theorem tied_fiber (a z : E → V) (D : E → ℕ) (c : (i : E) → Fin (D i + 1)) (v : V) :
    Tied (source a D) (target z D) (pull a z D c ⁻¹' {v}) := by
  intro w constant
  have step (i : E) (j : Fin (D i + 1))
      (left : (if j ≤ c i then a i else z i) = v)
      (right : (if j < c i then a i else z i) = v) :
      w (source a D ⟨i,j⟩) = w (target z D ⟨i,j⟩) :=
    constant ⟨i,j⟩ ((pull_source (c := c) a z i j).trans left)
      ((pull_target (c := c) a z i j).trans right)
  have prefix_eq (i : E) (hi : a i = v) (j : Fin (D i + 1)) (le : j ≤ c i) :
      w (source a D ⟨i,j⟩) = w (.inl v) := by
    induction j using Fin.induction with
    | zero => simp [source,hi]
    | succ j ih =>
      have lt : j.castSucc < c i := le
      have eq := step i j.castSucc ((ite_eq_left lt.le).trans hi) ((ite_eq_left lt).trans hi)
      simpa only [source,target,Fin.cases_succ,Fin.lastCases_castSucc] using
        eq.symm.trans (ih lt.le)
  have suffix_eq (i : E) (hi : z i = v) (j : Fin (D i + 1)) (le : c i ≤ j) :
      w (target z D ⟨i,j⟩) = w (.inl v) := by
    induction j using Fin.reverseInduction
    · simp [target,hi]
    · rename_i j ih
      have lt : c i < j.succ := Nat.succ_le_succ le
      have eq := step i j.succ ((ite_eq_right lt.not_ge).trans hi)
        ((ite_eq_right lt.le.not_gt).trans hi)
      simpa only [source,target,Fin.cases_succ,Fin.lastCases_castSucc] using
        eq.trans (ih lt.le)
  have base (u : Nodes V D) (hu : pull a z D c u = v) : w u = w (.inl v) := by
    rcases u with u | ⟨i,j⟩
    · exact congrArg (fun x ↦ w (.inl x)) hu
    change (if j.val < (c i).val then a i else z i) = v at hu
    split at hu
    · rename_i lt
      simpa only [source,Fin.cases_succ] using prefix_eq i hu j.succ lt
    · rename_i ge
      simpa only [target,Fin.lastCases_castSucc] using suffix_eq i hu j.castSucc (le_of_not_gt ge)
  exact fun u hu t ht ↦ (base u hu).trans (base t ht).symm

theorem pullCollapse :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Switch in
    ∀ {V E : Type} (a z : E → V) (D : E → ℕ) (c : (i : E) → Fin (D i + 1)),
      Collapse (source a D) (target z D) a z (pull a z D c) := by
  intro V E a z D c
  refine ⟨fun v ↦ ⟨.inl v,rfl⟩,tied_fiber a z D c,?_⟩
  intro i
  refine ⟨⟨i,c i⟩,.inl ⟨?_,?_⟩⟩
  · exact (pull_source (c := c) a z i (c i)).trans (ite_eq_left le_rfl)
  · exact (pull_target (c := c) a z i (c i)).trans (ite_eq_right (lt_irrefl _))

end GroupOptimization.DeltaModularIP.Shared.Tracks

/-! # Placing distinct marks at separated heights -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Tracks

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open BoxGrid Subdivision Switch

variable {E V W R J I : Type} {a z : E → V} {X Y : V → ℕ}
    {m n p k h d s t : ℕ} {f : ℕ → ℕ → ℕ} {u v : R → ℕ}

def peak (h d : ℕ) := 8*(1+h*d)+4

end GroupOptimization.DeltaModularIP.Shared.Tracks

end

/-! # Switching sites or internal vertices without moving their neighbors -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Tracks

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations BoxGrid Subdivision Switch

variable {E V W R J I : Type} {a z : E → V} {X Y : V → ℕ}
    {m n p k h d s t : ℕ} {f : ℕ → ℕ → ℕ} {u v : R → ℕ}

variable {D : E → ℕ}

def Touch (a z : E → V) (D : E → ℕ) (e : E) (x : Nodes V D) :=
  x = Sum.inl (a e) ∨ x = Sum.inl (z e) ∨ ∃ j : Fin (D e), x = Sum.inr ⟨e,j⟩

def Isolated (a z : E → V) (D : E → ℕ) (x : R → Nodes V D) :=
  (∀ e, a e ≠ z e) ∧ ∀ e i j, Touch a z D e (x i) → Touch a z D e (x j) → i = j

def MatchEnds (a z : E → V) (D : E → ℕ) (x : R → Nodes V D)
    (q : (R → Bool) → V → W) (l : R → Bool → W) :=
  (∀ b v, Sum.inl v ∉ Set.range x → q b v = q (fun _ ↦ false) v) ∧
  (∀ b i v, x i = Sum.inl v → q b v = l i (b i)) ∧
  ∀ b i e (j : Fin (D e)), x i = Sum.inr ⟨e,j⟩ →
    (q b (a e) = l i false ∧ q b (z e) = l i true) ∨
    (q b (a e) = l i true ∧ q b (z e) = l i false)

end GroupOptimization.DeltaModularIP.Shared.Tracks

end

/-! # Independent choices of the surviving step of each subdivided edge -/

namespace GroupOptimization.DeltaModularIP.Shared.Tracks

open Subdivision
open scoped Classical

variable {E V W R : Type} {a z : E → V} {D : E → ℕ} {x : R → Nodes V D}
    {q : (R → Bool) → V → W} {l : R → Bool → W}

private def side {n : ℕ} (u v : V) (d : Fin (n+1)) (j : Fin n) : V :=
  if j.val < d.val then u else v

/-- Moving the cut past one internal vertex leaves every other vertex on its
original side. -/
private theorem fixed_side {n : ℕ} (u v : V) (j k : Fin n) (ne : k ≠ j)
    (d : Fin (n+1)) (adj : d = j.succ ∨ d = j.castSucc) :
    side u v d k = side u v j.castSucc k := by
  rcases adj with rfl | rfl
  · have neq : k.val ≠ j.val := fun h ↦ ne (Fin.ext h)
    simp only [side,Fin.val_succ,Fin.val_castSucc]
    split <;> split <;> first | rfl | omega
  · rfl

private theorem choose_step (iso : Isolated a z D x) (ends : MatchEnds a z D x q l) (e : E) :
    ∃ c : (R → Bool) → Fin (D e + 1),
      (∀ b (k : Fin (D e)), Sum.inr ⟨e,k⟩ ∉ Set.range x →
        q b (side (a e) (z e) (c b) k) =
          q (fun _ ↦ false) (side (a e) (z e) (c (fun _ ↦ false)) k)) ∧
      ∀ b i (k : Fin (D e)), x i = Sum.inr ⟨e,k⟩ →
        q b (side (a e) (z e) (c b) k) = l i (b i) := by
  by_cases hit : ∃ i, ∃ j : Fin (D e), x i = Sum.inr ⟨e,j⟩
  · obtain ⟨i,j,hj⟩ := hit
    have uniq (r : R) (hr : Touch a z D e (x r)) : r = i :=
      iso.2 e r i hr (.inr (.inr ⟨j,hj⟩))
    have clean (v : V) (hv : v = a e ∨ v = z e) : Sum.inl v ∉ Set.range x := by
      rintro ⟨r,hr⟩
      obtain rfl := uniq r (by rw [hr]; rcases hv with rfl | rfl <;> simp [Touch])
      exact Sum.inl_ne_inr (hr.symm.trans hj)
    let c (b : R → Bool) := if q b (a e) = l i (b i) then j.succ else j.castSucc
    have adj (b) : c b = j.succ ∨ c b = j.castSucc := by
      unfold c
      split <;> simp
    refine ⟨c,?_,?_⟩
    · intro b k hk
      have ne : k ≠ j := by rintro rfl; exact hk ⟨i,hj⟩
      rw [fixed_side _ _ j k ne _ (adj b),fixed_side _ _ j k ne _ (adj _)]
      apply ends.1
      apply clean
      unfold side
      split <;> simp
    intro b r k hk
    obtain rfl := uniq r (.inr (.inr ⟨k,hk⟩))
    have eq : k = j := eq_of_heq (Sigma.mk.inj (Sum.inr.inj (hk.symm.trans hj))).2
    subst k
    unfold c
    split
    · rename_i h
      simpa [side] using h
    · rename_i h
      have other : q b (z e) = l r (b r) := by
        rcases ends.2.2 b r e j hj with ⟨ha,hz⟩ | ⟨ha,hz⟩ <;>
          cases val : b r <;> rw [val] at h <;> first | exact hz | exact (h ha).elim
      simpa [side] using other
  have clean : Sum.inl (a e) ∉ Set.range x ∨ Sum.inl (z e) ∉ Set.range x := by
    by_contra! both
    obtain ⟨⟨i,hi⟩,⟨r,hr⟩⟩ := both
    obtain rfl := iso.2 e i r (.inl hi) (.inr (.inl hr))
    exact iso.1 e (Sum.inl.inj (hi.symm.trans hr))
  obtain ⟨d,hd⟩ : ∃ d : Fin (D e + 1), ∀ k : Fin (D e),
      Sum.inl (side (a e) (z e) d k) ∉ Set.range x := by
    rcases clean with ha | hz
    · exact ⟨Fin.last _,fun k ↦ by simpa [side,k.isLt] using ha⟩
    · exact ⟨0,fun k ↦ by simpa [side] using hz⟩
  exact ⟨fun _ ↦ d,fun b k _ ↦ ends.1 b _ (hd k),
    fun _ i k hk ↦ (hit ⟨i,k,hk⟩).elim⟩

theorem pathChoices :
    open Finset Matrix Module Binary Function Cap Saturation in
    open Relations BoxGrid Switch in
    ∀ {E V W R : Type} (a z : E → V) (D : E → ℕ) (x : R → Nodes V D)
      (q : (R → Bool) → V → W) (l : R → Bool → W),
      Isolated a z D x → MatchEnds a z D x q l →
      ∃ c : (R → Bool) → (e : E) → Fin (D e + 1),
        (∀ b v, v ∉ Set.range x → q b (pull a z D (c b) v) =
          q (fun _ ↦ false) (pull a z D (c (fun _ ↦ false)) v)) ∧
        ∀ b i, q b (pull a z D (c b) (x i)) = l i (b i) := by
  intro E V W R a z D x q l iso ends
  choose c fixed chosen using choose_step iso ends
  refine ⟨fun b e ↦ c e b,?_,?_⟩
  · rintro b (v | ⟨e,k⟩) hv
    · exact ends.1 b v hv
    · exact fixed e b k hv
  intro b i
  cases h : x i with
  | inl v => exact ends.2.1 b i v h
  | inr t =>
    obtain ⟨e,k⟩ := t
    exact chosen e b i k h

end GroupOptimization.DeltaModularIP.Shared.Tracks

/-! # Coordinate operations on the elementary wall -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Tracks

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations BoxGrid Subdivision Switch

variable {E V W R J I : Type} {a z : E → V} {X Y : V → ℕ}
    {m n p k h d s t : ℕ} {f : ℕ → ℕ → ℕ} {u v : R → ℕ}

open Wall

variable {r : ℕ} {P Q : Site r} {D : Link r → ℕ}

def col (v : Site r) := v.val.1.val
def row (v : Site r) := v.val.2.val

def Point (r x y : ℕ) : Prop :=
  1 ≤ x ∧ x ≤ 2*r ∧ 1 ≤ y ∧ y ≤ r ∧ ¬ (x = 1 ∧ y = 1) ∧
    ¬ (y = r ∧ x = (if r % 2 = 0 then 1 else 2*r))

end GroupOptimization.DeltaModularIP.Shared.Tracks

end

/-! # Coordinates, elementary steps and horizontal segments of the wall -/

namespace GroupOptimization.DeltaModularIP.Shared.Tracks

open Wall Interior Grid Relations

theorem wallPoints :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open BoxGrid Subdivision Switch in
    ∀ (r : ℕ),
      (∀ P : Site r, Point r (col P) (row P)) ∧
      (∀ x y, Point r x y → ∃ P : Site r, col P = x ∧ row P = y) ∧
      ∀ P Q : Site r, col P = col Q → row P = row Q → P = Q := by
  intro r
  refine ⟨?_,?_,?_⟩
  · intro P
    exact ⟨P.property.1,Nat.le_of_lt_succ P.val.1.isLt,P.property.2⟩
  · rintro x y ⟨a,b,c,d,e,f⟩
    exact ⟨⟨(⟨x,by omega⟩,⟨y,by omega⟩),a,c,d,e,f⟩,rfl,rfl⟩
  exact fun _ _ a b ↦ Subtype.ext (Prod.ext (Fin.ext a) (Fin.ext b))

theorem wallSteps :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open BoxGrid Subdivision Switch in
    ∀ (r : ℕ) (P Q : Site r), (∃ e, lo r e = P ∧ hi r e = Q) ↔
      (col P + 1 = col Q ∧ row P = row Q) ∨
      (col P = col Q ∧ row P + 1 = row Q ∧ (col P + row P)%2 = 1) := by
  intro r P Q
  constructor
  · rintro ⟨⟨e,he⟩,rfl,rfl⟩
    cases e with
    | inl p => exact .inl ⟨rfl,rfl⟩
    | inr p => exact .inr ⟨rfl,rfl,he.2.2 rfl⟩
  have build (e : Edge (2*r)) (l : left e = P.val) (h : right e = Q.val)
      (parity : col P = col Q → (col P + row P) % 2 = 1) :
      ∃ e, lo r e = P ∧ hi r e = Q := by
    have valid : edge r e := by
      rw [Wall.edge,l,h]
      exact ⟨P.property,Q.property,fun eq ↦ parity (congrArg Fin.val eq)⟩
    exact ⟨⟨e,valid⟩,Subtype.ext l,Subtype.ext h⟩
  have point := (wallPoints r).1 Q
  rcases point with ⟨_,bx,_,by',_⟩
  rintro (⟨x,y⟩|⟨x,y,parity⟩)
  · let i : Fin (2*r) := ⟨col P,by omega⟩
    exact build (.inl (i,P.val.2)) rfl (Prod.ext (Fin.ext x) (Fin.ext y)) (by omega)
  let j : Fin (2*r) := ⟨row P,by omega⟩
  exact build (.inr (P.val.1,j)) rfl (Prod.ext (Fin.ext x) (Fin.ext y)) (fun _ ↦ parity)

private theorem forward {r : ℕ} (P Q : Site r) (S : Set (Site r)) (w : Bits (Site r))
    (same : row P = row Q) (le : col P ≤ col Q)
    (inside : ∀ T : Site r, row T = row P → col P ≤ col T → col T ≤ col Q → T ∈ S)
    (step : ∀ e, lo r e ∈ S → hi r e ∈ S → w (lo r e) = w (hi r e)) : w P = w Q := by
  have go (n : ℕ) (T : Site r) (level : row T = row P)
      (atCol : col T = col P + n) (bound : col T ≤ col Q) : w P = w T := by
    induction n generalizing T with
    | zero =>
      exact congrArg w ((wallPoints r).2.2 P T (by omega) level.symm)
    | succ n ih =>
      have point : Point r (col P + n) (row P) := by
        have first := (wallPoints r).1 P
        have last := (wallPoints r).1 T
        unfold Point at *
        split_ifs at * <;> omega
      obtain ⟨U,x,y⟩ := (wallPoints r).2.1 _ _ point
      have prev := ih U y x (by omega)
      obtain ⟨e,loU,hiT⟩ := (wallSteps r U T).mpr (.inl ⟨by omega,y.trans level.symm⟩)
      have next := step e (loU.symm ▸ inside U y (by omega) (by omega))
        (hiT.symm ▸ inside T level (by omega) bound)
      rw [loU,hiT] at next
      exact prev.trans next
  exact go (col Q - col P) Q same.symm (by omega) le_rfl

theorem wallLine :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open BoxGrid Subdivision Switch in
    ∀ r (P Q : Site r) (S : Set (Site r)) (w : Bits (Site r)), row P = row Q →
      (∀ T : Site r, row T = row P → min (col P) (col Q) ≤ col T →
        col T ≤ max (col P) (col Q) → T ∈ S) →
      (∀ e, lo r e ∈ S → hi r e ∈ S → w (lo r e) = w (hi r e)) → w P = w Q := by
  intro r P Q S w same inside step
  rcases le_total (col P) (col Q) with le|le
  · rw [min_eq_left le,max_eq_right le] at inside
    exact forward P Q S w same le inside step
  rw [min_eq_right le,max_eq_left le,same] at inside
  exact (forward Q P S w same.symm le inside step).symm

end GroupOptimization.DeltaModularIP.Shared.Tracks

/-! # Elementary coordinates for movable marks -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Tracks

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations BoxGrid Subdivision Switch

variable {E V W R J I : Type} {a z : E → V} {X Y : V → ℕ}
    {m n p k h d s t : ℕ} {f : ℕ → ℕ → ℕ} {u v : R → ℕ}

open Wall

variable {r : ℕ} {P Q : Site r} {D : Link r → ℕ}

abbrev Mark (D : Link r → ℕ) := Nodes (Site r) D

def owner (D : Link r → ℕ) : Mark D → Site r :=
  Sum.elim id (fun e ↦ lo r e.1)

def margin (h : ℕ) := 100*(peak h (4*h+2) + h + 10)

def inside (P : Site r) (s : ℕ) :=
  s ≤ col P ∧ col P + s ≤ 2*r ∧ s ≤ row P ∧ row P + s ≤ r

def far (s : ℕ) (P Q : Site r) := within s (col P) (row P) (col Q) (row Q)

def Clear (D : Link r → ℕ) (x : R → Mark D) (s : ℕ) :=
  (∀ i, inside (owner D (x i)) s) ∧
  Spread (col ∘ owner D ∘ x) (row ∘ owner D ∘ x) s

def leftSlot (P : Site r) := (col P)/8 + 1 - 16
def height (P : Site r) := row P - 1
def width (r : ℕ) := (2*r)/8 - 17
def count (r h : ℕ) := (r-1)/8 - peak h (4*h+2) - 1

end GroupOptimization.DeltaModularIP.Shared.Tracks

end

/-! # Moving separated vertices of a subdivided wall -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Tracks

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations BoxGrid Subdivision Switch

variable {E V W R J I : Type} {a z : E → V} {X Y : V → ℕ}
    {m n p k h d s t : ℕ} {f : ℕ → ℕ → ℕ} {u v : R → ℕ}

open Wall

variable {r : ℕ} {P Q : Site r} {D : Link r → ℕ}

variable {x : R → Mark D} {T : Set (Mark D)}

def Placed (a z : E → V) (m n : ℕ) (x : R → V) (u v : R → ℕ) :=
  ∃ F : (R → Bool) → V → ℕ × ℕ,
    (∀ b, Mesh a z m n (Prod.fst ∘ F b) (Prod.snd ∘ F b)) ∧
    (∀ b y, y ∉ Set.range x → F b y = F (fun _ ↦ false) y) ∧
    ∀ b i, F b (x i) = (u i + if b i then 0 else 1, v i)

end GroupOptimization.DeltaModularIP.Shared.Tracks

end

/-! # Keeping an exterior set at ground while switching the interior -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Tracks

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations BoxGrid Subdivision Switch

variable {E V W R J I : Type} {a z : E → V} {X Y : V → ℕ}
    {m n p k h d s t : ℕ} {f : ℕ → ℕ → ℕ} {u v : R → ℕ}

open Wall

variable {r : ℕ} {P Q : Site r} {D : Link r → ℕ}

variable {x : R → Mark D} {T : Set (Mark D)}

def Grounded (a z : E → V) (S : Set V) (x : R → V) (g : R → J) :=
  ∃ t : V → Option J, ∀ b : R → Bool, ∃ t' : V → Option J,
    Star a z t' ∧ (∀ v ∈ S, t' v = none) ∧
    (∀ v, v ∉ Set.range x → t' v = t v) ∧ ∀ i, t' (x i) = if b i then some (g i) else none

def Guard (a z : E → V) (X S : Set V) (h : ℕ) :=
  ∀ {R J : Type} [Fintype R] [Fintype J],
    Fintype.card R + Fintype.card J ≤ h → ∀ (x : R → V) (g : R → J),
      Injective x → Set.range x ⊆ X → Grounded a z S x g

def safeLabel [Fintype J] (n i j : ℕ) : Option J :=
  if j < n then bridgeTo i j else none

def Periphery (m n d : ℕ) (z : ℕ × ℕ) :=
  z.1 ≤ d ∨ m ≤ z.1+d ∨ z.2 ≤ d ∨ n ≤ z.2+d

def SafePlaced (a z : E → V) (m n d : ℕ) (S : Set V) (x : R → V) (u v : R → ℕ) :=
  ∃ F : (R → Bool) → V → ℕ × ℕ,
    (∀ b, Mesh a z m n (Prod.fst ∘ F b) (Prod.snd ∘ F b)) ∧
    (∀ b y, y ∉ Set.range x → F b y = F (fun _ ↦ false) y) ∧
    (∀ b i, F b (x i) = (u i + if b i then 0 else 1, v i)) ∧
    ∀ b y, y ∈ S → Periphery m n d (F b y)

end GroupOptimization.DeltaModularIP.Shared.Tracks

end

/-! # Placing the outer rows and columns in a prescribed ground set -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Tracks

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations BoxGrid Subdivision Switch

variable {E V W R J I : Type} {a z : E → V} {X Y : V → ℕ}
    {m n p k h d s t : ℕ} {f : ℕ → ℕ → ℕ} {u v : R → ℕ}

open Wall

variable {r : ℕ} {P Q : Site r} {D : Link r → ℕ}

variable {x : R → Mark D} {T : Set (Mark D)}

def fringe (D : Link r → ℕ) (d : ℕ) : Set (Mark D) := {y | ¬ inside (owner D y) d}

def guarding (h d : ℕ) := margin (h+d+1)

end GroupOptimization.DeltaModularIP.Shared.Tracks

end

/-! # Contraction to a simple graph outside a single ground cell -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Tracks

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations BoxGrid Subdivision Switch

variable {E V W R J I : Type} {a z : E → V} {X Y : V → ℕ}
    {m n p k h d s t : ℕ} {f : ℕ → ℕ → ℕ} {u v : R → ℕ}

open Wall

variable {r : ℕ} {P Q : Site r} {D : Link r → ℕ}

variable {x : R → Mark D} {T : Set (Mark D)}

variable {F : Type} {l r' : F → W} {q : V → W} {S : Set V} {o : W}

def QuotientGraph (a z : E → V) (q : V → W) (l r : F → W) :=
  Distinct l r ∧
  (∀ i, ∃ e, (q (a e) = l i ∧ q (z e) = r i) ∨ (q (a e) = r i ∧ q (z e) = l i)) ∧
  ∀ e, q (a e) ≠ q (z e) →
    ∃ i, (q (a e) = l i ∧ q (z e) = r i) ∨ (q (a e) = r i ∧ q (z e) = l i)

def Shrink (q : V → W) (S : Set V) (o : W) :=
  Surjective q ∧ (∀ v, q v = o ↔ v ∈ S) ∧ Fixed q Sᶜ

end GroupOptimization.DeltaModularIP.Shared.Tracks

end

/-! # Connecting strip pairs along the exterior of a graph -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Tracks

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations BoxGrid Subdivision Switch

variable {E V W R J I : Type} {a z : E → V} {X Y : V → ℕ}
    {m n p k h d s t : ℕ} {f : ℕ → ℕ → ℕ} {u v : R → ℕ}

open Wall

variable {r : ℕ} {P Q : Site r} {D : Link r → ℕ}

variable {x : R → Mark D} {T : Set (Mark D)}

variable {F : Type} {S : Set V} {c : V → Option (PairIndex J)}

def zone (S : Set V) (c : V → Option (PairIndex J)) (i : Option (PairIndex J)) :=
  {v ∈ S | c v = i}

structure Paint (a z : E → V) (S : Set V) (c : V → Option (PairIndex J)) : Prop where
  used : ∀ i, (zone S c i).Nonempty
  tied : ∀ i, Tied a z (zone S c i)
  attach : ∀ i, Bridge a z (zone S c none) (zone S c (some i))
  pairs : ∀ i, Bridge a z (zone S c (some (i,false))) (zone S c (some (i,true)))
  outside : ∀ e, a e ∈ S → z e ∉ S → c (a e) = none
  back : ∀ e, z e ∈ S → a e ∉ S → c (z e) = none

def Painted (a z : E → V) (S : Set V) (x : PairIndex J → V) :=
  Set.range x ⊆ S ∧ ∃ c : (PairIndex J → Bool) → V → Option (PairIndex J),
    (∀ b, Paint a z S (c b)) ∧
    (∀ b v, v ∉ Set.range x → c b v = c (fun _ ↦ false) v) ∧
    ∀ b i, c b (x i) = if b i then some i else none

def color (S : Set V) (q : V → W) (c : V → Option (PairIndex J)) (v : V) : W ⊕ PairIndex J :=
  if v ∈ S then (c v).elim (.inl (q v)) Sum.inr else .inl (q v)

end GroupOptimization.DeltaModularIP.Shared.Tracks

end

/-! # Replacing a contracted vertex by a painted strip -/

namespace GroupOptimization.DeltaModularIP.Shared.Tracks

open BoxGrid Switch

variable {E F V W J : Type} {a z : E → V} {l r : F → W} {o : W} {q : V → W}
    {S : Set V} {c : V → Option (PairIndex J)}

private theorem simple_strip (J : Type) (o : W) (h : Distinct l r) :
    Distinct (foot J l o) (tip J r) := by
  constructor
  · rintro (i | i | j) <;> simp [foot,tip,h.1]
  rintro (i | i | i) (j | j | j) <;> simp [foot,tip]
  exact h.2 i j

/-- A color inside the contracted set has precisely its painted zone as fiber. -/
private theorem zone_eq (sh : Shrink q S o) (i : Option (PairIndex J)) :
    color S q c ⁻¹' {i.elim (.inl o) Sum.inr} = zone S c i := by
  ext v
  by_cases hv : v ∈ S
  · have eq := (sh.2.1 v).mpr hv
    cases i <;> cases hc : c v <;> simp [color,zone,hv,eq,hc]
  have ne := mt (sh.2.1 v).mp hv
  cases i <;> simp [zone,color,hv,ne]

private theorem fibers (sh : Shrink q S o) (pt : Paint a z S c) (w : W ⊕ PairIndex J) :
    (color S q c ⁻¹' {w}).Nonempty ∧ Tied a z (color S q c ⁻¹' {w}) := by
  have inside (i : Option (PairIndex J)) :
      (color S q c ⁻¹' {i.elim (.inl o) Sum.inr}).Nonempty ∧
        Tied a z (color S q c ⁻¹' {i.elim (.inl o) Sum.inr}) := by
    rw [zone_eq sh]
    exact ⟨pt.used i,pt.tied i⟩
  rcases w with w | i
  · by_cases eq : w = o
    · subst w
      exact inside none
    obtain ⟨u,hu⟩ := sh.1 w
    have off : u ∉ S := fun h ↦ eq (hu.symm.trans ((sh.2.1 u).mpr h))
    have unique (v : V) (hv : color S q c v = .inl w) : v = u := by
      refine sh.2.2 u off v ?_
      rw [hu]
      by_cases h : v ∈ S
      · cases hc : c v <;> simp [color,h,hc,(sh.2.1 v).mpr h,Ne.symm eq] at hv
      exact Sum.inl.inj ((ite_eq_right h).symm.trans hv)
    refine ⟨⟨u,?_⟩,fun y _ v hv t ht ↦ congrArg y ((unique v hv).trans (unique t ht).symm)⟩
    simp [color,off,hu]
  exact inside (some i)

/-- An edge between different quotient vertices preserves both endpoint colors,
since a painted endpoint facing the exterior has the ground color. -/
private theorem retained (sh : Shrink q S o) (pt : Paint a z S c) (e : E)
    (ne : q (a e) ≠ q (z e)) :
    color S q c (a e) = .inl (q (a e)) ∧ color S q c (z e) = .inl (q (z e)) := by
  have sep (h : a e ∈ S) (k : z e ∈ S) :=
    ne (((sh.2.1 _).mpr h).trans ((sh.2.1 _).mpr k).symm)
  constructor
  · by_cases h : a e ∈ S
    · simp [color,h,pt.outside e h (sep h)]
    simp [color,h]
  by_cases k : z e ∈ S
  · simp [color,k,pt.back e k (fun h ↦ sep h k)]
  simp [color,k]

theorem stripGraph :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Subdivision in
    open Wall in
    ∀ {E F V W J : Type} (a z : E → V) (l r : F → W) (o : W) (S : Set V) (q : V → W)
      (c : V → Option (PairIndex J)), Shrink q S o → QuotientGraph a z q l r →
      Paint a z S c → Model a z (foot J l o) (tip J r) (color S q c) := by
  intro E F V W J a z l r o S q c sh graph pt
  refine ⟨fun w ↦ (fibers sh pt w).1,fun w ↦ (fibers sh pt w).2,simple_strip J o graph.1,?_⟩
  rintro (i | i | j)
  · obtain ⟨e,⟨h,k⟩|⟨h,k⟩⟩ := graph.2.1 i
    · obtain ⟨ha,hz⟩ := retained sh pt e (by rw [h,k]; exact graph.1.1 i)
      exact ⟨e,.inl ⟨ha.trans (congrArg Sum.inl h),hz.trans (congrArg Sum.inl k)⟩⟩
    obtain ⟨ha,hz⟩ := retained sh pt e (by rw [h,k]; exact (graph.1.1 i).symm)
    exact ⟨e,.inr ⟨ha.trans (congrArg Sum.inl h),hz.trans (congrArg Sum.inl k)⟩⟩
  · have h := pt.attach i
    rw [← zone_eq sh,← zone_eq sh] at h
    exact h
  have h := pt.pairs j
  rw [← zone_eq sh,← zone_eq sh] at h
  exact h

end GroupOptimization.DeltaModularIP.Shared.Tracks

/-! # Lifting a paired strip partition through arbitrarily long paths -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Tracks

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations BoxGrid Subdivision Switch

variable {E V W R J I : Type} {a z : E → V} {X Y : V → ℕ}
    {m n p k h d s t : ℕ} {f : ℕ → ℕ → ℕ} {u v : R → ℕ}

variable {F : Type} {D : E → ℕ} {S : Set V} {x : PairIndex J → Nodes V D}

def covers (a z : E → V) (D : E → ℕ) (S : Set V) (v : Nodes V D) : Prop :=
  Sum.elim (fun P ↦ P ∈ S) (fun e ↦ a e.1 ∈ S ∧ z e.1 ∈ S) v

def SitePaint (a z : E → V) (D : E → ℕ) (S : Set V) (x : PairIndex J → Nodes V D) :=
  (∀ i, covers a z D S (x i)) ∧
  ∃ c : (PairIndex J → Bool) → V → Option (PairIndex J),
    (∀ b, Paint a z S (c b)) ∧
    MatchEnds a z D x c (fun i b ↦ if b then some i else none)

end GroupOptimization.DeltaModularIP.Shared.Tracks

end

/-! # Preserving the painted set while choosing cuts on the paths -/

namespace GroupOptimization.DeltaModularIP.Shared.Tracks

open Switch Subdivision

theorem liftPaint_of_pull (lift : (
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations BoxGrid in
    ∀ {E V J : Type} (a z : E → V) (D : E → ℕ) (c : (i : E) → Fin (D i + 1)) (S : Set V)
      (t : V → Option (PairIndex J)), Paint a z S t →
        Paint (source a D) (target z D) (pull a z D c ⁻¹' S) (t ∘ pull a z D c))) :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations BoxGrid in
    ∀ {E V J : Type} (a z : E → V) (D : E → ℕ) (S : Set V) (x : PairIndex J → Nodes V D),
      Isolated a z D x → SitePaint a z D S x →
      ∃ c : (e : E) → Fin (D e + 1), Painted (source a D) (target z D) (pull a z D c ⁻¹' S) x := by
  rintro E V J a z D S x iso ⟨covered,c,paint,ends⟩
  -- Record membership separately because a ground color need not imply membership.
  let q (b : PairIndex J → Bool) (v : V) := (v ∈ S,c b v)
  let l (i : PairIndex J) (b : Bool) := (True,if b then some i else none)
  have matchBoth : MatchEnds a z D x q l := by
    refine ⟨fun b v off ↦ Prod.ext rfl (ends.1 b v off),?_,?_⟩
    · intro b i v eq
      have inside := covered i
      rw [eq] at inside
      exact Prod.ext (eq_true inside) (ends.2.1 b i v eq)
    intro b i e j eq
    have inside := covered i
    rw [eq] at inside
    change a e ∈ S ∧ z e ∈ S at inside
    rcases ends.2.2 b i e j eq with ⟨ha,hz⟩|⟨ha,hz⟩
    · exact .inl ⟨Prod.ext (eq_true inside.1) ha,Prod.ext (eq_true inside.2) hz⟩
    exact .inr ⟨Prod.ext (eq_true inside.1) ha,Prod.ext (eq_true inside.2) hz⟩
  obtain ⟨cuts,fixed,chosen⟩ := pathChoices a z D x q l iso matchBoth
  let base := fun _ : PairIndex J ↦ false
  let p (b) := pull a z D (cuts b)
  have inside (b i) : p b (x i) ∈ S :=
    of_eq_true (congrArg Prod.fst (chosen b i))
  have same (b) : p b ⁻¹' S = p base ⁻¹' S := by
    ext v
    by_cases hit : v ∈ Set.range x
    · obtain ⟨i,rfl⟩ := hit
      exact iff_of_true (inside b i) (inside base i)
    exact Iff.of_eq (congrArg Prod.fst (fixed b v hit))
  refine ⟨cuts base,?_,fun b ↦ c b ∘ p b,?_,?_,?_⟩
  · rintro _ ⟨i,rfl⟩
    exact inside base i
  · intro b
    rw [← same b]
    exact lift a z D _ S _ (paint b)
  · exact fun b v off ↦ congrArg Prod.snd (fixed b v off)
  exact fun b i ↦ congrArg Prod.snd (chosen b i)

end GroupOptimization.DeltaModularIP.Shared.Tracks

/-! # A grounded bottom row and one tooth for each odd column -/

namespace GroupOptimization.DeltaModularIP.Shared.Tracks

open BoxGrid Switch Relations

namespace Comb

variable {V E J : Type} [Fintype J] {a z : E → V} {X Y : V → ℕ} {n : ℕ}

private theorem lane_lt (l : J) : lane l < 2 * Fintype.card J := by
  have := ((Fintype.equivFin J) l).isLt
  unfold lane
  omega

private theorem labels (l : J) (j : ℕ) (pos : 0 < j) :
    bridgeTo (lane l) j = some l ∧ bridgeTo (J := J) (lane l + 1) j = none := by
  have h := lane_lt l
  have odd : lane l % 2 = 1 := by unfold lane; omega
  have small : lane l / 2 < Fintype.card J := by omega
  have eq : (⟨lane l / 2,small⟩ : Fin (Fintype.card J)) = Fintype.equivFin J l := by
    apply Fin.ext
    simp only [lane]
    omega
  constructor
  · rw [bridgeTo,dite_eq_left ⟨pos.ne',odd,small⟩,eq,Equiv.symm_apply_apply]
  rw [bridgeTo,dite_eq_right (by omega)]

private theorem location {l : J} {i j : ℕ} (h : bridgeTo i j = some l) :
    i = lane l ∧ 0 < j := by
  unfold bridgeTo at h
  split at h
  · rename_i valid
    obtain rfl := Option.some.inj h
    rw [lane,Equiv.apply_symm_apply]
    simp only
    omega
  contradiction

private theorem bottom (i : ℕ) : bridgeTo (J := J) i 0 = none := by simp [bridgeTo]

private theorem whole_cell {i j : ℕ} {c : Option J} (h : bridgeTo i j = c) :
    cell X Y i j ⊆ (fun v ↦ bridgeTo (X v) (Y v)) ⁻¹' {c} := by
  intro v hv
  change bridgeTo (X v) (Y v) = c
  rw [hv.1,hv.2,h]

private theorem pass {A B S : Set V} {w : Bits V} {u : V}
    (flat : ∀ e, a e ∈ S → z e ∈ S → w (a e) = w (z e))
    (left : A ⊆ S) (right : B ⊆ S) (edge : Bridge a z A B) (tied : Tied a z B)
    (old : ∀ v ∈ A, w v = w u) : ∀ v ∈ B, w v = w u := by
  intro v hv
  have same := tied w (fun e h k ↦ flat e (right h) (right k)) v hv
  obtain ⟨e,⟨h,k⟩|⟨h,k⟩⟩ := edge
  · exact (same _ k).trans ((flat e (left h) (right k)).symm.trans (old _ h))
  exact (same _ h).trans ((flat e (right h) (left k)).trans (old _ k))

private theorem connected (mesh : Mesh a z (2 * Fintype.card J) n X Y) (pos : 0 < n)
    (c : Option J) : Tied a z ((fun v ↦ bridgeTo (X v) (Y v)) ⁻¹' {c}) := by
  intro w flat
  have column (u : V) (i : ℕ) (hi : i ≤ 2 * Fintype.card J) (r j : ℕ) (le : r ≤ j)
      (endrow : j ≤ n) (color : ∀ k, r ≤ k → k ≤ j → bridgeTo i k = c)
      (base : ∀ v ∈ cell X Y i r, w v = w u) : ∀ v ∈ cell X Y i j, w v = w u := by
    induction j, le using Nat.le_induction with
    | base => exact base
    | succ j lo ih =>
      exact pass flat (whole_cell (color j lo (Nat.le_succ _)))
        (whole_cell (color _ (by omega) le_rfl)) (mesh.along i hi j endrow)
        (mesh.tied i hi _ endrow)
        (ih (by omega) (fun k hk h ↦ color k hk (by omega)))
  cases c with
  | none =>
    obtain ⟨u,hu⟩ := mesh.full 0 (by omega) 0 (by omega)
    have ground (i : ℕ) (hi : i ≤ 2 * Fintype.card J) :
        ∀ v ∈ cell X Y i 0, w v = w u := by
      induction i with
      | zero =>
        have sub := whole_cell (X := X) (Y := Y) (bottom (J := J) 0)
        exact fun v hv ↦ mesh.tied 0 hi 0 (by omega) w
          (fun e h k ↦ flat e (sub h) (sub k)) v hv u hu
      | succ i ih =>
        exact pass flat (whole_cell (bottom i)) (whole_cell (bottom (i+1)))
          (mesh.across i hi 0 (by omega)) (mesh.tied _ hi 0 (by omega)) (ih (by omega))
    have same (v : V) (h : bridgeTo (J := J) (X v) (Y v) = none) : w v = w u := by
      obtain ⟨hi,hj⟩ := mesh.bound v
      refine column u _ hi 0 _ (by omega) hj ?_ (ground _ hi) v ⟨rfl,rfl⟩
      intro k _ hk
      unfold bridgeTo at h ⊢
      split at h
      · contradiction
      rw [dite_eq_right (by omega)]
    exact fun v hv t ht ↦ (same v hv).trans (same t ht).symm
  | some l =>
    have hi := (lane_lt l).le
    obtain ⟨u,hu⟩ := mesh.full _ hi 1 pos
    have sub := whole_cell (X := X) (Y := Y) (labels l 1 Nat.one_pos).1
    have base (v) (hv : v ∈ cell X Y (lane l) 1) : w v = w u :=
      mesh.tied _ hi 1 pos w (fun e h k ↦ flat e (sub h) (sub k)) v hv u hu
    have same (v : V) (h : bridgeTo (X v) (Y v) = some l) : w v = w u := by
      obtain ⟨eq,hj⟩ := location h
      exact column u _ hi 1 _ hj (mesh.bound v).2 (fun k hk _ ↦ (labels l k hk).1)
        base v ⟨eq,rfl⟩
    exact fun v hv t ht ↦ (same v hv).trans (same t ht).symm

end Comb

open Comb in
theorem teeth :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Subdivision in
    ∀ {V E J : Type} [Fintype J] (a z : E → V) (n : ℕ) (X Y : V → ℕ),
      Mesh a z (2 * Fintype.card J) n X Y → 0 < n →
      Star a z (fun v ↦ bridgeTo (J := J) (X v) (Y v)) ∧
      ∀ (l : J) (j : ℕ), 0 < j → bridgeTo (lane l) j = some l ∧
        bridgeTo (J := J) (lane l + 1) j = none := by
  intro V E J _ a z n X Y mesh pos
  refine ⟨⟨?_,connected mesh pos,?_⟩,labels⟩
  · rintro (_|l)
    · obtain ⟨v,hv⟩ := mesh.full 0 (by omega) 0 (by omega)
      exact ⟨v,whole_cell (bottom 0) hv⟩
    obtain ⟨v,hv⟩ := mesh.full _ (lane_lt l).le 1 pos
    exact ⟨v,whole_cell (labels l 1 Nat.one_pos).1 hv⟩
  intro l
  obtain ⟨e,⟨h,k⟩|⟨h,k⟩⟩ := mesh.along _ (lane_lt l).le 0 pos
  · exact ⟨e,.inr ⟨whole_cell (bottom _) h,whole_cell (labels l 1 Nat.one_pos).1 k⟩⟩
  exact ⟨e,.inl ⟨whole_cell (labels l 1 Nat.one_pos).1 h,whole_cell (bottom _) k⟩⟩

end GroupOptimization.DeltaModularIP.Shared.Tracks

/-! # A square of four adjacent positions in each band -/

namespace GroupOptimization.DeltaModularIP.Shared.Tracks

theorem bandShape :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open BoxGrid Subdivision Switch in
    ∀ b p (f : ℕ → ℕ → ℕ), slope b f →
      (∀ y, Monotone (fun x ↦ band p b f x y)) ∧
      (∀ i ≤ p, ∀ y, ∃ x, 2 ≤ x ∧ x ≤ 8*(i+b)+2 ∧
        ∀ a c, x ≤ a → a ≤ x+1 → y ≤ c → c ≤ y+1 → band p b f a c = i) := by
  intro b p f slope
  constructor
  · intro y
    apply monotone_nat_of_le_succ
    intro x
    have step := (slope.2 x y (x+1) y (by unfold within close; omega)).1
    simp only [band]
    omega
  intro i hi y
  -- At its first crossing the adjusted coordinate overshoots by at most one.
  have hit : ∃ x, 8*(i+b)+2 ≤ x + f x y := ⟨8*(i+b)+2,Nat.le_add_right _ _⟩
  let x := Nat.find hit
  have lo : 8*(i+b)+2 ≤ x + f x y := Nat.find_spec hit
  have bound : x ≤ 8*(i+b)+2 := Nat.find_min' hit (Nat.le_add_right _ _)
  have start : 2 ≤ x := by have := slope.1 x y; omega
  have before : ¬ 8*(i+b)+2 ≤ x-1 + f (x-1) y :=
    Nat.find_min hit (show x-1 < x by omega)
  have inc := (slope.2 x y (x-1) y (by unfold within close; omega)).1
  refine ⟨x,start,bound,?_⟩
  intro a c ha ha' hc hc'
  obtain ⟨left,right⟩ := slope.2 x y a c (by unfold within close; omega)
  unfold band
  omega

theorem bandGrid :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open BoxGrid Subdivision Switch in
    ∀ m n p b (f : ℕ → ℕ → ℕ), 8*(p+b)+4 ≤ m → slope b f → Bands m n p (band p b f) := by
  intro m n p b f wide slope
  obtain ⟨mono,square⟩ := bandShape b p f slope
  refine ⟨fun _ _ _ _ y _ h ↦ mono y h,fun _ _ _ _ ↦ min_le_left _ _,?_,?_⟩
  · intro i hi y _
    obtain ⟨x,_,bound,ok⟩ := square i hi y
    exact ⟨x,by omega,ok x y le_rfl (by omega) le_rfl (by omega)⟩
  intro i hi y _
  obtain ⟨x,_,bound,ok⟩ := square i hi y
  exact ⟨x,by omega,ok x y le_rfl (by omega) le_rfl (by omega),
    ok x (y+1) le_rfl (by omega) (by omega) le_rfl⟩

end GroupOptimization.DeltaModularIP.Shared.Tracks

/-! # Steering slots while keeping all four sides at ground -/

namespace GroupOptimization.DeltaModularIP.Shared.Tracks

private theorem peripheral {J : Type} [Fintype J] {m n : ℕ} {f : ℕ → ℕ → ℕ}
    (bands : Bands m n (2 * Fintype.card J) f) {x y : ℕ} (hx : x ≤ m) (hy : y ≤ n)
    (edge : Periphery m n 0 (x,y)) : safeLabel (J := J) n (f x y) y = none := by
  unfold safeLabel
  split
  · rename_i below
    simp only [Periphery,Nat.add_zero] at edge
    rcases edge with left|right|bottom|top
    · obtain ⟨u,hu,first⟩ := bands.full 0 (Nat.zero_le _) y hy
      have low := bands.mono x hx u hu y hy (by omega)
      rw [show f x y = 0 by omega]
      simp [bridgeTo]
    · obtain ⟨u,hu,last⟩ := bands.full _ le_rfl y hy
      have high := bands.mono u hu x hx y hy (by omega)
      rw [bridgeTo,dite_eq_right (by omega)]
    · simp [bridgeTo,show y = 0 by omega]
    exact (below.not_ge top).elim
  rfl

theorem groundLanes_of_safe (safe : (
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations BoxGrid Subdivision Switch in
    open Wall in
    ∀ {V E J : Type} [Fintype J] (a z : E → V) (n : ℕ) (X Y : V → ℕ),
      Mesh a z (2 * Fintype.card J) n X Y → 2 ≤ n →
      Star a z (fun v ↦ safeLabel (J := J) n (X v) (Y v)) ∧
      ∀ (l : J) (j : ℕ), 0 < j → j < n → safeLabel n (lane l) j = some l ∧
        safeLabel (J := J) n (lane l + 1) j = none)) :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations BoxGrid Subdivision Switch in
    open Wall in
    ∀ {E V R J : Type} [Fintype R] [Fintype J] (a z : E → V) (m n : ℕ)
      (S : Set V) (x : R → V) (g : R → J) (u v : R → ℕ), 2 ≤ n → 2*Fintype.card J ≤ m →
      (∀ i, 2*Fintype.card J ≤ u i ∧ u i + 2*Fintype.card J ≤ m ∧ 0 < v i ∧ v i < n) →
      Spaced v (4*Fintype.card J + 2) → SafePlaced a z m n 0 S x u v → Grounded a z S x g := by
  intro E V R J _ _ a z m n S x g u v hn hm bounds spaced placed
  obtain ⟨F,mesh,fixed,move,guarded⟩ := placed
  have target (i : R) : 2 * Fintype.card J ≤ u i ∧ u i + 2 * Fintype.card J ≤ m ∧
      v i ≤ n ∧ lane (g i) < 2 * Fintype.card J := by
    refine ⟨(bounds i).1,(bounds i).2.1,(bounds i).2.2.2.le,?_⟩
    unfold lane
    have := ((Fintype.equivFin J) (g i)).isLt
    omega
  obtain ⟨f,bands,hit⟩ := steer m n (2 * Fintype.card J) u v (fun i ↦ lane (g i)) hm
    target (by rw [show 2 * (2 * Fintype.card J) = 4 * Fintype.card J by omega]; exact spaced)
  let label (s : ℕ × ℕ) : Option J := safeLabel n (f s.1 s.2) s.2
  refine ⟨label ∘ F (fun _ ↦ false),?_⟩
  intro b
  have small := coarsen a z m n _ _ _ f (mesh b) bands
  obtain ⟨star,ends⟩ := safe (J := J) a z n _ _ small hn
  refine ⟨label ∘ F b,star,?_,fun y hy ↦ congrArg label (fixed b y hy),?_⟩
  · intro y hy
    exact peripheral bands ((mesh b).bound y).1 ((mesh b).bound y).2 (guarded b y hy)
  intro i
  have atLane := ends (g i) (v i) (bounds i).2.2.1 (bounds i).2.2.2
  rw [Function.comp_apply,move]
  cases bit : b i
  · simpa only [label,Bool.false_eq_true,↓reduceIte,(hit i).2] using atLane.2
  · simpa only [label,↓reduceIte,Nat.add_zero,(hit i).1] using atLane.1

end GroupOptimization.DeltaModularIP.Shared.Tracks

/-! # Clearance for the movable wall slots -/

namespace GroupOptimization.DeltaModularIP.Shared.Tracks

open Wall

private theorem touchedEnd {r : ℕ} {D : Link r → ℕ} {e : Link r} {x : Mark D}
    (t : Touch (lo r) (hi r) D e x) :
    owner D x = lo r e ∨ owner D x = hi r e := by
  rcases t with rfl | rfl | ⟨j,rfl⟩
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact Or.inl rfl

private theorem isolatedOfClear {R : Type} {r s : ℕ} {D : Link r → ℕ} {x : R → Mark D}
    (pos : 1 ≤ s) (c : Clear D x s) : Isolated (lo r) (hi r) D x := by
  constructor
  · intro e eq
    have step := (wallSteps r (hi r e) (hi r e)).mp ⟨e,eq,rfl⟩
    omega
  intro e i j a b
  apply c.2 i j
  have step := (wallSteps r (lo r e) (hi r e)).mp ⟨e,rfl,rfl⟩
  simp only [Function.comp_apply,within,close]
  rcases touchedEnd a with l|l <;> rcases touchedEnd b with m|m <;> rw [l,m] <;> omega

theorem enough :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations BoxGrid Subdivision Switch in
    ∀ {R : Type} (r h : ℕ) (D : Link r → ℕ) (x : R → Mark D),
      2*margin h ≤ r → Clear D x (margin h) →
        Isolated (lo r) (hi r) D x ∧
        2 ≤ r ∧ 8*(width r + 16) + 4 ≤ 2*r ∧ 2*h ≤ width r ∧
        0 < count r h ∧ 8*(count r h + peak h (4*h+2))+4 ≤ r-1 ∧
        Spread (leftSlot ∘ owner D ∘ x) (height ∘ owner D ∘ x) (peak h (4*h+2)+2) ∧
        ∀ i, let P := owner D (x i)
             2*h ≤ leftSlot P ∧ leftSlot P + 2*h + 1 ≤ width r ∧
             8*(peak h (4*h+2)+1) ≤ height P ∧ height P + 8*(peak h (4*h+2)+1) ≤ 8*count r h := by
  intro R r h D x size c
  unfold margin at size
  refine ⟨isolatedOfClear (by unfold margin; omega) c, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · omega
  · unfold width
    omega
  · unfold width
    omega
  · unfold count
    omega
  · unfold count
    omega
  · intro i j near
    apply c.2 i j
    simp only [Function.comp_apply, leftSlot, height, within, close, margin] at near ⊢
    omega
  intro i
  have bounds := c.1 i
  unfold inside margin at bounds
  simp only [leftSlot,height,width,count]
  omega

end GroupOptimization.DeltaModularIP.Shared.Tracks

/-! # Separating heights by offsets in increasing order -/

namespace GroupOptimization.DeltaModularIP.Shared.Tracks

theorem offset :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open BoxGrid Subdivision Switch in
    ∀ {R : Type} [Fintype R] (v : R → ℕ) (d : ℕ),
      ∃ t : R → ℕ, (∀ i, 1 ≤ t i ∧ t i ≤ 1 + Fintype.card R * d) ∧
        Spaced (fun i ↦ v i + t i) d := by
  intro R _ v d
  let idx (i : R) := ((Fintype.equivFin R) i).val
  let before (i j : R) := v i < v j ∨ (v i = v j ∧ idx i < idx j)
  let pred (i : R) := {j | before j i}
  let t (i : R) := 1 + (pred i).ncard * d
  have step (i j) (h : before i j) : v i + t i + d ≤ v j + t j := by
    have sub : pred i ⊂ pred j := by
      constructor
      · intro k hk
        change before k j
        change before k i at hk
        unfold before at *
        omega
      intro le
      have loop : before i i := le h
      simp [before] at loop
    have gap := Nat.mul_le_mul_right d (show (pred i).ncard + 1 ≤ (pred j).ncard from
      Set.ncard_lt_ncard sub)
    rw [Nat.succ_mul] at gap
    unfold t before at *
    omega
  refine ⟨t,?_,?_⟩
  · intro i
    have bound : (pred i).ncard ≤ Fintype.card R := by
      rw [← Nat.card_eq_fintype_card]
      exact Set.ncard_le_card _
    exact ⟨Nat.le_add_right ..,Nat.add_le_add_left (Nat.mul_le_mul_right d bound) _⟩
  intro i j ne
  have diff : idx i ≠ idx j := fun h ↦ ne ((Fintype.equivFin R).injective (Fin.ext h))
  have cmp : before i j ∨ before j i := by unfold before; omega
  exact cmp.imp (step i j) (step j i)

end GroupOptimization.DeltaModularIP.Shared.Tracks

/-! # Collapsing the periphery of a rectangular mesh -/

namespace GroupOptimization.DeltaModularIP.Shared.Tracks

private theorem trimBands (m n d : ℕ) (h : 2*d ≤ m) :
    Bands m n (m - 2*d) (fun x _ ↦ min (m - 2*d) (x - d)) := by
  constructor
  · intro x hx x' hx' y hy le
    omega
  · intro x hx y hy
    exact min_le_left _ _
  · intro i hi y hy
    exact ⟨i + d, by omega, by omega⟩
  · intro i hi y hy
    exact ⟨i + d, by omega, by omega⟩

theorem trim :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations BoxGrid Subdivision Switch in
    open Wall in
    ∀ {E V R : Type} (a z : E → V) (m n d : ℕ) (S : Set V)
      (x : R → V) (u v : R → ℕ), 2*d ≤ m → 2*d ≤ n →
      (∀ i, d ≤ u i ∧ u i + 1 + d ≤ m ∧ d ≤ v i ∧ v i + d ≤ n) →
      SafePlaced a z m n d S x u v →
        SafePlaced a z (m - 2*d) (n - 2*d) 0 S x (fun i ↦ u i - d) (fun i ↦ v i - d) := by
  intro E V R a z m n d S x u v hm hn bounds placed
  obtain ⟨F, mesh, fixed, move, outer⟩ := placed
  let clip (s : ℕ × ℕ) := (min (m - 2*d) (s.1 - d), min (n - 2*d) (s.2 - d))
  refine ⟨fun b ↦ clip ∘ F b, ?_, fun b y hy ↦ congrArg clip (fixed b y hy), ?_, ?_⟩
  · intro b
    have cols := coarsen a z m n _ _ _ _ (mesh b) (trimBands m n d hm)
    have rows := coarsen a z n _ _ _ _ _ (reverse a z _ _ _ _ cols) (trimBands n _ d hn)
    exact reverse a z _ _ _ _ rows
  · intro b i
    have limits := bounds i
    simp only [Function.comp_apply, move, clip, Prod.mk.injEq]
    split_ifs <;> omega
  intro b y hy
  have near := outer b y hy
  simp only [Function.comp_apply, Periphery, clip] at near ⊢
  omega

end GroupOptimization.DeltaModularIP.Shared.Tracks

/-! # Local offsets place arbitrary separated pairs at distinct heights -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Tracks

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations BoxGrid Subdivision Switch

variable {E V W R J I : Type} {a z : E → V} {X Y : V → ℕ}
    {m n p k h d s t : ℕ} {f : ℕ → ℕ → ℕ} {u v : R → ℕ}

theorem measuredHeights :
    open Wall in
    ∀ {R : Type} [Fintype R] (h m n p d : ℕ) (u v : R → ℕ), Fintype.card R ≤ h →
      8*(p+peak h d)+4 ≤ n →
      (∀ i, 8*(peak h d+1) ≤ v i ∧ v i + 8*(peak h d+1) ≤ 8*p) →
      Spread u v (peak h d + 2) →
        ∃ f w, Bands n m p f ∧ (∃ g, slope (peak h d) g ∧ f = band p (peak h d) g) ∧ Spaced w d ∧
        ∀ i, 0 < w i ∧ w i ≤ p ∧
          ∀ x y, within 1 x y (u i) (v i) → f y x = w i := by
  intro R _ h m n p d u v size room deep sep
  obtain ⟨t,bound,gaps⟩ := offset (fun i ↦ v i / 8) d
  let b := peak h d
  let r (i) := 8 * (v i / 8 + t i) + 3 - v i
  have lim (i) : 0 < r i ∧ r i ≤ b := by
    have ht := bound i
    have le := Nat.mul_le_mul_right d size
    dsimp [r,b,peak]
    omega
  have swap : Spread v u (b+2) := fun i j h ↦ sep i j ⟨h.2,h.1⟩
  obtain ⟨f,slow,top,near,_⟩ := tents b v u r swap lim
  let c : R → Bool := fun _ ↦ true
  refine ⟨band p b (f c),fun i ↦ v i / 8 + t i - b,bandGrid n m p b _ room (slow c),⟨_,slow c,rfl⟩,?_,?_⟩
  · intro i j ne
    have ei : 8*(b+1) ≤ v i := (deep i).1
    have ej : 8*(b+1) ≤ v j := (deep j).1
    have g := gaps i j ne
    dsimp [Gap] at *
    omega
  intro i
  dsimp only
  have ei : 8*(b+1) ≤ v i ∧ v i + 8*(b+1) ≤ 8*p := deep i
  have ht := lim i
  dsimp [r] at ht
  refine ⟨by omega,by omega,?_⟩
  intro x y near
  have hi : f c (v i) (u i) = r i := top c i
  have sl := (slow c).2 y x (v i) (u i) ⟨near.2,near.1⟩
  dsimp [within,close] at near
  dsimp [close] at sl
  dsimp only [r] at hi
  unfold band
  omega

end GroupOptimization.DeltaModularIP.Shared.Tracks

end

/-! # Lifting an assignment of two adjacent columns to a common height -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Tracks

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations BoxGrid Subdivision Switch

variable {E V W R J I : Type} {a z : E → V} {X Y : V → ℕ}
    {m n p k h d s t : ℕ} {f : ℕ → ℕ → ℕ} {u v : R → ℕ}

open Wall

variable {r : ℕ} {P Q : Site r} {D : Link r → ℕ}

variable {x : R → Mark D} {T : Set (Mark D)}

theorem raise :
    ∀ {R : Type} (r : ℕ) (D : Link r → ℕ) (x : R → Mark D)
      (X : (R → Bool) → Site r → ℕ) (f : ℕ → ℕ → ℕ) (w : R → ℕ),
      MatchEnds (lo r) (hi r) D x X (fun i b ↦ leftSlot (owner D (x i)) + if b then 0 else 1) →
      (∀ i u v, within 1 u v (leftSlot (owner D (x i))) (height (owner D (x i))) → f v u = w i) →
      MatchEnds (lo r) (hi r) D x (fun b P ↦ (X b P, f (height P) (X b P)))
        (fun i b ↦ (leftSlot (owner D (x i)) + if b then 0 else 1,w i)) := by
  rintro R r D x X f w ⟨fixed,sites,steps⟩ level
  have assign (b i P) (near : close 1 (height P) (height (owner D (x i))))
      (c : Bool) (eq : X b P = leftSlot (owner D (x i)) + if c then 0 else 1) :
      (X b P, f (height P) (X b P)) =
        (leftSlot (owner D (x i)) + if c then 0 else 1,w i) := by
    refine Prod.ext eq (level i (X b P) (height P) ⟨?_,near⟩)
    rw [eq]
    split <;> unfold close <;> omega
  refine ⟨?_,?_,?_⟩
  · intro b P h
    dsimp only
    rw [fixed b P h]
  · intro b i P eq
    refine assign b i P ?_ (b i) (sites b i P eq)
    rw [eq]
    change close 1 (height P) (height P)
    unfold close
    omega
  intro b i e j eq
  have same : owner D (x i) = lo r e := by rw [eq]; rfl
  have bot : close 1 (height (lo r e)) (height (owner D (x i))) := by
    rw [same]
    unfold close
    omega
  have top : close 1 (height (hi r e)) (height (owner D (x i))) := by
    rw [same]
    have step := (wallSteps r _ _).mp ⟨e,rfl,rfl⟩
    unfold close height
    omega
  rcases steps b i e j eq with ⟨h,k⟩|⟨h,k⟩
  · exact Or.inl ⟨assign b i _ bot false h,assign b i _ top true k⟩
  exact Or.inr ⟨assign b i _ bot true h,assign b i _ top false k⟩

end GroupOptimization.DeltaModularIP.Shared.Tracks

end

/-! # Pulling connected sets and meshes through a graph contraction -/

namespace GroupOptimization.DeltaModularIP.Shared.Tracks

open BoxGrid Relations

theorem liftParts :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Subdivision Switch in
    ∀ {V E W I : Type} (a z : E → V) (l r : I → W) (p : V → W),
      Collapse a z l r p →
        (∀ S : Set W, Tied l r S → Tied a z (p ⁻¹' S)) ∧
        (∀ S T : Set W, Bridge l r S T → Bridge a z (p ⁻¹' S) (p ⁻¹' T)) := by
  rintro V E W I a z l r p ⟨onto,cells,edges⟩
  have crossing (i : I) : ∃ e, (p (a e) = l i ∧ p (z e) = r i) ∨
      (p (a e) = r i ∧ p (z e) = l i) := edges i
  constructor
  · intro S tied x along u hu v hv
    choose rep back using onto
    let y : Bits W := x ∘ rep
    have value (s : W) (hs : s ∈ S) (b : V) (eq : p b = s) : x b = y s := by
      refine cells s x ?_ b eq _ (back s)
      intro e ha hz
      exact along e ((show p (a e) = s from ha).symm ▸ hs : p (a e) ∈ S)
        ((show p (z e) = s from hz).symm ▸ hs : p (z e) ∈ S)
    rw [value _ hu u rfl,value _ hv v rfl]
    refine tied y ?_ _ hu _ hv
    intro i hl hr
    obtain ⟨e,⟨h,k⟩|⟨h,k⟩⟩ := crossing i
    · rw [← value _ hl _ h,← value _ hr _ k]
      exact along e (show p (a e) ∈ S by rwa [h]) (show p (z e) ∈ S by rwa [k])
    rw [← value _ hr _ h,← value _ hl _ k]
    exact (along e (show p (a e) ∈ S by rwa [h]) (show p (z e) ∈ S by rwa [k])).symm
  rintro S T ⟨i,h⟩
  obtain ⟨e,⟨u,v⟩|⟨u,v⟩⟩ := crossing i
  · exact ⟨e,by simp only [Set.mem_preimage,u,v]; exact h⟩
  refine ⟨e,?_⟩
  simp only [Set.mem_preimage,u,v]
  exact h.elim (fun a ↦ .inr a.symm) (fun b ↦ .inl b.symm)

theorem liftMesh :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Subdivision Switch in
    ∀ {V E W I : Type} (a z : E → V) (l r : I → W) (p : V → W)
      (m n : ℕ) (X Y : W → ℕ), Collapse a z l r p → Mesh l r m n X Y →
        Mesh a z m n (X ∘ p) (Y ∘ p) := by
  intro V E W I a z l r p m n X Y collapse mesh
  obtain ⟨tied,bridge⟩ := liftParts a z l r p collapse
  refine ⟨fun v ↦ mesh.bound (p v),?_,fun i hi j hj ↦ tied _ (mesh.tied i hi j hj),
    fun i hi j hj ↦ bridge _ _ (mesh.across i hi j hj),
    fun i hi j hj ↦ bridge _ _ (mesh.along i hi j hj)⟩
  intro i hi j hj
  obtain ⟨w,hw⟩ := mesh.full i hi j hj
  obtain ⟨v,rfl⟩ := collapse.1 w
  exact ⟨v,hw⟩

end GroupOptimization.DeltaModularIP.Shared.Tracks

/-! # Steering movable slots to their assigned lanes -/

namespace GroupOptimization.DeltaModularIP.Shared.Tracks

theorem joinLanes :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations BoxGrid Subdivision Switch in
    open Wall in
    ∀ {E V R J : Type} [Fintype R] [Fintype J] (a z : E → V) (m n : ℕ)
      (x : R → V) (g : R → J) (u v : R → ℕ), 0 < n → 2*Fintype.card J ≤ m →
      (∀ i, 2*Fintype.card J ≤ u i ∧ u i + 2*Fintype.card J ≤ m ∧ 0 < v i ∧ v i ≤ n) →
      Spaced v (4*Fintype.card J + 2) → Placed a z m n x u v → Movable a z x g := by
  intro E V R J _ _ a z m n x g u v hn hm bounds spaced placed
  obtain ⟨F, mesh, fixed, move⟩ := placed
  have target (i : R) : 2 * Fintype.card J ≤ u i ∧ u i + 2 * Fintype.card J ≤ m ∧
      v i ≤ n ∧ lane (g i) < 2 * Fintype.card J := by
    refine ⟨(bounds i).1, (bounds i).2.1, (bounds i).2.2.2, ?_⟩
    unfold lane
    have lt := ((Fintype.equivFin J) (g i)).isLt
    omega
  obtain ⟨f, bands, hit⟩ := steer m n (2 * Fintype.card J) u v (fun i ↦ lane (g i)) hm
    target (by rw [show 2 * (2 * Fintype.card J) = 4 * Fintype.card J by omega]; exact spaced)
  let label (s : ℕ × ℕ) : Option J := bridgeTo (f s.1 s.2) s.2
  refine ⟨label ∘ F (fun _ ↦ false), ?_⟩
  intro b
  have small := coarsen a z m n _ _ _ f (mesh b) bands
  obtain ⟨star, ends⟩ := teeth (J := J) a z n _ _ small hn
  refine ⟨label ∘ F b, star, fun y hy ↦ congrArg label (fixed b y hy), ?_⟩
  intro i
  have atLane := ends (g i) (v i) (bounds i).2.2.1
  rw [Function.comp_apply, move]
  cases bit : b i
  · simpa only [label, Bool.false_eq_true, ↓reduceIte, (hit i).2] using atLane.2
  · simpa only [label, ↓reduceIte, Nat.add_zero, (hit i).1] using atLane.1

end GroupOptimization.DeltaModularIP.Shared.Tracks

/-! # Descending stars and independent switches through a ground contraction -/

namespace GroupOptimization.DeltaModularIP.Shared.Tracks

open BoxGrid Switch Function

theorem dropStar :
    open Finset Matrix Module Binary Cap Saturation in
    open scoped Classical in
    open Relations Subdivision in
    open Wall in
    ∀ {E V F W J : Type} (a z : E → V) (q : V → W) (l r : F → W) (t : W → Option J),
      Surjective q → QuotientGraph a z q l r → Star a z (t ∘ q) → Star l r t := by
  intro E V F W J a z q l r t onto graph star
  refine ⟨fun j ↦ ?_,?_,?_⟩
  · obtain ⟨v,hv⟩ := star.1 j
    exact ⟨q v,hv⟩
  · intro j w flat u hu v hv
    obtain ⟨u,rfl⟩ := onto u
    obtain ⟨v,rfl⟩ := onto v
    refine star.2.1 j (w ∘ q) ?_ u hu v hv
    intro e ha hz
    change q (a e) ∈ t ⁻¹' {j} at ha
    change q (z e) ∈ t ⁻¹' {j} at hz
    change w (q (a e)) = w (q (z e))
    by_cases same : q (a e) = q (z e)
    · rw [same]
    obtain ⟨i,⟨left,right⟩|⟨left,right⟩⟩ := graph.2.2 e same
    · rw [left,right]
      exact flat i (left ▸ ha) (right ▸ hz)
    rw [left,right]
    exact (flat i (right ▸ hz) (left ▸ ha)).symm
  intro j
  obtain ⟨e,hit⟩ := star.2.2 j
  change (t (q (a e)) = some j ∧ t (q (z e)) = none) ∨
    (t (q (a e)) = none ∧ t (q (z e)) = some j) at hit
  have diff : q (a e) ≠ q (z e) := by
    intro eq
    rw [eq] at hit
    rcases hit with ⟨h,k⟩|⟨k,h⟩ <;> exact Option.some_ne_none _ (h.symm.trans k)
  obtain ⟨i,⟨left,right⟩|⟨left,right⟩⟩ := graph.2.2 e diff
  · rw [left,right] at hit
    exact ⟨i,hit⟩
  rw [left,right] at hit
  exact ⟨i,hit.elim (fun h ↦ .inr h.symm) (fun h ↦ .inl h.symm)⟩

theorem dropGuard :
    open Finset Matrix Module Binary Cap Saturation in
    open scoped Classical in
    open Relations Subdivision in
    open Wall in
    ∀ {E V F W : Type} (a z : E → V) (q : V → W) (l r : F → W) (X S : Set V) (o : W)
      (h : ℕ), Shrink q S o → QuotientGraph a z q l r → Disjoint X S →
      Guard a z X S h → Mobile l r (q '' X) h := by
  intro E V F W a z q l r X S o h shrink graph dis guard R J _ _ size x g inj sub
  obtain ⟨p,back⟩ := shrink.1.hasRightInverse
  have inside : Set.range (p ∘ x) ⊆ X := by
    rintro _ ⟨i,rfl⟩
    obtain ⟨v,hv,eq⟩ := sub (Set.mem_range_self i)
    have off : v ∈ Sᶜ := Set.disjoint_left.mp dis hv
    have same := shrink.2.2 v off (p (x i)) ((back _).trans eq.symm)
    rwa [Function.comp_apply,same]
  obtain ⟨t,move⟩ := guard size (p ∘ x) g (back.injective.comp inj) inside
  refine ⟨t ∘ p,fun b ↦ ?_⟩
  obtain ⟨u,star,ground,fixed,chosen⟩ := move b
  have lift : (u ∘ p) ∘ q = u := by
    funext v
    change u (p (q v)) = u v
    by_cases hv : v ∈ S
    · have hp := (shrink.2.1 _).mp ((back _).trans ((shrink.2.1 v).mpr hv))
      rw [ground _ hp,ground _ hv]
    rw [shrink.2.2 v hv _ (back _)]
  refine ⟨u ∘ p,dropStar a z q l r _ shrink.1 graph (by rw [lift]; exact star),?_,chosen⟩
  intro v off
  apply fixed
  rintro ⟨i,eq⟩
  exact off ⟨i,back.injective eq⟩

end GroupOptimization.DeltaModularIP.Shared.Tracks

/-! # Suppressing loops and parallel edges of a quotient graph -/

namespace GroupOptimization.DeltaModularIP.Shared.Tracks

open scoped Classical

/-- Index the surviving edges by unordered endpoint pairs. A representative
of each pair supplies the orientation and an edge of the original graph. -/
theorem simplify :
    open Finset Matrix Module Binary Function Cap Saturation in
    open Relations BoxGrid Subdivision Switch in
    open Wall in
    ∀ {E V W : Type} [Fintype E] (a z : E → V) (q : V → W),
      ∃ (F : Type) (_ : Fintype F) (l r : F → W), QuotientGraph a z q l r := by
  intro E V W _ a z q
  let A := {e : E | q (a e) ≠ q (z e)}
  let endpoints : A → Sym2 W := fun e ↦ s(q (a e), q (z e))
  let F := ↥(Set.range endpoints)
  have rep (i : F) : ∃ e : A, endpoints e = i.val := i.property
  choose e hit using rep
  let l : F → W := fun i ↦ q (a (e i))
  let r : F → W := fun i ↦ q (z (e i))
  refine ⟨F,inferInstance,l,r,⟨fun i ↦ (e i).property,?_⟩,?_,?_⟩
  · intro i j eq
    apply Subtype.ext
    rw [← hit i,← hit j]
    exact Sym2.eq_iff.mpr eq
  · exact fun i ↦ ⟨e i,Or.inl ⟨rfl,rfl⟩⟩
  intro t ne
  let i : F := ⟨endpoints ⟨t,ne⟩,Set.mem_range_self _⟩
  exact ⟨i,Sym2.eq_iff.mp (hit i).symm⟩

end GroupOptimization.DeltaModularIP.Shared.Tracks

/-! # Pulling a strip coloring back over subdivided edges -/

namespace GroupOptimization.DeltaModularIP.Shared.Tracks

open Subdivision

/-- Only the selected step can have distinct images, and it retains the
orientation of the original edge. -/
theorem pullEdges :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations BoxGrid Switch in
    ∀ {E V : Type} (a z : E → V) (D : E → ℕ) (c : (i : E) → Fin (D i + 1)) (e : Steps D),
      let p := pull a z D c
      p (source a D e) = p (target z D e) ∨
        (p (source a D e) = a e.1 ∧ p (target z D e) = z e.1) := by
  rintro E V a z D c ⟨i,j⟩
  have left : pull a z D c (source a D ⟨i,j⟩) = if j ≤ c i then a i else z i := by
    cases j using Fin.cases <;> simp [source,pull,Fin.le_def]
  have right : pull a z D c (target z D ⟨i,j⟩) = if j < c i then a i else z i := by
    cases j using Fin.lastCases with
    | last => simp [target,pull,not_lt_of_ge (Fin.le_last (c i))]
    | cast j => simp [target,pull,Fin.lt_def]
  dsimp only
  rw [left,right]
  rcases lt_trichotomy j (c i) with lt | eq | gt
  · exact .inl ((ite_eq_left lt.le).trans (ite_eq_left lt).symm)
  · exact .inr ⟨ite_eq_left eq.le,ite_eq_right eq.ge.not_gt⟩
  exact .inl ((ite_eq_right gt.not_ge).trans (ite_eq_right gt.le.not_gt).symm)

theorem pullPaint :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations BoxGrid Switch in
    ∀ {E V J : Type} (a z : E → V) (D : E → ℕ) (c : (i : E) → Fin (D i + 1)) (S : Set V)
      (t : V → Option (PairIndex J)), Paint a z S t →
        Paint (source a D) (target z D) (pull a z D c ⁻¹' S) (t ∘ pull a z D c) := by
  intro E V J a z D c S t paint
  have collapse := pullCollapse a z D c
  obtain ⟨tied,bridge⟩ := liftParts _ _ _ _ _ collapse
  refine ⟨?_,fun i ↦ tied _ (paint.tied i),fun i ↦ bridge _ _ (paint.attach i),
    fun i ↦ bridge _ _ (paint.pairs i),?_,?_⟩
  · intro i
    obtain ⟨v,hv⟩ := paint.used i
    exact ⟨Sum.inl v,hv⟩
  · intro e h k
    simp only [Set.mem_preimage,Function.comp_apply] at h k ⊢
    rcases pullEdges a z D c e with eq | ⟨left,right⟩
    · exact (k (eq ▸ h)).elim
    rw [left] at h ⊢
    rw [right] at k
    exact paint.outside e.1 h k
  intro e h k
  simp only [Set.mem_preimage,Function.comp_apply] at h k ⊢
  rcases pullEdges a z D c e with eq | ⟨left,right⟩
  · exact (k (eq.symm ▸ h)).elim
  rw [right] at h ⊢
  rw [left] at k
  exact paint.back e.1 h k

end GroupOptimization.DeltaModularIP.Shared.Tracks

/-! # Folding a painted exterior to the ground vertex -/

namespace GroupOptimization.DeltaModularIP.Shared.Tracks

open Switch Relations
open scoped Classical

theorem paintedBorder_of_graph (graph : (
    open Finset Matrix Module Binary Function Cap Saturation in
    open BoxGrid Subdivision in
    open Wall in
    ∀ {E F V W J : Type} (a z : E → V) (l r : F → W) (o : W) (S : Set V) (q : V → W)
      (c : V → Option (PairIndex J)), Shrink q S o → QuotientGraph a z q l r →
      Paint a z S c → Model a z (foot J l o) (tip J r) (color S q c))) :
    open Finset Matrix Module Binary Function Cap Saturation in
    open BoxGrid Subdivision in
    open Wall in
    ∀ {E V J : Type} [Fintype E] [Fintype V] (a z : E → V) (X S : Set V)
      (x : PairIndex J → V) (h : ℕ), Disjoint X S → Guard a z X S h →
      Painted a z S x → Border a z X x h := by
  rintro E V J _ _ a z X S x h dis guard ⟨sub,c,paint,fixed,chosen⟩
  let W := Option {v : V // v ∉ S}
  let q : V → W := fun v ↦ if h : v ∈ S then none else some ⟨v,h⟩
  have shrink : Shrink q S none := by
    refine ⟨?_,?_,?_⟩
    · rintro (_|v)
      · obtain ⟨v,hv,_⟩ := (paint (fun _ ↦ false)).used none
        exact ⟨v,by simp [q,hv]⟩
      exact ⟨v.val,by simp [q,v.property]⟩
    · intro v
      by_cases hv : v ∈ S <;> simp [q,hv]
    intro v hv u eq
    change v ∉ S at hv
    by_cases hu : u ∈ S
    · simp [q,hv,hu] at eq
    simp only [q,dite_eq_right hv,dite_eq_right hu] at eq
    exact congrArg Subtype.val (Option.some.inj eq)
  obtain ⟨F,fin,l,r,quot⟩ := simplify a z q
  let bits (b : Bits (PairIndex J)) := fun i ↦ decide (b i ≠ 0)
  let u := fun b ↦ color S q (c (bits b))
  refine ⟨F,W,fin,inferInstance,l,r,none,q,u,?_,
    dropGuard a z q l r X S none h shrink quot dis guard,?_,?_,?_,?_⟩
  · exact fun v hv ↦ shrink.2.2 v (Set.disjoint_left.mp dis hv)
  · exact fun b ↦ graph a z l r none S q _ shrink quot (paint (bits b))
  · intro b
    funext v
    by_cases hv : v ∈ S
    · cases eq : c (bits b) v <;> simp [u,color,hv,eq,fold,(shrink.2.1 v).mpr hv]
    simp [u,color,hv,fold]
  · intro b v off
    simp only [u,color,fixed _ v off]
  intro b i
  have inside := sub (Set.mem_range_self i)
  by_cases bit : b i = 0 <;>
    simp [u,color,inside,chosen,bits,bit,(shrink.2.1 _).mpr inside]

end GroupOptimization.DeltaModularIP.Shared.Tracks

/-! # A strip scheme from a painted exterior -/

namespace GroupOptimization.DeltaModularIP.Shared.Tracks

theorem paintedBorder :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations BoxGrid Subdivision Switch in
    open Wall in
    ∀ {E V J : Type} [Fintype E] [Fintype V] (a z : E → V) (X S : Set V)
      (x : PairIndex J → V) (h : ℕ), Disjoint X S → Guard a z X S h →
      Painted a z S x → Border a z X x h := paintedBorder_of_graph stripGraph

end GroupOptimization.DeltaModularIP.Shared.Tracks

/-! # Lifting a painted strip to the subdivision -/

namespace GroupOptimization.DeltaModularIP.Shared.Tracks

theorem liftPaint :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations BoxGrid Subdivision Switch in
    ∀ {E V J : Type} (a z : E → V) (D : E → ℕ) (S : Set V) (x : PairIndex J → Nodes V D),
      Isolated a z D x → SitePaint a z D S x →
      ∃ c : (e : E) → Fin (D e + 1), Painted (source a D) (target z D) (pull a z D c ⁻¹' S) x := liftPaint_of_pull pullPaint

end GroupOptimization.DeltaModularIP.Shared.Tracks
