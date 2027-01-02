import GroupOptimization.DeltaModularIP.Shared.Arcs.Level
import GroupOptimization.DeltaModularIP.Shared.Interior.Stars
import GroupOptimization.DeltaModularIP.Shared.Rails.Center

/-! # Contracting an interval on a side of the grid -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.RailGrid

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Grid SquareTest Records Arcs

variable {I J K X Y E M F R C S T W V : Type}
    {d h k m n p r s t l b : ℕ}

def openSpan (a b : Rim n) := rimCell '' Set.Ioo (min a b) (max a b)
def closedSpan (a b : Rim n) := rimCell '' Set.Icc (min a b) (max a b)

def cable (a b : Rim n) (S : Set (Vertex n)) :=
  NextTo (insert (rimCell (min a b)) S) (rimCell (min a b)) (rimCell (max a b))

end GroupOptimization.DeltaModularIP.Shared.RailGrid

end

/-! # Intervals of perimeter slots and their grid vertices -/

namespace GroupOptimization.DeltaModularIP.Shared.RailGrid

open Grid SquareTest Records Arcs

variable {n h : ℕ} {a b c : Rim n}

private theorem base_safe (i : Rim n) : safe 0 i :=
  ⟨Nat.zero_le _, Nat.le_of_lt_succ (pos i).isLt⟩

private theorem side_slot (i : Rim n) : slot (side i) (pos i) = i :=
  finProdFinEquiv.apply_symm_apply _

private theorem index (i : Rim n) :
    i.val = (side i).val * (n+1) + (pos i).val := by
  simpa only [side_slot] using (rimLabels.2 (side i) (pos i)).2.2

private theorem pin {S : Set (Vertex n)} (le : a ≤ b)
    (sub : ∀ i ∈ Set.Icc a b, rimCell i ∈ S) (x : Relations.Bits (Vertex n))
    (flatS : flat S x) : x (rimCell a) = x (rimCell b) := by
  have inc : band a b 0 ⊆ S := by
    rintro _ ⟨i,hi,_,rfl⟩
    rw [ground]
    exact sub i hi
  rw [← ground, ← ground]
  exact level le (base_safe a) (base_safe b) x (fun e l r ↦ flatS e (inc l) (inc r))

private theorem predecessor (lt : a < b) (same : side a = side b) :
    ∃ i, a ≤ i ∧ i < b ∧ adjacent (rimCell i) (rimCell b) := by
  have ha := index a
  rw [same] at ha
  have hb := index b
  rw [Fin.lt_def] at lt
  have less : (pos a).val < (pos b).val := by omega
  let k : Fin (n+1) := ⟨(pos b).val - 1, by omega⟩
  have step : k.val + 1 = (pos b).val := by simp [k]; omega
  have hi := (rimLabels.2 (side b) k).2.2
  refine ⟨slot (side b) k, Fin.le_def.mpr (by omega), Fin.lt_def.mpr (by omega), ?_⟩
  simpa only [ground, side_slot] using LevelProof.along (side b) k (pos b) 0 step

theorem sideLink :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations in
    ∀ {n : ℕ} {a b : Rim n}, a ≠ b → side a = side b → cable a b (openSpan a b) := by
  intro n a b ne same
  have lt : min a b < max a b := by
    rcases ne.lt_or_gt with h | h <;> simp [h, h.le]
  have sides : side (min a b) = side (max a b) := by
    rcases le_total a b with h | h
    · rwa [min_eq_left h, max_eq_right h]
    · rw [min_eq_right h, max_eq_left h, same]
  obtain ⟨i,le,ib,step⟩ := predecessor lt sides
  have sub : ∀ j ∈ Set.Icc (min a b) i,
      rimCell j ∈ insert (rimCell (min a b)) (openSpan a b) := by
    rintro j ⟨lj,ji⟩
    rcases lj.eq_or_lt with rfl | left
    · exact Set.mem_insert _ _
    · exact .inr ⟨j,⟨left,ji.trans_lt ib⟩,rfl⟩
  exact ⟨rimCell i, sub i ⟨le,le_rfl⟩, step, pin le sub⟩

theorem sidePin :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations in
    ∀ {n : ℕ} {a b : Rim n}, side a = side b →
      ∀ x, flat (closedSpan a b) x → x (rimCell a) = x (rimCell b) := by
  intro n a b _ x h
  have eq := pin (show min a b ≤ max a b from min_le_max) (S := closedSpan a b)
    (fun i hi ↦ ⟨i,hi,rfl⟩) x h
  rcases le_total a b with le | le
  · rwa [min_eq_left le, max_eq_right le] at eq
  · rw [min_eq_right le, max_eq_left le] at eq
    exact eq.symm

private theorem monotone_side : Monotone (side (n := n)) := by
  intro a b le
  by_contra! gt
  have bound := Nat.mul_le_mul_right (n+1) (show (side b).val + 1 ≤ (side a).val from gt)
  rw [Nat.add_mul, one_mul] at bound
  have ha := index a
  have hb := index b
  rw [Fin.le_def] at le
  omega

private theorem middle (same : side a = side b) (ha : safe h a) (hb : safe h b)
    (le : a ≤ c) (ge : c ≤ b) : safe h c := by
  have sc : side c = side b := le_antisymm (monotone_side ge) (same ▸ monotone_side le)
  have la := index a
  have lb := index b
  have lc := index c
  rw [same] at la
  rw [sc] at lc
  rw [Fin.le_def] at le ge
  unfold safe at *
  omega

theorem betweenSlots :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations in
    ∀ {n h : ℕ} {a b c : Rim n}, side a = side b → safe h a → safe h b →
      c ∈ Set.Icc (min a b) (max a b) → safe h c := by
  intro n h a b c same ha hb mem
  rcases le_total a b with le | le
  · rw [min_eq_left le, max_eq_right le] at mem
    exact middle same ha hb mem.1 mem.2
  · rw [min_eq_right le, max_eq_left le] at mem
    exact middle same.symm hb ha mem.1 mem.2

theorem safeInj :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations in
    ∀ {n : ℕ} {a b : Rim n}, safe 1 a → rimCell a = rimCell b → a = b := by
  intro n a b ha eq
  rw [← ground, ← ground] at eq
  exact (depth (base_safe a) (base_safe b) eq).2 ha

end GroupOptimization.DeltaModularIP.Shared.RailGrid

/-! # The two rails and the nested rungs -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.RailGrid

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Grid SquareTest Records Arcs

variable {I J K X Y E M F R C S T W V : Type}
    {d h k m n p r s t l b : ℕ}

abbrev Node (p : ℕ) := Fin p × Bool × Fin 3
abbrev Rail (p : ℕ) := Fin p × Bool × Fin 2
abbrev Rung (p : ℕ) := Fin p × Fin 3
abbrev Joint (p : ℕ) := Rail p ⊕ Rung p

def endpoint (i : Rung p) (b : Bool) : Node p := (i.1,b,i.2)

def nose (e : Rail p) (t : Bool) : Node p :=
  (e.1,e.2.1,if t then e.2.2.succ else e.2.2.castSucc)

def terminal : Joint p → Bool → Node p := Sum.elim nose endpoint

def ord (i : Rung p) := finProdFinEquiv i

def region (a b : Rim n) := Set.Icc (min a b) (max a b)

def railRange (f : Node p → Rim n) (e : Rail p) :=
  region (f (nose e false)) (f (nose e true))

def pinRange (g : F → Bool → Rim n) (i : F) := region (g i false) (g i true)

structure Lines (f : Node p → Rim n) (dir : Bool) : Prop where
  margin : ∀ i, safe (p*3+1) (f i)
  sideEq : ∀ i b x y, side (f (i,b,x)) = side (f (i,b,y))
  order : ∀ b i j, ord i < ord j →
    Rails.before (if b then !dir else dir) (f (endpoint i b)) (f (endpoint j b))
  split : (∀ i j, f (endpoint i false) < f (endpoint j true)) ∨
    ∀ i j, f (endpoint i true) < f (endpoint j false)

structure Pins (f : Node p → Rim n) (g : F → Bool → Rim n) : Prop where
  margin : ∀ i x, safe 1 (g i x)
  sideEq : ∀ i, side (g i false) = side (g i true)
  distinct : ∀ i j, i ≠ j → Disjoint (pinRange g i) (pinRange g j)
  avoid : ∀ i e, Disjoint (pinRange g i) (railRange f e)

def tunnel (f : Node p → Rim n) (e : Rail p) := openSpan (f (nose e false)) (f (nose e true))

def slotSet (g : F → Bool → Rim n) (i : F) := closedSpan (g i false) (g i true)

structure Surface (f : Node p → Rim n) (g : F → Bool → Rim n) : Prop where
  nodes : Injective (rimCell ∘ f)
  rails : ∀ i j, i ≠ j → Disjoint (tunnel f i) (tunnel f j)
  ends : ∀ i j, rimCell (f j) ∉ tunnel f i
  apart : ∀ i j, i ≠ j → Disjoint (slotSet g i) (slotSet g j)
  off : ∀ i j, rimCell (f j) ∉ slotSet g i
  avoid : ∀ i j, Disjoint (slotSet g i) (tunnel f j)

end GroupOptimization.DeltaModularIP.Shared.RailGrid

end

/-! # Transferring prescribed potentials to the grid -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.RailGrid

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Grid SquareTest Records Arcs

variable {I J K X Y E M F R C S T W V : Type}
    {d h k m n p r s t l b : ℕ}

structure Drawing (f : Node p → Rim n) (g : F → Bool → Rim n)
    (w : Joint p → Set (Vertex n)) : Prop where
  nodes : Injective (rimCell ∘ f)
  links : ∀ i, cable (f (terminal i false)) (f (terminal i true)) (w i)
  openApart : ∀ i j, i ≠ j → Disjoint (w i) (w j)
  clear : ∀ i j, rimCell (f j) ∉ w i
  apart : ∀ i j, i ≠ j → Disjoint (slotSet g i) (slotSet g j)
  off : ∀ i j, rimCell (f j) ∉ slotSet g i
  avoid : ∀ i j, Disjoint (slotSet g i) (w j)
  sideEq : ∀ i, side (g i false) = side (g i true)

def quiet (A : Set (Edge n)) (x : Bits (Vertex n)) :=
  ∀ e ∈ A, difference n x e = 0

def network (f : Node p → Rim n) (g : F → Bool → Rim n) :=
  ∃ (A : Set (Edge n)) (j : Joint p → Edge n),
    (∀ x, quiet A x →
      (∀ i, x (rimCell (g i false)) = x (rimCell (g i true))) ∧
      ∀ e, difference n x (j e) = x (rimCell (f (terminal e false))) +
        x (rimCell (f (terminal e true)))) ∧
    ∀ (y : Bits (Node p)) (z : Bits F), ∃ x, quiet A x ∧
      (∀ i, x (rimCell (f i)) = y i) ∧ ∀ i b, x (rimCell (g i b)) = z i

end GroupOptimization.DeltaModularIP.Shared.RailGrid

end

/-! # Disjoint intervals on the boundary of the grid -/

namespace GroupOptimization.DeltaModularIP.Shared.RailGrid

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

theorem boundaryOf (betweenSlots : (
    open Finset Matrix Module Binary Cap Saturation in
    open scoped Classical in
    open Relations Grid Arcs in
    ∀ {n h : ℕ} {a b c : Rim n}, side a = side b → safe h a → safe h b →
      c ∈ Set.Icc (min a b) (max a b) → safe h c)) (safeInj : (
    open Finset Matrix Module Binary Cap Saturation in
    open scoped Classical in
    open Relations Grid Arcs in
    ∀ {n : ℕ} {a b : Rim n}, safe 1 a → rimCell a = rimCell b → a = b)) :
    open Finset Matrix Module Binary Cap Saturation in
    open scoped Classical in
    open Relations Grid Arcs in
    ∀ {F : Type} {n p : ℕ} {f : Node p → Rim n} {dir : Bool} {g : F → Bool → Rim n},
      Lines f dir → Pins f g → Surface f g := by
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

end GroupOptimization.DeltaModularIP.Shared.RailGrid

/-! # Routing the rungs on nested perimeter arcs -/

namespace GroupOptimization.DeltaModularIP.Shared.RailGrid

open Arcs Grid Records SquareTest

variable {n p : ℕ}

private theorem reduceMargin {h d : ℕ} {x : Rim n} (hx : safe h x) (le : d ≤ h) :
    safe d x := by
  unfold safe at *
  omega

private theorem paths (a b : Rung p → Rim n) (dir : Bool)
    (margin : ∀ i, safe (p*3+1) (a i) ∧ safe (p*3+1) (b i))
    (lt : ∀ i, a i < b i)
    (order : ∀ i j, ord i < ord j → Rails.before dir (a i) (a j) ∧ Rails.before dir (b j) (b i)) :
    ∃ w : Rung p → Set (Vertex n),
      (∀ i, NextTo (insert (rimCell (a i)) (w i)) (rimCell (a i)) (rimCell (b i))) ∧
      (∀ i, Disjoint (w i) (Set.range rimCell)) ∧
      ∀ i j, i ≠ j → Disjoint (w i) (w j) := by
  let d := fun i : Rung p ↦ if dir then p*3 - (ord i).val else (ord i).val + 1
  have size (i) : 0 < d i ∧ d i ≤ p*3 := by
    have bound : (ord i).val < p*3 := (ord i).isLt
    unfold d
    split <;> omega
  let w := fun i ↦ inside (a i) (b i) (d i)
  have enclosed (i j) (lo : a i < a j) (hi : b j < b i) (deep : d j < d i) :
      Disjoint (w i) (w j) :=
    nested lo (lt j) hi
      (reduceMargin (margin i).1 (Nat.succ_le_succ (size i).2))
      (reduceMargin (margin i).2 (Nat.succ_le_succ (size i).2))
      (reduceMargin (margin j).1 (Nat.succ_le_succ (size j).2))
      (reduceMargin (margin j).2 (Nat.succ_le_succ (size j).2)) deep
  have apart (i j) (ij : ord i < ord j) : Disjoint (w i) (w j) := by
    obtain ⟨lo,hi⟩ := order i j ij
    have bound : (ord j).val < p*3 := (ord j).isLt
    cases dir
    · exact (enclosed j i lo hi (by simp [d]; omega)).symm
    · exact enclosed i j lo hi (by simp [d]; omega)
  refine ⟨w,?_,?_,?_⟩
  · intro i
    have le := (size i).2.trans (Nat.le_succ _)
    exact turn (lt i) (reduceMargin (margin i).1 le) (reduceMargin (margin i).2 le) (size i).1
  · intro i
    have le := (size i).2.trans (Nat.le_succ _)
    exact off (size i).1 (reduceMargin (margin i).1 le) (reduceMargin (margin i).2 le)
  · intro i j ne
    have diff : ord i ≠ ord j := fun eq ↦ ne (finProdFinEquiv.injective eq)
    exact (lt_or_gt_of_ne diff).elim (apart i j) (fun h ↦ (apart j i h).symm)

theorem rungs :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations in
    ∀ {n p : ℕ} {f : Node p → Rim n} {dir : Bool}, Lines f dir →
      ∃ w : Rung p → Set (Vertex n),
        (∀ i, cable (f (endpoint i false)) (f (endpoint i true)) (w i)) ∧
        (∀ i, Disjoint (w i) (Set.range rimCell)) ∧
        ∀ i j, i ≠ j → Disjoint (w i) (w j) := by
  intro n p f dir lines
  rcases lines.split with left | right
  · unfold cable
    simp only [min_eq_left (left _ _).le, max_eq_right (left _ _).le]
    apply paths _ _ dir (fun i ↦ ⟨lines.margin _,lines.margin _⟩) (fun i ↦ left i i)
    intro i j ij
    exact ⟨lines.order false i j ij,by
      cases dir <;> exact lines.order true i j ij⟩
  · unfold cable
    simp only [min_eq_right (right _ _).le, max_eq_left (right _ _).le]
    apply paths _ _ (!dir) (fun i ↦ ⟨lines.margin _,lines.margin _⟩) (fun i ↦ right i i)
    intro i j ij
    exact ⟨lines.order true i j ij,by
      cases dir <;> exact lines.order false i j ij⟩

end GroupOptimization.DeltaModularIP.Shared.RailGrid

/-! # Realizing the prescribed network by grid edge contractions -/

namespace GroupOptimization.DeltaModularIP.Shared.RailGrid

open Grid SquareTest Arcs Relations Interior

variable {F : Type} {n p : ℕ}

private theorem link_value {a b : Rim n} {S : Set (Vertex n)} (link : cable a b S) :
    ∃ e : Edge n, ∀ x, flat (insert (rimCell (min a b)) S) x →
      difference n x e = x (rimCell a) + x (rimCell b) := by
  obtain ⟨u, _, ⟨e, edge⟩, tie⟩ := link
  refine ⟨e, fun x h ↦ ?_⟩
  have ordered : x (rimCell (min a b)) + x (rimCell (max a b)) =
      x (rimCell a) + x (rimCell b) := by
    rcases le_total a b with le | le
    · rw [min_eq_left le, max_eq_right le]
    · rw [min_eq_right le, max_eq_left le, add_comm]
  rw [value, ← ordered, tie x h]
  rcases edge with ⟨l,r⟩ | ⟨l,r⟩
  · rw [l,r]
  · rw [l,r,add_comm]

private def pinsOf (s : F → Set (Vertex n)) : Set (Edge n) :=
  {e | ∃ i, left e ∈ s i ∧ right e ∈ s i}

private theorem quiet_union {I : Type} (s : F → Set (Vertex n)) (t : I → Set (Vertex n))
    (x : Bits (Vertex n)) :
    quiet (pinsOf s ∪ pinsOf t) x ↔ (∀ i, flat (s i) x) ∧ ∀ i, flat (t i) x := by
  have eq (e : Edge n) : difference n x e = 0 ↔ x (left e) = x (right e) := by
    rw [value]
    exact (by decide : ∀ a b : ZMod 2, a + b = 0 ↔ a = b) _ _
  constructor
  · intro h
    exact ⟨fun i e l r ↦ (eq e).mp (h e (.inl ⟨i,l,r⟩)),
      fun i e l r ↦ (eq e).mp (h e (.inr ⟨i,l,r⟩))⟩
  · rintro ⟨hs,ht⟩ e (⟨i,l,r⟩ | ⟨i,l,r⟩)
    · exact (eq e).mpr (hs i e l r)
    · exact (eq e).mpr (ht i e l r)

theorem networkOf (draw : (
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Records in
    ∀ {F : Type} {n p : ℕ} {f : Node p → Rim n} {dir : Bool} {g : F → Bool → Rim n},
      Lines f dir → Pins f g → ∃ w, Drawing f g w)) (fill : (
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Records in
    ∀ {F : Type} {n p : ℕ} {f : Node p → Rim n} {g : F → Bool → Rim n}
      {w : Joint p → Set (Vertex n)}, Drawing f g w →
      ∀ (y : Bits (Node p)) (z : Bits F) (u : Bits (Joint p)), ∃ x : Bits (Vertex n),
      (∀ i, x (rimCell (f i)) = y i) ∧ (∀ i, ∀ v ∈ slotSet g i, x v = z i) ∧
        ∀ i, ∀ v ∈ w i, x v = u i)) :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Records in
    ∀ {F : Type} {n p : ℕ} {f : Node p → Rim n} {dir : Bool} {g : F → Bool → Rim n},
      Lines f dir → Pins f g → network f g := by
  intro F n p f dir g lines pins
  obtain ⟨w,h⟩ := draw lines pins
  let r (i : Joint p) := rimCell (min (f (terminal i false)) (f (terminal i true)))
  let t (i : Joint p) := insert (r i) (w i)
  choose j hj using fun i ↦ link_value (h.links i)
  refine ⟨pinsOf (slotSet g) ∪ pinsOf t, j, ?_, ?_⟩
  · intro x q
    obtain ⟨slots,paths⟩ := (quiet_union _ _ _).mp q
    exact ⟨fun i ↦ sidePin (h.sideEq i) x (slots i), fun i ↦ hj i x (paths i)⟩
  · intro y z
    let u (i : Joint p) := if f (terminal i false) ≤ f (terminal i true) then
      y (terminal i false) else y (terminal i true)
    obtain ⟨x,nodes,slots,paths⟩ := fill h y z u
    have read (i : Joint p) (v : Vertex n) (hv : v ∈ t i) : x v = u i := by
      rcases hv with rfl | mem
      · simp only [r, min_def, u]
        split <;> exact nodes _
      · exact paths i v mem
    refine ⟨x, (quiet_union _ _ _).mpr ?_, nodes, ?_⟩
    · exact ⟨fun i _ l r ↦ (slots i _ l).trans (slots i _ r).symm,
        fun i _ l r ↦ (read i _ l).trans (read i _ r).symm⟩
    · intro i b
      apply slots
      exact ⟨g i b, by cases b <;> simp, rfl⟩

end GroupOptimization.DeltaModularIP.Shared.RailGrid

/-! # Assembling the disjoint cables and extending their prescribed values -/

namespace GroupOptimization.DeltaModularIP.Shared.RailGrid

open Grid SquareTest

theorem drawOf (boundary : (
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Records Arcs in
    ∀ {F : Type} {n p : ℕ} {f : Node p → Rim n} {dir : Bool} {g : F → Bool → Rim n},
      Lines f dir → Pins f g → Surface f g)) :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Records Arcs in
    ∀ {F : Type} {n p : ℕ} {f : Node p → Rim n} {dir : Bool} {g : F → Bool → Rim n},
      Lines f dir → Pins f g → ∃ w, Drawing f g w := by
  intro F n p f dir g lines pins
  have surface := boundary lines pins
  obtain ⟨w,cables,off,apart⟩ := rungs lines
  have outside (i : Rail p) (j : Rung p) : Disjoint (tunnel f i) (w j) :=
    (off j).symm.mono_left (Set.image_subset_range _ _)
  refine ⟨Sum.elim (tunnel f) w,surface.nodes,?_,?_,?_,surface.apart,surface.off,?_,pins.sideEq⟩
  · rintro (i|j)
    · have ne : f (nose i false) ≠ f (nose i true) := by
        intro eq
        have same : nose i false = nose i true := surface.nodes (congrArg rimCell eq)
        have impossible := congrArg (fun t : Node p ↦ t.2.2.val) same
        simp [nose] at impossible
      exact sideLink ne (lines.sideEq _ _ _ _)
    · exact cables j
  · rintro (i|i) (j|j) ne
    · exact surface.rails i j (fun eq ↦ ne (congrArg Sum.inl eq))
    · exact outside i j
    · exact (outside j i).symm
    · exact apart i j (fun eq ↦ ne (congrArg Sum.inr eq))
  · rintro (i|i) j
    · exact surface.ends i j
    · exact fun mem ↦ Set.disjoint_left.mp (off i) mem ⟨f j,rfl⟩
  · rintro i (j|j)
    · exact surface.avoid i j
    · exact (off j).symm.mono_left (Set.image_subset_range _ _)

theorem fill :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Records Arcs in
    ∀ {F : Type} {n p : ℕ} {f : Node p → Rim n} {g : F → Bool → Rim n}
      {w : Joint p → Set (Vertex n)}, Drawing f g w →
      ∀ (y : Bits (Node p)) (z : Bits F) (u : Bits (Joint p)), ∃ x : Bits (Vertex n),
      (∀ i, x (rimCell (f i)) = y i) ∧ (∀ i, ∀ v ∈ slotSet g i, x v = z i) ∧
        ∀ i, ∀ v ∈ w i, x v = u i := by
  intro F n p f g w draw y z u
  have pick (v : Vertex n) : ∃ a : ZMod 2,
      (∀ i, rimCell (f i) = v → a = y i) ∧
      (∀ i, v ∈ slotSet g i → a = z i) ∧
      (∀ i, v ∈ w i → a = u i) := by
    by_cases node : ∃ i, rimCell (f i) = v
    · obtain ⟨i,rfl⟩ := node
      exact ⟨y i,fun j eq ↦ congrArg y (draw.nodes eq.symm),
        fun j h ↦ (draw.off j i h).elim,fun j h ↦ (draw.clear j i h).elim⟩
    have notNode (a : ZMod 2) (i) (eq : rimCell (f i) = v) : a = y i :=
      (node ⟨i,eq⟩).elim
    by_cases slot : ∃ i, v ∈ slotSet g i
    · obtain ⟨i,hi⟩ := slot
      refine ⟨z i,notNode _,?_,fun j hj ↦ (Set.disjoint_left.mp (draw.avoid i j) hi hj).elim⟩
      intro j hj
      exact congrArg z (by_contra fun ne ↦ Set.disjoint_left.mp (draw.apart i j ne) hi hj)
    have notSlot (a : ZMod 2) (i) (h : v ∈ slotSet g i) : a = z i :=
      (slot ⟨i,h⟩).elim
    by_cases cable : ∃ i, v ∈ w i
    · obtain ⟨i,hi⟩ := cable
      refine ⟨u i,notNode _,notSlot _,?_⟩
      intro j hj
      exact congrArg u (by_contra fun ne ↦ Set.disjoint_left.mp (draw.openApart i j ne) hi hj)
    exact ⟨0,notNode _,notSlot _,fun i h ↦ (cable ⟨i,h⟩).elim⟩
  choose x spec using pick
  exact ⟨x,fun i ↦ (spec _).1 i rfl,fun i v ↦ (spec v).2.1 i,fun i v ↦ (spec v).2.2 i⟩

end GroupOptimization.DeltaModularIP.Shared.RailGrid

/-! # A simultaneous network of ladders in the face grid -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.RailGrid

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem boundary :
    open Relations Grid SquareTest Records Arcs in
    ∀ {F : Type} {n p : ℕ} {f : Node p → Rim n} {dir : Bool} {g : F → Bool → Rim n},
      Lines f dir → Pins f g → Surface f g := boundaryOf betweenSlots safeInj

theorem draw :
    open Relations Grid SquareTest Records Arcs in
    ∀ {F : Type} {n p : ℕ} {f : Node p → Rim n} {dir : Bool} {g : F → Bool → Rim n},
      Lines f dir → Pins f g → ∃ w, Drawing f g w := drawOf boundary

theorem networkResult :
    open Relations Grid SquareTest Records Arcs in
    ∀ {F : Type} {n p : ℕ} {f : Node p → Rim n} {dir : Bool} {g : F → Bool → Rim n},
      Lines f dir → Pins f g → network f g := networkOf draw fill

end GroupOptimization.DeltaModularIP.Shared.RailGrid

end
