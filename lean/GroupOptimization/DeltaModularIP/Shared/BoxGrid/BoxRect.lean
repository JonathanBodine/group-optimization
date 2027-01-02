import GroupOptimization.DeltaModularIP.Shared.Interior.Color
import GroupOptimization.DeltaModularIP.Shared.Prune.Axis

/-! # Local extra edges and a chosen set of crossings -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.BoxGrid

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Grid Replication Interior

variable {E V I J : Type} {U W : Space E} {X : Space I}
    {P S : Set E} {n k m d r s : ℕ} {u v w : Vertex n}
    {l : Edge n → E} {a z : E → Vertex n} {f : I → Edge n}

structure Box (n m : ℕ) where
  row : ℕ
  col : ℕ
  fitRow : row + m ≤ n
  fitCol : col + m ≤ n

def Box.closed (B : Box n m) (v : Vertex n) :=
  B.row ≤ v.1.val ∧ v.1.val ≤ B.row + m ∧ B.col ≤ v.2.val ∧ v.2.val ≤ B.col + m

def Box.between (B : Box n m) (v : Vertex n) :=
  B.row < v.1.val ∧ v.1.val < B.row + m ∧ B.col < v.2.val ∧ v.2.val < B.col + m

def near (v w : Vertex n) :=
  v.1.val ≤ w.1.val + 1 ∧ w.1.val ≤ v.1.val + 1 ∧
  v.2.val ≤ w.2.val + 1 ∧ w.2.val ≤ v.2.val + 1

def Local (a z : E → Vertex n) (B : Box n m) :=
  ∀ e, B.between (a e) ∨ B.between (z e) → near (a e) (z e)

def Quiet (f : I → Edge n) (x : Bits (Vertex n)) :=
  ∀ e ∉ Set.range f, difference n x e = 0

def Cheap (f : I → Edge n) (v w : Vertex n) :=
  (∀ x, Quiet f x → x v = x w) ∨
    ∃ i, ∀ x, Quiet f x → x v + x w = difference n x (f i)

def InteriorLines (B : Box n m) (f : I → Edge n) :=
  (∀ i j, Sum.inl (i,j) ∈ Set.range f → B.col < j.val ∧ j.val < B.col + m) ∧
  (∀ i j, Sum.inr (i,j) ∈ Set.range f → B.row < i.val ∧ i.val < B.row + m)

def Sparse (f : I → Edge n) := ∀ i j, ¬ sides i j ⊆ Set.range f

end GroupOptimization.DeltaModularIP.Shared.BoxGrid

end

/-! # Disjoint connected sets in a graph of labelled differences -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.BoxGrid

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Grid Replication Interior

variable {E V I J : Type} {n m d : ℕ} {a z : E → V} {S T H : Set V}
    {u v w : V} {A : J → Set V} {s t : I → J}

def Tied (a z : E → V) (S : Set V) :=
  ∀ w : Bits V, (∀ e, a e ∈ S → z e ∈ S → w (a e) = w (z e)) →
    ∀ u ∈ S, ∀ v ∈ S, w u = w v

def Bridge (a z : E → V) (S T : Set V) :=
  ∃ e, (a e ∈ S ∧ z e ∈ T) ∨ (a e ∈ T ∧ z e ∈ S)

def Separate (A : J → Set V) := ∀ i j v, v ∈ A i → v ∈ A j → i = j

def Distinct (s t : I → J) := (∀ i, s i ≠ t i) ∧
  ∀ i j, (s i = s j ∧ t i = t j) ∨ (s i = t j ∧ t i = s j) → i = j

end GroupOptimization.DeltaModularIP.Shared.BoxGrid

end

/-! # Horizontal and vertical propagation inside branch sets -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.BoxGrid

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Grid Replication Interior

variable {E V I J : Type} {U W : Space E} {X : Space I}
    {P S : Set E} {n k m d r s : ℕ} {u v w : Vertex n}
    {l : Edge n → E} {a z : E → Vertex n} {f : I → Edge n}

def Ordinary (a z : E → Vertex n) := contains a z (id : Vertex n → Vertex n)

def Adjacent (v w : Vertex n) :=
  (v.1 = w.1 ∧ (v.2.val + 1 = w.2.val ∨ w.2.val + 1 = v.2.val)) ∨
  (v.2 = w.2 ∧ (v.1.val + 1 = w.1.val ∨ w.1.val + 1 = v.1.val))

def Consecutive (S : Set (Vertex n)) (x : Bits (Vertex n)) :=
  ∀ v ∈ S, ∀ w ∈ S, Adjacent v w → x v = x w

end GroupOptimization.DeltaModularIP.Shared.BoxGrid

end

/-! # Propagating vertex potentials along segments of the grid -/

namespace GroupOptimization.DeltaModularIP.Shared.BoxGrid

open Grid Interior Relations

variable {E : Type} {n m : ℕ}

private theorem step (i j : Fin (n+1)) (h : i.val + 1 = j.val) :
    ∃ k : Fin n, i = k.castSucc ∧ j = k.succ :=
  ⟨⟨i.val,by omega⟩,rfl,Fin.ext h.symm⟩

theorem adjacentBridge :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Replication in
    ∀ {E : Type} {n : ℕ} (a z : E → Vertex n), Ordinary a z →
      ∀ v w, Adjacent v w → ∃ e, join a z e v w := by
  rintro E n a z ⟨l,_,edges⟩ ⟨i,j⟩ ⟨u,v⟩ h
  change (i = u ∧ _) ∨ (j = v ∧ _) at h
  rcases h with ⟨rfl,h|h⟩|⟨rfl,h|h⟩
  · obtain ⟨k,rfl,rfl⟩ := step j v h
    exact ⟨_,edges (.inr (i,k))⟩
  · obtain ⟨k,rfl,rfl⟩ := step v j h
    exact ⟨_,Or.symm (edges (.inr (i,k)))⟩
  · obtain ⟨k,rfl,rfl⟩ := step i u h
    exact ⟨_,edges (.inl (k,j))⟩
  obtain ⟨k,rfl,rfl⟩ := step u i h
  exact ⟨_,Or.symm (edges (.inl (k,j)))⟩

theorem consecutive_of_edges (a z : E → Vertex n) (S : Set (Vertex n)) (x : Bits (Vertex n))
    (ord : Ordinary a z) (h : ∀ e, a e ∈ S → z e ∈ S → x (a e) = x (z e)) :
    Consecutive S x := by
  intro v hv w hw adj
  obtain ⟨e,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := adjacentBridge a z ord v w adj
  · exact h e hv hw
  exact (h e hw hv).symm

private theorem along (x : Bits (Fin (n+1))) (i j : Fin (n+1))
    (next : ∀ k : Fin n, min i j ≤ k.castSucc → k.succ ≤ max i j →
      x k.castSucc = x k.succ) : x i = x j := by
  have flat (l : Fin (n+1)) (lo : min i j ≤ l) (hi : l ≤ max i j) : x (min i j) = x l := by
    induction l using Fin.induction with
    | zero => exact congrArg x (le_antisymm lo (Fin.zero_le _))
    | succ k ih =>
      by_cases eq : min i j = k.succ
      · exact congrArg x eq
      have lt : min i j < k.succ := lt_of_le_of_ne lo eq
      have lower : min i j ≤ k.castSucc := Nat.le_of_lt_succ lt
      exact (ih lower (Fin.castSucc_lt_succ.le.trans hi)).trans (next k lower hi)
  exact (flat i (min_le_left _ _) (le_max_left _ _)).symm.trans
    (flat j (min_le_right _ _) (le_max_right _ _))

theorem propagate :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Replication in
    ∀ {n : ℕ} (S : Set (Vertex n)) (x : Bits (Vertex n)), Consecutive S x →
      ∀ v w : Vertex n, (v.1 = w.1 ∨ v.2 = w.2) →
        (∀ u : Vertex n, min v.1 w.1 ≤ u.1 → u.1 ≤ max v.1 w.1 →
          min v.2 w.2 ≤ u.2 → u.2 ≤ max v.2 w.2 → u ∈ S) → x v = x w := by
  rintro n S x cons ⟨i,j⟩ ⟨u,v⟩ same inside
  change i = u ∨ j = v at same
  rcases same with rfl|rfl
  · have mem (k) (lo : min j v ≤ k) (hi : k ≤ max j v) : (i,k) ∈ S :=
      inside _ (min_le_left _ _) (le_max_left _ _) lo hi
    apply along (fun k ↦ x (i,k)) j v
    intro k lo hi
    have step : k.castSucc ≤ k.succ := Fin.castSucc_lt_succ.le
    exact cons _ (mem _ lo (step.trans hi)) _ (mem _ (lo.trans step) hi) (.inl ⟨rfl,.inl rfl⟩)
  have mem (k) (lo : min i u ≤ k) (hi : k ≤ max i u) : (k,j) ∈ S :=
    inside _ lo hi (min_le_left _ _) (le_max_left _ _)
  apply along (fun k ↦ x (k,j)) i u
  intro k lo hi
  have step : k.castSucc ≤ k.succ := Fin.castSucc_lt_succ.le
  exact cons _ (mem _ lo (step.trans hi)) _ (mem _ (lo.trans step) hi) (.inr ⟨rfl,.inl rfl⟩)

private theorem closed_tied (a z : E → Vertex n) (B : Box n m) (ord : Ordinary a z) :
    Tied a z {v | B.closed v} := by
  intro x h v hv w hw
  have cons := consecutive_of_edges a z {v | B.closed v} x ord h
  refine Eq.trans (propagate _ _ cons v (v.1,w.2) (.inl rfl) ?_)
    (propagate _ _ cons (v.1,w.2) w (.inr rfl) ?_)
  all_goals
    intro u l r b t
    simp only [Set.mem_ofPred_eq,Box.closed,min_le_iff,le_max_iff,Fin.le_def] at *
    omega

private theorem outside_tied (a z : E → Vertex n) (B : Box n m) (ord : Ordinary a z) :
    Tied a z {v | ¬ B.between v} := by
  intro x h v hv w hw
  have cons := consecutive_of_edges a z {v | ¬ B.between v} x ord h
  have origin (p : Vertex n) (out : ¬ B.between p) : x p = x (0,0) := by
    by_cases row : B.row < p.1.val ∧ p.1.val < B.row + m
    · refine Eq.trans (propagate _ _ cons p (0,p.2) (.inr rfl) ?_)
        (propagate _ _ cons (0,p.2) (0,0) (.inl rfl) ?_)
      all_goals
        intro u l r b t
        simp only [Set.mem_ofPred_eq,Box.between,min_self,max_self,Fin.le_def,Fin.val_zero] at *
        omega
    refine Eq.trans (propagate _ _ cons p (p.1,0) (.inl rfl) ?_)
      (propagate _ _ cons (p.1,0) (0,0) (.inr rfl) ?_)
    all_goals
      intro u l r b t
      simp only [Set.mem_ofPred_eq,Box.between,min_self,max_self,Fin.le_def,Fin.val_zero] at *
      omega
  exact (origin v hv).trans (origin w hw).symm

theorem rectangles :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Replication in
    ∀ {E : Type} {n m : ℕ} (a z : E → Vertex n) (B : Box n m), Ordinary a z →
      Tied a z {v | B.closed v} ∧ Tied a z {v | ¬ B.between v} :=
  fun a z B ord ↦ ⟨closed_tied a z B ord,outside_tied a z B ord⟩

end GroupOptimization.DeltaModularIP.Shared.BoxGrid

/-! # Tiling an internally local square to find an apex or a smaller local square -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.BoxGrid

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Grid Replication Interior

variable {E V I J : Type} {U W : Space E} {X : Space I}
    {P S : Set E} {n k m d r s : ℕ} {u v w : Vertex n}
    {l : Edge n → E} {a z : E → Vertex n} {f : I → Edge n}

def size (d m : ℕ) := (m+1)*(d+1)+1

def tileStart (r d : ℕ) (i : Fin (m+1)) := r + i.val * (d+1) + 1

def tile (B : Box n (size d m)) (v : Vertex m) : Box n d where
  row := tileStart B.row d v.1
  col := tileStart B.col d v.2
  fitRow := by
    have h := B.fitRow
    unfold size at h
    have t := Nat.mul_le_mul_right (d+1) v.1.isLt
    unfold tileStart
    rw [Nat.succ_mul] at t
    omega
  fitCol := by
    have h := B.fitCol
    unfold size at h
    have t := Nat.mul_le_mul_right (d+1) v.2.isLt
    unfold tileStart
    rw [Nat.succ_mul] at t
    omega

def Safe (a z : E → Vertex n) (B : Box n m) :=
  ∀ e, B.closed (a e) → B.closed (z e) → near (a e) (z e)

end GroupOptimization.DeltaModularIP.Shared.BoxGrid

end

/-! # A rectangular array of edges jumping over chosen rows -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.BoxGrid

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Grid Replication Interior

variable {E V I J : Type} {U W : Space E} {X : Space I}
    {P S : Set E} {n k m d r s : ℕ} {u v w : Vertex n}
    {l : Edge n → E} {a z : E → Vertex n} {f : I → Edge n}

structure Bands (n p : ℕ) where
  lo : Fin p → ℕ
  hi : Fin p → ℕ
  order : ∀ i, lo i ≤ hi i
  valid : ∀ i, hi i ≤ n
  apart : ∀ i j, i < j → hi i < lo j

def Bands.In {p : ℕ} (B : Bands n p) (i : Fin p) (x : Fin (n+1)) :=
  B.lo i ≤ x.val ∧ x.val ≤ B.hi i

variable {p : ℕ}

def Stops (R : Bands n p) (h : Fin p → Fin (n+1)) :=
  ∀ i, R.lo i < (h i).val ∧ (h i).val < R.hi i

def Jumps (a z : E → Vertex n) (R C : Bands n p) (h : Fin p → Fin (n+1)) :=
  ∀ i j, ∃ v w e, join a z e v w ∧ R.In i v.1 ∧ R.In i w.1 ∧
    C.In j v.2 ∧ C.In j w.2 ∧ v.1 < h i ∧ h i < w.1

def rail (C : Bands n p) (h : Fin p → Fin (n+1)) (j : Fin p) :=
  {v : Vertex n | v.1 ∉ Set.range h ∧ C.In j v.2}

end GroupOptimization.DeltaModularIP.Shared.BoxGrid

end

/-! # Subcubic selections in the face grid -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.BoxGrid

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Grid Replication Interior

variable {E V I J : Type} {U W : Space E} {X : Space I}
    {P S : Set E} {n k m d r s : ℕ} {u v w : Vertex n}
    {l : Edge n → E} {a z : E → Vertex n} {f : I → Edge n}

def Box.rowMap (B : Box n (m+1)) (i : Fin (m+1)) : Fin n :=
  ⟨B.row + i.val, by have := B.fitRow; omega⟩

def Box.colMap (B : Box n (m+1)) (i : Fin (m+1)) : Fin n :=
  ⟨B.col + i.val, by have := B.fitCol; omega⟩

def Box.place (B : Box n (m+1)) : Vertex m → Fin n × Fin n :=
  Prod.map B.rowMap B.colMap

/-- A step of the face grid crosses a primal edge perpendicular to that step. -/
def Box.cross (B : Box n (m+1)) : Edge m → Edge n :=
  Sum.elim (fun e ↦ .inr ((B.rowMap e.1.castSucc).succ, B.colMap e.2))
    (fun e ↦ .inl (B.rowMap e.1, (B.colMap e.2.castSucc).succ))

end GroupOptimization.DeltaModularIP.Shared.BoxGrid

end

/-! # Selecting an array of separated jumps using two finite pigeonhole arguments -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.BoxGrid

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Grid Replication Interior

variable {E V I J : Type} {U W : Space E} {X : Space I}
    {P S : Set E} {n k m d r s : ℕ} {u v w : Vertex n}
    {l : Edge n → E} {a z : E → Vertex n} {f : I → Edge n}

def turn (b : Bool) (v : Vertex n) : Vertex n := if b then v.swap else v

def full (n : ℕ) : Box n n := ⟨0,0,by simp,by simp⟩

def JumpAt {p : ℕ} (a z : E → Vertex n) (d : ℕ) (i j : Fin (p+1)) (t : Fin (d+1)) :=
  let r := tileStart 0 d i
  let c := tileStart 0 d j
  ∃ v w e, join a z e v w ∧
    (r ≤ v.1.val ∧ v.1.val ≤ r+d) ∧ (r ≤ w.1.val ∧ w.1.val ≤ r+d) ∧
    (c ≤ v.2.val ∧ v.2.val ≤ c+d) ∧ (c ≤ w.2.val ∧ w.2.val ≤ c+d) ∧
    v.1.val < r+t.val ∧ r+t.val < w.1.val

end GroupOptimization.DeltaModularIP.Shared.BoxGrid

end

/-! # Consecutive tiles strictly inside an outer square -/

namespace GroupOptimization.DeltaModularIP.Shared.BoxGrid

open Grid Interior

variable {n d m : ℕ}

private theorem ordered {i j : Fin (m+1)} (r d : ℕ) (lt : i < j) :
    tileStart r d i + d < tileStart r d j := by
  have h := Nat.mul_le_mul_right (d+1) (show i.val+1 ≤ j.val from lt)
  rw [Nat.succ_mul] at h
  unfold tileStart
  omega

private theorem unique {i j : Fin (m+1)} {r t : ℕ}
    (a : tileStart r d i ≤ t) (b : t ≤ tileStart r d i + d)
    (c : tileStart r d j ≤ t) (e : t ≤ tileStart r d j + d) : i = j := by
  rcases lt_trichotomy i j with lt|eq|lt
  · exact (not_lt_of_ge (c.trans b) (ordered r d lt)).elim
  · exact eq
  exact (not_lt_of_ge (a.trans e) (ordered r d lt)).elim

private theorem inside {i : Fin (m+1)} {r t : ℕ}
    (a : tileStart r d i ≤ t) (b : t ≤ tileStart r d i + d) :
    r < t ∧ t < r + size d m := by
  have h := Nat.mul_le_mul_right (d+1) i.isLt
  rw [Nat.succ_mul] at h
  unfold tileStart at a b
  unfold size
  omega

private theorem touch (r d : ℕ) (i : Fin m) :
    tileStart r d i.castSucc + d + 1 = tileStart r d i.succ := by
  simp only [tileStart,Fin.val_castSucc,Fin.val_succ,Nat.succ_mul]
  omega

private def corner (B : Box n d) (i j : ℕ) (hi : i ≤ d) (hj : j ≤ d) : Vertex n :=
  (⟨B.row + i,by have := B.fitRow; omega⟩,⟨B.col + j,by have := B.fitCol; omega⟩)

private theorem closed_corner (B : Box n d) (i j : ℕ) (hi : i ≤ d) (hj : j ≤ d) :
    B.closed (corner B i j hi hj) := by
  simp [Box.closed,corner,hi,hj]

theorem tilePartition :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Replication in
    ∀ {n d m : ℕ} (B : Box n (size d m)),
      let A := fun i ↦ {v | (tile B i).closed v}
      Separate A ∧ (∀ i, (A i).Nonempty) ∧ (∀ i v, v ∈ A i → B.between v) ∧
      ∀ e, ∃ v ∈ A (left e), ∃ w ∈ A (right e), Adjacent v w := by
  intro n d m B A
  refine ⟨?_,?_,?_,?_⟩
  · rintro i j v ⟨a,b,c,e⟩ ⟨a',b',c',e'⟩
    exact Prod.ext (unique a b a' b') (unique c e c' e')
  · exact fun i ↦ ⟨_,closed_corner (tile B i) 0 0 (Nat.zero_le _) (Nat.zero_le _)⟩
  · rintro i v ⟨a,b,c,e⟩
    exact ⟨(inside a b).1,(inside a b).2,inside c e⟩
  rintro (⟨i,j⟩|⟨i,j⟩)
  · refine ⟨_,closed_corner (tile B (i.castSucc,j)) d 0 le_rfl (Nat.zero_le _),
      _,closed_corner (tile B (i.succ,j)) 0 0 (Nat.zero_le _) (Nat.zero_le _),?_⟩
    exact .inr ⟨rfl,.inl (touch B.row d i)⟩
  refine ⟨_,closed_corner (tile B (i,j.castSucc)) 0 d (Nat.zero_le _) le_rfl,
    _,closed_corner (tile B (i,j.succ)) 0 0 (Nat.zero_le _) (Nat.zero_le _),?_⟩
  exact .inl ⟨rfl,.inl (touch B.col d j)⟩

end GroupOptimization.DeltaModularIP.Shared.BoxGrid

/-! # A clique minor from horizontal rows and connected rails -/

namespace GroupOptimization.DeltaModularIP.Shared.BoxGrid

open Grid Interior

namespace Crossing

variable {E : Type} {n p : ℕ} {a z : E → Vertex n} {R C : Bands n p}
    {h : Fin p → Fin (n+1)}

private theorem unique_band {i j : Fin p} {t : Fin (n+1)}
    (hi : R.In i t) (hj : R.In j t) : i = j := by
  rcases lt_trichotomy i j with lt|eq|gt
  · exact ((R.apart i j lt).not_ge (hj.1.trans hi.2)).elim
  · exact eq
  exact ((R.apart j i gt).not_ge (hi.1.trans hj.2)).elim

private theorem stop_mem (stops : Stops R h) (i : Fin p) : R.In i (h i) :=
  ⟨(stops i).1.le,(stops i).2.le⟩

private def row (h : Fin p → Fin (n+1)) (i : Fin p) : Set (Vertex n) :=
  {v | v.1 = h i}

private theorem separate (stops : Stops R h) (C : Bands n p) :
    Separate (fun i ↦ row h i ∪ rail C h i) := by
  rintro i j v (hi|hi) (hj|hj)
  · have eq : h i = h j := (show v.1 = h i from hi).symm.trans hj
    exact unique_band (eq ▸ stop_mem stops i : R.In i (h j)) (stop_mem stops j)
  · exact (hj.1 ⟨i,hi.symm⟩).elim
  · exact (hi.1 ⟨j,hj.symm⟩).elim
  exact unique_band hi.2 hj.2

private theorem contact (stops : Stops R h) (C : Bands n p) (i j : Fin p) :
    ∃ v ∈ row h i, ∃ w ∈ rail C h j, Adjacent v w := by
  have lo := (stops i).1
  have hi := (stops i).2
  let t : Fin (n+1) := ⟨(h i).val - 1,by omega⟩
  have prev : R.In i t := ⟨by simp only [t]; omega,by simp only [t]; omega⟩
  have miss : t ∉ Set.range h := by
    rintro ⟨k,eq⟩
    have same := unique_band (eq ▸ stop_mem stops k : R.In k t) prev
    subst k
    have := congrArg Fin.val eq
    simp only [t] at this
    omega
  let c : Fin (n+1) := ⟨C.lo j,Nat.lt_succ_of_le ((C.order j).trans (C.valid j))⟩
  exact ⟨(h i,c),rfl,(t,c),⟨miss,le_rfl,C.order j⟩,.inr ⟨rfl,.inr
    (show t.val + 1 = (h i).val by simp only [t]; omega)⟩⟩

private theorem tied_row (ord : Ordinary a z) (h : Fin p → Fin (n+1)) (i : Fin p) :
    Tied a z (row h i) := by
  intro x flat v hv w hw
  change v.1 = h i at hv
  change w.1 = h i at hw
  apply propagate _ _ (consecutive_of_edges a z _ x ord flat) v w (.inl (hv.trans hw.symm))
  intro u lo hi _ _
  rw [hv,hw,min_self] at lo
  rw [hv,hw,max_self] at hi
  exact le_antisymm hi lo

private theorem tied_union (ord : Ordinary a z) {S T : Set (Vertex n)}
    (s : Tied a z S) (t : Tied a z T) (adj : ∃ v ∈ S, ∃ w ∈ T, Adjacent v w) :
    Tied a z (S ∪ T) := by
  obtain ⟨v,hv,w,hw,step⟩ := adj
  intro x flat u hu u' hu'
  have same : x v = x w := consecutive_of_edges a z _ x ord flat v (.inl hv) w (.inr hw) step
  have constant (y) (hy : y ∈ S ∪ T) : x y = x v := by
    rcases hy with hs|ht
    · exact s x (fun e h k ↦ flat e (.inl h) (.inl k)) y hs v hv
    exact (t x (fun e h k ↦ flat e (.inr h) (.inr k)) y ht w hw).trans same.symm
  exact (constant u hu).trans (constant u' hu').symm

theorem assemble (rc : (
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Replication in
    ∀ {E : Type} {n p : ℕ} (a z : E → Vertex n) (R C : Bands n p)
      (h : Fin p → Fin (n+1)), Ordinary a z → Stops R h → Jumps a z R C h →
      ∀ j, Tied a z (rail C h j))) (cl : (
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Replication in
    ∀ {E V : Type} {m : ℕ} (a z : E → V) (A : Fin m → Set V),
      Separate A → (∀ i, (A i).Nonempty) → (∀ i, Tied a z (A i)) →
      (∀ i j, i ≠ j → Bridge a z (A i) (A j)) →
      HasMinor (LinearMap.range (Clique.cuts a z)) (Clique.gradient m))) (ord : Ordinary a z)
    (stops : Stops R h) (jumps : Jumps a z R C h) :
    HasMinor (LinearMap.range (Clique.cuts a z)) (Clique.gradient p) := by
  refine cl a z (fun i ↦ row h i ∪ rail C h i) (separate stops C)
    (fun i ↦ ⟨(h i,0),.inl rfl⟩) (fun i ↦ tied_union ord (tied_row ord h i)
      (rc a z R C h ord stops jumps i) (contact stops C i i)) ?_
  intro i j _
  obtain ⟨v,hv,w,hw,step⟩ := contact stops C i j
  obtain ⟨e,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := adjacentBridge a z ord v w step
  · exact ⟨e,.inl ⟨.inl hv,.inr hw⟩⟩
  exact ⟨e,.inr ⟨.inr hw,.inl hv⟩⟩

end Crossing

theorem crossing_of_rails (rc : (
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Replication in
    ∀ {E : Type} {n p : ℕ} (a z : E → Vertex n) (R C : Bands n p)
      (h : Fin p → Fin (n+1)), Ordinary a z → Stops R h → Jumps a z R C h →
      ∀ j, Tied a z (rail C h j))) (cl : (
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Replication in
    ∀ {E V : Type} {m : ℕ} (a z : E → V) (A : Fin m → Set V),
      Separate A → (∀ i, (A i).Nonempty) → (∀ i, Tied a z (A i)) →
      (∀ i j, i ≠ j → Bridge a z (A i) (A j)) →
      HasMinor (LinearMap.range (Clique.cuts a z)) (Clique.gradient m))) :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Replication in
    ∀ {E : Type} {n p : ℕ} (a z : E → Vertex n) (R C : Bands n p)
      (h : Fin p → Fin (n+1)), Ordinary a z → Stops R h → Jumps a z R C h →
      HasMinor (LinearMap.range (Clique.cuts a z)) (Clique.gradient p) :=
  fun _ _ _ _ _ ord stops jumps ↦ Crossing.assemble rc cl ord stops jumps

end GroupOptimization.DeltaModularIP.Shared.BoxGrid

/-! # Orienting a long edge inside one tile -/

namespace GroupOptimization.DeltaModularIP.Shared.BoxGrid

open Grid Interior Relations Function

variable {E : Type} {n k d : ℕ}

private def swapEdge : Edge n → Edge n
  | .inl p => .inr p.swap
  | .inr p => .inl p.swap

private theorem swap_inj : Injective (swapEdge (n := n)) := by
  have inv : Involutive (swapEdge (n := n)) := by rintro (x|x) <;> rfl
  exact inv.injective

theorem rotation :
    open Finset Matrix Module Binary Cap Saturation in
    open scoped Classical in
    open Replication in
    ∀ {E : Type} {n : ℕ} (a z : E → Vertex n) (b : Bool), Ordinary a z →
      Ordinary (turn b ∘ a) (turn b ∘ z) ∧
      LinearMap.range (Clique.cuts (turn b ∘ a) (turn b ∘ z)) = LinearMap.range (Clique.cuts a z) := by
  intro E n a z b ord
  have inv (v : Vertex n) : turn b (turn b v) = v := by cases b <;> rfl
  constructor
  · cases b with
    | false => exact ord
    | true =>
      obtain ⟨l,inj,links⟩ := ord
      refine ⟨l ∘ swapEdge,inj.comp swap_inj,?_⟩
      intro e
      have fst : turn true (left (swapEdge e)) = left e := by cases e <;> rfl
      have snd : turn true (right (swapEdge e)) = right e := by cases e <;> rfl
      rcases links (swapEdge e) with ⟨s,t⟩|⟨s,t⟩
      · exact .inl ⟨(congrArg (turn true) s).trans fst,(congrArg (turn true) t).trans snd⟩
      exact .inr ⟨(congrArg (turn true) s).trans snd,(congrArg (turn true) t).trans fst⟩
  ext x
  constructor
  · rintro ⟨u,rfl⟩
    exact ⟨u ∘ turn b,rfl⟩
  rintro ⟨u,rfl⟩
  refine ⟨u ∘ turn b,funext fun e ↦ ?_⟩
  change u (turn b (turn b (a e))) + u (turn b (turn b (z e))) = u (a e) + u (z e)
  rw [inv,inv]

private theorem jump_row {a z : E → Vertex (size d k)} {i j : Fin (k+1)}
    {e : E} {v w : Vertex (size d k)} (link : join a z e v w)
    (hv : (tile (full _) (i,j)).closed v) (hw : (tile (full _) (i,j)).closed w)
    (gap : v.1.val + 1 < w.1.val) : ∃ t, JumpAt a z d i j t := by
  let r := tileStart 0 d i
  have lo : r ≤ v.1.val := hv.1
  have hi : w.1.val ≤ r+d := hw.2.1
  refine ⟨⟨v.1.val + 1 - r,by omega⟩,v,w,e,link,⟨hv.1,hv.2.1⟩,⟨hw.1,hw.2.1⟩,
    hv.2.2,hw.2.2,?_⟩
  change v.1.val < r + (v.1.val + 1 - r) ∧ r + (v.1.val + 1 - r) < w.1.val
  omega

private theorem swap_closed {i j : Fin (k+1)} {v : Vertex (size d k)}
    (hv : (tile (full _) (i,j)).closed v) : (tile (full _) (j,i)).closed (turn true v) :=
  ⟨hv.2.2.1,hv.2.2.2,hv.1,hv.2.1⟩

theorem identify :
    open Finset Matrix Module Binary Cap Saturation in
    open scoped Classical in
    open Replication in
    ∀ {E : Type} {d k : ℕ} (a z : E → Vertex (size d k)) (i j : Fin (k+1)),
      ¬ Safe a z (tile (full (size d k)) (i,j)) →
      ∃ b : Bool, ∃ t : Fin (d+1),
        JumpAt (turn b ∘ a) (turn b ∘ z) d (turn b (i,j)).1 (turn b (i,j)).2 t := by
  intro E d k a z i j unsafeTile
  unfold Safe at unsafeTile
  push Not at unsafeTile
  obtain ⟨e,ha,hz,far⟩ := unsafeTile
  unfold near at far
  have gap : (a e).1.val + 1 < (z e).1.val ∨ (z e).1.val + 1 < (a e).1.val ∨
      (a e).2.val + 1 < (z e).2.val ∨ (z e).2.val + 1 < (a e).2.val := by omega
  rcases gap with g|g|g|g
  · exact ⟨false,jump_row (a := a) (z := z) (e := e) (.inl ⟨rfl,rfl⟩) ha hz g⟩
  · exact ⟨false,jump_row (a := a) (z := z) (e := e) (.inr ⟨rfl,rfl⟩) hz ha g⟩
  · exact ⟨true,jump_row (a := turn true ∘ a) (z := turn true ∘ z) (e := e)
      (.inl ⟨rfl,rfl⟩) (swap_closed ha) (swap_closed hz) g⟩
  exact ⟨true,jump_row (a := turn true ∘ a) (z := turn true ∘ z) (e := e)
    (.inr ⟨rfl,rfl⟩) (swap_closed hz) (swap_closed ha) g⟩

end GroupOptimization.DeltaModularIP.Shared.BoxGrid

/-! # Connecting each column band across the omitted rows -/

namespace GroupOptimization.DeltaModularIP.Shared.BoxGrid

open Grid Interior Relations

variable {n p : ℕ} {R C : Bands n p} {h : Fin p → Fin (n+1)}

/-- An interval inside a row band contains no stop other than that band's. -/
private theorem unique_stop (stops : Stops R h) {i : Fin p} {r s : Fin (n+1)}
    (lo : R.In i r) (hi : R.In i s) (l : Fin (n+1)) (hl : l ∈ Set.range h)
    (a : r ≤ l) (b : l ≤ s) : l = h i := by
  obtain ⟨k,rfl⟩ := hl
  rcases lt_trichotomy k i with lt|eq|lt
  · have gap := R.apart _ _ lt
    have := (stops k).2
    have := lo.1
    omega
  · rw [eq]
  have gap := R.apart _ _ lt
  have := (stops k).1
  have := hi.2
  omega

private theorem across_row {j : Fin p} {x : Bits (Vertex n)}
    (cons : Consecutive (rail C h j) x) (c : Fin (n+1)) (hc : C.In j c)
    (v : Vertex n) (hv : v ∈ rail C h j) : x v = x (v.1,c) := by
  apply propagate _ _ cons v (v.1,c) (.inl rfl)
  intro u l r b t
  simp only [min_self,max_self] at l r
  refine ⟨(le_antisymm r l).symm ▸ hv.1,?_⟩
  have col := hv.2
  simp only [Bands.In,Fin.le_def,Fin.val_min,Fin.val_max] at hc col b t ⊢
  omega

theorem railConnected_of_skip (sk : (
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Replication in
    ∀ {n : ℕ} (S : Set (Fin (n+1))) (x : Bits (Fin (n+1))), 0 ∉ S →
      (∀ i j, i ∉ S → j ∉ S → i.val + 1 = j.val → x i = x j) →
      (∀ k ∈ S, ∃ i j, i < k ∧ k < j ∧ x i = x j ∧
        ∀ l ∈ S, i ≤ l → l ≤ j → l = k) → ∀ i ∉ S, x i = x 0)) :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Replication in
    ∀ {E : Type} {n p : ℕ} (a z : E → Vertex n) (R C : Bands n p)
      (h : Fin p → Fin (n+1)), Ordinary a z → Stops R h → Jumps a z R C h →
      ∀ j, Tied a z (rail C h j) := by
  intro E n p a z R C h ord stops jumps j x edges v hv w hw
  let c : Fin (n+1) := ⟨C.lo j,Nat.lt_succ_of_le ((C.order j).trans (C.valid j))⟩
  have hc : C.In j c := ⟨le_rfl,C.order j⟩
  have cons := consecutive_of_edges a z (rail C h j) x ord edges
  have row := across_row cons c hc
  let y : Bits (Fin (n+1)) := fun i ↦ x (i,c)
  have same : ∀ i ∉ Set.range h, y i = y 0 := by
    apply sk
    · rintro ⟨i,eq⟩
      have pos := (stops i).1
      rw [eq,Fin.val_zero] at pos
      omega
    · intro r s hr hs adj
      exact cons (r,c) ⟨hr,hc⟩ (s,c) ⟨hs,hc⟩ (.inr ⟨rfl,.inl adj⟩)
    rintro _ ⟨i,rfl⟩
    obtain ⟨u,t,e,join,ru,rt,cu,ct,lt,gt⟩ := jumps i j
    have only := unique_stop stops ru rt
    have ut := lt.le.trans gt.le
    have hu : u ∈ rail C h j := ⟨fun hit ↦ lt.ne (only _ hit le_rfl ut),cu⟩
    have ht : t ∈ rail C h j := ⟨fun hit ↦ gt.ne' (only _ hit ut le_rfl),ct⟩
    refine ⟨u.1,t.1,lt,gt,(row u hu).symm.trans (Eq.trans ?_ (row t ht)),only⟩
    rcases join with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact edges _ hu ht
    exact (edges _ ht hu).symm
  exact ((row v hv).trans (same _ hv.1)).trans ((row w hw).trans (same _ hw.1)).symm

end GroupOptimization.DeltaModularIP.Shared.BoxGrid

/-! # Separated bands from a rectangular sample of jumps -/

namespace GroupOptimization.DeltaModularIP.Shared.BoxGrid

variable {p k : ℕ}

private def bands (d : ℕ) (r : Fin (p+1) ↪o Fin (k+1)) : Bands (size d k) p where
  lo i := tileStart 0 d (r i.castSucc)
  hi i := tileStart 0 d (r i.castSucc) + d
  order _ := Nat.le_add_right _ _
  valid i := (tile (full (size d k)) (r i.castSucc,0)).fitRow
  apart i j lt := by
    have step : (r i.castSucc).val < (r j.castSucc).val :=
      r.strictMono (show i.castSucc < j.castSucc from lt)
    have sep := Nat.mul_le_mul_right (d+1) step
    rw [Nat.succ_mul] at sep
    unfold tileStart
    omega

theorem bandsOfJumps :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Grid Replication Interior in
    ∀ {E : Type} {d k p : ℕ} (a z : E → Vertex (size d k)) (t : Fin (d+1))
      (r c : Fin (p+1) ↪o Fin (k+1)), (∀ i j, JumpAt a z d (r i) (c j) t) →
      ∃ (R C : Bands (size d k) p), ∃ h, Stops R h ∧ Jumps a z R C h := by
  intro E d k p a z t r c sample
  have interior : 0 < t.val ∧ t.val < d := by
    obtain ⟨v,w,_,_,hv,hw,_,_,before,after⟩ := sample 0 0
    omega
  let R := bands d r
  let C := bands d c
  let h : Fin p → Fin (size d k + 1) := fun i ↦
    ⟨R.lo i + t.val,by
      have bound : R.lo i + d ≤ size d k := R.valid i
      omega⟩
  refine ⟨R,C,h,?_,fun i j ↦ sample i.castSucc j.castSucc⟩
  intro i
  change R.lo i < R.lo i + t.val ∧ R.lo i + t.val < R.lo i + d
  omega

end GroupOptimization.DeltaModularIP.Shared.BoxGrid

/-! # Passing an omitted row by a jump across it -/

namespace GroupOptimization.DeltaModularIP.Shared.BoxGrid

theorem skip :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Grid Replication Interior in
    ∀ {n : ℕ} (S : Set (Fin (n+1))) (x : Bits (Fin (n+1))), 0 ∉ S →
      (∀ i j, i ∉ S → j ∉ S → i.val + 1 = j.val → x i = x j) →
      (∀ k ∈ S, ∃ i j, i < k ∧ k < j ∧ x i = x j ∧
        ∀ l ∈ S, i ≤ l → l ≤ j → l = k) → ∀ i ∉ S, x i = x 0 := by
  intro n S x _ next jump
  have along (i j : Fin (n+1)) (le : i ≤ j)
      (clean : ∀ u, i ≤ u → u ≤ j → u ∉ S) : x i = x j := by
    induction j using Fin.induction with
    | zero => exact congrArg x (le_antisymm le (Fin.zero_le i))
    | succ k ih =>
      by_cases eq : i = k.succ
      · exact congrArg x eq
      have lower : i ≤ k.castSucc := Nat.le_of_lt_succ (show i < k.succ from lt_of_le_of_ne le eq)
      exact (ih lower (fun u h h' ↦ clean u h (h'.trans Fin.castSucc_lt_succ.le))).trans
        (next _ _ (clean _ lower Fin.castSucc_lt_succ.le) (clean _ le le_rfl) rfl)
  intro u hu
  induction u using WellFoundedLT.induction with
  | ind u ih =>
    cases u using Fin.cases with
    | zero => rfl
    | succ k =>
      by_cases bad : k.castSucc ∈ S
      · obtain ⟨i,j,lt,gt,eq,only⟩ := jump _ bad
        have hi : i ∉ S := fun h ↦ lt.ne (only i h le_rfl (lt.trans gt).le)
        have before : i < k.succ := lt.trans Fin.castSucc_lt_succ
        have right := along k.succ j (show k.val + 1 ≤ j.val from gt) (by
          intro u lo up h
          exact (Fin.castSucc_lt_succ.trans_le lo).ne' (only u h (before.le.trans lo) up))
        exact right.trans (eq.symm.trans (ih i before hi))
      exact (next _ _ bad hu rfl).symm.trans (ih _ Fin.castSucc_lt_succ bad)

end GroupOptimization.DeltaModularIP.Shared.BoxGrid

/-! # Placing a subcubic face graph across the edges of a box -/

namespace GroupOptimization.DeltaModularIP.Shared.BoxGrid

open Grid Interior Function

theorem crossings :
    open Finset Matrix Module Binary Cap Saturation in
    open scoped Classical in
    open Relations Replication in
    ∀ {n m : ℕ} (B : Box n (m+1)), Injective B.cross ∧ Injective B.place ∧
      InteriorLines B B.cross ∧
      ∀ e i j, B.cross e ∈ sides i j → B.place (left e) = (i,j) ∨ B.place (right e) = (i,j) := by
  intro n m B
  refine ⟨?_,?_,⟨?_,?_⟩,?_⟩
  · rintro (⟨i,j⟩|⟨i,j⟩) (⟨k,l⟩|⟨k,l⟩) <;>
      simp [Box.cross,Box.rowMap,Box.colMap,Fin.ext_iff]
  · rintro ⟨i,j⟩ ⟨k,l⟩
    simp [Box.place,Box.rowMap,Box.colMap,Fin.ext_iff]
  · rintro i j ⟨(⟨u,v⟩|⟨u,v⟩),eq⟩
    · simp [Box.cross] at eq
    simp [Box.cross,Box.colMap,Fin.ext_iff] at eq
    omega
  · rintro i j ⟨(⟨u,v⟩|⟨u,v⟩),eq⟩
    · simp [Box.cross,Box.rowMap,Fin.ext_iff] at eq
      omega
    simp [Box.cross] at eq
  rintro (⟨u,v⟩|⟨u,v⟩) i j hit <;>
    simp [Box.cross,Box.place,left,right,sides,Box.rowMap,Box.colMap,Fin.ext_iff] at hit ⊢ <;>
    omega

private theorem four_sides {n : ℕ} (i j : Fin n) : (sides i j).ncard = 4 := by
  rw [sides,Set.ncard_insert_of_notMem (by simp [Fin.castSucc_lt_succ.ne]),
    Set.ncard_insert_of_notMem (by simp),Set.ncard_pair (by simp [Fin.castSucc_lt_succ.ne])]

theorem sparsity :
    open Finset Matrix Module Binary Cap Saturation in
    open scoped Classical in
    open Relations Replication in
    ∀ {I : Type} [Fintype I] {n m : ℕ} (B : Box n (m+1)) (g : I → Edge m),
      ThinGraph (left ∘ g) (right ∘ g) → Sparse (B.cross ∘ g) := by
  intro I _ n m B g thin i j full
  obtain ⟨_,inj,_,ends⟩ := crossings B
  let v := invFun B.place (i,j)
  have locate (w) (eq : B.place w = (i,j)) : w = v :=
    (leftInverse_invFun inj w).symm.trans (congrArg (invFun B.place) eq)
  let T := {k | (left ∘ g) k = v ∨ (right ∘ g) k = v}
  have sub : sides i j ⊆ (B.cross ∘ g) '' T := by
    intro e he
    obtain ⟨k,rfl⟩ := full he
    exact ⟨k,(ends (g k) i j he).imp (locate _) (locate _),rfl⟩
  have bound := ((Set.ncard_le_ncard sub).trans Set.ncard_image_le).trans (thin.2 v)
  rw [four_sides] at bound
  omega

end GroupOptimization.DeltaModularIP.Shared.BoxGrid

/-! # Quiet potentials on the exterior of a box -/

namespace GroupOptimization.DeltaModularIP.Shared.BoxGrid

open Grid

theorem exterior :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Replication Interior in
    ∀ {I : Type} {n m : ℕ} (B : Box n m) (f : I → Edge n), InteriorLines B f →
      ∀ x, Quiet f x → ∀ v, ¬ B.between v → x v = x (0,0) := by
  intro I n m B f inside x quiet
  have row (i : Fin (n+1)) (out : ¬ (B.row < i.val ∧ i.val < B.row + m))
      (j : Fin (n+1)) : x (i,j) = x (i,0) := by
    induction j using Fin.induction with
    | zero => rfl
    | succ k ih =>
      have step : x (i,k.castSucc) = x (i,k.succ) :=
        sub_eq_zero.mp (quiet (.inr (i,k)) fun hit ↦ out (inside.2 i k hit))
      exact step.symm.trans ih
  have col (j : Fin (n+1)) (out : ¬ (B.col < j.val ∧ j.val < B.col + m))
      (i : Fin (n+1)) : x (i,j) = x (0,j) := by
    induction i using Fin.induction with
    | zero => rfl
    | succ k ih =>
      have step : x (k.castSucc,j) = x (k.succ,j) :=
        sub_eq_zero.mp (quiet (.inl (k,j)) fun hit ↦ out (inside.1 k j hit))
      exact step.symm.trans ih
  rintro ⟨i,j⟩ outside
  by_cases h : B.row < i.val ∧ i.val < B.row + m
  · have miss : ¬ (B.col < j.val ∧ j.val < B.col + m) :=
      fun hit ↦ outside ⟨h.1,h.2,hit⟩
    exact (col j miss i).trans (row 0 (by simp) j)
  exact (row i h j).trans (col 0 (by simp) i)

end GroupOptimization.DeltaModularIP.Shared.BoxGrid
