import GroupOptimization.CongruencySubmodular.Data.CutData
import GroupOptimization.Minimization.Seed.Layers

/-!
# Unit-capacity directed cuts

Record the residual orientation by one bit per arc. A search labels each
new vertex with the orientations that would result from augmenting to it.
Reversing one more edge changes the capacity of every cut by the difference
of its two membership indicators. This gives the usual augmenting path
certificate without a separate representation of paths.
-/

noncomputable section
namespace GroupOptimization.CongruencySubmodular.Cuts.UnitFlow
open GroupSFM GroupSFM.Machine
variable {n k : ℕ}

structure Graph (n k : ℕ) where
  a : Fin k → Fin n
  b : Fin k → Fin n
  on : Fin k → Bool

abbrev Flags (k : ℕ) := Finset (Fin k)
abbrev Labels (n k : ℕ) := Fin n → Bool × Flags k

def flip (F : Flags k) (i : Fin k) := if i ∈ F then F.erase i else insert i F

namespace Graph

variable (A : Graph n k) (F : Flags k) (s t : Fin n)

def tail (i : Fin k) := if i ∈ F then A.b i else A.a i
def head (i : Fin k) := if i ∈ F then A.a i else A.b i
def val (X : Flags n) (i : Fin k) : ℚ :=
  if A.on i = true ∧ A.tail F i ∈ X ∧ A.head F i ∉ X then 1 else 0
def cap (X : Flags n) := ∑ i, A.val F X i

def ind (X : Flags n) (v : Fin n) : ℚ := if v ∈ X then 1 else 0

theorem delta {i : Fin k} (hi : A.on i = true) (X : Flags n) :
    A.cap (flip F i) X = A.cap F X + ind X (A.head F i) - ind X (A.tail F i) := by
  have h : A.cap (flip F i) X - A.cap F X =
      A.val (flip F i) X i - A.val F X i := by
    unfold cap
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
    · intro j _ hji
      apply sub_eq_zero.mpr
      by_cases h : i ∈ F <;> by_cases g : j ∈ F <;> simp [val, head, tail, flip, h, hji, g]
    · simp
  suffices A.val (flip F i) X i - A.val F X i =
      ind X (A.head F i) - ind X (A.tail F i) by linarith
  by_cases h : i ∈ F <;> by_cases a : A.a i ∈ X <;> by_cases b : A.b i ∈ X <;>
    simp [val, head, tail, flip, h, a, b, hi, ind]

def seen (L : Labels n k) : Flags n := Finset.univ.filter fun v ↦ (L v).1 = true
@[local simp] theorem mem_seen {L : Labels n k} {v} :
    v ∈ seen L ↔ (L v).1 = true := by
  simp [seen]

def live (L : Labels n k) (i : Fin k) : Prop :=
  A.on i = true ∧ A.tail F i ∈ seen L ∧ A.head F i ∉ seen L

instance (L : Labels n k) (i) : Decidable (A.live F L i) := by unfold live; infer_instance

def extend (L : Labels n k) (i : Fin k) : Labels n k :=
  fun v ↦ if v = A.head F i then (true, flip (L (A.tail F i)).2 i) else L v

def step (L : Labels n k) : Labels n k :=
  if h : ∃ i, A.live F L i then A.extend F L (pick h) else L

def search : ℕ → Labels n k
  | 0 => fun v ↦ (decide (v = s), F)
  | j+1 => A.step F (search j)

theorem seen_extend (L : Labels n k) (i) :
    seen (A.extend F L i) = insert (A.head F i) (seen L) := by
  ext v
  by_cases h : v = A.head F i <;> simp [extend, h]

/-- Augmenting to a reached vertex preserves all edges whose heads remain unseen.
On every cut, the change in capacity depends only on the path endpoints. -/
def Good (L : Labels n k) : Prop :=
  s ∈ seen L ∧ ∀ v ∈ seen L,
    (∀ i, A.head F i ∉ seen L → (i ∈ (L v).2 ↔ i ∈ F)) ∧
    ∀ X, A.cap (L v).2 X = A.cap F X + ind X v - ind X s

theorem grow {L : Labels n k} (hl : A.Good F s L) {i} (hi : A.live F L i) :
    A.Good F s (A.extend F L i) := by
  unfold Good
  rw [seen_extend]
  refine ⟨Finset.mem_insert_of_mem hl.1, fun v hv ↦ ?_⟩
  by_cases e : v = A.head F i
  · subst v
    simp only [extend, ite_true]
    obtain ⟨same, eq⟩ := hl.2 _ hi.2.1
    constructor
    · intro j hj
      have ne : j ≠ i := fun h ↦ hj (by rw [h]; simp)
      have iff := same j (fun h ↦ hj (Finset.mem_insert_of_mem h))
      unfold flip
      split <;> simp [ne, iff]
    · intro X
      rw [delta _ _ hi.1, eq]
      have hm := same i hi.2.2
      let G := (L (A.tail F i)).2
      have hh : A.head G i = A.head F i := by unfold head; simp only [show i ∈ G ↔ i ∈ F from hm]
      have ht : A.tail G i = A.tail F i := by unfold tail; simp only [show i ∈ G ↔ i ∈ F from hm]
      rw [hh, ht]
      ring
  · rw [show A.extend F L i v = L v by simp [extend, e]]
    obtain ⟨same, eq⟩ := hl.2 v ((Finset.mem_insert.mp hv).resolve_left e)
    exact ⟨fun j hj ↦ same j (fun h ↦ hj (Finset.mem_insert_of_mem h)), eq⟩

theorem good (j) : A.Good F s (A.search F s j) := by
  induction j with
  | zero =>
    refine ⟨by simp [search], fun v hv ↦ ?_⟩
    simp [search] at hv
    simp [hv, search]
  | succ j ih =>
    rw [search, step]
    split
    · exact grow _ _ _ ih (pick_spec _)
    · exact ih

theorem done (j) : (¬ ∃ i, A.live F (A.search F s j) i) ∨
    j < (seen (A.search F s j)).card := by
  induction j with
  | zero => exact .inr (Finset.card_pos.mpr ⟨_, (A.good F s 0).1⟩)
  | succ j ih =>
    rw [search, step]
    split
    next h =>
      have hj := ih.resolve_left (not_not.mpr h)
      right
      rw [seen_extend, Finset.card_insert_of_notMem (pick_spec h).2.2]
      omega
    next h => exact .inl h

def reach := seen (A.search F s n)
def nextFlags := if t ∈ A.reach F s then (A.search F s n t).2 else F

theorem closed : A.cap F (A.reach F s) = 0 := by
  have h := (A.done F s n).resolve_right
    (not_lt.mpr (by simpa using Finset.card_le_univ (seen (A.search F s n))))
  exact Finset.sum_eq_zero fun i _ ↦ ite_eq_right fun hi ↦ h ⟨i, hi⟩

theorem decrease (h : t ∈ A.reach F s) (X : Flags n)
    (hs : s ∈ X) (ht : t ∉ X) :
    A.cap (A.nextFlags F s t) X = A.cap F X - 1 := by
  rw [nextFlags, ite_eq_left h, ((A.good F s n).2 t h).2]
  simp [ind, hs, ht]

def iterate : ℕ → Flags k
  | 0 => ∅
  | j+1 => A.nextFlags (iterate j) s t

theorem change (X Y : Flags n) (hx : s ∈ X) (hx' : t ∉ X)
    (hy : s ∈ Y) (hy' : t ∉ Y) (j) : A.cap (A.iterate s t j) X - A.cap (A.iterate s t j) Y =
      A.cap ∅ X - A.cap ∅ Y := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [iterate]
    by_cases h : t ∈ A.reach (A.iterate s t j) s
    · rw [decrease _ _ _ _ h X hx hx',
        decrease _ _ _ _ h Y hy hy']
      linarith
    · rw [nextFlags, ite_eq_right h, ih]

theorem nonneg (X) : 0 ≤ A.cap F X :=
  Finset.sum_nonneg fun _ _ ↦ by unfold val; split <;> norm_num

/-- Each augmentation lowers the residual capacity of the singleton source cut by
one. Its initial capacity is at most the number of arcs. -/
theorem progress (ne : s ≠ t) (j : ℕ) :
    t ∈ A.reach (A.iterate s t j) s → (j : ℚ) < k := by
  have h (r) : t ∈ A.reach (A.iterate s t r) s →
      A.cap (A.iterate s t r) {s} + (r : ℚ) ≤ k := by
    induction r with
    | zero =>
      intro _
      calc
        _ ≤ ∑ _ : Fin k, (1 : ℚ) := by
          simp only [Nat.cast_zero, add_zero]
          exact Finset.sum_le_sum fun i _ ↦ by unfold val; split <;> norm_num
        _ = _ := by simp
    | succ r ih =>
      rw [iterate]
      by_cases h : t ∈ A.reach (A.iterate s t r) s
      · intro _
        rw [decrease _ _ _ _ h {s} (by simp) (by simp [ne.symm])]
        push_cast
        linarith [ih h]
      · rw [nextFlags, ite_eq_right h]
        exact fun a ↦ (h a).elim
  intro ht
  have hp := A.nonneg (A.nextFlags (A.iterate s t j) s t) {s}
  rw [decrease _ _ _ _ ht {s} (by simp) (by simp [ne.symm])] at hp
  linarith [h j ht]

def solve := A.reach (A.iterate s t k) s

theorem optimal (ne : s ≠ t) :
    s ∈ A.solve s t ∧ t ∉ A.solve s t ∧
    ∀ Y, s ∈ Y → t ∉ Y → A.cap ∅ (A.solve s t) ≤ A.cap ∅ Y := by
  have hs : s ∈ A.solve s t := (A.good _ s n).1
  have ht : t ∉ A.solve s t := fun h ↦ by
    linarith [A.progress s t ne k h,
      A.nonneg (A.iterate s t k) {s}]
  refine ⟨hs, ht, fun Y hy hy' ↦ ?_⟩
  have eq := A.change s t _ Y hs ht hy hy' k
  unfold solve at eq
  rw [closed] at eq
  unfold solve
  linarith [A.nonneg (A.iterate s t k) Y]

end Graph

end GroupOptimization.CongruencySubmodular.Cuts.UnitFlow
