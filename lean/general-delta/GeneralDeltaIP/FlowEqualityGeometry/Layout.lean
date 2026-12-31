import GeneralDeltaIP.FlowEqualityGeometry.Transfer

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Equality.Geometry

open Finset GainGraphs DirectedPaths
open scoped Classical

variable {V I G : Type} [AddCommGroup G] {f : I → Dart V} {γ : I → G}
    {R X : Finset V} {x y z : State V} {a b : G} {A B : Set V} {E F : Set I}
    {w h p l t n : ℕ}

variable {r c : ℕ} {wrap : Bool}

structure Layout (l t r c : ℕ) where
  n : ℕ
  w : ℕ
  high : ℕ
  top : ℕ
  bot : ℕ
  low : ℕ
  last : ℕ
  many : 400*l < n
  wide : l < w
  width : n+t*w ≤ c
  upper : l < high
  rise : high+l < top
  link : bot = top+(w+w+1)
  fall : bot+l < low
  lower : low+l < last
  rows : last < r

namespace Layout

variable (D : Layout l t r c) (M : Stage f γ R l r c wrap)

def start (i : Fin t) := D.n + i.val*D.w

theorem initial (i : Fin t) : D.n ≤ D.start i := Nat.le_add_right _ _

theorem end_le (i : Fin t) : D.start i + D.w ≤ c := by
  unfold start
  rw [Nat.add_assoc,← Nat.succ_mul]
  exact (Nat.add_le_add_left (Nat.mul_le_mul_right _ i.isLt) _).trans D.width

theorem distinct {i j : Fin t} (ne : i ≠ j) {v : ℕ} (a : D.start i ≤ v) (b : v < D.start i+D.w)
    (d : D.start j ≤ v) (e : v < D.start j+D.w) : False := by
  have sep {i j : Fin t} (lt : i < j) : D.start i + D.w ≤ D.start j := by
    unfold start
    rw [Nat.add_assoc,← Nat.succ_mul]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ lt) _
  rcases lt_or_gt_of_ne ne with h|h
  · exact b.not_ge ((sep h).trans d)
  exact e.not_ge ((sep h).trans a)

def dirty (X : Finset V) := univ.filter fun i : Fin t ↦
  ∃ v ∈ X, D.start i ≤ M.col v ∧ M.col v < D.start i+D.w

theorem hit (X : Finset V) : (D.dirty M X).card ≤ X.card := by
  by_cases empty : X = ∅
  · simp [dirty,empty]
  have : Nonempty V := by obtain ⟨x,_⟩ := nonempty_iff_ne_empty.mpr empty; exact ⟨x⟩
  choose! v mem lo hi using fun i (h : i ∈ D.dirty M X) ↦ (mem_filter.mp h).2
  refine card_le_card_of_injOn v mem ?_
  intro i a j b eq
  by_contra ne
  exact D.distinct ne (lo i a) (hi i a) (eq.symm ▸ lo j b) (eq.symm ▸ hi j b)

theorem window (i : Fin t) : Window M D.top D.bot (D.start i) D.w where
  height := by have := D.wide;rw [D.link];omega
  rows := by have := D.fall;have := D.lower;have := D.rows;omega
  cols := D.end_le i

theorem n_le : D.n ≤ c := (Nat.le_add_right _ _).trans D.width
theorem room (j : Fin D.n) : j.val < c := j.isLt.trans_le D.n_le
theorem key_room (i : Fin t) (j : Fin D.w) : D.start i + j.val < c :=
  (Nat.add_lt_add_left j.isLt _).trans_le (D.end_le i)

def pole (j : Fin D.n) (d : Bool) :=
  if d then M.root D.low j else mate (M.root D.high j)

def tip (j : Fin D.n) (d : Bool) :=
  if d then M.root D.last j else mate (M.root 0 j)

def mid (j : Fin D.n) := M.root D.top j

def out (i : Fin t) (X : Finset V) := outside R (D.window M i).bulk X

theorem spare {i j : Fin t} (ne : j ≠ i) (clean : i ∉ D.dirty M X) :
    (D.window M i).zone ⊆ D.out M j X := by
  rintro v ⟨a,_,_,b,c⟩
  exact ⟨mem_sdiff.mpr ⟨a,fun hv ↦ clean (mem_filter.mpr ⟨mem_univ _,v,hv,b,c⟩)⟩,
    fun h ↦ D.distinct ne h.1.2.2.2.1 h.1.2.2.2.2 b c⟩

theorem key_clean {i : Fin t} (clean : i ∉ D.dirty M X) (j : Fin D.w) :
    D.start i + j.val ∉ X.image M.col := by
  intro h
  obtain ⟨v,hv,e⟩ := mem_image.mp h
  exact clean (mem_filter.mpr ⟨mem_univ _,v,hv,by omega,by omega⟩)

theorem rail_free {j : Fin D.n} (clean : j ∉ M.loss D.n X) (i : Fin t) :
    {v | v ∈ R ∧ M.col v = j.val} ⊆ D.out M i X := by
  rintro v ⟨a,b⟩
  refine ⟨mem_sdiff.mpr ⟨a,M.entry b (M.loss_col clean)⟩,fun h ↦ ?_⟩
  exact j.isLt.not_ge ((D.initial i).trans (h.1.2.2.2.1.trans b.le))

theorem straight {j : Fin D.n} (clean : j ∉ M.loss D.n X) (i : Fin t)
    {a b : ℕ} (le : a ≤ b) (e : b < r) :
    Trip f γ (D.out M i X) Set.univ (M.root a j) (M.root b j) 0 :=
  M.shaft le e (D.room j) fun _ h _ _ q ↦ D.rail_free M clean i ⟨h,q⟩

theorem wrapped (closed : wrap) {j : Fin D.n} (clean : j ∉ M.loss D.n X) (i : Fin t) (d : Bool) :
    Connect f (D.out M i X) (D.pole M j d) (mate (D.pole M j (!d))) := by
  have := D.fall
  have := D.lower
  have := D.rows
  have := D.link
  have := D.rise
  have route := (M.back closed D.low D.high j (by omega) (by omega) (D.room j)).mono
    (D.rail_free M clean i)
  cases d <;> simp [pole,mate_twice]
  · exact route.flip
  exact route

theorem roots {T} (hub : Hub f (R \ X) T) {j : Fin D.n} (clean : j ∉ M.loss D.n X) :
    D.mid M j ∈ T ∧ ∀ d, D.pole M j d ∈ T ∧ D.tip M j d ∈ T := by
  have := D.fall
  have := D.lower
  have := D.rows
  have := D.link
  have := D.rise
  have mem (i) (h : i < r) := M.loss_hub hub clean h
  refine ⟨mem _ (by omega),fun d ↦ ?_⟩
  cases d
  · exact ⟨hub.stable _ (mem _ (by omega)),hub.stable _ (mem _ (by omega))⟩
  exact ⟨mem _ (by omega),mem _ D.rows⟩

end Layout

end GroupOptimization.GeneralDeltaIP.Flow.Equality.Geometry
