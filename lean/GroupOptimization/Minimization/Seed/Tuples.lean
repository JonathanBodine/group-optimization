import GroupOptimization.Minimization.Seed.Trace

namespace GroupOptimization.GroupSFM.Machine.Seed.Tuple

/-- Ordinary arithmetic executions used only at a fixed finite set of tuple inputs. -/
def Gives (x : Value) (p : Code) (y : Value) := ∃ t, Exec silent p x t y

variable {x y z : Value} {p q r : Code} {n k : ℕ}

theorem Gives.prim {a : Prim} (h : a.eval x = some y) : Gives x (.prim a) y :=
  ⟨_,.prim h⟩

theorem Gives.pair (a : Gives x p y) (b : Gives x q z) : Gives x (.pair p q) (.pair y z) := by
  obtain ⟨_,ha⟩ := a
  obtain ⟨_,hb⟩ := b
  exact ⟨_,.pair ha hb⟩

theorem Gives.comp (a : Gives x p y) (b : Gives y q z) : Gives x (.comp p q) z := by
  obtain ⟨_,ha⟩ := a
  obtain ⟨_,hb⟩ := b
  exact ⟨_,.comp ha hb⟩

theorem Gives.fst (a : Gives x p (.pair y z)) : Gives x (.comp p (.prim .fst)) y :=
  a.comp (.prim rfl)

theorem Gives.snd (a : Gives x p (.pair y z)) : Gives x (.comp p (.prim .snd)) z :=
  a.comp (.prim rfl)

theorem Gives.get {v : Fin n → Value} (i : Fin n) (a : Gives x p (.vec n v))
    (b : Gives x q (.idx i.val)) : Gives x (.comp (.pair p q) (.prim .get)) (v i) :=
  (a.pair b).comp (.prim (by simp [Prim.eval,i.isLt]))

theorem Gives.loop {s : ℕ → Value} (a : Gives x p (.idx n)) (b : Gives x q (s 0))
    (h : ∀ i : Fin n, Gives (.pair x (.pair (.idx i.val) (s i.val))) r (s (i.val+1))) :
    Gives x (.loop p q r) (s n) := by
  obtain ⟨_,ha⟩ := a
  obtain ⟨_,hb⟩ := b
  choose c he using h
  exact ⟨_,.loop (y := s) ha hb he⟩

def row (a : Fin k → ℚ) := Value.vec k fun j ↦ .rat (a j)

theorem same (a b : Fin k → ℚ) :
    Gives (.pair (row a) (row b)) .sameTuple (.bit (decide (a = b))) := by
  let ok := fun j ↦ ∀ i : Fin k, i.val < j → a i = b i
  let s := fun j ↦ Value.bit (decide (ok j))
  have all : ok k ↔ a = b :=
    ⟨fun h ↦ funext (fun i ↦ h i i.isLt), fun h i _ ↦ congrFun h i⟩
  have last : s k = .bit (decide (a = b)) := by simp [s,all]
  rw [← last]
  have l : Gives (.pair (row a) (row b)) (.prim .fst) (row a) := .prim rfl
  have r : Gives (.pair (row a) (row b)) (.prim .snd) (row b) := .prim rfl
  have m := l.comp (Gives.prim (a := .len) (y := .idx k) rfl)
  have n := r.comp (Gives.prim (a := .len) (y := .idx k) rfl)
  have init := (m.pair n).comp (Gives.prim (a := .eq) (y := s 0) (by simp [Prim.eval,s,ok]))
  refine Gives.loop (s := s) m init ?_
  intro i
  let u := (Value.pair (row a) (row b)).pair (.pair (.idx i.val) (s i.val))
  have left : Gives u (.prim .fst) (.pair (row a) (row b)) := .prim rfl
  have right : Gives u (.prim .snd) (.pair (.idx i.val) (s i.val)) := .prim rfl
  have h := left.fst.get i right.fst
  have g := left.snd.get i right.fst
  have le := (h.pair g).comp (Gives.prim (a := .leQ) (y := .bit (decide (a i ≤ b i))) rfl)
  have ge := (g.pair h).comp (Gives.prim (a := .leQ) (y := .bit (decide (b i ≤ a i))) rfl)
  have eq := (le.pair ge).comp (Gives.prim (a := .and) (y := .bit (decide (a i = b i)))
    (by simp [Prim.eval,le_antisymm_iff]))
  have next : ok (i.val+1) ↔ ok i.val ∧ a i = b i := by
    constructor
    · exact fun h ↦ ⟨fun j hj ↦ h j (by omega), h i (by omega)⟩
    · rintro ⟨h,e⟩ j hj
      by_cases he : j = i
      · exact he.symm ▸ e
      · exact h j (by have := mt Fin.ext he; omega)
  exact (right.snd.pair eq).comp (.prim (by simp [Prim.eval,s,next]))

def table (f : Fin n → Fin k → ℚ) := Value.vec n fun i ↦ row (f i)

theorem index {f : Fin n → Fin k → ℚ} (hf : Function.Injective f) (j : Fin n) :
    Gives (.pair (table f) (row (f j))) .residueIndex (.idx j.val) := by
  let s := fun t ↦ Value.idx (if j.val < t then j.val else 0)
  have last : s n = .idx j.val := by simp [s]
  rw [← last]
  have h : Gives (.pair (table f) (row (f j))) (.prim .fst) (table f) := .prim rfl
  have len := h.comp (Gives.prim (a := .len) (y := .idx n) rfl)
  have init := (len.pair len).comp (Gives.prim (a := .sub) (y := s 0) (by simp [Prim.eval,s]))
  refine Gives.loop (s := s) len init ?_
  intro i
  let u := (Value.pair (table f) (row (f j))).pair (.pair (.idx i.val) (s i.val))
  have l : Gives u (.prim .fst) (.pair (table f) (row (f j))) := .prim rfl
  have r : Gives u (.prim .snd) (.pair (.idx i.val) (s i.val)) := .prim rfl
  have test := ((l.fst.get i r.fst).pair l.snd).comp (same (f i) (f j))
  obtain ⟨_,he⟩ := test
  by_cases e : i = j
  · simp only [decide_eq_true (congrArg f e)] at he
    have hstep : s (i.val+1) = .idx i.val := by simp [s,e]
    rw [hstep]
    obtain ⟨_,hi⟩ := r.fst
    exact ⟨_,.branchT he hi⟩
  · simp only [decide_eq_false (mt (@hf i j) e)] at he
    have hstep : s (i.val+1) = s i.val := by
      have := mt Fin.ext e
      simp only [s]
      split_ifs <;> congr 1 <;> omega
    rw [hstep]
    obtain ⟨_,hi⟩ := r.snd
    exact ⟨_,.branchF he hi⟩

end GroupOptimization.GroupSFM.Machine.Seed.Tuple
