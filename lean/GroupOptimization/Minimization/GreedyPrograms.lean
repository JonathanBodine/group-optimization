import GroupOptimization.Minimization.Packs
import GroupOptimization.Minimization.Vectors

/-!
# Rank arrays and greedy columns

Orders are dense arrays of ranks. Computing a coordinate asks for the values on the
two masks cut out by the rank at that vertex. The postcondition records bounds for
these actual greedy coordinates, including the queries used to form them.
-/

namespace GroupOptimization.GroupSFM

open GroupOptimization.SchrijverSFM GroupOptimization.RationalTape

namespace Schrijver

def greedySize (R : ℕ) := 2 * (R + R + 1)

def Pack.table {n k : ℕ} (P : Pack n k) (f : ValueFunction n) :
    Matrix (Fin k) (Fin n) ℚ :=
  fun i ↦ greedy f (P.ord i)

end Schrijver

namespace Machine

open Schrijver

namespace Value

variable {n k : ℕ}

def order (o : Order n) := vec n fun i ↦ idx (o i).val

def pack (P : Pack n k) := pair (vec k fun i ↦ order (P.ord i)) (.rats P.wt)

theorem order_words (o : Order n) : (order o).words ≤ n*n+n+1 := by
  simp only [order, words]
  gcongr
  calc
    _ ≤ ∑ _i : Fin n, n := Finset.sum_le_sum fun i _ ↦ (o i).isLt
    _ = _ := by simp

theorem pack_words (P : Pack n k) :
    (pack P).words ≤ k*(n*n+n+1) + k + 1 + (k+k+1) + 1 := by
  rw [pack, words, words, rats_words]
  gcongr
  calc
    _ ≤ ∑ _i : Fin k, (n*n+n+1) := Finset.sum_le_sum fun i _ ↦ order_words (P.ord i)
    _ = _ := by simp

theorem pack_width {B : ℕ} {P : Pack n k} (hw : ∀ i, ratSize (P.wt i) ≤ B) :
    (pack P).width ≤ B := by
  rw [pack, width]
  refine max_le ?_ (rats_width hw)
  simp [order, width]

end Value

universe w

variable {Ω : Type w} {E : Env Ω} {n k : Ω → ℕ} {R : Ω → ℕ → ℕ}
variable {o : ∀ u, Order (n u)} {f : ∀ u, ValueFunction (n u)}
variable {P : ∀ u, Pack (n u) (k u)}

theorem growth_greedy (h : Growth E R) : Growth E (fun u B ↦ greedySize (R u B)) :=
  (Growth.const 2).mul ((h.add h).add (.const 1))

namespace Run

theorem idOrder (hn : SP E (fun u ↦ .idx (n u))) :
    SP E (fun u ↦ .order (Equiv.refl (Fin (n u)))) :=
  hn.vec fun _ _ hi ↦ hi

theorem start (hn : SP E (fun u ↦ .idx (n u))) :
    SP E (fun u ↦ .pack (Pack.start (n u))) := by
  have h := hn.add (.one E)
  refine both (h.vec fun _ l _ ↦ hn.idOrder.pull l) (h.vector ?_)
  intro D _ hi
  exact ((hi.eq (.zero D)).iteQ (.oneQ D) (.zeroQ D)).congr fun i ↦ by
    simp [Pack.start]

theorem rank (ho : SP E (fun u ↦ .order (o u))) {i : ∀ u, Fin (n u)}
    (hi : SP E (fun u ↦ .idx (i u).val)) :
    SP E (fun u ↦ .idx (o u (i u)).val) :=
  ho.get (i := i) hi

theorem orderAt (hp : SP E (fun u ↦ .pack (P u))) {j : ∀ u, Fin (k u)}
    (hj : SP E (fun u ↦ .idx (j u).val)) :
    SP E (fun u ↦ .order ((P u).ord (j u))) :=
  hp.fst.get (i := j) hj

theorem weightAt (hp : SP E (fun u ↦ .pack (P u))) {j : ∀ u, Fin (k u)}
    (hj : SP E (fun u ↦ .idx (j u).val)) :
    SP E (fun u ↦ .rat ((P u).wt (j u))) :=
  hp.snd.entry hj

end Run

theorem Evaluates.greedyColumn (ev : Evaluates E f R) (ho : SP E (fun u ↦ .order (o u))) :
    Run E (fun u ↦ .rats (greedy (f u) (o u)))
      (fun u B ↦ ∀ v, ratSize (greedy (f u) (o u) v) ≤ greedySize (R u B)) := by
  refine ho.len.tab (post := fun u v B ↦
    ratSize (greedy (f u) (o u) v) ≤ greedySize (R u B)) fun D l hi ↦ ?_
  have hr := (ho.pull l).rank hi
  have a := (ho.len.pull l).mask
    (X := fun i ↦ Finset.univ.filter fun v ↦ o i.1 v ≤ o i.1 i.2)
    (fun _ s hj ↦ (((ho.pull (s.trans l)).rank hj).le (hr.pull s)).iff
      fun j ↦ by simp)
  have b := (ho.len.pull l).mask
    (X := fun i ↦ Finset.univ.filter fun v ↦ o i.1 v < o i.1 i.2)
    (fun _ s hj ↦ (((ho.pull (s.trans l)).rank hj).lt (hr.pull s)).iff
      fun j ↦ by simp)
  have hc := (ev.query l a).pair (ev.query l b)
  refine (hc.inst (y := fun i ↦ .rat (greedy (f i.1) (o i.1) i.2)) .subQ
    (fun _ ↦ rfl)).weaken fun i B h ↦ ?_
  unfold greedy greedySize
  exact (ratSize_sub ..).trans (Nat.mul_le_mul_left _
    (Nat.add_le_add_right (Nat.add_le_add h.1 h.2) 1))

theorem Evaluates.greedyTable (ev : Evaluates E f R) (hp : SP E (fun u ↦ .pack (P u))) :
    Run E (fun u ↦ .mat ((P u).table (f u)))
      (fun u B ↦ ∀ i v, ratSize (greedy (f u) ((P u).ord i) v) ≤ greedySize (R u B)) :=
  hp.snd.len.tab (post := fun u i B ↦
    ∀ v, ratSize (greedy (f u) ((P u).ord i) v) ≤ greedySize (R u B))
    fun _ l hi ↦ (ev.pull l).greedyColumn ((hp.pull l).orderAt hi)

theorem Run.point (hn : SP E (fun u ↦ .idx (n u))) (hp : SP E (fun u ↦ .pack (P u)))
    (ht : SP E (fun u ↦ .mat ((P u).table (f u)))) :
    SP E (fun u ↦ .rats (SchrijverSFM.point (f u) (P u).mix)) := by
  refine hn.vector fun D l hi ↦ ?_
  have h := (hp.snd.len.pull l).sumQ
    (x := fun i j ↦ (P i.1).wt j * greedy (f i.1) ((P i.1).ord j) i.2)
    fun _ r hj ↦ ((hp.pull (r.trans l)).weightAt hj).mulQ
      (((ht.pull (r.trans l)).line hj).entry (hi.pull r))
  exact h.congr fun i ↦ by rw [Pack.point_eq]

end Machine

end GroupOptimization.GroupSFM
