import TrimodularIP.Linkage.LiftIntervals

/-!
# The two-segment lift path of §6.1

On each part we specify the full list of intervals and the selections
there. At every actual change the exposed face is exactly an edge, and
all sites changing at once take the same oriented unit step.
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.Linkage

open Circuits Sites Sites.Projection Matrix Finset
open scoped Classical

variable {ι κ : Type} [Fintype ι] {n k : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ : Fin n → ℤ} {I : Finset ι}
  {a b : Form n} {f : Fin (k+1) → ℝ}
  {h : LocalData D F γ I} {u : Fin k → I → Fin n → ℝ}

/-- If a boundary includes ties of non-minimizers only, the two
selections agree. Otherwise every changed coordinate moves on its
exposed bounded edge, with a position reading changing from zero to one. -/
structure LiftChange (D : Matrix ι (Fin n) ℤ) (I : Finset ι) (cost : Form n)
    (x y : I → Fin n → ℝ) : Prop where
  edge : ∀ p : I, x p ≠ y p →
    {z ∈ fiber D I {p.val} | cost z = cost (x p)} = segment ℝ (x p) (y p)
  unit : ∀ p : I, x p ≠ y p → ∃ r, position D r (x p) = 0 ∧ position D r (y p) = 1
  same : ∀ p q : I, x p ≠ y p → x q ≠ y q → y p - x p = y q - x q

theorem LiftIntervals.change (c : LiftIntervals h a b f u) {i j : Fin k}
    (hij : i.succ = j.castSucc) :
    LiftChange D I (Mix a b (f i.succ)) (u i) (u j) := by
  obtain ⟨hp,ht⟩ := c.segmentData.2.2.2 _ (c.cuts.bounds i.succ)
  have left := c.best i (f i.succ)
    ⟨(c.cuts.strict (show i.castSucc < i.succ from Fin.castSucc_lt_succ)).le,le_rfl⟩
  have right := c.best j (f i.succ)
    ⟨le_of_eq (congrArg f hij.symm),by
      rw [hij]
      exact (c.cuts.strict Fin.castSucc_lt_succ).le⟩
  refine ⟨fun p hn ↦ ht.edge hp p.property (left p) (right p) hn,
    fun p hn ↦ (left p).unit_change (right p) h p.property hn,?_⟩
  intro p q hne hne'
  obtain ⟨t,hlo,hhi⟩ := exists_between
    (c.cuts.strict (show j.castSucc < j.succ from Fin.castSucc_lt_succ))
  have down := c.better j t ⟨hlo,hhi⟩
  exact ht.same_step p.property q.property (left p) (right p) (left q) (right q)
    (down p _ (left p).1 hne.symm) (down q _ (left q).1 hne'.symm)

theorem LiftIntervals.positive (c : LiftIntervals h a b f u) : 0 < k := by
  by_contra! he
  have hh : (0 : Fin (k+1)) = Fin.last k := Fin.ext (by simp;omega)
  have ht := c.cuts.start
  rw [hh,c.cuts.finish] at ht
  exact one_ne_zero ht

/-- The first and last interval selections also agree with any optimal
lift choices for the corresponding endpoints. -/
def LiftRoute (h : LocalData D F γ I) (a b : Form n) : Prop :=
  ∃ (k : ℕ) (hk : 0 < k) (f : Fin (k+1) → ℝ) (u : Fin k → I → Fin n → ℝ),
    LiftIntervals h a b f u ∧
    (∀ p : I, ∀ x, Best D I a p x ↔ x = u ⟨0,hk⟩ p) ∧
    (∀ p : I, ∀ x, Best D I b p x ↔ x = u ⟨k-1,by omega⟩ p) ∧
    ∀ i j : Fin k, i.succ = j.castSucc → LiftChange D I (Mix a b (f i.succ)) (u i) (u j)

theorem unique_lift (h : LocalData D F γ I) (ha : ∀ x ∈ liftTieSet D I h, a x ≠ 0)
    (p : I) {y : Fin n → ℝ} (hy : Best D I a p y) (x) :
    Best D I a p x ↔ x = y := by
  refine ⟨fun hx ↦ ?_, by rintro rfl; exact hy⟩
  by_contra hn
  exact ha (x-y) ((mem_liftTieSet h).mpr ⟨_,p.property,_,hx.1,_,hy.1,hn,rfl⟩)
    (by rw [map_sub,hx.tie_eq hy h,sub_self])

theorem TieSegment.route (c : TieSegment D I (liftTieSet D I h) a b) :
    LiftRoute h a b := by
  obtain ⟨k,f,u,q⟩ := c.select
  let i : Fin k := ⟨0,q.positive⟩
  let j : Fin k := ⟨k-1,by have := q.positive;omega⟩
  refine ⟨k,q.positive,f,u,q,?_,?_,fun _ _ hij ↦ q.change hij⟩
  · intro p
    have h0 : f i.castSucc = 0 := q.cuts.start
    have hx := q.best i 0 ⟨h0.le,(q.cuts.bounds i.succ).1⟩ p
    have he : Mix a b 0 = a := by simp [Mix]
    rw [he] at hx
    exact unique_lift h (fun x hx ↦ (c.2.2.1 x hx).1) p hx
  intro p
  have hj : j.succ = Fin.last k := by
    apply Fin.ext
    change k - 1 + 1 = k
    exact Nat.sub_add_cancel q.positive
  have h1 : f j.succ = 1 := by rw [hj,q.cuts.finish]
  have hx := q.best j 1 ⟨(q.cuts.bounds j.castSucc).2,h1.ge⟩ p
  have he : Mix a b 1 = b := by simp [Mix]
  rw [he] at hx
  exact unique_lift h (fun x hx ↦ (c.2.2.1 x hx).2) p hx

theorem twoSegmentPath (h : LocalData D F γ I) (a b : Form n)
    (ga : Generic D a) (gb : Generic D b) (pa : PositiveOnE D I a) (pb : PositiveOnE D I b)
    (ha : ∀ i ∈ I, Set.InjOn a (Lifts D I i)) (hb : ∀ i ∈ I, Set.InjOn b (Lifts D I i)) :
    ∃ c, LiftRoute h a c ∧ LiftRoute h c b := by
  obtain ⟨c,hc,hc'⟩ := liftCostPath h a b ga gb pa pb ha hb
  exact ⟨c,hc.route,hc'.route⟩

end GroupOptimization.TrimodularIP.Linkage
