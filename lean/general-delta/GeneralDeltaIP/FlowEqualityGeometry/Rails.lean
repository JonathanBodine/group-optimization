import GeneralDeltaIP.FlowEqualityGeometry.Layout
import GeneralDeltaIP.FlowEqualityGeometry.Protect

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Equality.Geometry

open Finset GainGraphs DirectedPaths
open scoped Classical

variable {V I G : Type} [AddCommGroup G] {f : I → Dart V} {γ : I → G}
    {R X : Finset V} {x y z : State V} {a b : G} {A B : Set V} {E F : Set I}
    {w h p l t n : ℕ}

namespace Layout

variable {r c : ℕ} {wrap : Bool}
    (D : Layout l t r c) (M : Stage f γ R l r c wrap)

theorem safe (i : Fin t) {v} (h : v ∈ (D.window M i).bulk) :
    D.top < M.row v ∧ M.row v ≤ D.bot := ⟨h.2.1,h.1.2.2.1⟩

theorem above (i : Fin t) (sz : X.card ≤ l) {j k : ℕ}
    (cj : j < c) (ck : k < c) (hj : j ∉ X.image M.col) (hk : k ∉ X.image M.col)
    {a b : ℕ} (space : a+l < b) (small : b ≤ D.top) :
    Trip f γ (D.out M i X) Set.univ (M.root a j) (M.root b k) 0 := by
  have endRow := (D.window M i).rows
  have := D.link
  apply M.transfer sz space (by omega) cj ck hj hk
  · intro bad
    have q := (D.safe M i bad).1
    rw [M.row_root _ _ (by omega) cj] at q;omega
  exact fun v h le ↦ (D.safe M i h).1.not_ge (le.2.trans small)

theorem below (i : Fin t) (sz : X.card ≤ l) {j k : ℕ}
    (cj : j < c) (ck : k < c) (hj : j ∉ X.image M.col) (hk : k ∉ X.image M.col)
    {a b : ℕ} (space : a+l < b) (high : D.bot ≤ a) (endRow : b < r)
    (free : (M.root a j).1 ∉ (D.window M i).bulk) :
    Trip f γ (D.out M i X) Set.univ (M.root a j) (M.root b k) 0 :=
  M.transfer sz space endRow cj ck hj hk free
    fun _ h le ↦ le.1.not_ge ((D.safe M i h).2.trans high)

theorem alive (i : Fin t) {j : Fin D.n} (clean : j ∉ M.loss D.n X) {a} (ha : a < r) :
    (M.root a j).1 ∉ (D.window M i).bulk :=
  (D.rail_free M clean i (show (M.root a j).1 ∈ _ from
    ⟨M.mem _ _ ha (D.room j),M.col_root _ _ ha (D.room j)⟩)).2

theorem low_lt : D.low < r := by have := D.rows;have := D.lower;omega

theorem center (i : Fin t) (sz : X.card ≤ l) {j k : Fin D.n}
    (hj : j ∉ M.loss D.n X) (hk : k ∉ M.loss D.n X) :
    Access f γ (D.out M i X) (D.pole M k) (D.mid M j) 0 := by
  have := D.link
  have first := D.above M i sz (D.room k) (D.room j) (M.loss_col hk) (M.loss_col hj)
    D.rise le_rfl
  have middle := D.straight M hj i (show D.top ≤ D.bot by omega) (D.window M i).rows
  have last := D.below M i sz (D.room j) (D.room k) (M.loss_col hj) (M.loss_col hk)
    D.fall le_rfl D.low_lt (D.alive M i hj (D.window M i).rows)
  constructor
  · simpa [pole,mate_twice,mid] using first
  simpa [pole,mid] using middle.trans last

theorem outer (i : Fin t) (sz : X.card ≤ l) {j k : Fin D.n}
    (hj : j ∉ M.loss D.n X) (hk : k ∉ M.loss D.n X) (d : Bool) :
    Connect f (D.out M i X) (D.pole M j d) (D.tip M k d) ∧
    Connect f (D.out M i X) (mate (D.tip M k (!d))) (D.pole M j d) := by
  have := D.rise
  have := D.link
  have := D.fall
  have front := (D.above M i sz (D.room k) (D.room j) (M.loss_col hk) (M.loss_col hj)
    (show 0+l < D.high by simpa using D.upper) (by omega)).connect
  have middle := (D.straight M hj i (show D.high ≤ D.low by omega) D.low_lt).connect
  have rear := (D.below M i sz (D.room j) (D.room k) (M.loss_col hj) (M.loss_col hk)
    D.lower (by omega) D.rows (D.alive M i hj D.low_lt)).connect
  cases d
  · exact ⟨front.flip,(middle.trans rear).flip⟩
  refine ⟨rear,?_⟩
  simpa [tip,pole,mate_twice] using front.trans middle

theorem exit (i : Fin t) (sz : X.card ≤ l) {k : Fin D.n}
    (hk : k ∉ M.loss D.n X) (d : Bool) :
    ∃ z, Trip f γ (D.out M i X) Set.univ ((D.window M i).port (d,z)) (D.pole M k d) 0 := by
  obtain ⟨z,hz⟩ := fresh M.col X (D.start i) (sz.trans_lt D.wide)
  refine ⟨z,?_⟩
  cases d
  · exact (D.above M i sz (D.room k) (D.key_room i z) (M.loss_col hk) hz D.rise le_rfl).flip
  exact D.below M i sz (D.key_room i z) (D.room k) hz (M.loss_col hk)
    D.fall le_rfl D.low_lt (fun hit ↦ hit.2.2.1 z rfl)

theorem contact (i : Fin t) {v} (hv : v ∈ (D.window M i).bulk) :
    ∃ (x : State V) (a : G), x.1 = v ∧
      ∀ j, j ≠ i → ∀ X : Finset V, X.card ≤ l → i ∉ D.dirty M X → ∀ k, k ∉ M.loss D.n X →
        Access f γ (D.out M j X) (D.pole M k) x a := by
  obtain ⟨_,_,_,s,t,x,a,e,enter,leave⟩ := hv
  refine ⟨x,a,e,fun j ne X sz clean k hk ↦ ?_⟩
  have sub := D.spare M ne clean
  have first := D.above M j sz (D.room k) (D.key_room i s) (M.loss_col hk)
    (D.key_clean M clean s) D.rise le_rfl
  have last := D.below M j sz (D.key_room i t) (D.room k) (D.key_clean M clean t)
    (M.loss_col hk) D.fall le_rfl D.low_lt (sub leave.last).2
  constructor
  · simpa [pole,mate_twice] using first.trans (enter.mono sub le_rfl)
  simpa [pole] using (leave.mono sub le_rfl).trans last

def rack (persist : HubPersistent f R l) (h : ℕ) : Rack f γ R h l t where
  n := D.n
  many := D.many
  w := D.w
  port i := (D.window M i).port
  bulk i := (D.window M i).bulk
  pole := D.pole M
  tip := D.tip M
  mid := D.mid M
  dirty := D.dirty M
  hit := D.hit M
  miss := M.loss D.n
  loss := fun _ sz ↦ M.loss_card persist sz D.n_le
  mono := fun _ _ sub ↦ M.loss_mono sub
  hub := fun _ _ _ hub _ live ↦ D.roots M hub live
  apart := fun _ _ ne ↦ Set.disjoint_left.mpr fun _ a b ↦
    D.distinct ne a.1.2.2.2.1 a.1.2.2.2.2 b.1.2.2.2.1 b.1.2.2.2.2
  link := fun i ↦ (D.window M i).protect D.link h
  center := fun i _ sz _ a _ b ↦ D.center M i sz a b
  outer := fun i _ sz _ a _ b ↦ D.outer M i sz a b
  exit := fun i _ sz _ b ↦ D.exit M i sz b
  contact := fun i _ hit ↦ D.contact M i hit

theorem wrapRack (persist : HubPersistent f R l) (h : ℕ) (closed : wrap) :
    (D.rack M persist h).Wrap :=
  fun i _ _ _ live d ↦ D.wrapped M closed live i d

end Layout

end GroupOptimization.GeneralDeltaIP.Flow.Equality.Geometry
