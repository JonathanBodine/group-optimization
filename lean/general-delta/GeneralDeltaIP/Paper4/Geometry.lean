import GeneralDeltaIP.Paper4.Gluing
import GeneralDeltaIP.MarkCycle.Results

/-! # Geometry of the port edges in any graphical realization -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S4.Center

open PortChart Binary BinaryCode
open Pruning (Tree)
open DisplayTree (Model)
open scoped Classical

variable {n m k b : ℕ} {A : Tree n m k} {u : Fin m} {j : Fin k}
    {W : DisplayTree.Space n} {V : PortChart.Space (Sites n k)} {D : Bundle A u}

theorem View.range (view : View A u D W V) (inc : A.meets u j) (t : Triple) :
    (∃ y ∈ V, y ∘ slot n j = t) ↔ allowed (D j).d t := by
  have valid := view.wings j inc
  constructor
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨x,_,matchX⟩ := (view.extends_all _).mp hy
    have link := matchX.2 j
    rw [ite_eq_left inc] at link
    exact (valid.exact _).mp ⟨_,link⟩
  intro h
  obtain ⟨z,hz⟩ := (valid.exact _).mpr h
  obtain ⟨x,hx,_,rfl⟩ := (Shore.segment_word ..).mp ((valid.projection z).mpr ⟨_,hz⟩)
  obtain ⟨y,hy,matchX⟩ := (view.represents _).mp hx
  have link := matchX.2 j
  rw [ite_eq_left inc] at link
  exact ⟨_,hy,valid.unique _ _ _ link hz⟩

theorem View.triangle (view : View A u D W V) (inc : A.meets u j)
    (two : (D j).d = 2) : Triangle V (slot n j) := by
  constructor
  · intro a b e
    have val := congrArg Fin.val e
    have hk := j.isLt
    fin_cases a <;> fin_cases b <;> simp [slot] at val ⊢ <;> omega
  intro a b c
  constructor
  · rintro ⟨y,hy,rfl,rfl,rfl⟩
    have good := (view.range inc (y ∘ slot n j)).mp ⟨y,hy,rfl⟩
    exact good.2.2.trans (ite_eq_left two)
  rintro rfl
  have good : allowed (D j).d ![a,b,a+b] := by simp [allowed,two]
  obtain ⟨y,hy,eq⟩ := (view.range inc _).mpr good
  exact ⟨_,hy,congrFun eq 0,congrFun eq 1,congrFun eq 2⟩

theorem View.geometry (view : View A u D W V) {G : Mark.Ends (Sites n k) (Fin b)}
    (graph : V = Mark.tension G) : network A u D G := by
  subst V
  intro j inc
  refine ⟨fun one loop ↦ ?_,fun two ↦ Mark.cycle _ _ (view.triangle inc two)⟩
  have good : allowed (D j).d ![1,0,0] := by simp [allowed,one]
  obtain ⟨_,⟨x,rfl⟩,eq⟩ := (view.range inc _).mpr good
  have h : x (G.head (slot n j 0)) - x (G.tail (slot n j 0)) = 1 := congrFun eq 0
  rw [loop,sub_self] at h
  exact zero_ne_one h

end GroupOptimization.GeneralDeltaIP.Paper.S4.Center
