import TrimodularIP.Linkage.Three

/-! # Two universal summands from an obstructed triple-sum certificate -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Linkage

open Circuits Representatives Sites Sites.Projection Matrix Finset Function
open scoped Classical

variable {ι κ τ : Type} [Fintype ι] {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ r : Fin n → ℤ} {I J S T : Finset ι}
  {x y z d : Fin n → ℝ} {i j a b : ι} {P c : Form n}

variable {k l m : κ} {v e : Fin n → ℝ}


theorem ordered (h : LocalData D F γ I) (hx : x ∈ Lifts D I i)
    (hp : P = triple F k l m) (hpos : 1 ≤ P x) :
    ∃ k l m, P = triple F k l m ∧ centered F k x = 2/3 ∧ centered F l x = 2/3 := by
  have he := hp.trans (triple.last _ _ _ _)
  rcases hits_two h hx hp hpos with e|e
  · rcases hits_two h hx ((hp.trans (triple.swap _ _ _ _)).trans (triple.last _ _ _ _)) hpos
      with f|f
    · exact ⟨_,_,_,hp,e,f⟩
    exact ⟨_,_,_,he,e,f⟩
  rcases hits_two h hx he hpos with f|f
  · exact ⟨_,_,_,hp,f,e⟩
  exact ⟨_,_,_,(hp.trans (triple.swap _ _ _ _)).trans (triple.last _ _ _ _),e,f⟩

theorem Three.mask (ht : Three D I i j a) (ho : Obstruction D F I P)
    (hi : Lower D I P i 1) (hj : Lower D I P j 1) :
    TripleMask D F I (three i j a) P 0 1 :=
  ⟨ht.inside,ht.distinct,ht.marked,by decide,ho,hi,hj⟩

theorem spans_sum_hit (h : LocalData D F γ I) (ho : Obstruction D F I P)
    (ht : Three D I i j a) (hi : Lower D I P i 1) (hj : Lower D I P j 1)
    (hp : P = triple F k l m) (hx : Best D I P i x) (he : centered F k x = 2/3) :
    Spans D I (centered F k) i j :=
  ⟨(ht.mask ho hi hj).universal h hp hx he 0,
    (ht.mask ho hi hj).universal h hp hx he 1,
    fun _ hb ↦ ((three_of_marked hb).mask ho hi hj).universal h hp hx he 2⟩

theorem spans_sum (h : LocalData D F γ I) (ho : Obstruction D F I P)
    (ht : Three D I i j a) (hi : Lower D I P i 1) (hj : Lower D I P j 1)
    (hp : P = triple F k l m) :
    ∃ k l m, P = triple F k l m ∧ Spans D I (centered F k) i j ∧
      Spans D I (centered F l) i j := by
  obtain ⟨x,hx⟩ := best_exists h ho.free (show i ∈ I from ht.inside 0)
  obtain ⟨k,l,m,he,hk,hl⟩ := ordered h hx.1 hp (hi _ (hx.mem h))
  exact ⟨_,_,_,he,spans_sum_hit h ho ht hi hj he hx hk,
    spans_sum_hit h ho ht hi hj (he.trans (triple.swap _ _ _ _)) hx hl⟩

end GroupOptimization.TrimodularIP.Linkage
