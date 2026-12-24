import TrimodularIP.Linkage.Find
import TrimodularIP.Linkage.Block

/-! # A minimizing pair at a positive and an empty site -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Linkage

open Circuits Representatives Sites Sites.Projection Matrix Finset Function
open scoped Classical

variable {ι κ τ : Type} [Fintype ι] {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ r : Fin n → ℤ} {I J S T : Finset ι}
  {x y z d : Fin n → ℝ} {i j a b : ι} {P c : Form n}

variable {k l m : κ} {v e w : Fin n → ℝ} {Q : Form n}


theorem Best.value {a : ℝ} (hx : Best D I P i x) (h : LocalData D F γ I)
    (hu : UnitMin D I P i a) : P x = a := by
  obtain ⟨hl,r,hr,he⟩ := hu
  exact le_antisymm ((hx.2 _ (lift_mem h hr)).trans he.le) (hl _ (hx.mem h))

theorem Obstruction.min (ho : Obstruction D F I P) (h : LocalData D F γ I)
    (hp : P = triple F k l m) (hi : i ∈ I) (ha : Lower D I P i 1) :
    UnitMin D I P i 1 := by
  obtain ⟨a,ha',b,hb,hab,h₁,h₂,_⟩ := ho.pair
  by_cases hne : i = a
  · exact masks_min h ho hi hb (hne ▸ hab) ha h₂ hp
  exact masks_min h ho hi ha' hne ha h₁ hp

theorem secondary (h : LocalData D F γ I) (hi : i ∈ I) (hf : Free D I P) (Q : Form n) :
    ∃ x, Best D I P i x ∧ ∀ y, Best D I P i y → Q x ≤ Q y := by
  let A := (finite_lifts h i).toFinset.filter fun r ↦ Best D I P i (realVec r)
  have hn : A.Nonempty := by
    obtain ⟨x,hx⟩ := best_exists h hf hi
    obtain ⟨r,hr,rfl⟩ := hx.1
    exact ⟨r,mem_filter.mpr ⟨by simpa using hr,hx⟩⟩
  obtain ⟨r,hr,he⟩ := exists_min_image A (fun q ↦ Q (realVec q)) hn
  refine ⟨_,(mem_filter.mp hr).2,fun y hy ↦ ?_⟩
  obtain ⟨q,hq,rfl⟩ := hy.1
  exact he q (mem_filter.mpr ⟨by simpa using hq,hy⟩)

structure PairPattern (D : Matrix ι (Fin n) ℤ) (F : Matrix κ (Fin n) ℝ)
    (I : Finset ι) (P : Form n) (i j : ι) (x y d e : Fin n → ℝ) (k l m : κ) : Prop where
  pair : Pair D I P i j x y
  pattern : Pattern D F I x y (x+y) d e k l m
  equal : P = triple F k l m
  first : P d = 0
  second : P e = 0

theorem ordered_free (h : LocalData D F γ I) (hx : x ∈ Lifts D I i)
    (hp : P = triple F k l m) (hpos : 1 ≤ P x)
    (fk : Free D I (centered F k)) (fl : Free D I (centered F l)) (fm : Free D I (centered F m)) :
    ∃ k l m, P = triple F k l m ∧ centered F k x = 2/3 ∧ centered F l x = 2/3 ∧
      Free D I (centered F k) ∧ Free D I (centered F l) := by
  have he := hp.trans (triple.last _ _ _ _)
  rcases hits_two h hx hp hpos with e|e
  · rcases hits_two h hx ((hp.trans (triple.swap _ _ _ _)).trans (triple.last _ _ _ _)) hpos
      with f|f
    · exact ⟨_,_,_,hp,e,f,fk,fl⟩
    exact ⟨_,_,_,he,e,f,fk,fm⟩
  rcases hits_two h hx he hpos with f|f
  · exact ⟨_,_,_,hp,f,e,fk,fl⟩
  exact ⟨_,_,_,(hp.trans (triple.swap _ _ _ _)).trans (triple.last _ _ _ _),e,f,fl,fm⟩

theorem pair_pattern (h : LocalData D F γ I) (ho : Obstruction D F I P)
    (hp : P = triple F k l m) (hi : i ∈ I) (hj : j ∈ I) (hne : i ≠ j)
    (ha : Lower D I P i 1) (hb : UnitMin D I P j (-1))
    (fk : Free D I (centered F k)) (fl : Free D I (centered F l)) (fm : Free D I (centered F m))
    (Q : Form n) :
    ∃ x y d e k l m, PairPattern D F I P i j x y d e k l m ∧
      Free D I (centered F k) ∧ Free D I (centered F l) ∧ ∀ v, Best D I P i v → Q x ≤ Q v := by
  obtain ⟨x,hx,hm⟩ := secondary h hi ho.free Q
  obtain ⟨y,hy⟩ := choosePair h ho.noTwo ho.free hi hj hne hx
  have hx' := (hx.mem h).1
  have hy' := (hy.second.mem h).1
  obtain ⟨k',l',m',hp',hk,hl,hk',hl'⟩ := ordered_free h hx.1 hp (ha _ (hx.mem h)) fk fl fm
  obtain ⟨d,e,he,hpd,hpe⟩ := find_pattern h ho hi hj hne ha hp' hx.1 hy.second.1
    (below_add hx' hy') (by rw [add_comm];exact below_add hy' hx') hk hl
    (hx.value h (ho.min h hp hi ha)) (hy.second.value h hb) hy.corner
    (by rw [mulVec_add];exact add_nonneg hx' hy') hy.optimal
  exact ⟨x,y,d,e,k',l',m',⟨hy,he,hp',hpd,hpe⟩,hk',hl',hm⟩

def two {α : Type} (x y : α) : Bool → α := fun b ↦ if b then y else x


end GroupOptimization.TrimodularIP.Linkage
