import GeneralDeltaIP.AstraDisk.Interval

/-! # Counting ports between the two ends of an edge gives a primal cut -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Function Relations
open scoped Classical

namespace Book

variable {E V F : Type} {a b : E → V} {c d : E → F}
    {P : Set V} {x : F} {s t : Record E F} {i j : Port E}
    {L M N : List (Record E F)} {A B C : List (Port E)}

def count (A : Finset (Port E)) (e : E) : ZMod 2 :=
  (if (e,true) ∈ A then 1 else 0) + (if (e,false) ∈ A then 1 else 0)

lemma count_total [Fintype E] (A : Finset (Port E)) (f : Bits E) :
    ∑ e, count A e * f e = ∑ i ∈ A, f i.1 := by
  have eq : ∑ i : Port E, (if i ∈ A then f i.1 else 0) = ∑ i ∈ A, f i.1 := by
    rw [← Finset.sum_filter]
    simp
  rw [← eq,Fintype.sum_prod_type]
  simp [count,add_mul,ite_mul]

lemma Trail.summation (p : Trail (c ∘ Prod.fst) (d ∘ Prod.fst)
    (L ++ s::(M ++ t::N)) x x) (eq : s.key.1 = t.key.1) :
    ∃ δ : ZMod 2, ∀ f : Bits F, ∑ i ∈ used M, (f (c i.1) + f (d i.1)) =
      δ * (f (c s.key.1) + f (d s.key.1)) := by
  obtain ⟨_,_,_,path⟩ := Thread.append.mp p.spells
  obtain ⟨y,m,k,_⟩ := Thread.append.mp path
  subst y
  have tr : Trail (c ∘ Prod.fst) (d ∘ Prod.fst) M s.dst t.src := by
    refine ⟨m,fun i h ↦ p.step i (by simp [h]),?_⟩
    have u := p.unique
    simp only [List.map_append,List.map_cons,List.nodup_append,List.nodup_cons] at u
    exact u.2.1.2.1
  have left : ({s.src,s.dst} : Set F) = {c s.key.1,d s.key.1} := p.step s (by simp)
  have right : ({t.src,t.dst} : Set F) = {c t.key.1,d t.key.1} := p.step t (by simp)
  rw [← eq] at right
  rcases pairCases (left.trans right.symm) with ⟨l,_⟩|⟨_,l⟩
  · refine ⟨1,fun f ↦ ?_⟩
    rw [one_mul,← pairAdd f left,l,add_comm]
    exact tr.sum f
  refine ⟨0,fun f ↦ ?_⟩
  have a := tr.sum f
  rw [l,doubleZero] at a
  rw [zero_mul]
  exact a

lemma Plan.chord [Fintype E] (g : Plan a b c d)
    (p : Trail (c ∘ Prod.fst) (d ∘ Prod.fst)
    (L ++ s::(M ++ t::N)) x x) (eq : s.key.1 = t.key.1) :
    ∃ f : Bits V, ∀ e, e ≠ s.key.1 → count (used M) e = f (a e) + f (b e) := by
  obtain ⟨δ,k⟩ := p.summation eq
  let z := count (used M) + Pi.single s.key.1 δ
  have orth (h : Bits F) : ∑ e, z e * (h (c e) + h (d e)) = 0 := by
    let u := fun e ↦ h (c e) + h (d e)
    change z ⬝ᵥ u = 0
    rw [show z = count (used M) + Pi.single s.key.1 δ from rfl,add_dotProduct,single_dotProduct,dotProduct,count_total]
    simp only [u,k h,doubleZero]
  obtain ⟨f,l⟩ := g.dual z orth
  exact ⟨f,fun e m ↦ by simpa [z,Pi.single_eq_of_ne m] using l e⟩

end Book

end GroupOptimization.GeneralDeltaIP.Astra.Disk
