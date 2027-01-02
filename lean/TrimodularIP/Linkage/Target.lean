import TrimodularIP.Linkage.Constant

/-! # Costs selecting any prescribed lift of a certified endpoint -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Linkage

open Circuits Representatives Sites Sites.Projection Matrix Finset Function
open scoped Classical

variable {ι κ τ : Type} [Fintype ι] {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ r : Fin n → ℤ} {I J S T : Finset ι}
  {x y z d : Fin n → ℝ} {i j a b : ι} {P c : Form n}

variable {k l m : κ} {v e : Fin n → ℝ}


def AllBest (D : Matrix ι (Fin n) ℤ) (I : Finset ι) (i j a : ι) :=
  ∃ P, Free D I P ∧ Under D I (three i j a) P ∧ ∀ x ∈ Lifts D I a, Best D I P a x

theorem Three.allBest (ht : Three D I i j a) (h : LocalData D F γ I)
    (hn : NoTwo D I) (hc : Certified D F I P i a)
    (he : ∀ x ∈ Lifts D I a, Best D I P a x) : AllBest D I i j a :=
  ⟨P,hc.1,markedCost (s := 0) (t := 2) h hn ht.marked ht.inside ht.distinct (by decide) hc,he⟩

theorem Three.single (ht : Three D I i j a) (h : LocalData D F γ I)
    (hn : NoTwo D I) (hs : Single D F I {i,a}) : AllBest D I i j a := by
  obtain ⟨k,hf,hu⟩ := hs
  have ha := hu a (by simp)
  apply ht.allBest h hn (certified_single hf (hu i (by simp)) ha)
  intro x hx
  exact ⟨hx,(lift_lower h (ht.inside 2) hf).mpr fun r hr ↦
    ((universal_apply ha hx).trans (ha r hr).symm).le⟩

theorem Three.position_case (ht : Three D I i j a) (h : LocalData D F γ I)
    (hf : Free D I (position D b))
    (hi : Lower D I (position D b) i 1) (ha : Lower D I (position D b) a 1) :
    AllBest D I i j a := by
  obtain ⟨_,r,hr,he⟩ := ht.marked
  refine ⟨_,hf,⟨realVec r,?_,?_⟩,?_⟩
  · exact ⟨hr.nonneg,fun l hl ↦ by rw [reading_bit h hr hl,he]⟩
  · intro u hu
    have hx (s) : u s ∈ fiber D I {three i j a s} := by
      obtain ⟨r,hr,hx⟩ := hu s
      exact hx ▸ lift_mem h hr
    have h₁ := hi _ (hx 0)
    have h₂ := ha _ (hx 2)
    have h₀ : 0 ≤ position D b (u 1) := (hx 1).1 b
    rw [map_sum,Fin.sum_univ_three]
    rcases position_bit h.rows hr b with e|e <;> linarith
  rintro _ ⟨q,hq,rfl⟩
  refine ⟨⟨q,hq,rfl⟩,fun y hy ↦ le_trans ?_ (ha _ hy)⟩
  rcases position_bit h.rows hq.1 b with e|e <;> linarith

theorem Three.certified (ht : Three D I i j a) (h : LocalData D F γ I)
    (hn : NoTwo D I) (hc : Certificate D F I {i,a}) : AllBest D I i j a := by
  by_cases hs : Single D F I {i,a}
  · exact ht.single h hn hs
  obtain ⟨P,hp,hf,hl⟩ := hc.resolve_left hs
  have hi := hl i (by simp)
  have ha := hl a (by simp)
  rcases hp with ⟨b,rfl⟩|⟨k,l,rfl⟩|⟨k,l,m,hp⟩
  · exact ht.position_case h hf hi ha
  · apply ht.allBest h hn (certified_diff h hf hi ha)
    rintro _ ⟨r,hr,rfl⟩
    refine ⟨⟨_,hr,rfl⟩,fun y hy ↦ le_trans ?_ (ha _ hy)⟩
    obtain ⟨e,f⟩ := diff_value h ⟨_,hr,rfl⟩ (ha _ (lift_mem h hr))
    rw [LinearMap.sub_apply,e,f]
    norm_num
  have ht' : Three D I i a j := by
    apply three_of_marked
    have hh := ht.marked
    rw [show (univ : Finset (Fin 3)) = {0,1,2} by decide] at hh
    rw [show ({i,a,j} : Finset ι) = {i,j,a} by ext u;simp [or_comm]]
    simpa [three] using hh
  have ho : Obstruction D F I P :=
    ⟨hn,hf,i,ht.inside 0,a,ht.inside 2,
      show three i j a 0 ≠ three i j a 2 from ht.distinct.ne (by decide),hi,ha,hs⟩
  obtain ⟨k',l',m',he,hk,_⟩ := spans_sum h ho ht' hi ha
    (show P = triple F k l m from hp)
  have hc' : Certified D F I P i a := by
    subst P
    exact certified_sum h hf hi ha
  apply ht.allBest h hn hc'
  rintro _ ⟨r,hr,rfl⟩
  exact ⟨⟨_,hr,rfl⟩,fun y hy ↦ (universal_cost h ho (ht.inside 2) ha he hk.2.1 hr).le.trans
    (ha _ hy)⟩

end GroupOptimization.TrimodularIP.Linkage
