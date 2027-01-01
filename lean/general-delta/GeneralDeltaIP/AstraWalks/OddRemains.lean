import GeneralDeltaIP.AstraWalks.OddSigns

/-! # Odd remnants charge disjoint physical unbalanced cycles -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Ports
open GeneralDeltaIP.Flow Signs DirectedPaths Finset Relation
open scoped Classical

variable {V I P : Type} {f : I → Dart V} {p : P → State V}
  {x y z : Node I P} {s : State V} {a b : Place V I P}
  {L : List (Node I P)} {W : List (Place V I P)} {i j : P}

open Equality Wick Pairings Matrix
variable {G : Type} [AddCommGroup G] {γ : Node I P → G} {χ : AddChar G ℂ}
open Trails
variable {S T₀ : Finset (Node I P)}

variable [Fintype I]

def whole (S : Finset (Node I P)) : Finset I :=
  univ.filter fun i ↦ (.inl i,true) ∈ S ∧ (.inl i,false) ∈ S

theorem force_negative (h : Flexible (Edge (directed (dirs f p))) S) :
    Trails.Negative f (whole S) := by
  rintro ⟨σ,d⟩
  apply Nat.not_even_iff_odd.mpr h.2.1
  let color (x) := ((spot f p x).map (recolor σ)).getD false
  have diff (s : State V) : recolor σ (mate s) = !recolor σ s := by
    simp [recolor,mate]
  apply h.2.2.1.even_of_coloring (fun x ↦ (color x).toNat)
  intro x hx y hy e
  have alt : color x = !color y := by
    rcases e with rfl|t
    · rcases x with ⟨i,b⟩
      cases i with
      | inl i =>
        have w : i ∈ whole S := by
          cases b <;> simp [whole,mate] at * <;> exact ⟨by assumption,by assumption⟩
        have m := d i w
        cases b
        · change recolor σ (mate (f i).head) = !recolor σ (f i).tail
          rw [diff,m]
        change recolor σ (f i).tail = !recolor σ (mate (f i).head)
        rw [diff,m,Bool.not_not]
      | inr j =>
        cases b
        · obtain ⟨_,_,_,a,_⟩ := otherSign h hx
          simp [spot] at a
        obtain ⟨_,_,_,a,_⟩ := otherSign h hy
        simp [mate,spot] at a
    obtain ⟨s,a,b⟩ := spots t
    simp [color,a,b,diff]
  rw [alt]
  cases color y <;> decide

theorem whole_spot (m : s.1 ∈ vertices f (whole S)) :
    ∃ x ∈ S, ∃ t, spot f p x = some t ∧ t.1 = s.1 := by
  obtain ⟨i,u,a⟩ := mem_biUnion.mp m
  obtain ⟨l,r⟩ := (mem_filter.mp u).2
  simp only [mem_insert,mem_singleton] at a
  rcases a with a|a
  · exact ⟨_,l,_,rfl,a.symm⟩
  exact ⟨_,r,_,rfl,a.symm⟩

theorem bothSigns (h : Flexible (Edge (directed (dirs f p))) S)
    (m : s.1 ∈ vertices f (whole S)) : ∃ x ∈ S, spot f p x = some s := by
  obtain ⟨x,a,t,b,e⟩ := whole_spot (p := p) (s := s) m
  rcases mate_cases e with rfl|rfl
  · exact ⟨_,a,b⟩
  obtain ⟨y,u,v,d,c⟩ := otherSign h a
  have eq := Option.some.inj (d.symm.trans b)
  rw [← mate_twice v,eq,mate_twice] at c
  exact ⟨_,u,c⟩

theorem fewRemnants {B : Finset (Finset (Node I P))} {q : ℕ} (pack : FewCycles f q)
    (h : Remnants (Edge (directed (dirs f p))) S B) : B.card ≤ q := by
  rw [← Fintype.card_coe]
  apply pack (fun L : B ↦ whole L.val) (fun L ↦ force_negative (h.1 _ L.property).2)
  intro L M ne
  apply disjoint_left.mpr
  intro v a b
  obtain ⟨x,u,c⟩ := bothSigns (s := (v,true)) (h.1 _ L.property).2 a
  obtain ⟨y,w,d⟩ := bothSigns (s := (v,false)) (h.1 _ M.property).2 b
  exact (h.2.1 _ L.property _ M.property (fun eq ↦ ne (Subtype.ext eq))).2 _ u _ w
    (.inr (opposite (s := (v,false)) c d))

end GroupOptimization.GeneralDeltaIP.AstraWalks.Ports