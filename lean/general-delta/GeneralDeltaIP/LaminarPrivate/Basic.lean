import GeneralDeltaChallenges.LaminarZones
import GeneralDeltaIP.LaminarBasics.Results

/-! # A row not detected by the bounded tests -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Laminar

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair

variable {I J L K : Type} {A B C D X Y Z : Set I} {P Q : Set (Set I)}
    {R S T : Set J} {f g h : J → Bits I} {i j l : J} {x y z : I} {m n k r t : ℕ}

variable {U : Set J} {K : Set I}

theorem linked.symm (h : linked f R A B) : linked f R B A := by
  obtain ⟨u,mem,diff⟩ := h
  exact ⟨u,fun a ↦ ⟨(mem a).1,(mem a).2.2,(mem a).2.1⟩,
    fun _ _ ne ↦ ⟨(diff ne).2,(diff ne).1⟩⟩

theorem varies.large (v : varies f R U P K i A x) : large f U i A := by
  obtain ⟨hx,y,hy,eq,ne⟩ := v
  refine ⟨fun h ↦ ne (h x hx y hy),?_⟩
  intro j hj c
  have e : f i x - f j x = f i y - f j y := c x hx y hy
  rw [eq.2.1 _ hj] at e
  exact ne (sub_left_inj.mp e)

theorem varies.own (v : varies f R U P K i A x) (hi : i ∈ R)
    (hb : B ∈ P) (activeB : active f i B) (link : linked f R A B) :
    B ∈ tag f R P K A x := by
  have mem : i ∈ group f R A B := ⟨hi,v.large.1,activeB⟩
  obtain ⟨_,y,_,eq,ne⟩ := v
  refine .inr ⟨hb,link,?_⟩
  rintro ⟨z,hz,same⟩
  have same' := mt (eq.2.2 B hb z hz).mpr same
  have left : f i x = f i z := by_contra fun no ↦ same ⟨i,mem,no⟩
  have right : f i y = f i z := by_contra fun no ↦ same' ⟨i,mem,no⟩
  exact ne (left.trans right.symm)

theorem four_of_variation {a b : ZMod 2} (hab : a ≠ b)
    (first : ∃ x ∈ A, ∃ y ∈ A, f i x = a ∧ f i y = a ∧ f j x ≠ f j y)
    (second : ∃ x ∈ A, ∃ y ∈ A, f i x = b ∧ f i y = b ∧ f j x ≠ f j y) :
    four f i j A := by
  have either : ∀ c d e : ZMod 2, c ≠ d → c = e ∨ d = e := by decide
  intro u v
  have get {c} (val : c = u)
      (var : ∃ x ∈ A, ∃ y ∈ A, f i x = c ∧ f i y = c ∧ f j x ≠ f j y) :
      ∃ x ∈ A, f i x = u ∧ f j x = v := by
    obtain ⟨x,hx,y,hy,ex,ey,ne⟩ := var
    rcases either _ _ v ne with eq|eq
    · exact ⟨x,hx,ex.trans val,eq⟩
    exact ⟨y,hy,ey.trans val,eq⟩
  rcases either _ _ u hab with eq|eq
  · exact get eq first
  exact get eq second

end GroupOptimization.GeneralDeltaIP.Laminar
