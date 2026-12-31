import GeneralDeltaChallenges.MarkEnds

/-! # A graphic triangle gives a cycle in the prescribed order

The potentials supported at individual vertices detect both ends of a
non-loop. The first two edges have a common end, since otherwise the
third would have to duplicate the first. Their sum cancels this end.
-/

namespace GroupOptimization.GeneralDeltaIP.Mark

open Binary
open scoped Classical

namespace Cyclic

variable {ι V : Type} {G : Ends ι V} {i : ι} {a b : V} {e : Fin 3 → ι}

theorem reading (h : Meets G i a b) (x : V → ZMod 2) :
    G.diff x i = x a + x b := by
  change x (G.head i) - x (G.tail i) = _
  rcases h with ⟨p,q⟩ | ⟨p,q⟩
  · rw [p,q]
    exact (by decide : ∀ u v : ZMod 2, v - u = u + v) _ _
  rw [p,q]
  exact (by decide : ∀ u v : ZMod 2, u - v = u + v) _ _

theorem meets (ne : a ≠ b) (p : Incident G i a) (q : Incident G i b) :
    Meets G i a b := by
  rcases p with p|p <;> rcases q with q|q
  · exact (ne (p.symm.trans q)).elim
  · exact .inl ⟨p,q⟩
  · exact .inr ⟨q,p⟩
  exact (ne (p.symm.trans q)).elim

theorem other (h : Incident G i a) : ∃ b, Meets G i a b := by
  rcases h with p|p
  · exact ⟨_,.inl ⟨p,rfl⟩⟩
  exact ⟨_,.inr ⟨rfl,p⟩⟩

theorem distinct (h : Meets G i a b) {x : V → ZMod 2} (val : G.diff x i = 1) :
    a ≠ b := by
  rintro rfl
  rw [reading h] at val
  exact (by decide : ∀ u : ZMod 2, u + u ≠ 1) _ val

theorem parity (tri : Triangle (tension G) e) (x : V → ZMod 2) :
    G.diff x (e 2) = G.diff x (e 0) + G.diff x (e 1) :=
  (tri.2 _ _ _).mp ⟨_,⟨x,rfl⟩,rfl,rfl,rfl⟩

noncomputable def point (a : V) (v : V) : ZMod 2 := if v = a then 1 else 0

theorem off (h : ¬ Incident G i a) : G.diff (point a) i = 0 := by
  change point a (G.head i) - point a (G.tail i) = 0
  simp [point,show G.head i ≠ a from fun e ↦ h (.inr e),
    show G.tail i ≠ a from fun e ↦ h (.inl e)]

theorem shared (tri : Triangle (tension G) e) :
    ∃ a, Incident G (e 0) a ∧ Incident G (e 1) a := by
  obtain ⟨_,⟨x,rfl⟩,hx,_,hz⟩ := (tri.2 1 1 0).mpr (by decide)
  let a := G.tail (e 0)
  let b := G.head (e 0)
  have first : Meets G (e 0) a b := .inl ⟨rfl,rfl⟩
  have ne := distinct first hx
  by_contra bad
  have hit (v : V) (p : v = a ∨ v = b) : Incident G (e 2) v := by
    have outside : ¬ Incident G (e 1) v :=
      fun h ↦ bad ⟨v,p.imp Eq.symm Eq.symm,h⟩
    by_contra miss
    have eq := parity tri (point v)
    rw [off miss,off outside,reading first,add_zero] at eq
    rcases p with rfl|rfl <;> simp [point,ne,Ne.symm ne] at eq
  have last := meets ne (hit a (.inl rfl)) (hit b (.inr rfl))
  exact one_ne_zero (hx.symm.trans ((reading first x).trans ((reading last x).symm.trans hz)))

theorem endpoints (ne : a ≠ b) (sum : ∀ x : V → ZMod 2, G.diff x i = x a + x b) :
    Meets G i a b := by
  apply meets ne
  · by_contra h
    have eq := sum (point a)
    rw [off h] at eq
    simp [point,Ne.symm ne] at eq
  by_contra h
  have eq := sum (point b)
  rw [off h] at eq
  simp [point,ne] at eq

end Cyclic

open Cyclic

theorem cycle : Cycle := by
  intro ι V _ _ G e tri
  obtain ⟨a,h₀,h₁⟩ := shared tri
  obtain ⟨b,m₀⟩ := other h₀
  obtain ⟨c,m₁⟩ := other h₁
  have sum (x : V → ZMod 2) : G.diff x (e 2) = x b + x c := by
    rw [parity tri,reading m₀,reading m₁]
    exact (by decide : ∀ u v w : ZMod 2, u + v + (u + w) = v + w) _ _ _
  obtain ⟨_,⟨x,rfl⟩,hx,_,hz⟩ := (tri.2 1 0 1).mpr (by decide)
  obtain ⟨_,⟨y,rfl⟩,_,hy,_⟩ := (tri.2 0 1 1).mpr (by decide)
  have ab := distinct m₀ hx
  have ac := distinct m₁ hy
  have bc : b ≠ c := by
    rintro rfl
    rw [sum] at hz
    exact (by decide : ∀ u : ZMod 2, u + u ≠ 1) _ hz
  refine ⟨![a,b,c],?_,m₀,m₁,endpoints bc sum⟩
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [ab,ac,bc,Ne.symm ab,Ne.symm ac,Ne.symm bc]

end GroupOptimization.GeneralDeltaIP.Mark
