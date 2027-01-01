import GeneralDeltaIP.AstraWalks.Dock

/-! # Approach potentials at the four kinds of contact -/
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Returns
open GeneralDeltaIP.Flow GainGraphs Finset Marks DirectedPaths FenceClosure Orbits
open scoped Classical

variable {V I G : Type} {f : I → Dart V} {γ δ : I → G} {X R : Finset V} {S : Finset I}
  {x y z : State V} {T : Finset (State V)} {i : I} {φ : State V → G}
  {Ω : Finset V → Finset (State V)} {D : Digraph (State V)} {r w n m b p : ℕ}


open Atoms
variable {a d e j : Cell r w} {h : a.Next d} {k : e.Next j} {F : Mosaic D r w}
  {s l q : ℕ} {A B : Set V} {C : Set (Cell r w)}

namespace Cuts
open Trails
variable {P : Type} {o : P} {t : Bool}

variable {O : Box r w} {N : Named f D} {τ υ : ℕ}

variable {K : Cut F O} {J : Split f (Port O)} {p q : Port O}

variable {X : Finset (Site V O)} {j k : Fin w} {i t : Fin r}

variable [AddCommGroup G] {χ : AddChar G ℂ} {g g' : G}


def offset (z : Phase) (b : Bool) := if b then 0 else z

def Approach (N : Named f D) (K : Cut F O) (J : Split f (Port O)) (γ : I → G)
    (X : Finset (Site V O)) (χ : AddChar G ℂ) (z : Phase) (x : State V) :=
  ∃ p : Port O, intact F X p.1.val ∧ ∃ g,
    Walk N K J γ X (depart p) (old x) g ∧ phase χ g = θ F z x - offset z p.2

namespace Routing
variable (cfg : Routing N K J γ X l τ υ) {pos : 0 < r}
include cfg

theorem approach (P : Dock N K J γ X pos) (t : phase χ P.top = -phase χ P.bot)
    (e : Contact F O X.toLeft l τ υ x) : Approach N K J γ X χ (phase χ P.bot) x := by
  obtain ⟨a,d,y,h,s,m,n,g,k,u⟩ := e
  have b : O.last.val+l < a.1.val ∨ d.1.val+l < O.first.val := by
    simp only [Box.rows,Set.mem_Icc] at g k
    have := h.step.dist
    have := cfg.margin
    have := cfg.ord
    omega
  have z := h.used
  rcases b with out|inp
  · obtain ⟨b,f⟩ := cfg.below pos P.outOk P.outBit h u out n.2
    refine ⟨_,P.outOk,?_⟩
    rcases mate_cases s with rfl|q
    · exact ⟨_,b,by simp [θ,z,offset,P.outBit]⟩
    have v := P.botWalk.trans (f _ P.jOk).rev
    rw [add_zero,q] at v
    change Walk _ _ _ _ _ _ (old (mate (mate x))) _ at v
    rw [mate_twice] at v
    have neq : ¬ F.Uses x := fun p ↦ p.ne (q ▸ z)
    exact ⟨_,v,by simp [θ,neq,offset,P.outBit]⟩
  obtain ⟨b,f⟩ := cfg.above pos P.inOk P.inBit h u inp m.1
  refine ⟨_,P.inOk,?_⟩
  rcases mate_cases s with rfl|q
  · have v := P.topWalk.trans (f _ P.kOk)
    rw [add_zero] at v
    exact ⟨_,v,by simp [θ,z,offset,P.inBit,t]⟩
  have v := b.rev
  rw [mate_twice,q] at v
  change Walk _ _ _ _ _ _ (old (mate (mate x))) _ at v
  rw [mate_twice] at v
  have neq : ¬ F.Uses x := fun p ↦ p.ne (q ▸ z)
  exact ⟨_,v,by simp [θ,neq,offset,P.inBit]⟩

end Routing

theorem Contact.reverse (e : Contact F O X.toLeft l τ υ x) :
    Contact F O X.toLeft l τ υ (mate x) := e

theorem Contact.theta {A : Finset V} (e : Contact F O A l τ υ x) (v : Phase) :
    θ F v (mate x) = v - θ F v x := by
  obtain ⟨_,_,y,h,s,_⟩ := e
  have z := h.used
  rcases mate_cases s with rfl|q
  · simp [θ,z,z.ne]
  rw [q] at z
  have t := z.ne
  rw [mate_twice] at t
  simp [θ,z,t]

end Cuts
end GroupOptimization.GeneralDeltaIP.AstraWalks.Returns
