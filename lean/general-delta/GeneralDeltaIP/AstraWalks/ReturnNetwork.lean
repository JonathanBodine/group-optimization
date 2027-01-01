import GeneralDeltaIP.AstraWalks.TripDetection
import GeneralDeltaIP.AstraWalks.InsideRoutes

/-! # J.6. Return network at a single box for every choice of link cuts -/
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


theorem boxCountBound (g b : ℕ) : 4*rules g*pieces g (faults b) < boxCount g b := by
  unfold boxCount
  rw [mul_assoc,mul_assoc 10]
  omega

theorem dimensions (g b : ℕ) : 2*(b+1)+1 ≤ marginSize g b ∧ 2*demand g ≤ marginSize g b ∧
    3*b ≤ faults b := by
  unfold marginSize faults
  omega

theorem returnNetwork : ReturnNetwork := by
  intro V I G _ _ _ _ f γ Ω b g l P hg fam D N r w τ υ F pos B h₁ h₂ blank nail sep usable
  obtain ⟨x,y,z⟩ := dimensions g b
  have hl : 0 < l := Nat.lt_of_lt_of_le (by omega) x
  obtain ⟨i,t⟩ := offersAll (g := g) rfl hg fam nail sep (boxCountBound g b) hl
  have c := sep.1 i
  refine ⟨i,choice F c hl,?_⟩
  intro K
  have ord : (B i).first ≤ (B i).last := by have := c.1;omega
  obtain ⟨J,v⟩ := nameCut N K ord
  exact ⟨J,v,permitted N K J,Split.contracts (v.value blank),routes K c (demand g) y,
    detection v blank c x h₁ h₂ (usable i) z t⟩

end Cuts
end GroupOptimization.GeneralDeltaIP.AstraWalks.Returns
