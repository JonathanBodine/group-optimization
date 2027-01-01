import GeneralDeltaIP.AstraWalks.Phase

/-! # Tests with offsets indexed by the full group -/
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

variable [AddCommGroup G] {χ : AddChar G ℂ} {g g' : G}

open Tape

def strip (r w τ υ : ℕ) := {a : Cell r w | τ ≤ a.1.val ∧ a.1.val+υ < r}

def θ (F : Mosaic D r w) (z : Phase) (x : State V) := if F.Uses x then 0 else z

def test (F : Mosaic D r w) (χ : AddChar G ℂ) (a : G) (y : Above V G) :=
  phase χ y.2 = θ F (phase χ a) y.1

theorem ready [Fintype V] (fam : Family f γ Ω n) (h : F.nailProperty Ω τ υ n)
    (k : χ ≠ 1) (a : G) :
    Ready F (strip r w τ υ) f γ (test F χ a) n := by
  intro X m
  obtain ⟨i,l,t,y,e,q⟩ := h X m.le
  obtain ⟨g,u,d⟩ := detectsAt (fam.component X m.le) (fam.full X m.le) k e
  have p : Stud F (strip r w τ υ) y := ⟨i,⟨l,t⟩,y,q,rfl⟩
  exact ⟨y,y,g,0,p,p,by simp [test,θ,q.on.used],by simp [test,θ,q.on.used,d],u⟩

def Contact (F : Mosaic D r w) (O : Box r w) (X : Finset V) (l τ υ : ℕ) (x : State V) :=
  ∃ i d y, F.On i d y ∧ y.1 = x.1 ∧
      i ∈ strip r w τ υ ∧ d ∈ strip r w τ υ ∧
      i.1.val ∉ O.rows l ∧ d.1.val ∉ O.rows l ∧ F.Safe X ∅ i

def Offered (F : Mosaic D r w) (O : Box r w) (f : I → Dart V) (γ : I → G)
    (χ : AddChar G ℂ) (a : G) (l τ υ m : ℕ) :=
  ∀ X : Finset V, X.card ≤ m →
    let clean := Contact F O X l τ υ
    ∃ x y g, clean x ∧ clean y ∧ phase χ g ≠ θ F (phase χ a) y - θ F (phase χ a) x ∧
      Journey f γ Set.univ ((X : Set V) ∪ O.forbidden F)ᶜ x y g

theorem testMarks [Fintype V] [Fintype G] {g : ℕ} (eq : g = Fintype.card G) (hg : 2 ≤ g)
    (fam : Family f γ Ω (budget g m)) (h : F.nailProperty Ω τ υ (budget g m)) :
    ∃ M : Finset (Mosaic.Tag r w), M.card ≤ 2*rules g*pieces g m ∧
      ∀ χ : AddChar G ℂ, χ ≠ 1 → ∀ a, Extract F (strip r w τ υ) M f γ (test F χ a) m := by
  let T := {χ : AddChar G ℂ // χ ≠ 1} × G
  let E := (Fintype.equivFin T).symm
  have sz : Fintype.card T ≤ rules g := by
    unfold T rules
    rw [Fintype.card_prod,Fintype.card_subtype_compl (fun x ↦ x = 1),Fintype.card_subtype_eq,
      AddChar.card_eq,eq,mul_comm]
    omega
  let C (i : Fin (Fintype.card T)) := test F (E i).1.val (E i).2
  obtain ⟨M,k,p⟩ := collect g eq hg sz C
    (fun i ↦ ready fam h (E i).1.property (E i).2)
  refine ⟨M,k.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ sz)),?_⟩
  intro χ d a
  simpa [C] using p (E.symm (⟨χ,d⟩,a))

end Cuts
end GroupOptimization.GeneralDeltaIP.AstraWalks.Returns
