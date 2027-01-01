import GeneralDeltaChallenges.AstraWalksIncision
import GeneralDeltaIP.AstraWalks.Collect

/-! # Character tests and nonzero labels in the generating component -/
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

abbrev Phase := Additive ℂˣ

def phase (χ : AddChar G ℂ) : G →+ Phase where
  toFun g := Additive.ofMul ⟨χ g,χ (-g),
    by rw [← AddChar.map_add_eq_mul,add_neg_cancel,AddChar.map_zero_eq_one],
    by rw [← AddChar.map_add_eq_mul,neg_add_cancel,AddChar.map_zero_eq_one]⟩
  map_zero' := by
    apply Additive.toMul.injective
    apply Units.ext
    exact AddChar.map_zero_eq_one _
  map_add' := by
    intro a b
    apply Additive.toMul.injective
    apply Units.ext
    exact AddChar.map_add_eq_mul _ _ _

theorem phase_zero : phase χ g = 0 ↔ χ g = 1 :=
  ⟨fun h ↦ congrArg (fun z : Phase ↦ (z.toMul : ℂ)) h,
   fun h ↦ Additive.toMul.injective (Units.ext h)⟩

theorem phase_nonzero (d : χ ≠ 1) (h : generates f γ T) :
    ∃ C : SimpleCycle (base f), C.verts ⊆ T ∧ phase χ (total γ C.arcs) ≠ 0 := by
  by_contra! z
  apply d
  have sub : (⊤ : AddSubgroup G) ≤ (phase χ).ker := by
    rw [← h]
    apply (AddSubgroup.closure_le _).mpr
    rintro _ ⟨C,k,rfl⟩
    exact z C k
  ext g
  exact phase_zero.mp (sub (AddSubgroup.mem_top _))

theorem cycle_route (L : List (I × Bool)) (h : Follows (base f) x L y)
    (a : x.1 ∈ A) (d : ∀ e ∈ L, ((base f).head e).1 ∈ A) (γ : I → G) :
    Journey f γ Set.univ A x y (total γ L) := by
  induction L generalizing x with
  | nil =>
    obtain rfl : x = y := h
    exact .here _ a
  | cons e L ih =>
    obtain ⟨rfl,b⟩ := h
    have t := d e (List.mem_cons_self ..)
    exact (Journey.single (γ := γ) a (Set.mem_univ _)
      (Equality.reading f (fun _ ↦ (0:ℤ)) e) t).trans
      (ih b t (fun _ m ↦ d _ (List.mem_cons_of_mem _ m)))

open PackingTransversals WallAccess
theorem detectsAt [Fintype V] (c : Component f X T) (s : generates f γ T)
    (d : χ ≠ 1) (m : x ∈ T) :
    ∃ g, Journey f γ Set.univ (X : Set V)ᶜ x x g ∧ phase χ g ≠ 0 := by
  obtain ⟨C,z,t⟩ := phase_nonzero d s
  have y : C.start ∈ T := z ((cycle_visit C).mp (start_mem_verts _))
  have e := cycle_route _ C.follows (A := (X : Set V)ᶜ) (free_of_mem c y)
    (fun a h ↦ free_of_mem c (z ((cycle_visit C).mp (head_mem_verts _ h)))) γ
  rw [C.closed] at e
  obtain ⟨p,h⟩ := Crawl.gain (A := (X : Set V)ᶜ) (c.comm m y).1 γ
  obtain ⟨q,k⟩ := Crawl.gain (A := (X : Set V)ᶜ) (c.comm m y).2 γ
  by_cases b : phase χ (p+q) = 0
  · refine ⟨_,(h.trans e).trans k,?_⟩
    rwa [add_right_comm,map_add,b,zero_add]
  exact ⟨_,h.trans k,b⟩

end Cuts
end GroupOptimization.GeneralDeltaIP.AstraWalks.Returns
