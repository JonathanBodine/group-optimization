import GeneralDeltaIP.AstraWalks.Baseline
import GeneralDeltaIP.AstraWalks.SoundAfter

/-! # A small object cut isolates every site in one support -/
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
variable {side : P → Bool} {O R : Finset (I ⊕ P)} {ω : ℂ} {X : Finset V}
  {q c b₀ : ℕ} {K : Type} [Field K]
open Module
variable {J U : Type} {g : P → ℂ} {ψ : AddChar G ℂ}
  {M N : Matrix P (State J) K} {Y : Matrix P P K} {θ : Two K} {u : State J}
  {a b a' b' : State J → K}
open Rational
variable {δ : Diff (Link f p) ℂ} {v : V} {e : Transition f p}
  {t : Two (FieldOf f p)} {o : Node I P}

variable [Fintype I] [Fintype P]

def nearby (f : I → Dart V) (p : P → State V) (X : Finset V) :=
  univ.filter fun u ↦ ∃ x : Node I P, x.1 = u ∧ ∃ s : State V, spot f p x = some s ∧ s.1 ∈ X

theorem incident_sites {W : Submodule (FieldOf f p) (P → FieldOf f p)}
    (bad : ∀ v ∈ X, ∀ e : Transition f p, atSite e v →
      ¬ Independent W ((transfer f p).col e.val.1) ((transfer f p).col e.val.2))
    (h : spot f p x = some s) (m : s.1 ∈ X) :
    ¬ Independent W ((transfer f p).col x) ((transfer f p).col (mate x)) := by
  have away (i : P) : leaf i ≠ x := by
    rintro rfl
    simp [leaf,spot] at h
  apply baseline_in (dirs f p) leaf x away W
  intro e
  obtain ⟨w,l,r⟩ := e.property.2
  simp only [dirs,mate_twice]
  by_cases t : w ∈ X
  · exact Or.inl (bad w t e ⟨l,r⟩)
  right
  constructor
  · intro eq
    rw [eq,h] at l
    exact t ((show s.1 = w from congrArg Prod.fst (Option.some.inj l)) ▸ m)
  intro eq
  rw [eq,h] at r
  exact t ((show s.1 = w from congrArg Prod.fst (Option.some.inj r)) ▸ m)

theorem base_sound {W : Submodule (FieldOf f p) (P → FieldOf f p)}
    (h : sound f p W (.inr x.1)) (eq : x.1 = y.1) :
    Independent W ((transfer f p).col y) ((transfer f p).col (mate y)) := by
  obtain ⟨u,b⟩ := x
  obtain ⟨v,d⟩ := y
  change u = v at eq
  subst u
  cases d
  · exact Independent.swap h
  exact h

variable [Fintype V]

theorem isolate_site (pack : FewCycles f q) (hd : Partial δ)
    (low : (discrepancy f p γ ψ g).rank ≤ 4*c)
    (free : objFree (transfer f p) (discrepancy f p γ ψ g) o)
    (rep : basisChange (transfer f p) (paint f p γ ψ g) (discrepancy f p γ ψ g) o t) :
    ∃ R : Finset (I ⊕ P), R.card ≤ linkLimit (4*c+2) q ∧
      Isolated (dirs f p) (sources I P) R (nearby f p (vertexSet δ t)) := by
  let W := localSpace (transfer f p) (discrepancy f p γ ψ g) o
  have dim : finrank (FieldOf f p) W ≤ 4*c+2 :=
    (dim_sum _ _).trans (Nat.add_le_add low (dim_plane _ _))
  obtain ⟨R,Z,b,_,cut⟩ := sound_after pack dim
  refine ⟨R,b,?_⟩
  intro x a b m
  obtain ⟨y,eq,s,h,u⟩ := (mem_filter.mp m).2
  have ok : sound f p W (.inr x.1) := by
    obtain ⟨x,i⟩ := x
    cases i
    · exact cut (.inr x) (by simp [extra]) b a
    exact cut (.inr x) (by simp [extra]) a b
  exact incident_sites (fun _ m _ l ↦ vertex_bad hd free rep m l) h u
    (base_sound (x := x) ok eq.symm)

end GroupOptimization.GeneralDeltaIP.AstraWalks.Ports
