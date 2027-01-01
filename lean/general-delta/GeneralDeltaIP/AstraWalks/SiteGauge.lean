import GeneralDeltaIP.AstraWalks.Marked
import GeneralDeltaIP.AstraWalks.Switching
import GeneralDeltaIP.AstraWalks.Coordinates
import GeneralDeltaIP.FlowEquality.Negative
import GeneralDeltaChallenges.AstraWalksActive

/-! # An infinitesimal diagonal rescaling compatible with the support -/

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

open private same_tone from GeneralDeltaIP.AstraWalks.Switching

theorem site_gauge {σ : V → Bool} (pot : ∀ i, Inside f X i → recolor σ (f i).tail = recolor σ (f i).head)
    (p : P → State V) :
    ∃ c : Node I P → K, (∀ x, c x ≠ 0) ∧ (∀ x, c (mate x) = -c x) ∧
      ∀ e : Transition f p, ∀ v ∈ X, atSite e v → c e.val.1 = -c e.val.2 := by
  let t := tone f p X σ
  let c := fun x ↦ if t (.inl x) then (1:K) else -1
  have opposite (x y) (n : t (.inl x) ≠ t (.inl y)) : c x = -c y := by
    cases a : t (.inl x) <;> cases b : t (.inl y) <;> simp [c,a,b] at n ⊢
  refine ⟨c,fun _ ↦ by simp only [c]; split <;> simp,
    fun x ↦ opposite _ _ (tone_flip σ (.inl x)),?_⟩
  intro e v m k
  apply opposite
  have a := same_tone pot (a := Sum.inl e.val.1) (b := Sum.inr (v,false)) trivial m k.1
  have b := same_tone pot (a := Sum.inl e.val.2) (b := Sum.inr (v,true)) trivial m k.2
  intro l
  exact tone_flip (f := f) (p := p) (X := X) σ (.inr (v,false))
    (b.symm.trans (l.symm.trans a))

local instance (priority := high) gaugeExistential (p : V → Prop) :
    Decidable (∃ v, p v) := Classical.propDecidable _

variable [Fintype V] [Fintype I] [Fintype P]

theorem inert (c : Node I P → FieldOf f p)
    (flip : ∀ x, c (mate x) = -c x)
    (opp : ∀ e : Transition f p, ∀ v ∈ vertexSet δ t, atSite e v → c e.val.1 = -c e.val.2)
    (i j : Fin 2) :
    gauge (dirs f p) δ c (t i j) = 0 := by
  rw [gauge_apply]
  apply sum_eq_zero
  intro k _
  cases k with
  | inr u =>
    have eq : c (u,false) = -c (u,true) := flip (u,true)
    simp [leftEnd,rightEnd,eq]
  | inl e =>
    by_cases m : δ (.inl e) (t i j) = 0
    · rw [m,mul_zero]
    obtain ⟨v,a⟩ := e.property.2
    have n : v ∈ vertexSet δ t := mem_filter.mpr ⟨mem_univ _,e,a,
      fun eq ↦ m (congrArg (fun M ↦ M i j) eq)⟩
    simp [leftEnd,rightEnd,dirs,mate_twice,opp e v n a]

end GroupOptimization.GeneralDeltaIP.AstraWalks.Ports