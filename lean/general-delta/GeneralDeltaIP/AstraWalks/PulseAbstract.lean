import GeneralDeltaIP.AstraWalks.Stuck

/-! # Choosing one derivative for all affected objects -/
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

variable [Fintype P] [Algebra ℂ K] [Infinite K] {E : Type} [AddCommGroup E] [Module K E]
    (D : E → E → Derivation ℂ K K)
    (lin : ∀ z : K, bilinearAt (fun a b ↦ D a b z))

include lin

theorem pulse_count {A B : Finset (State J)} (sub : B ⊆ A)
    (Θ : State J → Two K)
    (act : ∀ u ∈ B, ∃ i j a b, D a b (Θ u i j) ≠ 0)
    (lim : ∀ a b, (A.filter fun u ↦ (Θ u).map (D a b) ≠ 0).card ≤ 4) :
    B.card ≤ 4 := by
  choose! i j h using act
  obtain ⟨a,b,n⟩ := avoid_pairs B (fun u a b ↦ D a b (Θ u (i u) (j u)))
    (fun u _ ↦ lin _) h
  refine le_trans (card_le_card ?_) (lim a b)
  intro u m
  exact mem_filter.mpr ⟨sub m,fun e ↦ n u m (congrArg (fun M ↦ M (i u) (j u)) e)⟩

theorem pulse_bad
    (L : Bool → E → P → K)
    (line : ∀ d, ∀ a b : E, ∀ s : K, L d (a+s • b) = L d a + s • L d b)
    (W : Submodule K (P → K)) (θ : Two K)
    (act : ∃ i j a b, D a b (θ i j) ≠ 0)
    (stuck : ∀ a b, Independent W (L true a) (L false b) → θ.map (D a b) = 0)
    (c d : E) : ¬ Independent W (L true c) (L false d) := by
  intro k
  obtain ⟨i,j,n⟩ := act
  obtain ⟨u,l,p₀,q₀⟩ := k.dual
  obtain ⟨w,r,p₁,q₁⟩ := k.swap.dual
  have non : ∃ a b, measure (L true a) (L false b) u w ≠ 0 := by
    refine ⟨c,d,?_⟩
    simp only [measure,q₀,zero_mul,sub_zero]
    exact mul_ne_zero p₀ p₁
  obtain ⟨a,b,h,s⟩ := avoid_two (lin (θ i j))
    (measure_bilinear (L true) (L false) (line true) (line false) u w) n non
  exact h (congrArg (fun M ↦ M i j) (stuck a b (measure_independent l r s)))

end GroupOptimization.GeneralDeltaIP.AstraWalks.Ports
