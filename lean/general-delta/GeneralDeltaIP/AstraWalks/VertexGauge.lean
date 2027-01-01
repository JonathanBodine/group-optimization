import GeneralDeltaIP.AstraWalks.SiteGauge

/-! # A nonzero off-diagonal forces an odd physical cycle -/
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

open private gauge_obstruction from GeneralDeltaIP.FlowEquality.Negative

variable [Fintype P]

theorem offDiagonal_obstruction [Algebra ℂ K] [CharZero K]
    (h : basisChange M N Y u θ) (free : objFree M Y u) (nz : offDiagonal θ)
    (d : Derivation ℂ K K) (kill : ∀ i j, d (θ i j) = 0)
    (σ : State J → K) (ρ : P → K) (flip : ∀ x, σ (mate x) = -σ x) (pos : ∀ x, σ x ≠ 0)
    (dp : ∀ i y, d (M i y) = -(ρ i + σ y) * M i y)
    (dq : ∀ i y, d (N i y) = -(ρ i + σ y) * N i y)
    (dz : ∀ i j, d (Y i j) = -(ρ i + ρ j) * Y i j) : False := by
  obtain ⟨⟨v,a⟩,⟨w,b⟩⟩ := h
  rcases nz with nz|nz
  · have r : Representation M N Y (mate u) (θ 1 1) (θ 0 1) w := by
      constructor
      · rw [mate_twice]; exact Independent.swap free
      rw [mate_twice,add_comm (_ • _) (_ • _)]
      exact (sub_eq_iff_eq_add.mp b.symm).trans (add_comm _ _)
    exact (mul_ne_zero (mul_ne_zero two_ne_zero (pos _)) nz)
      (gauge_obstruction r d (kill _ _) σ ρ (flip _) dp dq dz)
  have r : Representation M N Y u (θ 0 0) (θ 1 0) v :=
    ⟨free,(sub_eq_iff_eq_add.mp a.symm).trans (add_comm _ _)⟩
  exact (mul_ne_zero (mul_ne_zero two_ne_zero (pos _)) nz)
    (gauge_obstruction r d (kill _ _) σ ρ (flip _) dp dq dz)

theorem gauge_inverse [Fintype J] [Fintype U] [de : DecidableEq (State J)]
    (f : U → Dart J) (δ : U ⊕ J → Var J U) (c : State J → Fn J U)
    (hd : Equality.Basis δ) (a : U ⊕ J → ℂ) (h : ∀ j, a (.inr j) = 1) (x y : State J) :
    gauge f δ c ((generic f a)⁻¹ x y) = -(c x + c y) * (generic f a)⁻¹ x y := by
  let de' : DecidableEq (State J) := by clear de; infer_instance
  have eq : de = de' := Subsingleton.elim _ _
  subst de
  exact gauge_inv f δ c hd a h x y

variable [Fintype I]

theorem gauge_transfer (hd : Partial δ) (c : Node I P → FieldOf f p) (i : P) (x : Node I P) :
    gauge (dirs f p) δ c (transfer f p i x) = -(c (leaf i) + c x) * transfer f p i x := by
  exact gauge_inverse (dirs f p) δ c (variation hd) (fun _ ↦ 1)
    (fun _ ↦ rfl) (leaf i) x

theorem gauge_paint (hd : Partial δ) (c : Node I P → FieldOf f p) (i : P) (x : Node I P) :
    gauge (dirs f p) δ c (paint f p γ ψ g i x) =
      -(c (leaf i) + c x) * paint f p γ ψ g i x := by
  have a : gauge (dirs f p) δ c ((T f p γ ψ)⁻¹ (leaf i) x) =
      -(c (leaf i) + c x) * (T f p γ ψ)⁻¹ (leaf i) x := by
    exact gauge_inverse (dirs f p) δ c (variation hd)
      (twist (toll f p γ) ψ) (fun _ ↦ by simp [twist,charge]) (leaf i) x
  simp only [paint,rescale,of_apply,submatrix_apply,id_eq,Derivation.leibniz,a,smul_eq_mul,
    Derivation.map_algebraMap,mul_zero,add_zero]
  ring

theorem gauge_disc (hd : Partial δ) (c : Node I P → FieldOf f p) (i j : P) :
    gauge (dirs f p) δ c (discrepancy f p γ ψ g i j) =
      -(c (leaf i) + c (leaf j)) * discrepancy f p γ ψ g i j := by
  simp only [discrepancy,responseDiff,of_apply,map_sub,Derivation.leibniz,smul_eq_mul,
    Derivation.map_algebraMap,gauge_transfer hd,gauge_paint hd,mul_zero,zero_add]
  ring

attribute [local instance 2000] gaugeExistential

variable [Fintype V]

theorem active_cycle (hd : Partial δ)
    (free : objFree (transfer f p) (discrepancy f p γ ψ g) o)
    (rep : basisChange (transfer f p) (paint f p γ ψ g) (discrepancy f p γ ψ g) o t)
    (nz : offDiagonal t) :
    ∃ C, OddCycle f C ∧ ∀ e ∈ C, Inside f (vertexSet δ t) e.1 := by
  by_contra bad
  obtain ⟨σ,h⟩ := Signs.potential (show BalancedOn f (vertexSet δ t) from bad)
  obtain ⟨c,pos,flip,m⟩ := site_gauge (K := FieldOf f p) h p
  exact offDiagonal_obstruction rep free nz (gauge (dirs f p) δ c) (inert c flip m)
    c (fun i ↦ c (leaf i)) flip pos (gauge_transfer hd c) (gauge_paint hd c) (gauge_disc hd c)

end GroupOptimization.GeneralDeltaIP.AstraWalks.Ports
