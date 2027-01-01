import GeneralDeltaIP.AstraWalks.GraphMotion

/-! # Each link has a projected variation identity -/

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

theorem alt_wedge [DecidableEq U] (x y : U) (s : K) :
    alt x y s = wedge (s • Pi.single x 1) (Pi.single y 1) := by
  ext i j
  simp [alt,wedge,vecMulVec_apply,Pi.single_apply,eq_comm]
  split_ifs <;> simp_all

theorem wedge_scale (x y : U → K) (c : K) :
    wedge (c • x) y = c • wedge x y := by
  ext
  simp [wedge,vecMulVec_apply]
  ring

variable [Fintype I] [Fintype P]

theorem local_motion (γ : Node I P → G) (ψ : AddChar G ℂ) (g : P → ℂ)
    (d : Derivation ℂ (FieldOf f p) (FieldOf f p))
    (a b a' b' : Node I P → FieldOf f p)
    (l : (T f p γ 1).map d = wedge a b)
    (r : (T f p γ ψ).map d = wedge a' b') :
    let M := transfer f p
    let N := paint f p γ ψ g
    Motion d M N (discrepancy f p γ ψ g)
      (M *ᵥ a) (M *ᵥ b) (N *ᵥ a') (N *ᵥ b') :=
  graph_motion γ ψ g (AlgHom.id ℂ _) d a b a' b' l r

theorem link_motion (f : I → Dart V) (p : P → State V) (γ : Node I P → G)
    (ψ : AddChar G ℂ) (g : P → ℂ) (e : Link f p) :
    let M := transfer f p
    let N := paint f p γ ψ g
    let Y := discrepancy f p γ ψ g
    let x := leftEnd (dirs f p) e
    let y := rightEnd (dirs f p) e
    modulo Y (wedge (M.col x) (M.col y))
      (algebraMap ℂ (FieldOf f p) (twist (toll f p γ) ψ e) • wedge (N.col x) (N.col y)) := by
  intro M N Y x y
  let s (χ : AddChar G ℂ) := algebraMap ℂ (FieldOf f p) (twist (toll f p γ) χ e)
  obtain ⟨d,t⟩ := basis_exists (I ⊕ P) (Transition f p)
  have h (χ : AddChar G ℂ) : (T f p γ χ).map (d e) =
      wedge (s χ • Pi.single x 1) (Pi.single y 1) := by
    rw [T,partial_generic t]
    exact alt_wedge _ _ _
  have k := (local_motion γ ψ g (d e) _ _ _ _ (h 1) (h ψ)).eq
  have z : s 1 = 1 := by simp [s,twist]
  rw [z,one_smul,mulVec_smul,mulVec_single_one,mulVec_single_one,
    mulVec_single_one,mulVec_single_one,wedge_scale] at k
  exact k

theorem variation_identity : Variation := by
  intro V I P G _ _ _ f p γ ψ g M N Y
  exact ⟨fun φ d a b a' b' u v ↦ (graph_motion γ ψ g φ d a b a' b' u v).eq,
    link_motion f p γ ψ g⟩

end GroupOptimization.GeneralDeltaIP.AstraWalks.Ports