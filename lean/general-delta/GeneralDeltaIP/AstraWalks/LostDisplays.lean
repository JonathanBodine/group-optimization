import GeneralDeltaIP.AstraWalks.LostChange
import GeneralDeltaIP.AstraWalks.ExpandedDom

/-! # A common loss of at most twenty columns per cut object -/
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

theorem inv_match [Fintype J] [Fintype U] [de : DecidableEq (State J)]
    (f : U → Dart J) (a : U ⊕ J → ℂ) : Equality.inv f a = (generic f a)⁻¹ := by
  let de' : DecidableEq (State J) := by clear de; infer_instance
  have eq : de = de' := Subsingleton.elim _ _
  subst de
  rfl

theorem transfer_display (f : I → Dart V) (p : P → State V) :
    display source (Equality.inv (dirs f p) (fun _ ↦ 1)) 1 = transfer f p := by
  ext i j
  simp only [display,of_apply,Pi.one_apply,map_one,one_mul,transfer,submatrix_apply,id_eq]
  rw [inv_match]
  rfl

theorem paint_display (f : I → Dart V) (p : P → State V) (γ : Node I P → G)
    (ψ : AddChar G ℂ) (g : P → ℂ) :
    display source (Equality.inv (dirs f p) (twist (toll f p γ) ψ)) g = paint f p γ ψ g := by
  rw [inv_match]
  rfl

theorem lost_displays (γ : Node I P → G) (ψ : AddChar G ℂ) (g : P → ℂ)
    {d : Var (I ⊕ P) (Transition f p)}
    (cut : Isolated (dirs f p) (sources I P) R O) (varies : Varies (dirs f p) O d) :
    let M := transfer f p
    let N := paint f p γ ψ g
    let Y := discrepancy f p γ ψ g
    ∃ W : Submodule (FieldOf f p) (P → FieldOf f p), finrank (FieldOf f p) W ≤ 20*R.card ∧
      ∀ u θ, basisChange M N Y u θ → θ.map d ≠ 0 →
        ¬ Independent (space Y ⊔ W) (M.col u) (M.col (mate u)) := by
  intro M N Y
  have sub (i : P) : source i ∈ sources I P := mem_image_of_mem _ (mem_univ _)
  obtain ⟨F,fs,reached⟩ := accessible_display (f := dirs f p) (X := R) sub
  obtain ⟨A,asize,h⟩ := approx_display sub cut varies 1 (fun _ ↦ 1) (fun _ ↦ rfl)
  obtain ⟨B,bsize,k⟩ := approx_display sub cut varies g (twist (toll f p γ) ψ)
    (fun _ ↦ by simp [twist,charge])
  rw [transfer_display] at reached h
  rw [paint_display] at k
  let W := F ⊔ (A ⊔ B)
  have left : A ≤ W := le_sup_left.trans le_sup_right
  have right : B ≤ W := le_sup_right.trans le_sup_right
  have z : space (Y.map d) ≤ W := by
    apply space_le
    intro i
    have arrive : Arrives (dirs f p) (sources I P) R (mate (leaf i)) :=
      arrived (sub i)
    have eq : (Y.map d).col i =
        (M.map d).col (leaf i) - algebraMap ℂ (FieldOf f p) (g i) • (N.map d).col (leaf i) := by
      ext j
      simp [Y,discrepancy,responseDiff,M,N,Derivation.leibniz,Algebra.smul_def]
    rw [eq]
    exact W.sub_mem (left (h _ arrive)) (W.smul_mem _ (right (k _ arrive)))
  refine ⟨W,?_,?_⟩
  · exact (dim_sum _ _).trans ((Nat.add_le_add fs ((dim_sum _ _).trans
      (Nat.add_le_add asize bsize))).trans (by omega))
  intro x θ rep live free
  have le : F ≤ space Y ⊔ W := le_sup_left.trans le_sup_right
  have u := reached x (mt (@le _) free.left)
  have v := reached (mate x) (mt (@le _) free.swap.left)
  exact live (lost_change rep d z (left (h x v)) (left (h _ (by rw [mate_twice]; exact u)))
    (right (k x v)) (right (k _ (by rw [mate_twice]; exact u))) free)

end GroupOptimization.GeneralDeltaIP.AstraWalks.Ports
