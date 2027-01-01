import GeneralDeltaIP.AstraWalks.WholeRank
import GeneralDeltaIP.FlowEquality.WickRatio

/-! # The two visible diagonal blocks determine reciprocal factors -/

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
open Module LinearMap
variable [Fintype P] {Y : ∀ b, Submodule K (Vector K side b)}
  {A B : Matrix P P K}

def invisible (A B : Matrix P P K) (Y : ∀ b, Submodule K (Vector K side b)) :=
  ∀ U : List (Column K side), Test Sigma.fst U → U.length ≤ 4 →
    (∀ x ∈ U, freeAt Y x) → pf (test A) U = pf (test B) U

def proportions (A B : Matrix P P K) (Y : ∀ b, Submodule K (Vector K side b)) (s : K) :=
  ∀ x y, freeAt Y x → freeAt Y y →
    test A x y =
      (if x.1 = y.1 then (if x.1 then s else s⁻¹) else 1) * test B x y

theorem proportional (size : large side c Y) (h : invisible A B Y)
    (high : ∀ d, 10*c+10 < (blockAt A side d d).rank) :
    ∃ s, s ≠ 0 ∧ proportions A B Y s := by
  apply wickRatio Sigma.fst (test A) (test B) (freeAt Y) h
  intro d
  by_contra! n
  have l := rankBlock size A d d
    (fun x a y b ↦ n ⟨d,x⟩ ⟨d,y⟩ a b rfl rfl)
  specialize high d
  omega

theorem proportional_small {s : K} (size : large side c Y) (nz : s ≠ 0)
    (h : proportions A B Y s) :
    (s • blockAt A side false false - blockAt B side false false).rank ≤ 2*c := by
  rw [two_mul]
  apply viaSpaces _ _ _ (size false) (size false)
  intro x a y b
  have e := h ⟨false,x⟩ ⟨false,y⟩ a b
  simp only [test_block,ite_true,Bool.false_eq_true,ite_false] at e
  rw [sub_mulVec,smul_mulVec,dotProduct_sub,dotProduct_smul,smul_eq_mul,e,mul_inv_cancel_left₀ nz,sub_self]

theorem proportional_total {s w : K} (size : large side c Y) (nz : w ≠ 0)
    (e : w^2 = s) (h : proportions A B Y s) :
    (normalized side (fun d ↦ if d then w else w⁻¹) A B).rank ≤ 4*c := by
  subst s
  apply wholeRank size
  intro x y a b
  rw [normalized_test,h x y a b]
  cases x.1 <;> cases y.1 <;> simp <;> field_simp <;> ring

theorem cross_test (h : invisible A B Y) (x y : Column K side)
    (a : freeAt Y x) (b : freeAt Y y) (ne : x.1 ≠ y.1) :
    test A x y = test B x y := by
  rw [← Wick.pair (test A) x y,← Wick.pair (test B) x y]
  apply h
  · cases e : x.1 <;> cases d : y.1 <;> simp [Test,e,d] at ne ⊢
  · simp
  simp [a,b]

end GroupOptimization.GeneralDeltaIP.AstraWalks.Ports