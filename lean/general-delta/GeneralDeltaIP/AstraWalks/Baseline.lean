import GeneralDeltaIP.AstraWalks.VertexSets
import GeneralDeltaIP.FlowEquality.Leaf

/-! # Solving one column of the inverse equation at an object -/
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

variable [Fintype J] [Fintype U]

theorem mate_entry (F : U → Dart J) (x : State J) :
    generic F (fun _ ↦ 1) (mate x) x ≠ 0 := by
  rw [generic_eq,adjacency,Matrix.sum_apply,sum_eq_single (.inr x.1)]
  · obtain ⟨v,b⟩ := x
    cases b <;> simp [leftEnd,rightEnd,alt,mate]
  · intro e _ ne
    cases e with
    | inl i =>
      have l : ¬ ((F i).tail = mate x ∧ mate (F i).head = x) :=
        fun a ↦ (F i).diff ((congrArg Prod.fst a.1).trans (congrArg Prod.fst a.2).symm)
      have r : ¬ ((F i).tail = x ∧ mate (F i).head = mate x) :=
        fun a ↦ (F i).diff ((congrArg Prod.fst a.1).trans (congrArg Prod.fst a.2).symm)
      simp [alt,leftEnd,rightEnd,l,r]
    | inr v =>
      have h : v ≠ x.1 := fun e ↦ ne (congrArg Sum.inr e)
      have a : (v,true) ≠ x := fun e ↦ h (congrArg Prod.fst e)
      have b : (v,false) ≠ x := fun e ↦ h (congrArg Prod.fst e)
      simp [leftEnd,rightEnd,alt,a,b]
  simp

theorem off_entry (F : U → Dart J) {x y : State J} (ne : y ≠ mate x)
    (h : generic F (fun _ ↦ 1) y x ≠ 0) :
    ∃ i, ((F i).tail = y ∧ mate (F i).head = x) ∨ ((F i).tail = x ∧ mate (F i).head = y) := by
  by_contra! no
  apply h
  rw [generic_eq,adjacency,Matrix.sum_apply]
  apply sum_eq_zero
  intro e _
  cases e with
  | inl i =>
    simp [alt,leftEnd,rightEnd,not_and.mpr (no i).1,not_and.mpr (no i).2]
  | inr v =>
    have a : ¬ ((v,true) = y ∧ (v,false) = x) := by rintro ⟨rfl,rfl⟩; exact ne rfl
    have b : ¬ ((v,true) = x ∧ (v,false) = y) := by rintro ⟨rfl,rfl⟩; exact ne rfl
    simp [alt,leftEnd,rightEnd,a,b]

theorem baseline_in [Fintype P] [DecidableEq (State J)] (F : U → Dart J) (l : P → State J) (x : State J)
    (away : ∀ i, l i ≠ x) (W : Submodule (Fn J U) (P → Fn J U)) :
    let M := (generic F (fun _ ↦ 1))⁻¹.submatrix l id
    (∀ i, ¬ Independent W (M.col (F i).tail) (M.col (mate (F i).head)) ∨
      ((F i).tail ≠ x ∧ mate (F i).head ≠ x)) →
    ¬ Independent W (M.col x) (M.col (mate x)) := by
  intro M bad good
  obtain ⟨d,k,a,b⟩ := good.swap.dual
  let A := generic F (fun _ ↦ 1)
  have unit : IsUnit A.det := by
    unfold A
    convert generic_unit F (fun _ ↦ 1) (fun _ ↦ rfl) using 2
  have zero : ∑ y, A y x • M.col y = 0 := by
    ext i
    have eq := congrArg (fun N ↦ N (l i) x) (Matrix.nonsing_inv_mul _ unit)
    simpa [M,A,Matrix.mul_apply,one_apply,away i,Finset.sum_apply,mul_comm] using eq
  have z := congrArg (fun u ↦ u ⬝ᵥ d) zero
  simp only [sum_dotProduct,smul_dotProduct,smul_eq_mul,zero_dotProduct] at z
  rw [sum_eq_single (mate x)] at z
  · exact mul_ne_zero (mate_entry _ _) a z
  · intro y _ ne
    by_cases h : A y x = 0
    · rw [h,zero_mul]
    have dep : ¬ Independent W (M.col x) (M.col y) := by
      obtain ⟨i,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := off_entry F ne h
      · exact fun u ↦ (bad i).elim (fun l ↦ l u.swap) (fun l ↦ l.2 rfl)
      exact (bad i).resolve_right fun l ↦ l.1 rfl
    obtain ⟨w,m,u,s,e⟩ := Submodule.mem_sup.mp (dependent_mem dep good.left)
    obtain ⟨r,rfl⟩ := Submodule.mem_span_singleton.mp s
    rw [← e,add_dotProduct,k _ m,smul_dotProduct,b,smul_zero,add_zero,mul_zero]
  simp

end GroupOptimization.GeneralDeltaIP.AstraWalks.Ports
