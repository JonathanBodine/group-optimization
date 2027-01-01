import GeneralDeltaChallenges.AstraWalksActive

/-! # Simultaneous nonvanishing of finitely many bilinear forms -/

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

variable {E : Type} [AddCommGroup E] [Module K E]

def straight (F : E → K) :=
  ∀ (x y : E) (t : K), F (x + t • y) = F x + t * F y

def bilinearAt (F : E → E → K) :=
  (∀ y, straight (fun x ↦ F x y)) ∧ ∀ x, straight (F x)

theorem avoid_zeros [Infinite K] (S : Finset J) (F : J → E → K)
    (h : ∀ j ∈ S, straight (F j)) (n : ∀ j ∈ S, ∃ x, F j x ≠ 0) :
    ∃ x, ∀ j ∈ S, F j x ≠ 0 := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert i S _ ih =>
    obtain ⟨x,l⟩ := n i (mem_insert_self ..)
    obtain ⟨y,u⟩ := ih (fun j m ↦ h j (mem_insert_of_mem m)) (fun j m ↦ n j (mem_insert_of_mem m))
    let R := (insert i S).image fun j ↦ -(F j x) / F j y
    obtain ⟨t,g⟩ := Infinite.exists_notMem_finset R
    refine ⟨x + t • y,?_⟩
    intro j a
    rw [h j a]
    by_cases e : F j y = 0
    · obtain rfl := (mem_insert.mp a).resolve_right (fun m ↦ u _ m e)
      simpa [e] using l
    intro z
    exact g (mem_image.mpr ⟨j,a,(div_eq_iff e).mpr
      (neg_eq_of_add_eq_zero_left ((add_comm _ _).trans z))⟩)

theorem avoid_pairs [Infinite K] (S : Finset J) (F : J → E → E → K)
    (h : ∀ j ∈ S, bilinearAt (F j)) (n : ∀ j ∈ S, ∃ x y, F j x y ≠ 0) :
    ∃ x y, ∀ j ∈ S, F j x y ≠ 0 := by
  choose! a b m using n
  obtain ⟨x,e⟩ := avoid_zeros S (fun j x ↦ F j x (b j))
    (fun j z ↦ (h j z).1 _) (fun j z ↦ ⟨_,m j z⟩)
  obtain ⟨y,t⟩ := avoid_zeros S (fun j ↦ F j x)
    (fun j z ↦ (h j z).2 _) (fun j z ↦ ⟨_,e j z⟩)
  exact ⟨x,y,t⟩

theorem avoid_two [Infinite K] {F H : E → E → K} (a : bilinearAt F) (b : bilinearAt H)
    (u : ∃ x y, F x y ≠ 0) (v : ∃ x y, H x y ≠ 0) :
    ∃ x y, F x y ≠ 0 ∧ H x y ≠ 0 := by
  obtain ⟨x,y,e⟩ := avoid_pairs (univ : Finset Bool) (fun i ↦ if i then F else H)
    (by intro i _; cases i; exact b; exact a)
    (by intro i _; cases i; exact v; exact u)
  exact ⟨x,y,e true (mem_univ _),e false (mem_univ _)⟩

end GroupOptimization.GeneralDeltaIP.AstraWalks.Ports