import GeneralDeltaIP.Paper3.SparseRectangle

/-!
# Forcing a complete minor from two large disjoint lists
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

namespace Sparse

open Binary Function Matrix Replication
open Module (finrank)
open scoped Classical

variable {K E V I J W M F R : Type} [Field K] {m n p q k c r t s L h : ℕ}
variable {U X : Code K E} {Y : Code K I} {Z : Code K J} {C : Finset K}

open Finset
variable {a b z : E → V} {A : I → V → K} {q' : V → W} {T X' Y' : Set V}

open Switch (Rect Axis both branch Ends)


theorem diagonalBlock {X Y : Bool → Fin m → Fin m → K} (hx : Flip X) (hy : Flip Y) :
    ∃ b c, HasMinor (frame (whole X Y b c)) (bipartite K m) := by
  obtain ⟨b,first⟩ := diagonal hx
  obtain ⟨c,second⟩ := diagonal hy
  let A := whole X Y b c
  let potentials (x : Word K (Axis m m)) := Sum.elim
    (fun i ↦ -(X (b i) i ⬝ᵥ (x ∘ Sum.inl))) (fun j ↦ Y (c j) j ⬝ᵥ (x ∘ Sum.inr))
  have onto : Surjective potentials := by
    intro y
    obtain ⟨u,hu⟩ := first (-(y ∘ Sum.inl))
    obtain ⟨v,hv⟩ := second (y ∘ Sum.inr)
    refine ⟨Sum.elim u v,?_⟩
    funext e
    cases e with
    | inl i => exact (congrArg Neg.neg (congrFun hu i)).trans (neg_neg _)
    | inr j => exact congrFun hv j
  let D := Subdivision.diff K (Sum.inl ∘ (Prod.fst : Rect m m → Fin m)) (Sum.inr ∘ Prod.snd)
  have evaluate (x : Word K (Axis m m)) : readings A x = D (potentials x) := by
    funext e
    change A e ⬝ᵥ x = potentials x (.inr e.2) - potentials x (.inl e.1)
    have split : A e ⬝ᵥ x = X (b e.1) e.1 ⬝ᵥ (x ∘ Sum.inl) +
        Y (c e.2) e.2 ⬝ᵥ (x ∘ Sum.inr) := by
      rw [dotProduct,Fintype.sum_sum_type]
      rfl
    simp only [split,potentials,Sum.elim_inl,Sum.elim_inr,sub_neg_eq_add,add_comm]
  have eq : copies (frame A) Sum.inr = bipartite K m := by
    ext y
    constructor
    · rintro ⟨_,⟨x,rfl⟩,rfl⟩
      exact ⟨potentials x,(evaluate x).symm⟩
    rintro ⟨v,rfl⟩
    obtain ⟨x,rfl⟩ := onto v
    exact ⟨_,⟨x,rfl⟩,evaluate x⟩
  refine ⟨b,c,?_⟩
  rw [← eq]
  exact Minor.refl.has.read_inj Sum.inr_injective

theorem force (m c : ℕ) (pos : 0 < m) :
    ∃ p q : ℕ, ∀ {E K : Type} [Field K] {U : Code K E} {C : Finset K},
      Palette U C → C.card ≤ c → Freely U p q → sMinor U (full K m) := by
  obtain ⟨p,q,pick⟩ := thin m c pos
  refine ⟨p,q,?_⟩
  intro E K _ U C pal size free
  obtain ⟨X,Y,hx,hy,all⟩ := pick pal size free
  obtain ⟨b,d,pairs⟩ := diagonalBlock hx hy
  exact (all b d).trans (unsigned (pairs.trans (matchMinor K m)))

/-- A uniform bound valid on any set supporting the finite star templates.
Distinctness suffices at this stage. -/
def Limit (m c h n : ℕ) :=
  ∀ {E V I K : Type} [Field K] [Fintype V] [Fintype I] {C : Finset K}
    {a z : E → V} {A : I → Word K V} {S : Set V},
    Even A → Safe (system a z A) C m → C.card ≤ c → Switch.Mobile a z S h →
      Rich A S → Fintype.card I ≤ n

theorem interior (m c : ℕ) (pos : 0 < m) :
    ∃ h n : ℕ, c+2 ≤ h ∧ Limit m c h n := by
  obtain ⟨p,q,get⟩ := force m c pos
  obtain ⟨n,pick⟩ := selection (Rect p q) ((c+1)^2)
  refine ⟨Fintype.card (Ends p q × Bool) + Fintype.card (Axis p q) + (c+2),n,by omega,?_⟩
  intro E V I K _ _ _ C a z A S even safe size mobile rich
  by_contra! big
  have bound : (differences C).card ≤ (c+1)^2 :=
    (card_differences C).trans (Nat.pow_le_pow_left (by omega) _)
  obtain ⟨f,x,y,inj,hx,hy,ib,sub⟩ := pick A S big.le rich
    (fun i v hv ↦ letter even safe.palette mobile (by omega) hv i) bound
  have move := mobile (Nat.le_add_right _ _) (both x y) (branch p q ∘ Prod.fst) ib sub
  have free := toFrame a z (A ∘ f) x y (fun i ↦ even (f i)) hx hy ib move
  have subm := unsigned (rowMinor a z A f inj)
  exact safe.no (subm.trans (get (safe.below subm).palette size free))

end Sparse

end GroupOptimization.GeneralDeltaIP.Paper.S3
