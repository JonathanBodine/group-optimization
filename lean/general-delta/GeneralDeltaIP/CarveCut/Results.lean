import GeneralDeltaChallenges.CarvePart
import GeneralDeltaIP.CarvePaint.Results

/-! # A disk, a weak disk, and the annular map along a separating loop -/

namespace GroupOptimization.GeneralDeltaIP.Carve

open Faces Relations PairRepair
open scoped Classical

private theorem rim_dot {V : Type} {n : ℕ} (p : Fin (n+1) → V) (x : Bits V)
    (s : Bits (Fin (n+1))) : cyclic n (x ∘ p) ⬝ᵥ s = rim p x s := by
  rw [cyclic,rotate]
  rfl

private theorem rim_shift {V : Type} {n : ℕ} (p : Fin n → V) (x : Bits V)
    (s r : Bits (Fin n)) (u : ZMod 2) (add : ∀ i, s i + u = r i) :
    rim p x r = rim p x s := by
  simp only [rim,← add,mul_add,Finset.sum_add_distrib]
  have shift : ∑ i, (x (p i) + x (p (finRotate n i))) * u = 0 := by
    simp only [add_mul,Finset.sum_add_distrib]
    rw [Equiv.sum_comp (finRotate n) (fun i ↦ x (p i) * u),CharTwo.add_self_eq_zero]
  rw [shift,add_zero]

private theorem word_congr {E V : Type} [Fintype E] {a b : E → V} {L : Set E}
    {z w : Bits E} (eq : ∀ i ∈ L, z i = w i) (x : Bits V) :
    Surface.word a b L x ⬝ᵥ z = Surface.word a b L x ⬝ᵥ w := by
  rw [sum_word,sum_word]
  apply Finset.sum_congr rfl
  intro i hi
  rw [eq i (Set.mem_toFinset.mp hi)]

theorem cut_of_laws : Part → Extend → Local → Cut := by
  intro part extend loc E V F _ m n a b H p c d q y e t wit loop col apart
  obtain ⟨adj,star⟩ := loc wit loop col apart
  have weak (u : ZMod 2) : Weak a b (side c d H t u) y c d (lip c d t e u) := by
    refine ⟨?_,adj u⟩
    intro z r bal
    have check : test a b (side c d H t u) p y z 0 r := by
      intro x
      rw [show rim p x 0 = 0 by simp [rim],zero_add]
      exact bal x
    obtain ⟨f,w,edges,_,tips⟩ := extend wit loop col u z 0 r check (fun _ ↦ rfl)
    refine ⟨fun i ↦ f i + w,?_,funext tips⟩
    intro i hi
    change f (c i) + w + (f (d i) + w) = z i
    rw [add_add_add_comm,CharTwo.add_self_eq_zero,add_zero]
    exact edges i hi
  have base (i) : t (q i) = 0 := congrFun col.base i
  refine ⟨⟨?_,adj 1⟩,weak 0,⟨?_,star⟩⟩
  · intro z r
    refine ⟨(weak 1).law z r,?_⟩
    rintro ⟨f,eq,rfl⟩ x
    have zero : flag t 1 f ∘ q = 0 := by
      funext i
      simp [flag,base]
    have h := part wit loop col 1 f x
    rw [zero,show rim p x 0 = 0 by simp [rim],zero_add] at h
    rw [← word_congr (z := Clique.cuts c d f) eq x]
    exact h
  intro z s r
  simp only [Surface.balanced,rim_dot]
  constructor
  · intro bal
    obtain ⟨f,w,edges,gaps,tips⟩ := extend wit loop col 0 z s r bal (fun ne ↦ (ne rfl).elim)
    exact ⟨f,0,w,edges,fun i ↦ (add_zero _).trans (congrFun gaps i),tips⟩
  rintro ⟨f,u,v,edges,left,right⟩ x
  have clear : flag t 0 f ∘ q = f ∘ q := by
    funext i
    simp [flag,base]
  have h := part wit loop col 0 f x
  rw [clear] at h
  rw [← word_congr edges x,rim_shift p x (f ∘ q) s u left,
    rim_shift y x (f ∘ lip c d t e 0) r v right]
  exact h

end GroupOptimization.GeneralDeltaIP.Carve
