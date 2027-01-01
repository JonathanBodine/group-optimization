import GeneralDeltaIP.Paper3.SparseValues
import GeneralDeltaIP.SwitchUnits.Results

/-!
# Unit-column differences from arbitrary finite alphabets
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

def Units (A : I → Word K V) (a : R → I) (x : R × Bool → V) :=
  Injective x ∧ ∀ i j, A (a i) (x (j,false)) - A (a i) (x (j,true)) ≠ 0 ↔ i = j

def values (A : I → Word K V) (C : Finset K) := ∀ i v, A i v ∈ C

theorem triangular (n c : ℕ) (S : Finset I) (size : (c+1)^n < S.card)
    (inj : Injective A) (entries : values A C) (cost : C.card ≤ c) :
    ∃ (a : Fin n → V) (d : Fin n → I) (r : I), r ∈ S ∧ (∀ i, d i ∈ S) ∧
      (∀ i, A (d i) (a i) ≠ A r (a i)) ∧ ∀ i j, i < j → A (d i) (a j) = A r (a j) := by
  induction n generalizing S with
  | zero =>
    obtain ⟨r,hr⟩ := card_pos.mp (show 0 < S.card by omega)
    exact ⟨Fin.elim0,Fin.elim0,r,hr,fun i ↦ i.elim0,fun i ↦ i.elim0,fun i ↦ i.elim0⟩
  | succ n ih =>
    obtain ⟨a,ha,b,hb,ne⟩ := one_lt_card.mp
      (lt_of_le_of_lt (Nat.one_le_pow _ _ (by omega)) size)
    obtain ⟨x,hx⟩ := not_forall.mp (mt funext (inj.ne ne))
    rw [pow_succ'] at size
    obtain ⟨u,_,large⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
      (f := fun i ↦ A i x) (s := S) (fun i _ ↦ entries i x)
      (lt_of_le_of_lt (Nat.mul_le_mul_right _ (show C.card ≤ c+1 by omega)) size)
    obtain ⟨d,e,r,hr,he,diag,off⟩ := ih _ large
    have escape : ∃ y ∈ S, A y x ≠ u := by
      by_cases h : A a x = u
      · exact ⟨b,hb,fun eq ↦ hx (h.trans eq.symm)⟩
      exact ⟨a,ha,h⟩
    obtain ⟨y,hy,dy⟩ := escape
    have er := (mem_filter.mp hr).2
    refine ⟨Fin.snoc d x,Fin.snoc e y,r,(mem_filter.mp hr).1,?_,?_,?_⟩
    · intro i
      cases i using Fin.lastCases with
      | last => simpa using hy
      | cast i => simpa using (mem_filter.mp (he i)).1
    · intro i
      cases i using Fin.lastCases with
      | last => simpa only [Fin.snoc_last,er] using dy
      | cast i => simpa using diag i
    · intro i j hij
      cases i using Fin.lastCases with
      | last => exact False.elim (not_lt_of_ge (Fin.le_last j) hij)
      | cast i =>
        cases j using Fin.lastCases with
        | last =>
          simp only [Fin.snoc_last,Fin.snoc_castSucc]
          exact (mem_filter.mp (he i)).2.trans er.symm
        | cast j => simpa using off i j (Fin.castSucc_lt_castSucc_iff.mp hij)

private def pos (p : Fin s × Bool) : Fin (2*s+1) :=
  ⟨2*p.1.val + (if p.2 then 1 else 0),by split <;> omega⟩

private theorem pos_inj : Injective (pos (s := s)) := by
  rintro ⟨i,u⟩ ⟨j,v⟩
  cases u <;> cases v <;> simp [pos,Fin.ext_iff] <;> omega

private theorem extract (A : I → Word K V) (a : Fin n → V) (b : Fin n → I) (r : Word K V)
    (ne : ∀ i, A (b i) (a i) ≠ r (a i))
    (off : ∀ i j, i < j → A (b i) (a j) = r (a j))
    (f : Fin (2*s+1) ↪o Fin n) (u v : K)
    (same : ∀ i j, i < j → r (a (f i)) = u ∧ A (b (f j)) (a (f i)) = v) :
    ∃ (c : Fin s → I) (x : Fin s × Bool → V), Injective c ∧ Units A c x := by
  have ia : Injective a := by
    intro i j eq
    rcases lt_trichotomy i j with h|h|h
    · exact (ne i (by rw [eq]; exact off i j h)).elim
    · exact h
    exact (ne j (by rw [← eq]; exact off j i h)).elim
  have ib : Injective b := by
    intro i j eq
    rcases lt_trichotomy i j with h|h|h
    · exact (ne j (by rw [← eq]; exact off i j h)).elim
    · exact h
    exact (ne i (by rw [eq]; exact off j i h)).elim
  let l (i : Fin s) := pos (i,false)
  let h (i : Fin s) := pos (i,true)
  have lt (i) : l i < h i := by simp [l,h,pos,Fin.lt_def]
  have apart (i j) (ij : i < j) : h i < l j := by
    simp [l,h,pos,Fin.lt_def]
    omega
  have upper (i) : h i < Fin.last (2*s) := by
    simp [h,pos,Fin.lt_def]
    omega
  have eq (i) : r (a (f (l i))) = r (a (f (h i))) :=
    (same _ _ (lt i)).1.trans (same _ _ (upper i)).1.symm
  refine ⟨fun i ↦ b (f (l i)),a ∘ f ∘ pos,?_,ia.comp (f.injective.comp pos_inj),?_⟩
  · intro i j hij
    exact congrArg Prod.fst (pos_inj (f.injective (ib hij)))
  intro i j
  change A (b (f (l i))) (a (f (l j))) - A (b (f (l i))) (a (f (h j))) ≠ 0 ↔ i = j
  rcases lt_trichotomy i j with ij|rfl|ji
  · have lo := (lt i).trans (apart i j ij)
    simp only [ij.ne,off _ _ (f.strictMono lo),off _ _ (f.strictMono (lo.trans (lt j))),
      eq j,sub_self,ne_eq,not_true_eq_false]
  · rw [off _ _ (f.strictMono (lt i)),← eq i,sub_ne_zero]
    exact iff_of_true (ne _) rfl
  have hi := apart j i ji
  simp [ji.ne.symm,(same _ _ ((lt j).trans hi)).2,(same _ _ hi).2,sub_self]


theorem oneList (s c : ℕ) :
    ∃ n : ℕ, ∀ {K I V : Type} [Field K] [Fintype I] {C : Finset K}
      (A : I → Word K V), n ≤ Fintype.card I → Injective A → values A C → C.card ≤ c →
        ∃ (a : Fin s → I) (x : Fin s × Bool → V), Injective a ∧ Units A a x := by
  obtain ⟨n,ramsey⟩ := DirectedPaths.pairRamsey ((c+1)*(c+1)) (2*s+1) (by positivity)
  refine ⟨(c+1)^n + 1,?_⟩
  intro K I V _ _ C A large inj entries cost
  obtain ⟨a,b,r,_,_,diag,off⟩ := triangular n c univ (by rw [card_univ]; omega) inj entries cost
  let g := Classical.choice (Function.Embedding.nonempty_of_card_le
    (show Fintype.card C ≤ Fintype.card (Fin (c+1)) by simp; omega))
  let code (i : I) (x : V) := g ⟨A i x,entries i x⟩
  obtain ⟨S,card,v,same⟩ := ramsey n le_rfl (fun i j _ ↦
    finProdFinEquiv (code r (a i),code (b j) (a i)))
  let f := S.orderEmbOfFin card
  let t : Fin (2*s+1) := 0
  let u := Fin.last (2*s)
  by_cases big : 0 < s
  · have pairs (i j) (lt : i < j) :
        finProdFinEquiv (code r (a (f i)),code (b (f j)) (a (f i))) = v :=
      same _ (S.orderEmbOfFin_mem card i) _ (S.orderEmbOfFin_mem card j) (f.strictMono lt)
    refine extract A a b (A r) diag off f (A r (a (f t))) (A (b (f u)) (a (f t))) ?_
    intro i j lt
    have eq := Prod.mk.inj (finProdFinEquiv.injective ((pairs i j lt).trans
      (pairs t u (by simp [t,u,Fin.lt_def]; omega)).symm))
    exact ⟨congrArg Subtype.val (g.injective eq.1),congrArg Subtype.val (g.injective eq.2)⟩
  have : s = 0 := by omega
  subst s
  exact ⟨Fin.elim0,fun x ↦ x.1.elim0,fun i ↦ i.elim0,fun x ↦ x.1.elim0,fun i ↦ i.elim0⟩

end Sparse

end GroupOptimization.GeneralDeltaIP.Paper.S3
