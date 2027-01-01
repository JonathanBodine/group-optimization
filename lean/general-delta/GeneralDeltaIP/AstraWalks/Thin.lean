import GeneralDeltaIP.AstraWalks.Street

/-! # A product bound for selecting disjoint return spans -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Trails
open GeneralDeltaIP.Flow Finset
open scoped Classical

variable {V I U E : Type} {f : I → Dart V} {g : E → Dart U} {a b q : ℕ}

namespace Tour

variable {S : Finset I} {T : Tour f S} {C : Series} {m i j k : ℕ} {R : ℕ → Bool}
  {L : Tracks} {X Y : Finset ℕ}

open Relation

variable {M : Tracks} {D E : Set ℕ} {z : ℕ}


variable {J : Type} {A B : Finset J} {c : ℕ}

def Apart (A : Finset J) (D : J → Set ℕ) :=
  ∀ i ∈ A, ∀ j ∈ A, i ≠ j → Disjoint (D i) (D j)

def Capacity (T : Tour f S) (L : Tracks) (c : ℕ) :=
  ∀ X ∈ L, ∀ z, ∀ {J : Type} (A : Finset J) (D : J → Set ℕ), Apart A D →
    (∀ i ∈ A, T.Cross L (D i) X z) → A.card ≤ c

theorem Apart.sub {D : J → Set ℕ} (h : Apart A D) (s : B ⊆ A) : Apart B D :=
  fun i a j b ↦ h i (s a) j (s b)

theorem Apart.cost {D : J → Set ℕ} (h : Apart A D) (z : ℕ) :
    (A.filter (fun i ↦ z ∈ D i)).card ≤ 1 := by
  refine card_le_one.mpr fun i hi j hj ↦ ?_
  obtain ⟨a,u⟩ := mem_filter.mp hi
  obtain ⟨b,v⟩ := mem_filter.mp hj
  exact by_contra fun n ↦ Set.disjoint_left.mp (h _ a _ b n) u v

theorem harvest (P Q : J → ℕ) (b : ℕ)
    (thin : ∀ z, (A.filter fun i ↦ z ∈ spanAt (P i) (Q i)).card ≤ b) :
    ∃ B ⊆ A, A.card ≤ B.card * b ∧ ∀ i ∈ B, ∀ j ∈ B, i ≠ j →
      Disjoint (spanAt (P i) (Q i)) (spanAt (P j) (Q j)) := by
  let l j := min (P j) (Q j)
  let r j := max (P j) (Q j)
  obtain ⟨B,sub,d,hit⟩ := Piercing.earliest l r A (fun _ _ ↦ min_le_max)
  let U k := A.filter fun i ↦ r k ∈ spanAt (P i) (Q i)
  refine ⟨B,sub,le_trans (card_le_card ?_) (card_biUnion_le_card_mul B U b
    (fun k _ ↦ thin (r k))),?_⟩
  · intro i hi
    obtain ⟨k,hk,e⟩ := hit i hi
    exact mem_biUnion.mpr ⟨k,hk,mem_filter.mpr ⟨hi,mem_Icc.mpr e⟩⟩
  exact fun _ hi _ hj ne ↦ disjoint_left.mpr fun _ u v ↦
    Set.disjoint_left.mp (d hi hj ne) (mem_Icc.mp u) (mem_Icc.mp v)

variable {D : J → Set ℕ} {t : J → Thread}

private theorem covered {p : Thread} (h : T.Street M X z E C m p) (u : i ≤ m)
    (s : k ∈ p.span i) (n : k ∉ E) :
    C i ∈ M.erase X ∧ T.Cross (M.erase X) E (C i) k := by
  have pos : 0 < i := by
    by_contra! eq
    have e : i = 0 := by omega
    simp [Thread.span,spanAt,e,h.chain.first] at s
    exact n (s.symm ▸ h.start.1)
  have lt : i < m := by
    by_contra! eq
    have e := u.antisymm eq
    have last := h.chain.last
    rw [Nat.add_sub_cancel] at last
    simp [Thread.span,spanAt,e,← last] at s
    exact n (s.symm ▸ h.stop.1)
  have ne : C i ≠ X := fun e ↦ pos.ne' (h.valid.2.1.2 lt (show 0 < m from by omega)
    (e.trans h.root.symm))
  refine ⟨mem_erase.mpr ⟨ne,h.valid.2.1.1 _ lt⟩,?_⟩
  obtain ⟨a,b,pth⟩ := h.runs i pos lt
  obtain ⟨x,y⟩ := h.chain.points i (Nat.lt_succ_of_le u)
  have na : p.arrive i ≠ k := fun e ↦ n (e ▸ a)
  have nb : p.leave i ≠ k := fun e ↦ n (e ▸ b)
  simp only [Thread.span,spanAt,mem_Icc] at s
  by_cases left : p.arrive i < k
  · exact ⟨_,x,_,y,left,by omega,a,b,pth⟩
  exact ⟨_,y,_,x,by omega,by omega,b,a,pth.reverse⟩

theorem density (sep : Apart A D) (cap : T.Capacity (M.erase X) c)
    (h : ∀ j ∈ A, T.Street M X z (D j) C m (t j)) (u : i ≤ m) (k : ℕ) :
    (A.filter fun j ↦ k ∈ (t j).span i).card ≤ 1+c := by
  let B := A.filter fun j ↦ k ∈ (t j).span i
  let E := B.filter fun j ↦ k ∉ D j
  have sub : B ⊆ A := filter_subset _ _
  have inc : E ⊆ A := (filter_subset _ _).trans sub
  have good (j) (m : j ∈ E) := covered (h _ (inc m)) u (mem_filter.mp (mem_filter.mp m).1).2
    (mem_filter.mp m).2
  have small : E.card ≤ c := by
    rcases E.eq_empty_or_nonempty with e|⟨j,m⟩
    · simp [e]
    exact cap _ (good _ m).1 k _ D (sep.sub inc) (fun i t ↦ (good i t).2)
  rw [← card_filter_add_card_filter_not (s := B) (fun j ↦ k ∈ D j)]
  exact Nat.add_le_add ((sep.sub sub).cost _) small

def Loose (t : J → Thread) (B : Finset J) (R : Finset ℕ) :=
  ∀ i ∈ R, ∀ j ∈ B, ∀ k ∈ B, j ≠ k → Disjoint ((t j).span i) ((t k).span i)

theorem thin (sep : Apart A D) (cap : T.Capacity (M.erase X) c)
    (h : ∀ j ∈ A, T.Street M X z (D j) C m (t j))
    (R : Finset ℕ) (u : ∀ i ∈ R, i ≤ m) :
    ∃ B ⊆ A, A.card ≤ B.card * (1+c)^R.card ∧ Loose t B R := by
  induction R using Finset.induction_on with
  | empty => exact ⟨A,Subset.rfl,by simp,by simp [Loose]⟩
  | @insert i R no ih =>
    obtain ⟨B,s,b,d⟩ := ih (fun _ hi ↦ u _ (mem_insert_of_mem hi))
    obtain ⟨F,a,f,g⟩ := harvest (fun j ↦ (t j).arrive i) (fun j ↦ (t j).leave i) _
      (density (sep.sub s) cap (fun j m ↦ h j (s m)) (u i (mem_insert_self ..)))
    refine ⟨F,a.trans s,b.trans ?_,?_⟩
    · rw [card_insert_of_notMem no,pow_succ',← mul_assoc]
      exact Nat.mul_le_mul_right _ f
    intro k v j x l y ne
    rcases mem_insert.mp v with rfl|v
    · exact g j x l y ne
    exact d k v j (a x) l (a y) ne

end Tour
end GroupOptimization.GeneralDeltaIP.AstraWalks.Trails
