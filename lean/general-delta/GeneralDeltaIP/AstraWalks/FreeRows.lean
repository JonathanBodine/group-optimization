import GeneralDeltaIP.AstraWalks.RoutesGrid

/-! # Counting clean rows and columns -/
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Returns
open GeneralDeltaIP.Flow GainGraphs Finset Marks DirectedPaths FenceClosure Orbits
open scoped Classical

variable {V I G : Type} {f : I → Dart V} {γ δ : I → G} {X R : Finset V} {S : Finset I}
  {x y z : State V} {T : Finset (State V)} {i : I} {φ : State V → G}
  {Ω : Finset V → Finset (State V)} {D : Digraph (State V)} {r w n m b p : ℕ}


open Atoms
variable {a d e j : Cell r w} {h : a.Next d} {k : e.Next j} {F : Mosaic D r w}
  {s l q : ℕ} {A B : Set V} {C : Set (Cell r w)}


variable {J : Type} {L : J → Set V} {U : Finset J}

def hits (L : J → Set V) (U : Finset J) (X : Finset V) :=
  U.filter fun j ↦ ¬ L j ⊆ (X : Set V)ᶜ

theorem hits_bound (L : J → Set V) (U : Finset J) (X : Finset V)
    (d : Pairwise fun i j ↦ Disjoint (L i) (L j)) : (hits L U X).card ≤ X.card := by
  have e : ∀ j ∈ hits L U X, ∃ x ∈ X, x ∈ L j := by
    intro j h
    by_contra! no
    exact (mem_filter.mp h).2 fun _ m k ↦ no _ k m
  choose a b c using e
  let A (i : ↥(hits L U X)) : ↥X := ⟨a i i.property,b i i.property⟩
  rw [← Fintype.card_coe,← Fintype.card_coe]
  apply Fintype.card_le_of_injective A
  rintro ⟨i,u⟩ ⟨j,v⟩ h
  apply Subtype.ext
  have g : a i u = a j v := congrArg Subtype.val h
  by_contra ne
  exact Set.disjoint_left.mp (d ne) (c i u) (g.symm ▸ c j v)

theorem freeIndex {L : Fin n → Set V} (d : Pairwise fun i j ↦ Disjoint (L i) (L j))
    (h : X.card < n) : ∃ j, L j ⊆ (X : Set V)ᶜ := by
  by_contra! k
  have p := hits_bound L univ X d
  have z : hits L univ X = univ := filter_true_of_mem fun i _ ↦ k i
  simp only [z,card_univ,Fintype.card_fin] at p
  omega

theorem freeIn (d : Pairwise fun i j ↦ Disjoint (L i) (L j)) (u : Fin n → J)
    (inj : Function.Injective u) (h : X.card < n) :
    ∃ j, L (u j) ⊆ (X : Set V)ᶜ :=
  freeIndex (L := L ∘ u) (fun _ _ e ↦ d (inj.ne e)) h

theorem freeParity {l u : ℕ} (F : Mosaic D r w) (b : ℕ) (hb : b ≤ 1)
    (e : l + 2 * (X.card + 1) ≤ u) (h : u ≤ r) :
    ∃ i, l ≤ i.val ∧ i.val < u ∧ i.val % 2 = b ∧ F.row i ⊆ (X : Set V)ᶜ := by
  let s := if l%2 = b then l else l+1
  have hs : l ≤ s ∧ s ≤ l+1 ∧ s%2 = b := by unfold s; split <;> omega
  let g : Fin (X.card + 1) → Fin r := fun i ↦ ⟨s+2*i.val,by omega⟩
  have v (j) : (g j).val = s+2*j.val := rfl
  obtain ⟨j,p⟩ := freeIn F.rows_disjoint g (by
    intro i j t; have := congrArg Fin.val t; rw [v,v] at this; omega) (Nat.lt_succ_self _)
  exact ⟨g j,by rw [v]; omega,by rw [v]; omega,by rw [v]; omega,p⟩

theorem freeRow {l u : ℕ} (F : Mosaic D r w) (j k : Fin w)
    (e : l + 2 * (X.card + 1) ≤ u) (h : u ≤ r) :
    ∃ i, l ≤ i.val ∧ i.val < u ∧ Mosaic.leads i j k ∧ F.row i ⊆ (X : Set V)ᶜ := by
  obtain ⟨i,a,b,c,d⟩ := freeParity F (if j ≤ k then 0 else 1) (by split <;> omega) e h
  exact ⟨i,a,b,by unfold Mosaic.leads; split at c <;> split <;> omega,d⟩

end GroupOptimization.GeneralDeltaIP.AstraWalks.Returns
