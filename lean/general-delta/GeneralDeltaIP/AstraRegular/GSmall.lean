import GeneralDeltaIP.AstraRegular.GMajority

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Regular.Geelen

open scoped Classical

variable {Γ V E I : Type} [AddCommGroup Γ] {G : Graph Γ V E} {p : V → Γ}
  {C : I → Set V} {L : AddSubgroup Γ} {R : Set E}

/-- Deletion case of the group-labelled clique theorem. We pair the
original branches before applying packing. The count retaining overlap half
the labelled edges uses the original, unpaired branches. -/
theorem small [Fintype V] [Fintype E] [Finite Γ] {k : ℕ}
    {T : Fin (16*k) × Bool → Set V} {r : Fin (16*k) → V}
    (br : Branches (G.net p).zeros T) (links : Links G p T R L)
    (size : R.ncard = 32*k * (32*k-1) * Nat.card L)
    (root : Rooted (G.net p) (fun i ↦ T (i,false) ∪ T (i,true)) r)
    {X W : Set V} (few : X.ncard < 8*k)
    (clos : Closed ((G.net p).map (QuotientAddGroup.mk' L)) Xᶜ W)
    {q : V → Γ ⧸ L}
    (bal : Balanced ((G.net p).map (QuotientAddGroup.mk' L)) W q)
    (live : ∀ i, r i ∉ X → r i ∈ W) :
    ∃ B, Majority G Xᶜ B R ∧ (∀ C, Majority G Xᶜ C R → C = B) ∧ BalancedOn G L B := by
  obtain ⟨B,maj,inside⟩ := links.majority br (by simp; omega) few size
  let J := Alive (fun i ↦ T (i,false) ∪ T (i,true)) X
  have le := alive_size root.apart X
  rw [Fintype.card_fin] at le
  have many : Fintype.card (Fin 3) ≤ Fintype.card J := by
    change 16*k ≤ Nat.card J + X.ncard at le
    rw [Fintype.card_fin,Fintype.card_eq_nat_card]
    omega
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le many
  let a (i : Fin 3) := (f i).val
  have inj : Function.Injective a := fun _ _ e ↦ f.injective (Subtype.ext e)
  have ok (i) : Disjoint (T (a i,false) ∪ T (a i,true)) X := (f i).property
  have active (i) : r (a i) ∈ W :=
    live _ (Set.disjoint_left.mp (ok i) (root.root _))
  have atRoot (i j l : Fin 3) (ij : i ≠ j) (il : i ≠ l) (jl : j ≠ l) : r (a i) ∈ B :=
    rootInside root maj.1 inside (inj.ne ij) (inj.ne il) (inj.ne jl) (ok i) (ok j) (ok l)
  have overlap : (B ∩ W).Nontrivial :=
    ⟨_,⟨atRoot 0 1 2 (by decide) (by decide) (by decide),active 0⟩,
      _,⟨atRoot 1 0 2 (by decide) (by decide) (by decide),active 1⟩,
      root.inj.ne (inj.ne (by decide))⟩
  have sub := (maj.1.2.1.solid maj.1.1).inside clos.original overlap
  obtain ⟨t,h⟩ := bal.original
  exact ⟨B,maj,fun _ m ↦ m.unique maj,t,fun e u v ↦ h e (sub u) (sub v)⟩

end GroupOptimization.GeneralDeltaIP.Astra.Regular.Geelen
