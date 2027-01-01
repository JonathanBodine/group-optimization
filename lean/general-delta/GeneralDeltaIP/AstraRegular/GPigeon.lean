import GeneralDeltaIP.AstraRegular.GLift

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Regular.Geelen

open scoped Classical

variable {Γ V E I : Type} [AddCommGroup Γ] {G : Graph Γ V E} {p : V → Γ}
  {C : I → Set V} {L : AddSubgroup Γ} {R : Set E}

abbrev Positions (n : ℕ) (σ : Γ) := Fin n × ↥(AddSubgroup.zmultiples σ)

structure Runs (G : Graph Γ V E) (p : V → Γ) (C : I → Set V) (n : ℕ) (σ : Γ) where
  cell : Positions n σ → Set V
  q : V → Γ
  first : Positions n σ → I
  last : Positions n σ → I
  sep : Pairwise fun i j ↦ Disjoint (cell i) (cell j)
  conn : ∀ i, Connected (G.net q).zeros (cell i)
  start : ∀ i, C (first i) ⊆ cell i
  finish : ∀ i, C (last i) ⊆ cell i
  left : ∀ i, ∀ u ∈ C (first i), q u = p u + i.2.val
  right : ∀ i, ∀ u ∈ C (last i), q u = p u + (i.2.val + σ)

theorem pigeon [Fintype Γ] {n : ℕ} {r : I → V} (hn : 1 ≤ n)
    (root : Rooted (G.net p) C r)
    (extra : Extra ((G.net p).map (QuotientAddGroup.mk' L)) C r (n*(Fintype.card Γ)^2)) :
    ∃ σ ∉ L, Nonempty (Runs G p C n σ) := by
  obtain ⟨F,π,snap,S,odd,sep⟩ := extra
  let K := Fin (n*(Fintype.card Γ)^2)
  have each (i : K) : ∃ a ∈ F, ∃ b ∈ F, ∃ d ∉ L, Path ((G.net p).image π) (r a) (r b) d (S i) := by
    obtain ⟨_,⟨a,ha,rfl⟩,_,⟨b,hb,rfl⟩,d,ne,path⟩ := odd i
    obtain ⟨c,hc,e⟩ := Trip.unmap path
    exact ⟨a,ha,b,hb,c,fun mem ↦ ne (e.symm.trans ((QuotientAddGroup.eq_zero_iff _).mpr mem)),hc⟩
  choose a ha b hb d hd path using each
  obtain ⟨σ,many⟩ := Fintype.exists_le_card_fiber_of_mul_le_card d
    (n := n * Fintype.card Γ) (by simp only [K,Fintype.card_fin]; exact le_of_eq (by ring))
  have room : Fintype.card (Positions n σ) ≤ Fintype.card {i : K // d i = σ} := by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_subtype (fun i ↦ d i = σ)]
    exact le_trans (Nat.mul_le_mul_left _ (Fintype.card_le_of_injective Subtype.val
      (Subtype.val_injective (p := fun x ↦ x ∈ AddSubgroup.zmultiples σ)))) many
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le room
  let j (u : Positions n σ) := (f u).val
  have inj : Function.Injective j := fun _ _ e ↦ f.injective (Subtype.ext e)
  have eq (u) : d (j u) = σ := (f u).property
  have nonzero : σ ∉ L := by
    let u : Positions n σ := (⟨0,hn⟩,0)
    exact (eq u) ▸ hd (j u)
  have trips (u : Positions n σ) :
      Path ((G.net p).image π) (r (a (j u))) (r (b (j u))) σ (S (j u)) := by
    exact (eq u) ▸ path (j u)
  let W (u) := π ⁻¹' S (j u)
  have apart : Pairwise (fun i k ↦ Disjoint (W i) (W k)) :=
    fun _ _ e ↦ (sep (inj.ne e)).preimage π
  choose g conn start finish using fun (u : Positions n σ) ↦
    Trip.lift (trips u) (snap.connected root) u.2.val
  obtain ⟨q,hq⟩ := glue apart g
  have s (u) : C (a (j u)) ⊆ W u := by
    intro x hx
    show π x ∈ S (j u)
    rw [snap.1 _ (ha _) x hx]
    exact (trips u).left
  have t (u) : C (b (j u)) ⊆ W u := by
    intro x hx
    show π x ∈ S (j u)
    rw [snap.1 _ (hb _) x hx]
    exact (trips u).right
  exact ⟨σ,nonzero,⟨⟨W,q,a ∘ j,b ∘ j,apart,fun u ↦ (conn u).agree (hq u),s,t,
    fun i x hx ↦ (hq i (s i hx)).trans (start i x (snap.1 _ (ha _) x hx)),
    fun i x hx ↦ (hq i (t i hx)).trans (finish i x (snap.1 _ (hb _) x hx))⟩⟩⟩

end GroupOptimization.GeneralDeltaIP.Astra.Regular.Geelen
