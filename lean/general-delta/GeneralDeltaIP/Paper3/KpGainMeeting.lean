import GeneralDeltaIP.Paper3.KpGainForce

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S3.Kp.Gain

open Binary Relations Clique Signed Function
open scoped Classical

variable {M C I J : Type} {k n m : ℕ} {T : C → Set M} {L : Fin n → Set (M ⊕ C)}
  {h : C → M → Word k} {p : M ⊕ C → Word k} {Γ : Space (Fin k)}
  {D : I → Set (M ⊕ C)} {r : I → M ⊕ C} {good : C → (M → Word k) → Prop}


variable [Fintype M] [Fintype C] [Fintype I]

theorem meeting {X B : Set (M ⊕ C)} (full : Full (stars T) L) (rich : Rich T L Γ h p D)
    (root : Rooted (net T h p 0) D r)
    (closed : Closed (stars T) Xᶜ B) (roots : ∀ i, r i ∉ X → r i ∈ B)
    (size : X.ncard + 2 ≤ Fintype.card I) :
    n ≤ X.ncard + 2 + {i | (L i ∩ B).Nonempty}.ncard := by
  obtain ⟨j,l,ne,jx,lx⟩ := two_free D rich.apart X size
  have sub (i) (dis : Disjoint (D i) X) : D i ⊆ Xᶜ := fun _ hx ↦ Set.disjoint_left.mp dis hx
  have hit (i) (dis : Disjoint (D i) X) : (D i ∩ B).Nonempty :=
    ⟨_,root.root i,roots i (sub i dis (root.root _))⟩
  have conn (i) := forget ((root.sub (G := net T h p 0) star_sub).tree i)
  obtain ⟨a,ha⟩ := rich.anchor j
  obtain ⟨b,hb⟩ := rich.anchor l
  have contain : {i | Disjoint (L i) X} ⊆ insert a (insert b {i | (L i ∩ B).Nonempty}) := by
    intro i safe
    by_cases ia : i = a
    · exact .inl ia
    by_cases ib : i = b
    · exact .inr (.inl ib)
    obtain ⟨α,u,hu,v,hv,e⟩ := full.2.2.2 _ _ (Ne.symm ia)
    obtain ⟨β,s,hs,t,ht,f⟩ := full.2.2.2 _ _ ib
    exact .inr (.inr (bridge closed (conn j) (conn l) (rich.apart ne) (sub _ jx) (sub _ lx)
      (hit _ jx) (hit _ lx) (full.2.2.1 i) (fun _ hx ↦ Set.disjoint_left.mp safe hx)
      ⟨α,u,ha hu,v,hv,e⟩ ⟨β,s,hs,t,hb ht,f⟩))
  have many := untouch L full.2.1 X
  rw [Fintype.card_fin] at many
  have le := Set.ncard_le_ncard contain
  have le₁ := Set.ncard_insert_le a (insert b {i | (L i ∩ B).Nonempty})
  have le₂ := Set.ncard_insert_le b {i | (L i ∩ B).Nonempty}
  omega

variable {proj : Space (Fin k) → Word k →ₗ[ZMod 2] Word k}
  {offers : Space (Fin k) → Fin k → C → M → ZMod 2 → Prop}

def Region (T : C → Set M) (L : Fin n → Set (M ⊕ C))
    (offers : Space (Fin k) → Fin k → C → M → ZMod 2 → Prop)
    (d z : ℕ) :=
  ∃ Γ : Space (Fin k), Module.finrank (ZMod 2) Γ ≤ d ∧
    ∃ X : Set (M ⊕ C), X.ncard ≤ z ∧ ∃ B ⊆ Xᶜ, Closed (stars T) Xᶜ B ∧
      (∀ β, ∃ p, Balanced (arms T (offers Γ β)) B p) ∧
      n ≤ X.ncard + 2 + {i | (L i ∩ B).Nonempty}.ncard

theorem common {d : ℕ} (rank : Module.finrank (ZMod 2) Γ ≤ d)
    (supply : Supply T good proj offers) (full : Full (stars T) L)
    (rich : Rich T L Γ h p D) (root : Rooted (net T h p 0) D r)
    (valid : Valid good h) (pos : 0 < m) (many : slots (needed k m) ≤ Fintype.card I)
    (enough : k * (8*needed k m) + 2 ≤ Fintype.card I) (stop : ¬ Grow T good L Γ m) :
    Region T L offers d (k * (8*needed k m)) := by
  have one (β : Fin k) : Parallel (stars T) (arms T (offers Γ β)) ∧
      Hit (arms T (offers Γ β)) r (8*needed k m) := by
    let φ : Coord k := (LinearMap.proj β).comp (proj Γ)
    have kill (g) (hg : g ∈ Γ) : φ g = 0 := by
      have eq := LinearMap.mem_ker.mp (show g ∈ LinearMap.ker (proj Γ) by
        rw [supply.kernel]; exact hg)
      exact congrFun eq β
    obtain ⟨z,hz⟩ := supply.down Γ β h valid
    exact ⟨parallel_arms hz,
      (alt rich root valid kill pos hz (supply.up Γ β) many).resolve_left stop⟩
  choose X size B inside q clos bal roots using fun β ↦ (one β).2
  let Y := ⋃ β, X β
  let J := ⋂ β, B β
  have cost : Y.ncard ≤ k * (8*needed k m) := by
    simpa using union_cost X (8*needed k m) fun β ↦ (size β).le
  have sub (β) : J ⊆ B β := Set.iInter_subset B β
  have outside : J ⊆ Yᶜ := by
    intro v hv hit
    obtain ⟨β,t⟩ := Set.mem_iUnion.mp hit
    exact inside β (sub β hv) t
  have closed : Closed (stars T) Yᶜ J := by
    intro x hx y hy b S path avoid
    apply Set.subset_iInter
    intro β
    exact parallelClosure _ _ (one β).1.symm _ _ (clos β) x (sub β hx) y (sub β hy) _ _ path
      (fun _ mem u ↦ avoid mem (Set.mem_iUnion.mpr ⟨β,u⟩))
  refine ⟨Γ,rank,Y,cost,J,outside,closed,fun β ↦ ⟨_,fun _ u _ v ↦
    bal β _ (sub β u) _ (sub β v)⟩,meeting full rich root closed ?_ (by omega)⟩
  exact fun i hi ↦ Set.mem_iInter.mpr fun β ↦ roots β i (fun h ↦ hi (Set.mem_iUnion.mpr ⟨β,h⟩))

end GroupOptimization.GeneralDeltaIP.Paper.S3.Kp.Gain
