import GeneralDeltaIP.Paper3.KpExtractPin

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S3.Kp.Extract

open Binary Relations Clique Signed Function Block Matrix Kp.Gain
open scoped Classical


/-- Extract all gains on a physical clique. Splitting the original branches
into k+1 groups pays for the rank loss between U and V. The dual description
and the independence of simultaneous local pins work before or after folding. -/
theorem extract {E M : Type} [Fintype E] [Fintype M] {k n : ℕ}
    {U V R A : Space E} {tag : E → E} {f : Bits E →ₗ[ZMod 2] Bits M}
    {g : Bits E →ₗ[ZMod 2] Bits (Fin k)} {T : E → Set M}
    {good : E → (M → Bits (Fin k)) → Prop} {Γ : Space (Fin k)}
    (hn : 5 ≤ n) (small : ∀ i, (T i).ncard ≤ 3)
    (dv : dual V = A ⊓ LinearMap.ker f ⊓ LinearMap.ker g)
    (dr : dual R = A ⊓ LinearMap.ker f) (join : U ⊔ R = V) (near : distance U V ≤ k)
    (release : Releases A tag f g T good) (sat : Kp.Gain.Saturated T good Γ ((k+1)*n)) :
    ∃ P : Set E, GraphList (center U P) (fun z : Edge n × ↥Γ ↦ z.1.val.1)
      (fun z ↦ z.1.val.2) (fun z ↦ z.2.val) := by
  obtain ⟨h,p,D,valid,active,apart,conn,all⟩ := sat
  have data : Branches T Γ h p D := ⟨active,apart,conn,all⟩
  obtain ⟨r,root,attached⟩ := data.root (by rw [Fintype.card_fin,Nat.succ_mul]; omega) small
  obtain ⟨J,slot,ins,indep⟩ := release r h root valid
  obtain ⟨e⟩ : Nonempty ((Fin (k+1) × Fin n) ↪ Fin ((k+1)*n)) :=
    Embedding.nonempty_of_card_le (by simp)
  let W := fun i ↦ ⋃ j, D (e (i,j))
  have dis : Pairwise fun i j ↦ Disjoint (W i) (W j) := by
    intro i j ne
    apply Set.disjoint_left.mpr
    intro x hx hy
    obtain ⟨a,ha⟩ := Set.mem_iUnion.mp hx
    obtain ⟨b,hb⟩ := Set.mem_iUnion.mp hy
    exact Set.disjoint_left.mp (apart (show e (i,a) ≠ e (j,b) by simp [ne])) ha hb
  obtain ⟨i,free⟩ := select dr join near ins indep W dis
  have uv : U ≤ V := join ▸ le_sup_left
  have graph := local_list dv uv ins indep free
  let a : Fin n ↪ Fin ((k+1)*n) := ⟨fun j ↦ e (i,j),fun _ _ eq ↦ (Prod.mk.inj (e.injective eq)).2⟩
  have at' : Attached T h p (D ∘ a) r := fun _ _ hx ↦ attached _ _ hx
  have sub : ∀ j, (D ∘ a) j ⊆ W i := fun j _ hx ↦ Set.mem_iUnion.mpr ⟨j,hx⟩
  obtain ⟨Q,model⟩ := contract (data.reindex a) at' sub (graph.shift (p ∘ Sum.inl))
  exact ⟨pins tag J (W i) ∪ Q,by rw [combine_center]; exact model⟩

end GroupOptimization.GeneralDeltaIP.Paper.S3.Kp.Extract
