import GeneralDeltaIP.Paper3.KpGainLift

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S3.Kp.Gain

open Binary Relations Clique Signed Function
open scoped Classical

variable {M C I J : Type} {k n m : ℕ} {T : C → Set M} {L : Fin n → Set (M ⊕ C)}
  {h : C → M → Word k} {p : M ⊕ C → Word k} {Γ : Space (Fin k)}
  {D : I → Set (M ⊕ C)} {r : I → M ⊕ C} {good : C → (M → Word k) → Prop}


variable {φ : Coord k}

def Grow (T : C → Set M) (good : C → (M → Word k) → Prop) (L : Fin n → Set (M ⊕ C))
    (Γ : Space (Fin k)) (m : ℕ) : Prop :=
  ∃ Δ : Space (Fin k), Γ < Δ ∧ ∃ h p, ∃ D : Fin m → Set (M ⊕ C),
    Valid good h ∧ Rich T L Δ h p D

theorem glue {V W : Type} {S : I → Set V} (apart : Pairwise fun i j ↦ Disjoint (S i) (S j))
    (f : I → V → W) (g : V → W) :
    ∃ q, (∀ i, Set.EqOn q (f i) (S i)) ∧ ∀ x, (∀ i, x ∉ S i) → q x = g x := by
  have aux (x : V) : ∃ w, (∀ i, x ∈ S i → w = f i x) ∧ ((∀ i, x ∉ S i) → w = g x) := by
    by_cases h : ∃ i, x ∈ S i
    · obtain ⟨i,hi⟩ := h
      refine ⟨f i x,?_,fun off ↦ (off i hi).elim⟩
      intro j hj
      rw [show i = j by by_contra ne; exact Set.disjoint_left.mp (apart ne) hi hj]
    exact ⟨g x,fun i hi ↦ (h ⟨i,hi⟩).elim,fun _ ↦ rfl⟩
  choose q a b using aux
  exact ⟨q,fun i x hx ↦ a x i hx,b⟩

def count (k m : ℕ) := Fintype.card (Word k) * m

open Finset in
theorem mono_word (f : Fin (count k m) → Word k) :
    ∃ γ, ∃ e : Fin m ↪ Fin (count k m), ∀ i, f (e i) = γ := by
  have size : (univ : Finset (Word k)).card * m ≤ (univ : Finset (Fin (count k m))).card := by
    rw [card_univ,card_univ,Fintype.card_fin]
    exact le_rfl
  obtain ⟨γ,_,large⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to
    (f := f) (fun _ _ ↦ mem_univ _) univ_nonempty size
  obtain ⟨S,sub,num⟩ := exists_subset_card_eq large
  exact ⟨γ,(S.orderEmbOfFin num).toEmbedding,fun i ↦
    (mem_filter.mp (sub (S.orderEmbOfFin_mem num i))).2⟩

theorem gain_choice {γ δ : Word k} (mem : δ ∈ Γ ⊔ Submodule.span (ZMod 2) {γ}) :
    ∃ g ∈ Γ, δ = g ∨ δ = g + γ := by
  obtain ⟨g,hg,w,hw,rfl⟩ := Submodule.mem_sup.mp mem
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hw
  refine ⟨g,hg,?_⟩
  rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) c with rfl|rfl <;> simp

theorem grow (valid : Valid good h) (rich : Rich T L Γ h p D)
    (kill : ∀ g ∈ Γ, φ g = 0) (pos : 0 < m)
    (pack : Packed (net T h p 0) (scalar T h p φ) D r (count k m)) :
    Grow T good L Γ m := by
  obtain ⟨F,π,snap,conn,S,odd,apart⟩ := pack
  have paths (i) : ∃ a ∈ F, ∃ b ∈ F, Signed.Path ((scalar T h p φ).image π)
      (r a) (r b) 1 (S i) := by
    obtain ⟨_,⟨a,ha,rfl⟩,_,⟨b,hb,rfl⟩,path⟩ := odd i
    exact ⟨a,ha,b,hb,path⟩
  choose a ha b hb path using paths
  have one (i) := lift conn (path i) 0
  choose f start finish clean using fun i ↦ (one i).2.2
  obtain ⟨q,agree,_⟩ := glue apart f 0
  obtain ⟨γ,e,same⟩ := mono_word (fun i ↦ f i (r (b i)))
  have nonzero : γ ∉ Γ := by
    let i : Fin m := ⟨0,pos⟩
    have eq := finish (e i)
    rw [same i,map_zero,zero_add] at eq
    exact fun h ↦ one_ne_zero (eq.symm.trans (kill _ h))
  let B := fun i ↦ π ⁻¹' S (e i)
  have subset (i : Fin m) (t : I) (ht : t ∈ F) (mem : r t ∈ S (e i)) : D t ⊆ B i :=
    fun x hx ↦ show π x ∈ S (e i) by rw [snap.1 t ht x hx]; exact mem
  have left (i) := subset i _ (ha (e i)) (one (e i)).1
  have right (i) := subset i _ (hb (e i)) (one (e i)).2.1
  have dis : Pairwise fun i j ↦ Disjoint (B i) (B j) :=
    fun _ _ ne ↦ (apart (e.injective.ne ne)).preimage π
  have all (i j) (ne : i ≠ j) (δ) (mem : δ ∈ Γ ⊔ Submodule.span (ZMod 2) {γ}) :
      Joins (net T h (p + q ∘ π) δ) (B i) (B j) 0 := by
    have cross (t) (ht : t ∈ F) (inc : D t ⊆ B i) (g) (hg : g ∈ Γ)
        (eq : δ = g + q (r t)) : Joins (net T h (p + q ∘ π) δ) (B i) (B j) 0 := by
      have diff : t ≠ a (e j) := by
        rintro rfl
        obtain ⟨x,hx⟩ := rich.active (a (e j))
        exact Set.disjoint_left.mp (dis ne) (inc hx) (left j hx)
      obtain ⟨x,hx,y,hy,edge⟩ := rich.all _ _ diff _ hg
      have mve := moved edge (q ∘ π)
      rw [comp_apply,comp_apply,snap.1 t ht _ hx,snap.1 _ (ha (e j)) _ hy,
        agree _ (one (e j)).1,start,add_zero,← eq] at mve
      exact ⟨x,inc hx,y,left j hy,mve⟩
    obtain ⟨g,hg,hδ|hδ⟩ := gain_choice mem
    · apply cross _ (ha (e i)) (left i) g hg
      rw [agree _ (one (e i)).1,start,add_zero,hδ]
    apply cross _ (hb (e i)) (right i) g hg
    rw [agree _ (one (e i)).2.1,same,hδ]
  refine ⟨_,lt_of_le_not_ge le_sup_left (fun sub ↦ nonzero
    (sub (Submodule.mem_sup_right (Submodule.mem_span_singleton_self γ)))),h,_,B,valid,
    ⟨?_,dis,fun i ↦ clean (e i) q (agree _),fun _ _ ne ↦ all _ _ ne _ (Submodule.zero_mem _)⟩,
    ?_,all⟩
  · exact fun i ↦ (rich.active _).mono (left i)
  intro i
  obtain ⟨j,hj⟩ := rich.anchor (a (e i))
  exact ⟨j,hj.trans (left i)⟩

end GroupOptimization.GeneralDeltaIP.Paper.S3.Kp.Gain
