import GroupOptimization.DeltaModularIP.LabelsOfWordsAfterBoundedDeletion.Definitions
import GroupOptimization.DeltaModularIP.Shared.Flow.ForcedBoard

noncomputable section

namespace GroupOptimization.DeltaModularIP.Words

open SignedGraph
open scoped Classical

variable {V E U G : Type} {H : SignedGraph V E} {a b n k : ℕ}

variable {Ψ : Subgraph H}

variable {q d b₀ r₀ : ℕ} {η : ℝ}

/-! ## Statements -/

section

variable [Fintype V] [Fintype E] [AddCommGroup G] [Fintype G]

variable {A : Finset V} {Ω : Finset V → Set (State V)} {M : Path (cover H)}

open private LinkedFence.join LinkedFence.join_start LinkedFence.join_finish from GroupOptimization.EP.WellLinkedFence
open Shared

section

open FenceClosure FenceTraversals DirectedPaths
open private FenceTraversals.Reach FenceTraversals.MarkedRoute FenceTraversals.Stops
  FenceTraversals.reachable_path FenceTraversals.route_on_path FenceTraversals.path_within
  FenceTraversals.path_of_within FenceTraversals.traceGraph FenceTraversals.contacts
  FenceTraversals.Contacts FenceTraversals.unique_row FenceTraversals.sortFn
  FenceTraversals.trace_reach FenceTraversals.path_reach FenceTraversals.restrictL
  FenceTraversals.Record FenceTraversals.side FenceTraversals.hulls
  FenceTraversals.castLink FenceTraversals.Meets FenceTraversals.Ordered
  FenceTraversals.ordered_pos FenceTraversals.realize_record FenceTraversals.stair
  FenceTraversals.liftFence FenceTraversals.arcs_le FenceTraversals.fence_incident
  FenceTraversals.arc_members from GroupOptimization.Digraph.OrderedTraversalFence

/- H.3 with explicit sizes. For the paths out of a common root and the
paths back to it, a vertex with many successors gives a fan. In the
bounded-degree case one can thin to an independent set twice. This keeps
enough paths for the contact records with the stated values of k and w. -/

private lemma fenceFromOrderedTraversalsExplicit_aux_thin (m l : ℕ) (n : ℕ)
    (hn : l*(2*m+1) ≤ n) (R : Fin n → Fin n → Prop) :
    (∃ z, ∃ e : Fin m ↪ Fin n, ∀ i, e i ≠ z ∧ R z (e i)) ∨
    (∃ e : Fin l ↪ Fin n, ∀ i j, i ≠ j → ¬ R (e i) (e j)) := by
  let F := fun z ↦ Finset.univ.filter fun i ↦ i ≠ z ∧ R z i
  by_cases h : ∀ z, (F z).card ≤ m
  · right
    obtain ⟨S,_,hs,good⟩ := Flow.IndependentSet.select h l Finset.univ (by simpa using hn)
    let e := (S.equivFinOfCardEq hs).symm
    refine ⟨e.toEmbedding.trans (Function.Embedding.subtype _),fun i j ne hr ↦ ?_⟩
    have d : (e i).val ≠ (e j).val := fun h ↦ ne (e.injective (Subtype.ext h))
    exact good _ (e i).property _ (e j).property d (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,d.symm,hr⟩)
  · push Not at h
    obtain ⟨z,hz⟩ := h
    obtain ⟨e,he⟩ := Function.Embedding.exists_of_card_le_finset
      (α := Fin m) (s := F z) (by simpa using hz.le)
    exact Or.inl ⟨z,e,fun i ↦ (Finset.mem_filter.mp (he (Set.mem_range_self i))).2⟩

private lemma fenceFromOrderedTraversalsExplicit_aux_size (s : ℕ) (hs : 2 ≤ s) :
    let t := FenceTraversals.side s
    let n := t*(t*(2*t+1)*(2*t+1)+1)+1
    n ≤ fenceK s ∧ Fintype.card (FenceTraversals.Record n) * ((t*(t+1))*(2*n+1)) ≤ fenceW s := by
  intro t n
  have et : (s+1)^2 = t := pow_two _
  have ht : 2 ≤ t := by unfold t FenceTraversals.side; nlinarith
  let J := t*(2*t+1)
  have col : n+2 ≤ fenceK s := by
    have h1 : 2*t+1 ≤ J := Nat.le_mul_of_pos_left _ (by omega)
    have h2 : J*(2*t+1)+3 ≤ (J+1)^2 := by nlinarith
    have h3 := Nat.pow_le_pow_right (show 0 < J+1 by omega) ht
    have h4 := Nat.mul_le_mul_left t (h2.trans h3)
    unfold fenceK
    dsimp only
    rw [et]
    change t*(J*(2*t+1)+1)+1+2 ≤ 1+t*(J+1)^t
    nlinarith
  refine ⟨by omega,?_⟩
  have bound : n*n + (2*n+1) ≤ fenceK s * (fenceK s - 1) := by
    have h := Nat.mul_le_mul col (show n+1 ≤ fenceK s - 1 by omega)
    nlinarith
  have p : t*(t+1) ≤ t*t^2 := Nat.mul_le_mul_left _ (by nlinarith)
  have a : 2*n+1 ≤ 2^(2*n+1) := (Nat.lt_two_pow_self).le
  simp only [FenceTraversals.Record,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,← pow_mul]
  change 2^(n*n) * (t*(t+1)*(2*n+1)) ≤ (s+1)^2*((s+1)^2)^2*2^(fenceK s*(fenceK s-1))
  rw [et,mul_left_comm,← mul_assoc (t*(t+1))]
  have b : 2^(n*n)*(2*n+1) ≤ 2^(fenceK s*(fenceK s-1)) :=
    (Nat.mul_le_mul_left _ a).trans (by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) bound)
  rw [mul_assoc]
  exact Nat.mul_le_mul p b

private theorem fenceFromOrderedTraversalsExplicit_aux_fan (m : ℕ) : ∃ N, N = m*(2*m+1)*(2*m+1) ∧ ∀ {n h : ℕ} (G : Digraph (Fin n)),
    N ≤ h → ∀ (root : Fin n) (v : Fin h ↪ Fin n),
      (∀ i, FenceTraversals.Reach G root (v i) ∧ FenceTraversals.Reach G (v i) root) → FenceTraversals.MarkedRoute G m := by
  classical
  let B := m*(2*m+1)
  have hB := fenceFromOrderedTraversalsExplicit_aux_thin m m
  let N := B*(2*m+1)
  have hN := fenceFromOrderedTraversalsExplicit_aux_thin m B
  refine ⟨N, rfl, ?_⟩
  intro n h G hsize root v hreach
  choose out os oe using fun i => FenceTraversals.reachable_path (hreach i).1
  choose back bs be using fun i => FenceTraversals.reachable_path (hreach i).2
  rcases hN h hsize (fun i j => v j ∈ (out i).verts) with ⟨z,f,hf⟩ | ⟨b,hfree⟩
  · exact FenceTraversals.route_on_path (out z) (f.trans v) (fun i => (hf i).2)
  rcases hB B le_rfl (fun i j => v (b j) ∈ (back (b i)).verts) with ⟨z,f,hf⟩ | ⟨c,hfree'⟩
  · exact FenceTraversals.route_on_path (back (b z)) ((f.trans b).trans v) (fun i => (hf i).2)
  let s := (c.trans b).trans v
  refine ⟨s,?_⟩
  intro i j _
  let F (x : Fin n) := ∀ k, s k = x → k = i ∨ k = j
  have backOk (x) (hx : x ∈ (back (b (c i))).verts) : F x := by
    intro k hk
    by_contra! hn
    exact hfree' i k hn.1.symm (hk ▸ hx)
  have outOk (x) (hx : x ∈ (out (b (c j))).verts) : F x := by
    intro k hk
    by_contra! hn
    exact hfree (c j) (c k) (c.injective.ne hn.2.symm) (hk ▸ hx)
  have h₁ := FenceTraversals.path_within _ F backOk
  have h₂ := FenceTraversals.path_within _ F outOk
  rw [bs,be] at h₁
  rw [os,oe] at h₂
  obtain ⟨W,hs,ht,hw⟩ := FenceTraversals.path_of_within (h₁.trans h₂) (show F (s i) from fun k hk => Or.inl (s.injective hk))
  exact ⟨W,hs,ht,fun k hk => hw _ hk k rfl⟩

private theorem fenceFromOrderedTraversalsExplicit_aux_rows.{v} (m : ℕ) : ∃ n, n = m*(m*(2*m+1)*(2*m+1)+1)+1 ∧ 0 < n ∧ ∀ (α : Type v) (D : Digraph α)
    (A : DirectedPaths.Linkage D n) (Q : DirPath D),
    (∀ i, ∃ x ∈ (A.paths i).verts, x ∈ Q.verts) → FenceTraversals.MarkedRoute (FenceTraversals.traceGraph A Q) m := by
  classical
  obtain ⟨B,hBeq,hB⟩ := fenceFromOrderedTraversalsExplicit_aux_fan m
  let n := m*(B+1)+1
  refine ⟨n,by rw [← hBeq],Nat.zero_lt_succ _,?_⟩
  intro α D A Q meet
  let T := FenceTraversals.contacts A Q meet
  let lo (i : Fin n) : ℤ := (FenceTraversals.Contacts.first T i).val
  let hi (i : Fin n) : ℤ := (FenceTraversals.Contacts.last T i).val
  let tm (i : Fin n) := (FenceTraversals.Contacts.first T i).val
  have inj : Function.Injective tm := by
    intro i j he
    have hh : FenceTraversals.Contacts.first T i = FenceTraversals.Contacts.first T j := Fin.ext he
    exact FenceTraversals.unique_row A (FenceTraversals.Contacts.atFirst T i) (hh ▸ FenceTraversals.Contacts.atFirst T j)
  have hle i : lo i ≤ hi i := Int.ofNat_le.mpr (FenceTraversals.Contacts.bounds T i _ (FenceTraversals.Contacts.atLast T i)).1
  obtain ⟨S,hcard,hdis⟩ | ⟨x,hx⟩ :=
    DirectedPaths.main.{0}.2.2.2 n m (B+1) lo hi hle (Nat.lt_succ_self _)
  · let b := S.orderEmbOfCardLe hcard.le
    obtain ⟨e,horder⟩ := FenceTraversals.sortFn (fun i => tm (b i)) (inj.comp b.injective)
    let s := e.toEmbedding.trans b.toEmbedding
    have mono : StrictMono (fun i => tm (s i)) := horder
    have sep {i j : Fin m} (h : i < j) : FenceTraversals.Contacts.last T (s i) < FenceTraversals.Contacts.first T (s j) := by
      by_contra! bad
      have hd := hdis _ (S.orderEmbOfCardLe_mem _ _) _ (S.orderEmbOfCardLe_mem _ _) (s.injective.ne h.ne)
      exact Set.disjoint_left.mp hd ⟨Int.ofNat_le.mpr (mono h).le, Int.ofNat_le.mpr bad⟩ ⟨le_rfl,hle _⟩
    refine ⟨s,?_⟩
    intro i j hij
    let F (v : Fin n) := ∀ k, s k = v → k = i ∨ k = j
    have ltij : i < j := by omega
    obtain ⟨P,h₁,h₂,hw⟩ := FenceTraversals.trace_reach A Q (FenceTraversals.Contacts.atLast T (s i)) (FenceTraversals.Contacts.atFirst T (s j)) (sep ltij).le F (by
      intro a h₁ h₂ r hr k hk
      subst r
      have hb := FenceTraversals.Contacts.bounds T (s k) a hr
      by_contra! hn
      rcases show k < i ∨ j < k by omega with h | h
      · exact (sep h).not_ge ((FenceTraversals.Contacts.bounds T _ _ (FenceTraversals.Contacts.atLast T _)).1.trans (h₁.trans hb.2))
      · exact (sep h).not_ge (hb.1.trans (h₂.trans (FenceTraversals.Contacts.bounds T _ _ (FenceTraversals.Contacts.atLast T _)).1)))
    exact ⟨P,h₁,h₂,fun k hk => hw _ hk k rfl⟩
  · let S := Finset.univ.filter (fun i : Fin n => lo i ≤ x ∧ x ≤ hi i)
    have hc : B + 1 < S.card := hx
    obtain ⟨r,hr⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
    let e := S.orderEmbOfCardLe (show B ≤ S.card by omega)
    have mem i : e i ∈ S := S.orderEmbOfCardLe_mem _ _
    have reach {i j} (hi' : i ∈ S) (hj' : j ∈ S) : FenceTraversals.Reach (FenceTraversals.traceGraph A Q) i j := by
      have order : FenceTraversals.Contacts.first T i ≤ FenceTraversals.Contacts.last T j := Int.ofNat_le.mp ((Finset.mem_filter.mp hi').2.1.trans
        (Finset.mem_filter.mp hj').2.2 : lo i ≤ hi j)
      obtain ⟨P,hs,ht,_⟩ := FenceTraversals.trace_reach A Q (FenceTraversals.Contacts.atFirst T i) (FenceTraversals.Contacts.atLast T j) order (fun _ => True) (by simp)
      exact hs ▸ ht ▸ FenceTraversals.path_reach P
    exact hB _ le_rfl r e.toEmbedding (fun i => ⟨reach hr (mem i), reach (mem i) hr⟩)

open FenceClosure FenceTraversals in
/-- Lemma H.3. The union of w_s ordered traversals and the contact hulls of k_s longitudinal paths
contains an (s,s)-fence. Each column runs from a hull's start to a possibly different hull's end. -/
theorem fenceFromOrderedTraversalsExplicit.{u} (s : ℕ) (hs : 2 ≤ s) :
    ∀ (V : Type u) [Fintype V] [DecidableEq V] (Γ : Digraph V)
      («Π» : DirectedPaths.Linkage Γ (fenceK s)) (C : DirectedPaths.Linkage Γ (fenceW s)),
      OrderedTraversals «Π» C →
      ∃ «Π₀» : DirectedPaths.Linkage Γ (fenceK s), IsContactHullFamily «Π» C «Π₀» ∧
        ∃ F : AlternatingFence Γ (2 * s) s,
          F.arcGraph ≤ «Π₀».arcGraph ⊔ C.arcGraph ∧
          (∀ x, F.UsesVertex x → «Π₀».UsesVertex x ∨ C.UsesVertex x) ∧
          F.cols.starts ⊆ «Π₀».starts ∧ F.cols.ends ⊆ «Π₀».ends := by
  intro V _ _ D L C sel
  let t := FenceTraversals.side s
  have ht : 0 < t := Nat.mul_pos (Nat.zero_lt_succ s) (Nat.zero_lt_succ s)
  obtain ⟨n,hn,_,trace⟩ := fenceFromOrderedTraversalsExplicit_aux_rows.{u} t
  obtain ⟨le,cap⟩ := fenceFromOrderedTraversalsExplicit_aux_size s hs
  rw [← hn] at le cap
  let e := Fin.castLEEmb le
  have pos : 0 < fenceW s := by unfold fenceW; dsimp only; positivity
  obtain ⟨H,hull,ord⟩ := FenceTraversals.hulls pos sel
  let G := H.arcGraph ⊔ C.arcGraph
  let P := FenceTraversals.restrictL (FenceTraversals.castLink H (G := G) le_sup_left) e
  let Q := FenceTraversals.castLink C (G := G) le_sup_right
  have meet : FenceTraversals.Meets P Q := fun i j ↦ ord.1 (e i) j
  have ho : FenceTraversals.Ordered P Q := fun j i k hik _ hx hxc _ hy hyc ↦
    FenceTraversals.ordered_pos (ord.2 (e j) i k hik) hx hy hxc hyc
  obtain ⟨A,pick,whole⟩ := FenceTraversals.realize_record ht P Q ho meet cap (fun j ↦
    trace V G P (Q.paths j) (fun i ↦ meet i j))
  obtain ⟨E,bottom,top,ends⟩ := FenceTraversals.stair A hs
  let F := FenceTraversals.liftFence E (sup_le (FenceTraversals.arcs_le H) (FenceTraversals.arcs_le C))
  refine ⟨H,hull,F,sup_le (FenceTraversals.arcs_le E.rows) (FenceTraversals.arcs_le E.cols),?_,?_,?_⟩
  · intro x hx
    rcases FenceTraversals.fence_incident E hs hx with ⟨y,edge⟩ | ⟨y,edge⟩
    · exact edge.elim (fun h => Or.inl (FenceTraversals.arc_members H h).1) (fun h => Or.inr (FenceTraversals.arc_members C h).1)
    · exact edge.elim (fun h => Or.inl (FenceTraversals.arc_members H h).2) (fun h => Or.inr (FenceTraversals.arc_members C h).2)
  · rintro x hx
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_image.mpr ⟨e (pick (top j)),Finset.mem_univ _,
      ((ends j).2.trans (congrArg DirPath.start (whole _))).symm⟩
  · rintro x hx
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_image.mpr ⟨e (pick (bottom j)),Finset.mem_univ _,
      ((ends j).1.trans (congrArg DirPath.finish (whole _))).symm⟩

end
end
end GroupOptimization.DeltaModularIP.Words
end
