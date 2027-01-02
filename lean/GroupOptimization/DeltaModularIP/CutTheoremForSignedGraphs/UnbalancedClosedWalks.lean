import GroupOptimization.DeltaModularIP.CutTheoremForSignedGraphs.UnbalancedClosedWalksHelpers

noncomputable section

namespace GroupOptimization.DeltaModularIP.Cut

open Matrix Module
open scoped Classical

variable {V E R G I J K : Type}

/-! ## Statements -/

open PortGraph

section

open GainGraphs
open private GainGraphs.duplicate_tails from GroupOptimization.EP.GainGraph

private theorem unbalancedClosedWalks_aux_list (n : ℕ) (v : Fin (n + 1) → V)
    (e : Fin n → E) :
    Follows (unbalancedClosedWalks_aux_graph V E) (v 0)
      (List.ofFn fun i : Fin n ↦ (e i,v i.castSucc,v i.succ)) (v (Fin.last n)) := by
  induction n with
  | zero => simp [Follows,Fin.last]
  | succ n ih =>
    rw [List.ofFn_succ]
    exact ⟨rfl,ih (fun i ↦ v i.succ) (fun i ↦ e i.succ)⟩

private theorem unbalancedClosedWalks_aux_const {α : Type} {r : α → α → Prop}
    (c : α → ℤˣ) {L : List α} {x y : α} (h : L.head? = some x)
    (t : L.getLast? = some y) (ch : L.IsChain r)
    (step : ∀ u ∈ L, ∀ v ∈ L, r u v → c u = c v) : c x = c y := by
  obtain ⟨T,rfl⟩ := List.head?_eq_some_iff.mp h
  induction T generalizing x with
  | nil =>
    have eq : x = y := Option.some.inj t
    rw [eq]
  | cons a l ih =>
    obtain ⟨e,tail⟩ := List.isChain_cons_cons.mp ch
    exact (step _ (by simp) _ (by simp) e).trans
      (ih (x := a) rfl (by simpa only [List.getLast?_cons_cons] using t) tail
        (fun u hu v hv ↦ step u (List.mem_cons_of_mem _ hu) v (List.mem_cons_of_mem _ hv)))

end

/-- Lemma I.2 (Unbalanced closed walks). Every negative closed walk contains
an unbalanced cycle. Without such a cycle on X the edge signs factor into
vertex signs. An undirected walk to a mate visits states over an unbalanced cycle. -/
theorem unbalancedClosedWalks [Fintype V] [Fintype E] [Fintype R] [AddCommGroup G] [Fintype G]
    (H : PortGraph V E R G) :
    (∀ (ℓ : ℕ) (v : Fin (ℓ + 1) → V) (e : Fin ℓ → E),
      v 0 = v (Fin.last ℓ) → (∀ j, H.Joins (e j) (v j.castSucc) (v j.succ)) →
      ∏ j, H.σ (e j) = -1 →
      ∃ C : H.toSignedGraph.Cycle, C.Unbalanced ∧ Set.range C.edge ⊆ Set.range e) ∧
    (∀ X, ¬ H.UnbalancedIn X → ∃ σ₀ : X → ℤˣ,
      ∀ (e : E) (v v' : X), H.Joins e v v' → H.σ e = σ₀ v * σ₀ v') ∧
    (∀ (ν : WalkVertex V E R) (π : List (WalkVertex V E R)),
      π.head? = some ν → π.getLast? = some (starVertex ν) →
      π.IsChain (fun u v ↦ H.Arc u v ∨ H.Arc v u) → H.UnbalancedIn (visited π)) := by
  refine ⟨?_,unbalancedClosedWalks_aux_signs H,?_⟩
  · intro n v e he join neg
    let L := List.ofFn fun i : Fin n ↦ (e i,v i.castSucc,v i.succ)
    have hw := unbalancedClosedWalks_aux_list n v e
    rw [← he] at hw
    obtain ⟨Z,hz,sub⟩ := unbalancedClosedWalks_aux_split H.toSignedGraph
      (unbalancedClosedWalks_aux_graph V E) Prod.fst L hw
      (by
        intro a ha
        obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
        exact join i)
      (by simpa [L,List.map_ofFn,List.prod_ofFn,Function.comp_def] using neg)
    refine ⟨Z,hz,?_⟩
    rintro _ ⟨i,rfl⟩
    obtain ⟨a,ha,eq⟩ := List.mem_map.mp (sub i)
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp ha
    exact ⟨j,eq⟩
  intro ν π head last chain
  by_contra no
  obtain ⟨s,c,flip,atEnd⟩ := unbalancedClosedWalks_aux_colors H (visited π) no
  let color : WalkVertex V E R → ℤˣ := Sum.elim (fun x ↦ -c x) (fun v ↦ v.2 * s v.1)
  have step (x) (hx : x ∈ π) (y) (hy : y ∈ π) (h : H.Arc x y) : color x = color y := by
    rcases h with ⟨a,ha,_,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
    · change -c a = -H.sign a * s (H.vertex a)
      rw [atEnd _ ha ⟨_,hy⟩,neg_mul]
    · change H.sign a * s (H.vertex a) = -c (mate a)
      rw [flip,neg_neg,atEnd _ ha ⟨_,hx⟩]
  have eq := unbalancedClosedWalks_aux_const color head last chain
    (fun x hx y hy h ↦ h.elim (step x hx y hy) (fun a ↦ (step y hy x hx a).symm))
  have inv : color (starVertex ν) = - color ν := by
    cases ν <;> simp [color,starVertex,SignedGraph.mate,flip]
  rw [inv] at eq
  rcases Int.units_eq_one_or (color ν) with h|h <;> rw [h] at eq <;>
    revert eq <;> decide

end GroupOptimization.DeltaModularIP.Cut
end
