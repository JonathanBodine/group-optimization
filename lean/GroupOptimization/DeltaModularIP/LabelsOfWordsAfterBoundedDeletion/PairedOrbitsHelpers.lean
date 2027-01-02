import GroupOptimization.DeltaModularIP.LabelsOfWordsAfterBoundedDeletion.MateOrbitsHelpers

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

omit [AddCommGroup G] [Fintype G] in
lemma pairedOrbits_aux_follows {U I : Type} {D : GainGraphs.GainMultidigraph U I G}
    (m : ℕ) (v : Fin (m+1) → U) (e : Fin m → I)
    (a : ∀ i, D.tail (e i) = v i.castSucc) (b : ∀ i, D.head (e i) = v i.succ) :
    GainGraphs.Follows D (v 0) (List.ofFn e) (v (Fin.last m)) := by
  induction m with
  | zero => simp [GainGraphs.Follows]
  | succ m ih =>
    rw [List.ofFn_succ, GainGraphs.Follows, b]
    exact ⟨a 0, ih (fun i ↦ v i.succ) (fun i ↦ e i.succ)
      (fun i ↦ a i.succ) (fun i ↦ b i.succ)⟩

omit [Fintype E] [Fintype G] [Fintype V] in
lemma pairedOrbits_aux_cycle (hH : Loopless H) (γ : E → G) (C : DirectedCycle H) :
    ∃ P : GainGraphs.SimpleCycle (Flow.gainLift (rounding_aux_dart hH) γ),
      P.gain = C.label γ ∧ ∀ x ∈ P.verts, rounding_aux_code.symm x ∈ C.states := by
  let D := Flow.gainLift (rounding_aux_dart hH) γ
  let x := fun i ↦ rounding_aux_code (C.state i)
  have arc (i) : ∃ b : Bool, D.tail (C.edge i,b) = x i ∧
      D.head (C.edge i,b) = x (SignedGraph.next i) := by
    have h := (rounding_aux_goes hH (C.edge i) (x i) (x (SignedGraph.next i))).mpr
      (by simp only [x, Equiv.symm_apply_apply]; exact C.follows i)
    rcases h with ⟨a,b⟩ | ⟨a,b⟩
    · exact ⟨true,a.symm,b.symm⟩
    · exact ⟨false,a.symm,b.symm⟩
  choose b a h using arc
  let v := fun i : Fin (C.length+1) ↦ x ⟨i.val % C.length, Nat.mod_lt _ C.positive⟩
  let e := fun i ↦ (C.edge i, b i)
  have tail (i : Fin C.length) : D.tail (e i) = v i.castSucc := by
    simpa [e,v,Nat.mod_eq_of_lt i.isLt] using a i
  have cl : v (Fin.last C.length) = v 0 := by simp [v]
  let W : GainGraphs.Walk D := ⟨_,_,_,pairedOrbits_aux_follows _ v e tail h⟩
  have eq : W.arcs.map D.tail = List.ofFn x := by
    change (List.ofFn e).map _ = _
    rw [List.map_ofFn]
    exact congrArg List.ofFn (funext a)
  have ne : W.arcs ≠ [] := by
    change List.ofFn e ≠ []
    simp [C.positive.ne']
  have nd : (W.arcs.map D.tail).Nodup :=
    eq.symm ▸ List.nodup_ofFn.mpr (rounding_aux_code.injective.comp C.state.injective)
  refine ⟨⟨W,cl,ne,nd⟩,?_,?_⟩
  · change ((List.ofFn e).map D.gain).sum = _
    rw [List.map_ofFn,List.sum_ofFn]
    rfl
  · intro z hz
    let : DecidableEq (Flow.State V) := Classical.typeDecidableEq _
    change z ∈ (W.arcs.map D.tail).toFinset at hz
    rw [eq, List.mem_toFinset, List.mem_ofFn] at hz
    obtain ⟨i,rfl⟩ := hz
    simp only [x, Equiv.symm_apply_apply]
    exact Set.mem_range_self _

omit [Fintype G] [Fintype V] [Fintype E] in
lemma pairedOrbits_aux_realized (hH : Loopless H) {γ : E → G}
    {g : G} {R : Finset V} (hg : Flow.Equality.Realized (rounding_aux_dart hH) γ R g) :
    g ∈ 𝓢 H γ Set.univ := by
  obtain ⟨F,bal,rfl,_⟩ := hg
  rcases F.eq_empty_or_nonempty with rfl | h
  · exact Or.inl (by simp)
  refine Or.inr ⟨F, Set.subset_univ _, ⟨h, fun v ↦ ?_⟩, rfl⟩
  have eq := congrFun bal v
  simpa only [Finset.sum_apply,pairedOrbits_aux_vals,Pi.zero_apply] using eq

end
end GroupOptimization.DeltaModularIP.Words
end
