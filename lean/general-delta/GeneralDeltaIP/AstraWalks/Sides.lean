import GeneralDeltaIP.AstraWalks.Attach
import GeneralDeltaIP.TimeExceptions.Results

/-! # Time cuts after discarding and clipping paths on either side of zero -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Contacts

open GeneralDeltaIP.Flow DirectedPaths Finset FenceClosure FenceTraversals Marks
open scoped Classical

variable {V I : Type} {f : I → Dart V} {X A : Finset V} {x y z : State V}
  {Ω : Finset V → Finset (State V)} {S : Finset (State V)} {L : List (State V)}
  {d q n F : ℕ} {D H : Digraph (State V)} {r b k w s m : ℕ} {P : Linkage D n} {Q : Linkage D r}

open private Timed.compare from GeneralDeltaIP.TimeCuts.Results
variable {u : State V → ℤ} {d' : Bool} {a l : ℕ}

private theorem ordered {R : State V → State V → Prop} [Trans R R R]
    (refl : ∀ x, R x x) (chain : L.IsChain R)
    (hx : x ∈ L) (hy : y ∈ L) (le : L.idxOf x ≤ L.idxOf y) : R x y := by
  have a := List.idxOf_lt_length_of_mem hx
  have b := List.idxOf_lt_length_of_mem hy
  have e := List.getElem_idxOf a
  have g := List.getElem_idxOf b
  rcases le.eq_or_lt with h|h
  · have eq : x = y := by rw [h] at a; exact e.symm.trans ((by congr 1 : L[L.idxOf x]'(List.idxOf_lt_length_of_mem hx) = L[L.idxOf y]'b).trans g)
    exact eq ▸ refl x
  have r := chain.pairwise.rel_getElem_of_lt a b h
  rwa [e,g] at r

theorem sheet (t : Timed H u P) (d' : Bool) : ∀ x ∈ side u d', mate x ∉ side u d' := by
  intro x hx hm
  have h := t.node x
  cases d' <;> simp only [side, Bool.false_eq_true, ↓reduceIte, Set.mem_ofPred_eq, tin, tout,
    mate_twice] at hx hm <;> unfold tin tout at h <;> omega

theorem cutP (t : Timed H u P) (d' : Bool) :
    ∃ a, ∃ C : Linkage D a, OnSide P (side u d') C ∧ C.arcGraph ≤ P.arcGraph := by
  have c : (∀ ⦃x y⦄, P.arcGraph.Adj x y → x ∈ side u d' → y ∈ side u d') ∨
      (∀ ⦃x y⦄, P.arcGraph.Adj x y → y ∈ side u d' → x ∈ side u d') := by
    cases d'
    · exact .inr fun _ y a h ↦ (t.step a).trans_lt ((t.node y).trans_lt (show tout u y < 0 from h))
    exact .inl fun x _ a h ↦ (show 0 < tin u x from h).trans_le ((t.node x).trans (t.step a))
  obtain ⟨a,C,cut,eq⟩ := clipTracks P _ c
  exact ⟨a,C,cut,by rw [eq]; exact fun _ _ e ↦ e.1⟩

theorem dates [Fintype V] (t : Timed Q.arcGraph u P)
    (C : Linkage D a) (B : Linkage D l)
    (pc : C.arcGraph ≤ P.arcGraph) (qc : B.arcGraph ≤ Q.arcGraph)
    (p : ∀ i, ∃ j, (C.paths i).verts ⊆ (P.paths j).verts)
    (g : Fin l ↪ Fin r) (q : ∀ i, (B.paths i).verts ⊆ (Q.paths (g i)).verts) :
    Dates C B (Sum.elim (tin u) (tout u)) n := by
  constructor
  · intro i x y hx hy hxy
    let R := fun x y ↦ tout u x ≤ tout u y
    have : Trans R R R := ⟨fun a b ↦ le_trans a b⟩
    have chain : (C.paths i).verts.IsChain R :=
      (Clip.self_chain C i).imp fun _ y e ↦ (t.step (pc e)).trans (t.node y)
    exact ordered (R := R) (fun _ ↦ le_rfl) chain hx hy hxy
  · intro i j k x y px qx py qy eq
    change tout u x = tout u y at eq
    obtain ⟨a,sub⟩ := p i
    have same : y ∈ (Q.paths (g j)).verts := by
      by_cases e : x = y
      · exact e ▸ q _ qx
      have a := t.node x
      have b := t.node y
      rcases Timed.compare t (sub px) (sub py) e (fun z ↦ z ∈ (Q.paths (g j)).verts)
          (fun _ _ e ↦ trackLabel _ _ e) with ⟨le,h⟩|⟨le,h⟩
      · exact (h (by omega)).mp (q _ qx)
      exact (h (by omega)).mpr (q _ qx)
    exact g.injective (by_contra fun ne ↦ Q.disjoint ne same (q _ qy))
  · exact fun α ↦ (timeCuts t α).1
  intro i α avoid x y hx hy hxy
  let R := fun x y ↦ tout u x ≤ α → tout u y ≤ α
  have : Trans R R R := ⟨fun a b h ↦ b (a h)⟩
  have chain : (B.paths i).verts.IsChain R := by
    apply (Clip.self_chain B i).imp_of_mem_imp
    intro v w _ hw e h
    by_contra! late
    exact avoid _ hw (mem_filter.mpr ⟨mem_univ _,(t.free (qc e)).trans h,late⟩)
  exact ordered (fun _ h ↦ h) chain hx hy hxy

end GroupOptimization.GeneralDeltaIP.AstraWalks.Contacts
