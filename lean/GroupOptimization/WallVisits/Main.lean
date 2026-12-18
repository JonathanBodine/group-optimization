module

public import GroupOptimization.WallVisits.Chain
import all GroupOptimization.Digraph.OrderedTraversalFence

/-!
# Paper II, Claim C.A

Use exactly s(ℓ + 1) lines and ℓ((s−1)s(ℓ+1)+1) traversals.
The construction uses only arcs and vertices of the given traversals
and the inclusive contact hulls. Different lines supply the initial
inputs and the final outputs.
-/

namespace GroupOptimization.WallBridge.Visits

open DirectedPaths FenceTraversals Finset

variable {V : Type*} [DecidableEq V] [Fintype V] {D : Digraph V} {s l : ℕ}

omit [Fintype V] in
public theorem ordered_subpath {P Q A B : DirPath D} (sub : Q.IsSubpath P)
    (h : ∀ x ∈ P.verts, ∀ y ∈ P.verts, x ∈ A.verts → y ∈ B.verts →
      P.verts.idxOf x < P.verts.idxOf y) : FenceClosure.PrecedesOn Q A B := by
  intro i j hi hj
  have h₁ := List.get_mem Q.verts i
  have h₂ := List.get_mem Q.verts j
  have lt := h _ (sub.sublist.subset h₁) _ (sub.sublist.subset h₂) hi hj
  apply lt_of_not_ge
  intro bad
  exact (not_le.mpr lt) ((sub_pos sub h₂ h₁).mp (by rw [pos_get,pos_get]; exact bad))

public theorem first_visits (hs : 1 ≤ s) (hl : 2 ≤ l)
    {J : Linkage D (lines s l)} {T : Linkage D (amount s l)}
    (hT : OrderedTraversals J T)
    (touched : ∀ j, T.UsesVertex (J.paths j).start ∧ T.UsesVertex (J.paths j).finish) :
    ∃ P : Chain (J.arcGraph ⊔ T.arcGraph) s l,
        (∀ i v, v ∈ (P.cluster i).nodes → J.UsesVertex v ∨ T.UsesVertex v) ∧
        (∀ i g v, (P.link i g).UsesVertex v → J.UsesVertex v) ∧
        ∃ f g : Fin s ↪ Fin (lines s l), (∀ a b, f a ≠ g b) ∧
          (P.cluster ⟨0,by omega⟩).inputs = univ.image (fun a ↦ (J.paths (f a)).start) ∧
          (P.cluster ⟨l-1,by omega⟩).outputs = univ.image (fun a ↦ (J.paths (g a)).finish) := by
  have hl' : 0 < l := by omega
  let A : Arrangement D s l := ⟨J,T,hT,touched⟩
  obtain ⟨F⟩ := A.assigned hs hl
  refine ⟨F.chain,?_,?_,?_⟩
  · intro i v hv
    change v ∈ A.block i at hv
    rcases hv with ⟨t,ht⟩|⟨j,hj⟩
    · exact .inr ⟨slot i t,ht⟩
    exact .inl ⟨j,hj.1⟩
  · rintro i g v ⟨a,ha⟩
    exact ⟨F.e i.succ a,
      (F.bridge i (g.resolve_left (by decide)) a).choose_spec.2.2.1.sublist.subset ha⟩
  let i : Fin l := ⟨0,hl'⟩
  let j : Fin l := ⟨l-1,by omega⟩
  let e (k : Fin (l+1)) : Fin s ↪ Fin (lines s l) :=
    ⟨F.e k,fun a b he ↦ (F.distinct k k a b he).2⟩
  refine ⟨e i.castSucc,e j.succ,?_,image_congr (fun a _ ↦ A.first hl' _),
    image_congr (fun a _ ↦ A.last hl' _)⟩
  intro a b hab
  have he := congrArg Fin.val (F.distinct i.castSucc j.succ a b hab).1
  exact Nat.zero_ne_add_one _ he

end GroupOptimization.WallBridge.Visits
