module

public import GroupOptimization.WallBridge.Movement
public import GroupOptimization.WallBridge.Panel
import all GroupOptimization.EP.QuotientWallBridge

/-!
# Expanding a vertex region along its internal edges

For the cycle construction in Appendix C keep both nails of each
crossing in a region. In the host this includes every path replacing
an edge between retained nails. A cut vertex can spoil at most one
member of a disjoint family of such regions.
-/

namespace GroupOptimization.WallBridge

open DirectedPaths LinkageWall

variable {U V : Type*} {H : Digraph U} {D : Digraph V}
    {A B : Set U} {x y : U}

/-- The lifted vertices of an induced region. -/
@[expose] public def span (W : Subdivision H D) (A : Set U) : Set V := {v |
  (∃ x ∈ A, v = W.branch x) ∨
  ∃ x ∈ A, ∃ y ∈ A, ∃ e : H.Adj x y, v ∈ (W.arcPath e).verts.tail.dropLast}

variable (W : Subdivision H D)

public theorem span_mono (h : A ⊆ B) : span W A ⊆ span W B := by
  rintro v (⟨a,ha,rfl⟩|⟨a,ha,b,hb,e,hv⟩)
  · exact Or.inl ⟨a,h ha,rfl⟩
  exact Or.inr ⟨a,h ha,b,h hb,e,hv⟩

public theorem span_branch (h : x ∈ A) : W.branch x ∈ span W A :=
  Or.inl ⟨x,h,rfl⟩

public theorem span_disjoint (h : Disjoint A B) : Disjoint (span W A) (span W B) := by
  apply Set.disjoint_left.mpr
  rintro v (⟨x,hx,rfl⟩|⟨x,hx,y,hy,e,hv⟩) (⟨a,ha,he⟩|⟨a,ha,b,hb,f,hw⟩)
  · exact Set.disjoint_left.mp h hx (W.branch.injective he ▸ ha)
  · exact W.avoidsBranch f x hw
  · exact W.avoidsBranch e a (he ▸ hv)
  exact W.disjointInteriors e f (fun eq ↦ Set.disjoint_left.mp h hx
    ((Prod.mk.inj eq).1 ▸ ha)) hv hw

public theorem leaves (e : H.Adj x y) (h : x ∉ A) {v : V}
    (hv : v ∈ (W.arcPath e).verts.tail.dropLast) : v ∉ span W A := by
  rintro (⟨z,_,rfl⟩|⟨a,ha,b,_,f,hf⟩)
  · exact W.avoidsBranch e z hv
  exact W.disjointInteriors e f (fun eq ↦ h ((Prod.mk.inj eq).1 ▸ ha)) hv hf

public theorem enters (e : H.Adj x y) (h : y ∉ A) {v : V}
    (hv : v ∈ (W.arcPath e).verts.tail.dropLast) : v ∉ span W A := by
  rintro (⟨z,_,rfl⟩|⟨a,_,b,hb,f,hf⟩)
  · exact W.avoidsBranch e z hv
  exact W.disjointInteriors e f (fun eq ↦ h ((Prod.mk.inj eq).2 ▸ hb)) hv hf

public theorem span_step (e : H.Adj x y) (hx : x ∈ A) (hy : y ∈ A) :
    Through D (span W A) (W.branch x) (W.branch y) := by
  rw [← (W.endpoints e).1,← (W.endpoints e).2]
  refine Through.path _ fun v hv ↦ ?_
  rcases RootedWall.incident_cases W e hv with rfl|rfl|hi
  · exact span_branch W hx
  · exact span_branch W hy
  exact Or.inr ⟨x,hx,y,hy,e,hi⟩

public theorem span_transit (p : Transit H A x y) (hx : x ∈ A) (hy : y ∈ A) :
    Through D (span W A) (W.branch x) (W.branch y) := by
  obtain ⟨l,hc,hp⟩ := p
  induction l generalizing x with
  | nil => exact span_step W (List.rel_of_isChain_cons_cons hc) hx hy
  | cons z l ih =>
    have hz := hp z (.head _)
    exact (span_step W (List.rel_of_isChain_cons_cons hc) hx hz).trans
      (ih hz hc.tail (fun _ hv ↦ hp _ (.tail _ hv)))

public theorem paths_disjoint {a b : U} (e : H.Adj x y) (f : H.Adj a b)
    (h₁ : x ≠ a) (h₂ : x ≠ b) (h₃ : y ≠ a) (h₄ : y ≠ b) :
    (W.arcPath e).verts.Disjoint (W.arcPath f).verts := by
  intro z hz hw
  rcases RootedWall.incident_cases W e hz with rfl|rfl|he <;>
    rcases RootedWall.incident_cases W f hw with eq|eq|hf
  · exact h₁ (W.branch.injective eq)
  · exact h₂ (W.branch.injective eq)
  · exact W.avoidsBranch f _ hf
  · exact h₃ (W.branch.injective eq)
  · exact h₄ (W.branch.injective eq)
  · exact W.avoidsBranch f _ hf
  · exact W.avoidsBranch e _ (eq ▸ he)
  · exact W.avoidsBranch e _ (eq ▸ he)
  exact W.disjointInteriors e f (fun he ↦ h₁ (congrArg Prod.fst he)) he hf

namespace Zigzag

variable {q : ℕ} (T : WallSubdivision D q) {S : Set (WallVert q)} {a b : Site q}

public theorem split_step (ha : ∀ v : WallVert q, v.1 = a → v ∈ S) :
    Through D (span T S) (T.branch (inNail a)) (T.branch (outNail a)) := by
  by_cases h : 0 < a.1.val ∧ a.1.val + 1 < q
  · exact span_step T (Or.inl ⟨rfl,by simp [inNail,outNail,lastHalf,h]⟩)
      (ha _ rfl) (ha _ rfl)
  have he : inNail a = outNail a := RootedWall.ext_nails rfl
    (by simp [inNail,outNail,lastHalf,h])
  rw [he]
  exact .refl (span_branch T (ha _ rfl))

public theorem row_step (r : Fin q) (j t : Fin (2*q)) (h : j.val ≤ t.val)
    (ha : ∀ v : WallVert q, v.1.1 = r → j.val ≤ v.1.2.val → v.1.2.val ≤ t.val → v ∈ S) :
    Through D (span T S) (T.branch (inNail (r,j))) (T.branch (outNail (r,t))) := by
  have hj (v : WallVert q) (hv : v.1 = (r,j)) : v ∈ S :=
    ha _ (congrArg Prod.fst hv) (by rw [hv]) (by rw [hv]; exact h)
  have ht (v : WallVert q) (hv : v.1 = (r,t)) : v ∈ S :=
    ha _ (congrArg Prod.fst hv) (by rw [hv]; exact h) (by rw [hv])
  rcases h.eq_or_lt with he|hl
  · rw [← Fin.ext he]
    exact split_step T hj
  have p : Across S (r,j) (r,t) := right hl t.isLt.le (Nat.mod_eq_of_lt t.isLt).symm
    (fun _ hr lo hi ↦ ha _ hr lo.le hi.le)
  exact (split_step T hj).trans
    ((span_transit T p (hj _ rfl) (ht _ rfl)).trans (split_step T ht))

end Zigzag
end GroupOptimization.WallBridge
