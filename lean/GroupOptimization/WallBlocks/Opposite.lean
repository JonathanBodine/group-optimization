module

public import GroupOptimization.WallBlocks.Range
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sort

/-!
# Paper II, Claim C.C

Unless a cycle already exists, alternating gaps give h ordered blocks
with disjoint, strictly decreasing time ranges. Discard every return
missing the central u clusters of any of these blocks. The h losses
are additive and leave at least g common returns.
-/

@[expose] public section

namespace GroupOptimization.WallBridge.Blocks

open DirectedPaths Finset

variable {V : Type*} [DecidableEq V] {D : Digraph V}
    {W p r g h u w l : ℕ} {P : Chain D W p} {R : Linkage D r}

def Window.central (K : Window p (u+4)) (hu : 0 < u) : Window p u :=
  ⟨K.start+2,hu,by have := K.ok; omega⟩

structure Layout (T : Timing P R) (h u g : ℕ) where
  block : Fin h → Window p (u+4)
  order : ∀ i j, i < j → (block i).start+(u+4) ≤ (block j).start
  reverse : ∀ i j, i < j → ∀ x ∈ (block i).area P,
    ∀ y ∈ (block j).area P, T.d y < T.d x
  pos : 0 < u
  kept : Fin g ↪ Fin r
  meets : ∀ i a, ∃ x ∈ (R.paths (kept a)).verts, x ∈ ((block i).central pos).area P

/-- The exact sample spacing of the manuscript. Its choice of W is
strictly larger than 3r and the proof only needs g+h(3w−1) returns,
in addition to r ≥ 3w. -/
theorem opposite [Fintype V] (T : Timing P R) (N : Normal P) (hp : 0 < p)
    (hR : Returns P hp R) (hr : 3*w ≤ r) (hW : 3*r < W) (hl : 0 < l) (hu : l ≤ u)
    (hg : g+h*(3*w-1) ≤ r) (fit : clusters r u h ≤ p) :
    Nonempty (VertexCycle (P.graph ⊔ R.arcGraph) w l) ∨ Nonempty (Layout T h u g) := by
  classical
  apply or_iff_not_imp_left.mpr
  intro hn
  obtain ⟨K,hk,hh⟩ := T.spaced N hp hR hr hW hl hu hn fit
  let B i := (K i).central (hl.trans_le hu)
  let bad i := univ.filter fun a ↦ ∀ x ∈ (R.paths a).verts, x ∉ (B i).area P
  have few i : (bad i).card ≤ 3*w-1 := by
    let J : Window p l := ⟨(B i).start,hl,(Nat.add_le_add_left hu _).trans (B i).ok⟩
    have ui : J.start+l ≤ (B i).start+u := Nat.add_le_add_left hu _
    have hj : J.Interior := by
      obtain ⟨h₁,h₂⟩ := hk i
      change 0 < (K i).start+2 ∧ (K i).start+2+l < p
      omega
    exact Nat.le_sub_one_of_lt (J.missed N hp hR hj (by omega) hn (bad i)
      (fun _ ha x hx hv ↦ (mem_filter.mp ha).2 x hx (Window.subset (J := J) (K := B i) le_rfl ui hv)))
  let S := (univ.biUnion bad)ᶜ
  have large : g ≤ S.card := by
    have ht := card_biUnion_le_card_mul univ bad _ (fun i _ ↦ few i)
    rw [card_univ,Fintype.card_fin] at ht
    unfold S
    rw [card_compl,Fintype.card_fin]
    omega
  let e := S.orderEmbOfCardLe large
  refine ⟨⟨K,fun i j h ↦ (hh i j h).1,fun i j h ↦ (hh i j h).2,hl.trans_le hu,
    e.toEmbedding,?_⟩⟩
  intro i a
  have hx := mem_compl.mp (S.orderEmbOfCardLe_mem large a)
  by_contra! miss
  exact hx (mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨mem_univ _,miss⟩⟩)

end GroupOptimization.WallBridge.Blocks
