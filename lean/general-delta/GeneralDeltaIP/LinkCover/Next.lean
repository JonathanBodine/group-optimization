import GeneralDeltaChallenges.PortMatching

/-! # Following a linkage by one step

Every vertex except a path end has a successor, with unused vertices
fixed. Each successor has at most one predecessor, because paths are
simple and disjoint. No path start occurs as a successor.
-/

namespace GroupOptimization.GeneralDeltaIP.Flow.LinkCover

open Finset DirectedPaths
open scoped Classical

variable {V : Type} {D : Digraph V} {n : ℕ} {x y z : V} {L : Linkage D n}

def Next (L : Linkage D n) (x y : V) : Prop :=
  (x = y ∧ ∀ i, y ∉ (L.paths i).verts) ∨
  ∃ i k, ∃ h : k + 1 < (L.paths i).verts.length,
    x = (L.paths i).verts[k]'(by omega) ∧ y = (L.paths i).verts[k+1]

private theorem same_path {i j} (a : y ∈ (L.paths i).verts) (b : y ∈ (L.paths j).verts) :
    i = j := by_contra fun ne ↦ L.disjoint ne a b

theorem Next.injective (a : Next L x z) (b : Next L y z) : x = y := by
  rcases a with ⟨xa, miss⟩ | ⟨i, k, hk, xa, za⟩ <;>
    rcases b with ⟨yb, absent⟩ | ⟨j, m, hm, yb, zb⟩
  · exact xa.trans yb.symm
  · exact (miss j (zb.symm ▸ List.getElem_mem hm)).elim
  · exact (absent i (za.symm ▸ List.getElem_mem hk)).elim
  have eq : i = j := same_path (L := L) (y := z)
    (za.symm ▸ List.getElem_mem hk) (zb.symm ▸ List.getElem_mem hm)
  subst j
  have km := Nat.succ.inj ((L.paths i).nodup.getElem_inj_iff.mp (za.symm.trans zb))
  subst m
  exact xa.trans yb.symm

theorem Next.adj (a : Next L x y) : x = y ∨ D.Adj x y := by
  rcases a with h | ⟨i, k, hk, rfl, rfl⟩
  · exact Or.inl h.1
  exact Or.inr ((L.paths i).chain.getElem k hk)

variable [DecidableEq V]

theorem starts_card (L : Linkage D n) : L.starts.card = n := by
  unfold Linkage.starts
  rw [card_image_of_injOn, card_univ, Fintype.card_fin]
  intro i _ j _ eq
  have mem (k) : (L.paths k).start ∈ (L.paths k).verts := List.head_mem _
  exact same_path (mem i) ((show (L.paths i).start = (L.paths j).start from eq).symm ▸ mem j)

theorem Next.not_start (a : Next L x y) : y ∉ L.starts := by
  intro hy
  obtain ⟨j, _, rfl⟩ := mem_image.mp hy
  have start : (L.paths j).start ∈ (L.paths j).verts := List.head_mem _
  rcases a with ⟨_, miss⟩ | ⟨i, k, hk, _, eq⟩
  · exact miss j start
  have same : j = i := same_path start (eq.symm ▸ List.getElem_mem hk)
  subst i
  have pos := List.length_pos_iff.mpr (L.paths j).nonempty
  have bad := (L.paths j).nodup.getElem_inj_iff.mp ((List.getElem_zero pos).trans eq)
  omega

theorem successor (L : Linkage D n) (x : V) (hx : x ∉ L.ends) : ∃ y, Next L x y := by
  by_cases used : ∃ i, x ∈ (L.paths i).verts
  · obtain ⟨i, hi⟩ := used
    have pre : x ∈ (L.paths i).verts.dropLast := by
      rw [← List.dropLast_append_getLast (L.paths i).nonempty, List.mem_append,
        List.mem_singleton] at hi
      exact hi.resolve_right fun eq ↦ hx (mem_image.mpr ⟨i, mem_univ _, eq.symm⟩)
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp pre
    rw [List.getElem_dropLast]
    rw [List.length_dropLast] at hk
    exact ⟨_, Or.inr ⟨i, k, by omega, rfl, rfl⟩⟩
  exact ⟨x, Or.inl ⟨rfl, fun i hi ↦ used ⟨i, hi⟩⟩⟩

end GroupOptimization.GeneralDeltaIP.Flow.LinkCover
