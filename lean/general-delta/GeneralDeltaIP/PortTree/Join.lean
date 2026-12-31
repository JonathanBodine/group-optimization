import GeneralDeltaIP.PortTree.Slots
import GeneralDeltaIP.PortTree.Plans

/-!
# Joining the side witnesses across a node

The owner of a link is the link itself at the centre. Farther
away it is the unique side containing both endpoints.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Packing.Hub

open Finset Matrix GroupConstrainedIP Gain Assembly
open scoped Classical

variable {N b k : ℕ} {S : SignedTree N b k} (H : Hub S)

def link (l : Fin k) : Fin k :=
  if h : S.incident H.u l then l else H.edge (S.tree.parent l) (fun e ↦ h (.inl e))

theorem at_center {l : Fin k} (hl : S.incident H.u l) : H.link l = l := by
  simp [link, hl]

theorem at_wing {j l : Fin k} {v : Fin b} (hj : S.incident H.u j)
    (mem : v ∈ wing S H.u j) (hl : S.incident v l) : H.link l = j := by
  by_cases eq : j = l
  · subst l
    exact H.at_center hj
  have both : S.tree.parent l ∈ wing S H.u j ∧ S.tree.child l ∈ wing S H.u j := by
    rw [H.cut eq]
    rcases hl with hp|hc
    · rw [← hp] at mem
      exact ⟨(H.cut eq).mp mem, (H.cut eq).mp mem⟩
    · exact ⟨hc.symm ▸ mem, hc.symm ▸ mem⟩
  have off : ¬ S.incident H.u l := by
    rintro (he|he)
    · exact H.no_center hj (he ▸ both.1)
    · exact H.no_center hj (he ▸ both.2)
  simp only [link, off, ↓reduceDIte]
  exact H.edge_eq _ hj both.1

abbrev Family (N k : ℕ) := (Fin N ⊕ Fin k) → Coordinates N k → ℤ

def join (w : Family N k) : Coordinates N k → ℤ
  | .inl a => w (H.owner a) (.inl a)
  | .inr (l, i) => w (.inr (H.link l)) (.inr (l, i))

structure Compatible (z : Fin (S.cols H.u) → ℤ) (w : Family N k) : Prop where
  kernel : Kernel (S.display H.u) z
  plan : ∀ r, H.Plan r (w r)
  matchAt : ∀ r, H.report r (w r) = (H.slot r).trace z

variable {H} {z : Fin (S.cols H.u) → ℤ} {w : Family N k}

theorem Compatible.pins (c : H.Compatible z w) (a) (ha : a ∈ H.J) :
    H.join w a = 0 := by
  rcases a with i|⟨j,d⟩
  · exact (H.aux i ha).elim
  · exact (c.plan _).pinned _ ha

theorem Compatible.joint (c : H.Compatible z w) : Joint S univ (H.join w) := by
  intro v _
  by_cases h : v = H.u
  · subst v
    refine ⟨z, c.kernel, ?_, ?_⟩
    · intro a i he
      have ha := (H.owns a _).mp (by simp [he] : (S.pos H.u a).isSome)
      have eq := congrFun (c.matchAt (.inl a)) 0
      simpa [report, slot, he, Slot.trace, join, H.own_left.mpr ⟨rfl, ha⟩] using eq.symm
    · intro j hj i
      have eq := congrFun (c.matchAt (.inr j)) i
      simpa [report, slot, hj, join, H.at_center hj, Traces.port] using eq.symm
  let j := H.edge v h
  have hj : S.incident H.u j := (H.edge_spec h).1
  have mem : v ∈ wing S H.u j := (H.edge_spec h).2
  obtain ⟨y, hy, lab, trace⟩ := (c.plan (.inr j)).joint v (by simpa [nodes, hj])
  refine ⟨y, hy, ?_, ?_⟩
  · intro a i he
    have ha := (H.owns a _).mp (by simp [he] : (S.pos v a).isSome)
    have eq := (H.own_right (i := a)).mpr ⟨hj, ha.symm ▸ mem⟩
    rw [lab _ _ he, join, eq]
  · intro l hl i
    rw [trace _ hl, join, H.at_wing hj mem hl]

end GroupOptimization.GeneralDeltaIP.Packing.Hub
