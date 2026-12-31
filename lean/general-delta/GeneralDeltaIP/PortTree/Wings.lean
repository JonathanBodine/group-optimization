import GeneralDeltaChallenges.Ports

/-! # The partition of the original labels at one node -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Packing

open Finset GroupConstrainedIP Assembly
open scoped Classical

variable {N b k : ℕ} {S : SignedTree N b k}

structure Hub (S : SignedTree N b k) where
  u : Fin b
  home : Fin N → Fin b
  F : Finset (Fin N)
  J : Finset (Coordinates N k)
  valid : S.Valid
  owns : Owns S home
  aux : ∀ i : Fin N, Sum.inl i ∉ J

namespace Hub

variable (H : Hub S)

theorem no_center {j : Fin k} (h : S.incident H.u j) : H.u ∉ wing S H.u j := by
  rcases h with h|h
  · rw [← h]
    simp [wing, S.tree.distinct j, S.tree.outside j]
  · rw [← h]
    simp [wing, S.tree.inside j]

theorem other {j : Fin k} (h : S.incident H.u j) :
    ∃ v ∈ wing S H.u j, S.incident v j := by
  rcases h with h|h
  · rw [← h]
    exact ⟨_, by simpa [wing, S.tree.distinct j] using S.tree.inside j, Or.inr rfl⟩
  · rw [← h]
    exact ⟨_, by simpa [wing] using S.tree.outside j, Or.inl rfl⟩

theorem cut {j l : Fin k} (ne : j ≠ l) :
    S.tree.parent l ∈ wing S H.u j ↔ S.tree.child l ∈ wing S H.u j := by
  unfold wing
  split
  · simp [S.tree.cut j l ne]
  · exact S.tree.cut j l ne

theorem unique {v : Fin b} (hv : v ≠ H.u) :
    ∃! j, S.incident H.u j ∧ v ∈ wing S H.u j := by
  by_cases hd : v ∈ S.tree.down H.u
  · obtain ⟨j, hj, mem⟩ := S.tree.split hd hv
    have ne : S.tree.child j ≠ H.u := hj ▸ S.tree.distinct j
    refine ⟨j, ⟨Or.inl hj, by simpa [wing, ne]⟩, ?_⟩
    rintro l ⟨hp|hc, hm⟩
    · have nl : S.tree.child l ≠ H.u := hp ▸ S.tree.distinct l
      by_contra h
      exact disjoint_left.mp (S.tree.siblings (hp.trans hj.symm) h)
        (by simpa [wing, nl] using hm) mem
    · exact False.elim ((mem_compl.mp (by simpa [wing, hc] using hm :
        v ∈ (S.tree.branch l)ᶜ)) ((S.tree.mem_down.mp hd) l hc))
  · rw [S.tree.mem_down] at hd
    push Not at hd
    obtain ⟨j, hj, hn⟩ := hd
    refine ⟨j, ⟨Or.inr hj, by simp [wing, hj, hn]⟩, ?_⟩
    rintro l ⟨hp|hc, hm⟩
    · have nl : S.tree.child l ≠ H.u := hp ▸ S.tree.distinct l
      exact False.elim (hn (S.tree.nested (hj.trans hp.symm) (by simpa [wing, nl] using hm)))
    · exact S.tree.injective (hc.trans hj.symm)

def edge (v : Fin b) (hv : v ≠ H.u) : Fin k := (H.unique hv).exists.choose

theorem edge_spec {v : Fin b} (hv : v ≠ H.u) :
    S.incident H.u (H.edge v hv) ∧ v ∈ wing S H.u (H.edge v hv) :=
  (H.unique hv).exists.choose_spec

theorem edge_eq {v : Fin b} (hv : v ≠ H.u) {j : Fin k} (hj : S.incident H.u j)
    (hm : v ∈ wing S H.u j) : H.edge v hv = j :=
  (H.unique hv).unique (H.edge_spec hv) ⟨hj, hm⟩

def owner (i : Fin N) : Fin N ⊕ Fin k :=
  if h : H.home i = H.u then .inl i else .inr (H.edge (H.home i) h)

theorem own_left {i a : Fin N} : H.owner i = .inl a ↔ i = a ∧ H.home i = H.u := by
  unfold owner
  split <;> simp_all

theorem own_right {i : Fin N} {j : Fin k} :
    H.owner i = .inr j ↔ S.incident H.u j ∧ H.home i ∈ wing S H.u j := by
  unfold owner
  split
  next h => simp only [h, Sum.inl_ne_inr, false_iff, not_and]; exact H.no_center
  next h =>
    rw [Sum.inr.injEq]
    exact ⟨fun e ↦ e ▸ H.edge_spec h, fun ⟨hj, hm⟩ ↦ H.edge_eq h hj hm⟩

end Hub

end GroupOptimization.GeneralDeltaIP.Packing
