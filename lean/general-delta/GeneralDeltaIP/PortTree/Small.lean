import GeneralDeltaIP.PortTree.Plans

/-!
# Unit transfers on a side without an internal positive circuit

Apply the conformal extraction theorem of Paper II at a coordinate
of multiplicity at least two. Its trace takes either the entire
ternary transfer or none of it. One of the two parts would then give
a nonzero positive solution with zero transfer on that side.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Packing.Hub

open Finset Matrix GroupConstrainedIP Gain Assembly
open scoped Classical

variable {N b k : ℕ} {S : SignedTree N b k} (H : Hub S)

open Traces

private theorem self_piece {t : ℤ} (h : |t| ≤ 1) : Piece (t : ℝ) t := by
  rw [abs_le] at h
  rcases (show t = 0 ∨ t = 1 ∨ t = -1 by omega) with rfl|rfl|rfl <;> norm_num [Piece]

private theorem take_all {q p : Transfer} (hq : Balance q) (small : Tiny q)
    (hp : Balance p) (sign : ∀ i, Piece (q i : ℝ) (p i)) (nz : p ≠ 0) : p = q := by
  obtain ⟨i, hi, all⟩ := force hp sign nz
  exact all q hq (fun i ↦ self_piece (small i)) (by exact_mod_cast hi)

private theorem part_bound {x t : ℤ} (pos : 0 ≤ x) (h : Piece (x : ℝ) t) :
    0 ≤ t ∧ t ≤ x ∧ t ≤ 1 := by
  rcases h with h|⟨h,hm⟩|⟨h,hm⟩
  · omega
  · have : 0 < x := by exact_mod_cast hm
    omega
  · have : x < 0 := by exact_mod_cast hm
    omega

variable {H} {r : Fin N ⊕ Fin k} {w v : Coordinates N k → ℤ}

theorem Plan.part (hw : H.Plan r w) (hv : Joint S (H.nodes r) v)
    (h : ∀ i, Piece (w i : ℝ) (v i)) : H.Plan r v :=
  ⟨hv, fun d hd ↦ (h d).forced (by simp [hw.pinned d hd]),
   fun a ne ↦ hw.support a (fun ha ↦ ne ((h _).forced (by simp [ha])))⟩

private theorem transfer_part {j : Fin k} (hj : S.incident H.u j)
    (hw : H.Plan (.inr j) w) (hv : H.Plan (.inr j) v)
    (sign : ∀ i, Piece (w i : ℝ) (v i)) (small : Tiny (H.report (.inr j) w))
    (nz : H.report (.inr j) v ≠ 0) : H.report (.inr j) v = H.report (.inr j) w := by
  obtain ⟨u, hu, h⟩ := H.other hj
  have mem : u ∈ H.nodes (.inr j) := by simpa [nodes, hj]
  simp only [report, hj, ↓reduceIte] at *
  exact take_all (traceSum hw.joint mem h) small (traceSum hv.joint mem h)
    (fun _ ↦ sign _) nz

private theorem right_small {j : Fin k} (hw : H.Offer (.inr j) w)
    (small : Tiny (H.report (.inr j) w)) (a : Fin N) : w (.inl a) ≤ 1 := by
  by_contra! large
  have nz : w (.inl a) ≠ 0 := by omega
  have ⟨hj, mem⟩ := H.own_right.mp (hw.1.1.support a nz).2
  have hnot : ¬H.Bad (.inr j) := fun h ↦ nz (congrFun (hw.2 h) _)
  have hloc : Sum.inl a ∈ scope S (H.nodes (.inr j)) :=
    ⟨H.home a, by simpa [nodes, hj], (H.owns a _).mpr rfl⟩
  obtain ⟨v, hv, ha, sign⟩ := extract H.valid (castJoint H.valid hw.1.1.joint ℝ)
    _ hloc (by exact_mod_cast nz)
  have part := hw.1.1.part hv sign
  have le (i : Fin N) := part_bound (hw.1.2 i) (sign (.inl i))
  have pos : H.Plus (.inr j) v := ⟨part, fun i ↦ (le i).1⟩
  by_cases h : H.report (.inr j) v = 0
  · exact hnot ⟨v, pos, h, fun hv ↦ ha (congrFun hv a)⟩
  have he := transfer_part hj hw.1.1 part sign small h
  apply hnot
  refine ⟨w + -v, ⟨hw.1.1.add part.neg, fun i ↦ ?_⟩, ?_, ?_⟩
  · simpa [← sub_eq_add_neg] using sub_nonneg.mpr (le i).2.1
  · rw [report_add, report_neg, he, add_neg_cancel]
  · intro eq
    have hval : w (.inl a) + -v (.inl a) = 0 := congrFun eq a
    have := le a
    omega

theorem Offer.small (hw : H.Offer r w) (small : Tiny (H.report r w)) (a : Fin N) :
    w (.inl a) ≤ 1 := by
  rcases r with i|j
  · by_cases h : w (.inl a) = 0
    · omega
    obtain ⟨rfl, _⟩ := H.own_left.mp (hw.1.1.support a h).2
    exact (abs_le.mp (small 0)).2
  · exact right_small hw small a

theorem Offer.free (hw : H.Offer r w) (hv : H.Offer r v)
    (neg : H.report r v = -H.report r w) (a : Fin N) : w (.inl a) = 0 := by
  by_contra h
  have ne : (w + v) ∘ Sum.inl ≠ 0 := by
    intro e
    have e' : w (.inl a) + v (.inl a) = 0 := congrFun e a
    have := hw.1.2 a
    have := hv.1.2 a
    omega
  have bad : H.Bad r := ⟨_, (hw.add hv).1, by rw [report_add, neg, add_neg_cancel], ne⟩
  exact h (congrFun (hw.2 bad) _)

end GroupOptimization.GeneralDeltaIP.Packing.Hub
