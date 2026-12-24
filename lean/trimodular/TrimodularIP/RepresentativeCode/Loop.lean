import TrimodularIP.RepresentativeCode.Read
import TrimodularIP.RepresentativeCode.Iterate

/-! # Time and storage for the full loop of Proposition 4.7(b) -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.RepresentativeCode

open Matrix Finset Circuits Representatives Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

variable {m n p : ℕ} {M : Mat ℤ m n}

open Sites Toolkit GroupConstrainedIP.Certificates RationalTape

theorem encodingWords {J : Job} {c : J.Color} {k : ℕ} (s : J.State c k) :
    (encode s).words ≤ (J.n * J.p + J.n + 1) + (J.n * (J.n + J.n + 1) + J.n + 1) + 1 := by
  have h : (Value.indices fun j ↦ (s.c j).val).words ≤ J.n * J.p + J.n + 1 := by
    simp only [Value.indices,Value.words]
    gcongr
    exact (sum_le_sum (s := univ) (fun i _ ↦ (s.c i).isLt)).trans (by simp)
  rw [encode,Value.words]
  exact Nat.add_le_add (Nat.add_le_add h (Value.mat_words (overQ s.Z)).le) le_rfl

theorem encodingWidth {J : Job} {c : J.Color} {k : ℕ} (s : J.State c k) :
    (encode s).width ≤ 3 := by
  rw [encode,Value.width]
  refine max_le (by simp [Value.indices,Value.width]) (Value.mat_width (A := overQ s.Z) ?_)
  intro i j
  have h := abs_le.mp (s.unit i j)
  change ratSize (s.Z i j : ℚ) ≤ 3
  rcases (show s.Z i j = -1 ∨ s.Z i j = 0 ∨ s.Z i j = 1 by omega) with e|e|e <;>
    rw [e] <;> decide

variable {Ω : Type} {E : Env Ω} {J : Ω → Job} {c : ∀ u, (J u).Color}

theorem loopCode (H : Available E J) (hc : SP E (fun u ↦ .indices fun i ↦ (c u i).val))
    (hv : ∀ u, Valid (J u).V (J u).I (c u)) :
    ∃ out : ∀ u, (J u).State (c u) (J u).n, SP E (fun u ↦ encode (out u)) := by
  let n := fun u ↦ (J u).n
  let X := fun u ↦ (J u).State (c u)
  let e := fun u k (s : X u k) ↦ encode s
  let init := fun u ↦ (J u).initial (hv u)
  refine iterate (n := n) (X := X) (enc := e) (init := init) H.I.len ?_ ?_ ?_ ?_
  · have hz : SP E (fun u ↦ .integerMatrix (0 : (J u).Rows)) := by
      refine H.I.len.vec fun D l _ ↦ ?_
      exact zeroProgram (H.I.len.pull l)
    exact hc.both hz
  · let π := fun i : States n X ↦ i.1.1
    have hn := H.I.len.idx_time.pull π
    have hp := H.p.idx_time.pull π
    have a := ((hn.mul hp).add hn).add (.const 1)
    have b := ((hn.mul ((hn.add hn).add (.const 1))).add hn).add (.const 1)
    exact ((a.add b).add (.const 1)).mono fun i ↦ encodingWords i.2
  · exact (Small.const 3).mono fun i ↦ encodingWidth i.2
  intro D l hi hs
  exact advanceCode (H.pull l) hi (s := fun i ↦ i.2) hs

theorem recolor (H : Available E J) (hc : SP E (fun u ↦ .indices fun i ↦ (c u i).val))
    (hv : ∀ u, Valid (J u).V (J u).I (c u)) :
    ∃ f : ∀ u, (J u).Color, SP E (fun u ↦ .indices fun i ↦ (f u i).val) ∧
      SP E (fun u ↦ .integerVector ((J u).G (f u) (J u).d)) ∧
      ∀ u, Valid (J u).V (J u).I (f u) ∧ (J u).Done (f u) ∧
        ∃ k ≤ Module.finrank ℝ (J u).W, Recolors (J u).V (J u).I k (c u) (f u) := by
  obtain ⟨s,hs⟩ := loopCode H hc hv
  refine ⟨fun u ↦ (s u).c,hs.fst,H.color (c := fun u ↦ (s u).c) hs.fst,fun u ↦
    ⟨(s u).valid,(s u).finish,?_⟩⟩
  obtain ⟨t,ht,hr⟩ := (s u).count
  exact ⟨t,ht.trans (s u).rank_bound,hr⟩

end GroupOptimization.TrimodularIP.RepresentativeCode
