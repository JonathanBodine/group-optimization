import GroupOptimization.DeltaModularIP.PreliminariesAndMainProofs.LatticeBasesAndDuality
import GroupOptimization.DeltaModularIP.PreliminariesAndMainProofs.NarrowBoxesFromCircuitBound

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Matrix Module GroupSFM.Machine
open scoped Classical

variable {E K : Type} [Field K] [Fintype E] {n r s : ℕ}

open Shared

section

open GroupSFM GroupConstrainedIP.Certificates TrimodularIP.Program

/-- Lemma 2.8 (Narrow boxes). At fixed bounds D on μ and g on the group order,
reject infeasibility or narrow the box in strongly polynomial time. The subbox
preserves feasibility and optimality, with a saved direction if profit is reset. -/
theorem narrowBoxes (D g : ℕ) (hD : 1 ≤ D) (hg : 1 ≤ g) :
    ∃ (q : Program) (d e : ℕ), ∀ {n r : ℕ} (L : RationalSpace (Fin n))
      (A : Presentation n r) (B : Box n), A.Describes L → μ L ≤ D → B.labels.m ≤ g →
      StrongRun q d e (n + r) (B.problemInput A)
        (B.Narrowed L (2 * (finrank ℚ L + g - 1) * D)) := by
  obtain ⟨q, d, e, run⟩ := (narrowBoxesFromCircuitBound g hg).2
  let Ω := {i : narrowBoxes_aux_data g // μ i.L ≤ D}
  let N := fun i : Ω ↦ i.1.n + i.1.r
  let src := fun i : Ω ↦ start (i.1.B.problemInput i.1.A)
  have w : Time N (fun i ↦ (src i).words) := WordCost.pair (.const 4) (narrowBoxes_aux_words.pull Subtype.val)
  let F := make N src w
  have h : Act F src := Act.arg _ rfl
  have constant : Act F (fun _ ↦ .rat D) :=
    mapAct h.fst h fun V _ ↦ (Run.const V D).castQ
  have prep := h.fst.pair (h.snd.pair constant)
  have work (i : Ω) := run i.1.L i.1.A i.1.B D i.1.desc hD
    (fun c hc j ↦ ((latticeBasesAndDuality i.1.L).2.2.2.1 c hc j).trans i.property) i.1.order
  unfold Box.CircuitNarrowing at work
  choose b y hb hc ht hw ok using work
  obtain ⟨p, hp⟩ := prep
  have width := hp.out.2
  obtain ⟨a, ha, atime, aw⟩ := hp
  have sz : Time F.N (fun i ↦ i.1.n + i.1.r + D) := Small.base.add (.const D)
  have bt : Time F.N (fun i ↦ (b i).time) := ((sz.add (.const 2)).pow d).mono ht
  have bw : Small F.N F.pre (fun i ↦ (b i).bits) :=
    (((Small.base.of_time.add width).add (.const 2)).pow e).mono hw
  obtain ⟨d', hd⟩ := (atime.add bt).add (.const 1)
  obtain ⟨e', he⟩ := aw.max bw
  refine ⟨.comp (.code p) q, d', e', ?_⟩
  intro n r L A B desc cap order
  let i : Ω := ⟨⟨n, r, L, A, B, desc, D, order⟩, cap⟩
  refine ⟨_, _, .comp (.code (ha i)) (hb i), ?_, hd i 0 trivial, he i (src i).width le_rfl, ok i⟩
  simp [Cost.join, (Seed.Integral.noCalls (ha i)).1, hc i]

end
end GroupOptimization.DeltaModularIP
end
