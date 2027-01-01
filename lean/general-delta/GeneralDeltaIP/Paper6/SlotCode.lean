import GeneralDeltaIP.Paper6.Slots
import GeneralDeltaIP.Paper6.PruneCode
import GeneralDeltaIP.Paper6.ResidualCode

/-! # Charged construction of the short whole-copy remainder -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Prune

open Matrix Polyhedra IP GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates Finset
open TrimodularIP.Program
open scoped Classical

variable {Ω : Type*} {E : Env Ω} {n m : Ω → ℕ}
    {S : ∀ i, Finset (Fin (n i*m i))} {c : ∀ i, Vec ℤ (n i)}
    {G : Ω → Type} [∀ i, AddCommGroup (G i)] {e : ∀ i, Fin (m i) ≃ G i}
    {a : ∀ i, Fin (n i) → G i}

theorem slotsCode (M : SP E (fun i ↦ .idx (m i)))
    (r : SP E (fun i ↦ .integerVector (fun j ↦ c i j % (m i : ℤ)))) :
    SP E (fun i ↦ .mask (slots (m i) (c i))) := by
  refine (r.len.mul M).mask fun F l t ↦ ?_
  have j := (M.pull l).unpackRow (r.len.pull l) t
  have k := (M.pull l).unpackVertex (r.len.pull l) t
  refine (k.castQ.ltQ ((r.pull l).entry j)).iff fun i ↦ ?_
  rw [slots,mem_filter,and_iff_right (mem_univ _)]
  unfold origin
  norm_cast

theorem keepCode (N : SP E (fun i ↦ .idx (n i))) (M : SP E (fun i ↦ .idx (m i)))
    (s : SP E (fun i ↦ .mask (S i))) : SP E (fun i ↦ .integerVector (keep (S i))) := by
  refine N.vector fun D l j ↦ ?_
  have b : SP D (fun i ↦ .mask (row (S i.1) i.2)) := by
    refine (M.pull l).mask fun F t k ↦ ?_
    have p := (M.pull (t.trans l)).packIndex (j.pull t) k
    exact ((s.pull (t.trans l)).mem p).iff fun _ ↦ by rw [row,mem_filter,and_iff_right (mem_univ _),Height.pack]
  exact b.card.castQ.congr fun _ ↦ by simp [keep]

theorem retainCode (g : SP E (fun i ↦ .group (e i)))
    (labels : SP E (fun i ↦ .labels (e i) (a i)))
    (r : SP E (fun i ↦ .integerVector (fun j ↦ c i j % (m i : ℤ)))) :
    SP E (fun i ↦ .integerVector (retain (m i) (c i) (a i))) := by
  have M := g.snd.len
  have N := labels.len
  have b : SP E (fun i ↦ .labels (e i) (a i ∘ origin (m := m i))) := by
    refine (N.mul M).vec fun F l t ↦ ?_
    have j := (M.pull l).unpackRow (N.pull l) t
    exact (labels.pull l).get (i := fun i ↦ (finProdFinEquiv.symm i.2).1) j
  exact keepCode N M (slimCode g b (slotsCode M r))

def neutral {d : ℕ} (L : Labelling.{0} d) : Labelling.{0} d :=
  { L with r := L.e ⟨0,(L.e.symm 0).pos⟩ }

variable {L : ∀ i, Labelling.{0} (n i)} {V : ∀ i, Mat ℤ (n i) (n i)}

theorem neutralCode (data : SP E (fun i ↦ labelInput (L i))) :
    SP E (fun i ↦ (neutral (L i)).input) := by
  refine (data.fst.both (data.snd.both (Run.zero E))).congr fun i ↦ ?_
  simp [neutral,Labelling.input,Value.groupIndex]
  exact ⟨rfl,congrArg Fin.val ((L i).e.symm_apply_apply ⟨0,((L i).e.symm 0).pos⟩).symm⟩

theorem labelsCode (s : ∀ i, E.oracle i = silent) (data : SP E (fun i ↦ labelInput (L i)))
    (v : SP E (fun i ↦ .integerMatrix (V i))) :
    ISP E (fun i ↦ .labels (L i).e (fun j ↦ evaluate (L i).γ (V i j))) := by
  have h := neutralCode data
  refine (v.len.integer s).vec fun F l j ↦ ?_
  exact (h.pull l).evaluateZ (x := fun i ↦ V i.1 i.2) ((v.pull l).line j) (l.silent s)

theorem remaindersCode (s : ∀ i, E.oracle i = silent)
    (M : SP E (fun i ↦ .idx (m i))) (x : SP E (fun i ↦ .integerVector (c i)))
    (pos : ∀ i, 0 < m i) :
    ISP E (fun i ↦ .integerVector (fun j ↦ c i j % (m i : ℤ))) := by
  have d : SP E (fun i ↦ .integerVector (fun _ : Fin (n i) ↦ (m i : ℤ))) :=
    x.len.vector fun _ l _ ↦ (M.castQ.pull l).congr fun _ ↦ by simp
  refine (x.divArrayPass d s fun i _ ↦ by exact_mod_cast pos i).share s fun D l y ↦ ?_
  exact y.snd.integer (l.silent s)

theorem retainAct (seed : Act E (fun _ ↦ Seed.seed true))
    (data : Act E (fun i ↦ labelInput (L i))) (v : Act E (fun i ↦ .integerMatrix (V i)))
    (x : Act E (fun i ↦ .integerVector (c i))) :
    Act E (fun i ↦ .integerVector (retain (L i).m (c i)
      (fun j ↦ evaluate (L i).γ (V i j)))) := by
  have a := computeAct seed (data.pair v) fun _ s arg ↦ labelsCode s arg.fst arg.snd
  have r := computeAct seed (data.pair x) fun _ s arg ↦ remaindersCode s arg.fst.fst.len
    arg.snd (fun i ↦ ((L i).e.symm 0).pos)
  exact mapAct seed (data.pair (a.pair r)) fun _ arg ↦
    retainCode (c := c) (neutralCode arg.fst).labellingGroup arg.snd.fst arg.snd.snd

end GroupOptimization.GeneralDeltaIP.Paper.S6.Prune
