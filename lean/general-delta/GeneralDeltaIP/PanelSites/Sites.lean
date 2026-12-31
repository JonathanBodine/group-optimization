import GeneralDeltaIP.PanelSites.Words
import GeneralDeltaIP.TrioPath.Results
import GeneralDeltaIP.CoreFind.Active
import GeneralDeltaIP.ReadingOffset.Results

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terrain.Sorted

open Matrix Gain Terminals PortMap GroupSFM GroupSFM.Machine
open scoped Classical

variable {n t f q : ℕ} {S : Shore.Family n} {p : Fin n → ℕ}
    {D : Boards (Shore.Domain S) p} {F : PortMap.Panel n (n*3) f}
    {A : Matrix (Fin (n*3)) (Fin t) ℤ} {P : Fin n → Placement t}

namespace SiteProof

open TrimodularIP.Margin TrimodularIP.Program GroupConstrainedIP Certificates

variable {Ω : Type} {E : Env Ω} {src : Ω → Value}
    {m a : Ω → ℕ} {S : ∀ i, Shore.Family (m i)}
    {p : ∀ i, Fin (m i) → ℕ} {D : ∀ i, Boards (Shore.Domain (S i)) (p i)}
    {W : ∀ i, Fin (m i) → Placement (a i)}
    {z c : ∀ i, Fin (m i) → ℤ} {I : ∀ i, Gain.Box (m i)}

private theorem restrictCode {b : Ω → ℕ} {idx : ∀ i, Fin (b i) → Fin (m i)}
    (keys : SP E (fun i ↦ .vec (b i) fun j ↦ .idx (idx i j).val))
    (data : SP E (fun i ↦ .integerVector (z i))) :
    SP E (fun i ↦ .integerVector (z i ∘ idx i)) := by
  refine keys.len.vector fun _ l j ↦ ?_
  have v := (keys.pull l).get (i := fun i ↦ i.2) j
  exact (data.pull l).entry (j := fun i : Steps b ↦ idx i.1 i.2) v

theorem idxCode (keys : SP E (fun i ↦ Shore.masks (S i))) :
    SP E (fun i ↦ .vec (m i) fun j ↦ .vec (S i j).card fun k ↦ .idx (Shore.label (S i) j k).val) := by
  refine keys.len.vec fun _ l j ↦ ?_
  exact ((keys.pull l).get (i := fun i ↦ i.2) j).orderedIndices
    (r := fun i ↦ (S i.1 i.2).card) fun _ ↦ rfl

theorem farmCode (keys : SP E (fun i ↦ Shore.masks (S i)))
    (data : SP E (fun i ↦ Shore.blocks (S i) (D i)))
    (size : SP E (fun i ↦ .idx (a i)))
    (paths : SP E (fun i ↦ .vec (m i) fun j ↦ .integerMatrix (pathMatrix (W i j))))
    (offset : SP E (fun i ↦ .integerVector (z i)))
    (box : SP E (fun i ↦ (I i).input)) (cost : SP E (fun i ↦ .integerVector (c i))) :
    SP E (fun i ↦ (panelFarm (S i) (D i) (W i) (z i) (I i) (c i)).input) := by
  have neg : SP E (fun i ↦ .integerVector (-c i)) := by
    refine cost.len.vector fun _ l j ↦ ?_
    exact ((cost.pull l).entry j).negQ.congr fun _ ↦ by simp
  refine size.both ((keys.len.vec ?_).both paths)
  intro F l j
  have B := (data.pull l).get (i := fun i ↦ i.2) j
  have loc := ((idxCode keys).pull l).get (i := fun i ↦ i.2) j
  have pick (u : ∀ i, Fin (m i) → ℤ) (h : SP E (fun i ↦ .integerVector (u i))) :
      SP F (fun i ↦ .integerVector (u i.1 ∘ Shore.label (S i.1) i.2)) :=
    restrictCode (idx := fun i : Steps m ↦ Shore.label (S i.1) i.2)
      (z := fun i ↦ u i.1) loc (h.pull l)
  exact B.fst.fst.both (B.fst.snd.fst.both (B.fst.snd.snd.both ((pick z offset).both
    (((pick (fun i ↦ (I i).lower) box.fst).both (pick (fun i ↦ (I i).upper) box.snd)).both
      (pick (fun i ↦ -c i) neg)))))

theorem projected {B : ∀ i, Reading.Chart (m i)}
    (input : SP E (fun i ↦ (B i).input))
    (offset : SP E (fun i ↦ .integerVector (z i))) :
    SP E (fun i ↦ .integerVector ((B i).proj *ᵥ z i)) := by
  have proj : SP E (fun i ↦ .integerMatrix (B i).proj) :=
    PanelProof.residualCode (PanelProof.prodCode (B := fun i ↦ (B i).A)
      (D := fun i ↦ (B i).R) input.fst input.snd offset.len)
  exact proj.matrixVecZ offset

theorem pathsBits {A : ∀ i, Matrix (Fin (m i * 3)) (Fin (a i)) ℤ}
    (seed : Binary src (fun _ ↦ Seed.seed true))
    (size : Binary src (fun i ↦ .idx (m i)))
    (data : Binary src (fun i ↦ .integerMatrix (A i)ᵀ))
    (ok : ∀ i j, Legal (rows (A i) j)) :
    ∃ W : ∀ i, Fin (m i) → Placement (a i),
      Binary src (fun i ↦ .vec (m i) fun j ↦ .integerMatrix (pathMatrix (W i j))) ∧
      ∀ i j, Placed (rows (A i) j) (W i j) := by
  have run : Computes (binaryEnv src) (fun i y ↦
      ∃ p : Fin (m i) → Placement (a i),
        y = .vec (m i) (fun j ↦ .integerMatrix (pathMatrix (p j))) ∧
          ∀ j, Placed (rows (A i) j) (p j)) := by
    refine Reading.Core.chooseAct seed (size.pair data) fun _ h ↦ ?_
    obtain ⟨p,code,placed⟩ := pathList (A := A) h.fst h.snd ok
    exact ⟨_,code,fun i ↦ ⟨p i,rfl,placed i⟩⟩
  obtain ⟨_,out,h⟩ := run
  choose W enc okW using h
  exact ⟨W,actCongr out enc,okW⟩

end SiteProof
end GroupOptimization.GeneralDeltaIP.Terrain.Sorted
