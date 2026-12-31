import GeneralDeltaIP.FlowTables.Local
import GeneralDeltaIP.FlowTables.MenuCode

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow

open Finset Matrix GroupSFM GroupSFM.Machine GroupConstrainedIP
open FlowPrivate Terminals ResiduePatterns
open scoped Classical

namespace Wire


open Gain PortMap Terrain.Sorted
open TrimodularIP.Margin Certificates

variable {Ω : Type} {src : Ω → Value} {g q : ℕ} {J : Ω → Base} {t f : Ω → ℕ}
  {S : ∀ i, Shore.Family (J i).n} {p : ∀ i, Fin (J i).n → ℕ}
  {D : ∀ i, Boards (Shore.Domain (S i)) (p i)}
  {P : ∀ i, Fin (J i).n → Terminals.Path (t i)}
  {I : ∀ i, Gain.Box (J i).n} {c : ∀ i, Fin (J i).n → ℤ}
  {b : ∀ i j, Fin (p i j) → ℤ} {d : ∀ i, Fin (t i) → ℤ}
  {T : ∀ i, Fin (J i).n → Menu (J i).L.G}
  {x : ∀ i j, Fin (T i j).size → Shore.Domain (S i) j → ℤ}

open SiteProof
open private restrictCode from GeneralDeltaIP.PanelSites.Sites

theorem batch (arg : Binary src (fun i ↦ (J i).input (I i) (c i)))
    (masks : Binary src (fun i ↦ Shore.masks (S i)))
    (blocks : Binary src (fun i ↦ Shore.blocks (S i) (D i)))
    (rhs : Binary src (fun i ↦ .vec (J i).n fun j ↦ .integerVector (b i j)))
    (ok : ∀ i j, (D i j).Valid) (ord : ∀ i, (J i).L.m ≤ g) :
    ∃ (T : ∀ i, Fin (J i).n → Menu (J i).L.G)
      (x : ∀ i j, Fin (T i j).size → Shore.Domain (S i) j → ℤ),
      Binary src (fun i ↦ .vec (J i).n fun j ↦ (T i j).output (J i).L.e (x i j)) ∧
      ∀ i, Good (J i) (D i) (b i) (I i) (c i) (T i) (x i) := by
  let n i := (J i).n
  let R := Steps n
  let key := Binary.arg (fun i : R ↦ src i.1) (fun i ↦ .idx i.2.val)
  have start := key.fst.seq (arg.fst.pull Sigma.fst)
  have lab := key.fst.seq (arg.snd.snd.snd.fst.pull Sigma.fst)
  have data := key.fst.seq ((masks.pair (blocks.pair rhs)).pull Sigma.fst)
  have costs := key.fst.seq (arg.snd.snd.snd.snd.pull Sigma.fst)
  let π (i : R) := Shore.label (S i.1) i.2
  have keys : Binary (fun i : R ↦ .pair (src i.1) (.idx i.2.val)) (fun i : R ↦ .vec (S i.1 i.2).card fun k ↦ .idx (π i k).val) :=
    Binary.map start (data.fst.pair key.snd) fun _ h ↦
      (idxCode (S := fun i : R ↦ S i.1) h.fst).get (i := fun i ↦ i.2) h.snd
  have boards : Binary (fun i : R ↦ .pair (src i.1) (.idx i.2.val)) (fun i : R ↦ PortChart.boardData (D i.1 i.2)) :=
    Binary.map start (data.snd.fst.pair key.snd) fun _ h ↦ h.fst.get (i := fun i ↦ i.2) h.snd
  have target : Binary (fun i : R ↦ .pair (src i.1) (.idx i.2.val)) (fun i : R ↦ .integerVector (b i.1 i.2)) :=
    Binary.map start (data.snd.snd.pair key.snd) fun _ h ↦ h.fst.get (i := fun i ↦ i.2) h.snd
  have fields : Binary (fun i : R ↦ .pair (src i.1) (.idx i.2.val)) (fun i : R ↦ .pair (box (S i.1) (I i.1) i.2).input
      (.integerVector (c i.1 ∘ π i))) := by
    refine Binary.map start (keys.pair costs) fun _ h ↦ ?_
    exact ((restrictCode (idx := π) (z := fun i : R ↦ (I i.1).lower) h.fst h.snd.fst.fst).both
      (restrictCode (idx := π) (z := fun i : R ↦ (I i.1).upper) h.fst h.snd.fst.snd)).both
      (restrictCode (idx := π) (z := fun i : R ↦ c i.1) h.fst h.snd.snd)
  have tags : Binary (fun i : R ↦ .pair (src i.1) (.idx i.2.val)) (fun i : R ↦ .labels (J i.1).L.e ((J i.1).L.γ ∘ π i)) := by
    refine Binary.map start (keys.pair lab) fun _ h ↦ h.fst.len.vec fun _ l j ↦ ?_
    exact (h.snd.snd.fst.pull l).get (i := fun i ↦ π i.1 i.2)
      ((h.fst.pull l).get (i := fun i ↦ i.2) j)
  obtain ⟨U,z,enc,good⟩ := privateTables (D := fun i : R ↦ D i.1 i.2) (g := g)
    (b := fun i ↦ b i.1 i.2) (I := fun i ↦ box (S i.1) (I i.1) i.2)
    (c := fun i ↦ c i.1 ∘ π i) (L := fun i ↦ (J i.1).L)
    (γ := fun i ↦ (J i.1).L.γ ∘ π i) (bitData_iff.mpr start) (bitData_iff.mpr boards)
    (bitData_iff.mpr target) (bitData_iff.mpr fields.fst) (bitData_iff.mpr fields.snd)
    (bitData_iff.mpr lab) (bitData_iff.mpr tags) (fun i ↦ ok i.1 i.2) (fun i ↦ ord i.1)
  have size : Binary src (fun i ↦ .idx (n i)) := Binary.map arg.fst masks fun _ h ↦ h.len
  exact ⟨fun i j ↦ U ⟨i,j⟩,fun i j ↦ z ⟨i,j⟩,Binary.tab size (bitData_iff.mp enc),
    fun i j ↦ good ⟨i,j⟩⟩

end Wire
end GroupOptimization.GeneralDeltaIP.Flow
