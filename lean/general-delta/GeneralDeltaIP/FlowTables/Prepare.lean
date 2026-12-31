import GeneralDeltaIP.FlowTables.Batch
import GeneralDeltaIP.FlowTables.Sound
import GeneralDeltaIP.FlowTables.Target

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

private theorem inputCode {E : Env Ω}
    (masks : SP E (fun i ↦ Shore.masks (S i)))
    (paths : SP E (fun i ↦ Tables.paths (P i)))
    (rhs : SP E (fun i ↦ .integerVector (d i)))
    (out : SP E (fun i ↦ .vec (J i).n fun j ↦ (T i j).output (J i).L.e (x i j))) :
    SP E (fun i ↦ (model (J i) (P i) (T i) (x i) (d i)).input) := by
  refine rhs.both ((paths.len.vec ?_).both ((SiteProof.idxCode masks).both (paths.len.vec ?_)))
  · exact fun _ l j ↦ Wire.pathCode (P := fun i : Steps (fun i ↦ (J i).n) ↦ P i.1 i.2)
      ((paths.pull l).get (i := fun i ↦ i.2) j)
  intro _ l j
  let R := Steps fun i ↦ (J i).n
  exact menuCode (P := fun i : R ↦ P i.1 i.2) (T := fun i ↦ T i.1 i.2)
    (e := fun i ↦ (J i.1).L.e) (x := fun i ↦ x i.1 i.2)
    ((paths.pull l).get (i := fun i ↦ i.2) j) ((out.pull l).get (i := fun i ↦ i.2) j)

theorem prepare {y : Ω → Value}
    (arg : Binary src (fun i ↦ (J i).input (I i) (c i)))
    (data : Binary src y)
    (full : ∀ i, LinearIndependent ℚ (overQ (J i).T).row)
    (ord : ∀ i, (J i).L.m ≤ g)
    (supplied : ∀ i, Shore.supplied q (J i).n (Cap.rowSpace (J i).T) (y i)) :
    ∃ (t : Ω → ℕ) (U : ∀ i, Model (J i) (t i)), Binary src (fun i ↦ (U i).input) ∧
      ∀ i, (U i).Sound (I i) (c i) q := by
  unfold Shore.supplied at supplied
  choose S p D e f t F A valid using supplied
  have datum : Binary src (fun i ↦ Shore.data (S i) (D i) (F i) (A i)) := by
    refine data.congr fun i ↦ ?_
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,enc⟩ := valid i
    exact enc
  have space (i) : Cap.rowSpace (J i).T = (F i).space (A i) := by
    obtain ⟨_,_,_,_,_,_,_,_,_,eq,_⟩ := valid i
    exact eq
  have legal (i j) : Legal (rows (A i) j) := by
    obtain ⟨part,good,he,hm,sim,_,_,allowed,_⟩ := valid i
    exact ((layoutOf (S i) (D i) (e i) (F i) (A i) part good he hm sim allowed).2.2.1 j).1
  have size : Binary src (fun i ↦ .idx (J i).n) := Binary.map arg.fst datum.fst fun _ h ↦ h.len
  obtain ⟨P,paths,placed⟩ := SiteProof.pathsBits arg.fst size datum.snd.snd.snd.fst legal
  have bits := datum.snd.snd.snd.snd
  have parts : Binary src (fun i ↦ (reads (F i) (A i)).input) := by
    refine Binary.map arg.fst (size.pair bits) fun E h ↦ ?_
    exact (h.fst.vec fun G _ _ ↦ Run.no G).both
      ((h.snd.fst.both (Run.no E)).both (h.snd.snd.both (Run.no E)))
  obtain ⟨u,code,offset⟩ := Duo.targets (J := J) (I := I) (c := c)
    (A := fun i ↦ reads (F i) (A i)) full space arg parts
  have hp (i) : PadRows (S i) (D i) (F i) := by
    obtain ⟨part,_,he,hm,_⟩ := valid i
    obtain ⟨ρ,h⟩ := private_matrix part he hm
    exact fun j k ↦ ⟨_,h ⟨j,k⟩⟩
  let v (i) : Fin (f i) → ℤ := u i false
  let b i := gather (hp i) (v i)
  let d (i) : Fin (t i) → ℤ := u i true
  have rhs : Binary src (fun i ↦ .vec (J i).n fun j ↦ .integerVector (b i j)) :=
    Binary.map arg.fst (bits.fst.pair (datum.fst.pair (datum.snd.fst.pair (code false))))
      fun _ h ↦ gatherCode (u := v) hp h.fst h.snd.fst h.snd.snd.fst h.snd.snd.snd
  obtain ⟨T,x,enc,good⟩ := batch (J := J) (D := D) (b := b) (I := I) (c := c)
    arg datum.fst datum.snd.fst rhs (fun i ↦ (valid i).2.1) ord
  refine ⟨t,fun i ↦ model (J i) (P i) (T i) (x i) (d i),?_,fun i ↦ ?_⟩
  · refine Binary.map arg.fst (datum.fst.pair (paths.pair ((code true).pair enc))) fun _ h ↦ ?_
    exact inputCode (J := J) (S := S) (P := P) (d := d) (T := T) (x := x)
      h.fst h.snd.fst h.snd.snd.fst h.snd.snd.snd
  obtain ⟨part,ok,he,hm,_,_,pack,_⟩ := valid i
  exact sound part ok he hm (placed i) pack
    (targets part he hm (space i) (v i) (hp i) (fun z h ↦ offset i z h false)
      (fun z h ↦ offset i z h true)) (good i)

end Wire
end GroupOptimization.GeneralDeltaIP.Flow
