import GeneralDeltaIP.FlowTables.Prepare
import GeneralDeltaIP.FlowTables.Read
import GeneralDeltaIP.Preprocess.Results

/-! # From packed menu optimization to pricing the flow orientation -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow

open Finset Matrix GroupSFM GroupSFM.Machine GroupConstrainedIP
open FlowPrivate Terminals ResiduePatterns
open scoped Classical

namespace Wire


open Gain
open TrimodularIP.Margin Certificates

namespace Model

variable {Ω : Type} {src : Ω → Value} {g q : ℕ} {J : Ω → Base} {t : Ω → ℕ}
  {I : ∀ i, Gain.Box (J i).n} {c : ∀ i, Fin (J i).n → ℤ}
  {U : ∀ i, Model (J i) (t i)}
  {E : Env Ω} {j : ∀ i, Fin (bids (J i).n)}
  {yes : Ω → Prop} {x : ∀ i, Tables.Pick (U i).T}

theorem allBids (solve : TablePricing)
    (arg : Binary src (fun i ↦ (J i).input (I i) (c i)))
    (data : Binary src (fun i ↦ (U i).input))
    (ord : ∀ i, (J i).L.m ≤ g)
    (sound : ∀ i, (U i).Sound (I i) (c i) q)
    (pos : ∀ i, (U i).ready) :
    Procedure src (fun i ↦ (J i).optimal (I i) (c i)) := by
  let n i := bids (J i).n
  have size : Binary src (fun i ↦ .idx (n i)) :=
    Binary.map arg.fst data fun _ h ↦ Terrain.Sorted.Exc.radius (capCode (J := J) h.snd.fst.len)
  let key := Binary.arg (fun i : Steps n ↦ src i.1) (fun i ↦ .idx i.2.val)
  obtain ⟨yes,x,out,ha⟩ := one (J := fun i : Steps n ↦ J i.1) (U := fun i ↦ U i.1)
    (I := fun i ↦ I i.1) (c := fun i ↦ c i.1) (j := fun i ↦ i.2)
    (q := q) (g := g) solve (key.fst.seq (arg.pull Sigma.fst))
    (key.fst.seq (data.pull Sigma.fst)) key.snd (fun i ↦ ord i.1)
    (fun i ↦ (sound i.1).valid (pos i.1))
  let offers i := fun j : Fin (n i) ↦ (U i).report (yes ⟨i,j⟩) (x ⟨i,j⟩)
  have items : Binary src (fun i ↦ .vec (n i) (offers i)) := Binary.tab size out
  have best := Panel.bestCode (c := c) (v := offers) arg.fst arg.snd.snd.snd.snd.snd items
    (fun i j ↦ candidate _ _)
  exact best.mono fun i _ hb ↦ combine (sound i)
    (yes := fun j ↦ yes ⟨i,j⟩) (x := fun j ↦ x ⟨i,j⟩) (fun j ↦ ha ⟨i,j⟩) hb

theorem price (solve : TablePricing)
    (arg : Binary src (fun i ↦ (J i).input (I i) (c i)))
    (data : Binary src (fun i ↦ (U i).input))
    (ord : ∀ i, (J i).L.m ≤ g)
    (sound : ∀ i, (U i).Sound (I i) (c i) q) :
    Procedure src (fun i ↦ (J i).optimal (I i) (c i)) := by
  have test : Binary src (fun i ↦ .bit (decide (U i).ready)) := by
    refine Binary.map arg.fst data.snd.snd.snd fun _ h ↦ ?_
    refine (h.len.all (R := fun i j ↦ 0 < ((U i).T j).size) ?_).iff fun _ ↦ Iff.rfl
    exact fun F l j ↦ (Run.zero F).lt (((h.pull l).get (i := fun i ↦ i.2) j).fst.len)
  refine Procedure.branch (C := fun i ↦ (U i).ready) test ?_ ?_
  · let R := {i // (U i).ready}
    exact allBids (J := fun i : R ↦ J i.1) (U := fun i ↦ U i.1)
      (I := fun i ↦ I i.1) (c := fun i ↦ c i.1) (g := g) (q := q)
      solve (arg.pull Subtype.val) (data.pull Subtype.val) (fun i ↦ ord i.1)
      (fun i ↦ sound i.1) (fun i ↦ i.2)
  have no : Binary src (fun _ ↦ noResult) :=
    Binary.map arg.fst arg.fst fun E _ ↦ (Run.no E).both (Run.no E)
  refine (no.pull Subtype.val).result fun i ↦ .inl ⟨rfl,?_⟩
  rintro ⟨z,hz⟩
  obtain ⟨_,y,_⟩ := (sound i.1).cover z hz
  exact i.2 (fun j ↦ (y j).val.zero_le.trans_lt (y j).isLt)

end Model
end Wire

open Gain TrimodularIP.Margin

theorem fromTables : FromTables := by
  intro solve q C _ g
  apply Base.compile
  intro Ω J ready I c
  let src := fun i ↦ (J i).input (I i) (c i)
  have arg : Binary src src := Binary.arg _ _
  choose F y info using fun i ↦ (ready i).display
  have datum : Binary src y := (arg.snd.snd.fst.congr (fun i ↦ (info i).2.2.2)).snd
  have supplied (i) : Shore.supplied q (J i).n (Cap.rowSpace (J i).T) (y i) := by
    have eq : Cap.rowSpace (J i).T = (F i).space := (info i).2.1
    rw [eq]
    exact (info i).2.2.1
  obtain ⟨t,U,data,sound⟩ := Wire.prepare (J := J) (I := I) (c := c) (g := g)
    arg datum (fun i ↦ (ready i).full) (fun i ↦ (ready i).order) supplied
  exact Wire.Model.price (J := J) (U := U) (I := I) (c := c) (g := g) solve arg data
    (fun i ↦ (ready i).order) sound

end GroupOptimization.GeneralDeltaIP.Flow
