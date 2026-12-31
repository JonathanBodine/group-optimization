import GeneralDeltaIP.FlowFixed.Relabel
import GeneralDeltaIP.FlowFixed.Marks

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Tables

open Finset Matrix GroupSFM GroupSFM.Machine GroupConstrainedIP
open FlowPrivate Terminals ResiduePatterns
open scoped Classical
open TrimodularIP.Margin Certificates

namespace Fixed

variable {Ω : Type} {src : Ω → Value} {g r : ℕ} {s n : Ω → ℕ}
    {G : Ω → Type} [∀ i, AddCommGroup (G i)]
    {e : ∀ i, Fin g ≃ G i} {target : ∀ i, G i}
    {A : ∀ i, Fin (s i) → Path (n i)} {T : ∀ i, Fin (s i) → Menu (G i)}
    {d : ∀ i, Fin (n i) → ℤ}

def good {n s : ℕ} {G : Type} [AddCommGroup G] (A : Fin s → Path n) (T : Fin s → Menu G)
    (d : Fin n → ℤ) (target : G) (v : Value) :=
  ∃ yes x, output T yes x = v ∧ answer A T d target yes x

abbrev All := ∀ (r : ℕ) {G : Type} [AddCommGroup G] {g : ℕ} (e : Fin g ≃ G), FixedPrice r e

theorem commonTable (solve : All)
    (seed : Binary src (fun _ ↦ Seed.seed true))
    (rhs : Binary src (fun i ↦ .groupIndex (e i) (target i)))
    (path : Binary src (fun i ↦ paths (A i)))
    (menu : Binary src (fun i ↦ menus (T i) (e i)))
    (dem : Binary src (fun i ↦ .integerVector (d i))) (ok : ∀ i, Valid (A i) (T i) r)
    (same : ∀ i j, sums (e i) = sums (e j)) :
    Procedure src (fun i ↦ good (A i) (T i) (d i) (target i)) := by
  cases isEmpty_or_nonempty Ω with
  | inl h => exact ⟨.divide,0,0,fun i ↦ (h.false i).elim⟩
  | inr h =>
    obtain ⟨j⟩ := h
    let iso i := transfer (e i) (e j) (same i j)
    have arg : Binary src (fun i ↦ menus (replace (iso i) ∘ T i) (e j)) :=
      menu.congr fun i ↦ (encoded (same i j) (T i)).symm
    have key : Binary src (fun i ↦ .groupIndex (e j) (iso i (target i))) :=
      rhs.congr fun i ↦ (index (same i j) (target i)).symm
    obtain ⟨yes,x,res,spec⟩ := solve r (e j) (A := A) (T := fun i ↦ replace (iso i) ∘ T i)
      (target := fun i ↦ iso i (target i)) (d := d) (bitData_iff.mpr seed)
      (bitData_iff.mpr key) (bitData_iff.mpr path) (bitData_iff.mpr arg)
      (bitData_iff.mpr dem) (fun i ↦ valid (iso i) (ok i))
    exact (bitData_iff.mp res).result fun i ↦
      ⟨yes i,x i,rfl,restore (T := T i) (iso i) (spec i)⟩

theorem commonSize (solve : All)
    (seed : Binary src (fun _ ↦ Seed.seed true))
    (table : Binary src (fun i ↦ .fixedTable (e i)))
    (rhs : Binary src (fun i ↦ .groupIndex (e i) (target i)))
    (path : Binary src (fun i ↦ paths (A i)))
    (menu : Binary src (fun i ↦ menus (T i) (e i)))
    (dem : Binary src (fun i ↦ .integerVector (d i))) (ok : ∀ i, Valid (A i) (T i) r) :
    Procedure src (fun i ↦ good (A i) (T i) (d i) (target i)) := by
  refine finiteProcedure (key := fun i ↦ sums (e i)) (fun u ↦ ?_) (fun u ↦ ?_)
  · refine Binary.map seed table fun D h ↦ ?_
    refine (Run.fixedAll (P := fun i j ↦ ∀ k, sums (e i) j k = u j k) fun j ↦
      Run.fixedAll fun k ↦ ?_).iff fun i ↦ by simp only [funext_iff]
    have row := h.get (i := fun _ ↦ j) (Run.const D j.val)
    exact ((row.get (i := fun _ ↦ k) (Run.const D k.val)).eq (Run.const D (u j k).val)).iff
      fun _ ↦ Fin.ext_iff.symm
  let R := {i // sums (e i) = u}
  exact commonTable (G := fun i : R ↦ G i.1) (e := fun i ↦ e i.1)
    (A := fun i ↦ A i.1) (T := fun i ↦ T i.1) (target := fun i ↦ target i.1)
    (d := fun i ↦ d i.1) solve (seed.pull Subtype.val) (rhs.pull Subtype.val)
    (path.pull Subtype.val) (menu.pull Subtype.val) (dem.pull Subtype.val)
    (fun i ↦ ok i.1) (fun i j ↦ i.2.trans j.2.symm)

theorem reindex {G : Type} [AddCommGroup G] {g m s : ℕ} (e : Fin m ≃ G) (eq : g = m)
    (T : Fin s → Menu G) (x : G) :
    let e' := (finCongr eq).trans e
    Value.fixedTable e = Value.fixedTable e' ∧
    Value.groupIndex e x = Value.groupIndex e' x ∧ menus T e = menus T e' := by
  subst g
  exact ⟨rfl,rfl,rfl⟩

end Fixed

theorem fromFixed : FromFixed := by
  intro solve r g Ω src n s p L A T d seed lab path menu dem ord ok
  have data := bitData_iff.mp lab
  have hs := bitData_iff.mp seed
  have price : Procedure src (fun i ↦ Fixed.good (A i) (T i) (d i) (L i).r) := by
    let order (i : Ω) : Fin (g+1) := ⟨(L i).m,Nat.lt_succ_of_le (ord i)⟩
    refine finiteProcedure (key := order) (fun a ↦ ?_) (fun a ↦ ?_)
    · refine Binary.map hs data.fst fun E h ↦ ?_
      exact (h.len.eq (Run.const E a.val)).iff fun i ↦ ⟨fun h ↦ Fin.ext h,fun h ↦ congrArg Fin.val h⟩
    let R := {i // order i = a}
    have eq (i : R) : a.val = (L i.1).m := congrArg Fin.val i.2.symm
    let e (i : R) := (finCongr (eq i)).trans (L i.1).e
    have cast (i : R) := Fixed.reindex (L i.1).e (eq i) (T i.1) (L i.1).r
    exact Fixed.commonSize (G := fun i : R ↦ (L i.1).G) (e := e)
      (A := fun i ↦ A i.1) (T := fun i ↦ T i.1) (target := fun i ↦ (L i.1).r)
      (d := fun i ↦ d i.1) solve (hs.pull Subtype.val)
      ((data.fst.pull Subtype.val).congr fun i ↦ (cast i).1)
      ((data.snd.snd.pull Subtype.val).congr fun i ↦ (cast i).2.1)
      ((bitData_iff.mp path).pull Subtype.val)
      (((bitData_iff.mp menu).pull Subtype.val).congr fun i ↦ (cast i).2.2)
      ((bitData_iff.mp dem).pull Subtype.val) (fun i ↦ ok i.1)
  obtain ⟨v,code,hv⟩ := Procedure.iff_binary.mp price
  choose yes x h using hv
  exact ⟨yes,x,bitData_iff.mpr (code.congr fun i ↦ (h i).1.symm),fun i ↦ (h i).2⟩

end GroupOptimization.GeneralDeltaIP.Flow.Tables
