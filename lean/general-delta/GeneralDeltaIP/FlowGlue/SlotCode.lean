import GeneralDeltaIP.FlowGlue.Batch

/-! # Computing the signed unit vectors of the numbered slots -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Tables.Glue

open Finset Matrix GroupSFM GroupSFM.Machine FlowPrivate Terminals ResiduePatterns
open FlowScalar Cone Terrain.Sorted.Farm
open scoped Classical
open GroupConstrainedIP Certificates TrimodularIP.Margin
open private addressCode locate from GeneralDeltaIP.FarmLP.Numbering

variable {Ω : Type} {src : Ω → Value} {F : Env Ω} {n s p : Ω → ℕ}
    {D : ∀ i, Fin (s i) → Gadget} {A : ∀ i, Fin (s i) → Path (n i)}
    {L : ∀ i, Labelling.{0} (p i)} {T : ∀ i, Fin (s i) → Menu (L i).G}
    {j : ∀ i, Fin (s i)} {d : ∀ i, Fin (n i) → ℤ}

theorem extendCode (h : SP F (fun i ↦ data (D i)))
    (hd : SP F (fun i ↦ .integerVector (d i))) :
    SP F (fun i ↦ .integerVector (extend (D i) (d i))) := by
  refine fullCode (n := n) (fun i u ↦ .rat ((Sum.elim (d i) (fun _ ↦ (0:ℤ)) u : ℤ) : ℚ))
    (sizesCode h) hd (h.len.vec fun _ l j ↦ ?_)
  refine ((sizesCode h).pull l |>.get (i := fun i ↦ i.2) j).vec fun K _ _ ↦ ?_
  exact (Run.zeroQ K).congr fun _ ↦ by simp

theorem privateCode {k : ∀ i, Fin (sizes (D i) (j i))}
    (num : SP F (fun i ↦ .idx (n i))) (h : SP F (fun i ↦ data (D i)))
    (hj : SP F (fun i ↦ .idx (j i).val)) (hk : SP F (fun i ↦ .idx (k i).val)) :
    SP F (fun i ↦ .integerVector (atom (priv (n i) (D i) (j i) (k i),true))) := by
  have key : SP F (fun i ↦ .idx (priv (n i) (D i) (j i) (k i)).val) :=
    num.add (addressCode (sizesCode h) hj hk)
  refine (lenCode num h).vector fun K l v ↦ ?_
  refine ((v.eqFin (key.pull l)).ite (Run.oneQ K) (Run.zeroQ K)).congr fun i ↦ ?_
  simp [atom,sgn,apply_ite Value.rat]

theorem noneCode {a : ∀ i, Option (Stable.Clause.Literal (Fin (n i)))}
    (h : SP F (fun i ↦ .integerVector (pin (a i)))) :
    SP F (fun i ↦ .bit (decide (a i = none))) := by
  refine (h.len.all (R := fun i v ↦ pin (a i) v = 0) ?_).iff fun i ↦ ?_
  · intro K l v
    exact (((h.pull l).entry v).eqQ (Run.zeroQ K)).iff fun _ ↦ by simp
  cases a i with
  | none => simp [Terminals.pin]
  | some a =>
    rcases a with ⟨v,b⟩
    have ne : pin (some (v,b)) v ≠ 0 := by cases b <;> simp [Terminals.pin,Gain.Reading.unit,Stable.Box.act]
    simp only [Option.some_ne_none,iff_false]
    exact fun e ↦ ne (e v)

theorem public_eq {n s : ℕ} (D : Fin s → Gadget) (v : Fin n) (b : Bool) :
    extend D (pin (some (v,b))) = atom (pub D v,b) := by
  funext w
  obtain ⟨u,rfl⟩ := (full n (sizes D)).e.symm.surjective w
  cases u <;> simp [extend,atom,sgn,pub,Terminals.pin,Gain.Reading.unit,Stable.Box.act]

theorem placeCode {k : Ω → Fin 3}
    (num : SP F (fun i ↦ .idx (n i))) (h : SP F (fun i ↦ data (D i)))
    (ha : SP F (fun i ↦ paths (A i))) (hj : SP F (fun i ↦ .idx (j i).val))
    (hk : SP F (fun i ↦ .idx (k i).val)) :
    SP F (fun i ↦ .integerVector (atom (place (A i) (D i) (j i) (k i)))) := by
  have row : SP F (fun i ↦ .integerVector (pin (A i (j i) (k i)))) :=
    (ha.get hj).line hk
  have alt := privateCode (k := fun i ↦ (k i).castAdd (D i (j i)).n) num h hj hk
  refine ((noneCode row).ite alt (extendCode h row)).congr fun i ↦ ?_
  cases he : A i (j i) (k i) with
  | none => simp [place,he]
  | some a => rcases a with ⟨v,b⟩; simp [place,he,public_eq]

theorem slotCode (num : SP F (fun i ↦ .idx (n i))) (h : SP F (fun i ↦ data (D i)))
    (ha : SP F (fun i ↦ paths (A i))) (hj : SP F (fun i ↦ .idx (j i).val)) :
    SP F (fun i ↦ .vec (3+(D i (j i)).n) fun k ↦
      .integerVector (atom (slot (A i) (D i) (j i) k))) := by
  have left : SP F (fun i ↦ .vec 3 fun k ↦
      .integerVector (atom (place (A i) (D i) (j i) k))) :=
    (Run.const F 3).vec fun _ l k ↦ placeCode (num.pull l) (h.pull l) (ha.pull l) (hj.pull l) k
  have right : SP F (fun i ↦ .vec (D i (j i)).n fun k ↦
      .integerVector (atom (priv (n i) (D i) (j i) (k.natAdd 3),true))) :=
    (h.get hj).fst.vec fun K l k ↦ privateCode (k := fun i ↦ i.2.natAdd 3)
      (num.pull l) (h.pull l) (hj.pull l) ((Run.const K 3).add k)
  refine (left.appendArray right).congr fun i ↦ congrArg (Value.vec _) ?_
  funext k
  induction k using Fin.addCases <;> simp

end GroupOptimization.GeneralDeltaIP.Flow.Tables.Glue
