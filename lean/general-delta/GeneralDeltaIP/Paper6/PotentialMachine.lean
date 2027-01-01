import GeneralDeltaIP.Paper6.PotentialRead
import GeneralDeltaIP.Paper6.PotentialLists

/-! # A label-independent binary program on a box with unary radius -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Potential

open Finset Matrix Stable Stable.Box
open Stable.Clause (Literal)
open GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

open TrimodularIP.Margin

variable {Ω : Type} {src : Ω → Value} {n m : Ω → ℕ}
    {C : ∀ i, Stable.Box.System (Fin (n i))}
    {w : ∀ i, Fin (n i) → ℤ} {r : ℕ}

theorem batch {X : ∀ i, Fin (m i) → Candidates (n i)}
    (seed : Binary src (fun _ ↦ Seed.seed true))
    (count : Binary src (fun i ↦ .idx (m i)))
    (rows : Binary (fun i : Steps m ↦ .pair (src i.1) (.idx i.2.val))
      (fun i ↦ encode (X i.1 i.2))) :
    Binary src (fun i ↦ encode (List.ofFn (X i)).flatten) := by
  have data := count.tab (v := fun i j ↦ encode (X i j)) rows
  have l : Binary src (fun i ↦ .list (.list Result.encode) (List.ofFn (X i))) := by
    refine data.congr fun i ↦ ?_
    refine Value.vec_eq List.length_ofFn.symm fun j k hk ↦ ?_
    rw [List.get_eq_getElem,List.getElem_ofFn]
    rw [show j = ⟨k.val,_⟩ from Fin.ext hk]
    rfl
  exact Binary.map seed l fun _ v ↦ v.flattenList

def smallInput {n : ℕ} (C : Stable.Box.System (Fin n)) (w : Fin n → ℤ) : Value :=
  .pair (.pair (.idx 1) (.rat 1)) (.pair (data C) (.integerVector w))

theorem one (g d : ℕ) {b : ∀ i, Literal (Fin (n i)) → ℤ}
    (arg : Binary src (fun i ↦ smallInput (C i) (w i)))
    (lim : Binary src (fun i ↦ (Numbering.fin (n i)).node.weights (b i)))
    (pack : ∀ i, Clause.Packing (signs (C i)) r) :
    ∃ (t : ∀ i, Fin (n i) → ℤ) (X : ∀ i, Candidates (n i)),
      (∀ i, (∃ x, region (C i) (b i) x) → best (C i) (b i) (tilt (C i).k (w i)) (grid (t i))) ∧
      (∀ i, Includes g d (C i) (w i) (t i) (X i)) ∧ Binary src (fun i ↦ encode (X i)) := by
  have prices := Binary.map arg.fst arg fun _ h ↦
    tiltCode (k := fun i ↦ (C i).k) (w := w) h.snd.fst.fst h.snd.snd
  obtain ⟨t,opt,out⟩ := gridCode (C := C) (d := b) arg.fst arg.snd.fst lim prices
    (fun i ↦ (gridDigits _ _).1)
  obtain ⟨X,ok,data⟩ := menu g d (w := w) (C := C) arg.fst arg.snd.fst arg.snd.snd out pack
  exact ⟨t,X,opt,ok,data⟩

theorem catalogue (g d : ℕ)
    (arg : Binary src (fun i ↦ smallInput (C i) (w i)))
    (pack : ∀ i, Clause.Packing (signs (C i)) r) :
    ∃ X : ∀ i, Candidates (n i), (∀ i, Captures g d (C i) (w i) (X i)) ∧
      Binary src (fun i ↦ encode (X i)) := by
  obtain ⟨K,pin⟩ := PolyHit.polynomialHits g d
  have dim : Binary src (fun i ↦ .idx (n i)) := Binary.map arg.fst arg.snd.snd fun _ d ↦ d.len
  obtain ⟨m,b,enum,data⟩ := guessCode (C := C) K arg.fst dim arg.snd.fst
  have count : Binary src (fun i ↦ .idx (m i)) := Binary.map arg.fst data fun _ h ↦ h.len
  let key := Binary.arg (fun i : Steps m ↦ src i.1) (fun i ↦ .idx i.2.val)
  have base := key.fst.seq (arg.pull Sigma.fst)
  have items := key.fst.seq (data.pull Sigma.fst)
  have item := Binary.map base.fst (items.pair key.snd)
    (z := fun i ↦ (Numbering.fin (n i.1)).node.weights (b i.1 i.2))
    fun _ h ↦ h.fst.get (i := fun i ↦ i.2) h.snd
  obtain ⟨t,Y,opt,ok,code⟩ := one (Ω := Steps m) (src := fun i ↦ .pair (src i.1) (.idx i.2.val)) (n := fun i ↦ n i.1) (r := r) g d (b := fun i : Steps m ↦ b i.1 i.2)
    (C := fun i : Steps m ↦ C i.1) (w := fun i : Steps m ↦ w i.1) base item (fun i ↦ pack i.1)
  let v := fun i j ↦ Y ⟨i,j⟩
  exact ⟨fun i ↦ (List.ofFn (v i)).flatten,fun i ↦
    combine (K := K) (m := m i) (C := C i) (w := w i) (b := b i) (t := fun j ↦ t ⟨i,j⟩) (v := v i) pin
      (enum i) (fun j ↦ opt ⟨i,j⟩) (fun j ↦ ok ⟨i,j⟩),
    batch (n := n) (m := m) (X := v) arg.fst count code⟩

end GroupOptimization.GeneralDeltaIP.Paper.S6.Potential
