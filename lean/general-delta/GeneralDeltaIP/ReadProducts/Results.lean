import GeneralDeltaIP.ReadProducts.Join
import GeneralDeltaIP.FiberCode.Branch

/-! # Reading generators recursively from the two child encodings -/

namespace GroupOptimization.GeneralDeltaIP.Terminals

open Finset DisplayTree GroupSFM GroupSFM.Machine GroupConstrainedIP
open TrimodularIP.Margin TrimodularIP.Program Certificates
open scoped Classical

namespace ProductReader

variable {P : Gain.Encoding}

private def answer {n : ℕ} (L : Rational n) (y : Value) : Prop :=
  ∃ (r : ℕ) (A : Matrix (Fin r) (Fin n) ℤ), y = .integerMatrix A ∧ Cap.rowSpace A = L

private theorem collect {Ω : Type} {src : Ω → Value} {n : Ω → ℕ} {X : ∀ i, Rational (n i)}
    (run : Procedure src (fun i ↦ answer (X i))) :
    ∃ (r : Ω → ℕ) (A : ∀ i, Matrix (Fin (r i)) (Fin (n i)) ℤ),
      BitData src (fun i ↦ .integerMatrix (A i)) ∧ ∀ i, Cap.rowSpace (A i) = X i := by
  obtain ⟨y,code,ok⟩ := Procedure.iff_binary.mp run
  choose r A eq rows using ok
  exact ⟨r,A,bitData_iff.mpr (code.congr eq),rows⟩

theorem readLeaf (run : Readable P) : Readable (leaf P) := by
  intro Ω src n L z units dim data ok
  have seed := bitData_iff.mp units
  have size := bitData_iff.mp dim
  have raw := bitData_iff.mp data
  have test : Binary src (fun i ↦ .bit (decide (0 < n i))) :=
    Binary.map seed size fun E d ↦ (Run.zero E).lt d
  apply collect
  refine Procedure.branch test ?_ ?_
  · let π := fun i : {i // 0 < n i} ↦ i.val
    have live (i : {i // 0 < n i}) : ∃ v, P (n (π i)) (L (π i)) v ∧
        z (π i) = .pair (.bit false) v :=
      (ok (π i)).resolve_left fun h ↦ Nat.ne_of_gt i.property h.1
    choose v hv eq using live
    obtain ⟨r,A,code,space⟩ := run (z := v) (X := fun i ↦ L (π i))
      (bitData_iff.mpr (seed.pull π)) (bitData_iff.mpr (size.pull π))
      (bitData_iff.mpr ((raw.pull π).congr eq).snd) hv
    exact (bitData_iff.mp code).result fun i ↦ ⟨r i,A i,rfl,space i⟩
  let Z := fun i ↦ (0 : Matrix (Fin 0) (Fin (n i)) ℤ)
  have zero : Binary src (fun i ↦ .integerMatrix (Z i)) := by
    refine Binary.map seed size fun E d ↦ (Run.zero E).vec fun _ l _ ↦ ?_
    exact (d.pull l).vector fun F _ _ ↦ Run.zeroQ F
  refine (zero.pull Subtype.val).result fun i ↦ ⟨0,Z i.val,rfl,?_⟩
  have bot : L i.val = ⊥ := by
    refine eq_bot_iff.mpr fun x _ ↦ funext fun j ↦ ?_
    exact (i.property (Nat.zero_lt_of_lt j.isLt)).elim
  simp [bot,Z,Cap.rowSpace]

private structure Fork (P : Gain.Encoding) (h : ℕ) {n : ℕ} (L : Rational n) where
  X : Finset (Fin n)
  V : Rational X.card
  Y : Rational Xᶜ.card
  l : Value
  r : Value
  eq : L = assemble X V Y
  left : products P h _ V l
  right : products P h _ Y r

theorem readStep (run : Readable P) (h : ℕ) (ih : Readable (products P h)) :
    Readable (products P (h+1)) := by
  intro Ω src n L z units dim data ok
  have seed := bitData_iff.mp units
  have size := bitData_iff.mp dim
  have raw := bitData_iff.mp data
  let A := fun i ↦ {v : Value // leaf P _ (L i) (.pair (.bit false) v)}
  let B := fun i ↦ Fork P h (L i)
  apply collect
  refine Gain.tagged (A := A) (B := B) (fun _ v ↦ v.val)
    (fun _ w ↦ .pair (.mask w.X) (.pair w.l w.r)) raw ?_ ?_ ?_
  · intro i
    rcases ok i with leafOK | ⟨X,V,Y,l,r,eq,left,right,ans⟩
    · rcases leafOK with ⟨zero,eq⟩ | ⟨v,hv,eq⟩
      · exact .inl ⟨⟨.bit false,.inl ⟨zero,rfl⟩⟩,eq⟩
      exact .inl ⟨⟨v,.inr ⟨v,hv,rfl⟩⟩,eq⟩
    exact .inr ⟨⟨X,V,Y,l,r,eq,left,right⟩,ans⟩
  · intro Ξ π v code
    have no : Binary src (fun _ ↦ .bit false) := Act.bool seed.fst false
    obtain ⟨r,H,out,space⟩ := readLeaf run (X := fun i ↦ L (π i))
      (bitData_iff.mpr (seed.pull π)) (bitData_iff.mpr (size.pull π))
      (bitData_iff.mpr ((no.pull π).pair code)) (fun i ↦ (v i).property)
    exact (bitData_iff.mp out).result fun i ↦ ⟨r i,H i,rfl,space i⟩
  intro Ξ π w code
  have other : Binary (fun i ↦ src (π i)) (fun i ↦ .mask (w i).Xᶜ) := by
    refine Binary.map (seed.pull π) code.fst fun _ g ↦ g.len.mask fun _ l j ↦ ?_
    exact ((g.pull l).mem j).neg.iff fun _ ↦ Finset.mem_compl.symm
  have leftSize : Binary (fun i ↦ src (π i)) (fun i ↦ .idx (w i).X.card) :=
    Binary.map (seed.pull π) code.fst fun _ g ↦ g.card
  have rightSize : Binary (fun i ↦ src (π i)) (fun i ↦ .idx (w i).Xᶜ.card) :=
    Binary.map (seed.pull π) other fun _ g ↦ g.card
  have shared := bitData_iff.mpr (seed.pull π)
  obtain ⟨r,H,cH,sH⟩ := ih (X := fun i ↦ (w i).V) shared (bitData_iff.mpr leftSize)
    (bitData_iff.mpr code.snd.fst) (fun i ↦ (w i).left)
  obtain ⟨s,K,cK,sK⟩ := ih (X := fun i ↦ (w i).Y) shared (bitData_iff.mpr rightSize)
    (bitData_iff.mpr code.snd.snd) (fun i ↦ (w i).right)
  have out := Gain.stackCode (seed.pull π)
    (padCode (seed.pull π) code.fst (bitData_iff.mp cH))
    (padCode (seed.pull π) other (bitData_iff.mp cK))
  refine out.result fun i ↦ ⟨_,restore (w i).X (H i) (K i),rfl,?_⟩
  rw [restore_space,sH,sK]
  exact (w i).eq.symm

end ProductReader

theorem readProducts : ReadProducts := by
  intro P h run
  induction h with
  | zero => exact ProductReader.readLeaf run
  | succ h ih => exact ProductReader.readStep run h ih

end GroupOptimization.GeneralDeltaIP.Terminals
