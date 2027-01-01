import GeneralDeltaIP.Paper6.StableCut

/-! # Collecting every stable-set proposal and all of its recursion leaves -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Shelf

open Finset Stable Stable.Polynomial GroupSFM GroupSFM.Machine TrimodularIP.Margin
open Stable.Labelled (agrees matchesPrice sound)
open scoped Classical

variable {Ω : Type} {src : Ω → Value} {n m : Ω → ℕ}
    {G : ∀ i, Stable.Graph (Fin (n i))} {A : ∀ i, Finset (Fin (n i))}
    {w : ∀ i, Fin (n i) → ℤ} {r g d : ℕ}

private theorem batch {X : ∀ i, Fin (m i) → Sets (n i)}
    (seed : Binary src (fun _ ↦ Seed.seed true))
    (count : Binary src (fun i ↦ .idx (m i)))
    (rows : Binary (fun i : Steps m ↦ .pair (src i.1) (.idx i.2.val))
      (fun i ↦ enc (X i.1 i.2))) :
    Binary src (fun i ↦ enc (List.ofFn (X i)).flatten) := by
  have data := count.tab (v := fun i j ↦ enc (X i j)) rows
  have l : Binary src (fun i ↦ .list (.list (Numbering.fin (n i)).bits) (List.ofFn (X i))) := by
    refine data.congr fun i ↦ ?_
    refine Value.vec_eq List.length_ofFn.symm fun j k hk ↦ ?_
    rw [List.get_eq_getElem,List.getElem_ofFn]
    rw [show j = ⟨k.val,_⟩ from Fin.ext hk]
    rfl
  exact Binary.map seed l fun _ v ↦ v.flattenList

private theorem memBatch {n m : ℕ} {X : Fin m → Sets n} {Y : Finset (Fin n)}
    (j : Fin m) (h : Y ∈ X j) : Y ∈ (List.ofFn X).flatten :=
  List.mem_flatten.mpr ⟨_,List.mem_ofFn.mpr ⟨j,rfl⟩,h⟩

private theorem proposal (h : CutSearch g d r) {p : ∀ i, Proposal (Fin (n i))}
    (arg : Binary src (fun i ↦ Stable.input (G i) (A i) (w i)))
    (data : Binary src (fun i ↦ (p i).encode (Numbering.fin (n i))))
    (pack : ∀ i, Pack (G i) (A i) r) :
    ∃ X : ∀ i, Sets (n i),
      (∀ i, Includes g d (G i) (A i) (w i) (matchesPrice (G i) (A i) (p i)) (X i)) ∧
      Binary src (fun i ↦ enc (X i)) := by
  obtain ⟨k,a,leg,hit,cutsData⟩ := cuts r (L := fun _ _ ↦ True) arg data.snd pack
  have count : Binary src (fun i ↦ .idx (k i)) := Binary.map arg.fst cutsData fun _ x ↦ x.len
  have key := Binary.arg (fun i : Steps k ↦ src i.1) (fun i ↦ .idx i.2.val)
  have base := key.fst.seq (arg.pull Sigma.fst)
  have items := key.fst.seq (cutsData.pull Sigma.fst)
  have item := Binary.map base.fst (items.pair key.snd)
    (z := fun i ↦ (a i.1 i.2).encode (Numbering.fin (n i.1)))
    fun _ x ↦ x.fst.get (i := fun i ↦ i.2) x.snd
  obtain ⟨Y,ok,out⟩ := h base item (fun i ↦ pack i.1) (fun i ↦ leg i.1 i.2)
  let X := fun i j ↦ Y ⟨i,j⟩
  refine ⟨fun i ↦ (p i).set :: (List.ofFn (X i)).flatten,?_,?_⟩
  · intro i H add fin l S sz deg win matched
    rcases matched with eq | good
    · exact List.mem_cons.mpr (.inl eq.symm)
    obtain ⟨j,hj⟩ := hit i S ⟨win.1,win.2.1,trivial⟩ good
    exact List.mem_cons.mpr (.inr (memBatch j (ok ⟨i,j⟩ l S sz deg win hj)))
  have list := batch (X := X) arg.fst count out
  refine Binary.map arg.fst (data.fst.pair list) fun _ x ↦ ?_
  have one := x.fst.singleton (a := fun i ↦ (p i).set) (e := fun i ↦ (Numbering.fin (n i)).bits)
  exact one.append x.snd

theorem collect (h : CutSearch g d r) : Search g d r := by
  intro Ω src n G A w arg pack
  obtain ⟨k,p,find,data⟩ := Polynomial.findCode g d r (w := w) arg pack
  have count : Binary src (fun i ↦ .idx (k i)) := Binary.map arg.fst data fun _ x ↦ x.len
  have key := Binary.arg (fun i : Steps k ↦ src i.1) (fun i ↦ .idx i.2.val)
  have base := key.fst.seq (arg.pull Sigma.fst)
  have items := key.fst.seq (data.pull Sigma.fst)
  have item := Binary.map base.fst (items.pair key.snd)
    (z := fun i ↦ (p i.1 i.2).encode (Numbering.fin (n i.1)))
    fun _ x ↦ x.fst.get (i := fun i ↦ i.2) x.snd
  obtain ⟨Y,ok,out⟩ := proposal h base item (fun i ↦ pack i.1)
  let X := fun i j ↦ Y ⟨i,j⟩
  refine ⟨fun i ↦ (List.ofFn (X i)).flatten,?_,batch (X := X) arg.fst count out⟩
  intro i H add fin l S sz deg win _
  obtain ⟨j,hj⟩ := find i l S sz deg win
  exact memBatch j (ok ⟨i,j⟩ l S sz deg win hj)

theorem search (g d r : ℕ) : Search g d r := by
  induction r with
  | zero => exact collect (cutZero g d)
  | succ r ih => exact collect (cutNext ih)

private def legal {n : ℕ} (G : Stable.Graph (Fin n)) (A Y : Finset (Fin n)) :=
  if Y ⊆ A ∧ Stable.Independent G Y then Y else ∅

theorem legalize {X : ∀ i, Sets (n i)}
    (arg : Binary src (fun i ↦ Stable.input (G i) (A i) (w i)))
    (hit : ∀ i, Includes g d (G i) (A i) (w i) (fun _ ↦ True) (X i))
    (data : Binary src (fun i ↦ enc (X i))) :
    ∃ Y : ∀ i, Sets (n i),
      (∀ i, Includes g d (G i) (A i) (w i) (fun _ ↦ True) (Y i)) ∧
      (∀ i S, S ∈ Y i → S ⊆ A i ∧ Stable.Independent (G i) S) ∧
      Binary src (fun i ↦ enc (Y i)) := by
  refine ⟨fun i ↦ (X i).map (legal (G i) (A i)),?_,?_,?_⟩
  · intro i H add fin l S sz deg win _
    exact List.mem_map.mpr ⟨S,hit i l S sz deg win trivial,ite_eq_left ⟨win.1,win.2.1⟩⟩
  · intro i S h
    obtain ⟨Y,_,rfl⟩ := List.mem_map.mp h
    unfold legal
    split
    · assumption
    exact ⟨empty_subset _,fun _ h ↦ (notMem_empty _ h).elim⟩
  refine Binary.map arg.fst (arg.pair data) fun _ x ↦ ?_
  refine x.snd.listMap (f := fun i ↦ legal (G i) (A i))
    (d := fun i ↦ (Numbering.fin (n i)).bits) fun D l y ↦ ?_
  have v := x.fst.pull l
  have valid := (subsetCode y v.snd.snd.fst).conj (independentCode v.snd.fst y)
  have empty : SP D (fun i ↦ (Numbering.fin (n i.1)).bits ∅) := by
    simp_rw [bits_mask]
    exact y.len.mask fun F _ _ ↦ (Run.no F).congr fun _ ↦ by
      simp
      exact notMem_empty _
  refine (valid.ite y empty).congr fun i ↦ ?_
  unfold legal
  split <;> rfl

end GroupOptimization.GeneralDeltaIP.Paper.S6.Shelf
