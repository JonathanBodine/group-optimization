import GroupOptimization.DeltaModularIP.Shared.Stable.LabelRec

/-! # Selecting the highest-value successful rounding branch -/

namespace GroupOptimization.DeltaModularIP.Shared.Stable.Box

open Finset Matrix GroupSFM.Machine TrimodularIP.Margin
open scoped Classical

private theorem winner {n m : ℕ} (w : Fin n → ℤ) (v : Fin m → Result n)
    (live : ∃ j, (v j).ok) : ∃ j, ∀ k, above w (v j) (v k) := by
  have ne : (univ.filter fun j ↦ (v j).ok).Nonempty := by
    obtain ⟨j, valid⟩ := live
    exact ⟨j, mem_filter.mpr ⟨mem_univ _, valid⟩⟩
  obtain ⟨j, hj, best⟩ := exists_max_image _ (fun k ↦ w ⬝ᵥ (v k).x) ne
  exact ⟨j, fun k ok ↦ ⟨(mem_filter.mp hj).2, best k (mem_filter.mpr ⟨mem_univ _, ok⟩)⟩⟩

variable {Ω : Type} {src : Ω → Value} {n m : Ω → ℕ} {w : ∀ i, Fin (n i) → ℤ}
    {v : ∀ i, Fin (m i) → Result (n i)}

private theorem scoreCode {E : Env Ω} {x : ∀ i, Fin (n i) → ℤ}
    (weights : SP E (fun i ↦ .integerVector (w i)))
    (point : SP E (fun i ↦ .integerVector (x i))) :
    SP E (fun i ↦ .rat (w i ⬝ᵥ x i : ℤ)) :=
  (weights.dot point).congr fun _ ↦ by simp [dotProduct]

private theorem aboveCode {E : Env Ω} {x y : ∀ i, Result (n i)}
    (weights : SP E (fun i ↦ .integerVector (w i)))
    (left : SP E (fun i ↦ (x i).encode))
    (right : SP E (fun i ↦ (y i).encode)) :
    SP E (fun i ↦ .bit (decide (above (w i) (x i) (y i)))) := by
  have le := (scoreCode weights right.snd).leQ (scoreCode weights left.snd)
  exact (right.fst.imp (left.fst.conj le)).iff fun _ ↦ by simp only [above, succeeds, Int.cast_le]

private theorem winnerCode {E : Env Ω}
    (weights : SP E (fun i ↦ .integerVector (w i)))
    (data : SP E (fun i ↦ results (v i)))
    (live : ∀ i, ∃ j, (v i j).ok) :
    SP E (fun i ↦ (v i (pick (winner (w i) (v i) (live i)))).encode) := by
  have idx := data.len.selectIndex (R := fun i j ↦ ∀ k, above (w i) (v i j) (v i k))
    (fun i ↦ winner (w i) (v i) (live i)) ?_
  · exact data.get idx
  intro _ l j
  have entry := (data.pull l).get (i := fun i ↦ i.2) j
  refine (data.len.pull l).all (R := fun i k ↦ above (w i.1) (v i.1 i.2) (v i.1 k))
    fun _ r k ↦ ?_
  exact aboveCode (weights.pull (r.trans l)) (entry.pull r)
    ((data.pull (r.trans l)).get (i := fun i ↦ i.2) k)

theorem firstCode (seed : Binary src (fun _ ↦ Seed.seed true))
    (weights : Binary src (fun i ↦ .integerVector (w i)))
    (data : Binary src (fun i ↦ results (v i))) :
    ∃ a : ∀ i, Result (n i), (∀ i, first (w i) (v i) (a i)) ∧
      Binary src (fun i ↦ (a i).encode) := by
  let live := fun i ↦ ∃ j, (v i j).ok
  let a := fun i ↦ if h : live i then v i (pick (winner (w i) (v i) h)) else ⟨False, 0⟩
  refine ⟨a, ?_, ?_⟩
  · intro i
    unfold a
    split
    · next h => exact ⟨fun _ ↦ ⟨_, rfl⟩, pick_spec (winner (w i) (v i) h)⟩
    · next h => exact ⟨fun bad ↦ bad.elim, fun j ok ↦ (h ⟨j, ok⟩).elim⟩
  have test : Binary src (fun i ↦ .bit (decide (live i))) := by
    refine Binary.map seed data fun _ h ↦ ?_
    exact h.len.any (R := fun i j ↦ (v i j).ok)
      fun _ l j ↦ ((h.pull l).get (i := fun i ↦ i.2) j).fst
  refine Binary.split (C := live) test ?_ ?_
  · let π := Subtype.val (p := live)
    refine Binary.map (seed.pull π) ((weights.pair data).pull π) fun _ h ↦ ?_
    exact (winnerCode h.fst h.snd (fun i ↦ i.property)).congr fun i ↦ by
      unfold a
      rw [dite_eq_left i.property]
  · let π := Subtype.val (p := fun i ↦ ¬ live i)
    refine Binary.map (seed.pull π) (weights.pull π) fun E h ↦ ?_
    have zero : SP E (fun i ↦ Value.integerVector (0 : Fin (n (π i)) → ℤ)) :=
      h.len.vector fun D _ _ ↦ (Run.zeroQ D).congr fun _ ↦ by simp
    exact ((Run.no E).both zero).congr fun i ↦ by
      unfold a
      rw [dite_eq_right i.property]
      simp [Result.encode]

end GroupOptimization.DeltaModularIP.Shared.Stable.Box

/-! # Scanning the bounded guesses and choosing a valid maximum -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Stable.Box

open Finset
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP TrimodularIP.Margin
open Clause (Literal)

variable {Ω : Type} {src : Ω → Value} {n m : Ω → ℕ} {C : ∀ i, System (Fin (n i))}
    {t w : ∀ i, Fin (n i) → ℤ} {L : ∀ i, Labelling.{0} (n i)} {g r : ℕ}

theorem optimize (arg : Binary src (fun i ↦ input (C i) (w i) (L i)))
    (size : ∀ i, (L i).m ≤ g) (pack : ∀ i, Clause.Packing (signs (C i)) r) :
    ∃ a : ∀ i, Result (n i), (∀ i, correct (C i) (w i) (L i) (a i)) ∧
      Binary src (fun i ↦ (a i).encode) := by
  have dim : Binary src (fun i ↦ .idx (n i)) :=
    Binary.map arg.fst arg.snd.snd.fst fun _ d ↦ d.len
  obtain ⟨m,d,enum,data⟩ := guessCode (C := C) (12 * (g-1)) arg.fst dim arg.snd.fst
  have count : Binary src (fun i ↦ .idx (m i)) := Binary.map arg.fst data fun _ h ↦ h.len
  let key := Binary.arg (fun i : Steps m ↦ src i.1) (fun i ↦ .idx i.2.val)
  have base := key.fst.seq (arg.pull Sigma.fst)
  have items := key.fst.seq (data.pull Sigma.fst)
  have item := Binary.map base.fst (items.pair key.snd)
    (z := fun i ↦ (Numbering.fin (n i.1)).node.weights (d i.1 i.2))
    fun _ h ↦ h.fst.get (i := fun i ↦ i.2) h.snd
  obtain ⟨t,b,opt,ok,code⟩ := one (d := fun i : Steps m ↦ d i.1 i.2)
    base item (fun i ↦ size i.1) (fun i ↦ pack i.1)
  let v := fun i (j : Fin (m i)) ↦ b ⟨i,j⟩
  have table : Binary src (fun i ↦ results (v i)) := Binary.tab count code
  obtain ⟨a,win,out⟩ := firstCode (v := v) (w := w) arg.fst arg.snd.snd.fst table
  exact ⟨a,fun i ↦ finalize _ _ _ _ (d i) (fun j ↦ t ⟨i,j⟩) (v i) (a i)
    (size i) (enum i) (fun j ↦ opt ⟨i,j⟩) (fun j ↦ ok ⟨i,j⟩) (win i),out⟩

end GroupOptimization.DeltaModularIP.Shared.Stable.Box

end

/-! # Optimizing a bounded signed potential with a prescribed label -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Stable.Box

open Finset
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP TrimodularIP.Margin

private structure Case (g r : ℕ) where
  n : ℕ
  C : System (Fin n)
  w : Fin n → ℤ
  L : Labelling.{0} n
  order : L.m ≤ g
  pack : Clause.Packing (signs C) r

theorem pricing :
    open Matrix in
    ∀ g r : ℕ, ∃ (q : ICode) (d e : ℕ),
      ∀ {n : ℕ} (C : System (Fin n)) (w : Fin n → ℤ) (L : Labelling.{0} n),
        L.m ≤ g → Clause.Packing (signs C) r →
        let x := input C w L
        Runs q d e (Gain.cost x) x fun out ↦ ∃ a, correct C w L a ∧ out = a.encode := by
  intro g r
  by_contra bad
  let D := ICode × ℕ × ℕ
  let req := fun i : Case g r ↦ input i.C i.w i.L
  let acc := fun (i : Case g r) (out : Value) ↦ ∃ a, correct i.C i.w i.L a ∧
    out = a.encode
  have miss (p : D) : ∃ i : Case g r,
      ¬ Runs p.1 p.2.1 p.2.2 (Gain.cost (req i)) (req i) (acc i) := by
    by_contra h
    exact bad ⟨p.1,p.2.1,p.2.2,fun {n} C w L order pack ↦
      not_not.mp fun no ↦ h ⟨⟨n,C,w,L,order,pack⟩,no⟩⟩
  choose f hf using miss
  let src := fun i ↦ req (f i)
  have arg : Binary src src := Binary.arg _ _
  obtain ⟨a,ok,code⟩ := optimize (Ω := D) (src := src) (n := fun i ↦ (f i).n)
    (C := fun i ↦ (f i).C) (L := fun i ↦ (f i).L) (w := fun i ↦ (f i).w)
    arg (fun i ↦ (f i).order) (fun i ↦ (f i).pack)
  obtain ⟨q,d,e,run⟩ := code.finish
  let i : D := (q,d,e)
  obtain ⟨t,v,he,hn,ht,hb,hv⟩ := run i
  exact hf i ⟨t,v,he,hn,ht,hb,a i,ok i,hv⟩

end GroupOptimization.DeltaModularIP.Shared.Stable.Box

end
