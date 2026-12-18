import GroupOptimization.GroupConstrainedIP.Lemmas.Columns.Inserting

namespace GroupOptimization

open Polyhedra Matrix

theorem IP.evaluate_eq_dot {n : ℕ} (c : Vec ℚ n) (x : Vec ℤ n) :
    evaluate c x = c ⬝ᵥ (fun j ↦ (x j : ℚ)) := by
  simp [evaluate, dotProduct, zsmul_eq_mul, mul_comm]

namespace GroupSFM
open IP

noncomputable instance Labelling.eqDec {n : ℕ} (L : Labelling.{0} n) :
    DecidableEq L.G := Classical.typeDecidableEq _

namespace Machine

def Value.window {n : ℕ} (W : Window n) := pair (.heights W.lo) (.heights W.hi)

namespace Run
variable {Ω : Type*} {E : Env Ω} {n m p : Ω → ℕ} {x y : ∀ u, Vec ℤ (n u)}
  {b c : ∀ u, Vec ℚ (n u)} {A : ∀ u, Mat ℤ (p u) (n u)}
  {L : ∀ u, Labelling.{0} (n u)} {w : ∀ u, Fractions (n u)}

theorem addHeights (hx : SP E (fun u ↦ .heights (x u)))
    (hy : SP E (fun u ↦ .heights (y u))) :
    SP E (fun u ↦ .heights (x u + y u)) := by
  refine hx.len.vector fun D l hi ↦ ?_
  exact (((hx.pull l).entry hi).addQ ((hy.pull l).entry hi)).congr fun _ ↦ by simp

theorem zeroHeights (hn : SP E (fun u ↦ .idx (n u))) :
    SP E (fun u ↦ .heights (0 : Vec ℤ (n u))) := by
  refine hn.vector fun D _ _ ↦ ?_
  simpa using zeroQ D

theorem vectorEq (hb : SP E (fun u ↦ .rats (b u))) (hc : SP E (fun u ↦ .rats (c u))) :
    SP E (fun u ↦ .bit (decide (b u = c u))) := by
  have h := hb.len.all (R := fun u i ↦ b u i = c u i) fun D l hi ↦
    ((hb.pull l).entry hi).eqQ ((hc.pull l).entry hi)
  exact h.iff fun _ ↦ funext_iff.symm

theorem fractionValues (h : SP E (fun u ↦ .fractions (w u))) :
    SP E (fun u ↦ .rats (w u).val) := by
  refine h.fst.len.vector fun D l hj ↦ ?_
  exact ((h.fst.pull l).entry hj).divQ ((h.snd.pull l).entry hj) fun j ↦
    by exact_mod_cast ((w j.1).pos j.2).ne'

theorem matrixVecZ (ha : SP E (fun u ↦ .integerMatrix (A u)))
    (hx : SP E (fun u ↦ .heights (x u))) :
    SP E (fun u ↦ .heights (A u *ᵥ x u)) := by
  have hm : SP E (fun u ↦ .mat (overQ (A u))) := ha
  refine (hm.mulVec hx).congr fun u ↦ ?_
  exact congrArg Value.rats (cast_mulVec (A u) (x u)).symm

theorem heightsEq (hx : SP E (fun u ↦ .heights (x u)))
    (hy : SP E (fun u ↦ .heights (y u))) :
    SP E (fun u ↦ .bit (decide (x u = y u))) := by
  refine (hx.vectorEq hy).iff fun u ↦ ?_
  exact ⟨fun he ↦ Value.heights_injective (congrArg Value.rats he), by rintro h; rw [h]⟩

theorem labellingGroup (h : SP E (fun u ↦ (L u).input)) :
    SP E (fun u ↦ .group (L u).e) := by
  have table : SP E (fun u ↦ .vec (L u).m fun i ↦ .vec (L u).m fun j ↦
      .element (L u).e ((L u).e i + (L u).e j)) := h.fst
  refine Run.both (P := fun _ _ ↦ True) ?_ table
  let z := fun I : Ω ↦ ((L I).e.symm 0).val
  let s := fun (I : Ω) (k : ℕ) ↦ Value.idx (if z I < k then z I else 0)
  have hs : Storage E (fun u ↦ (L u).m) s (fun _ _ _ ↦ True) := by
    constructor
    · refine (table.len.words.pull Sigma.fst).mono fun i ↦ ?_
      have hz : z i.1 < (L i.1).m := ((L i.1).e.symm 0).isLt
      simp only [s,Value.words]
      split <;> omega
    · exact .const 0
  refine (table.len.fold (s := s) ?_ hs ?_).congr ?_
  · exact (Run.zero _).congr fun _ ↦ by simp [s]
  · intro D l hi state
    have row := (table.pull l).get (i := fun i ↦ i.2) hi
    have cell := row.get (i := fun i ↦ i.2) hi
    have hd := cell.eq hi
    have ok := hd.iff (B := fun i ↦ z i.1 = i.2.val) fun i ↦ by
      simp only [z, ← Fin.ext_iff, Equiv.symm_apply_eq]
      simp [eq_comm]
    refine (ok.ite hi state).congr fun i ↦ ?_
    simp only [s]
    split_ifs <;> congr 1 <;> omega
  · intro I
    have : z I < (L I).m := ((L I).e.symm 0).isLt
    exact congrArg Value.idx (ite_eq_left this)

theorem elementEq {G : Ω → Type} [∀ u, DecidableEq (G u)]
    {e : ∀ u, Fin (m u) ≃ G u} {a b : ∀ u, G u}
    (ha : SP E (fun u ↦ .element (e u) (a u)))
    (hb : SP E (fun u ↦ .element (e u) (b u))) :
    SP E (fun u ↦ .bit (decide (a u = b u))) :=
  (ha.eqFin hb).iff fun _ ↦ by simp

theorem evaluateZ (h : SP E (fun u ↦ (L u).input))
    (hx : SP E (fun u ↦ .heights (x u))) (hs : ∀ u, E.oracle u = silent) :
    ISP E (fun u ↦ .element (L u).e (evaluate (L u).γ (x u))) := by
  have hd : SP E (fun u ↦ .heights fun _ : Fin (n u) ↦ ((L u).m : ℤ)) := by
    refine hx.len.vector fun _ l _ ↦ ?_
    exact (h.labellingGroup.snd.len.castQ.pull l).congr fun _ ↦ by simp
  have hp := hx.divArrayPass hd hs fun u _ ↦ by exact_mod_cast ((L u).e.symm 0).pos
  refine hp.share hs fun D l hv ↦ ?_
  exact ((h.labellingGroup.pull l).evaluateMod (x := x) (h.snd.fst.pull l) hv.snd).integer (l.silent hs)

end Run
end Machine
end GroupSFM
end GroupOptimization

/-!
# Growing one layer of the bounded-rank table

Enumerate only offsets between zero and R. The interval endpoints
themselves may have arbitrary magnitude. Empty intervals produce no
candidates.
-/

namespace GroupOptimization.GroupSFM.Machine

open Polyhedra IP

variable {Ω : Type*} {E : Env Ω} {n R : Ω → ℕ} {W : ∀ u, Window (n u)}
  {j : ∀ u, Fin (n u)} {xs : ∀ u, List (Vec ℤ (n u))}

theorem Run.natRange (h : SP E (fun u ↦ .idx (n u))) :
    SP E (fun u ↦ .list .idx (List.range (n u))) := by
  refine (h.vec (x := fun _ i ↦ .idx i.val) fun _ _ hi ↦ hi).congr fun _ ↦ ?_
  exact Value.vec_eq List.length_range.symm fun i j he ↦ by simp [he]

theorem ISP.windowChoices (hs : ∀ u, E.oracle u = silent)
    (hw : SP E (fun u ↦ .window (W u))) (hr : SP E (fun u ↦ .idx (R u)))
    (hj : SP E (fun u ↦ .idx (j u).val)) :
    ISP E (fun u ↦ .list .heights ((W u).choices (R u) (j u))) := by
  have hl := hw.fst.entry hj
  have hu := hw.snd.entry hj
  let f := fun u (k : ℕ) ↦ decide ((W u).lo (j u) + k ≤ (W u).hi (j u))
  have hq := ISP.filter (f := f) (hr.add (Run.one E)).natRange hs fun D l a ha ↦ by
    refine ((((hl.pull l).addQ ha.castQ).leQ (hu.pull l)).integer (l.silent hs)).congr fun _ ↦ ?_
    simp only [f,← Int.cast_natCast (R := ℚ),← Int.cast_add,Int.cast_le]
  refine hq.share hs fun D l h ↦ Run.integer (hs := l.silent hs) ?_
  refine h.listMap (B := fun u ↦ Vec ℤ (n u)) (d := fun _ ↦ Value.heights)
    (f := fun u (k : ℕ) ↦ Pi.single (j u) ((W u).lo (j u) + k)) ?_
  intro F r hk
  have hh := (hl.pull (r.trans l)).addQ hk.castQ
  refine (hw.fst.len.pull (r.trans l)).vector fun U g hi ↦ ?_
  exact ((hi.eqFin (hj.pull (g.trans (r.trans l)))).iteQ (hh.pull g) (Run.zeroQ U)).congr
    fun _ ↦ by simp [Pi.single_apply]

theorem ISP.windowGrow (hs : ∀ u, E.oracle u = silent)
    (hw : SP E (fun u ↦ .window (W u))) (hr : SP E (fun u ↦ .idx (R u)))
    (hj : SP E (fun u ↦ .idx (j u).val)) (hx : SP E (fun u ↦ .list .heights (xs u))) :
    ISP E (fun u ↦ .list .heights ((W u).grow (R u) (j u) (xs u))) := by
  refine (ISP.windowChoices hs hw hr hj).share hs fun D l h ↦ Run.integer (hs := l.silent hs) ?_
  exact ((hx.pull l).product h).listMap (B := fun u ↦ Vec ℤ (n u))
    (d := fun _ ↦ Value.heights) (f := fun _ a ↦ a.1 + a.2)
    fun _ _ hv ↦ hv.fst.addHeights hv.snd

end GroupOptimization.GroupSFM.Machine
