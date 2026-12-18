import GroupOptimization.GroupConstrainedIP.Lemmas.Normalization.RowBound
import GroupOptimization.GroupConstrainedIP.Lemmas.Lattice.ClassRun

noncomputable section
/-!
# Charged common divisor search

The normalization in the ordered-equation reduction uses no gcd oracle. Try one quotient
for each coordinate and each index from one to the fixed height bound.
The quotients, candidate divisors and repeated divisions remain in
rational registers representing integers, with no bound on their values.
-/

namespace GroupOptimization.GroupSFM.Machine

open Polyhedra GroupConstrainedIP.RowBound

variable {Ω : Type*} {E : Env Ω} {n d : Ω → ℕ}
  {x y : ∀ u, Vec ℤ (n u)} {a b : Ω → ℤ}

namespace Run

theorem dotZ (hx : SP E (fun u ↦ .heights (x u))) (hy : SP E (fun u ↦ .heights (y u))) :
    SP E (fun u ↦ .rat (x u ⬝ᵥ y u : ℤ)) := by
  refine (hx.dot hy).congr fun u ↦ ?_
  simp [dotProduct]

theorem subZ (ha : SP E (fun u ↦ .rat (a u))) (hb : SP E (fun u ↦ .rat (b u))) :
    SP E (fun u ↦ .rat (a u - b u : ℤ)) :=
  (ha.subQ hb).congr fun _ ↦ by simp

theorem ltZ (ha : SP E (fun u ↦ .rat (a u))) (hb : SP E (fun u ↦ .rat (b u))) :
    SP E (fun u ↦ .bit (decide (a u < b u))) :=
  (ha.ltQ hb).iff fun _ ↦ Int.cast_lt

theorem eqZ (ha : SP E (fun u ↦ .rat (a u))) (hb : SP E (fun u ↦ .rat (b u))) :
    SP E (fun u ↦ .bit (decide (a u = b u))) :=
  (ha.eqQ hb).iff fun _ ↦ Int.cast_inj

end Run

theorem ISP.quotientZ (hs : ∀ u, E.oracle u = silent)
    (ha : SP E (fun u ↦ .rat (a u))) (hb : SP E (fun u ↦ .rat (b u))) :
    ISP E (fun u ↦ .rat (a u / b u : ℤ)) := by
  let d := fun u ↦ if b u = 0 then (1 : ℤ) else |b u|
  have hd : SP E (fun u ↦ .rat (d u)) := by
    refine ((hb.eqQ (Run.zeroQ E)).iteQ (Run.oneQ E) hb.absQ).congr fun _ ↦ ?_
    simp [d]
  have hp (u) : 0 < d u := by
    unfold d
    split
    · exact zero_lt_one
    · exact abs_pos.mpr ‹_›
  refine (((ha.both hd).integer hs).divMod hp).share hs fun F l hz ↦ ?_
  have hy := hb.pull l
  have hq := (hy.ltQ (Run.zeroQ F)).iteQ hz.fst.negQ hz.fst
  refine (((hy.eqQ (Run.zeroQ F)).iteQ (Run.zeroQ F) hq).integer
    (fun u ↦ (l.oracle u).trans (hs _))).congr fun u ↦ ?_
  rcases lt_trichotomy (b u) 0 with h|h|h
  · simp [d,h,h.ne,abs_of_neg h,Int.ediv_neg]
  · simp [h]
  · simp [d,h.ne',h.not_gt,abs_of_pos h]

theorem ISP.listMap {A B : Ω → Type} {e : ∀ u, A u → Value}
    {g : ∀ u, B u → Value} {f : ∀ u, A u → B u} {L : ∀ u, List (A u)}
    (h : SP E (fun u ↦ .list (e u) (L u))) (hs : ∀ u, E.oracle u = silent)
    (body : ∀ F : Env (Scan L), Lift F E Sigma.fst →
      SP F (fun i ↦ e i.1 ((L i.1).get i.2)) →
      ISP F (fun i ↦ g i.1 (f i.1 ((L i.1).get i.2)))) :
    ISP E (fun u ↦ .list (g u) ((L u).map (f u))) := by
  refine ((h.len.integer hs).vec (x := fun u i ↦ g u (f u ((L u).get i))) ?_).congr ?_
  · exact fun _ l i ↦ body _ l ((h.pull l).listGet (i := fun i ↦ i.2) i)
  · intro u
    rw [Value.list_map]
    rfl

theorem Run.naturalRange (hd : SP E (fun u ↦ .idx (d u))) :
    SP E (fun u ↦ .list .idx (List.range (d u))) := by
  refine hd.finRange.congr fun u ↦ Value.vec_eq (by simp) ?_
  intro i j h
  simp [List.get_eq_getElem, h]

theorem ISP.dividesZ (hs : ∀ u, E.oracle u = silent)
    (ha : SP E (fun u ↦ .rat (a u))) (hb : SP E (fun u ↦ .rat (b u))) :
    ISP E (fun u ↦ .bit (decide (a u ∣ b u))) := by
  refine (quotientZ hs hb ha).share hs fun _ l h ↦ ?_
  refine ((((ha.pull l).mulQ h).eqQ (hb.pull l)).iff ?_).integer (l.silent hs)
  intro u
  rw [← Int.cast_mul, Int.cast_inj]
  exact ⟨fun he ↦ ⟨_,he.symm⟩, Int.mul_ediv_cancel'⟩

theorem ISP.commonDivisor (hs : ∀ u, E.oracle u = silent)
    (hx : SP E (fun u ↦ .heights (x u))) (hd : SP E (fun u ↦ .rat (d u))) :
    ISP E (fun u ↦ .bit (decide (common (x u) (d u)))) := by
  let R := fun u i ↦ (d u : ℤ) ∣ x u i
  have hv : ISP E (fun u ↦ .vec (n u) fun i ↦ .bit (decide (R u i))) := by
    refine (hx.len.integer hs).vec fun _ l hi ↦ dividesZ (l.silent hs) ?_ ((hx.pull l).entry hi)
    exact (hd.pull l).congr fun _ ↦ by simp
  refine hv.share hs fun D l h ↦ ?_
  have hm := h.len.all (R := R) fun _ r hi ↦ (h.pull r).get (i := fun i ↦ i.2) hi
  have hp := ((Run.zeroQ D).ltQ (hd.pull l)).iff (B := fun u ↦ 0 < d u)
    fun _ ↦ Nat.cast_pos
  exact (hp.conj hm).integer (l.silent hs)

theorem ISP.trialDivisors (hs : ∀ u, E.oracle u = silent)
    (hx : SP E (fun u ↦ .heights (x u))) (D : ℕ) :
    ISP E (fun u ↦ .list (fun t : ℕ ↦ .rat t) (GroupConstrainedIP.RowBound.candidates D (x u))) := by
  have ht := hx.len.finRange.product (Run.const E D).naturalRange
  let f := fun u (p : Fin (n u) × ℕ) ↦ (x u p.1).natAbs / (p.2 + 1)
  have hv := ISP.listMap (f := f) (g := fun _ (t : ℕ) ↦ .rat t) ht hs (by
    intro F l hp
    have h := ((hx.pull l).entry (j := fun i : Scan (fun u ↦ List.finRange (n u) ×ˢ List.range D) ↦
      ((List.finRange (n i.1) ×ˢ List.range D).get i.2).1) hp.fst).absQ
    have j := (hp.snd.add (Run.one F)).castQ
    let p := fun i : Scan (fun u ↦ List.finRange (n u) ×ˢ List.range D) ↦
      (List.finRange (n i.1) ×ˢ List.range D).get i.2
    have hy := quotientZ (a := fun i ↦ ((x i.1 (p i).1).natAbs : ℤ))
      (b := fun i ↦ (((p i).2+1 : ℕ) : ℤ)) (l.silent hs)
      (h.congr fun i ↦ by simp [p]) (j.congr fun i ↦ by simp [p])
    exact hy.congr fun i ↦ by rw [← Int.natCast_ediv, Int.cast_natCast])
  refine hv.share hs fun F l hm ↦ filter (f := fun u t ↦ decide (common (x u) t))
    hm (l.silent hs) ?_
  exact fun _ r _ ht ↦ commonDivisor ((r.trans l).silent hs) (hx.pull (r.trans l)) ht

private def top (xs : List ℕ) := (1 :: xs).max (List.cons_ne_nil _ _)

private theorem top_cons (a : ℕ) (xs : List ℕ) : top (a :: xs) = max a (top xs) := by
  have he (t : ℕ) : top (a :: xs) ≤ t ↔ max a (top xs) ≤ t := by
    simp [top, List.max_le_iff, max_le_iff]
    tauto
  exact le_antisymm ((he _).mpr le_rfl) ((he _).mp le_rfl)

theorem ISP.rowDivisor (hs : ∀ u, E.oracle u = silent)
    (hx : SP E (fun u ↦ .heights (x u))) (D : ℕ) :
    ISP E (fun u ↦ .rat (divisor D (x u))) := by
  refine (trialDivisors hs hx D).share hs fun F l ht ↦ ?_
  refine Run.integer (hs := l.silent hs)
    (ht.select (g := fun _ xs ↦ .rat (top xs)) ?_ ?_ ?_)
  · exact (Run.oneQ F).congr fun _ ↦ by simp [top]
  · intro _ a xs
    simp only [top_cons]
    rcases le_total a (top xs) with h|h
    · exact .inl (by rw [max_eq_right h])
    · rw [max_eq_left h]
      exact .inr ⟨le_rfl,le_rfl⟩
  intro _ _ a xs ha hb
  exact (ha.maxQ hb).congr fun _ ↦ by simp [top_cons]

end GroupOptimization.GroupSFM.Machine
