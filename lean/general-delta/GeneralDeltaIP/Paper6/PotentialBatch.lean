import GeneralDeltaIP.Paper6.PotentialPanel

/-! # Uniform minimum-with-default and parallel combination of panels -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Potential

open Finset Matrix Stable Stable.Box
open Stable.Clause (Literal)
open GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

open WalkLP

variable {Ω : Type} {E : Env Ω} {m n K : Ω → ℕ}

theorem padCode {a : Ω → ℤ} {v : ∀ i, Fin (m i) → ℤ}
    (base : SP E (fun i ↦ .rat (a i))) (items : SP E (fun i ↦ .integerVector (v i))) :
    SP E (fun i ↦ .integerVector (pad (a i) (v i))) := by
  refine (items.len.add (.one E)).vector fun D l j ↦ ?_
  let p := fun i : Steps (fun i ↦ m i+1) ↦ i.2.val < m i.1
  refine (j.lt (items.len.pull l)).branch ?_ ?_
  · have b := D.on_lift p
    let k := fun i : Subtype p ↦ (⟨i.1.2.val,i.2⟩ : Fin (m i.1.1))
    exact ((items.pull (b.trans l)).get (j.pull b) (i := k)).congr fun i ↦ by
      rw [pad,dite_eq_left (show i.1.2.val < m i.1.1 from i.2)]
  exact (base.pull ((D.on_lift (fun i ↦ ¬ p i)).trans l)).congr fun i ↦ by
    have e : ¬i.1.2.val < m i.1.1 := i.2
    simp [pad,e]

theorem bottomCode {a : Ω → ℤ} {v : ∀ i, Fin (m i) → ℤ}
    (base : SP E (fun i ↦ .rat (a i))) (items : SP E (fun i ↦ .integerVector (v i))) :
    SP E (fun i ↦ .rat (bottom (a i) (v i))) := by
  have u := padCode base items
  let f := fun i ↦ pad (a i) (v i)
  let p := fun i j ↦ ∀ k, f i j ≤ f i k
  have ex (i) : ∃ j, p i j := by
    obtain ⟨j,_,b⟩ := univ.exists_min_image (f i) univ_nonempty
    exact ⟨j,fun k ↦ b k (mem_univ _)⟩
  have key := u.len.selectIndex (R := p) ex ?_
  · refine (u.entry key).congr fun i ↦ ?_
    have z : f i (pick (ex i)) = bottom (a i) (v i) :=
      le_antisymm (le_inf' univ_nonempty (f i) fun j _ ↦ pick_spec (ex i) j)
        (inf'_le _ (mem_univ _))
    exact congrArg (fun x : ℤ ↦ Value.rat x) z
  intro _ l j
  refine (u.len.pull l).all (R := fun i k ↦ f i.1 i.2 ≤ f i.1 k) fun _ r k ↦ ?_
  exact ((((u.pull l).entry j).pull r).leQ ((u.pull (r.trans l)).entry k)).iff fun _ ↦ Int.cast_le

theorem sumZ {v : ∀ i, Fin (m i) → ℤ} (h : SP E (fun i ↦ .idx (m i)))
    (body : ∀ D : Env (Steps m), Lift D E Sigma.fst → SP D (fun i ↦ .idx i.2.val) →
      SP D (fun i ↦ .rat (v i.1 i.2))) :
    SP E (fun i ↦ .rat ((∑ j, v i j : ℤ))) :=
  (h.sumQ (x := fun i j ↦ v i j) body).congr fun _ ↦ by simp

namespace Panel

variable {A B : ∀ i, Panel (n i)} {P : ∀ i, Fin (m i) → Panel (n i)}

def input {n : ℕ} (a : Panel n) :=
  Value.pair ((states n).weights a.unary) (.pair ((states n).loads a.pair) (.integerVector a.profit))

theorem mergeCode (a : SP E (fun i ↦ (A i).input)) (b : SP E (fun i ↦ (B i).input)) :
    SP E (fun i ↦ ((A i).merge (B i)).input) := by
  refine Run.both (P := fun _ _ ↦ True) (Q := fun _ _ ↦ True) ?_
    (Run.both (P := fun _ _ ↦ True) (Q := fun _ _ ↦ True) ?_ (a.snd.snd.addHeights b.snd.snd))
  · refine a.fst.len.vector fun _ l j ↦ ?_
    exact (((a.fst.pull l).entry j).minQ ((b.fst.pull l).entry j)).congr fun _ ↦ by
      simp [merge]
  refine a.fst.len.vec fun _ l j ↦ (a.fst.len.pull l).vec fun _ r k ↦ ?_
  have u := ((a.snd.fst.pull l).get (i := fun i ↦ i.2) j).pull r
  have v := ((b.snd.fst.pull l).get (i := fun i ↦ i.2) j).pull r
  exact ((u.entry k).minQ (v.entry k)).congr fun _ ↦ by simp [merge]

theorem batchCode (size : SP E (fun i ↦ .idx (n i))) (cap : SP E (fun i ↦ .rat (K i)))
    (arg : SP E (fun i ↦ .vec (m i) fun j ↦ (P i j).input)) :
    SP E (fun i ↦ (batch (P i) (K i)).input) := by
  have count := statesCount size
  refine Run.both (P := fun _ _ ↦ True) (Q := fun _ _ ↦ True) ?_
    (Run.both (P := fun _ _ ↦ True) (Q := fun _ _ ↦ True) ?_ ?_)
  · refine count.vector fun _ l j ↦ bottomCode (cap.pull l)
      ((arg.len.pull l).vector fun _ r k ↦ ?_)
    exact ((arg.pull (r.trans l)).get (i := fun i ↦ i.2) k).fst.entry (j.pull r)
  · refine count.vec fun _ l j ↦ (count.pull l).vec fun _ r k ↦ ?_
    have lim : SP E (fun i ↦ .rat ((2*(K i:ℤ)):ℤ)) :=
      ((Run.const E 2).castQ.mulQ cap).congr fun _ ↦ by simp
    refine bottomCode (lim.pull (r.trans l))
      ((arg.len.pull (r.trans l)).vector fun _ t a ↦ ?_)
    have panel := (arg.pull (t.trans (r.trans l))).get (i := fun i ↦ i.2) a
    exact (panel.snd.fst.get (i := fun i ↦ i.1.1.2) (j.pull (t.trans r))).entry (k.pull t)
  refine size.vector fun _ l j ↦ sumZ (arg.len.pull l) fun _ r k ↦ ?_
  exact ((arg.pull (r.trans l)).get (i := fun i ↦ i.2) k).snd.snd.entry (j.pull r)

theorem systemCode (cap : SP E (fun i ↦ .rat (K i))) (arg : SP E (fun i ↦ (A i).input)) :
    SP E (fun i ↦ raw ((A i).system (K i))) := by
  refine cap.both (Q := fun _ _ ↦ True)
    (Run.both (P := fun _ _ ↦ True) (Q := fun _ _ ↦ True) ?_ ?_)
  · refine arg.fst.len.vector fun _ l j ↦ ?_
    exact ((cap.pull l).minQ ((arg.fst.pull l).entry j)).congr fun _ ↦ by
      simp [system,states,vertices]; rfl
  refine arg.fst.len.vec fun _ l j ↦ (arg.fst.len.pull l).vec fun _ r k ↦ ?_
  have u := ((arg.snd.fst.pull l).get (i := fun i ↦ i.2) j).pull r
  have v := (arg.snd.fst.pull (r.trans l)).get (i := fun i ↦ i.2) k
  exact ((u.entry k).minQ (v.entry (j.pull r))).congr fun _ ↦ by simp [system,states,vertices]; rfl

end Panel

end GroupOptimization.GeneralDeltaIP.Paper.S6.Potential
