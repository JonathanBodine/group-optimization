import GroupOptimization.RAM.RequestBatch
import GroupOptimization.Graphic.Records
import GroupOptimization.Minimization.Seed.Layers
import GroupOptimization.GroupConstrainedIP.VertexLengths
import GroupOptimization.GroupConstrainedIP.Lemmas.FlowDecode

noncomputable section

/-! ### Finite averaging and directed crossings for Lemma 9.5

The equally spaced grid is used only to bound the number of crossings. The
enumeration below rounds the chosen radii to distance breakpoints. -/

namespace GroupOptimization.Balls

open Finset
open scoped Classical

variable {N K : ℕ} {A : Type*}

private def coverByPairsOfBalls_aux_radius (i : Fin N) : ℚ := δ + (i.val : ℚ) / (16*N)

private theorem coverByPairsOfBalls_aux_range_radius (i : Fin N) : δ ≤ coverByPairsOfBalls_aux_radius i ∧ coverByPairsOfBalls_aux_radius i ≤ 2*δ := by
  have hn : 0 < (N : ℚ) := by exact_mod_cast i.pos
  have h : (i.val : ℚ) < N := by exact_mod_cast i.isLt
  have hi : (i.val : ℚ) / (16*N) ≤ δ := by
    rw [div_le_iff₀ (by positivity)]
    unfold δ
    linarith
  unfold coverByPairsOfBalls_aux_radius
  exact ⟨le_add_of_nonneg_right (by positivity), by linarith⟩

private theorem coverByPairsOfBalls_aux_spread (s : Finset (Fin N)) {c : ℚ} (hc : 0 ≤ c)
    (h : ∀ i ∈ s, ∀ j ∈ s, coverByPairsOfBalls_aux_radius j < coverByPairsOfBalls_aux_radius i + c) :
    (s.card : ℚ) ≤ 16*N*c + 1 := by
  rcases s.eq_empty_or_nonempty with h0 | hs
  · rw [h0,card_empty,Nat.cast_zero]
    positivity
  let i := s.min' hs
  let j := s.max' hs
  have hi : i ∈ s := s.min'_mem _
  have hj : j ∈ s := s.max'_mem _
  have hh := h i hi j hj
  have hn : (0 : ℚ) < N := by exact_mod_cast i.pos
  have bound : (j.val : ℚ) - i.val < 16*N*c := by
    unfold coverByPairsOfBalls_aux_radius at hh
    field_simp at hh
    linarith
  have sub : s ⊆ Icc i j := fun k hk ↦ mem_Icc.mpr ⟨s.min'_le _ hk,s.le_max' _ hk⟩
  have sz := card_le_card sub
  rw [Fin.card_Icc] at sz
  have ord : i.val ≤ j.val := s.min'_le _ hj
  have nat : s.card + i.val ≤ j.val + 1 := by omega
  have rat : (s.card : ℚ) + i.val ≤ j.val + 1 := by exact_mod_cast nat
  linarith

private theorem coverByPairsOfBalls_aux_incidence_bound (F : A → ℚ → Prop) (w : A → ℚ) (xs : List A)
    (h : ∀ a ∈ xs, 0 ≤ w a ∧
      ∀ i j : Fin N, F a (coverByPairsOfBalls_aux_radius i) → F a (coverByPairsOfBalls_aux_radius j) →
        coverByPairsOfBalls_aux_radius j < coverByPairsOfBalls_aux_radius i + w a) :
    (∑ i : Fin N, (num xs (fun a ↦ F a (coverByPairsOfBalls_aux_radius i)) : ℚ)) ≤
      16*N*(xs.map w).sum + xs.length := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have ha := h a List.mem_cons_self
    have hi := ih (fun b hb ↦ h b (List.mem_cons_of_mem a hb))
    have hs : (∑ i : Fin N, if F a (coverByPairsOfBalls_aux_radius i) then (1 : ℚ) else 0) ≤ 16*N*w a + 1 := by
      rw [sum_boole]
      exact coverByPairsOfBalls_aux_spread _ ha.1 (fun i h₁ j h₂ ↦ ha.2 i j (mem_filter.mp h₁).2 (mem_filter.mp h₂).2)
    simp only [num_cons,Nat.cast_add,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,
      sum_add_distrib,List.map_cons,List.sum_cons,List.length_cons]
    linarith

end GroupOptimization.Balls

namespace GroupOptimization.Balls

open GainGraphs Finset
open scoped Classical

variable {V E A G U : Type*} {m K : ℕ} {W : GainMultidigraph V A U}
    {w : A → ℚ} {cs : List (Walk W)}

private def coverByPairsOfBalls_aux_Leaves (W : GainMultidigraph V A U) (S : Finset V) (a : A) :=
  W.tail a ∈ S ∧ W.head a ∉ S

private def coverByPairsOfBalls_aux_Enters (W : GainMultidigraph V A U) (S : Finset V) (a : A) :=
  W.head a ∈ S ∧ W.tail a ∉ S

private theorem coverByPairsOfBalls_aux_boundary (S : Finset V) {u v : V} {xs : List A} (h : Follows W u xs v) :
    num xs (Cross W S) + (if u ∈ S then 1 else 0) =
      2*num xs (coverByPairsOfBalls_aux_Leaves W S) + (if v ∈ S then 1 else 0) ∧
    num xs (Cross W S) + (if v ∈ S then 1 else 0) =
      2*num xs (coverByPairsOfBalls_aux_Enters W S) + (if u ∈ S then 1 else 0) := by
  induction xs generalizing u with
  | nil =>
    change u = v at h
    simp [h]
  | cons a xs ih =>
    obtain ⟨hs,ht⟩ := h
    subst u
    specialize ih ht
    by_cases s : W.tail a ∈ S <;> by_cases t : W.head a ∈ S <;>
      simp [num_cons,Cross,coverByPairsOfBalls_aux_Leaves,coverByPairsOfBalls_aux_Enters,s,t] at ih ⊢ <;> omega

variable [Fintype V] [AddCommGroup G] {D : GainMultidigraph V E G} {d : E → ℚ}

private def coverByPairsOfBalls_aux_forward (D : GainMultidigraph V E G) (d : E → ℚ) (u : V) (t : ℚ) :=
  univ.filter fun x ↦ Reach D d u x t

private def coverByPairsOfBalls_aux_backward (D : GainMultidigraph V E G) (d : E → ℚ) (v : V) (t : ℚ) :=
  univ.filter fun x ↦ Reach D d x v t

private theorem coverByPairsOfBalls_aux_mem_forward {u x : V} {t : ℚ} :
    x ∈ coverByPairsOfBalls_aux_forward D d u t ↔ Reach D d u x t := by simp [coverByPairsOfBalls_aux_forward]

private theorem coverByPairsOfBalls_aux_mem_backward {v x : V} {t : ℚ} :
    x ∈ coverByPairsOfBalls_aux_backward D d v t ↔ Reach D d x v t := by simp [coverByPairsOfBalls_aux_backward]

omit [Fintype V] in
private theorem coverByPairsOfBalls_aux_fittedRoute {xs : List A} (fit : Fitted D d W w xs) {a : A} (ha : a ∈ xs)
    (hw : w a ≤ δ) : Reach D d (W.tail a) (W.head a) (w a) := by
  obtain ⟨e,hs,ht,he⟩ := (fit a ha).2 hw
  rw [← hs,← ht]
  exact (Reach.edge e).mono he

end GroupOptimization.Balls

/-! ### Label sums for Claims 9.A and 9.D

A record for a group element stores the chosen rows of a prefix of the tables.
The same recurrence tests for a zero-cost solution and recovers the possible labels
at fixed optimal traces. -/

namespace GroupOptimization.GroupSFM.Machine

open Graphic

namespace Value

variable {G : Type*} {m k r : ℕ}

private def residualProblem_aux_pool (g : Fin m ≃ G) (M : Pool G k r) :=
  pair (.idx r) (.vec k fun j ↦ .vec r fun i ↦
    .pair (.bit (M.allowed j i)) (.pair (.element g (M.label j i)) (.rat (M.price j i))))

private def residualProblem_aux_plan (X : Plan k r) := vec k fun j ↦ chosenIndex (X j)

private def residualProblem_aux_optionalPlan (o : Option (Plan k r)) :=
  pair (.bit o.isSome) (.residualProblem_aux_plan (o.getD Plan.blank))

private def residualProblem_aux_dataRec (g : Fin m ≃ G) (D : Records G k r) :=
  vec m fun a ↦ residualProblem_aux_optionalPlan (D (g a))

private theorem residualProblem_aux_records_width (g : Fin m ≃ G) (D : Records G k r) : (residualProblem_aux_dataRec g D).width = 0 := by
  simp [residualProblem_aux_dataRec,residualProblem_aux_optionalPlan,residualProblem_aux_plan,chosenIndex,width]

private theorem residualProblem_aux_chosenIndex_words (a : Option (Fin r)) : (chosenIndex a).words ≤ r+3 := by
  cases a with
  | none => simp [chosenIndex,words]
  | some i =>
    simp [chosenIndex,words]
    omega

end Value

namespace Run

variable {Ω : Type*} {E : Env Ω} {k r m : Ω → ℕ}
  {G : Ω → Type*} [∀ u, AddCommGroup (G u)] [∀ u, DecidableEq (G u)]
  {g : ∀ u, Fin (m u) ≃ G u} {M : ∀ u, Pool (G u) (k u) (r u)}

private theorem residualProblem_aux_recordStorage (ht : SP E (fun u ↦ .group (g u)))
    (hm : SP E (fun u ↦ .residualProblem_aux_pool (g u) (M u))) :
    Storage E k (fun u t ↦ .residualProblem_aux_dataRec (g u) ((M u).records t)) (fun _ _ _ ↦ True) := by
  constructor
  · refine WordCost.vec (ht.snd.len.idx_time.pull Sigma.fst)
      (WordCost.pair (.const 1) (WordCost.vec
        ((hm.snd.len.idx_time.pull Sigma.fst).pull Sigma.fst) ?_))
    refine ((((hm.fst.idx_time.pull Sigma.fst).pull Sigma.fst).pull Sigma.fst).add
      (.const 3)).mono fun i ↦ ?_
    exact Value.residualProblem_aux_chosenIndex_words _
  · simp only [Value.residualProblem_aux_records_width]
    exact .const 0

private theorem residualProblem_aux_blankPlan (hk : SP E (fun u ↦ .idx (k u))) :
    SP E (fun u ↦ .residualProblem_aux_plan (Plan.blank (k := k u) (r := r u))) :=
  hk.vec fun D _ _ ↦ (no D).both (zero D)

omit [∀ u, AddCommGroup (G u)] [∀ u, DecidableEq (G u)] in
private theorem residualProblem_aux_readRecord {D : ∀ u, Records (G u) (k u) (r u)} {a : ∀ u, G u}
    (hd : SP E (fun u ↦ .residualProblem_aux_dataRec (g u) (D u))) (ha : SP E (fun u ↦ .element (g u) (a u))) :
    SP E (fun u ↦ .residualProblem_aux_optionalPlan (D u (a u))) :=
  (hd.get (i := fun u ↦ (g u).symm (a u)) ha).congr fun _ ↦ by simp

private theorem residualProblem_aux_initialRecords (ht : SP E (fun u ↦ .group (g u))) (hk : SP E (fun u ↦ .idx (k u))) :
    SP E (fun u ↦ .residualProblem_aux_dataRec (g u) ((M u).records 0)) := by
  refine ht.snd.len.vec fun D l hi ↦ ?_
  have hb := hi.eqFin ((ht.pull l).fst)
  have hx := (hk.pull l).residualProblem_aux_blankPlan (r := fun i ↦ r i.1)
  refine (hb.both hx).congr fun i ↦ ?_
  simp only [Pool.records,Value.residualProblem_aux_optionalPlan]
  split
  · rename_i h
    simp [← h]
  · rename_i h
    have hn : i.2 ≠ (g i.1).symm 0 := fun h' ↦ h (by rw [h',Equiv.apply_symm_apply])
    simp [hn]

end Run
end GroupOptimization.GroupSFM.Machine

namespace GroupOptimization.GroupSFM.Machine.Run

open Graphic

variable {Ω : Type*} {E : Env Ω} {k r m : Ω → ℕ}
  {G : Ω → Type*} {g : ∀ u, Fin (m u) ≃ G u} {M : ∀ u, Pool (G u) (k u) (r u)}
  {X : ∀ u, Plan (k u) (r u)} {j : ∀ u, Fin (k u)} {i : ∀ u, Fin (r u)}

private theorem residualProblem_aux_mappedChoice {A B : Type*} (o : Option A) (h : o.isSome) (f : A → B) (b : B) :
    (o.map f).getD b = f (o.get h) := by
  cases o <;> first | rfl | contradiction

private theorem residualProblem_aux_readChosen {o : ∀ u, Option (Fin (r u))}
    (h : SP E (fun u ↦ .chosenIndex (o u))) (hm : ∀ u, (o u).isSome) :
    SP E (fun u ↦ .idx ((o u).get (hm u))) :=
  h.snd.congr fun u ↦ congrArg Value.idx (residualProblem_aux_mappedChoice (o u) (hm u) Fin.val 0)

private theorem residualProblem_aux_putPlan (h : SP E (fun u ↦ .residualProblem_aux_plan (X u)))
    (hj : SP E (fun u ↦ .idx (j u))) (hi : SP E (fun u ↦ .idx (i u))) :
    SP E (fun u ↦ .residualProblem_aux_plan (Plan.put (X u) (j u) (i u))) := by
  refine h.len.vec fun D l ha ↦ ?_
  refine ((ha.eqFin (hj.pull l)).ite ((yes D).both (hi.pull l))
    ((h.pull l).get (i := fun t ↦ t.2) ha)).congr fun t ↦ ?_
  by_cases he : t.2 = j t.1
  · simp [he,Value.chosenIndex]
  · simp [he,Plan.put]

private theorem residualProblem_aux_planPrice (h : SP E (fun u ↦ .residualProblem_aux_pool (g u) (M u))) (hx : SP E (fun u ↦ .residualProblem_aux_plan (X u))) :
    SP E (fun u ↦ .rat (Plan.sum (M u).price (X u))) := by
  refine hx.len.sumQ (x := fun u a ↦ ((X u a).map ((M u).price a)).getD 0) ?_
  intro D l ha
  have hc := (hx.pull l).get (i := fun t ↦ t.2) ha
  have hp := (h.snd.pull l).get (i := fun t ↦ t.2) ha
  refine hc.fst.holds.branchOn ?_ ?_
  · intro F r
    have hi := (hc.pull r).residualProblem_aux_readChosen fun a ↦ a.2
    refine ((hp.pull r).get hi).snd.snd.congr fun i ↦ ?_
    exact congrArg Value.rat (residualProblem_aux_mappedChoice _ i.2 _ _).symm
  · intro F _
    refine (zeroQ F).congr fun i ↦ ?_
    have he : X i.1.1 i.1.2 = none := Option.not_isSome_iff_eq_none.mp i.2
    rw [he]
    rfl

end GroupOptimization.GroupSFM.Machine.Run

namespace GroupOptimization.GroupSFM.Machine.Run

open Graphic

variable {Ω : Type*} {E : Env Ω} {k r m : Ω → ℕ}
  {G : Ω → Type*} [∀ u, AddCommGroup (G u)] [∀ u, DecidableEq (G u)]
  {g : ∀ u, Fin (m u) ≃ G u} {M : ∀ u, Pool (G u) (k u) (r u)}
  {D : ∀ u, Records (G u) (k u) (r u)} {a : ∀ u, G u}
  {j : ∀ u, Fin (k u)} {i : ∀ u, Fin (r u)}

private theorem residualProblem_aux_poolPredecessor (ht : SP E (fun u ↦ .group (g u))) (h : SP E (fun u ↦ .residualProblem_aux_pool (g u) (M u)))
    (hd : SP E (fun u ↦ .residualProblem_aux_dataRec (g u) (D u))) (ha : SP E (fun u ↦ .element (g u) (a u)))
    (hj : SP E (fun u ↦ .idx (j u))) (hi : SP E (fun u ↦ .idx (i u))) :
    SP E (fun u ↦ .residualProblem_aux_optionalPlan (D u (a u - (M u).label (j u) (i u)))) :=
  hd.residualProblem_aux_readRecord (ht.groupSub ha (((h.snd.get hj).get hi).snd.fst))

private theorem residualProblem_aux_propose (ht : SP E (fun u ↦ .group (g u))) (h : SP E (fun u ↦ .residualProblem_aux_pool (g u) (M u)))
    (hd : SP E (fun u ↦ .residualProblem_aux_dataRec (g u) (D u))) (ha : SP E (fun u ↦ .element (g u) (a u)))
    (hj : SP E (fun u ↦ .idx (j u))) (hi : SP E (fun u ↦ .idx (i u))) :
    SP E (fun u ↦ .residualProblem_aux_plan ((M u).proposal (D u) (j u) (a u) (i u))) :=
  (ht.residualProblem_aux_poolPredecessor h hd ha hj hi).snd.residualProblem_aux_putPlan hj hi

private theorem residualProblem_aux_bestExtension (ht : SP E (fun u ↦ .group (g u))) (h : SP E (fun u ↦ .residualProblem_aux_pool (g u) (M u)))
    (hd : SP E (fun u ↦ .residualProblem_aux_dataRec (g u) (D u))) (ha : SP E (fun u ↦ .element (g u) (a u)))
    (hj : SP E (fun u ↦ .idx (j u))) :
    SP E (fun u ↦ .chosenIndex ((M u).chosen (D u) (j u) (a u))) := by
  refine cheapestIndex (ok := fun u ↦ (M u).eligible (D u) (j u) (a u))
    (price := fun u i ↦ Plan.sum (M u).price ((M u).proposal (D u) (j u) (a u) i))
    (h.fst.vec fun _ l hi ↦ ?_) (h.fst.vector fun _ l hi ↦ ?_)
  · have hp := (ht.pull l).residualProblem_aux_poolPredecessor (h.pull l) (hd.pull l) (ha.pull l) (hj.pull l) hi
    exact ((((h.snd.get hj).pull l).get hi).fst.holds.conj hp.fst.holds)
  · have hx := (ht.pull l).residualProblem_aux_propose (h.pull l) (hd.pull l) (ha.pull l) (hj.pull l) hi
    exact (h.pull l).residualProblem_aux_planPrice hx

private theorem residualProblem_aux_recordAt (ht : SP E (fun u ↦ .group (g u))) (h : SP E (fun u ↦ .residualProblem_aux_pool (g u) (M u)))
    (hd : SP E (fun u ↦ .residualProblem_aux_dataRec (g u) (D u))) (ha : SP E (fun u ↦ .element (g u) (a u)))
    (hj : SP E (fun u ↦ .idx (j u))) :
    SP E (fun u ↦ .residualProblem_aux_optionalPlan ((M u).step (D u) (j u) (a u))) := by
  have hc := ht.residualProblem_aux_bestExtension h hd ha hj
  refine hc.fst.holds.branchOn ?_ ?_
  · intro F l
    have hi := (hc.pull l).residualProblem_aux_readChosen fun i ↦ i.2
    have hx := (ht.pull l).residualProblem_aux_propose (h.pull l) (hd.pull l) (ha.pull l) (hj.pull l) hi
    refine ((yes F).both hx).congr fun i ↦ ?_
    simp only [Value.residualProblem_aux_optionalPlan,Pool.step,Option.isSome_map,i.2,residualProblem_aux_mappedChoice _ i.2]
  · intro F l
    refine ((no F).both ((h.snd.len.pull l).residualProblem_aux_blankPlan (r := fun i ↦ r i.1))).congr fun i ↦ ?_
    have he := Option.not_isSome_iff_eq_none.mp i.2
    rw [Pool.step,he]
    rfl

private theorem residualProblem_aux_recordStep (ht : SP E (fun u ↦ .group (g u))) (h : SP E (fun u ↦ .residualProblem_aux_pool (g u) (M u)))
    (hd : SP E (fun u ↦ .residualProblem_aux_dataRec (g u) (D u))) (hj : SP E (fun u ↦ .idx (j u))) :
    SP E (fun u ↦ .residualProblem_aux_dataRec (g u) ((M u).step (D u) (j u))) := by
  refine ht.snd.len.vec fun F l hi ↦ ?_
  have ha : SP F (fun i ↦ .element (g i.1) (g i.1 i.2)) :=
    hi.congr fun _ ↦ by simp [Value.element]
  exact (ht.pull l).residualProblem_aux_recordAt (h.pull l) (hd.pull l) ha (hj.pull l)

private theorem residualProblem_aux_poolRecords (ht : SP E (fun u ↦ .group (g u))) (h : SP E (fun u ↦ .residualProblem_aux_pool (g u) (M u))) :
    SP E (fun u ↦ .residualProblem_aux_dataRec (g u) ((M u).records (k u))) := by
  refine h.snd.len.fold (s := fun u t ↦ .residualProblem_aux_dataRec (g u) ((M u).records t))
    (ht.residualProblem_aux_initialRecords h.snd.len) (ht.residualProblem_aux_recordStorage h) ?_
  intro _ l hj hd
  refine ((ht.pull l).residualProblem_aux_recordStep (h.pull l) hd hj).congr fun j ↦ ?_
  rw [Pool.records_step]

end GroupOptimization.GroupSFM.Machine.Run

namespace GroupOptimization.GroupSFM.Machine.Run

open Polyhedra
section
open Graphic
variable {Ω : Type*} {E : Env Ω} {k m r : Ω → ℕ}
  {G : Ω → Type*} [∀ u, AddCommGroup (G u)] {g : ∀ u, Fin (m u) ≃ G u}
private theorem residualProblem_aux_planLabel {M : ∀ u, Pool (G u) (k u) (r u)} {j : ∀ u, Fin (k u)}
    {o : ∀ u, Option (Fin (r u))}
    (ht : SP E (fun u ↦ .group (g u))) (hm : SP E (fun u ↦ .residualProblem_aux_pool (g u) (M u)))
    (hj : SP E (fun u ↦ .idx (j u))) (ho : SP E (fun u ↦ .chosenIndex (o u))) :
    SP E (fun u ↦ .element (g u) (((o u).map ((M u).label (j u))).getD 0)) := by
  refine ho.fst.holds.branchOn ?_ ?_
  · intro _ l
    have hi := (ho.pull l).residualProblem_aux_readChosen fun i ↦ i.2
    refine (((hm.snd.get hj).pull l).get hi).snd.fst.congr fun i ↦ ?_
    exact congrArg (Value.element _) (residualProblem_aux_mappedChoice _ i.2 _ _).symm
  · intro _ l
    refine (ht.fst.pull l).congr fun i ↦ ?_
    rw [Option.not_isSome_iff_eq_none.mp i.2]
    rfl

end
end GroupOptimization.GroupSFM.Machine.Run

namespace GroupOptimization.GroupConstrainedIP

open Polyhedra Matrix IP GroupSFM.Machine
open scoped Classical

open ResiduePatterns Ports GainGraphs NetworkOpt

variable {G : Type} [AddCommGroup G] [Fintype G] {n e k m : ℕ}

/-- Claim 9.A. The success flag carries the answer to the original problem. -/
def SolvedFlow (g : Fin (Fintype.card G) ≃ G) (P : TableGraph G n e k)
    (b : Vec ℤ n) (out : Value) :=
  ∃ y, out = .pair (.bit true) y ∧ FlowOptimum g P b y

/-- Claim 9.A and Appendix F.3. Subtract the cost of the ordinary optimum, clear
denominators with a common positive factor and append the residual arc counts as in
(2.1). Use the capacities before capping. The multipliers cancel by balance. -/
def ResidualCost {n' e' k' : ℕ} (R : TableGraph G n' e' k')
    (Y : TableAssignment G e' k') (base original : ℚ) (factor : ℕ) :=
  let b₀ : ℚ := 2 + ∑ i, (R.hi i : ℚ)
  ∃ c : ℕ, (c : ℚ) = factor * (original - base) ∧
    R.cost Y = b₀ ^ e' * c + ∑ i, b₀ ^ i.val * (Y.x i : ℚ)

/-- Claim 9.A. Recover every feasible residual assignment at the original price
given by removing the digits and undoing the common cost factor. X₀ minimizes the
ordinary cost before imposing the label. The same recovery program handles all Y. -/
def PriceRecovery {n' e' k' : ℕ} (g : Fin (Fintype.card G) ≃ G) (P : TableGraph G n e k)
    (b : Vec ℤ n) (R : TableGraph G n' e' k') (recover : Value → (Value → Prop) → Prop) :=
  ∃ (X₀ : TableAssignment G e k) (factor : ℕ), Ordinary P (.inl b) 0 X₀ ∧
    (∀ X, Ordinary P (.inl b) 0 X → P.cost X₀ ≤ P.cost X) ∧ 0 < factor ∧
    ∀ Y, Labelled R (.inl 0) 0 Y →
      recover (withResult (flowOutput g Y)) fun result ↦
        ∃ X, result = withResult (flowOutput g X) ∧ Labelled P (.inl b) 0 X ∧
          ResidualCost R Y (P.cost X₀) (P.cost X) factor

/-- Claim 9.A. The reduction flag carries recovery data and a zero-balance instance.
The size bound includes the leading 2 of Appendix F. A single charged postprocessor
decodes every feasible target candidate before comparison, including nonoptima.
On optimal replies and infeasibility reports it solves the original problem. -/
def ReducedFlow (g : Fin (Fintype.card G) ≃ G) (P : TableGraph G n e k)
    (b : Vec ℤ n) (m C : ℕ) (post : ICode) (d f coeff : ℕ) (out : Value) :=
  ∃ (n' e' k' : ℕ) (R : TableGraph G n' e' k') (memory : Value),
    out = .pair (.bit false) (.pair memory (R.input g)) ∧ Residual R m ∧
    2 + R.dimensions ≤ C * (2 + P.dimensions) ∧
    (FlowOptimum g R 0 noResult ↔ FlowOptimum g P b noResult) ∧
    let recover := fun y ↦
      let input := Value.pair (P.input g) (.integerVector b)
      let data := Value.pair input (.pair memory y)
      fun accept ↦ Runs post d f data.words data accept coeff
    -- Optimal replies and infeasibility solve the original problem.
    (∀ y, FlowOptimum g R 0 y → recover y (FlowOptimum g P b)) ∧
    -- Feasible replies, including nonoptimal ones, preserve the price identity.
    PriceRecovery g P b R recover

/-- Section 9.1. The tie-break counts tables, not increments. -/
def zeroLabels (X : TableAssignment G e k) :=
  (Finset.univ.filter fun j ↦ X.q j = 0 ∧ X.h j ≠ 0).card

/-- Section 9.1. Among optima choose X minimizing the number of nonzero labels at trace zero. -/
def Chosen (P : TableGraph G n e k) (X : TableAssignment G e k) :=
  ResidualFlow P X ∧ totalLabel P X = P.target ∧
  ∀ Y, ResidualFlow P Y → totalLabel P Y = P.target →
    P.cost X ≤ P.cost Y ∧ (P.cost X = P.cost Y → zeroLabels X ≤ zeroLabels Y)

/-- Lemma 9.2 (Cycles of the chosen optimum), parts (i) and (ii). In each table the
increment costs sum to at most the chosen cost. The nonzero transfers and original arc
units split into at most |G| − 1 simple cycles, each meeting each table at most once.
At most |G| − 1 tables have nonzero label at zero trace. Arc counts and absolute trace
coordinates are at most m − 1. -/
theorem cyclesOfChosenOptimum :
    ∀ (P : TableGraph G n e k) X, Residual P m → Chosen P X →
      ∀ U : Fin k → Changes G,
        (∀ j, Split (P.table j) ⟨0,0,0⟩ ⟨X.q j,X.h j,X.c j⟩ (U j)) →
        (∀ j, ∃ c : Vec ℚ (U j).n,
          (∀ i, (P.table j).offers ((U j).step i) ((U j).label i) (c i)) ∧
          (∑ i, c i) ≤ X.c j) ∧
        (∃ (D : GainMultidigraph (Fin n) (StepIndex U e) G) (cs : List (SimpleCycle D)),
          RepresentsSteps P U D ∧ cs.length ≤ Fintype.card G - 1 ∧
          let arcs := cs.flatMap fun C ↦ C.arcs
          (∀ i, arcUnits arcs i = X.x i) ∧
          (∀ j i, incrementUnits arcs j i = if (U j).step i = 0 then 0 else 1) ∧
          ∀ C ∈ cs, ∀ j, (∑ i, incrementUnits C.arcs j i) ≤ 1) ∧
        zeroLabels X ≤ Fintype.card G - 1 ∧
        (∀ i, X.x i ≤ ↑(m-1)) ∧ ∀ j i, (X.q j i).natAbs ≤ m-1 := by
  intro P X hr hx U split
  obtain ⟨_,hm,valid,sep,hl,_,_,hc,hz,_,hu⟩ := hr
  obtain ⟨ha,ht,ho⟩ := hx
  choose parts eq using fun j ↦ FlowCycles.partsOfSplit (valid.2 j) (U j) (split j) (hz j).2
  let D : FlowCycles.Inventory P X := ⟨parts⟩
  have he : D.changes = U := funext eq
  subst U
  have hn : 0 ≤ X.x := hl ▸ ha.2.1
  obtain ⟨Z⟩ := D.cycles hn ha
  have size := FlowCycles.Inventory.fewCycles valid hl hc (fun j ↦ (hz j).2) sep ha ht
    (fun B hb hg hcost ↦ (hu B X hb ha).1 (hcost.antisymm (ho B hb hg).1)) Z
  have extra := FlowCycles.extraBound ha ht hz fun B hb hg hcost ↦
    (ho B hb hg).2 ((ho B hb hg).1.antisymm hcost)
  refine ⟨fun j ↦ ⟨(D.parts j).price,(D.parts j).row,(D.parts j).cost⟩,?_,
    Nat.le_sub_one_of_lt extra,?_,?_⟩
  · refine ⟨D.projected,FlowCycles.Inventory.projectedList Z,D.represents,?_,
      FlowCycles.Inventory.ordinaryCount Z hn,FlowCycles.Inventory.transferCount Z,
      FlowCycles.Inventory.visits Z⟩
    simpa [FlowCycles.Inventory.projectedList] using Nat.le_sub_one_of_lt size
  · intro i
    have := FlowCycles.Inventory.units Z i
    omega
  · intro j i
    obtain ⟨_,_⟩ := abs_le.mp (FlowCycles.Inventory.coordinate Z j i)
    omega

/-- Section 9.1. A local improvement needs at least two terminals in the region. -/
def Majority (P : TableGraph G n e k) (S : Set (Fin n)) (j : Fin k) :=
  2 ≤ (Finset.univ.filter fun i ↦ P.terminals j i ∈ S).card

/-- Lemma 9.3. Drop the label constraint, change only internal arcs and majority tables,
and require old and new trace coordinates to vanish outside S at changed tables. -/
def Improvement (P : TableGraph G n e k) (X : TableAssignment G e k) (S : Set (Fin n)) :=
  ∃ Y, ResidualFlow P Y ∧ P.cost Y < P.cost X ∧
    (∀ i, X.x i ≠ Y.x i → P.D.tail i ∈ S ∧ P.D.head i ∈ S) ∧
    ∀ j, (X.q j,X.h j) ≠ (Y.q j,Y.h j) → Majority P S j ∧
      ∀ i, P.terminals j i ∉ S → X.q j i = 0 ∧ Y.q j i = 0

namespace LocalFlows

open Finset

abbrev Data (G : Type) (e k : ℕ) := Vec ℤ e × (Fin k → Triple × G × ℚ)

def encode (X : TableAssignment G e k) : Data G e k :=
  (X.x,fun j ↦ (X.q j,X.h j,X.c j))

def decode (x : Data G e k) : TableAssignment G e k :=
  ⟨x.1,fun j ↦ (x.2 j).1,fun j ↦ (x.2 j).2.1,fun j ↦ (x.2 j).2.2⟩

private theorem at_vertex (v : Fin e → Fin n) (x y : Fin e → ℤ) :
    contribution v (x+y) = contribution v x + contribution v y := by
  ext u
  simp only [contribution, Pi.add_apply, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  split <;> simp

variable (P : TableGraph G n e k)

def net : Data G e k →+ Vec ℤ n where
  toFun x := P.D.outflow x.1 + ∑ j, contribution (P.terminals j) (x.2 j).1
  map_zero' := by ext i; simp [ArcEndpoints.outflow,contribution]
  map_add' x y := by
    simp only [ArcEndpoints.outflow,Prod.fst_add,Prod.snd_add,Pi.add_apply,at_vertex,sum_add_distrib]
    abel

def label : Data G e k →+ G where
  toFun x := totalLabel P (decode x)
  map_zero' := by simp [totalLabel,decode,evaluate]
  map_add' x y := by simp [totalLabel,decode,evaluate,add_smul,sum_add_distrib]; abel

def price : Data G e k →+ ℚ where
  toFun x := P.cost (decode x)
  map_zero' := by simp [TableGraph.cost,decode,evaluate]
  map_add' x y := by simp [TableGraph.cost,decode,evaluate,add_smul,sum_add_distrib]; abel

def arc (i : Fin e) : Data G e k →+ ℤ where
  toFun x := x.1 i
  map_zero' := rfl
  map_add' _ _ := rfl

def entry (j : Fin k) : Data G e k →+ Triple × G × ℚ where
  toFun x := x.2 j
  map_zero' := rfl
  map_add' _ _ := rfl

omit [Fintype G] in
theorem local_sum {ι H : Type} [AddCommGroup H] {X : Data G e k} {Y : ι → Data G e k}
    (s : Finset ι) (f : Data G e k →+ H) (Q : H → Prop) (hx : Q (f X))
    (hy : ∀ i, Q (f (Y i))) (hs : ∀ i j, f X ≠ f (Y i) → f X ≠ f (Y j) → i = j) :
    Q (f (X + ∑ i ∈ s, (Y i - X))) := by
  rw [map_add,map_sum]
  by_cases h : ∃ i ∈ s, f X ≠ f (Y i)
  · obtain ⟨i,hi,hn⟩ := h
    rw [sum_eq_single_of_mem i hi, map_sub, add_sub_cancel]
    · exact hy i
    intro j _ hj
    have he : f X = f (Y j) := by_contra fun h ↦ hj (hs j i h hn)
    rw [map_sub,he,sub_self]
  · push Not at h
    rw [sum_eq_zero fun i hi ↦ by rw [map_sub, h i hi,sub_self], add_zero]
    exact hx

omit [AddCommGroup G] [Fintype G] in
private theorem unique_entry {T : Table G} {a b : Triple} {h g : G} {c d : ℚ}
    (hx : T.offers a h c) (hy : T.offers b g d) (he : (a,h) = (b,g)) :
    (a,h,c) = (b,g,d) := by
  obtain ⟨i,hi⟩ := hx
  obtain ⟨j,hj⟩ := hy
  have hij := T.distinct (show ((T.row i).q,(T.row i).h) = ((T.row j).q,(T.row j).h)
    from by rw [hi,hj]; exact he)
  subst j
  have := hi.symm.trans hj
  cases this
  rfl

private theorem majority_unique {S T : Set (Fin n)} (hd : Disjoint S T) (j : Fin k)
    (hs : Majority P S j) (ht : Majority P T j) : False := by
  let A := univ.filter fun i ↦ P.terminals j i ∈ S
  let B := univ.filter fun i ↦ P.terminals j i ∈ T
  have h : Disjoint A B := Finset.disjoint_left.mpr fun _ ha hb ↦
    Set.disjoint_left.mp hd (mem_filter.mp ha).2 (mem_filter.mp hb).2
  have he := card_le_univ (A ∪ B)
  rw [card_union_of_disjoint h,Fintype.card_fin] at he
  change 2 ≤ A.card at hs
  change 2 ≤ B.card at ht
  omega

theorem no_disjoint {X : TableAssignment G e k} (hx : Chosen P X)
    {S : Fin (Fintype.card G) → Set (Fin n)} (hs : Pairwise (fun i j ↦ Disjoint (S i) (S j)))
    (hy : ∀ i, Improvement P X (S i)) : False := by
  choose Y hY hcost harc htab using hy
  let d := fun i ↦ encode (Y i) - encode X
  obtain ⟨t,_,he,ht⟩ := Decomposition.short_subsum (fun i ↦ label P (d i)) univ
  let s := tᶜ
  have hn : s.Nonempty := by
    have hcard : 0 < s.card := by
      rw [show s = tᶜ from rfl,card_compl,Fintype.card_fin]
      omega
    exact card_pos.mp hcard
  let z := encode X + ∑ i ∈ s, d i
  have hz : ResidualFlow P (decode z) := by
    have hb : net P z = 0 := by
      have h₀ : net P (encode X) = 0 := hx.1.1.2
      have hi (i) : net P (encode (Y i)) = 0 := (hY i).1.2
      simp only [z,d,map_add,map_sum,map_sub,h₀,hi,sub_zero,sum_const_zero,add_zero]
    have hbound (i) : P.lo i ≤ (decode z).x i ∧ (decode z).x i ≤ P.hi i := by
      refine local_sum (X := encode X) (Y := encode ∘ Y) s (arc i)
        (fun a ↦ P.lo i ≤ a ∧ a ≤ P.hi i) ⟨hx.1.2.1 i,hx.1.2.2.1 i⟩
        (fun j ↦ ⟨(hY j).2.1 i,(hY j).2.2.1 i⟩) ?_
      intro j k hj hk
      by_contra hne
      exact Set.disjoint_left.mp (hs hne) (harc j i hj).1 (harc k i hk).1
    refine ⟨⟨rfl,hb⟩,fun i ↦ (hbound i).1,fun i ↦ (hbound i).2,fun j ↦ ?_⟩
    refine local_sum (X := encode X) (Y := encode ∘ Y) s (entry j)
      (fun a ↦ (P.table j).offers a.1 a.2.1 a.2.2) (hx.1.2.2.2 j) (fun i ↦ (hY i).2.2.2 j) ?_
    intro i k hi hk
    by_contra hne
    exact majority_unique P (hs hne) j
      (htab i j (fun he ↦ hi (unique_entry (hx.1.2.2.2 j) ((hY i).2.2.2 j) he))).1
      (htab k j (fun he ↦ hk (unique_entry (hx.1.2.2.2 j) ((hY k).2.2.2 j) he))).1
  have hlabel : label P z = P.target := by
    have hh : ∑ i ∈ s, label P (d i) = 0 := by
      have := sum_add_sum_compl t (fun i ↦ label P (d i))
      rw [← he, add_eq_left] at this
      exact this
    unfold z
    rw [map_add, map_sum, hh,add_zero]
    exact hx.2.1
  have hp : price P (encode X) ≤ price P z := (hx.2.2 _ hz hlabel).1
  have hneg : ∑ i ∈ s, price P (d i) < 0 := by
    apply sum_neg _ hn
    intro i _
    unfold d
    rw [map_sub,sub_neg]
    exact hcost i
  unfold z at hp
  rw [map_add,map_sum] at hp
  exact (not_lt.mpr hp) (add_lt_of_neg_right _ hneg)

end LocalFlows

/-- Lemma 9.3 (Disjoint improvements). At the chosen optimum no |G| disjoint vertex sets
all admit a local improvement. -/
theorem disjointImprovements :
    ∀ (P : TableGraph G n e k) X, Capped P m → Chosen P X →
      ∀ S : Fin (Fintype.card G) → Set (Fin n),
        Pairwise (fun i j ↦ Disjoint (S i) (S j)) → ¬∀ i, Improvement P X (S i) := by
  intro P X _ hx S hs
  exact LocalFlows.no_disjoint P hx hs

/-- Lemma 9.4 (Decoding a packing). A packing in the specified coset decodes to an
assignment of label r with additive loss at most 3ma. -/
theorem decodingPacking :
    ∀ (P : TableGraph G n e k) (m κ f : ℕ) zHat reserved H (D : PricedGraph G n f),
      TestData P m κ zHat reserved H D → ∀ C : CyclePacking D.D, C.totalGain - P.target ∈ H →
        ∃ X, ResidualFlow P X ∧ totalLabel P X = P.target ∧
          P.cost X ≤ ((Toll.uses C).map D.price.val).sum + 3*m*(zHat / α m κ) := by
  intro P m κ f zHat reserved H D data C hz
  exact Decoding.packing data C hz

/-- Section 9.2. Supply an estimate with the reserved mask and the resulting test graph. -/
def estimateInput {f : ℕ} (g : Fin (Fintype.card G) ≃ G) (P : TableGraph G n e k)
    (zHat : Fractions 1) (reserved : Finset (Fin k)) (H : AddSubgroup G) (D : PricedGraph G n f) :=
  Value.pair (P.input g) (.pair (.fractions zHat)
    (.pair (.mask reserved) (.pair (subgroupInput g H) (.pricedGraph g D))))

/-- Claim 9.B and Section 9.2. Data for a surviving estimate. The budget and lengths are the ones
returned by Claim 9.B. The optimum X is absent from this input. -/
structure Survivor (P : TableGraph G n e k) (m κ : ℕ) where
  f : ℕ
  D : PricedGraph G n f
  zHat : Fractions 1
  reserved : Finset (Fin k)
  H : AddSubgroup G
  L : AddSubgroup G
  y : Fractions n
  test : TestData P m κ (zHat.val 0) reserved H D
  contains : H ≤ L
  proper : L ≠ ⊤
  charges : Charges D (zHat.val 0 / α m κ) L (Ξ₂ m κ) y.val

section
variable {κ : ℕ} {P : TableGraph G n e k}

/-- Equation (9.2). The estimate divided by α. -/
def Survivor.scale (T : Survivor P m κ) := T.zHat.val 0 / α m κ

end

section
open Finset

omit [AddCommGroup G] in
private theorem testingCostEstimate_aux_size (T : Table G) :
    T.size ≤ T.domain.card * Fintype.card G := by
  let f : Fin T.size → ↥T.domain × G := fun i ↦
    (⟨(T.row i).q, mem_image.mpr ⟨i, mem_univ _, rfl⟩⟩, (T.row i).h)
  have hi : Function.Injective f := by
    intro i j he
    exact T.distinct (congrArg (fun z : ↥T.domain × G ↦ (z.1.val,z.2)) he)
  simpa using Fintype.card_le_of_injective f hi

omit [AddCommGroup G] in
private theorem testingCostEstimate_aux_count (P : TableGraph G n e k) :
    k ≤ P.dimensions ∧ ∀ j, (P.table j).size ≤ P.dimensions * Fintype.card G := by
  have pos (j) : 1 ≤ (P.table j).domain.card := by
    let i : Fin (P.table j).size := ⟨0,(P.table j).nonempty⟩
    exact card_pos.mpr ⟨_,mem_image.mpr ⟨i,mem_univ _,rfl⟩⟩
  constructor
  · have h := sum_le_sum (s := univ) (fun j _ ↦ pos j)
    simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h
    exact h.trans (Nat.le_add_left ..)
  · intro j
    apply (testingCostEstimate_aux_size _).trans
    exact Nat.mul_le_mul_right _ ((single_le_sum (f := fun j ↦ (P.table j).domain.card)
      (fun _ _ ↦ Nat.zero_le _) (mem_univ j)).trans (Nat.le_add_left ..))

omit [AddCommGroup G] in
private theorem testingCostEstimate_aux_graph {f : ℕ} {P : TableGraph G n e k} {a : ℚ}
    {I : Finset (Fin k)} {D : PricedGraph G n f} (h : TestGraph P a I D) :
    f ≤ e + k * (P.dimensions * Fintype.card G * 9) := by
  have hh := congrArg Multiset.card h
  simp only [Multiset.card_map, Multiset.card_add, Multiset.card_bind, card_val,
    card_univ, Fintype.card_fin] at hh
  rw [hh]
  refine Nat.add_le_add ((card_le_univ _).trans (by simp)) ?_
  change ∑ j ∈ Iᶜ, (eligibleTransfers P a j).card ≤ _
  apply le_trans (sum_le_card_nsmul _ _ (P.dimensions * Fintype.card G * 9) ?_)
  · rw [smul_eq_mul]
    exact Nat.mul_le_mul_right _ ((card_le_univ _).trans (by simp))
  intro j _
  unfold eligibleTransfers
  rw [Multiset.card_bind]
  refine le_trans (sum_le_card_nsmul (univ : Finset (Fin (P.table j).size)) _ 9 ?_) ?_
  · intro i _
    simp only [Function.comp_apply,Multiset.card_map,card_val]
    exact (card_le_univ _).trans (by simp)
  rw [card_univ,Fintype.card_fin,smul_eq_mul]
  exact Nat.mul_le_mul_right _ ((testingCostEstimate_aux_count P).2 j)

private theorem testingCostEstimate_aux_nonneg {f κ : ℕ} {P : TableGraph G n e k} {z : ℚ}
    {I : Finset (Fin k)} {D : PricedGraph G n f} {H : AddSubgroup G}
    (h : TestData P m κ z I H D) : 0 ≤ D.price.val := by
  obtain ⟨O⟩ := Decoding.origins h.2.2.2.2
  obtain ⟨R,hr,⟨_,hp,_⟩,_,off⟩ := h.1
  obtain ⟨_,_,_,_,_,_,_,hc,hz,_⟩ := hr
  intro i
  rcases O.spec i with ⟨r,_,_,_,he⟩ | ⟨j,_,_,_,ho,_,he⟩
  · have hh : D.price.val i = P.price.val r := congrArg TestArc.cost he
    rw [hh,hp]
    exact (hc r).le
  · have hh : D.price.val i = (O.turn i).c := congrArg TestArc.cost he
    obtain ⟨r,he'⟩ := ((off _ _ _ _).mp ho).1
    rw [hh]
    simpa [he'] using (hz j).2 r

private theorem testingCostEstimate_aux_discard {f κ : ℕ} {P : TableGraph G n e k} {z : ℚ}
    {I : Finset (Fin k)} {D : PricedGraph G n f} {H : AddSubgroup G}
    (h : TestData P m κ z I H D) {out : Value}
    (hp : PackingReply ⟨D,z / α m κ,H⟩ m (Ξ₁ m κ) out) :
    ∀ X, Chosen P X → ¬(P.cost X ≤ z ∧ z ≤ 2 * P.cost X) := by
  rintro X hx ⟨_,hz⟩
  obtain ⟨S,_,_,hs,full⟩ := hp
  obtain ⟨Z,hg,hu⟩ := full P.target
  obtain ⟨Y,hy,ht,hc⟩ := decodingPacking P m κ f _ _ _ _ h Z hg
  have ho := (hx.2.2 Y hy ht).1
  have hn := testingCostEstimate_aux_nonneg h
  have hw : ((Toll.uses Z).map D.price.val).sum ≤
      ((2^m * Ξ₁ m κ : ℕ) : ℚ) * (z / α m κ) := by
    rw [← Decoding.Packed.unroll]
    exact le_trans (sum_le_sum_of_subset_of_nonneg
      (fun i hi ↦ hu i (List.mem_toFinset.mp hi)) (fun i _ _ ↦ hn i)) hs
  have pos : 0 < z := by
    obtain ⟨c,hc,_,i,_,rfl⟩ := h.2.2.1
    positivity
  have ha : 0 < (α m κ : ℚ) := by unfold α; positivity
  have hlt : 2 * (((2^m * Ξ₁ m κ : ℕ) : ℚ) * (z / α m κ) +
      3*m*(z / α m κ)) < z := by
    rw [← add_mul,← mul_assoc,← mul_div_assoc,div_lt_iff₀ ha]
    unfold α
    push_cast
    nlinarith [show 0 ≤ ((2:ℚ)^m * Ξ₁ m κ + 3*m) * z by positivity]
  exact (not_lt.mpr hz) (lt_of_le_of_lt
    (mul_le_mul_of_nonneg_left (ho.trans (hc.trans (add_le_add_left hw _))) (by norm_num)) hlt)

end

section

variable {Ω : Type*} {N r : Ω → ℕ}

private structure testingCostEstimate_aux_Input where
  G : Type
  [add : AddCommGroup G]
  [fin : Fintype G]
  g : Fin (Fintype.card G) ≃ G
  n : ℕ
  e : ℕ
  k : ℕ
  f : ℕ
  m : ℕ
  κ : ℕ
  P : TableGraph G n e k
  z : Fractions 1
  I : Finset (Fin k)
  H : AddSubgroup G
  D : PricedGraph G n f
  ok : TestData P m κ (z.val 0) I H D

attribute [local instance] testingCostEstimate_aux_Input.add testingCostEstimate_aux_Input.fin

local notation "Task" => testingCostEstimate_aux_Input

private def testingCostEstimate_aux_dim (u : Task) :=
  u.P.dimensions + u.m + u.κ + 2^u.m

local notation "dim" => testingCostEstimate_aux_dim

private def testingCostEstimate_aux_src (u : Task) :=
  packingInput u.m u.κ (estimateInput u.g u.P u.z u.I u.H u.D)

private theorem testingCostEstimate_aux_order (u : Task) :
    2 ≤ Fintype.card u.G ∧ Fintype.card u.G ≤ u.m := by
  obtain ⟨_,hr,_⟩ := u.ok.1
  exact ⟨hr.1,hr.2.1⟩

private theorem testingCostEstimate_aux_edges : Time dim (fun u ↦ u.f) := by
  have t : Time dim (fun u ↦ u.P.dimensions) := Small.base.mono fun u ↦ by unfold testingCostEstimate_aux_dim; have := Nat.zero_le (2 ^ u.m); omega
  have a : Time dim (fun u ↦ u.e) := t.mono fun u ↦ by unfold TableGraph.dimensions; omega
  have b := t.mono (x := fun u ↦ u.k) fun u ↦ (testingCostEstimate_aux_count u.P).1
  have c : Time dim (fun u ↦ Fintype.card u.G) :=
    Small.base.mono fun u ↦ (testingCostEstimate_aux_order u).2.trans (by unfold testingCostEstimate_aux_dim; have := Nat.zero_le (2 ^ u.m); omega)
  exact (a.add (b.mul ((t.mul c).mul (.const 9)))).mono fun u ↦
    testingCostEstimate_aux_graph u.ok.2.2.2.2

set_option maxHeartbeats 800000 in
private theorem testingCostEstimate_aux_words :
    Time dim (fun u ↦ (testingCostEstimate_aux_src u).words) := by
  have t : Time dim (fun u ↦ u.P.dimensions) := Small.base.mono fun u ↦ by unfold testingCostEstimate_aux_dim; have := Nat.zero_le (2 ^ u.m); omega
  have hn : Time dim (fun u ↦ u.n) := t.mono fun u ↦ by unfold TableGraph.dimensions; omega
  have he : Time dim (fun u ↦ u.e) := t.mono fun u ↦ by unfold TableGraph.dimensions; omega
  have hk := t.mono (x := fun u ↦ u.k) fun u ↦ (testingCostEstimate_aux_count u.P).1
  have hm : Time dim (fun u ↦ u.m) := Small.base.mono fun u ↦ by unfold testingCostEstimate_aux_dim; have := Nat.zero_le (2 ^ u.m); omega
  have hd : Time dim (fun u ↦ u.κ) := Small.base.mono fun u ↦ by unfold testingCostEstimate_aux_dim; have := Nat.zero_le (2 ^ u.m); omega
  have hg := hm.mono (x := fun u ↦ Fintype.card u.G) fun u ↦ (testingCostEstimate_aux_order u).2
  have hf := testingCostEstimate_aux_edges
  have hs : Time (fun j : Steps (fun u : Task ↦ u.k) ↦ dim j.1)
      (fun j ↦ (j.1.P.table j.2).size) :=
    ((t.mul hg).pull Sigma.fst).mono fun j ↦ (testingCostEstimate_aux_count j.1.P).2 j.2
  have ht : Time dim (fun u ↦ (Value.fixedTable u.g).words) := by
    unfold Value.fixedTable Value.groupIndex
    refine WordCost.vec hg (WordCost.vec (hg.pull Sigma.fst) ?_)
    exact WordCost.index ((hg.pull Sigma.fst).pull Sigma.fst)
  have hp : Time dim (fun u ↦ (u.P.input u.g).words) := by
    unfold TableGraph.input TableGraph.tableInput menu Value.labels Value.endpoints
      Value.groupIndex Value.integerVector Value.rats
    refine WordCost.pair (hn.add (.const 1))
      (WordCost.pair (WordCost.pair ht
        (WordCost.pair (WordCost.vec he ?_)
          (WordCost.index hg))) (WordCost.pair
        (WordCost.pair (WordCost.vec he
          (WordCost.pair ?_ ?_)) (WordCost.pair
          (WordCost.pair (WordCost.vec he (.const 1))
            (WordCost.vec he (.const 1))) (WordCost.fractions he)))
        (WordCost.vec hk (WordCost.pair
          (WordCost.vec (.const 3) ?_) (WordCost.pair
            (WordCost.vec hs (WordCost.pair
              (WordCost.vec (.const 3) (.const 1)) ?_))
            (WordCost.fractions hs))))))
    · exact WordCost.index (hg.pull Sigma.fst)
    · exact WordCost.index (hn.pull Sigma.fst)
    · exact WordCost.index (hn.pull Sigma.fst)
    · exact WordCost.index ((hn.pull Sigma.fst).pull Sigma.fst)
    · exact WordCost.index ((hg.pull Sigma.fst).pull Sigma.fst)
  have hw : Time dim (fun u ↦ (Value.pricedGraph u.g u.D).words) := by
    unfold Value.pricedGraph Value.edgeData Value.labels Value.groupIndex
    refine WordCost.pair (hn.add (.const 1))
      (WordCost.pair (WordCost.pair
        (WordCost.vec hf ?_) (WordCost.vec hf ?_))
        (WordCost.pair (WordCost.fractions hf)
          (WordCost.pair ht (WordCost.vec hf ?_))))
    · exact WordCost.index (hn.pull Sigma.fst)
    · exact WordCost.index (hn.pull Sigma.fst)
    · exact WordCost.index (hg.pull Sigma.fst)
  unfold testingCostEstimate_aux_src packingInput estimateInput subgroupInput Value.mask
  exact WordCost.pair
    (WordCost.pair (hm.add (.const 1)) (hd.add (.const 1)))
    (WordCost.pair hp (WordCost.pair
      (WordCost.fractions (.const 1)) (WordCost.pair
        (WordCost.vec hk (.const 1)) (WordCost.pair
          (WordCost.vec hg (.const 1)) hw))))

end

section
open Certificates
local notation "Task" => testingCostEstimate_aux_Input
local notation "dim" => testingCostEstimate_aux_dim
local notation "src" => testingCostEstimate_aux_src
attribute [local instance] testingCostEstimate_aux_Input.add testingCostEstimate_aux_Input.fin

private def testingCostEstimate_aux_test (u : Task) : Test u.G u.n u.f :=
  ⟨u.D, u.z.val 0 / α u.m u.κ, u.H⟩

private def testingCostEstimate_aux_request (u : Task) :=
  packingInput u.m u.κ (tollInput u.g (testingCostEstimate_aux_test u)
    (u.z.num 0) (u.z.den 0 * α u.m u.κ))

private theorem testingCostEstimate_aux_prepare :
    Act (make dim src testingCostEstimate_aux_words) testingCostEstimate_aux_request := by
  let E := make dim src testingCostEstimate_aux_words
  have input : Act E src := Act.arg E rfl
  have z : Act E (fun u ↦ .fractions u.z) := input.snd.snd.fst
  refine Act.begin (E := E) (fun _ ↦ rfl) input z (fun _ ↦ Nat.one_pos) ?_
  have arg : SP E src := Run.arg E
  have hm : SP E (fun u ↦ .idx u.m) := arg.fst.fst
  have hk : SP E (fun u ↦ .idx u.κ) := arg.fst.snd
  have pow : SP E (fun u ↦ .idx (2^u.m)) := by
    refine hm.fold (s := fun _ i ↦ .idx (2^i)) (Run.one E) ⟨?_,.const 0⟩ ?_
    · have hp : Time E.N (fun u ↦ 2^u.m) := Small.base.mono fun u ↦ Nat.le_add_left ..
      exact ((hp.add (.const 1)).pull Sigma.fst).mono fun i ↦
        Nat.add_le_add_right (Nat.pow_le_pow_right (by decide) i.2.isLt.le) 1
    intro F _ _ acc
    exact (acc.mul (Run.const F 2)).congr fun _ ↦ by rw [pow_succ]
  have hΞ : SP E (fun u ↦ .idx (Ξ₁ u.m u.κ)) :=
    (Run.one E).add (((Run.const E 2).mul ((hm.mul hk).add (Run.one E))).mul
      (hk.add (Run.one E)))
  have ha : SP E (fun u ↦ .idx (α u.m u.κ)) :=
    (Run.const E 4).mul (((pow.mul hΞ).add ((Run.const E 3).mul hm)).add (Run.one E))
  have frac : SP E (fun u ↦ .fractions u.z) := arg.snd.snd.fst
  have num := frac.fst.get (i := fun _ ↦ (0 : Fin 1)) (Run.zero E)
  have den := frac.snd.get (i := fun _ ↦ (0 : Fin 1)) (Run.zero E)
  have vd : SP E (fun u ↦ .rat (↑(u.z.den 0 * α u.m u.κ) : ℚ)) :=
    (den.mulQ ha.castQ).congr fun u ↦ by rw [Nat.cast_mul]
  have tail := arg.snd.snd.snd.snd
  exact arg.fst.both (tail.snd.both ((num.both vd).both tail.fst))

/-- The false branch drops the packing mask. The true branch copies the reply. -/
private def testingCostEstimate_aux_read : ICode :=
  let a := ICode.rational (.prim .fst)
  .branch a (.pair a (.rational (.prim .snd))) (.pair a a)

private theorem testingCostEstimate_aux_readRun (b : Bool) (y : Value) :
    let x := Value.pair (.bit b) y
    ∃ c, IExec testingCostEstimate_aux_read x c (if b then withResult y else noResult) ∧
      c.time ≤ (x.words + 2)^6 ∧ c.bits ≤ x.width := by
  let x := Value.pair (.bit b) y
  have ha : IExec (.rational (.prim .fst)) x (.step x (.bit b)) (.bit b) :=
    .rational (.prim rfl)
  have hb : IExec (.rational (.prim .snd)) x (.step x y) y := .rational (.prim rfl)
  cases b
  · refine ⟨_,.branchF ha (.pair ha ha),?_,?_⟩
    · simp only [x,Cost.join,Cost.pair,Cost.formPair,Cost.step,Value.words]
      ring_nf
      linarith only [Nat.zero_le y.words, Nat.zero_le (y.words ^ 2), Nat.zero_le (y.words ^ 3),
        Nat.zero_le (y.words ^ 4), Nat.zero_le (y.words ^ 5), Nat.zero_le (y.words ^ 6)]
    simp [x,Cost.join,Cost.pair,Cost.formPair,Cost.step,Value.width]
  · refine ⟨_,.branchT ha (.pair ha hb),?_,?_⟩
    · simp only [x,Cost.join,Cost.pair,Cost.formPair,Cost.step,Value.words]
      ring_nf
      linarith only [Nat.zero_le y.words, Nat.zero_le (y.words ^ 2), Nat.zero_le (y.words ^ 3),
        Nat.zero_le (y.words ^ 4), Nat.zero_le (y.words ^ 5), Nat.zero_le (y.words ^ 6)]
    simp [x,Cost.join,Cost.pair,Cost.formPair,Cost.step,Value.width]

private def testingCostEstimate_aux_answer (u : Task) (out : Value) :=
  (out = noResult ∧ ∀ X, Chosen u.P X →
    ¬(u.P.cost X ≤ u.z.val 0 ∧ u.z.val 0 ≤ 2*u.P.cost X)) ∨
  ∃ (L : AddSubgroup u.G) (y : Fractions u.n), u.H ≤ L ∧ L ≠ ⊤ ∧
    out = withResult (.pair (subgroupInput u.g L) (.fractions y)) ∧
    Charges u.D (u.z.val 0 / α u.m u.κ) L (Ξ₂ u.m u.κ) y.val

private theorem testingCostEstimate_aux_vertex :
    ∃ (q : ICode) (time bits : ℕ × ℕ → ℕ), Computable time ∧ Computable bits ∧
      ∀ u : Task, Runs q (time (u.m,u.κ)) (bits (u.m,u.κ)) (u.n+u.f)
        (testingCostEstimate_aux_request u) fun out ↦
          ∃ b y, out = .pair (.bit b) y ∧
            testingCostEstimate_aux_answer u (if b then withResult y else noResult) := by
  obtain ⟨q,d,w,hd,hw,prog⟩ := vertexLengths.2
  refine ⟨q,d,w,hd,hw,fun u ↦ ?_⟩
  have ho := testingCostEstimate_aux_order u
  have hz : 0 < u.z.val 0 := by
    obtain ⟨c,hc,_,i,_,hh⟩ := u.ok.2.2.1
    rw [hh]; positivity
  have ha : 0 < α u.m u.κ := by unfold α; positivity
  have hr := prog u.m u.κ (ho.1.trans ho.2) u.ok.2.1 u.G u.g
    (testingCostEstimate_aux_test u) (u.z.num 0) (u.z.den 0 * α u.m u.κ) ho.2
    (testingCostEstimate_aux_nonneg u.ok) (div_pos hz (by exact_mod_cast ha))
    (Nat.mul_pos (u.z.pos 0) ha) (by
      simp [testingCostEstimate_aux_test,Fractions.val,div_mul_eq_div_div])
  obtain ⟨t,out,run,hc,ht,hb,h⟩ := hr
  refine ⟨t,out,run,hc,ht,hb,?_⟩
  rcases h with hp | ⟨L,y,he,_,hl,hp,hy⟩
  · have bad := testingCostEstimate_aux_discard u.ok hp
    obtain ⟨S,x,he,_⟩ := hp
    exact ⟨false,_,he,.inl ⟨rfl,bad⟩⟩
  · exact ⟨true,_,he,.inr ⟨L,y,hl,hp,rfl,hy⟩⟩

end

private theorem testingCostEstimate_aux_base (s w m k : ℕ) :
    s + m + k + 2^m + w + 2 ≤ (s + w + 2)^(m + k + 3) := by
  let x := s + w + 2
  have hx : 2 ≤ x := by unfold x; omega
  have hk := (Nat.lt_two_pow_self (n := m+k)).le.trans
    (Nat.pow_le_pow_left hx (m+k))
  have hm := (Nat.pow_le_pow_left hx m).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right m k))
  have hv : x ≤ x^(m+k+1) := Nat.le_self_pow (by omega) _
  have he : x^(m+k) ≤ x^(m+k+1) := Nat.pow_le_pow_right (by omega) (by omega)
  change _ ≤ x^(m+k+3)
  rw [show m+k+3 = m+k+1+2 by omega, pow_add]
  have hh : 4 ≤ x^2 := Nat.pow_le_pow_left hx 2
  apply le_trans _ (Nat.mul_le_mul_left _ hh)
  change s + w + 2 ≤ _ at hv
  omega

private theorem testingCostEstimate_aux_combine {x d a r t p : ℕ} (hx : 2 ≤ x)
    (hr : r ≤ x^a) (ht : t ≤ (x^a)^d) (hp : p ≤ (t + 2)^6) :
    r + (t + p + 1) + 1 ≤ x^((a * (d+1) + 2) * 6 + 2) := by
  let D := a * (d+1)
  have hr' : r ≤ x^D := hr.trans (Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_right _ (by omega)))
  have ht' : t ≤ x^D := ht.trans (by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ (by omega)))
  have h1 : 1 ≤ x^D := Nat.one_le_pow _ _ (by omega)
  have h4 : 4 ≤ x^2 := Nat.pow_le_pow_left hx 2
  have h2 : x^D * 4 ≤ x^(D+2) := by rw [pow_add]; exact Nat.mul_le_mul_left _ h4
  have h3 : t + 2 ≤ x^(D+2) := by omega
  have h6 : x^(D+2) ≤ (x^(D+2))^6 := Nat.le_self_pow (by decide) _
  have h7 := hp.trans (Nat.pow_le_pow_left h3 6)
  rw [pow_add, pow_mul]
  exact le_trans (by omega) (Nat.mul_le_mul_left ((x^(D+2))^6) h4)

section
local notation "Task" => testingCostEstimate_aux_Input
local notation "dim" => testingCostEstimate_aux_dim
local notation "src" => testingCostEstimate_aux_src

private theorem testingCostEstimate_aux_program :
    ∃ (q : ICode) (time bits : ℕ × ℕ → ℕ), Computable time ∧ Computable bits ∧
    ∀ u : Task, Runs q (time (u.m,u.κ)) (bits (u.m,u.κ)) u.P.dimensions
      (src u) (testingCostEstimate_aux_answer u) := by
  obtain ⟨q,d,w,hd,hw,call⟩ := testingCostEstimate_aux_vertex
  obtain ⟨p,r,prep,ht,hb⟩ := testingCostEstimate_aux_prepare
  have hn : Time dim (fun u ↦ u.n) := Small.base.mono fun u ↦ by
    unfold testingCostEstimate_aux_dim TableGraph.dimensions
    have := Nat.zero_le (2 ^ u.m)
    omega
  have hsize := hn.add testingCostEstimate_aux_edges
  obtain ⟨a,ha⟩ := Time.bound ((ht.add hsize).add (.const 2))
  obtain ⟨b,hb'⟩ := (hb.add hsize.of_time).add (.const 2)
  let A (i : ℕ × ℕ) := (i.1 + i.2 + 3) * a
  let B (i : ℕ × ℕ) := (i.1 + i.2 + 3) * b
  let time (i : ℕ × ℕ) := (A i * (d i + 1) + 2) * 6 + 2
  let bits (i : ℕ × ℕ) := B i * (w i + 1)
  have add := Primrec.nat_add.to_comp
  have mul := Primrec.nat_mul.to_comp
  have c : Computable (fun i : ℕ × ℕ ↦ i.1 + i.2 + 3) :=
    add.comp (add.comp Computable.fst Computable.snd) (Computable.const 3)
  have ct : Computable time := add.comp (mul.comp
    (add.comp (mul.comp (mul.comp c (.const a)) (add.comp hd (.const 1))) (.const 2))
      (.const 6)) (.const 2)
  have cb : Computable bits := mul.comp (mul.comp c (.const b)) (add.comp hw (.const 1))
  refine ⟨.comp p (.comp q testingCostEstimate_aux_read),time,bits,ct,cb,fun u ↦ ?_⟩
  obtain ⟨t,_,run,_,cost,width,flag,y,rfl,correct⟩ := call u
  obtain ⟨v,read,hv,hw'⟩ := testingCostEstimate_aux_readRun flag y
  have exec := (prep u).comp (run.comp read)
  refine ⟨_,_,exec,(Seed.Integral.noCalls exec).1,?_,?_,correct⟩
  · rw [one_mul]
    have hh : (r u).time + (u.n+u.f) + 2 ≤ (u.P.dimensions+2)^A (u.m,u.κ) := by
      unfold A
      rw [pow_mul]
      exact (ha u).trans (Nat.pow_le_pow_left (testingCostEstimate_aux_base _ 0 _ _) _)
    have hz := (Seed.Euclidean.integer_sized run).2.2.2.1
    simp only [one_mul] at cost
    exact testingCostEstimate_aux_combine (a := A (u.m,u.κ)) (d := d (u.m,u.κ))
      (by omega) (by omega) (cost.trans (Nat.pow_le_pow_left (by omega) _))
      (hv.trans (Nat.pow_le_pow_left (Nat.add_le_add_right hz _) _))
  · rw [one_mul]
    let x := u.P.dimensions + (src u).width + 2
    have hx : 2 ≤ x := by unfold x; omega
    have hh : (r u).bits + (u.n+u.f) + 2 ≤ x^B (u.m,u.κ) := by
      unfold B
      rw [pow_mul]
      exact (hb' u (src u).width le_rfl).trans
        (Nat.pow_le_pow_left (testingCostEstimate_aux_base _ _ _ _) _)
    have hw₁ := (Seed.Euclidean.integer_sized (prep u)).2.2.2.2
    have hw₂ := hw'.trans (Seed.Euclidean.integer_sized run).2.2.2.2
    have hw₃ : (r u).bits ≤ x^bits (u.m,u.κ) :=
      le_trans (by omega : (r u).bits ≤ x^B (u.m,u.κ))
        (Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))
    have hw₄ : t.bits ≤ x^bits (u.m,u.κ) := by
      rw [one_mul] at width
      unfold bits
      rw [pow_mul]
      exact width.trans ((Nat.pow_le_pow_left (by omega :
        u.n + u.f + (testingCostEstimate_aux_request u).width + 2 ≤ x^B (u.m,u.κ)) _).trans
        (Nat.pow_le_pow_right (by positivity) (Nat.le_succ _)))
    exact max_le hw₃ (max_le hw₄ (hw₂.trans hw₄))

end

/-- Claim 9.B (Testing a cost estimate). Under (9.1)–(9.2) in the proof of Theorem 9.1,
discard an estimate or return a proper subgroup containing H and vertex lengths of total
at most Ξ₂ charging every closed walk outside that subgroup at least one. Never discard
a two-approximation. -/
theorem testingCostEstimate :
    ∃ (q : ICode) (time bits : ℕ × ℕ → ℕ), Computable time ∧ Computable bits ∧
    ∀ m κ : ℕ,
      let d := time (m,κ)
      let b := bits (m,κ)
      ∀ (G : Type) [AddCommGroup G] [Fintype G]
      (g : Fin (Fintype.card G) ≃ G) {n e k f : ℕ} (P : TableGraph G n e k)
      (zHat : Fractions 1) reserved H (D : PricedGraph G n f),
      TestData P m κ (zHat.val 0) reserved H D →
      let data := estimateInput g P zHat reserved H D
      Runs q d b P.dimensions (packingInput m κ data) fun out ↦
        (out = noResult ∧ ∀ X, Chosen P X →
          ¬(P.cost X ≤ zHat.val 0 ∧ zHat.val 0 ≤ 2*P.cost X)) ∨
        ∃ (L : AddSubgroup G) (y : Fractions n), H ≤ L ∧ L ≠ ⊤ ∧
          out = withResult (.pair (subgroupInput g L) (.fractions y)) ∧
          Charges D (zHat.val 0 / α m κ) L (Ξ₂ m κ) y.val := by
  obtain ⟨q,time,bits,ht,hb,h⟩ := testingCostEstimate_aux_program
  refine ⟨q,time,bits,ht,hb,?_⟩
  intro m κ d b G _ _ g n e k f P z I H D data
  exact h { G, g, n, e, k, f, m, κ, P, z, I, H, D, ok := data }

/-- Appendix F.2. Arc budget lost when forming pieces. -/
def Ξ₃ (Θ : ℚ) := ⌈Θ / δ⌉₊

/-- Appendix F.2. Number of pairs in the cover. -/
def Ξ₄ (m : ℕ) (Θ : ℚ) := 2*m*(Ξ₃ Θ+m)

/-- Appendix F.2. Number of exceptional occurrences. -/
def Ξ₅ (m : ℕ) (Θ : ℚ) := Ξ₃ Θ + Ξ₄ m Θ

/-- Lemma 9.5. Encode m and Θ explicitly. Extra arcs, cycles and the family I are absent. -/
def coverInput (D : NetworkOpt.Digraph Unit n e) (d : Fractions e) (m : ℕ) (Θ : Fractions 1) :=
  Value.pair (.pair (.idx m) (.fractions Θ)) (.pair (.idx n)
    (.pair (.vec e fun i ↦ .endpoints (D.tail i,D.head i)) (.fractions d)))

/-- Appendix F.2. Try δ and the distance breakpoints of each closed ball.
For a backward ball the distance runs from the vertex to v. -/
def CandidateRadius {H : Type} {f : ℕ} (D : NetworkOpt.Digraph H n f) (d : Vec ℚ f)
    (p : BallPair n) (forward : Bool) :=
  let r := if forward then p.plus else p.minus
  let reaches := fun x t ↦ if forward then NearBy D d p.u x t else NearBy D d x p.v t
  δ ≤ r ∧ r ≤ 2*δ ∧ (r = δ ∨ ∃ x, reaches x r ∧ ∀ t, reaches x t → r ≤ t)

/-- Lemma 9.5 and Claim 9.C. These restrictions apply to every list tried, independently
of the family and cycles. Each pair has forward distance at most δ and two legal radii. -/
def CandidateList {H : Type} {f : ℕ} (D : NetworkOpt.Digraph H n f) (d : Vec ℚ f)
    (limit : ℕ) (ps : List (BallPair n)) :=
  ps.length ≤ limit ∧ ∀ p ∈ ps, NearBy D d p.u p.v δ ∧ ∀ b, CandidateRadius D d p b

/-- Lemma 9.5 (i)–(iii). For a given hidden family and collection of cycles,
some enumerated list satisfies all three bounds. Count occurrences with multiplicity,
including occurrences of the extra unit-length arcs of A. -/
def CoversCollection {f : ℕ} (D : NetworkOpt.Digraph Unit n e) (d : Vec ℚ e)
    (m : ℕ) (Θ : ℚ) (lists : List (List (BallPair n))) (I : Set (Set (Fin n)))
    (A : NetworkOpt.Digraph Unit n f) (w : Vec ℚ f) (cs : List (SimpleCycle A)) :=
  let arcs := cs.flatMap fun C ↦ C.arcs
  let occ : List (Occurrence n) := arcs.map fun i ↦ ⟨A.tail i, A.head i, w i⟩
  (arcs.map w).sum ≤ Θ →
    ∃ ps ∈ lists,
      (∀ p ∈ ps, GoodPair D d I p) ∧
      exceptions D d ps occ ≤ Ξ₅ m Θ ∧
      (∀ p ∈ ps, ∀ b, crossings (balls D d p b) occ ≤ 2*Ξ₃ Θ)

section

private theorem coverByPairsOfBalls_aux_ceil (p q : ℕ) :
    Ξ₃ (p / ((q : ℚ) + 1)) = (p * 16 + q) / (q+1) := by
  have h (k : ℕ) : Ξ₃ (p / ((q : ℚ) + 1)) ≤ k ↔ (p * 16 + q) / (q+1) ≤ k := by
    rw [Ξ₃,Nat.ceil_le,δ,div_le_iff₀ (by norm_num),div_le_iff₀ (by positivity)]
    have he : (p : ℚ) ≤ (k : ℚ) * (1 / 16) * (q + 1) ↔ p * 16 ≤ k * (q+1) := by
      rw [← Nat.cast_le (α := ℚ)]
      push_cast
      constructor <;> intro t <;> linarith
    rw [he]
    conv_rhs => rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul (by omega), Nat.succ_mul]
    omega
  exact le_antisymm ((h _).mpr le_rfl) ((h _).mp le_rfl)

private theorem coverByPairsOfBalls_aux_bounds :
    EffectiveBound (fun _ ↦ Ξ₃) ∧ EffectiveBound Ξ₄ ∧ EffectiveBound Ξ₅ := by
  have h : EffectiveBound (fun _ ↦ Ξ₃) := by
    unfold EffectiveBound
    simp only [coverByPairsOfBalls_aux_ceil]
    exact (Primrec.nat_div.comp
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.fst.comp .snd) (.const 16))
        (Primrec.snd.comp .snd))
      (Primrec.nat_add.comp (Primrec.snd.comp .snd) (.const 1))).to_comp
  have k : EffectiveBound Ξ₄ := Primrec.nat_mul.to_comp.comp
    (Primrec.nat_mul.to_comp.comp (.const 2) .fst) (Primrec.nat_add.to_comp.comp h .fst)
  exact ⟨h,k,Primrec.nat_add.to_comp.comp h k⟩

variable {D : NetworkOpt.Digraph Unit n e} {d : Vec ℚ e} {u v : Fin n} {t : ℚ}

private theorem coverByPairsOfBalls_aux_reach :
    NearBy D d u v t ↔ Balls.Reach D d u v t := by
  constructor
  · rintro ⟨⟨a,b,l,h⟩,rfl,rfl,ht⟩
    exact ⟨_,l,h,ht,rfl⟩
  · rintro ⟨_,l,h,ht,_⟩
    exact ⟨⟨u,v,l,h⟩,rfl,rfl,ht⟩

/-- Remove loops without increasing length. Distinct tails suffice for the bound. -/
private theorem coverByPairsOfBalls_aux_shorten (hd : 0 ≤ d) {l : List (Fin e)}
    (h : Follows D u l v) :
    ∃ r, Follows D u r v ∧ (r.map D.tail).Nodup ∧ (r.map d).sum ≤ (l.map d).sum := by
  induction l generalizing u with
  | nil => exact ⟨[],h,by simp,le_rfl⟩
  | cons a l ih =>
    obtain ⟨hu,hl⟩ := h
    obtain ⟨r,hr,hn,hc⟩ := ih hl
    by_cases ha : D.tail a ∈ r.map D.tail
    · obtain ⟨b,hb,he⟩ := List.mem_map.mp ha
      obtain ⟨x,y,rfl⟩ := List.append_of_mem hb
      obtain ⟨z,_,hs⟩ := (follows_append ..).mp hr
      have hz := hs.1.symm.trans (he.trans hu)
      refine ⟨b :: y,hz ▸ hs,(List.nodup_append.mp (by simpa using hn :
        (x.map D.tail ++ (b :: y).map D.tail).Nodup)).2.1,?_⟩
      rw [List.map_append,List.sum_append] at hc
      simp only [List.map_cons,List.sum_cons] at hc ⊢
      linarith [Toll.sum_nonneg (fun i ↦ hd i) x,show 0 ≤ d a from hd a]
    · exact ⟨a::r,⟨hu,hr⟩,List.nodup_cons.mpr ⟨ha,hn⟩,by simpa using hc⟩

/-- Truncated shortest distance to the destination v with at most i edges. -/
private def coverByPairsOfBalls_aux_dist (D : NetworkOpt.Digraph Unit n e) (d : Vec ℚ e)
    (v : Fin n) : ℕ → Fin n → ℚ
  | 0, x => if x = v then 0 else 1
  | i+1, x =>
    let y := coverByPairsOfBalls_aux_dist D d v i
    ((List.finRange e).map fun a ↦
      if D.tail a = x then d a + y (D.head a) else 1).foldr min (y x)

local notation "distB" => coverByPairsOfBalls_aux_dist

private theorem coverByPairsOfBalls_aux_minimum (xs : List ℚ) (z : ℚ) :
    xs.foldr min z ≤ z ∧ (∀ x ∈ xs, xs.foldr min z ≤ x) ∧
      (xs.foldr min z = z ∨ xs.foldr min z ∈ xs) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldr_cons]
    refine ⟨(min_le_right ..).trans ih.1,?_,?_⟩
    · intro y hy
      rcases List.mem_cons.mp hy with rfl|hy
      · exact min_le_left ..
      · exact (min_le_right ..).trans (ih.2.1 _ hy)
    rcases min_choice x (xs.foldr min z) with he | he
    · exact .inr (by rw [he]; simp)
    · rw [he]
      exact ih.2.2.imp_right (List.mem_cons_of_mem _)

private theorem coverByPairsOfBalls_aux_attain (hd : 0 ≤ d) (v : Fin n) (i : ℕ) (u : Fin n) :
    distB D d v i u ≤ 1 ∧ (distB D d v i u = 1 ∨
      ∃ l, Follows D u l v ∧ distB D d v i u = (l.map d).sum) := by
  induction i generalizing u with
  | zero =>
    rw [coverByPairsOfBalls_aux_dist]
    split
    · exact ⟨zero_le_one,.inr ⟨[],‹u = v›,rfl⟩⟩
    · exact ⟨le_rfl,.inl rfl⟩
  | succ i ih =>
    rw [coverByPairsOfBalls_aux_dist]
    generalize hl : List.map _ (List.finRange e) = xs
    obtain ⟨hle,_,h⟩ := coverByPairsOfBalls_aux_minimum xs (distB D d v i u)
    have hc := hle.trans (ih u).1
    refine ⟨hc,?_⟩
    rcases h with h|h
    · rw [h]; exact (ih u).2
    rw [← hl] at h
    obtain ⟨a,_,ha⟩ := List.mem_map.mp h
    rw [hl] at ha
    split at ha
    · rename_i he
      rcases (ih (D.head a)).2 with h|⟨l,hf,heq⟩
      · exact .inl (by rw [h] at ha; linarith [show 0 ≤ d a from hd a])
      exact .inr ⟨a::l,⟨he,hf⟩,by rw [← ha,heq,List.map_cons,List.sum_cons]⟩
    · exact .inl ha.symm

private theorem coverByPairsOfBalls_aux_le {l : List (Fin e)} (h : Follows D u l v)
    (i : ℕ) (hi : l.length ≤ i) : distB D d v i u ≤ (l.map d).sum := by
  induction i generalizing u l with
  | zero =>
    have := List.length_eq_zero_iff.mp (by omega : l.length = 0)
    subst l
    change u = v at h
    simp [coverByPairsOfBalls_aux_dist,h]
  | succ i ih =>
    rw [coverByPairsOfBalls_aux_dist]
    generalize hl : List.map _ (List.finRange e) = xs
    obtain ⟨hz,he,_⟩ := coverByPairsOfBalls_aux_minimum xs (distB D d v i u)
    cases l with
    | nil => exact hz.trans (ih h (Nat.zero_le _))
    | cons a l =>
      rw [List.map_cons,List.sum_cons]
      have hh := ih h.2 (by simpa using hi)
      apply le_trans _ (add_le_add_right hh (d a))
      apply he
      rw [← hl]
      exact List.mem_map.mpr ⟨a,by simp,ite_eq_left h.1⟩

private theorem coverByPairsOfBalls_aux_iff (hd : 0 ≤ d) (ht : t < 1) :
    NearBy D d u v t ↔ distB D d v n u ≤ t := by
  constructor
  · rintro ⟨⟨a,b,l,h⟩,rfl,rfl,hl⟩
    obtain ⟨r,hr,hn,hc⟩ := coverByPairsOfBalls_aux_shorten hd h
    have hlen : r.length ≤ n := by
      simpa using hn.length_le_card
    exact (coverByPairsOfBalls_aux_le hr _ hlen).trans (hc.trans hl)
  · intro h
    rcases (coverByPairsOfBalls_aux_attain (D := D) hd v n u).2 with he | ⟨l,hf,he⟩
    · exact (ht.not_ge (he ▸ h)).elim
    · exact ⟨⟨u,v,l,hf⟩,rfl,rfl,he ▸ h⟩

end

section
open GroupSFM.Schrijver
local notation "distB" => coverByPairsOfBalls_aux_dist
variable {Ω : Type*} {E : Env Ω} {r s : Ω → ℕ}
    {D : ∀ i, NetworkOpt.Digraph Unit (r i) (s i)}
    {d : ∀ i, Vec ℚ (s i)} {v u : ∀ i, Fin (r i)}

private theorem coverByPairsOfBalls_aux_minRun {xs : Ω → List ℚ} {z : Ω → ℚ}
    (h : SP E (fun i ↦ .list .rat (xs i))) (hz : SP E (fun i ↦ .rat (z i))) :
    SP E (fun i ↦ .rat ((xs i).foldr min (z i))) := by
  refine h.select (g := fun i ys ↦ .rat (ys.foldr min (z i))) hz ?_ ?_
  · intro i a l
    simp only [List.foldr_cons]
    rcases min_choice a (l.foldr min (z i)) with he|he
    · rw [he]; exact .inr ⟨le_rfl,le_rfl⟩
    · exact .inl (by rw [he])
  · intro F _ a l ha hl
    exact ha.minQ hl

private theorem coverByPairsOfBalls_aux_width (D : NetworkOpt.Digraph Unit n e)
    (d : Vec ℚ e) (v : Fin n) (hd : 0 ≤ d) (i : ℕ) :
    (Value.rats (distB D d v i)).width ≤ 2 * (e * (Value.rats d).width + 1) + 1 := by
  apply Value.rats_width
  intro x
  have h := coverByPairsOfBalls_aux_attain (D := D) hd v i x
  have hc : Clears (denominators d) (distB D d v i x) ∧ 0 ≤ distB D d v i x := by
    rcases h.2 with he|⟨l,hf,he⟩
    · rw [he]; exact ⟨Clears.one _,zero_le_one⟩
    rw [he]
    refine ⟨?_,Toll.sum_nonneg (fun j ↦ hd j) l⟩
    clear he hf
    induction l with
    | nil => exact Clears.zero _
    | cons a l ih =>
      rw [List.map_cons,List.sum_cons]
      exact (denominator_clears d a).add ih
  exact (hc.1.unit_size (denominator_pos _) hc.2 h.1).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left 2
      (denominator_size (by simp) (Value.rats_entry d))) 1)

set_option maxHeartbeats 600000 in
private theorem coverByPairsOfBalls_aux_distSteps {t : Ω → ℕ}
    (ht : SP E (fun i ↦ .idx (t i))) (hn : SP E (fun i ↦ .idx (r i)))
    (arcs : SP E (fun i ↦ .vec (s i) fun a ↦ .endpoints ((D i).tail a,(D i).head a)))
    (cost : SP E (fun i ↦ .rats (d i))) (hd : ∀ i, 0 ≤ d i)
    (hv : SP E (fun i ↦ .idx (v i).val)) :
    SP E (fun i ↦ .rats (distB (D i) (d i) (v i) (t i))) := by
  refine cost.share fun F l hc hw ↦ ?_
  have n' := hn.pull l
  refine (ht.pull l).fold (s := fun i j ↦ .rats (distB (D i) (d i) (v i) j)) ?_ ⟨?_,?_⟩ ?_
  · refine n'.vector fun J k hx ↦ ?_
    exact (hx.eqFin (hv.pull (k.trans l))).iteQ (Run.zeroQ J) (Run.oneQ J)
  · exact ((n'.idx_time.add n'.idx_time).add (.const 1) |>.pull Sigma.fst).mono fun i ↦ by
      simp [Value.rats,Value.words]
  · have w := ((Small.const 2).mul ((hc.len.idx_time.of_time.mul hw).add (.const 1))).add
      (.const 1)
    exact ((w.pull Sigma.fst).restrict fun _ _ h ↦ h.1).mono fun i ↦
      coverByPairsOfBalls_aux_width _ _ _ (hd i.1) _
  intro J k _ prev
  refine (n'.pull k).vector fun K j hx ↦ ?_
  let p := j.trans k
  let y := fun i : Steps t ↦ distB (D i.1) (d i.1) (v i.1) i.2.val
  let f := fun (i : Steps (fun i : Steps t ↦ r i.1)) (a : Fin (s i.1.1)) ↦
    if (D i.1.1).tail a = i.2 then d i.1.1 a + y i.1 ((D i.1.1).head a) else 1
  have hy : SP K (fun i ↦ .rats (y i.1)) := prev.pull j
  have hdx := hc.pull p
  have hlist : SP K (fun i ↦ .list .rat ((List.finRange (s i.1.1)).map (f i))) := by
    refine hdx.len.finRange.listMap (f := f) (d := fun _ ↦ .rat) ?_
    intro M b ha
    let a := fun i : Scan (fun i : Steps (fun i : Steps t ↦ r i.1) ↦ List.finRange (s i.1.1)) ↦
      (List.finRange (s i.1.1.1)).get i.2
    have edge := (arcs.pull (b.trans (p.trans l))).get (i := a) ha
    exact (edge.fst.eqFin (hx.pull b)).iteQ
      (((hdx.pull b).entry (j := a) ha).addQ ((hy.pull b).entry edge.snd)) (Run.oneQ M)
  exact coverByPairsOfBalls_aux_minRun hlist (hy.entry hx)

private theorem coverByPairsOfBalls_aux_distRun (hn : SP E (fun i ↦ .idx (r i)))
    (arcs : SP E (fun i ↦ .vec (s i) fun a ↦ .endpoints ((D i).tail a,(D i).head a)))
    (cost : SP E (fun i ↦ .rats (d i))) (hd : ∀ i, 0 ≤ d i)
    (hv : SP E (fun i ↦ .idx (v i).val)) :
    SP E (fun i ↦ .rats (distB (D i) (d i) (v i) (r i))) := by
  exact coverByPairsOfBalls_aux_distSteps hn hn arcs cost hd hv

end

section

open Certificates
variable (D : NetworkOpt.Digraph Unit n e) (d : Fractions e)
local notation "distB" => coverByPairsOfBalls_aux_dist

private def coverByPairsOfBalls_aux_radius (q : ℚ) :=
  if δ ≤ q ∧ q ≤ 2*δ then q else δ

local notation "radiusB" => coverByPairsOfBalls_aux_radius

private def coverByPairsOfBalls_aux_den (d : Fractions e) := 16 * factor d
local notation "denB" => coverByPairsOfBalls_aux_den

private theorem coverByPairsOfBalls_aux_pos : 0 < denB d :=
  Nat.mul_pos (by decide) (positive d)

private def coverByPairsOfBalls_aux_pair (u v x y : Fin n) : BallPair n :=
  let r := radiusB (distB D d.val x n u)
  let s := radiusB (distB D d.val v n y)
  ⟨u,v,⟨fun i ↦ ⌊(if i = 0 then r else s) * denB d⌋,
    fun _ ↦ denB d,fun _ ↦ coverByPairsOfBalls_aux_pos d⟩⟩

local notation "pairB" => coverByPairsOfBalls_aux_pair

private theorem coverByPairsOfBalls_aux_num (hd : 0 ≤ d.val) (x y : Fin n) :
    let r := radiusB (distB D d.val y n x)
    (↑⌊r * denB d⌋ : ℚ) = r * denB d := by
  have hδ : δ * (denB d : ℚ) = ((factor d : ℤ) : ℚ) := by
    simp only [δ,coverByPairsOfBalls_aux_den,Nat.cast_mul,Nat.cast_ofNat,Int.cast_natCast]
    ring
  have h (l : List (Fin e)) : ∃ c : ℤ, (l.map d.val).sum * (denB d : ℚ) = c := by
    induction l with
    | nil => exact ⟨0,by simp⟩
    | cons a l ih =>
      obtain ⟨b,hb⟩ := ih
      have hf : ((clearVec d a : ℤ) : ℚ) = (factor d : ℚ) * d.val a := congrFun (cleared d) a
      refine ⟨16 * clearVec d a + b,?_⟩
      rw [List.map_cons,List.sum_cons,add_mul,hb,Int.cast_add,Int.cast_mul,hf]
      simp only [coverByPairsOfBalls_aux_den,Nat.cast_mul,Nat.cast_ofNat,Int.cast_ofNat]
      ring
  dsimp only [coverByPairsOfBalls_aux_radius]
  split
  · rename_i hr
    rcases (coverByPairsOfBalls_aux_attain (D := D) hd y n x).2 with he|⟨l,_,he⟩
    · rw [he] at hr; norm_num [δ] at hr
    obtain ⟨c,hc⟩ := h l
    rw [he,hc,Int.floor_intCast]
  · rw [hδ,Int.floor_intCast]

private theorem coverByPairsOfBalls_aux_radii (hd : 0 ≤ d.val) (u v x y : Fin n) :
    (pairB D d u v x y).plus = radiusB (distB D d.val x n u) ∧
    (pairB D d u v x y).minus = radiusB (distB D d.val v n y) := by
  have hp : (denB d : ℚ) ≠ 0 := by exact_mod_cast (coverByPairsOfBalls_aux_pos d).ne'
  simp [BallPair.plus,BallPair.minus,coverByPairsOfBalls_aux_pair,Fractions.val,
    coverByPairsOfBalls_aux_num D d hd, hp]

private def coverByPairsOfBalls_aux_pick (u v x y : Fin n) :=
  pairB D d u (if distB D d.val v n u ≤ δ then v else u) x y

private def coverByPairsOfBalls_aux_pool :=
  let vs := List.finRange n
  ((vs ×ˢ vs) ×ˢ (vs ×ˢ vs)).map fun a ↦
    coverByPairsOfBalls_aux_pick D d a.1.1 a.1.2 a.2.1 a.2.2

private theorem coverByPairsOfBalls_aux_pool_mem (hd : 0 ≤ d.val)
    {u v : Fin n} (near : NearBy D d.val u v δ) (x y : Fin n) :
    pairB D d u v x y ∈ coverByPairsOfBalls_aux_pool D d := by
  have hh := (coverByPairsOfBalls_aux_iff hd (by norm_num [δ])).mp near
  exact List.mem_map.mpr ⟨((u,v),(x,y)),by simp,by simp [coverByPairsOfBalls_aux_pick,hh]⟩

private theorem coverByPairsOfBalls_aux_legal (hd : 0 ≤ d.val) (p : BallPair n)
    (hp : p ∈ coverByPairsOfBalls_aux_pool D d) :
    NearBy D d.val p.u p.v δ ∧ ∀ b, CandidateRadius D d.val p b := by
  have ok (a b : Fin n) :
      let r := radiusB (distB D d.val b n a)
      δ ≤ r ∧ r ≤ 2*δ ∧ (r = δ ∨ NearBy D d.val a b r ∧
        ∀ t, NearBy D d.val a b t → r ≤ t) := by
    dsimp only [coverByPairsOfBalls_aux_radius]
    split
    · rename_i h
      have h1 : distB D d.val b n a < 1 := h.2.trans_lt (by norm_num [δ])
      refine ⟨h.1,h.2,.inr ⟨(coverByPairsOfBalls_aux_iff hd h1).mpr le_rfl,fun t ht ↦ ?_⟩⟩
      by_cases h' : t < 1
      · exact (coverByPairsOfBalls_aux_iff hd h').mp ht
      · exact h1.le.trans (le_of_not_gt h')
    · exact ⟨le_rfl,by norm_num [δ],.inl rfl⟩
  obtain ⟨⟨⟨u,v⟩,x,y⟩,_,rfl⟩ := List.mem_map.mp hp
  let w := if distB D d.val v n u ≤ δ then v else u
  change NearBy D d.val u w δ ∧ ∀ b, CandidateRadius D d.val (pairB D d u w x y) b
  obtain ⟨ha,hb⟩ := coverByPairsOfBalls_aux_radii D d hd u w x y
  constructor
  · unfold w
    split
    · exact (coverByPairsOfBalls_aux_iff hd (by norm_num [δ])).mpr ‹_›
    exact ⟨⟨u,u,[],rfl⟩,rfl,rfl,by norm_num [δ]⟩
  rintro (_|_)
  · simp only [CandidateRadius,Bool.false_eq_true,ite_false,hb]
    exact ⟨(ok y w).1,(ok y w).2.1,(ok y w).2.2.imp_right fun h ↦ ⟨y,h⟩⟩
  · simp only [CandidateRadius,ite_true,ha]
    exact ⟨(ok u x).1,(ok u x).2.1,(ok u x).2.2.imp_right fun h ↦ ⟨x,h⟩⟩

/-- Round down to the last included vertex. Closed balls keep all incidences. -/
private theorem coverByPairsOfBalls_aux_round (q : Fin n → ℚ) (u : Fin n)
    (hu : q u ≤ δ) (r : ℚ) (lo : δ ≤ r) (hi : r ≤ 2*δ) :
    ∃ x, ∀ i, q i ≤ radiusB (q x) ↔ q i ≤ r := by
  let S := Finset.univ.filter fun i ↦ q i ≤ r
  obtain ⟨x,hx,hmax⟩ := Finset.exists_max_image S q
    ⟨u,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hu.trans lo⟩⟩
  have hx' := (Finset.mem_filter.mp hx).2
  refine ⟨x,fun i ↦ ?_⟩
  unfold coverByPairsOfBalls_aux_radius
  split
  · exact ⟨fun h ↦ h.trans hx',fun h ↦ hmax i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)⟩
  · rename_i h
    have hlt : q x ≤ δ := le_of_not_gt fun h' ↦ h ⟨h'.le,hx'.trans hi⟩
    exact ⟨fun h ↦ h.trans lo,fun h ↦
      (hmax i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)).trans hlt⟩

end

section
open Finset
variable {f : ℕ} {D : NetworkOpt.Digraph Unit n e} {d : Fractions e} {Θ : ℚ}
  {A : NetworkOpt.Digraph Unit n f} {w : Vec ℚ f} {cs : List (SimpleCycle A)}

private def coverByPairsOfBalls_aux_occ (A : NetworkOpt.Digraph Unit n f) (w : Vec ℚ f)
    (xs : List (Fin f)) : List (Occurrence n) :=
  xs.map fun a ↦ ⟨A.tail a,A.head a,w a⟩

local notation "occB" => coverByPairsOfBalls_aux_occ
local notation "distB" => coverByPairsOfBalls_aux_dist

private theorem coverByPairsOfBalls_aux_average (F : Fin f → ℚ → Prop) {xs : List (Fin f)}
    (total : (xs.map w).sum ≤ Θ)
    (h : ∀ a ∈ xs, 0 ≤ w a ∧ ∀ i j, δ ≤ i → j ≤ 2*δ →
      F a i → F a j → j < i + w a) :
    ∃ r, δ ≤ r ∧ r ≤ 2*δ ∧ Balls.num xs (fun a ↦ F a r) ≤ Ξ₃ Θ := by
  let N := xs.length + 1
  have inc := Balls.coverByPairsOfBalls_aux_incidence_bound (N := N) F w xs fun a ha ↦
    ⟨(h a ha).1,fun i j ↦ (h a ha).2 _ _ (Balls.coverByPairsOfBalls_aux_range_radius i).1 (Balls.coverByPairsOfBalls_aux_range_radius j).2⟩
  by_contra no
  have greater (i : Fin N) : (Ξ₃ Θ : ℚ) + 1 ≤ Balls.num xs (fun a ↦ F a (Balls.coverByPairsOfBalls_aux_radius i)) := by
    have ht : Ξ₃ Θ < Balls.num xs (fun a ↦ F a (Balls.coverByPairsOfBalls_aux_radius i)) :=
      lt_of_not_ge fun he ↦ no ⟨_,(Balls.coverByPairsOfBalls_aux_range_radius i).1,(Balls.coverByPairsOfBalls_aux_range_radius i).2,he⟩
    exact_mod_cast ht
  have hb := (sum_le_sum (s := univ) fun i _ ↦ greater i).trans inc
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hb
  have hN : (N : ℚ) = xs.length + 1 := by simp [N]
  have hc : 16 * (xs.map w).sum ≤ Ξ₃ Θ := by
    have hi : Θ / δ ≤ Ξ₃ Θ := Nat.le_ceil _
    unfold δ at hi
    linarith
  linarith [mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg N : (0:ℚ) ≤ N)]

private theorem coverByPairsOfBalls_aux_balanced (S : Finset (Fin n)) (cs : List (SimpleCycle A)) :
    let l := cs.flatMap fun C ↦ C.arcs
    crossings (S : Set (Fin n)) (occB A w l) = 2 * Balls.num l (Balls.coverByPairsOfBalls_aux_Leaves A S) ∧
    crossings (S : Set (Fin n)) (occB A w l) = 2 * Balls.num l (Balls.coverByPairsOfBalls_aux_Enters A S) := by
  have eq (l : List (Fin f)) :
      crossings (S : Set (Fin n)) (occB A w l) = Balls.num l (Balls.Cross A S) := by
    simp only [crossings,coverByPairsOfBalls_aux_occ,List.filter_map,List.length_map,
      Balls.num,Balls.Cross,Function.comp_def,Finset.mem_coe]
    congr 2
    funext i
    have hl (P : Prop) (a b : Decidable P) : @decide P a = @decide P b := by
      rw [Subsingleton.elim a b]
    exact hl _ _ _
  simp only [eq]
  induction cs with
  | nil => simp
  | cons C cs ih =>
    have h := Balls.coverByPairsOfBalls_aux_boundary S C.follows
    rw [C.closed] at h
    simp only [List.flatMap_cons,Balls.num_append]
    omega

private theorem coverByPairsOfBalls_aux_expand (hd : 0 ≤ d.val) (fit : Fits D d.val A w)
    (total : ((cs.flatMap fun C ↦ C.arcs).map w).sum ≤ Θ)
    {I : Set (Set (Fin n))} (p : BallPair n) (good : GoodPair D d.val I p)
    (r₀ : p.plus = δ) (s₀ : p.minus = δ) :
    ∃ q ∈ coverByPairsOfBalls_aux_pool D d, GoodPair D d.val I q ∧
      (∀ b, balls D d.val p b ⊆ balls D d.val q b) ∧
      ∀ b, crossings (balls D d.val q b) (occB A w (cs.flatMap fun C ↦ C.arcs)) ≤ 2*Ξ₃ Θ := by
  have hfit : Balls.Fitted D d.val A w (cs.flatMap fun C ↦ C.arcs) := by
    intro a _
    rcases fit a with h | ⟨i,h₁,h₂,h₃⟩
    · rw [h]; norm_num [Balls.δ]
    · rw [h₃]; exact ⟨hd _,fun _ ↦ ⟨i,h₁.symm,h₂.symm,le_rfl⟩⟩
  obtain ⟨r,hr,hr',fr⟩ := coverByPairsOfBalls_aux_average
    (fun a t ↦ Balls.coverByPairsOfBalls_aux_Leaves A (Balls.coverByPairsOfBalls_aux_forward D d.val p.u t) a) total (by
      intro a ha
      refine ⟨(hfit a ha).1,fun i j h₁ h₂ h₃ h₄ ↦ ?_⟩
      by_cases hw : w a ≤ δ
      · have route := (Balls.coverByPairsOfBalls_aux_mem_forward.mp h₃.1).add (Balls.coverByPairsOfBalls_aux_fittedRoute hfit ha hw)
        exact lt_of_not_ge fun le ↦ h₄.2 (Balls.coverByPairsOfBalls_aux_mem_forward.mpr (route.mono le))
      · linarith)
  obtain ⟨s,hs,hs',bs⟩ := coverByPairsOfBalls_aux_average
    (fun a t ↦ Balls.coverByPairsOfBalls_aux_Enters A (Balls.coverByPairsOfBalls_aux_backward D d.val p.v t) a) total (by
      intro a ha
      refine ⟨(hfit a ha).1,fun i j h₁ h₂ h₃ h₄ ↦ ?_⟩
      by_cases hw : w a ≤ δ
      · have route := (Balls.coverByPairsOfBalls_aux_fittedRoute hfit ha hw).add (Balls.coverByPairsOfBalls_aux_mem_backward.mp h₃.1)
        exact lt_of_not_ge fun le ↦ h₄.2 (Balls.coverByPairsOfBalls_aux_mem_backward.mpr (route.mono (by linarith)))
      · linarith)
  have self (i) : distB D d.val i n i ≤ δ :=
    (coverByPairsOfBalls_aux_iff hd (by norm_num [δ])).mp ⟨⟨i,i,[],rfl⟩,rfl,rfl,by norm_num [δ]⟩
  obtain ⟨x,hx⟩ := coverByPairsOfBalls_aux_round (fun x ↦ distB D d.val x n p.u) p.u
    (self _) r hr hr'
  obtain ⟨y,hy⟩ := coverByPairsOfBalls_aux_round (distB D d.val p.v n) p.v (self _) s hs hs'
  let q := coverByPairsOfBalls_aux_pair D d p.u p.v x y
  have hq := coverByPairsOfBalls_aux_pool_mem D d hd good.1 x y
  have ok := (coverByPairsOfBalls_aux_legal D d hd q hq).2
  have hp : q.plus ≤ 2*δ := (ok true).2.1
  have hm : q.minus ≤ 2*δ := (ok false).2.1
  obtain ⟨h₁,h₂⟩ := coverByPairsOfBalls_aux_radii D d hd p.u p.v x y
  have ht : 2 * δ < 1 := by norm_num [δ]
  have hf : balls D d.val q true = ↑(Balls.coverByPairsOfBalls_aux_forward D d.val p.u r) := by
    ext i
    change NearBy D d.val p.u i q.plus ↔ i ∈ Balls.coverByPairsOfBalls_aux_forward D d.val p.u r
    rw [Balls.coverByPairsOfBalls_aux_mem_forward,← coverByPairsOfBalls_aux_reach,
      coverByPairsOfBalls_aux_iff hd (hp.trans_lt ht),
      coverByPairsOfBalls_aux_iff hd (hr'.trans_lt ht), show q.plus = _ from h₁]
    exact hx i
  have hb : balls D d.val q false = ↑(Balls.coverByPairsOfBalls_aux_backward D d.val p.v s) := by
    ext i
    change NearBy D d.val i p.v q.minus ↔ i ∈ Balls.coverByPairsOfBalls_aux_backward D d.val p.v s
    rw [Balls.coverByPairsOfBalls_aux_mem_backward,← coverByPairsOfBalls_aux_reach,
      coverByPairsOfBalls_aux_iff hd (hm.trans_lt ht),
      coverByPairsOfBalls_aux_iff hd (hs'.trans_lt ht), show q.minus = _ from h₂]
    exact hy i
  refine ⟨q,hq,good,?_,?_⟩
  · rintro (_|_) i hi
    · rw [hb,Finset.mem_coe,Balls.coverByPairsOfBalls_aux_mem_backward]
      change NearBy D d.val i p.v p.minus at hi
      exact (coverByPairsOfBalls_aux_reach.mp hi).mono (s₀.le.trans hs)
    · rw [hf,Finset.mem_coe,Balls.coverByPairsOfBalls_aux_mem_forward]
      change NearBy D d.val p.u i p.plus at hi
      exact (coverByPairsOfBalls_aux_reach.mp hi).mono (r₀.le.trans hr)
  rintro (_|_)
  · rw [hb,(coverByPairsOfBalls_aux_balanced _ cs).2]
    exact Nat.mul_le_mul_left _ bs
  · rw [hf,(coverByPairsOfBalls_aux_balanced _ cs).1]
    exact Nat.mul_le_mul_left _ fr

end

section

variable {f : ℕ} {D : NetworkOpt.Digraph Unit n e} {d : Fractions e}
    {A : NetworkOpt.Digraph Unit n f} {w : Vec ℚ f} {I : Set (Set (Fin n))}
    {Θ : ℚ} {cs : List (SimpleCycle A)}

local notation "occB" => coverByPairsOfBalls_aux_occ

private theorem coverByPairsOfBalls_aux_mono (ps qs : List (BallPair n))
    (h : ∀ p ∈ ps, ∃ q ∈ qs, ∀ b, balls D d.val p b ⊆ balls D d.val q b)
    (xs : List (Occurrence n)) :
    exceptions D d.val qs xs ≤ exceptions D d.val ps xs := by
  have mono (b c : Occurrence n → Bool) (hh : ∀ i, b i → c i) :
      (xs.filter b).length ≤ (xs.filter c).length := by
    induction xs with
    | nil => exact le_rfl
    | cons i xs ih =>
      have := hh i
      cases hb : b i <;> cases hc : c i <;> simp_all
      omega
  unfold exceptions
  apply mono
  simp only [decide_eq_true_eq]
  rintro a no ⟨ha,p,hp,hh⟩
  obtain ⟨q,hq,hs⟩ := h p hp
  exact no ⟨ha,q,hq,fun b ↦ ⟨hs b (hh b).1,hs b (hh b).2⟩⟩

private def coverByPairsOfBalls_aux_summary (D : NetworkOpt.Digraph Unit n e)
    (d : Fractions e) (A : NetworkOpt.Digraph Unit n f) (w : Vec ℚ f)
    (ok : BallPair n → Prop) (xs : List (Fin f)) (b c : ℕ) :=
  ∃ ps : List (BallPair n), ps.length ≤ b ∧ (∀ p ∈ ps, ok p) ∧
    exceptions D d.val ps (occB A w xs) ≤ b + c

local notation "sumB" => coverByPairsOfBalls_aux_summary

variable {ok : BallPair n → Prop}

private theorem coverByPairsOfBalls_aux_join {l r : List (Fin f)} {a b c j : ℕ}
    (hl : sumB D d A w ok l a b) (hr : sumB D d A w ok r c j) :
    sumB D d A w ok (l ++ r) (a+c) (b+j) := by
  obtain ⟨ps,hp,hg,he⟩ := hl
  obtain ⟨qs,hq,hh,hf⟩ := hr
  refine ⟨ps ++ qs,by simpa using Nat.add_le_add hp hq,fun p h ↦
    (List.mem_append.mp h).elim (hg _) (hh _),?_⟩
  have h₁ := (coverByPairsOfBalls_aux_mono ps (ps ++ qs)
    (fun p h ↦ ⟨p,List.mem_append_left _ h,fun _ ↦ Set.Subset.rfl⟩) _).trans he
  have h₂ := (coverByPairsOfBalls_aux_mono qs (ps ++ qs)
    (fun q h ↦ ⟨q,List.mem_append_right _ h,fun _ ↦ Set.Subset.rfl⟩) _).trans hf
  simp only [exceptions,coverByPairsOfBalls_aux_occ,List.map_append,List.filter_append,
    List.length_append] at h₁ h₂ ⊢
  omega

private theorem coverByPairsOfBalls_aux_cut (hw : 0 ≤ w) (l acc : List (Fin f))
    (h : ∀ p ∈ cutPieces w acc l, sumB D d A w ok p (2*m) 0) :
    ∃ j ≤ l.length, (j : ℚ)*δ ≤ (acc.map w).sum + (l.map w).sum ∧
      sumB D d A w ok (acc ++ l) (2*m*(j+1)) j := by
  induction l generalizing acc with
  | nil =>
    exact ⟨0,le_rfl,by simpa using Toll.sum_nonneg (fun i ↦ hw i) acc,
      by simpa using h acc (by simp [cutPieces])⟩
  | cons a l ih =>
    rw [cutPieces] at h
    split at h
    · obtain ⟨j,hj,hc,hs⟩ := ih _ h
      refine ⟨j,hj.trans (Nat.le_succ _),?_,by simpa using hs⟩
      simp only [List.map_append,List.sum_append,List.map_cons,List.sum_cons,
        List.map_nil,List.sum_nil] at hc ⊢
      linarith
    · rename_i hover
      obtain ⟨j,hj,hc,hs⟩ := ih [] (fun p hp ↦ h p (List.mem_cons_of_mem _ hp))
      have ha : sumB D d A w ok [a] 0 1 := by
        refine ⟨[],le_rfl,by simp,?_⟩
        exact List.length_filter_le ..
      have hjn := coverByPairsOfBalls_aux_join (h acc List.mem_cons_self)
        (coverByPairsOfBalls_aux_join ha hs)
      refine ⟨j+1,Nat.succ_le_succ hj,?_,?_⟩
      · simp only [List.map_nil,List.sum_nil,List.map_cons,List.sum_cons,Nat.cast_add,
          Nat.cast_one] at hc ⊢
        linarith
      simpa only [List.nil_append,List.singleton_append,zero_add, Nat.add_comm 1 j,
        Nat.mul_add _ (j+1) 1,mul_one,Nat.add_comm (2*m)] using hjn

private theorem coverByPairsOfBalls_aux_collect (hw : 0 ≤ w)
    (h : ∀ C ∈ cs, ∀ p ∈ cutPieces w [] C.arcs, sumB D d A w ok p (2*m) 0) :
    let l := cs.flatMap fun C ↦ C.arcs
    ∃ j ≤ cs.length * n, (j : ℚ)*δ ≤ (l.map w).sum ∧
      sumB D d A w ok l (2*m*(j+cs.length)) j := by
  induction cs with
  | nil => exact ⟨0,by simp,by simp,[],by simp,by simp,by simp [exceptions,coverByPairsOfBalls_aux_occ]⟩
  | cons C cs ih =>
    obtain ⟨j,hj,hc,hs⟩ := ih (fun a ha ↦ h a (List.mem_cons_of_mem _ ha))
    obtain ⟨b,hb,ht,hp⟩ := coverByPairsOfBalls_aux_cut hw C.arcs [] (h C List.mem_cons_self)
    have hn : C.arcs.length ≤ n := by simpa using C.nodupVerts.length_le_card
    refine ⟨b+j,by rw [List.length_cons,Nat.add_mul,one_mul]; omega,?_,?_⟩
    · simp only [List.flatMap_cons,List.map_append,List.sum_append,Nat.cast_add]
      simpa [add_mul] using add_le_add ht hc
    rw [List.length_cons,List.flatMap_cons, show 2*m*(b+j+(cs.length+1)) =
      2*m*(b+1)+2*m*(j+cs.length) by ring]
    exact coverByPairsOfBalls_aux_join hp hs

private def coverByPairsOfBalls_aux_lists {α : Type} (xs : List α) : ℕ → List (List α)
  | 0 => [[]]
  | j+1 => [] :: (xs ×ˢ coverByPairsOfBalls_aux_lists xs j).map fun p ↦ p.1 :: p.2

local notation "listsB" => coverByPairsOfBalls_aux_lists

private theorem coverByPairsOfBalls_aux_member {α : Type} {xs ys : List α} {r : ℕ} :
    ys ∈ listsB xs r ↔ ys.length ≤ r ∧ ∀ x ∈ ys, x ∈ xs := by
  induction r generalizing ys with
  | zero => cases ys <;> simp [coverByPairsOfBalls_aux_lists]
  | succ r ih =>
    cases ys with
    | nil => simp [coverByPairsOfBalls_aux_lists]
    | cons a l =>
      simp [coverByPairsOfBalls_aux_lists,List.mem_product,ih,and_assoc,and_comm,and_left_comm]

private def coverByPairsOfBalls_aux_limit (n m : ℕ) (Θ : ℚ) :=
  2*m*(min (m*n) (Ξ₃ Θ) + m)

private theorem coverByPairsOfBalls_aux_cover (hm : 1 ≤ m) (hΘ : 0 ≤ Θ)
    (hd : 0 ≤ d.val) (few : FewDisjoint m I) (fit : Fits D d.val A w) (hc : cs.length ≤ m) :
    CoversCollection D d.val m Θ
      (listsB (coverByPairsOfBalls_aux_pool D d) (coverByPairsOfBalls_aux_limit n m Θ))
      I A w cs := by
  unfold CoversCollection
  intro l occ total
  let Q := fun p ↦ p ∈ coverByPairsOfBalls_aux_pool D d ∧ GoodPair D d.val I p ∧
    ∀ b, crossings (balls D d.val p b) occ ≤ 2*Ξ₃ Θ
  have hw : 0 ≤ w := by
    intro a
    rcases fit a with h | ⟨i,_,_,h⟩
    · rw [h]; exact zero_le_one
    · rw [h]; exact hd i
  have one := coveringOnePiece m n e Θ D d.val I hm hΘ hd few f A w cs fit hc total
  have hs (C) (hC : C ∈ cs) (xs) (hx : xs ∈ cutPieces w [] C.arcs) :
      sumB D d A w Q xs (2*m) 0 := by
    obtain ⟨ps,hp,good,he⟩ := one C hC xs hx
    have expand (p) (h : p ∈ ps) : ∃ q, Q q ∧ ∀ b, balls D d.val p b ⊆ balls D d.val q b := by
      obtain ⟨h₁,h₂,h₃⟩ := good p h
      obtain ⟨q,hq,hg,hb,hc'⟩ := coverByPairsOfBalls_aux_expand hd fit total p h₁ h₂ h₃
      exact ⟨q,⟨hq,hg,hc'⟩,hb⟩
    choose q hq hb using expand
    refine ⟨ps.attach.map (fun p ↦ q p.val p.property),by simpa using hp,?_,?_⟩
    · intro a ha
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
      exact hq i.val i.property
    · refine le_trans (coverByPairsOfBalls_aux_mono ps _ ?_ _) he
      exact fun p h ↦ ⟨q p h,List.mem_map.mpr ⟨⟨p,h⟩,by simp,rfl⟩,hb p h⟩
  obtain ⟨j,hj,len,ps,hp,hg,he⟩ := coverByPairsOfBalls_aux_collect hw hs
  have h₁ : j ≤ Ξ₃ Θ := by
    have h : (j : ℚ) ≤ Θ / δ := (le_div_iff₀ (by norm_num [δ])).mpr (len.trans total)
    exact_mod_cast h.trans (Nat.le_ceil (Θ / δ))
  have h₂ := le_min (hj.trans (Nat.mul_le_mul_right n hc)) h₁
  refine ⟨ps,coverByPairsOfBalls_aux_member.mpr
    ⟨hp.trans (Nat.mul_le_mul_left _ (Nat.add_le_add h₂ hc)),fun p h ↦ (hg p h).1⟩,
    fun p h ↦ (hg p h).2.1,he.trans ?_,fun p h ↦ (hg p h).2.2⟩
  rw [Ξ₅,Ξ₄,add_comm]
  exact Nat.add_le_add h₁ (Nat.mul_le_mul_left _ (Nat.add_le_add h₁ hc))

end

section
local notation "listsB" => coverByPairsOfBalls_aux_lists

private theorem coverByPairsOfBalls_aux_length {α : Type} (xs : List α) (r : ℕ) :
    (listsB xs r).length ≤ (xs.length + 1)^r := by
  induction r with
  | zero => simp [coverByPairsOfBalls_aux_lists]
  | succ r ih =>
    rw [coverByPairsOfBalls_aux_lists,List.length_cons,List.length_map,List.length_product,
      pow_succ',add_mul,one_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ ih) (Nat.one_le_pow _ _ (by omega))

private theorem coverByPairsOfBalls_aux_storage {α : Type} (enc : α → Value)
    (xs : List α) {r k : ℕ} (h : r ≤ k) :
    let p := Value.list enc xs
    let q := Value.list (Value.list enc) (listsB xs r)
    let t := (xs.length+1)^k
    q.words ≤ t * (k*p.words+k+1) + t + 1 ∧ q.width ≤ p.width := by
  have hl := (coverByPairsOfBalls_aux_length xs r).trans
    (Nat.pow_le_pow_right (by omega) h)
  constructor
  · apply le_trans (Value.list_words (w := k * (Value.list enc xs).words + k + 1) ?_)
    · gcongr
    intro ys hys
    obtain ⟨hy,hs⟩ := coverByPairsOfBalls_aux_member.mp hys
    have hlen := hy.trans h
    apply le_trans (Value.list_words (w := (Value.list enc xs).words)
      (fun y h ↦ (Value.list_mem (enc := enc) (hs y h)).1))
    gcongr
  · exact Value.list_width fun ys hys ↦ Value.list_width fun y hy ↦
      (Value.list_mem (enc := enc) ((coverByPairsOfBalls_aux_member.mp hys).2 y hy)).2

variable {Ω : Type*} {E : Env Ω} {A : Ω → Type} {xs : ∀ i, List (A i)}
    {enc : ∀ i, A i → Value} {r : Ω → ℕ}

private theorem coverByPairsOfBalls_aux_listsRun
    (hx : SP E (fun u ↦ .list (enc u) (xs u))) (hr : SP E (fun u ↦ .idx (r u)))
    (ht : Time E.N fun u ↦ ((xs u).length+1)^(r u)) :
    SP E (fun u ↦ .list (Value.list (enc u)) (listsB (xs u) (r u))) := by
  refine hx.share fun F l a hw ↦ ?_
  let out := fun u j ↦ Value.list (Value.list (enc u)) (listsB (xs u) j)
  have t : Time F.N (fun u ↦ ((xs u).length+1)^(r u)) := by rw [l.dim]; exact ht
  have b := hr.pull l
  have hb := b.idx_time
  have empty : SP F (fun u ↦ .list (Value.list (enc u)) [[]]) :=
    (Run.nil F enc).singleton (A := fun i ↦ List (A i)) (a := fun _ ↦ [])
      (e := fun i ↦ .list (enc i))
  refine b.fold (s := out) empty ⟨?_,?_⟩ ?_
  · have w := ((t.mul (((hb.mul a.words).add hb).add (.const 1))).add t).add (.const 1)
    exact (w.pull Sigma.fst).mono fun i ↦
      (coverByPairsOfBalls_aux_storage (enc i.1) (xs i.1) i.2.isLt.le).1
  · exact ((hw.pull Sigma.fst).restrict fun _ _ h ↦ h.1).mono fun i ↦
      (coverByPairsOfBalls_aux_storage (enc i.1) (xs i.1) i.2.isLt.le).2
  intro J k _ prev
  have hx' := a.pull k
  have hy : SP J (fun i ↦ .list (Value.list (enc i.1)) (listsB (xs i.1) i.2.val)) := prev
  have pairs := hx' |>.product hy
  have all := pairs.listMap (B := fun i ↦ List (A i.1))
    (d := fun i ↦ .list (enc i.1)) (f := fun _ p ↦ p.1 :: p.2) (by
      intro K j p
      exact (Run.singleton (E := K) (e := fun i ↦ enc i.1.1) p.fst).append p.snd)
  exact (empty.pull k).append all

open Finset

private theorem coverByPairsOfBalls_aux_bounded (n : ℕ) (t : ℚ) :
    (∑ i : Fin n, if (i.val : ℚ) < t then 1 else 0 : ℕ) = min n ⌈t⌉₊ := by
  have h (i : Fin n) : (i.val : ℚ) < t ↔ i.val < ⌈t⌉₊ := Nat.lt_ceil.symm
  simp only [h,sum_boole,Nat.cast_id]
  by_cases hlt : ⌈t⌉₊ < n
  · rw [min_eq_right hlt.le, show (univ.filter fun i : Fin n ↦ i.val < ⌈t⌉₊) =
      Iio (⟨⌈t⌉₊,hlt⟩ : Fin n) by ext; simp [Fin.lt_def],Fin.card_Iio]
  · rw [min_eq_left (by omega), filter_true_of_mem (by intro i _; omega),card_univ,Fintype.card_fin]

end

section
open Certificates
local notation "distB" => coverByPairsOfBalls_aux_dist
local notation "denB" => coverByPairsOfBalls_aux_den
local notation "radiusB" => coverByPairsOfBalls_aux_radius
variable {Ω : Type*} {E : Env Ω} {r s m : Ω → ℕ}
    {D : ∀ i, NetworkOpt.Digraph Unit (r i) (s i)}
    {d : ∀ i, Fractions (s i)} {v u x y : ∀ i, Fin (r i)}

private theorem coverByPairsOfBalls_aux_const (E : Env Ω) :
    SP E (fun _ ↦ .rat δ) :=
  ((Run.oneQ E).divQ (Run.const E 16).castQ (by norm_num)).congr fun _ ↦ by norm_num [δ]

private theorem coverByPairsOfBalls_aux_radiusRun {q : Ω → ℚ}
    (h : SP E (fun i ↦ .rat (q i))) :
    SP E (fun i ↦ .rat (radiusB (q i))) := by
  have l := coverByPairsOfBalls_aux_const E
  have u : SP E (fun _ ↦ .rat (2*δ)) :=
    (l.addQ l).congr fun _ ↦ by rw [two_mul]
  exact ((l.leQ h).conj (h.leQ u)).iteQ h l

private theorem coverByPairsOfBalls_aux_pairRun
    (hn : SP E (fun i ↦ .idx (r i)))
    (arcs : SP E (fun i ↦ .vec (s i) fun a ↦ .endpoints ((D i).tail a,(D i).head a)))
    (cost : SP E (fun i ↦ .fractions (d i))) (hd : ∀ i, 0 ≤ (d i).val)
    (hu : SP E (fun i ↦ .idx (u i).val)) (hv : SP E (fun i ↦ .idx (v i).val))
    (hx : SP E (fun i ↦ .idx (x i).val)) (hy : SP E (fun i ↦ .idx (y i).val)) :
    SP E (fun i ↦ ballCode (coverByPairsOfBalls_aux_pick (D i) (d i) (u i) (v i) (x i) (y i))) := by
  have dst := (coverByPairsOfBalls_aux_distRun hn arcs cost.fractionValues hd hv).entry hu
  let j i := if distB (D i) (d i).val (v i) (r i) (u i) ≤ δ then v i else u i
  have hj : SP E (fun i ↦ .idx (j i).val) :=
    ((dst.leQ (coverByPairsOfBalls_aux_const E)).ite hv hu).congr fun i ↦ by
      unfold j; split <;> rfl
  have left := coverByPairsOfBalls_aux_radiusRun
    ((coverByPairsOfBalls_aux_distRun hn arcs cost.fractionValues hd hx).entry hu)
  have right := coverByPairsOfBalls_aux_radiusRun
    ((coverByPairsOfBalls_aux_distRun hn arcs cost.fractionValues hd hj).entry hy)
  have den : SP E (fun i ↦ .rat (denB (d i))) :=
    (((Run.const E 16).castQ).mulQ (factors cost)).congr fun i ↦ by
      rw [coverByPairsOfBalls_aux_den,Nat.cast_mul]
  refine (hu.both hj).both (Run.both (P := fun _ _ ↦ True) (Q := fun _ _ ↦ True)
    ((Run.const E 2).vector ?_) ((Run.const E 2).vector fun F l _ ↦ den.pull l))
  intro F l ha
  have hzero : SP F (fun _ ↦ .idx (0 : Fin 2).val) := Run.zero F
  refine (((ha.eqFin hzero).iteQ (left.pull l) (right.pull l)).mulQ (den.pull l)).congr fun i ↦ ?_
  change Value.rat _ = Value.rat (↑⌊(if i.2 = 0 then
    radiusB (distB (D i.1) (d i.1).val (x i.1) (r i.1) (u i.1)) else
    radiusB (distB (D i.1) (d i.1).val (j i.1) (r i.1) (y i.1))) * denB (d i.1)⌋ : ℚ)
  split <;> rw [coverByPairsOfBalls_aux_num _ _ (hd _)]

private theorem coverByPairsOfBalls_aux_poolRun
    (hn : SP E (fun i ↦ .idx (r i)))
    (arcs : SP E (fun i ↦ .vec (s i) fun a ↦ .endpoints ((D i).tail a,(D i).head a)))
    (cost : SP E (fun i ↦ .fractions (d i))) (hd : ∀ i, 0 ≤ (d i).val) :
    SP E (fun i ↦ .list ballCode (coverByPairsOfBalls_aux_pool (D i) (d i))) := by
  have both := hn.finRange.product hn.finRange
  refine (both.product both).listMap (d := fun _ ↦ ballCode) (f := fun i a ↦
    coverByPairsOfBalls_aux_pick (D i) (d i) a.1.1 a.1.2 a.2.1 a.2.2) ?_
  intro F l p
  exact coverByPairsOfBalls_aux_pairRun (hn.pull l) (arcs.pull l) (cost.pull l)
    (fun i ↦ hd i.1) p.fst.fst p.fst.snd p.snd.fst p.snd.snd

/-- Convert the ceiling to an index by testing only as many thresholds as there
are possible occurrences in the collection of simple cycles. -/
private theorem coverByPairsOfBalls_aux_limitRun {t : Ω → ℚ}
    (hn : SP E (fun i ↦ .idx (r i))) (hm : SP E (fun i ↦ .idx (m i)))
    (ht : SP E (fun i ↦ .rat (t i))) :
    SP E (fun i ↦ .idx (coverByPairsOfBalls_aux_limit (r i) (m i) (t i))) := by
  have h := ht.divQ (coverByPairsOfBalls_aux_const E) (by norm_num [δ])
  have cnt := (hm.mul hn).sumIdx
    (x := fun i j ↦ if (j.val : ℚ) < t i / δ then 1 else 0)
    fun F l j ↦ (j.castQ.ltQ (h.pull l)).iteIdx (Run.one F) (Run.zero F)
  exact ((Run.const E 2).mul hm).mul
    ((cnt.congr (y := fun i ↦ .idx (min (m i * r i) (Ξ₃ (t i))))
      fun _ ↦ by rw [coverByPairsOfBalls_aux_bounded]; rfl).add hm)

end

section
open Certificates

private structure coverByPairsOfBalls_aux_Input where
  m : ℕ
  n : ℕ
  e : ℕ
  D : NetworkOpt.Digraph Unit n e
  d : Fractions e
  t : Fractions 1
  hd : 0 ≤ d.val

local notation "InputB" => coverByPairsOfBalls_aux_Input

private def coverByPairsOfBalls_aux_power (m : ℕ) (Θ : ℚ) :=
  5 * Ξ₄ m Θ + m + 1

private def coverByPairsOfBalls_aux_size (i : InputB) :=
  (i.n+i.e+2)^coverByPairsOfBalls_aux_power i.m (i.t.val 0)

private def coverByPairsOfBalls_aux_src (i : InputB) := coverInput i.D i.d i.m i.t
private def coverByPairsOfBalls_aux_output (i : InputB) :=
  Value.ofList (.ofList ballCode) (coverByPairsOfBalls_aux_lists
    (coverByPairsOfBalls_aux_pool i.D i.d) (coverByPairsOfBalls_aux_limit i.n i.m (i.t.val 0)))

local notation "sizeB" => coverByPairsOfBalls_aux_size
local notation "srcB" => coverByPairsOfBalls_aux_src

private theorem coverByPairsOfBalls_aux_words :
    Time sizeB (fun i ↦ (srcB i).words) := by
  have hs : Time sizeB (fun i ↦ i.n+i.e+2) :=
    Small.base.mono fun _ ↦ Nat.le_self_pow (Nat.succ_ne_zero _) _
  have hn : Time sizeB (fun i ↦ i.n) := hs.mono fun _ ↦ by omega
  have he : Time sizeB (fun i ↦ i.e) := hs.mono fun _ ↦ by omega
  have hm : Time sizeB (fun i ↦ i.m) := by
    refine Small.base.mono fun i ↦ ?_
    unfold coverByPairsOfBalls_aux_size coverByPairsOfBalls_aux_power
    exact (Nat.lt_two_pow_self (n := i.m)).le.trans
      ((Nat.pow_le_pow_left (by omega : 2 ≤ i.n+i.e+2) _).trans
        (Nat.pow_le_pow_right (by omega) (by omega)))
  unfold coverByPairsOfBalls_aux_src coverInput Value.endpoints
  exact WordCost.pair (WordCost.pair (hm.add (.const 1))
    (WordCost.fractions (.const 1))) (WordCost.pair
      (hn.add (.const 1)) (WordCost.pair (WordCost.vec he
        (WordCost.pair (WordCost.index (hn.pull Sigma.fst))
          (WordCost.index (hn.pull Sigma.fst))))
        (WordCost.fractions he)))

private theorem coverByPairsOfBalls_aux_card (i : InputB) :
    ((coverByPairsOfBalls_aux_pool i.D i.d).length + 1) ^
      coverByPairsOfBalls_aux_limit i.n i.m (i.t.val 0) ≤ sizeB i := by
  simp only [coverByPairsOfBalls_aux_pool,List.length_map,List.length_product,List.length_finRange]
  let x := i.n+i.e+2
  have hx : 2 ≤ x := by unfold x; omega
  have h4 : i.n * i.n * (i.n * i.n) ≤ x^4 := by
    rw [show x^4 = x*x*(x*x) by ring]
    have : i.n ≤ x := by unfold x; omega
    gcongr
  have h5 : i.n * i.n * (i.n*i.n)+1 ≤ x^5 := by
    rw [pow_succ]
    have := Nat.one_le_pow 4 x (by omega)
    exact le_trans (by omega) (Nat.mul_le_mul_left _ hx)
  refine le_trans (Nat.pow_le_pow_left h5 _) ?_
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by unfold x; omega)
    (le_trans (Nat.mul_le_mul_left 5 (Nat.mul_le_mul_left (2*i.m)
      (Nat.add_le_add_right (min_le_right _ _) _))) (by
        unfold coverByPairsOfBalls_aux_power Ξ₄
        omega))

private theorem coverByPairsOfBalls_aux_run :
    ∃ (q : ICode) (a b : ℕ), ∀ i : InputB, Runs q a b (sizeB i) (srcB i)
      (fun y ↦ y = coverByPairsOfBalls_aux_output i) := by
  let E := make sizeB srcB coverByPairsOfBalls_aux_words
  have h : Act E srcB := Act.arg E rfl
  have z : Act E (fun i ↦ .fractions i.t) := h.fst.snd
  have run : Act E coverByPairsOfBalls_aux_output := by
    refine Act.begin (E := E) (fun _ ↦ rfl) h z (fun _ ↦ Nat.one_pos) ?_
    have arg : SP E srcB := Run.arg E
    have n' : SP E (fun i ↦ .idx i.n) := arg.snd.fst
    have t : SP E (fun i ↦ .fractions i.t) := arg.fst.snd
    have ht := t.fractionValues.entry (j := fun _ ↦ (0 : Fin 1)) (Run.zero E)
    have lim := coverByPairsOfBalls_aux_limitRun n' arg.fst.fst ht
    have pool := coverByPairsOfBalls_aux_poolRun (D := fun i ↦ i.D) n' arg.snd.snd.fst
      arg.snd.snd.snd (fun i ↦ i.hd)
    exact coverByPairsOfBalls_aux_listsRun pool lim
      (Small.base.mono coverByPairsOfBalls_aux_card)
  exact Act.finish run (fun _ ↦ rfl)

private def coverByPairsOfBalls_aux_degree (a m : ℕ) (t : ℚ) :=
  (coverByPairsOfBalls_aux_power m t + 1) * a

private theorem coverByPairsOfBalls_aux_effective (a : ℕ) :
    EffectiveBound (coverByPairsOfBalls_aux_degree a) := by
  have add := Primrec.nat_add.to_comp
  have mul := Primrec.nat_mul.to_comp
  exact mul.comp (add.comp (add.comp (add.comp (mul.comp (.const 5)
    coverByPairsOfBalls_aux_bounds.2.1) .fst) (.const 1)) (.const 1)) (.const a)

private theorem coverByPairsOfBalls_aux_absorb (s m a w : ℕ) (t : ℚ) :
    ((s+2)^coverByPairsOfBalls_aux_power m t + w + 2)^a ≤
      (s+w+2)^coverByPairsOfBalls_aux_degree a m t := by
  let k := coverByPairsOfBalls_aux_power m t
  let x := s+w+2
  have h : x ≤ x^k := Nat.le_self_pow (Nat.succ_ne_zero _) _
  have h' : (s+2)^k ≤ x^k := Nat.pow_le_pow_left (by unfold x; omega) _
  rw [coverByPairsOfBalls_aux_degree,pow_mul,pow_succ]
  apply Nat.pow_le_pow_left
  change (s+2)^k + w + 2 ≤ x^k*x
  have hx : w+2 ≤ x := by unfold x; omega
  exact le_trans (by omega) (Nat.mul_le_mul_left (x^k) (by omega : 2 ≤ x))

end

/-- Lemma 9.5 (Cover by pairs of balls). The program sees only the weighted D, m and Θ.
It enumerates lists of at most Ξ₄ pairs. For every admissible hidden family and collection
of cycles, one of these lists satisfies (i)–(iii). Each pair has return distance at most 5δ
or S(u,v) outside the family. Except for at most Ξ₅ occurrences, each arc has length at
most δ and both ends in one pair's intersection. At most 2Ξ₃ occurrences cross each ball.
Count extra arcs too. The bounds of Appendix F.2 are shared with Claim 9.C.
Only m and Θ enter the degree bounds. -/
theorem coverByPairsOfBalls :
    EffectiveBound (fun _ ↦ Ξ₃) ∧ EffectiveBound Ξ₄ ∧ EffectiveBound Ξ₅ ∧
    ∃ (q : ICode) (time bits : ℕ → ℚ → ℕ), EffectiveBound time ∧ EffectiveBound bits ∧
    ∀ (m : ℕ) (Θ : ℚ), 1 ≤ m → 0 ≤ Θ →
      ∀ {n e : ℕ} (D : NetworkOpt.Digraph Unit n e) (d : Fractions e) (t : Fractions 1),
        0 ≤ d.val → t.val 0 = Θ →
        Runs q (time m Θ) (bits m Θ) (n+e) (coverInput D d m t) fun out ↦
          ∃ lists : List (List (BallPair n)), out = .ofList (.ofList ballCode) lists ∧
          (∀ ps ∈ lists, CandidateList D d.val (Ξ₄ m Θ) ps) ∧
          ∀ (I : Set (Set (Fin n))), FewDisjoint m I →
          ∀ (f : ℕ) (A : NetworkOpt.Digraph Unit n f) (w : Vec ℚ f) (cs : List (SimpleCycle A)),
            Fits D d.val A w → cs.length ≤ m →
            CoversCollection D d.val m Θ lists I A w cs := by
  obtain ⟨h₃,h₄,h₅⟩ := coverByPairsOfBalls_aux_bounds
  obtain ⟨q,a,b,run⟩ := coverByPairsOfBalls_aux_run
  refine ⟨h₃,h₄,h₅,q,coverByPairsOfBalls_aux_degree a,coverByPairsOfBalls_aux_degree b,
    coverByPairsOfBalls_aux_effective a,coverByPairsOfBalls_aux_effective b,?_⟩
  intro m Θ hm hΘ n e D d t hd he
  subst Θ
  obtain ⟨c,out,hc,hq,ht,hb,rfl⟩ := run ⟨m,n,e,D,d,t,hd⟩
  refine ⟨_,_,hc,hq,ht.trans (Nat.mul_le_mul_left 1
    (coverByPairsOfBalls_aux_absorb (n+e) m a 0 (t.val 0))),
    hb.trans (Nat.mul_le_mul_left 1
      (coverByPairsOfBalls_aux_absorb (n+e) m b _ (t.val 0))),
    coverByPairsOfBalls_aux_lists (coverByPairsOfBalls_aux_pool D d)
      (coverByPairsOfBalls_aux_limit n m (t.val 0)),rfl,?_,?_⟩
  · intro ps h
    obtain ⟨hlen,hmem⟩ := coverByPairsOfBalls_aux_member.mp h
    exact ⟨hlen.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right (min_le_right _ _) _)),
      fun p hp ↦ coverByPairsOfBalls_aux_legal D d hd p (hmem p hp)⟩
  · exact fun I few _ _ _ _ fit hc ↦ coverByPairsOfBalls_aux_cover hm hΘ hd few fit hc

variable {κ : ℕ} {P : TableGraph G n e k}

/-- Claim 9.C. List the pairs defining the partition and record the boundary values.
At each remaining table, owner names a vertex of the cell responsible for its choice.
Ignore owner on fixed tables and fill the unfixed positions of fixed with zeros. -/
structure Branch (G : Type) (n e k : ℕ) where
  pairs : List (BallPair n)
  arcs : Finset (Fin e)
  tables : Finset (Fin k)
  owner : Fin k → Fin n
  fixed : TableAssignment G e k

/-! ### Encodings for the partition subroutine

The estimate and the branch are machine data. Their encodings omit the chosen optimum
and the distinction between guessed and forced zeros used only in the analysis. -/

/-- Section 9.4. Encode the survivors without using any information about X. -/
def Survivor.input (T : Survivor P m κ) (g : Fin (Fintype.card G) ≃ G) :=
  Value.pair (estimateInput g P T.zHat T.reserved T.H T.D)
    (.pair (subgroupInput g T.L) (.fractions T.y))

/-- Claim 9.C. Store one owner index per table. Positions for fixed tables are padding
and are ignored. The fixed trace and label determine the cost in the input menu,
so the output omits that cost. -/
def Branch.input (B : Branch G n e k) (g : Fin (Fintype.card G) ≃ G) :=
  Value.pair (.ofList ballCode B.pairs) (.pair (.mask B.arcs)
    (.pair (.mask B.tables) (.pair (.vec k fun j ↦ .idx (B.owner j).val) (flowOutput g B.fixed))))

/-! ### Conditions on a partition

Cell uses the individual ball memberships. Boundary.Describes charges just the guessed
arcs and tables to (9.3). LocalChoice imposes the balances left by the fixed assignments. -/

/-- Equation (8.1) in the graph of the surviving estimate. -/
def Survivor.dist (T : Survivor P m κ) := Toll.arcLength T.D.D T.D.price.val T.scale T.y.val

/-- Section 9.4. A cell consists of all vertices whose membership vector across both
balls of every pair equals that of one representative u. -/
def Cell (T : Survivor P m κ) (B : Branch G n e k) (S : Finset (Fin n)) :=
  ∃ u ∈ S, ∀ x, x ∈ S ↔
    (∀ p ∈ B.pairs, ∀ b, (x ∈ balls T.D.D T.dist p b ↔ u ∈ balls T.D.D T.dist p b))

/-- Section 9.4. A pair covers a cell when both balls contain it. -/
def CoversCell (T : Survivor P m κ) (p : BallPair n) (S : Finset (Fin n)) :=
  ∀ b, (S : Set (Fin n)) ⊆ balls T.D.D T.dist p b

/-- Claim 9.C. The fixed choices satisfy their own bounds. Every remaining arc is
internal to one cell and each remaining table belongs to one cell. LocalChoice
sets outside coordinates to zero, leaving only the total label to combine across
cells. Fixed positions include discarded zero choices. -/
def IndependentCells (T : Survivor P m κ) (B : Branch G n e k) :=
  0 ≤ B.fixed.x ∧ B.fixed.x ≤ P.hi ∧
  (∀ j, (P.table j).offers (B.fixed.q j) (B.fixed.h j) (B.fixed.c j)) ∧
  (∀ i, i ∉ B.arcs → B.fixed.x i = 0 ∧
    ∃ S, Cell T B S ∧ P.D.tail i ∈ S ∧ P.D.head i ∈ S) ∧
  ∀ j, j ∉ B.tables → B.fixed.q j = 0 ∧ B.fixed.h j = 0 ∧
    ∃ S, Cell T B S ∧ B.owner j ∈ S

/-- Claims 9.C and 9.D. A feasible local assignment uses just the unfixed positions
of its cell and has zero trace coordinates outside. Its balances cancel the fixed
outflows at each vertex of the cell. -/
def LocalChoice (P : TableGraph G n e k) (B : Branch G n e k) (S : Finset (Fin n))
    (A : TableAssignment G e k) :=
  let net := fun X : TableAssignment G e k ↦
    P.D.outflow X.x + ∑ j, contribution (P.terminals j) (X.q j)
  0 ≤ A.x ∧ A.x ≤ P.hi ∧
  (∀ i, A.x i ≠ 0 → i ∉ B.arcs ∧ P.D.tail i ∈ S ∧ P.D.head i ∈ S) ∧
  (∀ j, (P.table j).offers (A.q j) (A.h j) (A.c j) ∧
    ((A.q j,A.h j) ≠ (0,0) → j ∉ B.tables ∧ B.owner j ∈ S) ∧
    ∀ i, P.terminals j i ∉ S → A.q j i = 0) ∧
  ∀ x ∈ S, net A x = -net B.fixed x

/-- Section 9.4. Retain X only on unfixed arcs and tables belonging to S. -/
def inCell (P : TableGraph G n e k) (B : Branch G n e k) (S : Finset (Fin n))
    (X : TableAssignment G e k) : TableAssignment G e k :=
  let keep := fun j ↦ j ∉ B.tables ∧ B.owner j ∈ S
  ⟨fun i ↦ if i ∉ B.arcs ∧ P.D.tail i ∈ S ∧ P.D.head i ∈ S then X.x i else 0,
   fun j ↦ if keep j then X.q j else 0, fun j ↦ if keep j then X.h j else 0,
   fun j ↦ if keep j then X.c j else 0⟩

/-- Claim 9.C (a). X agrees with the fixed choices and restricts to a feasible
assignment in each cell. Uncovered cells use only zero counts and entries (0,0). -/
def PreservesAssignment (T : Survivor P m κ) (B : Branch G n e k) (X : TableAssignment G e k) :=
  (∀ i ∈ B.arcs, X.x i = B.fixed.x i) ∧
  (∀ j ∈ B.tables, X.q j = B.fixed.q j ∧ X.h j = B.fixed.h j) ∧
  ∀ S, Cell T B S →
    let A := inCell P B S X
    LocalChoice P B S A ∧
      ((¬∃ p ∈ B.pairs, CoversCell T p S) → A.x = 0 ∧ A.q = 0 ∧ A.h = 0)

/-- Claim 9.C (b). The entry of X at each remaining table costs at most τ. -/
def RemainingTableCosts (T : Survivor P m κ) (B : Branch G n e k) (X : TableAssignment G e k) :=
  ∀ j, j ∉ B.tables → X.c j ≤ τ m T.scale

/-- Claim 9.C (c). A covering pair with a long return excludes improvements on S(u,v). -/
def NoLocalImprovement (T : Survivor P m κ) (B : Branch G n e k) (X : TableAssignment G e k) :=
  ∀ S, Cell T B S → ∀ p ∈ B.pairs, CoversCell T p S →
    ¬NearBy T.D.D T.dist p.v p.u (5*δ) → ¬Improvement P X (largeIntersection T.D.D T.dist p)

/-- Claim 9.C (a)–(c). These properties concern X on a branch. Boundary.Describes
below gives the construction rules for every branch independently of X. -/
def Preserved (T : Survivor P m κ) (B : Branch G n e k) (X : TableAssignment G e k) :=
  PreservesAssignment T B X ∧ RemainingTableCosts T B X ∧ NoLocalImprovement T B X

/-- Section 9.2 after Claim 9.B. Bound on the total length of the cycles. -/
def Θ (m κ : ℕ) : ℚ := α m κ + m * Ξ₂ m κ + m^2

/-- Section 9.2. The marking budget R = 2m + ẑ/τ, cancelling ẑ using (9.2) and δ = 1/16. -/
def R (m κ : ℕ) := 2*m + α m κ * 16 * 2^(Z m+1)

/-- Equation (9.3). Marked entries, ball crossings and exceptional occurrences. -/
def boundaryBudget (m κ : ℕ) :=
  R m κ + 4*Ξ₃ (Θ m κ)*Ξ₄ m (Θ m κ) + Ξ₅ m (Θ m κ)

/-- Equation (9.3) in the proof of Claim 9.C. The two enumerated sets share one
budget. Subsequent forced zeros at the other positions are outside these sets. -/
def WithinBoundaryBudget (m κ : ℕ) (arcs : Finset (Fin e)) (tables : Finset (Fin k)) :=
  arcs.card + tables.card ≤ boundaryBudget m κ

/-- Section 9.4. After the boundary choices, retain precisely the internal arcs
with positive capacity and cost at most δa. The other counts are forced to zero. -/
def RetainArc (T : Survivor P m κ) (B : Branch G n e k) (i : Fin e) :=
  0 < P.hi i ∧ P.price.val i ≤ δ*T.scale ∧
    ∃ S, Cell T B S ∧ P.D.tail i ∈ S ∧ P.D.head i ∈ S

/-- Section 9.4. A remaining table belongs to the unique cell with at least two
terminals. LocalChoice fixes all coordinates outside that cell to zero. If there
is no such cell the entire entry is fixed to (0,0). -/
def AssignTable (T : Survivor P m κ) (B : Branch G n e k) (j : Fin k) :=
  if j ∈ B.tables then
    (¬∃ S, Cell T B S ∧ Majority P S j) ∧ B.fixed.q j = 0 ∧ B.fixed.h j = 0
  else
    ∃ S, Cell T B S ∧ B.owner j ∈ S ∧ Majority P S j

/-- Claim 9.C. Separate the positions enumerated in (9.3) from later forced zeros.
The branch records the combined masks. Only the guessed positions use the budget. -/
structure Boundary (e k : ℕ) where
  guessedArcs : Finset (Fin e)
  guessedTables : Finset (Fin k)
  zeroArcs : Finset (Fin e)
  zeroTables : Finset (Fin k)

/-- Claim 9.C. A fixed position is either guessed or forced to zero, never both.
Reserved tables are guessed even if the selected entry happens to be zero. -/
def Boundary.Describes (F : Boundary e k) (T : Survivor P m κ) (B : Branch G n e k) :=
  WithinBoundaryBudget m κ F.guessedArcs F.guessedTables ∧ T.reserved ⊆ F.guessedTables ∧
  Disjoint F.guessedArcs F.zeroArcs ∧ B.arcs = F.guessedArcs ∪ F.zeroArcs ∧
  Disjoint F.guessedTables F.zeroTables ∧ B.tables = F.guessedTables ∪ F.zeroTables ∧
  (∀ i, i ∉ F.guessedArcs → (i ∉ B.arcs ↔ RetainArc T B i) ∧ B.fixed.x i = 0) ∧
  ∀ j, j ∉ F.guessedTables → AssignTable T B j

/-- Claims 9.C and 9.D. Every branch uses at most Ξ₄ pairs from Lemma 9.5 and
therefore at most 2^(2Ξ₄) membership patterns. -/
def CellBranch (T : Survivor P m κ) (B : Branch G n e k) :=
  IndependentCells T B ∧ CandidateList T.D.D T.dist (Ξ₄ m (Θ m κ)) B.pairs ∧
  ∃ F : Boundary e k, F.Describes T B

/-! ### From a capped optimum to a preserved branch

To apply Lemma 9.2 before capping, first minimize over the original feasible set.
Its chosen optimum survives the cap. Thus both the minimum cost and the minimum
number of nonzero labels at trace zero agree in the two problems. -/

section

open Finset
open private scan from GroupOptimization.GroupConstrainedIP.Lemmas.FlowReserve

omit [Fintype G] in
private theorem partitionSubroutine_aux_minimum {X : TableAssignment G e k}
    (hx : ResidualFlow P X) (hg : totalLabel P X = P.target) : ∃ Y, Chosen P Y := by
  let F := {Y // ResidualFlow P Y ∧ totalLabel P Y = P.target}
  let a : F → (↥(Icc P.lo P.hi) × (∀ j, Fin (P.table j).size)) :=
    fun Y ↦ (⟨Y.val.x,mem_Icc.mpr ⟨Y.property.1.2.1,Y.property.1.2.2.1⟩⟩,
      fun j ↦ (Y.property.1.2.2.2 j).choose)
  have inj : Function.Injective a := by
    intro Y Z h
    have eq : Y.val.x = Z.val.x := congrArg (fun p ↦ p.1.val) h
    have he (j) := congrArg (fun p ↦ (P.table j).row (p.2 j)) h
    have r (j) : (P.table j).row ((a Y).2 j) = ⟨Y.val.q j,Y.val.h j,Y.val.c j⟩ :=
      (Y.property.1.2.2.2 j).choose_spec
    have s (j) : (P.table j).row ((a Z).2 j) = ⟨Z.val.q j,Z.val.h j,Z.val.c j⟩ :=
      (Z.property.1.2.2.2 j).choose_spec
    have t (j) := (r j).symm.trans ((he j).trans (s j))
    simp only [Entry.mk.injEq] at t
    apply Subtype.ext
    have eq₁ := funext fun j ↦ (t j).1
    have eq₂ := funext fun j ↦ (t j).2.1
    have eq₃ := funext fun j ↦ (t j).2.2
    exact congrArg₂ (fun x q ↦ TableAssignment.mk x q Y.val.h Y.val.c) eq eq₁ |>.trans
      (congrArg₂ (TableAssignment.mk Z.val.x Z.val.q) eq₂ eq₃)
  let _ : Finite F := Finite.of_injective a inj
  let _ := Fintype.ofFinite F
  let x : F := ⟨X,hx,hg⟩
  obtain ⟨Y,_,ho⟩ := exists_min_image (univ : Finset F)
    (fun Y ↦ toLex (P.cost Y.val,zeroLabels Y.val)) ⟨x,mem_univ _⟩
  refine ⟨Y.val,Y.property.1,Y.property.2,fun Z hz ht ↦ ?_⟩
  rcases Prod.Lex.toLex_le_toLex.mp (ho ⟨Z,hz,ht⟩ (mem_univ _)) with h | ⟨h,t⟩
  · exact ⟨h.le,fun e ↦ (h.ne e).elim⟩
  · exact ⟨h.le,fun _ ↦ t⟩

private theorem partitionSubroutine_aux_split {X : TableAssignment G e k}
    (hr : Residual P m) (hx : Chosen P X) :
    ∃ U : Fin k → Changes G, ∀ j,
      Split (P.table j) ⟨0,0,0⟩ ⟨X.q j,X.h j,X.c j⟩ (U j) := by
  obtain ⟨_,_,hv,_,_,_,_,_,hz,_⟩ := hr
  choose U hu using fun j ↦ hv.2 j (hz j).1 (hx.1.2.2.2 j)
  exact ⟨U,fun j ↦ ⟨(hz j).1,hx.1.2.2.2 j,hu j⟩⟩

/-- The capped problem has the same two-stage minimum. -/
private theorem partitionSubroutine_aux_lift {X : TableAssignment G e k} {O : TableGraph G n e k}
    (hr : Residual O m) (data : SameResidualData O P) (cap : P.hi = cappedUpper O.hi m)
    (off : ∀ j, TraceRestriction (O.table j) (P.table j) m) (hx : Chosen P X) : Chosen O X := by
  obtain ⟨hd,hp,hl,ht,hg⟩ := data
  have cost (Y) : P.cost Y = O.cost Y := by simp only [TableGraph.cost,hp]
  have label (Y) : totalLabel P Y = P.target ↔ totalLabel O Y = O.target := by
    simp only [totalLabel,hd,hg]
  have hf (Y) : ResidualFlow P Y ↔ ResidualFlow O Y ∧
      (∀ i, Y.x i ≤ ↑(m-1)) ∧ ∀ j i, (Y.q j i).natAbs ≤ m-1 := by
    simp only [ResidualFlow,Ordinary,Linked,FlowBalance,TableGraph.Choices,hd,ht,hl,cap,
      Pi.le_def,cappedUpper,le_min_iff,show ∀ j q h c, (P.table j).offers q h c ↔
        (O.table j).offers q h c ∧ ∀ i, (q i).natAbs ≤ m - 1 from off,forall_and]
    tauto
  have hX := ((hf _).mp hx.1).1
  have htX := (label _).mp hx.2.1
  obtain ⟨Y,hy⟩ := partitionSubroutine_aux_minimum hX htX
  obtain ⟨U,hu⟩ := partitionSubroutine_aux_split hr hy
  have hb := (cyclesOfChosenOptimum O Y hr hy U hu).2.2.2
  obtain ⟨hxy,hxy'⟩ := hx.2.2 Y ((hf _).mpr ⟨hy.1,hb⟩) ((label _).mpr hy.2.1)
  rw [cost,cost] at hxy hxy'
  refine ⟨hX,htX,fun Z hz htz ↦ ?_⟩
  obtain ⟨hyz,hyz'⟩ := hy.2.2 Z hz htz
  exact ⟨hxy.trans hyz,fun he ↦ (hxy' (by linarith)).trans (hyz' (by linarith))⟩

end

section
open Finset Positive.Local
open private scan from GroupOptimization.GroupConstrainedIP.Lemmas.FlowReserve

variable (T : Survivor P m κ)

private theorem partitionSubroutine_aux_scale : 0 < T.scale := by
  have hz : 0 < T.zHat.val 0 := by
    obtain ⟨c,hc,_,i,_,he⟩ := T.test.2.2.1
    rw [he]
    positivity
  unfold Survivor.scale α
  positivity

private theorem partitionSubroutine_aux_reserved : T.reserved.card < Fintype.card G := by
  obtain ⟨O,⟨_,_,_,_,_,_,_,_,hz,_⟩,_,_,off⟩ := T.test.1
  let A := fun j ↦ univ.filter (fun h ↦ ∃ c, (P.table j).offers 0 h c ∧ c < 3*T.scale)
  have mem (j) (h) : h ∈ A j ↔ ∃ c, (P.table j).offers 0 h c ∧ c < 3*T.scale := by simp [A]
  have ha := partitionSubroutine_aux_scale T
  have free (j) : 0 ∈ A j := (mem j _).mpr
    ⟨0,(off _ _ _ _).mpr ⟨(hz j).1,fun _ ↦ by simp⟩,by positivity⟩
  have corr (J) : corrections P T.scale J = ↑(sums A J) := by
    ext g
    simp only [corrections,Set.mem_ofPred_eq,mem_coe,mem_sums,mem]
    exact exists_congr fun _ ↦ by rw [and_comm,eq_comm]
  have hr' (j) : j ∈ T.reserved ↔ sums A (Iio j) ≠ sums A (Iic j) := by
    rw [T.test.2.2.2.1.1,← Survivor.scale,corr,corr,Ne,Ne,Finset.coe_inj]
  have hc := (scan A free hr' univ (fun _ _ ↦ subset_univ _)).2
  rw [inter_univ] at hc
  exact hc.trans_le (card_le_univ _)

private theorem partitionSubroutine_aux_mark {X : TableAssignment G e k}
    (hx : Chosen P X) (hb : zeroLabels X ≤ m) (hu : P.cost X ≤ T.zHat.val 0) :
    ∃ J : Finset (Fin k), J.card ≤ R m κ ∧ T.reserved ⊆ J ∧
    ∀ j, j ∉ J → X.c j ≤ τ m T.scale ∧ (X.q j = 0 → X.h j = 0) := by
  obtain ⟨O,⟨_,hm,_,_,hl,_,_,hp,hz,_⟩,⟨_,hc,hl',_⟩,_,off⟩ := T.test.1
  have pos (j) : 0 ≤ X.c j := by
    obtain ⟨i,he⟩ := ((off j _ _ _).mp (hx.1.2.2.2 j)).1
    simpa [he] using (hz j).2 i
  have base : 0 ≤ IP.evaluate P.price.val X.x := by
    rw [hc]
    have lo : 0 ≤ X.x := by rw [← hl,← hl']; exact hx.1.2.1
    exact sum_nonneg fun i _ ↦ zsmul_nonneg (hp i).le (lo i)
  let K := univ.filter fun j ↦ τ m T.scale < X.c j
  have bound : K.card ≤ α m κ * 16 * 2^(Z m+1) := by
    have h₁ : K.card * τ m T.scale ≤ T.zHat.val 0 := calc
      _ = ∑ _j ∈ K, τ m T.scale := by rw [sum_const,nsmul_eq_mul]
      _ ≤ ∑ j ∈ K, X.c j := sum_le_sum fun j hj ↦ (mem_filter.mp hj).2.le
      _ ≤ ∑ j, X.c j := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ ↦ pos j
      _ ≤ P.cost X := le_add_of_nonneg_left base
      _ ≤ _ := hu
    have ha := partitionSubroutine_aux_scale T
    have hp' : 0 < (α m κ : ℚ) := by unfold α; positivity
    have eq : T.zHat.val 0 = (α m κ : ℚ) * T.scale := (mul_div_cancel₀ _ hp'.ne').symm
    rw [eq,τ,δ,← mul_div_assoc,div_le_iff₀ (by positivity)] at h₁
    have h₂ : (K.card : ℚ) ≤ α m κ * 16 * (2:ℚ)^(Z m+1) := by
      apply le_of_mul_le_mul_right _ ha
      linarith
    exact_mod_cast h₂
  let I := univ.filter fun j ↦ X.q j = 0 ∧ X.h j ≠ 0
  refine ⟨T.reserved ∪ I ∪ K,(card_union_le _ _).trans
    (Nat.add_le_add ((card_union_le _ _).trans ?_) bound),
    fun _ h ↦ mem_union_left _ (mem_union_left _ h),?_⟩
  · have hi : I.card ≤ m := hb
    have hr := (partitionSubroutine_aux_reserved T).trans_le hm
    omega
  · intro j hj
    simp only [mem_union,I,K,mem_filter,mem_univ,true_and,not_or,not_lt] at hj
    exact ⟨hj.2,fun h ↦ by_contra fun hn ↦ hj.1.2 ⟨h,hn⟩⟩

private theorem partitionSubroutine_aux_sum {A : Type} [Fintype A] [BEq A] [LawfulBEq A]
    (l : List A) (v : A → ℚ) :
    (l.map v).sum = ∑ a, (l.count a : ℚ) * v a := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons,List.sum_cons,ih,List.count_cons,beq_iff_eq,apply_ite Nat.cast,
      Nat.cast_add,Nat.cast_zero,Nat.cast_one,add_mul,ite_mul,one_mul,zero_mul,sum_add_distrib]
    simp [add_comm]

private theorem partitionSubroutine_aux_cycle {U : Fin k → Changes G}
    {D : GainMultidigraph (Fin n) (StepIndex U e) G} (C : SimpleCycle D)
    (hv : ∀ j, (∑ i, incrementUnits C.arcs j i) ≤ 1) :
    (C.arcs.map (fun a ↦ T.y.val (D.head a))).sum ≤ (Ξ₂ m κ : ℚ) ∧
    (C.arcs.map (fun a ↦ Sum.elim (fun _ ↦ (0:ℚ))
       (fun z ↦ if z.1 ∈ T.reserved then 1 else 0) a)).sum ≤ (m : ℚ) := by
  constructor
  · have hn := (FlowCycles.ends_perm C).nodup_iff.mp C.nodupVerts
    rw [← Function.comp_def,← List.map_map,← List.sum_toFinset _ hn]
    exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ ↦ T.charges.1.1 i)).trans
      T.charges.1.2
  · rw [partitionSubroutine_aux_sum,Fintype.sum_sum_type,Fintype.sum_sigma]
    simp only [Sum.elim_inl,mul_zero,sum_const_zero,zero_add,Sum.elim_inr,mul_ite,mul_one]
    have hc := partitionSubroutine_aux_reserved T
    obtain ⟨_,⟨_,hm,_⟩,_⟩ := T.test.1
    calc
      _ ≤ ∑ j : Fin k, if j ∈ T.reserved then (1:ℚ) else 0 := by
        refine sum_le_sum fun j _ ↦ ?_
        by_cases hj : j ∈ T.reserved
        · simp only [ite_eq_left hj]
          unfold incrementUnits at hv
          exact_mod_cast hv j
        · simp [hj]
      _ = (T.reserved.card : ℚ) := by rw [← sum_filter]; simp
      _ ≤ m := by exact_mod_cast hc.le.trans hm

end

section
open Finset

private theorem partitionSubroutine_aux_total {A : Type} (l : List A) (w c y b : A → ℚ)
    {a : ℚ} (hw : ∀ i ∈ l, w i ≤ c i / a + y i + b i) :
    (l.map w).sum ≤ (l.map c).sum / a + (l.map y).sum + (l.map b).sum := by
  induction l with
  | nil => simp
  | cons i l ih =>
    specialize ih (fun j hj ↦ hw j (List.mem_cons_of_mem i hj))
    simp only [List.map_cons,List.sum_cons,add_div]
    linarith [hw i List.mem_cons_self]

private theorem partitionSubroutine_aux_flat {A B : Type} (l : List A) (f : A → List B)
    (w : B → ℚ) (t : ℚ) (h : ∀ i ∈ l, ((f i).map w).sum ≤ t) :
    ((l.flatMap f).map w).sum ≤ l.length * t := by
  induction l with
  | nil => simp
  | cons i l ih =>
    specialize ih (fun j hj ↦ h j (List.mem_cons_of_mem i hj))
    simp only [List.flatMap_cons,List.map_append,List.sum_append,List.length_cons,Nat.cast_add,
      Nat.cast_one]
    linarith [h i List.mem_cons_self]

variable (T : Survivor P m κ) {U : Fin k → Changes G}
    {D : GainMultidigraph (Fin n) (StepIndex U e) G}
    (cs : List (SimpleCycle D))

private theorem partitionSubroutine_aux_charge (w c : StepIndex U e → ℚ)
    (hlen : cs.length ≤ m) (hv : ∀ C ∈ cs, ∀ j, (∑ i, incrementUnits C.arcs j i) ≤ 1)
    (hc : ((cs.flatMap fun C ↦ C.arcs).map c).sum ≤ T.zHat.val 0)
    (hw : ∀ i ∈ cs.flatMap (fun C ↦ C.arcs),
      w i ≤ c i / T.scale + T.y.val (D.head i) +
        Sum.elim (fun _ ↦ 0) (fun z ↦ if z.1 ∈ T.reserved then 1 else 0) i) :
    ((cs.flatMap fun C ↦ C.arcs).map w).sum ≤ Θ m κ := by
  have ha := partitionSubroutine_aux_scale T
  have ht : T.zHat.val 0 = (α m κ : ℚ) * T.scale :=
    (mul_div_cancel₀ _ (show (α m κ : ℚ) ≠ 0 by unfold α; positivity)).symm
  apply (partitionSubroutine_aux_total _ _ _ _ _ hw).trans
  unfold Θ
  rw [pow_two]
  refine add_le_add (add_le_add ((div_le_iff₀ ha).mpr (hc.trans_eq ht)) ?_) ?_
  · exact (partitionSubroutine_aux_flat cs _ _ _ fun C hC ↦
      (partitionSubroutine_aux_cycle T C (hv C hC)).1).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hlen) (by positivity))
  · exact (partitionSubroutine_aux_flat cs _ _ _ fun C hC ↦
      (partitionSubroutine_aux_cycle T C (hv C hC)).2).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hlen) (by positivity))

omit [AddCommGroup G] [Fintype G] in
private theorem partitionSubroutine_aux_coins {X : TableAssignment G e k}
    (cost : ∀ j, Fin (U j).n → ℚ)
    (hc : ∀ j, ∑ i, cost j i ≤ X.c j)
    (hn : ∀ j i, 0 ≤ cost j i)
    (ha : ∀ i, arcUnits (cs.flatMap fun C ↦ C.arcs) i = X.x i)
    (hi : ∀ j i, incrementUnits (cs.flatMap fun C ↦ C.arcs) j i =
      if (U j).step i = 0 then 0 else 1) :
    ((cs.flatMap fun C ↦ C.arcs).map (Sum.elim P.price.val
      (fun z : Σ j, Fin (U j).n ↦ cost z.1 z.2))).sum ≤ P.cost X := by
  rw [partitionSubroutine_aux_sum,Fintype.sum_sum_type,Fintype.sum_sigma]
  apply add_le_add
  · refine le_of_eq (sum_congr rfl fun i _ ↦ ?_)
    rw [← ha i,arcUnits,natCast_zsmul,nsmul_eq_mul]
    rfl
  · refine sum_le_sum fun j _ ↦ le_trans ?_ (hc j)
    refine sum_le_sum fun i _ ↦ ?_
    unfold incrementUnits at hi
    rw [hi]
    split <;> simp [hn]

private theorem partitionSubroutine_aux_testArc (a : TestArc G n)
    (h : a ∈ (univ.filter fun i ↦ 0 < P.hi i).val.map (testArc P.toPricedGraph) +
      (T.reservedᶜ).val.bind (eligibleTransfers P T.scale)) :
    ∃ i, a.tail = T.D.D.tail i ∧ a.head = T.D.D.head i ∧
      a.cost / T.scale + T.y.val a.head = T.dist i := by
  have eq : univ.val.map (testArc T.D) = _ := T.test.2.2.2.2
  change a ∈ _ at h
  obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp (show a ∈ univ.val.map (testArc T.D) by
    rw [eq]; exact h)
  exact ⟨i,rfl,rfl,rfl⟩

private theorem partitionSubroutine_aux_weights {X : TableAssignment G e k}
    (hx : Chosen P X) (hu : P.cost X ≤ T.zHat.val 0)
    (cost : ∀ j, Fin (U j).n → ℚ)
    (hc : ∀ j, ∑ i, cost j i ≤ X.c j)
    (hn : ∀ j i, 0 ≤ cost j i)
    (ho : ∀ j i, (P.table j).offers ((U j).step i) ((U j).label i) (cost j i))
    (rep : RepresentsSteps P U D) (hlen : cs.length ≤ m)
    (ha : ∀ i, arcUnits (cs.flatMap fun C ↦ C.arcs) i = X.x i)
    (hi : ∀ j i, incrementUnits (cs.flatMap fun C ↦ C.arcs) j i =
      if (U j).step i = 0 then 0 else 1)
    (hv : ∀ C ∈ cs, ∀ j, (∑ i, incrementUnits C.arcs j i) ≤ 1) :
    ∃ w : StepIndex U e → ℚ,
      ((cs.flatMap fun C ↦ C.arcs).map w).sum ≤ Θ m κ ∧
      (∀ i, w i = 1 ∨ ∃ a, D.tail i = T.D.D.tail a ∧ D.head i = T.D.D.head a ∧
        w i = T.dist a) ∧
      ∀ i, w (.inl i) ≤ δ → P.price.val i ≤ δ*T.scale := by
  let c : StepIndex U e → ℚ := Sum.elim P.price.val (fun z ↦ cost z.1 z.2)
  let d := fun i ↦ c i / T.scale + T.y.val (D.head i)
  let ok := fun i ↦ ∃ a, D.tail i = T.D.D.tail a ∧ D.head i = T.D.D.head a ∧ d i = T.dist a
  let w := fun i ↦ if ok i then d i else 1
  have hs := partitionSubroutine_aux_scale T
  have hy := T.charges.1.1
  refine ⟨w,partitionSubroutine_aux_charge T cs w c hlen hv
    ((partitionSubroutine_aux_coins cs cost hc hn ha hi).trans hu) ?_,
    fun i ↦ by dsimp [w]; split <;> tauto,?_⟩
  · intro i h
    cases i with
    | inl i =>
      have hp : 0 < P.hi i := by
        have hh := ha i
        unfold arcUnits at hh
        exact lt_of_lt_of_le (hh ▸ (by exact_mod_cast List.count_pos_iff.mpr h :
          (0:ℤ) < ((cs.flatMap fun C ↦ C.arcs).count (.inl i) : ℤ))) (hx.1.2.2.1 i)
      have good : ok (.inl i) := by
        unfold ok d
        rw [(rep.1 i).1,(rep.1 i).2.1]
        exact partitionSubroutine_aux_testArc T (testArc P.toPricedGraph i)
          (Multiset.mem_add.mpr (.inl (Multiset.mem_map.mpr
            ⟨i,by simp [hp],rfl⟩)))
      simp [w,good,d]
    | inr z =>
      obtain ⟨j,i⟩ := z
      have nz : (U j).step i ≠ 0 := by
        have ht := hi j i
        unfold incrementUnits at ht
        intro he
        rw [ite_eq_left he] at ht
        exact (List.count_pos_iff.mpr h).ne' ht
      let a : StepIndex U e := .inr ⟨j,i⟩
      change w a ≤ d a + if j ∈ T.reserved then 1 else 0
      by_cases good : ok a
      · simp [w,good]; split <;> norm_num
      rw [show w a = 1 from ite_eq_right good]
      have hd : 0 ≤ d a := add_nonneg (div_nonneg (hn j i) hs.le) (hy _)
      by_cases hj : j ∈ T.reserved
      · rw [ite_eq_left hj]; linarith
      rw [ite_eq_right hj,add_zero]
      by_cases he : cost j i < T.scale
      · exfalso
        apply good
        obtain ⟨u,v,heq,ht,hh,_⟩ := rep.2 j i nz
        have huv : u ≠ v := fun eq ↦ nz (heq.trans (by subst v; ext; simp [transfer]))
        unfold ok d a
        rw [ht,hh]
        apply partitionSubroutine_aux_testArc T
          ⟨P.terminals j u,P.terminals j v,(U j).label i,cost j i⟩
        obtain ⟨l,hl⟩ := ho j i
        apply Multiset.mem_add.mpr
        right
        refine Multiset.mem_bind.mpr ⟨j,mem_compl.mpr hj,?_⟩
        unfold eligibleTransfers
        refine Multiset.mem_bind.mpr ⟨l,by simp,?_⟩
        rw [hl]
        exact Multiset.mem_map.mpr ⟨(u,v),by simp [he,huv,heq],rfl⟩
      exact le_add_of_le_of_nonneg ((one_le_div hs).mpr (not_lt.mp he)) (hy _)
  · intro i h
    by_cases hh : ok (.inl i)
    · rw [show w (.inl i) = d (.inl i) from ite_eq_left hh] at h
      exact (div_le_iff₀ hs).mp ((le_add_of_nonneg_right (hy _)).trans h)
    · simp [w,hh,δ] at h
      norm_num at h

end

section
open Finset

private def partitionSubroutine_aux_forget {H : Type} (D : NetworkOpt.Digraph H n e) :
    NetworkOpt.Digraph Unit n e := ⟨D.toArcEndpoints,fun _ ↦ ()⟩

local notation "eraseG" => partitionSubroutine_aux_forget

private theorem partitionSubroutine_aux_near {H : Type} (D : NetworkOpt.Digraph H n e)
    (d : Vec ℚ e) (x y : Fin n) (r : ℚ) :
    NearBy (eraseG D) d x y r ↔ NearBy D d x y r := by
  have h (a b) (l : List (Fin e)) : Follows (eraseG D) a l b ↔ Follows D a l b := by
    induction l generalizing a with
    | nil => rfl
    | cons i l ih => exact and_congr Iff.rfl (ih _)
  constructor
  · rintro ⟨⟨a,b,l,ht⟩,rfl,rfl,hs⟩
    exact ⟨⟨a,b,l,(h _ _ _).mp ht⟩,rfl,rfl,hs⟩
  · rintro ⟨⟨a,b,l,ht⟩,rfl,rfl,hs⟩
    exact ⟨⟨a,b,l,(h _ _ _).mpr ht⟩,rfl,rfl,hs⟩

private theorem partitionSubroutine_aux_ball {H : Type} (D : NetworkOpt.Digraph H n e)
    (d : Vec ℚ e) (p : BallPair n) (b : Bool) :
    balls (eraseG D) d p b = balls D d p b := by
  simp only [balls, partitionSubroutine_aux_near]

private theorem partitionSubroutine_aux_bad {A : Type} (xs : List A) (F H : A → Prop) :
    Balls.num xs (fun a ↦ ¬(F a ∧ H a)) ≤
      Balls.num xs (fun a ↦ ¬F a) + Balls.num xs (fun a ↦ ¬H a) := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [Balls.num_cons,Balls.num_cons,Balls.num_cons]
    by_cases hf : F a <;> by_cases hh : H a <;> simp [hf,hh] at ih ⊢ <;> omega

private def partitionSubroutine_aux_same (T : Survivor P m κ) (ps : List (BallPair n))
    (x y : Fin n) := ∀ p ∈ ps, ∀ b, (x ∈ balls T.D.D T.dist p b ↔ y ∈ balls T.D.D T.dist p b)

local notation "sameC" => partitionSubroutine_aux_same

private theorem partitionSubroutine_aux_cross (T : Survivor P m κ)
    (ps : List (BallPair n)) (xs : List (Occurrence n)) (K : ℕ)
    (hc : ∀ p ∈ ps, ∀ b, crossings (balls T.D.D T.dist p b) xs ≤ 2*K) :
    Balls.num xs (fun a ↦ ¬sameC T ps a.tail a.head) ≤ 4*K*ps.length := by
  induction ps with
  | nil => simp [Balls.num,partitionSubroutine_aux_same]
  | cons p ps ih =>
    have bound := ih fun q h ↦ hc q (List.mem_cons_of_mem _ h)
    let F := fun b (a : Occurrence n) ↦
      (a.tail ∈ balls T.D.D T.dist p b ↔ a.head ∈ balls T.D.D T.dist p b)
    let H := fun a : Occurrence n ↦ sameC T ps a.tail a.head
    have a := partitionSubroutine_aux_bad xs (F true) (F false)
    have b := partitionSubroutine_aux_bad xs (fun x ↦ F true x ∧ F false x) H
    have h (i) : Balls.num xs (fun x ↦ ¬F i x) ≤ 2*K := by
      refine le_trans (le_of_eq ?_) (hc p List.mem_cons_self i)
      unfold Balls.num crossings
      congr 2
      funext a
      exact decide_eq_decide.mpr Iff.rfl
    have eq (x : Occurrence n) : sameC T (p::ps) x.tail x.head ↔
        (F true x ∧ F false x) ∧ H x := by
      simp only [partitionSubroutine_aux_same,List.forall_mem_cons,Bool.forall_bool,H,F]
      tauto
    simp only [eq,List.length_cons,Nat.mul_succ]
    change Balls.num xs (fun x ↦ ¬H x) ≤ _ at bound
    have ht := h true
    have hf := h false
    omega

private def partitionSubroutine_aux_ok (T : Survivor P m κ) (ps : List (BallPair n))
    (a : Occurrence n) :=
  sameC T ps a.tail a.head ∧ a.length ≤ δ ∧ ∃ p ∈ ps, ∀ b,
    a.tail ∈ balls T.D.D T.dist p b ∧ a.head ∈ balls T.D.D T.dist p b

private def partitionSubroutine_aux_lists (T : Survivor P m κ) (ls : List (List (BallPair n))) :=
  (∀ ps ∈ ls, CandidateList T.D.D T.dist (Ξ₄ m (Θ m κ)) ps) ∧
  ∀ I, FewDisjoint m I →
    ∀ (f : ℕ) (D : NetworkOpt.Digraph Unit n f) (w : Vec ℚ f) (cs : List (SimpleCycle D)),
      Fits (eraseG T.D.D) T.dist D w → cs.length ≤ m →
      CoversCollection (eraseG T.D.D) T.dist m (Θ m κ) ls I D w cs

private theorem partitionSubroutine_aux_select (T : Survivor P m κ)
    {ls : List (List (BallPair n))} (hl : partitionSubroutine_aux_lists T ls)
    {X : TableAssignment G e k} (hx : Chosen P X)
    {A : Type} [Fintype A] (D : GainMultidigraph (Fin n) A G)
    (w : A → ℚ) (cs : List (SimpleCycle D))
    (hlen : cs.length ≤ m) (hc : ((cs.flatMap fun C ↦ C.arcs).map w).sum ≤ Θ m κ)
    (fit : ∀ a, w a = 1 ∨ ∃ i, D.tail a = T.D.D.tail i ∧ D.head a = T.D.D.head i ∧
      w a = T.dist i) :
    ∃ ps ∈ ls,
      (∀ p ∈ ps, ¬NearBy T.D.D T.dist p.v p.u (5*δ) →
        ¬Improvement P X (largeIntersection T.D.D T.dist p)) ∧
      Balls.num (cs.flatMap fun C ↦ C.arcs)
        (fun a ↦ ¬partitionSubroutine_aux_ok T ps ⟨D.tail a,D.head a,w a⟩) ≤
        4*Ξ₃ (Θ m κ)*Ξ₄ m (Θ m κ) + Ξ₅ m (Θ m κ) := by
  let I := {S | Improvement P X S}
  have few : FewDisjoint m I := by
    rintro ⟨f,hf,hd⟩
    obtain ⟨_,⟨_,hm,_⟩,_⟩ := T.test.1
    exact disjointImprovements _ _ T.test.1 hx (fun i ↦ f (Fin.castLE hm i))
      (fun _ _ hij ↦ hd (fun h ↦ hij (Fin.castLE_injective hm h))) (fun i ↦ (hf _).1)
  let u := Fintype.equivFin A
  let B : NetworkOpt.Digraph Unit n (Fintype.card A) :=
    ⟨⟨D.tail ∘ u.symm,D.head ∘ u.symm⟩,fun _ ↦ ()⟩
  have ht : B.tail ∘ u = D.tail := by ext; simp [B]
  have hh : B.head ∘ u = D.head := by ext; simp [B]
  have lift {x y} {l : List A} (h : Follows D x l y) : Follows B x (l.map u) y := by
    induction l generalizing x with
    | nil => exact h
    | cons a l ih =>
      refine ⟨(congrFun ht _).trans h.1,?_⟩
      rw [show B.head (u a) = D.head a from congrFun hh a]
      exact ih h.2
  let g : SimpleCycle D → SimpleCycle B := fun C ↦
    ⟨⟨C.start,C.finish,C.arcs.map u,lift C.follows⟩,C.closed,
      by simpa using C.nonempty,by rw [List.map_map,ht]; exact C.nodupVerts⟩
  have map : (cs.map g).flatMap (fun C ↦ C.arcs) = (cs.flatMap fun C ↦ C.arcs).map u := by
    rw [List.map_flatMap,List.flatMap_map]
  have bound := hl.2 I few _ B (w ∘ u.symm) (cs.map g)
    (fun a ↦ fit (u.symm a)) (by simpa using hlen)
  unfold CoversCollection at bound
  dsimp only at bound
  rw [map,List.map_map,show (w ∘ u.symm) ∘ u = w by ext; simp] at bound
  obtain ⟨ps,hp,hg,he,hx'⟩ := bound hc
  simp only [GoodPair,largeIntersection,partitionSubroutine_aux_near] at hg
  refine ⟨ps,hp,fun p h hn ↦ (hg p h).2.resolve_left hn,?_⟩
  let occ := fun a ↦ Occurrence.mk (D.tail a) (D.head a) (w a)
  let xs := cs.flatMap fun C ↦ C.arcs
  have eq : (xs.map u).map (fun a ↦ Occurrence.mk (B.tail a) (B.head a) ((w ∘ u.symm) a)) =
      xs.map occ := by simp [Function.comp_def,B,occ]
  rw [eq] at he
  rw [eq] at hx'
  simp only [partitionSubroutine_aux_ball] at hx'
  simp only [exceptions,partitionSubroutine_aux_ball] at he
  have h₁ := (partitionSubroutine_aux_cross T ps _ _ hx').trans
    (Nat.mul_le_mul_left _ (hl.1 ps hp).1)
  have h₂ : Balls.num (xs.map occ) (fun a ↦ ¬partitionSubroutine_aux_ok T ps a) ≤
      4*Ξ₃ (Θ m κ)*Ξ₄ m (Θ m κ) + Ξ₅ m (Θ m κ) :=
    by
      unfold partitionSubroutine_aux_ok
      refine (partitionSubroutine_aux_bad _ _ _).trans (Nat.add_le_add h₁ ?_)
      refine le_trans (le_of_eq ?_) he
      unfold Balls.num
      congr 2
      funext a
      exact decide_eq_decide.mpr Iff.rfl
  simpa only [Balls.num,List.filter_map,List.length_map,Function.comp_def,xs,occ] using h₂

end

section
open Finset

variable (T : Survivor P m κ)
local notation "sameC" => partitionSubroutine_aux_same

private def partitionSubroutine_aux_seen (ps : List (BallPair n)) (x : Fin n) :=
  ∃ p ∈ ps, ∀ b, x ∈ balls T.D.D T.dist p b

private def partitionSubroutine_aux_guides (X : TableAssignment G e k)
    (ps : List (BallPair n)) (I : Finset (Fin e)) (J : Finset (Fin k)) :=
  (∀ p ∈ ps, ¬NearBy T.D.D T.dist p.v p.u (5*δ) →
    ¬Improvement P X (largeIntersection T.D.D T.dist p)) ∧
  (∀ i, i ∉ I → X.x i ≠ 0 → P.price.val i ≤ δ*T.scale ∧
    sameC T ps (P.D.tail i) (P.D.head i) ∧ partitionSubroutine_aux_seen T ps (P.D.tail i)) ∧
  ∀ j, j ∉ J → X.c j ≤ τ m T.scale ∧ (X.q j = 0 → X.h j = 0) ∧
    ∀ a, X.q j a ≠ 0 → partitionSubroutine_aux_seen T ps (P.terminals j a) ∧
      ∃ b, a ≠ b ∧ sameC T ps (P.terminals j a) (P.terminals j b)

private theorem partitionSubroutine_aux_guesses {ls : List (List (BallPair n))}
    (hl : partitionSubroutine_aux_lists T ls) {X : TableAssignment G e k}
    (hx : Chosen P X) (hu : P.cost X ≤ T.zHat.val 0) :
    ∃ ps ∈ ls, ∃ I J, WithinBoundaryBudget m κ I J ∧ T.reserved ⊆ J ∧
      partitionSubroutine_aux_guides T X ps I J := by
  obtain ⟨O,hr,data,cap,off⟩ := T.test.1
  have ho := partitionSubroutine_aux_lift hr data cap off hx
  obtain ⟨U,hs⟩ := partitionSubroutine_aux_split hr ho
  obtain ⟨hp,⟨D,cs,rep,hc,ha,hi,hv⟩,hz,_⟩ := cyclesOfChosenOptimum O X hr ho U hs
  obtain ⟨h₂,hm,_,_,_,_,_,_,hn,_⟩ := hr
  obtain ⟨hd,_,_,he,_⟩ := data
  have rp : RepresentsSteps P U D := by unfold RepresentsSteps; rw [hd,he]; exact rep
  choose cost hcost using hp
  have pos (j i) : 0 ≤ cost j i := by
    obtain ⟨r,h⟩ := (hcost j).1 i
    simpa [h] using (hn j).2 r
  have row (j i) : (P.table j).offers ((U j).step i) ((U j).label i) (cost j i) := by
    refine (off _ _ _ _).mpr ⟨(hcost j).1 i,fun a ↦ ?_⟩
    have h := abs_le.mp (((hs j).2.2.2.2.1 i).1.2 a)
    omega
  have len : cs.length ≤ m := by omega
  obtain ⟨w,hw,fit,hw'⟩ := partitionSubroutine_aux_weights T cs hx hu cost
    (fun j ↦ (hcost j).2) pos row rp len ha hi hv
  obtain ⟨ps,hps,hg,hsum⟩ := partitionSubroutine_aux_select T hl hx D w cs len hw fit
  obtain ⟨K,hK,hres,hmark⟩ := partitionSubroutine_aux_mark T hx (by omega) hu
  let arcs := cs.flatMap fun C ↦ C.arcs
  let good := fun a ↦ partitionSubroutine_aux_ok T ps ⟨D.tail a,D.head a,w a⟩
  let site : StepIndex U e → Fin e ⊕ Fin k := Sum.map id Sigma.fst
  let bad := arcs.filter fun a ↦ decide (¬good a)
  let F := (bad.map site).toFinset
  have small : F.card ≤ 4*Ξ₃ (Θ m κ)*Ξ₄ m (Θ m κ) + Ξ₅ m (Θ m κ) :=
    (List.toFinset_card_le _).trans (by
      rw [List.length_map]
      refine le_trans (le_of_eq ?_) hsum
      unfold bad Balls.num
      congr 2
      funext a
      exact decide_eq_decide.mpr Iff.rfl)
  have keep {a} (h : a ∈ arcs) (h' : site a ∉ F) : good a := by
    by_contra hn'
    exact h' (List.mem_toFinset.mpr (List.mem_map.mpr
      ⟨a,List.mem_filter.mpr ⟨h,decide_eq_true hn'⟩,rfl⟩))
  refine ⟨ps,hps,F.toLeft,F.toRight ∪ K,?_,fun _ h ↦ mem_union_right _ (hres h),hg,?_,?_⟩
  · unfold WithinBoundaryBudget boundaryBudget
    have := card_toLeft_add_card_toRight (u := F)
    have := card_union_le F.toRight K
    omega
  · intro i h hn'
    have mem : Sum.inl i ∈ arcs := by
      apply List.count_pos_iff.mp
      have hh := ha i
      unfold arcUnits at hh
      change (arcs.count (.inl i) : ℤ) = _ at hh
      omega
    have hgood := keep mem (fun h' ↦ h (mem_toLeft.mpr h'))
    unfold good partitionSubroutine_aux_ok at hgood
    rw [(rp.1 i).1,(rp.1 i).2.1] at hgood
    obtain ⟨p,hp,hb⟩ := hgood.2.2
    exact ⟨hw' i hgood.2.1,hgood.1,p,hp,fun b ↦ (hb b).1⟩
  · intro j hj
    have hm' := hmark j (fun h ↦ hj (mem_union_right _ h))
    refine ⟨hm'.1,hm'.2,fun a hq ↦ ?_⟩
    have ex : ∃ i, (U j).step i a ≠ 0 := by
      by_contra! h
      have eq : ∑ i, (U j).step i = X.q j := by simpa using (hs j).2.2.1
      rw [← eq] at hq
      exact hq (by simp only [Finset.sum_apply,h,sum_const_zero])
    obtain ⟨i,hne⟩ := ex
    have nz : (U j).step i ≠ 0 := fun h ↦ hne (congrFun h a)
    have mem : Sum.inr ⟨j,i⟩ ∈ arcs := by
      apply List.count_pos_iff.mp
      change 0 < incrementUnits arcs j i
      simp [arcs,hi,nz]
    have hgood := keep mem (fun h ↦ hj (mem_union_left _ (mem_toRight.mpr h)))
    obtain ⟨u,v,ht,h₁,h₂',_⟩ := rp.2 j i nz
    have huv : u ≠ v := fun h ↦ nz (ht.trans (by subst v; ext; simp [transfer]))
    unfold good partitionSubroutine_aux_ok at hgood
    rw [h₁,h₂'] at hgood
    obtain ⟨p,hp,hb⟩ := hgood.2.2
    rcases (show a = u ∨ a = v by
        by_contra! h
        exact hne (by simp [ht,transfer,Ne.symm h.1,Ne.symm h.2])) with rfl | rfl
    · exact ⟨⟨p,hp,fun b ↦ (hb b).1⟩,v,huv,hgood.1⟩
    · exact ⟨⟨p,hp,fun b ↦ (hb b).2⟩,u,huv.symm,fun q h b ↦ (hgood.1 q h b).symm⟩

end

section
open Finset
local notation "sameC" => partitionSubroutine_aux_same
variable {T : Survivor P m κ} {B : Branch G n e k} {S V : Finset (Fin n)} {u v : Fin n}

private theorem partitionSubroutine_aux_relation (hs : Cell T B S) (hu : u ∈ S) :
    v ∈ S ↔ sameC T B.pairs v u := by
  obtain ⟨x,_,hx⟩ := hs
  have h := (hx u).mp hu
  exact ⟨fun hv p hp b ↦ ((hx v).mp hv p hp b).trans (h p hp b).symm,
    fun hv ↦ (hx v).mpr fun p hp b ↦ (hv p hp b).trans (h p hp b)⟩

private theorem partitionSubroutine_aux_class (T : Survivor P m κ) (B : Branch G n e k)
    (u : Fin n) : ∃ S, Cell T B S ∧ u ∈ S := by
  let S := univ.filter fun x ↦ sameC T B.pairs x u
  have h (v) : v ∈ S ↔ sameC T B.pairs v u := by simp [S]
  have hu := (h u).mpr fun _ _ _ ↦ Iff.rfl
  exact ⟨S,⟨u,hu,h⟩,hu⟩

private theorem partitionSubroutine_aux_equal (hs : Cell T B S) (hv : Cell T B V)
    (hu : u ∈ S) (hu' : u ∈ V) : S = V :=
  Finset.ext fun _ ↦ (partitionSubroutine_aux_relation hs hu).trans
    (partitionSubroutine_aux_relation hv hu').symm

omit [AddCommGroup G] [Fintype G] in
private theorem partitionSubroutine_aux_pair {j : Fin k} {a b : Fin 3} (hne : a ≠ b)
    (ha : P.terminals j a ∈ S) (hb : P.terminals j b ∈ S) : Majority P S j := by
  apply one_lt_card.mpr
  exact ⟨a,by simp [ha],b,by simp [hb],hne⟩

private theorem partitionSubroutine_aux_major {j : Fin k} (hs : Cell T B S)
    (hv : Cell T B V) (h : Majority P S j) (h' : Majority P V j) : S = V := by
  by_contra hn
  exact LocalFlows.majority_unique P (Set.disjoint_left.mpr fun _ hx hy ↦
    hn (partitionSubroutine_aux_equal hs hv hx hy)) j h h'

private theorem partitionSubroutine_aux_coverCell (hs : Cell T B S) (hu : u ∈ S)
    (h : partitionSubroutine_aux_seen T B.pairs u) :
    ∃ p ∈ B.pairs, CoversCell T p S := by
  obtain ⟨p,hp,hb⟩ := h
  exact ⟨p,hp,fun b _ hx ↦ ((partitionSubroutine_aux_relation hs hu).mp hx p hp b).mpr (hb b)⟩

private theorem partitionSubroutine_aux_contribute {r : ℕ} {x y z : Vec ℤ r}
    {f : Fin r → Fin n} (hu : ∀ i, f i = u → x i = y i + z i) :
    contribution f x u = contribution f y u + contribution f z u := by
  unfold contribution
  rw [← sum_add_distrib]
  exact sum_congr rfl fun i _ ↦ by by_cases h : f i = u <;> simp [h,hu i]

omit [AddCommGroup G] [Fintype G] in
private theorem partitionSubroutine_aux_balance {X A : TableAssignment G e k}
    (hx : ResidualFlow P X)
    (ha : ∀ i, P.D.tail i ∈ S ∨ P.D.head i ∈ S → X.x i = A.x i + B.fixed.x i)
    (ht : ∀ j i, P.terminals j i ∈ S → X.q j i = A.q j i + B.fixed.q j i) :
    ∀ u ∈ S, (P.D.outflow A.x + ∑ j, contribution (P.terminals j) (A.q j)) u =
      -(P.D.outflow B.fixed.x + ∑ j, contribution (P.terminals j) (B.fixed.q j)) u := by
  intro u hu
  have h₁ := partitionSubroutine_aux_contribute (u := u) (f := P.D.tail)
    fun i h ↦ ha i (.inl (h.symm ▸ hu))
  have h₂ := partitionSubroutine_aux_contribute (u := u) (f := P.D.head)
    fun i h ↦ ha i (.inr (h.symm ▸ hu))
  have h₃ (j) := partitionSubroutine_aux_contribute (u := u) (f := P.terminals j)
    fun i h ↦ ht j i (h.symm ▸ hu)
  have eq := congrFun hx.1.2 u
  simp only [ArcEndpoints.outflow,Pi.add_apply,Pi.sub_apply,Finset.sum_apply,Pi.zero_apply,
    h₁,h₂,h₃,sum_add_distrib] at eq ⊢
  linarith

private theorem partitionSubroutine_aux_bounds (T : Survivor P m κ) :
    P.lo = 0 ∧ 0 ≤ P.hi ∧ ∀ j, (P.table j).offers 0 0 0 := by
  obtain ⟨O,⟨_,_,_,_,hl,hh,_,_,hz,_⟩,⟨_,_,hl',_⟩,cap,off⟩ := T.test.1
  refine ⟨hl'.trans hl,?_,fun j ↦ (off _ _ _ _).mpr ⟨(hz j).1,fun _ ↦ by simp⟩⟩
  rw [cap]
  exact fun i ↦ le_min (hh i) (Int.natCast_nonneg _)

private theorem partitionSubroutine_aux_preserve {X : TableAssignment G e k}
    (hx : Chosen P X) (hb : IndependentCells T B)
    {F : Boundary e k} (hf : F.Describes T B)
    (hg : partitionSubroutine_aux_guides T X B.pairs F.guessedArcs F.guessedTables)
    (ha : ∀ i ∈ F.guessedArcs, X.x i = B.fixed.x i)
    (ht : ∀ j ∈ F.guessedTables, X.q j = B.fixed.q j ∧ X.h j = B.fixed.h j) :
    Preserved T B X := by
  obtain ⟨_,_,_,har,_,htb,hA,hJ⟩ := hf
  obtain ⟨hl,hhi,hz⟩ := partitionSubroutine_aux_bounds T
  have lo : 0 ≤ X.x := hl ▸ hx.1.2.1
  have ax (i) (hi : i ∉ B.arcs) := hb.2.2.2.1 i hi
  have tn (j) (hj : j ∉ B.tables) : j ∉ F.guessedTables :=
    fun h ↦ hj (htb.symm ▸ mem_union_left _ h)
  have tg (j) (hj : j ∉ B.tables) := hg.2.2 j (tn j hj)
  have locate (j) (hj : j ∉ F.guessedTables) (a) (hq : X.q j a ≠ 0) :
      ∃ V, Cell T B V ∧ Majority P V j ∧ P.terminals j a ∈ V := by
    obtain ⟨V,hv,hv'⟩ := partitionSubroutine_aux_class T B (P.terminals j a)
    obtain ⟨b,hne,he⟩ := ((hg.2.2 j hj).2.2 a hq).2
    exact ⟨V,hv,partitionSubroutine_aux_pair hne hv' ((partitionSubroutine_aux_relation hv hv').mpr
      fun p h t ↦ (he p h t).symm),hv'⟩
  have agree (i) (hi : i ∈ B.arcs) : X.x i = B.fixed.x i := by
    by_cases h : i ∈ F.guessedArcs
    · exact ha i h
    rw [(hA i h).2]
    by_contra hn
    obtain ⟨hp,he,_⟩ := hg.2.1 i h hn
    obtain ⟨V,hv,hv'⟩ := partitionSubroutine_aux_class T B (P.D.head i)
    exact (hA i h).1.mpr ⟨(lt_of_le_of_ne (lo i) (Ne.symm hn)).trans_le (hx.1.2.2.1 i),
      hp,V,hv,(partitionSubroutine_aux_relation hv hv').mpr he,hv'⟩ hi
  have entries (j) (hj : j ∈ B.tables) :
      X.q j = B.fixed.q j ∧ X.h j = B.fixed.h j := by
    by_cases h : j ∈ F.guessedTables
    · exact ht j h
    have t := hJ j h
    rw [AssignTable,ite_eq_left hj] at t
    have z : X.q j = 0 := by
      funext a
      by_contra hn
      obtain ⟨V,hv,hv',_⟩ := locate j h a hn
      exact t.1 ⟨V,hv,hv'⟩
    exact ⟨z.trans t.2.1.symm,((hg.2.2 j h).2.1 z).trans t.2.2.symm⟩
  have belongs (S) (hs : Cell T B S) (j) (hj : j ∉ B.tables) (a) (hq : X.q j a ≠ 0) :
      P.terminals j a ∈ S ↔ B.owner j ∈ S := by
    obtain ⟨V,hv,hv',ht'⟩ := locate j (tn j hj) a hq
    have t := hJ j (tn j hj)
    rw [AssignTable,ite_eq_right hj] at t
    obtain ⟨W,hw,ho,hw'⟩ := t
    have he := partitionSubroutine_aux_major hv hw hv' hw'
    subst W
    exact ⟨fun h ↦ partitionSubroutine_aux_equal hv hs ht' h ▸ ho,
      fun h ↦ partitionSubroutine_aux_equal hv hs ho h ▸ ht'⟩
  refine ⟨⟨agree,entries,fun S hs ↦ ?_⟩,fun j hj ↦ (tg j hj).1,fun _ _ p hp _ ↦ hg.1 p hp⟩
  refine ⟨⟨fun i ↦ ?_,fun i ↦ ?_,fun i ↦ ?_,fun j ↦ ?_,
    partitionSubroutine_aux_balance (B := B) (S := S) (A := inCell P B S X) hx.1 ?_ ?_⟩,?_⟩
  · simp only [inCell,Pi.zero_apply]
    split
    · exact lo i
    · exact le_rfl
  · simp only [inCell]
    split
    · exact hx.1.2.2.1 i
    · exact hhi i
  · simp only [inCell]; split
    · exact fun _ ↦ ‹_›
    · exact fun h ↦ (h rfl).elim
  · by_cases h : j ∉ B.tables ∧ B.owner j ∈ S
    · simp only [inCell,ite_eq_left h]
      exact ⟨hx.1.2.2.2 j,fun _ ↦ h,fun i hi ↦ by_contra fun hn ↦
        hi ((belongs S hs j h.1 i hn).mpr h.2)⟩
    · simp [inCell,h,hz]
  · intro i hi
    by_cases h : i ∈ B.arcs
    · simp [inCell,h,agree i h]
    obtain ⟨z,V,hv,h₁,h₂⟩ := ax i h
    have eq := hi.elim (partitionSubroutine_aux_equal hv hs h₁)
      (partitionSubroutine_aux_equal hv hs h₂)
    subst V
    simp [inCell,h,h₁,h₂,z]
  · intro j i hi
    by_cases h : j ∈ B.tables
    · simp [inCell,h,(entries j h).1]
    have hz' := (hb.2.2.2.2 j h).1
    by_cases hn : X.q j i = 0
    · simp only [inCell,hz',Pi.zero_apply,add_zero]
      split <;> simp [hn]
    · simp [inCell,h,hz',(belongs S hs j h i hn).mp hi]
  · intro no
    have z (j) (h : j ∉ B.tables ∧ B.owner j ∈ S) : X.q j = 0 := by
      funext a
      by_contra hn
      exact no (partitionSubroutine_aux_coverCell hs ((belongs S hs j h.1 a hn).mpr h.2)
        ((tg j h.1).2.2 a hn).1)
    refine ⟨funext fun i ↦ ?_,funext fun j ↦ ?_,funext fun j ↦ ?_⟩
    · simp only [inCell,Pi.zero_apply]
      split
      · rename_i h
        by_contra hn
        have hn' : i ∉ F.guessedArcs := fun a ↦ h.1 (har.symm ▸ mem_union_left _ a)
        exact no (partitionSubroutine_aux_coverCell hs h.2.1 (hg.2.1 i hn' hn).2.2)
      · rfl
    · simp only [inCell,Pi.zero_apply]; split <;> first | exact z j ‹_› | rfl
    · simp only [inCell,Pi.zero_apply]
      split
      · rename_i h
        exact (tg j h.1).2.1 (z j h)
      · rfl

end

section
open Finset

local notation "sameC" => partitionSubroutine_aux_same
local notation "Guesses" => List (ℕ × ℕ)

private def partitionSubroutine_aux_lookup (l : Guesses) (i : ℕ) :=
  l.foldr (fun a b ↦ if a.1 = i then a.2+1 else b) 0

local notation "lookupC" => partitionSubroutine_aux_lookup

private theorem partitionSubroutine_aux_hit (l : Guesses) (i : ℕ) :
    lookupC l i ≠ 0 ↔ i ∈ l.map Prod.fst := by
  induction l with
  | nil => simp [partitionSubroutine_aux_lookup]
  | cons a l ih =>
    change (if a.1 = i then a.2+1 else lookupC l i) ≠ 0 ↔ _
    by_cases h : a.1 = i
    · simp [h]
    · simp [h,Ne.symm h,ih]

private theorem partitionSubroutine_aux_read (l : Guesses) (i b : ℕ)
    (h : lookupC l i ≠ 0) (hs : ∀ a ∈ l, a.1 = i → a.2 = b) : lookupC l i = b+1 := by
  induction l with
  | nil => exact (h rfl).elim
  | cons a l ih =>
    change (if a.1 = i then a.2+1 else lookupC l i) = _
    split
    · exact congrArg Nat.succ (hs a List.mem_cons_self ‹_›)
    · rename_i hn
      exact ih (by simpa [partitionSubroutine_aux_lookup,hn] using h)
        (fun _ hm ↦ hs _ (List.mem_cons_of_mem _ hm))

private def partitionSubroutine_aux_row (C : Table G) (a : ℕ) : Fin C.size :=
  if h : a-1 < C.size then ⟨a-1,h⟩ else ⟨0,C.nonempty⟩

private def partitionSubroutine_aux_fixed (P : TableGraph G n e k) (l : Guesses) :
    TableAssignment G e k :=
  let row := fun j ↦ (P.table j).row (partitionSubroutine_aux_row (P.table j) (lookupC l (e+j.val)))
  ⟨fun i ↦ min (↑(lookupC l i.val - 1) : ℤ) (P.hi i),
   fun j ↦ if lookupC l (e+j.val) = 0 then 0 else (row j).q,
   fun j ↦ if lookupC l (e+j.val) = 0 then 0 else (row j).h,
   fun j ↦ if lookupC l (e+j.val) = 0 then 0 else (row j).c⟩

variable (T : Survivor P m κ) (ps : List (BallPair n))

private def partitionSubroutine_aux_home (j : Fin k) :=
  let t := P.terminals j
  if sameC T ps (t 0) (t 1) ∨ sameC T ps (t 0) (t 2) then t 0 else t 1

private def partitionSubroutine_aux_exists (j : Fin k) :=
  let t := P.terminals j
  (sameC T ps (t 0) (t 1) ∨ sameC T ps (t 0) (t 2)) ∨ sameC T ps (t 1) (t 2)

private def partitionSubroutine_aux_retain (i : Fin e) :=
  0 < P.hi i ∧ P.price.val i ≤ δ*T.scale ∧ sameC T ps (P.D.tail i) (P.D.head i)

private def partitionSubroutine_aux_arcs (e : ℕ) (l : Guesses) :=
  univ.filter fun i : Fin e ↦ lookupC l i.val ≠ 0

private def partitionSubroutine_aux_tables (e k : ℕ) (l : Guesses) :=
  univ.filter fun j : Fin k ↦ lookupC l (e+j.val) ≠ 0

private def partitionSubroutine_aux_build (l : Guesses) : Branch G n e k :=
  ⟨ps,univ.filter (fun i ↦ lookupC l i.val ≠ 0 ∨ ¬partitionSubroutine_aux_retain T ps i),
    univ.filter (fun j ↦ (j ∈ T.reserved ∨ lookupC l (e+j.val) ≠ 0) ∨
      ¬partitionSubroutine_aux_exists T ps j),
    partitionSubroutine_aux_home T ps, partitionSubroutine_aux_fixed P l⟩

private def partitionSubroutine_aux_trim (l : Guesses) :=
  if T.reserved ⊆ partitionSubroutine_aux_tables e k l then l else []

private theorem partitionSubroutine_aux_homeSpec (B : Branch G n e k) (he : B.pairs = ps)
    (j : Fin k) :
    (partitionSubroutine_aux_exists T ps j →
      ∃ V, Cell T B V ∧ partitionSubroutine_aux_home T ps j ∈ V ∧ Majority P V j) ∧
    ((∃ V, Cell T B V ∧ Majority P V j) → partitionSubroutine_aux_exists T ps j) := by
  subst ps
  let t := P.terminals j
  constructor
  · intro h
    obtain ⟨V,hv,hh⟩ := partitionSubroutine_aux_class T B (partitionSubroutine_aux_home T B.pairs j)
    refine ⟨V,hv,hh,?_⟩
    change (sameC T B.pairs (t 0) (t 1) ∨ sameC T B.pairs (t 0) (t 2)) ∨
      sameC T B.pairs (t 1) (t 2) at h
    unfold partitionSubroutine_aux_home at hh
    dsimp only at hh
    split at hh
    · rename_i h'
      rcases h' with a | a
      · exact partitionSubroutine_aux_pair (a := 0) (b := 1) (by decide) hh
          ((partitionSubroutine_aux_relation hv hh).mpr fun p hp b ↦ (a p hp b).symm)
      · exact partitionSubroutine_aux_pair (a := 0) (b := 2) (by decide) hh
          ((partitionSubroutine_aux_relation hv hh).mpr fun p hp b ↦ (a p hp b).symm)
    · rename_i h'
      exact partitionSubroutine_aux_pair (a := 1) (b := 2) (by decide) hh
        ((partitionSubroutine_aux_relation hv hh).mpr fun p hp b ↦ (h.resolve_left h' p hp b).symm)
  · rintro ⟨V,hv,hm⟩
    obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp hm
    have rel := partitionSubroutine_aux_relation (u := P.terminals j b) (v := P.terminals j a)
      hv (by simpa using hb)
    have ha' := rel.mp (by simpa using ha)
    have hb' : sameC T B.pairs (P.terminals j b) (P.terminals j a) :=
      fun p hp i ↦ (ha' p hp i).symm
    unfold partitionSubroutine_aux_exists
    fin_cases a <;> fin_cases b <;>
      first
      | exact (hab rfl).elim
      | exact Or.inl (.inl ha')
      | exact Or.inl (.inr ha')
      | exact Or.inr ha'
      | exact Or.inl (.inl hb')
      | exact Or.inl (.inr hb')
      | exact Or.inr hb'

private theorem partitionSubroutine_aux_budget (e k : ℕ) (l : Guesses) :
    (partitionSubroutine_aux_arcs e l).card +
      (partitionSubroutine_aux_tables e k l).card ≤ l.length := by
  let I := partitionSubroutine_aux_arcs e l
  let J := partitionSubroutine_aux_tables e k l
  let f : Fin e ⊕ Fin k → ℕ := Sum.elim Fin.val (fun j ↦ e+j.val)
  have inj : Function.Injective f := by
    rintro (i|j) (a|b) h <;> simp only [f,Sum.elim_inl,Sum.elim_inr] at h <;>
      (first | exact congrArg Sum.inl (Fin.ext h) | exact congrArg Sum.inr (Fin.ext (Nat.add_left_cancel h)) | omega)
  have sub : ((I.disjSum J).image f) ⊆ (l.map Prod.fst).toFinset := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    apply List.mem_toFinset.mpr
    apply (partitionSubroutine_aux_hit _ _).mp
    cases i with
    | inl i => simpa [I,partitionSubroutine_aux_arcs,f] using hi
    | inr i => simpa [J,partitionSubroutine_aux_tables,f] using hi
  have h := (card_le_card sub).trans (List.toFinset_card_le _)
  rw [card_image_of_injective _ inj,card_disjSum,List.length_map] at h
  exact h

end

section
open Finset
local notation "Guesses" => List (ℕ × ℕ)
local notation "lookupC" => partitionSubroutine_aux_lookup
local notation "buildC" => partitionSubroutine_aux_build
local notation "arcsC" => partitionSubroutine_aux_arcs
local notation "tablesC" => partitionSubroutine_aux_tables
local notation "trimC" => partitionSubroutine_aux_trim
local notation "listsB" => coverByPairsOfBalls_aux_lists

variable (T : Survivor P m κ)

private theorem partitionSubroutine_aux_valid (ps : List (BallPair n)) (l : Guesses)
    (h : WithinBoundaryBudget m κ (arcsC e l) (T.reserved ∪ tablesC e k l)) :
    IndependentCells T (buildC T ps l) ∧
    ∃ F : Boundary e k, F.Describes T (buildC T ps l) ∧ F.guessedArcs = arcsC e l ∧
      F.guessedTables = T.reserved ∪ tablesC e k l := by
  let B := buildC T ps l
  let I := arcsC e l
  let J := T.reserved ∪ tablesC e k l
  have ai (i) : i ∈ B.arcs ↔ i ∈ I ∨ ¬partitionSubroutine_aux_retain T ps i := by
    simp [B,I,partitionSubroutine_aux_build,partitionSubroutine_aux_arcs]
  have tj (j) : j ∈ B.tables ↔ j ∈ J ∨ ¬partitionSubroutine_aux_exists T ps j := by
    simp [B,J,partitionSubroutine_aux_build,partitionSubroutine_aux_tables]
  have asub : I ⊆ B.arcs := fun i hi ↦ (ai i).mpr (.inl hi)
  have tsub : J ⊆ B.tables := fun j hj ↦ (tj j).mpr (.inl hj)
  obtain ⟨_,hi,hz⟩ := partitionSubroutine_aux_bounds T
  have az (i) (h : i ∉ I) : B.fixed.x i = 0 := by
    have e : lookupC l i.val = 0 := by simpa [I,partitionSubroutine_aux_arcs] using h
    have t : (0:ℤ) ≤ P.hi i := hi i
    simp [B,partitionSubroutine_aux_build,partitionSubroutine_aux_fixed,e,t]
  have tz (j) (h : j ∉ J) : B.fixed.q j = 0 ∧ B.fixed.h j = 0 := by
    have ht : j ∉ tablesC e k l := fun a ↦ h (mem_union_right _ a)
    have he : lookupC l (e+j.val) = 0 := by simpa [partitionSubroutine_aux_tables] using ht
    simp [B,partitionSubroutine_aux_build,partitionSubroutine_aux_fixed,he]
  have ar (i) (h : i ∉ I) : i ∉ B.arcs ↔ RetainArc T B i := by
    rw [ai,not_or,not_not,and_iff_right h]
    refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
    constructor
    · intro hh
      obtain ⟨V,hv,hv'⟩ := partitionSubroutine_aux_class T B (P.D.head i)
      exact ⟨V,hv,(partitionSubroutine_aux_relation hv hv').mpr hh,hv'⟩
    · rintro ⟨V,hv,a,b⟩
      exact (partitionSubroutine_aux_relation hv b).mp a
  have tr (j) (h : j ∉ J) : AssignTable T B j := by
    have home := partitionSubroutine_aux_homeSpec T ps B rfl j
    unfold AssignTable
    split
    · rename_i hj
      exact ⟨mt home.2 (((tj j).mp hj).resolve_left h),tz j h⟩
    · rename_i hj
      exact home.1 (by_contra fun hn ↦ hj ((tj j).mpr (.inr hn)))
  constructor
  · refine ⟨fun i ↦ le_min (Int.natCast_nonneg _) (hi i),fun i ↦ min_le_right _ _,
      fun j ↦ ?_,fun i hn ↦ ?_,fun j hn ↦ ?_⟩
    · simp only [partitionSubroutine_aux_build,partitionSubroutine_aux_fixed]
      split
      · exact hz j
      · exact ⟨_,rfl⟩
    · have hn' := mt (@asub i) hn
      exact ⟨az i hn',((ar i hn').mp hn).2.2⟩
    · have hn' := mt (@tsub j) hn
      have ht := tr j hn'
      rw [AssignTable,ite_eq_right (show j ∉ B.tables from hn)] at ht
      obtain ⟨V,hv,ha,_⟩ := ht
      exact ⟨(tz j hn').1,(tz j hn').2,V,hv,ha⟩
  · refine ⟨⟨I,J,B.arcs \ I,B.tables \ J⟩,⟨h,fun _ a ↦ mem_union_left _ a,
      Finset.disjoint_left.mpr (fun _ a b ↦ (mem_sdiff.mp b).2 a),?_,
      Finset.disjoint_left.mpr (fun _ a b ↦ (mem_sdiff.mp b).2 a),?_,fun i a ↦ ⟨ar i a,az i a⟩,tr⟩,rfl,rfl⟩
    · exact (union_sdiff_of_subset asub).symm
    · exact (union_sdiff_of_subset tsub).symm

private def partitionSubroutine_aux_span (P : TableGraph G n e k) (m : ℕ) :=
  m + ∑ j, (P.table j).size

private def partitionSubroutine_aux_options (P : TableGraph G n e k) (m : ℕ) :=
  List.range (e+k) ×ˢ List.range (partitionSubroutine_aux_span P m)

private def partitionSubroutine_aux_all (ls : List (List (BallPair n))) :=
  (ls ×ˢ listsB (partitionSubroutine_aux_options P m) (boundaryBudget m κ)).map fun p ↦
    buildC T p.1 (trimC T p.2)

private theorem partitionSubroutine_aux_sound {ls : List (List (BallPair n))}
    (hl : partitionSubroutine_aux_lists T ls) :
    ∀ B ∈ partitionSubroutine_aux_all T ls, CellBranch T B := by
  intro B hb
  obtain ⟨⟨ps,l⟩,hp,rfl⟩ := List.mem_map.mp hb
  obtain ⟨hps,hl'⟩ := List.mem_product.mp hp
  have hlen := (coverByPairsOfBalls_aux_member.mp hl').1
  have h : WithinBoundaryBudget m κ (arcsC e (trimC T l)) (T.reserved ∪ tablesC e k (trimC T l)) := by
    unfold partitionSubroutine_aux_trim WithinBoundaryBudget
    split
    · rename_i h
      rw [union_eq_right.mpr h]
      exact (partitionSubroutine_aux_budget e k l).trans hlen
    · have hc := partitionSubroutine_aux_reserved T
      obtain ⟨_,⟨_,hm,_⟩,_⟩ := T.test.1
      simp only [partitionSubroutine_aux_arcs,partitionSubroutine_aux_tables,
        partitionSubroutine_aux_lookup,List.foldr_nil,ne_eq,not_true_eq_false,filter_false,
        card_empty,union_empty,zero_add,boundaryBudget,R]
      omega
  obtain ⟨hs,F,hf,_⟩ := partitionSubroutine_aux_valid T ps _ h
  exact ⟨hs,hl.1 _ hps,F,hf⟩

end

section
open Finset
local notation "lookupC" => partitionSubroutine_aux_lookup
local notation "buildC" => partitionSubroutine_aux_build
local notation "arcsC" => partitionSubroutine_aux_arcs
local notation "tablesC" => partitionSubroutine_aux_tables
local notation "trimC" => partitionSubroutine_aux_trim
local notation "listsB" => coverByPairsOfBalls_aux_lists

omit [AddCommGroup G] [Fintype G] in
private theorem partitionSubroutine_aux_record {I : Finset (Fin e)} {J : Finset (Fin k)}
    (h : WithinBoundaryBudget m κ I J) (v : Fin e → ℕ) (w : Fin k → ℕ)
    (hv : ∀ i, v i < m) (hw : ∀ j, w j < (P.table j).size) :
    ∃ l ∈ listsB (partitionSubroutine_aux_options P m) (boundaryBudget m κ),
      arcsC e l = I ∧ tablesC e k l = J ∧
      (∀ i ∈ I, lookupC l i.val = v i + 1) ∧ ∀ j ∈ J, lookupC l (e+j.val) = w j + 1 := by
  let l := (I.toList.map fun i ↦ (i.val,v i)) ++ (J.toList.map fun j ↦ (e+j.val,w j))
  have mem (a : ℕ × ℕ) : a ∈ l ↔
      (∃ i ∈ I, (i.val,v i) = a) ∨ (∃ j ∈ J, (e+j.val,w j) = a) := by simp [l]
  have arcs (i : Fin e) : lookupC l i.val ≠ 0 ↔ i ∈ I := by
    rw [partitionSubroutine_aux_hit,List.mem_map]
    constructor
    · rintro ⟨a,h,eq⟩
      rcases (mem _).mp h with ⟨r,hr,rfl⟩ | ⟨j,hj,rfl⟩
      · exact Fin.ext eq ▸ hr
      · change e + j.val = i.val at eq
        omega
    · exact fun hi ↦ ⟨_,(mem _).mpr (.inl ⟨i,hi,rfl⟩),rfl⟩
  have tabs (j : Fin k) : lookupC l (e+j.val) ≠ 0 ↔ j ∈ J := by
    rw [partitionSubroutine_aux_hit,List.mem_map]
    constructor
    · rintro ⟨a,h,eq⟩
      rcases (mem _).mp h with ⟨r,hr,rfl⟩ | ⟨i,hi,rfl⟩
      · change r.val = e + j.val at eq
        omega
      · exact Fin.ext (Nat.add_left_cancel eq) ▸ hi
    · exact fun hj ↦ ⟨_,(mem _).mpr (.inr ⟨j,hj,rfl⟩),rfl⟩
  refine ⟨l,coverByPairsOfBalls_aux_member.mpr ⟨by simpa [l] using
    (show I.card + J.card ≤ _ from h),?_⟩,?_,?_,?_,?_⟩
  · intro a ha
    rw [partitionSubroutine_aux_options,List.mem_product,List.mem_range,List.mem_range]
    unfold partitionSubroutine_aux_span
    rcases (mem _).mp ha with ⟨r,_,rfl⟩ | ⟨j,_,rfl⟩
    · exact ⟨Nat.lt_add_right _ r.isLt,Nat.lt_add_right _ (hv r)⟩
    · exact ⟨Nat.add_lt_add_left j.isLt e,(hw j).trans_le
        ((single_le_sum (f := fun j ↦ (P.table j).size) (fun _ _ ↦ Nat.zero_le _)
          (mem_univ j)).trans (Nat.le_add_left ..))⟩
  · exact Finset.ext fun i ↦ by rw [partitionSubroutine_aux_arcs,mem_filter,and_iff_right
      (mem_univ _),arcs]
  · exact Finset.ext fun j ↦ by rw [partitionSubroutine_aux_tables,mem_filter,and_iff_right
      (mem_univ _),tabs]
  · intro i hi
    apply partitionSubroutine_aux_read _ _ _ ((arcs i).mpr hi)
    intro a ha he
    rcases (mem _).mp ha with ⟨r,_,rfl⟩ | ⟨j,_,rfl⟩
    · exact congrArg v (Fin.ext he)
    · change e+j.val = i.val at he
      omega
  · intro j hj
    apply partitionSubroutine_aux_read _ _ _ ((tabs j).mpr hj)
    intro a ha he
    rcases (mem _).mp ha with ⟨r,_,rfl⟩ | ⟨i,_,rfl⟩
    · change r.val = e+j.val at he
      omega
    · exact congrArg w (Fin.ext (Nat.add_left_cancel he))

private theorem partitionSubroutine_aux_complete (T : Survivor P m κ)
    {ls : List (List (BallPair n))} (hl : partitionSubroutine_aux_lists T ls)
    (X : TableAssignment G e k) (hx : Chosen P X) (hu : P.cost X ≤ T.zHat.val 0) :
    ∃ B ∈ partitionSubroutine_aux_all T ls, Preserved T B X := by
  obtain ⟨ps,hp,I,J,hb,hr,hg⟩ := partitionSubroutine_aux_guesses T hl hx hu
  obtain ⟨O,⟨h₂,hm,_⟩,_,cap,_⟩ := T.test.1
  have lt (i) : (X.x i).toNat < m := by
    have h := hx.1.2.2.1 i
    rw [cap,cappedUpper] at h
    have h' : X.x i ≤ ↑(m-1) := h.trans (min_le_right ..)
    omega
  choose w hw using hx.1.2.2.2
  obtain ⟨l,hl',ha,ht,ha',ht'⟩ := partitionSubroutine_aux_record (P := P) hb
    (fun i ↦ (X.x i).toNat) (fun j ↦ (w j).val) lt (fun j ↦ (w j).isLt)
  have he : trimC T l = l := ite_eq_left (ht.symm ▸ hr)
  refine ⟨buildC T ps l,List.mem_map.mpr ⟨(ps,l),List.mem_product.mpr ⟨hp,hl'⟩,by simp [he]⟩,?_⟩
  have t : T.reserved ∪ tablesC e k l = J := by rw [ht,union_eq_right.mpr hr]
  obtain ⟨hv,F,hf,hI,hJ⟩ := partitionSubroutine_aux_valid T ps l (by rw [ha,t]; exact hb)
  rw [ha] at hI
  rw [t] at hJ
  refine partitionSubroutine_aux_preserve hx hv hf (by rw [hI,hJ]; exact hg) ?_ ?_
  · intro i hi
    rw [hI] at hi
    have h : 0 ≤ X.x := (partitionSubroutine_aux_bounds T).1 ▸ hx.1.2.1
    simp only [partitionSubroutine_aux_build,partitionSubroutine_aux_fixed,ha' i hi,
      Nat.add_sub_cancel,Int.toNat_of_nonneg (h i),min_eq_left (hx.1.2.2.1 i)]
  · intro j hj
    rw [hJ] at hj
    have eq : partitionSubroutine_aux_row (P.table j) ((w j).val+1) = w j := by
      simp [partitionSubroutine_aux_row]
    simp [partitionSubroutine_aux_build,partitionSubroutine_aux_fixed,ht' j hj,eq,hw]

end

section
local notation "lookupC" => partitionSubroutine_aux_lookup
local notation "Guesses" => List (ℕ × ℕ)

private def partitionSubroutine_aux_code (a : ℕ × ℕ) := Value.pair (.idx a.1) (.idx a.2)

private structure partitionSubroutine_aux_Input where
  G : Type
  [add : AddCommGroup G]
  [fin : Fintype G]
  g : Fin (Fintype.card G) ≃ G
  n : ℕ
  e : ℕ
  k : ℕ
  m : ℕ
  κ : ℕ
  P : TableGraph G n e k
  T : Survivor P m κ

attribute [local instance] partitionSubroutine_aux_Input.add partitionSubroutine_aux_Input.fin
local notation "TaskC" => partitionSubroutine_aux_Input
local notation "codeC" => partitionSubroutine_aux_code

private def partitionSubroutine_aux_src (u : TaskC) := packingInput u.m u.κ (u.T.input u.g)

private def partitionSubroutine_aux_edges (u : TaskC) :=
  Value.vec u.T.f fun i ↦ .endpoints (u.T.D.D.tail i,u.T.D.D.head i)

private theorem partitionSubroutine_aux_positive (T : Survivor P m κ) : 0 ≤ T.dist :=
  fun i ↦ add_nonneg (div_nonneg (testingCostEstimate_aux_nonneg T.test i)
    (partitionSubroutine_aux_scale T).le) (T.charges.1.1 _)

variable {Ω : Type*} {E : Env Ω} {r : Ω → TaskC} {l : Ω → Guesses}

private theorem partitionSubroutine_aux_lookupRun {j : Ω → ℕ}
    (hl : SP E (fun u ↦ .list codeC (l u))) (hj : SP E (fun u ↦ .idx (j u))) :
    SP E (fun u ↦ .idx (lookupC (l u) (j u))) := by
  refine hl.select (g := fun u xs ↦ .idx (lookupC xs (j u))) (Run.zero E) ?_ ?_
  · intro u a xs
    by_cases h : a.1 = j u
    · right
      simp [partitionSubroutine_aux_lookup,h,partitionSubroutine_aux_code,Value.words,Value.width]
    · left; simp [partitionSubroutine_aux_lookup,h]
  intro D k a xs ha hb
  exact ((ha.fst.eq (hj.pull k)).ite (ha.snd.add (.one D)) hb).congr fun i ↦ by
    simp only [partitionSubroutine_aux_lookup,List.foldr_cons]
    split <;> rfl

private theorem partitionSubroutine_aux_rangeRun {n : Ω → ℕ} (h : SP E (fun u ↦ .idx (n u))) :
    SP E (fun u ↦ .list .idx (List.range (n u))) := by
  exact (h.vec (x := fun _ i ↦ .idx i.val) fun _ _ hi ↦ hi).congr fun u ↦
    Value.vec_eq List.length_range.symm (fun i j he ↦ by simp [he])

private theorem partitionSubroutine_aux_zeroRun
    (hg : SP E (fun u ↦ .fixedTable (r u).g)) :
    SP E (fun u ↦ .groupIndex (r u).g 0) := by
  let p := fun u i ↦ (r u).g i = 0
  have he (u) : ∃ i, p u i := ⟨(r u).g.symm 0,Equiv.apply_symm_apply ..⟩
  refine (hg.len.selectIndex he ?_).congr fun u ↦ ?_
  swap
  · have h : (r u).g (pick (he u)) = 0 := pick_spec (he u)
    rw [Value.groupIndex,← h,Equiv.symm_apply_apply]
  intro D k hi
  have z := ((hg.pull k).get (i := fun i ↦ i.2) hi).get (i := fun i ↦ i.2) hi
  exact (z.eq hi).iff fun i ↦ by simp [p,← Fin.ext_iff,Equiv.symm_apply_eq]

private theorem partitionSubroutine_aux_trimRun
    (hl : SP E (fun u ↦ .list codeC (l u)))
    (h : SP E (fun u ↦ (r u).T.input (r u).g)) :
    SP E (fun u ↦ .list codeC (partitionSubroutine_aux_trim (r u).T (l u))) := by
  have res : SP E (fun u ↦ .mask (r u).T.reserved) := h.fst.snd.snd.fst
  have arcs : SP E (fun u ↦ .idx (r u).e) := h.fst.fst.snd.snd.fst.fst.len
  have test : SP E (fun u ↦ .bit (decide ((r u).T.reserved ⊆
      partitionSubroutine_aux_tables (r u).e (r u).k (l u)))) := by
    refine (res.len.all (R := fun u j ↦ j ∈ (r u).T.reserved →
      lookupC (l u) ((r u).e+j.val) ≠ 0) ?_).iff fun u ↦ ?_
    swap
    · simp [Finset.subset_iff,partitionSubroutine_aux_tables]
    intro D k hj
    have val := partitionSubroutine_aux_lookupRun (hl.pull k) ((arcs.pull k).add hj)
    exact ((res.pull k).get (i := fun i ↦ i.2) hj).imp (val.eq (.zero D)).neg
  exact (test.ite hl (Run.nil E (fun _ ↦ codeC))).congr fun u ↦ by
    unfold partitionSubroutine_aux_trim
    split <;> rfl

private theorem partitionSubroutine_aux_fixedRun
    (hl : SP E (fun u ↦ .list codeC (l u)))
    (hp : SP E (fun u ↦ (r u).P.input (r u).g)) :
    SP E (fun u ↦ flowOutput (r u).g (partitionSubroutine_aux_fixed (r u).P (l u))) := by
  have hi : SP E (fun u ↦ .integerVector (r u).P.hi) := hp.snd.snd.fst.snd.fst.snd
  have ht : SP E (fun u ↦ .vec (r u).k ((r u).P.tableInput (r u).g)) := hp.snd.snd.snd
  have zero := partitionSubroutine_aux_zeroRun (r := r) hp.snd.fst.fst
  let t := fun u ↦ partitionSubroutine_aux_fixed (r u).P (l u)
  have pairs : SP E (fun u ↦ .vec (r u).k fun j ↦
      .pair (.integerVector ((t u).q j)) (.groupIndex (r u).g ((t u).h j))) := by
    refine ht.len.vec fun D k hj ↦ ?_
    let Y := fun i : Steps (fun u ↦ (r u).k) ↦ (r i.1).P.table i.2
    let a := fun i : Steps (fun u ↦ (r u).k) ↦ lookupC (l i.1) ((r i.1).e+i.2.val)
    have val := partitionSubroutine_aux_lookupRun (hl.pull k) ((hi.len.pull k).add hj)
    have menu := ((ht.pull k).get (i := fun i ↦ i.2) hj).snd.fst
    have b := val.sub (Run.one D)
    have idx : SP D (fun i ↦ .idx (partitionSubroutine_aux_row (Y i) (a i)).val) := by
      refine ((b.lt menu.len).ite b (.zero D)).congr fun i ↦ ?_
      change (if a i - 1 < (Y i).size then _ else _) = _
      unfold partitionSubroutine_aux_row
      split <;> rfl
    have row := menu.get (i := fun i ↦ partitionSubroutine_aux_row (Y i) (a i)) idx
    have z : SP D (fun _ ↦ .integerVector (0 : Triple)) := by
      exact ((Run.const D 3).vector (x := fun _ _ ↦ 0) (fun F _ _ ↦ Run.zeroQ F)).congr
        fun _ ↦ by simp [Value.integerVector]
    refine ((val.eq (.zero D)).ite (z.both (zero.pull k)) row).congr fun i ↦ ?_
    simp only [t,partitionSubroutine_aux_fixed,Y,a]
    split <;> rfl
  refine Run.both (P := fun _ _ ↦ True) (Q := fun _ _ ↦ True) (hi.len.vector ?_)
    (Run.both (P := fun _ _ ↦ True) (Q := fun _ _ ↦ True)
      (ht.len.vec fun _ k hj ↦ ((pairs.pull k).get (i := fun i ↦ i.2) hj).fst)
      (ht.len.vec fun _ k hj ↦ ((pairs.pull k).get (i := fun i ↦ i.2) hj).snd))
  intro D k hi'
  have val := partitionSubroutine_aux_lookupRun (hl.pull k) hi'
  exact (((val.sub (.one D)).castQ).minQ ((hi.pull k).entry hi')).congr fun i ↦ by
    simp [partitionSubroutine_aux_fixed]

end

section
attribute [local instance] partitionSubroutine_aux_Input.add partitionSubroutine_aux_Input.fin
local notation "TaskC" => partitionSubroutine_aux_Input
local notation "sameC" => partitionSubroutine_aux_same
local notation "edgesC" => partitionSubroutine_aux_edges
local notation "eraseG" => partitionSubroutine_aux_forget
local notation "Guesses" => List (ℕ × ℕ)

variable {Ω : Type*} {E : Env Ω} {r : Ω → TaskC} {l : Ω → Guesses}
  {ps : ∀ u, List (BallPair (r u).n)} {x y : ∀ u, Fin (r u).n}

private theorem partitionSubroutine_aux_nearRun {t : Ω → ℚ}
    (hn : SP E (fun u ↦ .idx (r u).n)) (ha : SP E (fun u ↦ edgesC (r u)))
    (hd : SP E (fun u ↦ .rats (r u).T.dist))
    (hx : SP E (fun u ↦ .idx (x u).val)) (hy : SP E (fun u ↦ .idx (y u).val))
    (ht : SP E (fun u ↦ .rat (t u))) (h : ∀ u, t u < 1) :
    SP E (fun u ↦ .bit (decide (NearBy (r u).T.D.D (r u).T.dist (x u) (y u) (t u)))) := by
  have d := coverByPairsOfBalls_aux_distRun (D := fun u ↦ eraseG (r u).T.D.D)
    hn ha hd (fun u ↦ partitionSubroutine_aux_positive _) hy
  exact ((d.entry hx).leQ ht).iff fun u ↦
    (coverByPairsOfBalls_aux_iff (partitionSubroutine_aux_positive _) (h u)).symm.trans
      (partitionSubroutine_aux_near _ _ _ _ _)

private theorem partitionSubroutine_aux_match {A B : Ω → Prop}
    [DecidablePred A] [DecidablePred B]
    (a : SP E (fun u ↦ .bit (decide (A u)))) (b : SP E (fun u ↦ .bit (decide (B u)))) :
    SP E (fun u ↦ .bit (decide (A u ↔ B u))) :=
  ((a.imp b).conj (b.imp a)).iff fun _ ↦ iff_iff_implies_and_implies.symm

private theorem partitionSubroutine_aux_sameRun
    (hn : SP E (fun u ↦ .idx (r u).n)) (ha : SP E (fun u ↦ edgesC (r u)))
    (hd : SP E (fun u ↦ .rats (r u).T.dist))
    (hp : SP E (fun u ↦ .list ballCode (ps u)))
    (hc : ∀ u, CandidateList (r u).T.D.D (r u).T.dist
      (Ξ₄ (r u).m (Θ (r u).m (r u).κ)) (ps u))
    (hx : SP E (fun u ↦ .idx (x u).val)) (hy : SP E (fun u ↦ .idx (y u).val)) :
    SP E (fun u ↦ .bit (decide (sameC (r u).T (ps u) (x u) (y u)))) := by
  let F := fun u p b ↦ balls (r u).T.D.D (r u).T.dist p b
  refine (hp.len.all (R := fun u i ↦ ∀ b, x u ∈ F u ((ps u).get i) b ↔
    y u ∈ F u ((ps u).get i) b) ?_).iff fun u ↦ ?_
  · intro D k hi
    let p := fun i : Steps (fun u ↦ (ps u).length) ↦ (ps i.1).get i.2
    have h (i) (b) := ((hc i.1).2 (p i) (List.get_mem ..)).2 b
    have hp' := (hp.pull k).listGet (i := fun i ↦ i.2) hi
    have q : SP D (fun i ↦ .fractions (p i).radii) := hp'.snd
    have a := q.fractionValues.entry (j := fun _ ↦ (0 : Fin 2)) (.zero D)
    have b := q.fractionValues.entry (j := fun _ ↦ (1 : Fin 2)) (.one D)
    have left (i) : (p i).plus < 1 :=
      lt_of_le_of_lt (h i true).2.1 (by norm_num [δ])
    have right (i) : (p i).minus < 1 :=
      lt_of_le_of_lt (h i false).2.1 (by norm_num [δ])
    have l₁ := partitionSubroutine_aux_nearRun (r := fun i ↦ r i.1) (E := D)
      (hn.pull k) (ha.pull k) (hd.pull k) (x := fun i ↦ (p i).u) hp'.fst.fst (hx.pull k) a left
    have l₂ := partitionSubroutine_aux_nearRun (r := fun i ↦ r i.1) (E := D)
      (hn.pull k) (ha.pull k) (hd.pull k) (x := fun i ↦ (p i).u) hp'.fst.fst (hy.pull k) a left
    have r₁ := partitionSubroutine_aux_nearRun (r := fun i ↦ r i.1) (E := D)
      (hn.pull k) (ha.pull k) (hd.pull k) (y := fun i ↦ (p i).v) (hx.pull k) hp'.fst.snd b right
    have r₂ := partitionSubroutine_aux_nearRun (r := fun i ↦ r i.1) (E := D)
      (hn.pull k) (ha.pull k) (hd.pull k) (y := fun i ↦ (p i).v) (hy.pull k) hp'.fst.snd b right
    exact ((partitionSubroutine_aux_match r₁ r₂).conj
      (partitionSubroutine_aux_match l₁ l₂)).iff fun i ↦ by simp [Bool.forall_bool,F,balls,p,
        BallPair.plus,BallPair.minus]
  · constructor
    · intro h p hp
      obtain ⟨i,hi⟩ := List.mem_iff_get.mp hp
      exact hi ▸ h i
    · exact fun h i ↦ h _ (List.get_mem ..)

private theorem partitionSubroutine_aux_ownRun {j : ∀ u, Fin (r u).k}
    (hn : SP E (fun u ↦ .idx (r u).n)) (ha : SP E (fun u ↦ edgesC (r u)))
    (hd : SP E (fun u ↦ .rats (r u).T.dist))
    (hp : SP E (fun u ↦ .list ballCode (ps u)))
    (hc : ∀ u, CandidateList (r u).T.D.D (r u).T.dist
      (Ξ₄ (r u).m (Θ (r u).m (r u).κ)) (ps u))
    (ht : SP E (fun u ↦ .vec 3 fun i ↦ .idx ((r u).P.terminals (j u) i).val)) :
    SP E (fun u ↦ .pair (.bit (decide (partitionSubroutine_aux_exists (r u).T (ps u) (j u))))
      (.idx (partitionSubroutine_aux_home (r u).T (ps u) (j u)).val)) := by
  have a := ht.get (i := fun _ ↦ (0 : Fin 3)) (.zero E)
  have b := ht.get (i := fun _ ↦ (1 : Fin 3)) (.one E)
  have c := ht.get (i := fun _ ↦ (2 : Fin 3)) (.const E 2)
  have h := (partitionSubroutine_aux_sameRun hn ha hd hp hc a b).disj
    (partitionSubroutine_aux_sameRun hn ha hd hp hc a c)
  have k := partitionSubroutine_aux_sameRun hn ha hd hp hc b c
  refine ((h.disj k).both (h.ite a b)).congr fun u ↦ ?_
  unfold partitionSubroutine_aux_exists partitionSubroutine_aux_home
  dsimp only
  split <;> exact congrArg₂ Value.pair (congrArg Value.bit (decide_eq_decide.mpr Iff.rfl)) rfl

end

section
attribute [local instance] partitionSubroutine_aux_Input.add partitionSubroutine_aux_Input.fin
local notation "TaskC" => partitionSubroutine_aux_Input
local notation "codeC" => partitionSubroutine_aux_code
local notation "edgesC" => partitionSubroutine_aux_edges
local notation "buildC" => partitionSubroutine_aux_build
local notation "Guesses" => List (ℕ × ℕ)

variable {Ω : Type*} {E : Env Ω} {r : Ω → TaskC} {l : Ω → Guesses}
  {ps : ∀ u, List (BallPair (r u).n)} {x y : ∀ u, Fin (r u).n}

set_option maxHeartbeats 800000 in
private theorem partitionSubroutine_aux_buildRun
    (h : SP E (fun u ↦ (r u).T.input (r u).g)) (ha : SP E (fun u ↦ edgesC (r u)))
    (hd : SP E (fun u ↦ .rats (r u).T.dist))
    (hs : SP E (fun u ↦ .rat (r u).T.scale))
    (hp : SP E (fun u ↦ .list ballCode (ps u)))
    (hc : ∀ u, CandidateList (r u).T.D.D (r u).T.dist
      (Ξ₄ (r u).m (Θ (r u).m (r u).κ)) (ps u))
    (hl : SP E (fun u ↦ .list codeC (l u))) :
    SP E (fun u ↦ (buildC (r u).T (ps u) (l u)).input (r u).g) := by
  have H : SP E (fun u ↦ (r u).P.input (r u).g) := h.fst.fst
  have res : SP E (fun u ↦ .mask (r u).T.reserved) := h.fst.snd.snd.fst
  have e := H.snd.snd.fst.fst.len
  have price : SP E (fun u ↦ .fractions (r u).P.price) := H.snd.snd.fst.snd.snd
  have hi : SP E (fun u ↦ .integerVector (r u).P.hi) := H.snd.snd.fst.snd.fst.snd
  have own : SP E (fun u ↦ .vec (r u).k fun j ↦
      .pair (.bit (decide (partitionSubroutine_aux_exists (r u).T (ps u) j)))
        (.idx (partitionSubroutine_aux_home (r u).T (ps u) j).val)) := by
    refine res.len.vec fun D k hj ↦ ?_
    exact partitionSubroutine_aux_ownRun (E := D) (r := fun i ↦ r i.1) (j := fun i ↦ i.2)
      (H.fst.pull k) (ha.pull k) (hd.pull k) (hp.pull k) (fun i ↦ hc i.1)
      (((H.snd.snd.snd.pull k).get (i := fun i ↦ i.2) hj).fst)
  have arc : SP E (fun u ↦ .mask (buildC (r u).T (ps u) (l u)).arcs) := by
    refine e.vec fun D k hj ↦ ?_
    have val := partitionSubroutine_aux_lookupRun (hl.pull k) hj
    have a := (H.snd.snd.fst.fst.pull k).get (i := fun i ↦ i.2) hj
    have inner := partitionSubroutine_aux_sameRun (E := D) (r := fun i ↦ r i.1)
      (x := fun i ↦ (r i.1).P.D.tail i.2) (y := fun i ↦ (r i.1).P.D.head i.2)
      (H.fst.pull k) (ha.pull k) (hd.pull k) (hp.pull k) (fun i ↦ hc i.1) a.fst a.snd
    have cap := (Run.zeroQ D).ltQ ((hi.pull k).entry hj)
    have low := ((price.fractionValues.pull k).entry hj).leQ
      ((coverByPairsOfBalls_aux_const D).mulQ (hs.pull k))
    exact ((val.eq (.zero D)).neg.disj (cap.conj (low.conj inner)).neg).iff fun i ↦ by
      simp [partitionSubroutine_aux_build,partitionSubroutine_aux_retain]
  have tab : SP E (fun u ↦ .mask (buildC (r u).T (ps u) (l u)).tables) := by
    refine res.len.vec fun D k hj ↦ ?_
    have val := partitionSubroutine_aux_lookupRun (hl.pull k) ((e.pull k).add hj)
    have a := (res.pull k).get (i := fun i ↦ i.2) hj
    have b := ((own.pull k).get (i := fun i ↦ i.2) hj).fst
    exact ((a.disj (val.eq (.zero D)).neg).disj b.neg).iff fun i ↦ by
      simp [partitionSubroutine_aux_build]
  exact hp.both (arc.both (tab.both ((res.len.vec (x := fun u j ↦
      .idx (partitionSubroutine_aux_home (r u).T (ps u) j).val)
      fun _ k hj ↦ ((own.pull k).get (i := fun i ↦ i.2) hj).snd).both
        (partitionSubroutine_aux_fixedRun hl H))))

end

section
attribute [local instance] partitionSubroutine_aux_Input.add partitionSubroutine_aux_Input.fin
local notation "TaskC" => partitionSubroutine_aux_Input
local notation "srcC" => partitionSubroutine_aux_src
local notation "Guesses" => List (ℕ × ℕ)

variable {Ω : Type*} {E : Env Ω} {r : Ω → TaskC} {l : Ω → Guesses}
  {ps : ∀ u, List (BallPair (r u).n)} {x y : ∀ u, Fin (r u).n}

private def partitionSubroutine_aux_theta (m κ : ℕ) := α m κ + m * Ξ₂ m κ + m^2
local notation "thetaC" => partitionSubroutine_aux_theta

private theorem partitionSubroutine_aux_thetaEq (m κ : ℕ) : Θ m κ = (thetaC m κ : ℚ) := by
  simp [Θ,partitionSubroutine_aux_theta]

private theorem partitionSubroutine_aux_xi (m κ : ℕ) : Ξ₃ (Θ m κ) = thetaC m κ * 16 := by
  rw [partitionSubroutine_aux_thetaEq]
  simpa using coverByPairsOfBalls_aux_ceil (thetaC m κ) 0

private theorem partitionSubroutine_aux_computable :
    Computable (fun p : ℕ × ℕ ↦ thetaC p.1 p.2) ∧
    Computable (fun p : ℕ × ℕ ↦ 2^(Z p.1+1)) ∧
    Computable (fun p : ℕ × ℕ ↦ boundaryBudget p.1 p.2) := by
  have a := Primrec.nat_add.to_comp
  have b := Primrec.nat_mul.to_comp
  have pow : Computable₂ ((· ^ ·) : ℕ → ℕ → ℕ) := (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp
  have size : Computable (fun p : ℕ × ℕ ↦ batchSize p.1 p.2) := a.comp (b.comp .fst .snd) (.const 1)
  have one : Computable (fun p : ℕ × ℕ ↦ Ξ₁ p.1 p.2) :=
    a.comp (.const 1) (b.comp (b.comp (.const 2) size) (a.comp .snd (.const 1)))
  have two : Computable (fun p : ℕ × ℕ ↦ Ξ₂ p.1 p.2) :=
    b.comp (b.comp (pow.comp (a.comp .snd (.const 1)) (.const 2)) size)
      (a.comp (a.comp (pow.comp size (.const 2)) (.const 1)) (.const 1))
  have al : Computable (fun p : ℕ × ℕ ↦ α p.1 p.2) :=
    b.comp (.const 4) (a.comp (a.comp (b.comp (pow.comp (.const 2) .fst) one)
      (b.comp (.const 3) .fst)) (.const 1))
  have th : Computable (fun p : ℕ × ℕ ↦ thetaC p.1 p.2) :=
    a.comp (a.comp al (b.comp .fst two)) (pow.comp .fst (.const 2))
  have z : Computable (fun p : ℕ × ℕ ↦ 2^(Z p.1+1)) :=
    pow.comp (.const 2) (a.comp (b.comp .fst (pow.comp (Primrec.nat_sub.to_comp.comp
      (b.comp (.const 2) .fst) (.const 1)) (.const 3))) (.const 1))
  have t : Computable (fun p : ℕ × ℕ ↦ Ξ₃ (Θ p.1 p.2)) := by
    simp only [partitionSubroutine_aux_xi]
    exact b.comp th (.const 16)
  have four := b.comp (b.comp (.const 2) Computable.fst) (a.comp t Computable.fst)
  exact ⟨th,z,a.comp (a.comp (a.comp (b.comp (.const 2) .fst)
    (b.comp (b.comp al (.const 16)) z)) (b.comp (b.comp (.const 4) t) four)) (a.comp t four)⟩

private theorem partitionSubroutine_aux_powerRun {n : Ω → ℕ}
    (hn : SP E (fun u ↦ .idx (n u))) (ht : Time E.N fun u ↦ 2^n u) :
    SP E (fun u ↦ .idx (2^n u)) := by
  refine hn.fold (s := fun _ i ↦ .idx (2^i)) (Run.one E) ⟨?_,.const 0⟩ ?_
  · exact ((ht.add (.const 1)).pull Sigma.fst).mono fun i ↦
      Nat.add_le_add_right (Nat.pow_le_pow_right (by decide) i.2.isLt.le) 1
  intro F _ _ acc
  exact (acc.mul (Run.const F 2)).congr fun _ ↦ by rw [pow_succ]

private theorem partitionSubroutine_aux_numbers (h : SP E (fun u ↦ srcC (r u)))
    (hm : Time E.N fun u ↦ 2^(r u).m) (hz : Time E.N fun u ↦ 2^(Z (r u).m+1)) :
    SP E (fun u ↦ .idx (α (r u).m (r u).κ)) ∧
    SP E (fun u ↦ .idx (thetaC (r u).m (r u).κ)) ∧
    SP E (fun u ↦ .idx (boundaryBudget (r u).m (r u).κ)) := by
  have m := h.fst.fst
  have k := h.fst.snd
  have two := Run.const E 2
  have six := Run.const E 16
  have one := Run.one E
  have s := (m.mul k).add one
  have a := k.add one
  have t := one.add ((two.mul s).mul a)
  have p := partitionSubroutine_aux_powerRun m hm
  have al : SP E (fun u ↦ .idx (α (r u).m (r u).κ)) :=
    (Run.const E 4).mul (((p.mul t).add ((Run.const E 3).mul m)).add one)
  have b := ((a.mul a).mul s).mul (((s.mul s).add one).add one)
  have th : SP E (fun u ↦ .idx (thetaC (r u).m (r u).κ)) := by
    refine ((al.add (m.mul b)).add (m.mul m)).congr fun u ↦ ?_
    simp only [partitionSubroutine_aux_theta,Ξ₂,batchMass,batchSize,pow_two]
  have z := (two.mul m).sub one
  have Z' : SP E (fun u ↦ .idx (Z (r u).m+1)) :=
    ((m.mul ((z.mul z).mul z)).add one).congr fun u ↦ by simp only [Z,pow_succ,pow_zero,one_mul]
  have rr := (two.mul m).add ((al.mul six).mul (partitionSubroutine_aux_powerRun Z' hz))
  have x := th.mul six
  have y := (two.mul m).mul (x.add m)
  refine ⟨al,th,((rr.add (((Run.const E 4).mul x).mul y)).add (x.add y)).congr ?_⟩
  intro u
  simp only [boundaryBudget,R,Ξ₅,Ξ₄,partitionSubroutine_aux_xi]

end

section
attribute [local instance] partitionSubroutine_aux_Input.add partitionSubroutine_aux_Input.fin
local notation "TaskC" => partitionSubroutine_aux_Input
local notation "codeC" => partitionSubroutine_aux_code
local notation "srcC" => partitionSubroutine_aux_src
local notation "edgesC" => partitionSubroutine_aux_edges
local notation "buildC" => partitionSubroutine_aux_build
local notation "eraseG" => partitionSubroutine_aux_forget
local notation "Guesses" => List (ℕ × ℕ)

variable {Ω : Type*} {E : Env Ω} {r : Ω → TaskC} {l : Ω → Guesses}
  {ps : ∀ u, List (BallPair (r u).n)} {x y : ∀ u, Fin (r u).n}

local notation "thetaC" => partitionSubroutine_aux_theta

private theorem partitionSubroutine_aux_z (u : TaskC) : 0 < u.T.zHat.num 0 := by
  have h : 0 < u.T.zHat.val 0 := by
    obtain ⟨c,hc,_,i,_,he⟩ := u.T.test.2.2.1
    rw [he]; positivity
  have hd : 0 < (u.T.zHat.den 0 : ℚ) := by exact_mod_cast u.T.zHat.pos _
  rw [Fractions.val,lt_div_iff₀ hd,zero_mul] at h
  exact_mod_cast h

private def partitionSubroutine_aux_dist (u : TaskC) : Fractions u.T.f :=
  let c := u.T.D.price
  let z := u.T.zHat
  let y := u.T.y
  let v := u.T.D.D.head
  ⟨fun i ↦ c.num i * z.den 0 * α u.m u.κ * y.den (v i) + y.num (v i) * c.den i * z.num 0,
   fun i ↦ c.den i * (z.num 0).toNat * y.den (v i),
   fun i ↦ Nat.mul_pos (Nat.mul_pos (c.pos i) (by
     have h : 0 < z.num 0 := partitionSubroutine_aux_z u
     omega)) (y.pos _)⟩

private theorem partitionSubroutine_aux_distEq (u : TaskC) :
    (partitionSubroutine_aux_dist u).val = u.T.dist := by
  funext i
  have hz := partitionSubroutine_aux_z u
  have hn : (u.T.zHat.num 0 : ℚ) ≠ 0 := by exact_mod_cast hz.ne'
  have hc : (u.T.D.price.den i : ℚ) ≠ 0 := by exact_mod_cast (u.T.D.price.pos i).ne'
  have hy : (u.T.y.den (u.T.D.D.head i) : ℚ) ≠ 0 := by exact_mod_cast (u.T.y.pos _).ne'
  have ha : (α u.m u.κ : ℚ) ≠ 0 := by unfold α; positivity
  have hd : (u.T.zHat.den 0 : ℚ) ≠ 0 := by exact_mod_cast (u.T.zHat.pos _).ne'
  have ht : ((u.T.zHat.num 0).toNat : ℚ) = u.T.zHat.num 0 := by
    exact_mod_cast Int.toNat_of_nonneg hz.le
  simp only [partitionSubroutine_aux_dist,Survivor.dist,Toll.arcLength,Survivor.scale,
    Fractions.val,Nat.cast_mul,Int.cast_add,Int.cast_mul,Int.cast_natCast,ht]
  field_simp

private def partitionSubroutine_aux_bound (u : TaskC) : Fractions 1 :=
  ⟨fun _ ↦ thetaC u.m u.κ,fun _ ↦ 1,fun _ ↦ Nat.one_pos⟩

private def partitionSubroutine_aux_request (u : TaskC) :=
  coverInput (eraseG u.T.D.D) (partitionSubroutine_aux_dist u) u.m (partitionSubroutine_aux_bound u)

private theorem partitionSubroutine_aux_prepare (arg : SP E (fun u ↦ srcC (r u)))
    (hm : Time E.N fun u ↦ 2^(r u).m) (hz : Time E.N fun u ↦ 2^(Z (r u).m+1)) :
    SP E (fun u ↦ partitionSubroutine_aux_request (r u)) ∧
    SP E (fun u ↦ .rat (r u).T.scale) := by
  obtain ⟨al,th,_⟩ := partitionSubroutine_aux_numbers arg hm hz
  have h : SP E (fun u ↦ (r u).T.input (r u).g) := arg.snd
  have z : SP E (fun u ↦ .fractions (r u).T.zHat) := h.fst.snd.fst
  have y : SP E (fun u ↦ .fractions (r u).T.y) := h.snd.snd
  have graph : SP E (fun u ↦ .pricedGraph (r u).g (r u).T.D) := h.fst.snd.snd.snd.snd
  have tails := graph.snd.fst.fst
  have heads := graph.snd.fst.snd
  have c : SP E (fun u ↦ .fractions (r u).T.D.price) := graph.snd.snd.fst
  have zn := z.fst.entry (j := fun _ ↦ (0 : Fin 1)) (Run.zero E)
  have zd := z.snd.entry (j := fun _ ↦ (0 : Fin 1)) (Run.zero E)
  have el : SP E (fun u ↦ edgesC (r u)) := tails.len.vec fun _ k hi ↦
    ((tails.pull k).get (i := fun i ↦ i.2) hi).both ((heads.pull k).get (i := fun i ↦ i.2) hi)
  have b : SP E (fun u ↦ .fractions (partitionSubroutine_aux_bound (r u))) := by
    refine Run.both (P := fun _ _ ↦ True) (Q := fun _ _ ↦ True)
      ((Run.one E).vector ?_) ((Run.one E).vector ?_)
    · exact fun _ k _ ↦ (th.castQ.pull k).congr fun _ ↦ by simp [partitionSubroutine_aux_bound]
    · exact fun F _ _ ↦ (Run.oneQ F).congr fun _ ↦ by simp [partitionSubroutine_aux_bound]
  have d : SP E (fun u ↦ .fractions (partitionSubroutine_aux_dist (r u))) := by
    refine Run.both (P := fun _ _ ↦ True) (Q := fun _ _ ↦ True)
      (tails.len.vector ?_) (tails.len.vector ?_)
    · intro F k hi
      have a := (heads.pull k).get (i := fun i ↦ i.2) hi
      have vy := (y.snd.pull k).entry a
      have uy := (y.fst.pull k).entry a
      have cn := (c.fst.pull k).entry hi
      have cd := (c.snd.pull k).entry hi
      refine ((((cn.mulQ (zd.pull k)).mulQ (al.castQ.pull k)).mulQ vy).addQ
        ((uy.mulQ cd).mulQ (zn.pull k))).congr fun i ↦ ?_
      simp [partitionSubroutine_aux_dist]
    · intro F k hi
      have a := (heads.pull k).get (i := fun i ↦ i.2) hi
      refine ((((c.snd.pull k).entry hi).mulQ (zn.pull k)).mulQ
        ((y.snd.pull k).entry a)).congr fun i ↦ ?_
      have ht : (((r i.1).T.zHat.num 0).toNat : ℚ) = (r i.1).T.zHat.num 0 := by
        exact_mod_cast Int.toNat_of_nonneg (partitionSubroutine_aux_z _).le
      simp [partitionSubroutine_aux_dist,ht]
  exact ⟨(arg.fst.fst.both b).both (graph.fst.both (el.both d)),
    (z.fractionValues.entry (j := fun _ ↦ (0 : Fin 1)) (.zero E)).divQ al.castQ
      (fun u ↦ by unfold α; positivity)⟩

private theorem partitionSubroutine_aux_post {ls : ∀ u, List (List (BallPair (r u).n))}
    (arg : SP E (fun u ↦ srcC (r u)))
    (hm : Time E.N fun u ↦ 2^(r u).m) (hz : Time E.N fun u ↦ 2^(Z (r u).m+1))
    (ht : Time E.N fun u ↦ ((partitionSubroutine_aux_options (r u).P (r u).m).length+1)^
      boundaryBudget (r u).m (r u).κ)
    (hl : SP E (fun u ↦ .list (.list ballCode) (ls u)))
    (hc : ∀ u, partitionSubroutine_aux_lists (r u).T (ls u)) :
    SP E (fun u ↦ .ofList (fun B ↦ B.input (r u).g)
      (partitionSubroutine_aux_all (r u).T (ls u))) := by
  obtain ⟨req,hs⟩ := partitionSubroutine_aux_prepare arg hm hz
  have arcs : SP E (fun u ↦ edgesC (r u)) := req.snd.snd.fst
  have d : SP E (fun u ↦ .fractions (partitionSubroutine_aux_dist (r u))) := req.snd.snd.snd
  have hd : SP E (fun u ↦ .rats (r u).T.dist) :=
    d.fractionValues.congr fun u ↦ by rw [partitionSubroutine_aux_distEq]
  have h : SP E (fun u ↦ (r u).T.input (r u).g) := arg.snd
  have H : SP E (fun u ↦ (r u).P.input (r u).g) := h.fst.fst
  have k := H.snd.snd.snd.len
  have m := arg.fst.fst
  have t := H.snd.snd.fst.fst.len.add k
  have s : SP E (fun u ↦ .idx (partitionSubroutine_aux_span (r u).P (r u).m)) :=
    m.add (k.sumIdx fun _ p hj ↦ (((H.snd.snd.snd.pull p).get (i := fun i ↦ i.2) hj).snd.fst.len))
  have op : SP E (fun u ↦ .list codeC (partitionSubroutine_aux_options (r u).P (r u).m)) :=
    (partitionSubroutine_aux_rangeRun t).product (partitionSubroutine_aux_rangeRun s)
  have choices := coverByPairsOfBalls_aux_listsRun op (partitionSubroutine_aux_numbers arg hm hz).2.2 ht
  refine (hl.product choices).listMap
    (B := fun u ↦ Branch (r u).G (r u).n (r u).e (r u).k)
    (f := fun u a ↦ buildC (r u).T a.1 (partitionSubroutine_aux_trim (r u).T a.2))
    (d := fun u B ↦ B.input (r u).g) ?_
  intro D p pair
  refine partitionSubroutine_aux_buildRun (E := D) (r := fun i ↦ r i.1)
    (h.pull p) (arcs.pull p) (hd.pull p) (hs.pull p) pair.fst ?_
    (partitionSubroutine_aux_trimRun (E := D) (r := r ∘ Sigma.fst) pair.snd (h.pull p))
  intro i
  exact (hc i.1).1 _ (List.mem_product.mp (List.get_mem ..)).1

end

section
attribute [local instance] partitionSubroutine_aux_Input.add partitionSubroutine_aux_Input.fin
local notation "TaskC" => partitionSubroutine_aux_Input
local notation "srcC" => partitionSubroutine_aux_src
local notation "eraseG" => partitionSubroutine_aux_forget

open Certificates
local notation "reqC" => partitionSubroutine_aux_request

private def partitionSubroutine_aux_previous (u : TaskC) : testingCostEstimate_aux_Input :=
  ⟨u.G,u.g,u.n,u.e,u.k,u.T.f,u.m,u.κ,u.P,u.T.zHat,u.T.reserved,u.T.H,u.T.D,u.T.test⟩

private def partitionSubroutine_aux_base (u : TaskC) :=
  testingCostEstimate_aux_dim (partitionSubroutine_aux_previous u) + 2^(Z u.m + 1)

local notation "baseC" => partitionSubroutine_aux_base
local notation "preC" => partitionSubroutine_aux_previous

private theorem partitionSubroutine_aux_widen {Ω : Type*} {N M x : Ω → ℕ}
    (h : Time M x) (le : ∀ u, M u ≤ N u) : Time N x := by
  obtain ⟨d,hd⟩ := h
  exact ⟨d,fun u B h ↦ (hd u B h).trans (Nat.pow_le_pow_left
    (Nat.add_le_add_right (Nat.add_le_add_right (le u) B) 2) _)⟩

private theorem partitionSubroutine_aux_time :
    Time baseC (fun u ↦ u.n + u.T.f) ∧ Time baseC (fun u ↦ 2^u.m) ∧
    Time baseC (fun u ↦ 2^(Z u.m+1)) ∧ Time baseC (fun u ↦ (srcC u).words) ∧
    Time baseC (fun u ↦ (partitionSubroutine_aux_options u.P u.m).length+1) := by
  have old (u) : testingCostEstimate_aux_dim (preC u) ≤ baseC u := Nat.le_add_right ..
  have prev := partitionSubroutine_aux_widen (testingCostEstimate_aux_words.pull preC) old
  have hf := partitionSubroutine_aux_widen (testingCostEstimate_aux_edges.pull preC) old
  have hd : Time baseC (fun u ↦ u.P.dimensions) := Small.base.mono fun u ↦ by
    exact le_trans (Nat.le_add_right u.P.dimensions u.m)
      ((Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans (old u)))
  have hm : Time baseC (fun u ↦ u.m) := Small.base.mono fun u ↦ by
    exact le_trans (Nat.le_add_left u.m u.P.dimensions)
      ((Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans (old u)))
  have hg : Time baseC (fun u ↦ Fintype.card u.G) :=
    hm.mono fun u ↦ (testingCostEstimate_aux_order (preC u)).2
  have hn : Time baseC (fun u ↦ u.n) := hd.mono fun _ ↦ by unfold TableGraph.dimensions; omega
  have he : Time baseC (fun u ↦ u.e) := hd.mono fun _ ↦ by unfold TableGraph.dimensions; omega
  have hk : Time baseC (fun u ↦ u.k) := hd.mono fun u ↦ (testingCostEstimate_aux_count _).1
  have t : Time baseC (fun u ↦ ∑ j, (u.P.table j).size) :=
    Small.sum (((hd.mul hg).pull Sigma.fst).mono fun i ↦
      (testingCostEstimate_aux_count i.1.P).2 i.2) hk
  refine ⟨hn.add hf,Small.base.mono (fun u ↦ le_trans (Nat.le_add_left ..) (old u)),
    Small.base.mono (fun _ ↦ Nat.le_add_left ..),?_,?_⟩
  · have hs : Time baseC (fun u ↦ (subgroupInput u.g u.T.L).words) :=
      WordCost.vec hg (.const 1)
    have hy : Time baseC (fun u ↦ (Value.fractions u.T.y).words) :=
      WordCost.fractions hn
    refine ((prev.add (hs.add hy)).add (.const 2)).mono fun u ↦ ?_
    simp only [partitionSubroutine_aux_src,Survivor.input,testingCostEstimate_aux_src,
      packingInput,partitionSubroutine_aux_previous,Value.words]
    apply le_of_eq
    change u.m + 1 + (u.κ + 1) + 1 + ((estimateInput u.g u.P u.T.zHat u.T.reserved
      u.T.H u.T.D).words + ((subgroupInput u.g u.T.L).words + (Value.fractions u.T.y).words
        + 1) + 1) + 1 = (u.m + 1 + (u.κ + 1) + 1 + (estimateInput u.g u.P u.T.zHat
        u.T.reserved u.T.H u.T.D).words + 1) +
        ((subgroupInput u.g u.T.L).words + (Value.fractions u.T.y).words) + 2
    ring
  · exact (((he.add hk).mul (hm.add t)).add (.const 1)).mono fun u ↦ by
      simp [partitionSubroutine_aux_options,partitionSubroutine_aux_span,List.length_product]

private theorem partitionSubroutine_aux_first :
    Act (make baseC srcC partitionSubroutine_aux_time.2.2.2.1) reqC := by
  let E := make baseC srcC partitionSubroutine_aux_time.2.2.2.1
  have arg : Act E srcC := Act.arg E rfl
  have z : Act E (fun u ↦ .fractions u.T.zHat) := arg.snd.fst.snd.fst
  exact Act.begin (E := E) (fun _ ↦ rfl) arg z (fun _ ↦ Nat.one_pos)
    (partitionSubroutine_aux_prepare (r := id) (Run.arg E) partitionSubroutine_aux_time.2.1
      partitionSubroutine_aux_time.2.2.1).1

private theorem partitionSubroutine_aux_call :
    ∃ (q : ICode) (d b : ℕ × ℕ → ℕ), Computable d ∧ Computable b ∧
    ∀ u : TaskC, ∃ (s : Cost) (ls : List (List (BallPair u.n))),
      IExec q (reqC u) s (.ofList (.ofList ballCode) ls) ∧
      s.time ≤ (u.n + u.T.f + 2)^d (u.m,u.κ) ∧
      s.bits ≤ (u.n + u.T.f + (reqC u).width + 2)^b (u.m,u.κ) ∧
      partitionSubroutine_aux_lists u.T ls := by
  obtain ⟨_,_,_,q,d,b,hd,hb,h⟩ := coverByPairsOfBalls
  have eff (f : ℕ → ℚ → ℕ) (hf : EffectiveBound f) :
      Computable (fun p : ℕ × ℕ ↦ f p.1 (Θ p.1 p.2)) := by
    have t := hf.comp (Computable.fst.pair
      (partitionSubroutine_aux_computable.1.pair (Computable.const 0)))
    simpa only [Function.comp_def,partitionSubroutine_aux_thetaEq,
      Nat.cast_zero,zero_add,div_one] using t
  refine ⟨q,_,_,eff d hd,eff b hb,fun u ↦ ?_⟩
  obtain ⟨_,⟨h₂,hm,_⟩,_⟩ := u.T.test.1
  have hn : 0 ≤ (partitionSubroutine_aux_dist u).val := by
    rw [partitionSubroutine_aux_distEq]
    exact partitionSubroutine_aux_positive u.T
  obtain ⟨s,_,hr,_,ht,hw,ls,rfl,hc,hp⟩ :=
    h u.m (Θ u.m u.κ) (by omega) (by unfold Θ; positivity) (eraseG u.T.D.D)
      _ (partitionSubroutine_aux_bound u) hn
      (by simp [partitionSubroutine_aux_bound,Fractions.val,partitionSubroutine_aux_thetaEq])
  rw [partitionSubroutine_aux_distEq] at hc hp
  simp only [CandidateList,CandidateRadius,partitionSubroutine_aux_near] at hc
  rw [one_mul] at ht hw
  exact ⟨s,ls,hr,ht,hw,hc,hp⟩

end

section
attribute [local instance] partitionSubroutine_aux_Input.add partitionSubroutine_aux_Input.fin
local notation "TaskC" => partitionSubroutine_aux_Input
local notation "srcC" => partitionSubroutine_aux_src

open Certificates
local notation "reqC" => partitionSubroutine_aux_request

local notation "baseC" => partitionSubroutine_aux_base

private def partitionSubroutine_aux_index (u : TaskC) := (u.m,u.κ)

local notation "keyC" => partitionSubroutine_aux_index

private def partitionSubroutine_aux_dim (d : ℕ × ℕ → ℕ) (u : TaskC) :=
  (baseC u + 2)^(d (keyC u)+1)

private def partitionSubroutine_aux_bits (d : ℕ × ℕ → ℕ) (u : TaskC) :=
  (baseC u + (srcC u).width + 2)^(d (keyC u)+1)

local notation "dimC" => partitionSubroutine_aux_dim
local notation "bitsC" => partitionSubroutine_aux_bits

private theorem partitionSubroutine_aux_big (d : ℕ × ℕ → ℕ) (u : TaskC) :
    baseC u + 2 ≤ dimC d u := Nat.le_self_pow (Nat.succ_ne_zero _) _

private theorem partitionSubroutine_aux_wide (d : ℕ × ℕ → ℕ) (u : TaskC) :
    baseC u + (srcC u).width + 2 ≤ bitsC d u := Nat.le_self_pow (Nat.succ_ne_zero _) _

private theorem partitionSubroutine_aux_grow {x : TaskC → ℕ} (d : ℕ × ℕ → ℕ)
    (h : Time baseC x) : Time (dimC d) x :=
  partitionSubroutine_aux_widen h fun u ↦ (Nat.le_add_right _ _).trans
    (partitionSubroutine_aux_big d u)

private def partitionSubroutine_aux_env (d : ℕ × ℕ → ℕ) : Env TaskC :=
  ⟨fun _ ↦ silent,dimC d,srcC,fun u B ↦ bitsC d u ≤ B,
    partitionSubroutine_aux_grow d partitionSubroutine_aux_time.2.2.2.1,
    Small.budget fun u _ h ↦ by have := partitionSubroutine_aux_wide d u; omega⟩

local notation "envC" => partitionSubroutine_aux_env

private def partitionSubroutine_aux_answer (u : TaskC) (out : Value) :=
  ∃ branches : List (Branch u.G u.n u.e u.k), out = .ofList (fun B ↦ B.input u.g) branches ∧
    (∀ B ∈ branches, CellBranch u.T B) ∧
    ∀ X, Chosen u.P X → u.P.cost X ≤ u.T.zHat.val 0 → u.T.zHat.val 0 ≤ 2*u.P.cost X →
      ∃ B ∈ branches, Preserved u.T B X

local notation "answerC" => partitionSubroutine_aux_answer

private theorem partitionSubroutine_aux_after {d : ℕ × ℕ → ℕ}
    {ls : ∀ u : TaskC, List (List (BallPair u.n))}
    (act : Act (envC d) (fun u ↦ .ofList (.ofList ballCode) (ls u)))
    (hc : ∀ u, partitionSubroutine_aux_lists u.T (ls u))
    (ht : Time (dimC d) fun u ↦ ((partitionSubroutine_aux_options u.P u.m).length+1)^
      boundaryBudget u.m u.κ) :
    ∃ y, Act (envC d) y ∧ ∀ u, answerC u (y u) := by
  let y := fun u : TaskC ↦ Value.ofList (fun B ↦ B.input u.g)
    (partitionSubroutine_aux_all u.T (ls u))
  refine ⟨y,?_,fun u ↦ ⟨_,rfl,partitionSubroutine_aux_sound u.T (hc u),
    fun X hx hu _ ↦ partitionSubroutine_aux_complete u.T (hc u) X hx hu⟩⟩
  have h : Act (envC d) srcC := Act.arg _ rfl
  obtain ⟨a,run⟩ := h.pair act
  let src := fun u ↦ Value.pair (srcC u) (.ofList (.ofList ballCode) (ls u))
  let E : Env TaskC := ⟨fun _ ↦ silent,dimC d,src,(envC d).pre,run.out.1,run.out.2⟩
  have arg : Act E src := Act.arg E rfl
  have z : Act E (fun u ↦ .fractions u.T.zHat) := arg.fst.snd.fst.snd.fst
  have post : Act E y := Act.begin (E := E) (fun _ ↦ rfl) arg z (fun _ ↦ Nat.one_pos)
    (partitionSubroutine_aux_post (E := E) (r := id) (ls := ls) (Run.arg E).fst
      (partitionSubroutine_aux_grow d partitionSubroutine_aux_time.2.1)
      (partitionSubroutine_aux_grow d partitionSubroutine_aux_time.2.2.1) ht (Run.arg E).snd hc)
  obtain ⟨p,r⟩ := post
  exact ⟨_,run.comp r⟩

private theorem partitionSubroutine_aux_compute :
    ∃ (D : ℕ × ℕ → ℕ), Computable D ∧ ∃ y, Act (envC D) y ∧ ∀ u, answerC u (y u) := by
  obtain ⟨q,d,b,hd,hb,call⟩ := partitionSubroutine_aux_call
  choose c ls hq ht hw hc using call
  obtain ⟨p,s,hp,time,bits⟩ := partitionSubroutine_aux_first
  have hn := partitionSubroutine_aux_time.1
  have prep : Seed.Integral.Runs baseC (fun u B ↦ (srcC u).width ≤ B) srcC p reqC :=
    ⟨s,hp,time,bits⟩
  obtain ⟨a,ha⟩ := Time.bound (hn.add (.const 2))
  obtain ⟨r,hr⟩ := (hn.of_time.add prep.out.2).add (.const 2)
  obtain ⟨w,hg⟩ := Time.bound partitionSubroutine_aux_time.2.2.2.2
  let D := fun z : ℕ × ℕ ↦ a*d z + r*b z + w*boundaryBudget z.1 z.2
  have dc : Computable D := by
    have m := Primrec.nat_mul.to_comp
    have h := Primrec.nat_add.to_comp
    exact h.comp (h.comp (m.comp (.const a) hd) (m.comp (.const r) hb))
      (m.comp (.const w) partitionSubroutine_aux_computable.2.2)
  refine ⟨D,dc,partitionSubroutine_aux_after (ls := ls) ?_ hc ?_⟩
  · have pp : Seed.Integral.Runs (envC D).N (envC D).pre srcC p reqC := by
      obtain ⟨e,he⟩ := bits
      refine ⟨s,hp,partitionSubroutine_aux_grow D time,e,fun u B h ↦ ?_⟩
      have hh := partitionSubroutine_aux_wide D u
      have hB : bitsC D u ≤ B := h
      exact (he u B (show (srcC u).width ≤ B by omega)).trans
        (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.add_le_add_right
          ((Nat.le_add_right _ _).trans (partitionSubroutine_aux_big D u)) B) 2) _)
    have run : Seed.Integral.Runs (envC D).N (envC D).pre reqC q
        (fun u ↦ .ofList (.ofList ballCode) (ls u)) := by
      refine ⟨c,hq,Small.base.mono (fun u ↦ ?_), Small.budget (fun u B h ↦ ?_)⟩
      · refine (ht u).trans ((Nat.pow_le_pow_left (ha u) _).trans ?_)
        rw [← pow_mul]
        exact Nat.pow_le_pow_right (by omega : 0 < baseC u + 2)
          (show a*d (u.m,u.κ) ≤ D (keyC u)+1 by dsimp only [D,partitionSubroutine_aux_index]; omega)
      · have hf : u.n + u.T.f + (reqC u).width + 2 ≤ (baseC u + (srcC u).width + 2)^r :=
          hr u (srcC u).width le_rfl
        refine le_trans ((hw u).trans (Nat.pow_le_pow_left hf _)) (le_trans ?_ h)
        rw [← pow_mul]
        exact Nat.pow_le_pow_right (by omega : 0 < baseC u + (srcC u).width + 2)
          (show r*b (u.m,u.κ) ≤ D (keyC u)+1 by dsimp only [D,partitionSubroutine_aux_index]; omega)
    exact ⟨_,pp.comp run⟩
  · refine Small.base.mono fun u ↦ (Nat.pow_le_pow_left (hg u) _).trans ?_
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by omega : 0 < baseC u + 2)
      (show w*boundaryBudget u.m u.κ ≤ D (keyC u)+1 by dsimp only [D,partitionSubroutine_aux_index]; omega)

end

section
attribute [local instance] partitionSubroutine_aux_Input.add partitionSubroutine_aux_Input.fin
local notation "TaskC" => partitionSubroutine_aux_Input
local notation "srcC" => partitionSubroutine_aux_src

open Certificates

local notation "baseC" => partitionSubroutine_aux_base
local notation "keyC" => partitionSubroutine_aux_index
local notation "dimC" => partitionSubroutine_aux_dim
local notation "bitsC" => partitionSubroutine_aux_bits
local notation "answerC" => partitionSubroutine_aux_answer

private def partitionSubroutine_aux_degree (D : ℕ × ℕ → ℕ) (z : ℕ × ℕ) :=
  (z.1 + z.2 + 3 + 2^(Z z.1+1) + 1) * (D z+1) + 2

private theorem partitionSubroutine_aux_absorb (D : ℕ × ℕ → ℕ) (u : TaskC) (w : ℕ) :
    dimC D u + (baseC u + w + 2)^(D (keyC u)+1) + 2 ≤
    (u.P.dimensions + w + 2)^partitionSubroutine_aux_degree D (keyC u) := by
  let x := u.P.dimensions + w + 2
  let y := 2^(Z u.m+1)
  let t := u.m+u.κ+3+y
  have hx : 2 ≤ x := by unfold x; omega
  have h := (testingCostEstimate_aux_base u.P.dimensions w u.m u.κ).trans
    (Nat.pow_le_pow_right (by omega : 0 < x) (Nat.le_add_right _ y))
  have hy : y ≤ x^t := (Nat.lt_two_pow_self (n := y)).le.trans
    ((Nat.pow_le_pow_left hx _).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_left ..)))
  have h₁ : baseC u + w + 2 ≤ x^(t+1) := by
    rw [pow_succ]
    apply le_trans _ (Nat.mul_le_mul_left _ hx)
    change u.P.dimensions + u.m + u.κ + 2^u.m + y + w + 2 ≤ x^t*2
    change _ ≤ x^t at h
    omega
  let j := D (keyC u)+1
  have h₂ := Nat.pow_le_pow_left h₁ j
  have h₃ : dimC D u ≤ (baseC u + w + 2)^j :=
    Nat.pow_le_pow_left (by omega : baseC u+2 ≤ _) j
  have h₄ : 1 ≤ (x^(t+1))^j := Nat.one_le_pow _ _ (Nat.one_le_pow _ _ (by omega))
  change _ ≤ x^((t+1)*j+2)
  conv_rhs => rw [pow_add,pow_mul]
  apply le_trans _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hx 2))
  change dimC D u + (baseC u + w + 2)^j + 2 ≤ _
  omega

private theorem partitionSubroutine_aux_program :
    ∃ (q : ICode) (time bits : ℕ × ℕ → ℕ), Computable time ∧ Computable bits ∧
      ∀ u : TaskC, Runs q (time (keyC u)) (bits (keyC u)) u.P.dimensions (srcC u) (answerC u) := by
  obtain ⟨D,hd,y,⟨q,c,hc,ht,e,hb⟩,ho⟩ := partitionSubroutine_aux_compute
  obtain ⟨d,hd'⟩ := ht.bound
  have a := Primrec.nat_add.to_comp
  have m := Primrec.nat_mul.to_comp
  have comp : Computable (partitionSubroutine_aux_degree D) :=
    a.comp (m.comp (a.comp (a.comp (a.comp (a.comp .fst .snd) (.const 3))
      partitionSubroutine_aux_computable.2.1) (.const 1)) (a.comp hd (.const 1))) (.const 2)
  refine ⟨q,_,_,m.comp comp (.const d),m.comp comp (.const e),
    fun u ↦ ⟨c u,y u,hc u,(Seed.Integral.noCalls (hc u)).1,?_,?_,ho u⟩⟩
  · rw [one_mul,pow_mul]
    apply (hd' u).trans
    apply Nat.pow_le_pow_left
    have h := partitionSubroutine_aux_absorb D u 0
    simp only [Nat.add_zero] at h
    exact (Nat.add_le_add_right (Nat.le_add_right _ _) 2).trans h
  · rw [one_mul,pow_mul]
    exact (hb u (bitsC D u) le_rfl).trans
      (Nat.pow_le_pow_left (partitionSubroutine_aux_absorb D u _) _)

end

/-- Claim 9.C (Partition subroutine). For a surviving estimate in the proof of Theorem 9.1
enumerate branches with independent local balances. Each branch obeys (9.3), uses at most
Ξ₄ pairs and meets the construction rules of Section 9.4 required by Claim 9.D.
If z ≤ ẑ ≤ 2z, one branch preserves X,
with zero counts and entries (0,0) in uncovered cells and remaining table costs at most τ.
For each covering pair with return distance above 5δ, X has no local improvement on S(u,v). -/
theorem partitionSubroutine :
    ∃ (q : ICode) (time bits : ℕ × ℕ → ℕ), Computable time ∧ Computable bits ∧
    ∀ m κ : ℕ,
      let d := time (m,κ)
      let b := bits (m,κ)
      ∀ (G : Type) [AddCommGroup G] [Fintype G]
      (g : Fin (Fintype.card G) ≃ G) {n e k : ℕ} (P : TableGraph G n e k) (T : Survivor P m κ),
      Runs q d b P.dimensions (packingInput m κ (T.input g)) fun out ↦
        ∃ branches : List (Branch G n e k), out = .ofList (fun B ↦ B.input g) branches ∧
          (∀ B ∈ branches, CellBranch T B) ∧
          ∀ X, Chosen P X → P.cost X ≤ T.zHat.val 0 → T.zHat.val 0 ≤ 2*P.cost X →
            ∃ B ∈ branches, Preserved T B X := by
  obtain ⟨q,t,b,ht,hb,h⟩ := partitionSubroutine_aux_program
  refine ⟨q,t,b,ht,hb,?_⟩
  intro m κ d w G _ _ g n e k P T
  exact h ⟨G,g,n,e,k,m,κ,P,T⟩

/-! ### Reduction to a residual problem

Use the ordinary solver with free intervals. Giving each table its own terminal
vertices makes its trace recoverable from the arc counts. -/

section
open Certificates

private structure residualProblem_aux_input where
  G : Type
  [add : AddCommGroup G]
  [fin : Fintype G]
  n : ℕ
  e : ℕ
  k : ℕ
  g : Fin (Fintype.card G) ≃ G
  P : TableGraph G n e k
  b : Vec ℤ n

local notation "FlowData" => residualProblem_aux_input

attribute [local instance] residualProblem_aux_input.add residualProblem_aux_input.fin

private def residualProblem_aux_src (i : FlowData) :=
  Value.pair (i.P.input i.g) (.integerVector i.b)

private def residualProblem_aux_free : Bounds (Fin 3) := ⟨fun _ ↦ none,fun _ ↦ none⟩

local notation "freeTrace" => residualProblem_aux_free
local notation "sourceOf" => residualProblem_aux_src

private def residualProblem_aux_dim (u : FlowData) := u.P.dimensions + Fintype.card u.G

local notation "dimA" => residualProblem_aux_dim

private theorem residualProblem_aux_words : Time dimA (fun u ↦ (sourceOf u).words) := by
  have t : Time dimA (fun u ↦ u.P.dimensions) := Small.base.mono fun _ ↦ Nat.le_add_right ..
  have hn : Time dimA (fun u ↦ u.n) := t.mono fun u ↦ by unfold TableGraph.dimensions; omega
  have he : Time dimA (fun u ↦ u.e) := t.mono fun u ↦ by unfold TableGraph.dimensions; omega
  have hk : Time dimA (fun u ↦ u.k) := t.mono fun u ↦ (testingCostEstimate_aux_count u.P).1
  have hg : Time dimA (fun u ↦ Fintype.card u.G) := Small.base.mono fun _ ↦ Nat.le_add_left ..
  have hs : Time (fun j : Steps (fun u : FlowData ↦ u.k) ↦ dimA j.1)
      (fun j ↦ (j.1.P.table j.2).size) :=
    ((t.mul hg).pull Sigma.fst).mono fun j ↦ (testingCostEstimate_aux_count j.1.P).2 j.2
  have ht : Time dimA (fun u ↦ (Value.fixedTable u.g).words) := by
    unfold Value.fixedTable Value.groupIndex
    refine WordCost.vec hg (WordCost.vec (hg.pull Sigma.fst) ?_)
    exact WordCost.index ((hg.pull Sigma.fst).pull Sigma.fst)
  have hp : Time dimA (fun u ↦ (u.P.input u.g).words) := by
    unfold TableGraph.input TableGraph.tableInput menu Value.labels Value.endpoints
      Value.groupIndex Value.integerVector Value.rats
    refine WordCost.pair (hn.add (.const 1))
      (WordCost.pair (WordCost.pair ht
        (WordCost.pair (WordCost.vec he ?_)
          (WordCost.index hg))) (WordCost.pair
        (WordCost.pair (WordCost.vec he
          (WordCost.pair ?_ ?_)) (WordCost.pair
          (WordCost.pair (WordCost.vec he (.const 1))
            (WordCost.vec he (.const 1))) (WordCost.fractions he)))
        (WordCost.vec hk (WordCost.pair
          (WordCost.vec (.const 3) ?_) (WordCost.pair
            (WordCost.vec hs (WordCost.pair
              (WordCost.vec (.const 3) (.const 1)) ?_))
            (WordCost.fractions hs))))))
    · exact WordCost.index (hg.pull Sigma.fst)
    · exact WordCost.index (hn.pull Sigma.fst)
    · exact WordCost.index (hn.pull Sigma.fst)
    · exact WordCost.index ((hn.pull Sigma.fst).pull Sigma.fst)
    · exact WordCost.index ((hg.pull Sigma.fst).pull Sigma.fst)
  exact WordCost.pair hp (WordCost.vec hn (.const 1))

private theorem residualProblem_aux_prepare :
    ∃ (prep : ICode) (c d : ℕ), ∀ i : FlowData,
      Runs prep c d (dimA i) (sourceOf i)
        (fun y ↦ y = flowInput i.g i.P (fun _ ↦ freeTrace) i.b) := by
  let E := make dimA sourceOf residualProblem_aux_words
  have h : Act E (fun i ↦ .pair (i.P.input i.g) (.integerVector i.b)) := Act.arg E rfl
  obtain ⟨_,tab⟩ := h.fst.snd.fst.fst
  obtain ⟨_,same⟩ := h
  have pad := same.pair (tab.pair same)
  have init := pad.comp (Seed.Integral.start (fun i ↦ Fintype.card_pos (α := i.G)) pad.out)
  have seed := (init.comp init.out.first).pair same
  have useSeed {z : FlowData → Value} (hz : Seed.SP E z) : Act E z := by
    obtain ⟨_,he⟩ := Seed.Integral.discrete (fun _ ↦ rfl) hz
    exact ⟨_,seed.comp he⟩
  have arg : Seed.SP E (fun i ↦ .pair (i.P.input i.g) (.integerVector i.b)) := Seed.Run.arg E
  have prep : Act E (fun i ↦ flowInput i.g i.P (fun _ ↦ freeTrace) i.b) := by
    apply useSeed
    refine arg.fst.both (Seed.Run.both (P := fun _ _ ↦ True) ?_ arg.snd)
    have rows := arg.fst.snd.snd.snd
    refine rows.len.vec fun D l hj ↦ ?_
    have prices := ((rows.pull l).get (i := fun u ↦ u.2) hj).snd.snd
    have num := prices.fst.get
      (i := fun u ↦ ⟨0,(u.1.P.table u.2).nonempty⟩) (Seed.Run.zero D)
    have zero : Seed.SP D (fun _ ↦ .rat 0) := (num.subQ num).congr fun _ ↦ by simp
    have endpoint : Seed.SP D (fun _ ↦ .endpoint none) :=
      ((Seed.Run.no D).both zero).congr fun _ ↦ by simp [Value.endpoint]
    have ends : Seed.SP D (fun _ ↦ .ends (n := 3) (fun _ ↦ none)) :=
      (Seed.Run.const D 3).vec fun _ l' _ ↦ endpoint.pull l'
    exact ends.both ends
  exact prep.finish (accept := fun (i : FlowData) y ↦
    y = flowInput i.g i.P (fun _ ↦ freeTrace) i.b) (fun _ ↦ rfl)

end

section
local notation "freeTrace" => residualProblem_aux_free

private theorem residualProblem_aux_size (s w m d : ℕ) :
    (s + m + w + 2)^d ≤ (s + w + 2)^((m+3)*d) := by
  rw [pow_mul]
  exact Nat.pow_le_pow_left
    ((show s+m+w+2 ≤ s+m+0+2^m+w+2 by have := Nat.zero_le (2 ^ m); omega).trans
      (testingCostEstimate_aux_base s w m 0)) _

private theorem residualProblem_aux_costJoin {s a b t v x y C : ℕ} (hs : 2 ≤ s)
    (ht : t ≤ s^a) (hv : v ≤ C * (s+x)^b) (hx : x ≤ t) (hy : y ≤ t+v+1) :
    y ≤ (C+2)*s^((a+2)*(b+1)) := by
  have h₁ : s ≤ s^(a+1) := Nat.le_self_pow (Nat.succ_ne_zero _) _
  have h₂ : s^a ≤ s^(a+1) := Nat.pow_le_pow_right (by omega) (by omega)
  have h₃ : s+x ≤ s^(a+2) := by
    rw [pow_succ]
    exact le_trans (by omega) (Nat.mul_le_mul_left _ hs)
  let w := s^(a+2)
  have hw : 1 ≤ w := Nat.one_le_pow _ _ (by omega)
  have h₄ : t ≤ w := ht.trans (Nat.pow_le_pow_right (by omega) (by omega))
  have h₅ : t+1 ≤ 2*w^(b+1) := by
    have h₆ : w ≤ w^(b+1) := Nat.le_self_pow (Nat.succ_ne_zero _) _
    omega
  have h₆ := hv.trans (Nat.mul_le_mul_left C ((Nat.pow_le_pow_left h₃ b).trans
    (Nat.pow_le_pow_right hw (Nat.le_succ b))))
  rw [pow_mul,add_mul]
  change y ≤ C*w^(b+1) + 2*w^(b+1)
  change v ≤ C*w^(b+1) at h₆
  omega

private theorem residualProblem_aux_ordinary :
    ∃ (q : ICode) (time bits : ℕ → ℕ), Computable time ∧ Computable bits ∧
      ∀ (G : Type) [AddCommGroup G] [Fintype G], ∃ C : ℕ,
        ∀ {n e k : ℕ} (g : Fin (Fintype.card G) ≃ G)
          (P : TableGraph G n e k) (b : Vec ℤ n), P.Valid →
          Runs q (time (Fintype.card G)) (bits (Fintype.card G)) P.dimensions
            (.pair (P.input g) (.integerVector b))
            (OrdinaryReply g P (.inl b) ⟨fun _ ↦ none,fun _ ↦ none⟩ (fun _ ↦ freeTrace)) C := by
  obtain ⟨p,a,v,hp⟩ := residualProblem_aux_prepare
  obtain ⟨q,_,d,f,hd,hf,hq⟩ := optimizationWithoutLabel
  have add := Primrec.nat_add.to_comp
  have mul := Primrec.nat_mul.to_comp
  have eff (a : ℕ) {b : ℕ → ℕ} (h : Computable b) :
      Computable (fun m ↦ ((m+3)*a+2)*(b m+1)) :=
    mul.comp (add.comp (mul.comp (add.comp .id (.const 3)) (.const a)) (.const 2))
      (add.comp h (.const 1))
  refine ⟨p.comp q,_,_,eff a hd,eff v hf,?_⟩
  intro G _ _
  obtain ⟨C,call⟩ := hq G
  refine ⟨C+2,?_⟩
  intro n e k g P b valid
  let src := Value.pair (P.input g) (.integerVector b)
  let input := flowInput g P (fun _ ↦ freeTrace) b
  obtain ⟨s,_,prep,_,ht,hw,rfl⟩ := hp ⟨G,n,e,k,g,P,b⟩
  obtain ⟨t,y,run,_,tt,tw,ok⟩ := (call g P (fun _ ↦ freeTrace) valid).1 b
  rw [one_mul] at ht hw
  have exec := prep.comp run
  refine ⟨_,_,exec,(Seed.Integral.noCalls exec).1,?_,?_,ok⟩
  · exact residualProblem_aux_costJoin (x := 0) (s := P.dimensions+2) (by omega)
      (ht.trans (residualProblem_aux_size P.dimensions 0 _ _)) tt (Nat.zero_le _) le_rfl
  · have hy : input.width ≤ s.bits := (Seed.Euclidean.integer_sized prep).2.2.2.2
    let N := P.dimensions + src.width + 2
    have le : t.bits ≤ C*(N + input.width)^f (Fintype.card G) :=
      tw.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by unfold N input; omega) _))
    exact residualProblem_aux_costJoin (s := N) (by unfold N; omega)
      (hw.trans (residualProblem_aux_size _ _ _ _)) le hy (by simp [Cost.join]; omega)

end

section
open Graphic Finset
omit [Fintype G]

omit [AddCommGroup G] in
private theorem residualProblem_aux_nonempty (C : Table G) :
    (univ : Finset (Fin C.size)).Nonempty := ⟨⟨0,C.nonempty⟩,mem_univ _⟩

private def residualProblem_aux_low (C : Table G) (i : Fin 3) :=
  univ.inf' (residualProblem_aux_nonempty C) fun a ↦ (C.row a).q i

private def residualProblem_aux_high (C : Table G) (i : Fin 3) :=
  univ.sup' (residualProblem_aux_nonempty C) fun a ↦ (C.row a).q i

omit [AddCommGroup G] in
private theorem residualProblem_aux_box {C : Table G} {q : Triple} {h : G} {c : ℚ}
    (ho : C.offers q h c) : residualProblem_aux_low C ≤ q ∧ q ≤ residualProblem_aux_high C := by
  obtain ⟨a,ha⟩ := ho
  constructor
  · intro i
    simpa only [ha,residualProblem_aux_low] using inf'_le (s := univ) (fun a ↦ (C.row a).q i) (mem_univ a)
  · intro i
    simpa only [ha,residualProblem_aux_high] using le_sup' (s := univ) (fun a ↦ (C.row a).q i) (mem_univ a)

private def residualProblem_aux_extend (X : TableAssignment G e k) : TableAssignment G (e+k*3) k :=
  ⟨Grid.join X.x X.q,X.q,X.h,X.c⟩

private def residualProblem_aux_project (Y : TableAssignment G (e+k*3) k) : TableAssignment G e k :=
  ⟨Grid.front Y.x,Y.q,Y.h,Y.c⟩

local notation "extendA" => residualProblem_aux_extend
local notation "projectA" => residualProblem_aux_project

variable (P : TableGraph G n e k)

private def residualProblem_aux_private : TableGraph G (n+k*3) (e+k*3) k where
  D := ⟨⟨Grid.join (fun i ↦ (P.D.tail i).castAdd _)
      (fun j i ↦ (P.terminals j i).castAdd _),
    Grid.join (fun i ↦ (P.D.head i).castAdd _) (fun j i ↦ (Grid.pack j i).natAdd n)⟩,
    Grid.join P.D.gain 0⟩
  price := ⟨Grid.join P.price.num 0,Grid.join P.price.den (fun _ _ ↦ 1),
    (Grid.forall_join _).mpr ⟨fun i ↦ by simpa using P.price.pos i,fun _ _ ↦ by simp⟩⟩
  lo := Grid.join P.lo (fun j ↦ residualProblem_aux_low (P.table j))
  hi := Grid.join P.hi (fun j ↦ residualProblem_aux_high (P.table j))
  terminals j i := (Grid.pack j i).natAdd n
  table := P.table
  prices := P.prices
  displayed := P.displayed
  target := P.target

local notation "privA" => residualProblem_aux_private

private theorem residualProblem_aux_ne (v : Fin n) (a : Fin (k*3)) :
    v.castAdd _ ≠ a.natAdd n := by
  simp only [Ne,Fin.ext_iff,Fin.val_castAdd,Fin.val_natAdd]
  omega

private theorem residualProblem_aux_distinct :
    Function.Injective (fun ji : Fin k × Fin 3 ↦ (privA P).terminals ji.1 ji.2) := by
  rintro ⟨j,i⟩ ⟨a,b⟩ h
  simpa [residualProblem_aux_private,Grid.pack] using h

private theorem residualProblem_aux_valid (h : P.Valid) : (privA P).Valid := by
  refine ⟨(Grid.forall_join _).mpr ⟨?_,?_⟩,h.2⟩
  · intro i
    simpa [residualProblem_aux_private] using h.1 i
  · intro j i
    simp only [residualProblem_aux_private,Grid.join_right,Grid.flat_pack]
    exact residualProblem_aux_ne _ _

private theorem residualProblem_aux_balance (x : Vec ℤ e) (y q : Fin k → Triple)
    (b : Vec ℤ n) :
    FlowBalance (privA P) (Fin.append b 0) (Grid.join x y) q ↔ FlowBalance P b x y ∧ q = y := by
  have hn (a : Fin (k*3)) (v : Fin n) : a.natAdd n ≠ v.castAdd _ :=
    (residualProblem_aux_ne v a).symm
  have he (j a : Fin k) (i t : Fin 3) : Grid.pack j i = Grid.pack a t ↔ j = a ∧ i = t := by
    simp [Grid.pack]
  rw [FlowBalance,funext_iff,Grid.forall_join]
  simp only [FlowBalance,ArcEndpoints.outflow,contribution,Pi.add_apply,Pi.sub_apply,
    Finset.sum_apply,funext_iff,residualProblem_aux_private,Grid.sum_join,
    Grid.join_left,Grid.join_right,Grid.flat_pack,Fin.append_left,Fin.append_right]
  constructor
  · rintro ⟨h,g⟩
    constructor
    · intro v
      specialize h v
      simp [hn] at h
      linarith
    intro j i
    specialize g j i
    simp only [residualProblem_aux_ne] at g
    simp [he,ite_and] at g
    linarith
  · rintro ⟨h,g⟩
    constructor
    · intro v
      simp [hn]
      linarith [h v]
    intro j i
    simp only [residualProblem_aux_ne]
    simp [he,ite_and,g]

private theorem residualProblem_aux_price (A : TableAssignment G e k) :
    (privA P).cost (extendA A) = P.cost A ∧ totalLabel (privA P) (extendA A) = totalLabel P A := by
  simp [TableGraph.cost,totalLabel,residualProblem_aux_private,residualProblem_aux_extend,
    Grid.sum_join,Fractions.val,IP.evaluate]

variable {P} {b : Vec ℤ n}

private theorem residualProblem_aux_out {X : TableAssignment G e k}
    (hx : Ordinary P (.inl b) 0 X) :
    Ordinary (privA P) (.inl (Fin.append b 0)) 0 (extendA X) := by
  refine ⟨⟨rfl,(residualProblem_aux_balance _ _ _ _ _).mpr ⟨hx.1.2,rfl⟩⟩,
    (Grid.forall_join _).mpr ⟨?_,?_⟩,(Grid.forall_join _).mpr ⟨?_,?_⟩,hx.2.2.2⟩
  · intro i; simpa [residualProblem_aux_private,residualProblem_aux_extend] using hx.2.1 i
  · intro j i; simpa [residualProblem_aux_private,residualProblem_aux_extend] using
      (residualProblem_aux_box (hx.2.2.2 j)).1 i
  · intro i; simpa [residualProblem_aux_private,residualProblem_aux_extend] using hx.2.2.1 i
  · intro j i; simpa [residualProblem_aux_private,residualProblem_aux_extend] using
      (residualProblem_aux_box (hx.2.2.2 j)).2 i

private theorem residualProblem_aux_in {Y : TableAssignment G (e+k*3) k}
    (hy : Ordinary (privA P) (.inl (Fin.append b 0)) 0 Y) :
    Ordinary P (.inl b) 0 (projectA Y) ∧ extendA (projectA Y) = Y := by
  obtain ⟨hb,hq⟩ := (residualProblem_aux_balance P (Grid.front Y.x) (Grid.back Y.x) Y.q b).mp
    (by simpa only [Grid.join_parts] using hy.1.2)
  refine ⟨⟨⟨rfl,by simpa only [residualProblem_aux_project,hq] using hb⟩,?_,?_,hy.2.2.2⟩,?_⟩
  · intro i
    simpa [residualProblem_aux_project,Grid.front,residualProblem_aux_private]
      using hy.2.1 (i.castAdd _)
  · intro i
    simpa [residualProblem_aux_project,Grid.front,residualProblem_aux_private]
      using hy.2.2.1 (i.castAdd _)
  · have he : Grid.join (Grid.front Y.x) Y.q = Y.x := by rw [hq,Grid.join_parts]
    simp [residualProblem_aux_project,residualProblem_aux_extend,he]

end

section
open Finset
omit [Fintype G] [AddCommGroup G]

private def residualProblem_aux_rate (P : TableGraph G n e k) (π : Vec ℚ n) (i : Fin e) :=
  P.price.val i - (π (P.D.tail i) - π (P.D.head i))

private def residualProblem_aux_tilt (P : TableGraph G n e k) (π : Vec ℚ n) (j : Fin k) :
    Triple →+ ℚ where
  toFun q := ∑ i, π (P.terminals j i) * q i
  map_zero' := by simp
  map_add' x y := by simp [mul_add,sum_add_distrib]

local notation "rateA" => residualProblem_aux_rate
local notation "tiltA" => residualProblem_aux_tilt

private def residualProblem_aux_support (P : TableGraph G n e k)
    (X : TableAssignment G e k) (π : Vec ℚ n) :=
  (∀ i t, P.lo i ≤ t → t ≤ P.hi i →
    rateA P π i * X.x i ≤ rateA P π i * t) ∧
  ∀ j q g c, (P.table j).offers q g c →
    X.c j - tiltA P π j (X.q j) ≤ c - tiltA P π j q

private theorem residualProblem_aux_single {A : Type} [Fintype A] (x y : A → ℝ)
    (i : A) (h : ∑ j, x j ≤ ∑ j, y j) (he : ∀ j, j ≠ i → x j = y j) :
    x i ≤ y i := by
  have h' : ∑ j ∈ univ.erase i, x j = ∑ j ∈ univ.erase i, y j :=
    sum_congr rfl fun j hj ↦ he j (mem_erase.mp hj).1
  rw [← add_sum_erase _ x (mem_univ i),← add_sum_erase _ y (mem_univ i),h'] at h
  exact le_of_add_le_add_right h

private theorem residualProblem_aux_tiltEq (P : TableGraph G n e k)
    (b : Vec ℤ n) (π : Vec ℚ n) (v : Fin k → Vec ℝ 3) (z : RelaxationPoint n e k) :
    tilted P (.inl b) (ratVec ℝ π,v) z =
      ratVec ℝ π ⬝ᵥ intVec ℝ b +
      (∑ i, (rateA P π i : ℝ) * z.x i) +
      ∑ j, (z.price j - ∑ i, (π (P.terminals j i) : ℝ) * z.q j i) := by
  simp only [tilted,ratVec,dotProduct,residualProblem_aux_rate,Rat.cast_sub,
    sub_mul,sum_sub_distrib]
  ring

local notation "freeTrace" => residualProblem_aux_free

private theorem residualProblem_aux_dual {P : TableGraph G n e k} {b : Vec ℤ n}
    {X : TableAssignment G e k} {π : Vec ℚ n} {v : Fin k → Vec ℝ 3}
    (h : PrimalDual P (.inl b) ⟨fun _ ↦ none,fun _ ↦ none⟩ (fun _ ↦ freeTrace)
      ⟨intVec ℝ X.x, 0,fun j ↦ intVec ℝ (X.q j),ratVec ℝ X.c⟩ (ratVec ℝ π,v)) :
    residualProblem_aux_support P X π := by
  let Z' : RelaxationPoint n e k :=
    ⟨intVec ℝ X.x,0,fun j ↦ intVec ℝ (X.q j),ratVec ℝ X.c⟩
  have test (w) (hw : ProductDomain P (.inl b) ⟨fun _ ↦ none,fun _ ↦ none⟩
      (fun _ ↦ freeTrace) w) :
      tilted P (.inl b) (ratVec ℝ π,v) Z' ≤ tilted P (.inl b) (ratVec ℝ π,v) w :=
    (h.2.1 _).trans_le (h.2.2 w hw)
  constructor
  · intro i t ht hu
    let w := {Z' with x := Function.update Z'.x i (t : ℝ)}
    have hm := test w (by
      refine ⟨fun j ↦ ?_,fun j ↦ ?_,rfl,h.1.2.2.2⟩
      · by_cases e : j = i
        · subst j; simpa [w,intVec] using ht
        · simpa only [w,Function.update_of_ne e] using h.1.1 j
      · by_cases e : j = i
        · subst j; simpa [w,intVec] using hu
        · simpa only [w,Function.update_of_ne e] using h.1.2.1 j)
    rw [residualProblem_aux_tiltEq,residualProblem_aux_tiltEq] at hm
    have he := residualProblem_aux_single _ _ i
      (le_of_add_le_add_left (le_of_add_le_add_right hm))
      (fun j hj ↦ by simp [w,hj])
    apply (Rat.cast_le (K := ℝ)).mp
    simpa [w,Z',intVec] using he
  · intro j q g c ho
    let w := {Z' with
      q := Function.update Z'.q j (intVec ℝ q)
      price := Function.update Z'.price j (traceCost (P.table j) q : ℝ)}
    have hm := test w (by
      refine ⟨h.1.1,h.1.2.1,rfl,fun i ↦ ?_⟩
      by_cases e : i = j
      · subst i
        simp only [w,Function.update_self]
        apply subset_convexHull ℝ
        exact ⟨q,⟨ho.mem,by simp [Bounds.holds,residualProblem_aux_free,RealIntervals]⟩,rfl⟩
      · simpa only [w,Function.update_of_ne e] using h.1.2.2.2 i)
    rw [residualProblem_aux_tiltEq,residualProblem_aux_tiltEq] at hm
    have he := residualProblem_aux_single _ _ j (le_of_add_le_add_left hm)
      (fun i hi ↦ by simp [w,hi])
    refine le_trans ?_ (sub_le_sub ho.cost_le le_rfl)
    apply (Rat.cast_le (K := ℝ)).mp
    simpa [residualProblem_aux_tilt,w,Z',intVec,ratVec] using he

end

section
open Graphic Finset
variable {A : Type*}

private def residualProblem_aux_join (x y : Fin e → A) : Fin (e+e) → A := Fin.append x y

private def residualProblem_aux_first (z : Fin (e+e) → A) (i : Fin e) := z (i.castAdd e)

private def residualProblem_aux_second (z : Fin (e+e) → A) (i : Fin e) := z (i.natAdd e)

private theorem residualProblem_aux_left (x y : Fin e → A) (i : Fin e) : residualProblem_aux_join x y (i.castAdd e) = x i :=
  Fin.append_left ..

private theorem residualProblem_aux_right (x y : Fin e → A) (i : Fin e) : residualProblem_aux_join x y (i.natAdd e) = y i :=
  Fin.append_right ..

@[local simp] private theorem residualProblem_aux_first_join (x y : Fin e → A) :
    residualProblem_aux_first (residualProblem_aux_join x y) = x := funext (residualProblem_aux_left x y)
@[local simp] private theorem residualProblem_aux_second_join (x y : Fin e → A) :
    residualProblem_aux_second (residualProblem_aux_join x y) = y := funext (residualProblem_aux_right x y)

private def residualProblem_aux_net (z : Fin (e+e) → ℤ) := residualProblem_aux_first z - residualProblem_aux_second z

private def residualProblem_aux_changes (x y : Fin e → ℤ) : Fin (e+e) → ℤ :=
  residualProblem_aux_join (fun i ↦ max (y i - x i) 0) (fun i ↦ max (x i - y i) 0)

private def residualProblem_aux_capacities (l u x : Fin e → ℤ) : Fin (e+e) → ℤ :=
  residualProblem_aux_join (u-x) (x-l)

private theorem residualProblem_aux_net_changes (x y : Fin e → ℤ) : residualProblem_aux_net (residualProblem_aux_changes x y) = y-x := by
  ext i
  simp [residualProblem_aux_net,residualProblem_aux_changes]
  omega

private theorem residualProblem_aux_evaluate_net [AddCommGroup A] (w : Fin e → A) (z : Fin (e+e) → ℤ) :
    evaluate (residualProblem_aux_join w (-w)) z = evaluate w (residualProblem_aux_net z) := by
  simp only [evaluate,Fin.sum_univ_add,residualProblem_aux_left,residualProblem_aux_right,
    residualProblem_aux_net,Pi.sub_apply,Pi.neg_apply,residualProblem_aux_first,residualProblem_aux_second,sub_zsmul,smul_neg,sum_neg_distrib,
    sum_add_distrib]

private theorem residualProblem_aux_boundary_net (a b : Fin e → Fin n) (z : Fin (e+e) → ℤ) :
    boundary (residualProblem_aux_join a b) (residualProblem_aux_join b a) z = boundary a b (residualProblem_aux_net z) := by
  rw [residualProblem_aux_net,map_sub]
  ext i
  simp only [Pi.sub_apply,boundary_apply,send_apply,Fin.sum_univ_add,residualProblem_aux_left,residualProblem_aux_right,
    residualProblem_aux_first,residualProblem_aux_second]
  abel

variable {x y l u : Fin e → ℤ} {z : Fin (e+e) → ℤ}

private theorem residualProblem_aux_bounds_iff :
    (∀ i, 0 ≤ z i ∧ z i ≤ residualProblem_aux_capacities l u x i) ↔
    (∀ i, 0 ≤ residualProblem_aux_first z i ∧ residualProblem_aux_first z i ≤ u i - x i) ∧
    (∀ i, 0 ≤ residualProblem_aux_second z i ∧ residualProblem_aux_second z i ≤ x i - l i) := by
  simp only [Fin.forall_fin_add,residualProblem_aux_capacities,residualProblem_aux_left,residualProblem_aux_right,
    residualProblem_aux_first,residualProblem_aux_second,Pi.sub_apply]

private theorem residualProblem_aux_changes_bounds (hx : ∀ i, l i ≤ x i ∧ x i ≤ u i) (hy : ∀ i, l i ≤ y i ∧ y i ≤ u i) :
    ∀ i, 0 ≤ residualProblem_aux_changes x y i ∧ residualProblem_aux_changes x y i ≤ residualProblem_aux_capacities l u x i := by
  rw [residualProblem_aux_bounds_iff]
  simp only [residualProblem_aux_changes,residualProblem_aux_first_join,residualProblem_aux_second_join]
  constructor <;> intro i <;> have := hx i <;> have := hy i <;> omega

private theorem residualProblem_aux_net_bounds (hz : ∀ i, 0 ≤ z i ∧ z i ≤ residualProblem_aux_capacities l u x i) :
    ∀ i, l i ≤ (x + residualProblem_aux_net z) i ∧ (x + residualProblem_aux_net z) i ≤ u i := by
  obtain ⟨hf,hr⟩ := residualProblem_aux_bounds_iff.mp hz
  intro i
  simp only [residualProblem_aux_net,Pi.add_apply,Pi.sub_apply]
  have := hf i
  have := hr i
  omega

private def residualProblem_aux_prices (r : Fin e → ℚ) := residualProblem_aux_join (fun i ↦ max (r i) 0) (fun i ↦ max (-r i) 0)

variable {r : Fin e → ℚ}

private theorem residualProblem_aux_nonneg (r : Fin e → ℚ) : ∀ i, 0 ≤ residualProblem_aux_prices r i := by
  simp only [residualProblem_aux_prices,Fin.forall_fin_add,residualProblem_aux_left,residualProblem_aux_right]
  exact ⟨fun i ↦ le_max_right _ _,fun i ↦ le_max_right _ _⟩

private theorem residualProblem_aux_prices_eq
    (hs : ∀ i, (0 < r i → x i = l i) ∧ (r i < 0 → x i = u i)) :
    ∀ i, 0 < residualProblem_aux_capacities l u x i → residualProblem_aux_prices r i = residualProblem_aux_join r (-r) i := by
  simp only [Fin.forall_fin_add,residualProblem_aux_prices,residualProblem_aux_capacities,residualProblem_aux_left,residualProblem_aux_right,Pi.sub_apply,Pi.neg_apply]
  constructor
  · intro i hi
    exact max_eq_left (le_of_not_gt fun h ↦
      (sub_pos.mp hi).ne ((hs i).2 h))
  · intro i hi
    exact max_eq_left (neg_nonneg.mpr (le_of_not_gt fun h ↦
      (sub_pos.mp hi).ne' ((hs i).1 h)))

private theorem residualProblem_aux_prices_net
    (hs : ∀ i, (0 < r i → x i = l i) ∧ (r i < 0 → x i = u i))
    (hz : ∀ i, 0 ≤ z i ∧ z i ≤ residualProblem_aux_capacities l u x i) :
    evaluate (residualProblem_aux_prices r) z = ∑ i, r i * (residualProblem_aux_net z i) := by
  have he : evaluate (residualProblem_aux_prices r) z = evaluate (residualProblem_aux_join r (-r)) z := by
    change (∑ i, z i • residualProblem_aux_prices r i) = ∑ i, z i • residualProblem_aux_join r (-r) i
    refine sum_congr rfl fun i _ ↦ ?_
    rcases (hz i).1.eq_or_lt with h | h
    · rw [← h,zero_smul,zero_smul]
    · rw [residualProblem_aux_prices_eq hs i (h.trans_le (hz i).2)]
  rw [he,residualProblem_aux_evaluate_net]
  simp [IP.evaluate,zsmul_eq_mul,mul_comm]

end

section
open Finset

private def residualProblem_aux_translate (C : Table G) (v : Triple) (g : G)
    (a : ℚ) (f : Triple →+ ℚ) (hv : v ∈ W) : Table G where
  size := C.size
  row i := ⟨(C.row i).q-v,(C.row i).h-g,(C.row i).c-a-f ((C.row i).q-v)⟩
  nonempty := C.nonempty
  distinct := by
    intro i j h
    exact C.distinct (Prod.ext (sub_left_injective (congrArg Prod.fst h))
      (sub_left_injective (congrArg Prod.snd h)))
  valid i := by
    have hx := C.valid i
    simp only [W,Set.mem_ofPred_eq,Pi.sub_apply] at hv hx ⊢
    omega

private def residualProblem_aux_scale (C : Table G) (s : ℚ) : Table G where
  size := C.size
  row i := {C.row i with c := s * (C.row i).c}
  nonempty := C.nonempty
  valid := C.valid
  distinct := C.distinct

local notation "translatedA" => residualProblem_aux_translate
local notation "scaledA" => residualProblem_aux_scale

variable {C : Table G} {v q : Triple} {g h : G} {s a c : ℚ} {f : Triple →+ ℚ} {hv : v ∈ W}

omit [Fintype G] in
private theorem residualProblem_aux_entry :
    (translatedA C v g a f hv).offers q h c ↔ C.offers (q+v) (h+g) (c+a+f q) := by
  constructor
  · rintro ⟨i,hi⟩
    obtain ⟨rfl,rfl,rfl⟩ := Entry.mk.inj hi
    refine ⟨i,?_⟩
    simp only [sub_add_cancel]
    rw [show (C.row i).c - a - f ((C.row i).q-v) + a + f ((C.row i).q-v) = (C.row i).c by abel]
  · rintro ⟨i,hi⟩
    exact ⟨i,by simp [residualProblem_aux_translate,hi]; abel⟩

omit [Fintype G] [AddCommGroup G] in
private theorem residualProblem_aux_scaled :
    (scaledA C s).offers q h c ↔ ∃ t, C.offers q h t ∧ c = s*t := by
  constructor
  · rintro ⟨i,hi⟩
    obtain ⟨rfl,rfl,rfl⟩ := Entry.mk.inj hi
    exact ⟨_,⟨i,rfl⟩,rfl⟩
  · rintro ⟨t,⟨i,hi⟩,rfl⟩
    exact ⟨i,by simp [residualProblem_aux_scale,hi]⟩

omit [Fintype G] in
private theorem residualProblem_aux_scaleSplit (h : C.Splitting) (hs : 0 ≤ s) :
    (scaledA C s).Splitting := by
  intro q a c r b d ha hb
  obtain ⟨u,hu,rfl⟩ := residualProblem_aux_scaled.mp ha
  obtain ⟨v,hv,rfl⟩ := residualProblem_aux_scaled.mp hb
  obtain ⟨D,ht,hl,hc,hp⟩ := h hu hv
  refine ⟨D,ht,hl,hc,fun t hn z ↦ ?_⟩
  obtain ⟨p,ho,he⟩ := hp t hn z
  refine ⟨fun i ↦ s*p i,fun i ↦ residualProblem_aux_scaled.mpr ⟨_,ho i,rfl⟩,?_⟩
  simpa only [mul_sum,mul_sub] using mul_le_mul_of_nonneg_left he hs

private theorem residualProblem_aux_split (hs : C.Splitting) (hs' : 0 ≤ s) :
    (scaledA (translatedA C v g a f hv) s).Splitting := by
  apply residualProblem_aux_scaleSplit _ hs'
  refine ((splittingAndInterpolation C).2 hs).2.2 (residualProblem_aux_low C)
    (residualProblem_aux_high C) (-v) (fun _ ↦ -g)
    (fun q ↦ -a - f (q-v)) _ ?_ ⟨0,-g,by simp⟩ ⟨-f,-a + f v,?_⟩ ?_
  · simp only [W,Set.mem_ofPred_eq,Pi.neg_apply] at hv ⊢
    omega
  · intro q _
    simp only [AddMonoidHom.neg_apply,map_sub]
    ring
  · intro q h c
    rw [residualProblem_aux_entry]
    constructor
    · intro ho
      have hb := residualProblem_aux_box ho
      refine ⟨q+v,hb.1,hb.2,by simp,?_⟩
      simpa [sub_eq_add_neg,add_comm,add_left_comm,add_assoc] using ho
    · rintro ⟨r,_,_,rfl,hr⟩
      simpa [sub_eq_add_neg,add_comm,add_left_comm,add_assoc] using hr

omit [Fintype G] in
private theorem residualProblem_aux_domains :
    (scaledA (translatedA C v g a f hv) s).domain.card = C.domain.card := by
  have he : (scaledA (translatedA C v g a f hv) s).domain = C.domain.image (· - v) := by
    rw [Table.domain,Table.domain,image_image]
    rfl
  rw [he,card_image_of_injective _ (fun _ _ h ↦ sub_left_inj.mp h)]

end

/-! ### Breaking ties among residual flows

After clearing denominators, reserve the low digits for arc counts. The bound on
each digit lets us compare the original costs and recover all counts in a tie. -/

section
open Finset

private def residualProblem_aux_code (b c : ℕ) (x : Fin e → ℕ) :=
  b^e*c + ∑ i, b^i.val*x i

local notation "digitsA" => residualProblem_aux_code

private theorem residualProblem_aux_succ (b c : ℕ) (x : Fin (e+1) → ℕ) :
    digitsA b c x = x 0 + b * digitsA b c (fun i : Fin e ↦ x i.succ) := by
  rw [residualProblem_aux_code,residualProblem_aux_code,Fin.sum_univ_succ,mul_add,mul_sum]
  simp only [Fin.val_succ,pow_succ',Fin.val_zero,pow_zero,one_mul,mul_assoc]
  ac_rfl

private theorem residualProblem_aux_order {b c d : ℕ} {x y : Fin e → ℕ}
    (hx : ∀ i, x i < b) (hy : ∀ i, y i < b) (h : digitsA b c x ≤ digitsA b d y) :
    c ≤ d ∧ (digitsA b c x = digitsA b d y → x = y) := by
  induction e with
  | zero =>
    exact ⟨by simpa [residualProblem_aux_code] using h,fun _ ↦ Subsingleton.elim _ _⟩
  | succ e ih =>
    let a := digitsA b c (fun i : Fin e ↦ x i.succ)
    let f := digitsA b d (fun i : Fin e ↦ y i.succ)
    rw [residualProblem_aux_succ,residualProblem_aux_succ] at h ⊢
    change x 0 + b*a ≤ y 0 + b*f at h
    have h₀ := hx 0
    have h₁ := hy 0
    have hl : a ≤ f := by
      by_contra! h'
      have ht := Nat.mul_le_mul_left b h'
      rw [Nat.mul_succ] at ht
      omega
    have hh := ih (x := fun i ↦ x i.succ) (y := fun i ↦ y i.succ)
      (fun i ↦ hx i.succ) (fun i ↦ hy i.succ) hl
    refine ⟨hh.1,fun he ↦ ?_⟩
    change x 0 + b*a = y 0 + b*f at he
    have he' : a = f := by
      refine hl.antisymm (le_of_not_gt fun h' ↦ ?_)
      have ht := Nat.mul_le_mul_left b h'
      rw [Nat.mul_succ] at ht
      omega
    funext i
    cases i using Fin.cases with
    | zero => rw [he'] at he; omega
    | succ i => exact congrFun (hh.2 he') i

private def residualProblem_aux_base (u : Vec ℤ e) := 2 + ∑ i, (u i).toNat

local notation "baseA" => residualProblem_aux_base

private theorem residualProblem_aux_base_pos (u : Vec ℤ e) : 0 < baseA u := by
  unfold residualProblem_aux_base; omega

private theorem residualProblem_aux_castBase {u : Vec ℤ e} (hu : 0 ≤ u) :
    (baseA u : ℚ) = 2 + ∑ i, (u i : ℚ) := by
  simp only [residualProblem_aux_base,Nat.cast_add,Nat.cast_ofNat,Nat.cast_sum]
  congr 1
  exact sum_congr rfl fun i _ ↦ by exact_mod_cast Int.toNat_of_nonneg (hu i)

omit [AddCommGroup G] [Fintype G]

private theorem residualProblem_aux_digit {P : TableGraph G n e k}
    (hl : P.lo = 0) (hd : DigitCosts P P.hi)
    {X : TableAssignment G e k} (hx : P.Choices X) :
    ∃ c : ℕ, P.cost X = (baseA P.hi : ℚ)^e*c +
      ∑ i, (baseA P.hi : ℚ)^i.val * X.x i := by
  have hn : 0 ≤ X.x := hl ▸ hx.1
  have hu := hn.trans hx.2.1
  unfold DigitCosts at hd
  rw [← residualProblem_aux_castBase hu] at hd
  choose a ha using hd.1
  have entries (j) : ∃ c : ℕ, X.c j = (baseA P.hi : ℚ)^e*c := by
    obtain ⟨i,hi⟩ := hx.2.2 j
    simpa only [hi] using hd.2 j i
  choose t ht using entries
  refine ⟨(∑ i, a i * (X.x i).toNat) + ∑ j, t j,?_⟩
  have he (i) : ((X.x i).toNat : ℚ) = X.x i := by
    exact_mod_cast Int.toNat_of_nonneg (hn i)
  simp only [TableGraph.cost,IP.evaluate,zsmul_eq_mul,ha,ht,Nat.cast_add,Nat.cast_sum,
    Nat.cast_mul,he,mul_add,mul_sum,sum_add_distrib]
  rw [add_right_comm]
  congr 2 <;> first | (apply sum_congr rfl; intros; ring) | (funext; ring)

private theorem residualProblem_aux_pack {P : TableGraph G n e k}
    (hl : P.lo = 0) {X : TableAssignment G e k} (hx : P.Choices X) {c : ℕ}
    (he : P.cost X = (baseA P.hi : ℚ)^e*c + ∑ i, (baseA P.hi : ℚ)^i.val * X.x i) :
    P.cost X = ↑(digitsA (baseA P.hi) c (fun i ↦ (X.x i).toNat)) ∧
    ∀ i, (X.x i).toNat < baseA P.hi := by
  have hn : 0 ≤ X.x := hl ▸ hx.1
  constructor
  · have hi (i) : ((X.x i).toNat : ℚ) = X.x i := by
      exact_mod_cast Int.toNat_of_nonneg (hn i)
    simpa only [residualProblem_aux_code,Nat.cast_add,Nat.cast_mul,Nat.cast_sum,
      Nat.cast_pow,hi] using he
  · intro i
    have hh : (P.hi i).toNat ≤ ∑ j, (P.hi j).toNat :=
      single_le_sum (f := fun j ↦ (P.hi j).toNat) (fun _ _ ↦ Nat.zero_le _) (mem_univ i)
    have hle : X.x i ≤ P.hi i := hx.2.1 i
    exact lt_of_le_of_lt ((Int.toNat_le_toNat hle).trans hh) (by unfold residualProblem_aux_base; omega)

private theorem residualProblem_aux_unique {P : TableGraph G n e k}
    (hl : P.lo = 0) (hd : DigitCosts P P.hi) {X Y : TableAssignment G e k}
    (hx : P.Choices X) (hy : P.Choices Y) (h : P.cost X = P.cost Y) : X.x = Y.x := by
  obtain ⟨c,hc⟩ := residualProblem_aux_digit hl hd hx
  obtain ⟨d,hd'⟩ := residualProblem_aux_digit hl hd hy
  obtain ⟨h₁,u⟩ := residualProblem_aux_pack hl hx hc
  obtain ⟨h₂,v⟩ := residualProblem_aux_pack hl hy hd'
  rw [h₁,h₂,Nat.cast_inj] at h
  have he := (residualProblem_aux_order u v h.le).2 h
  have hn : 0 ≤ X.x := hl ▸ hx.1
  have hm : 0 ≤ Y.x := hl ▸ hy.1
  ext i
  rw [← Int.toNat_of_nonneg (hn i),← Int.toNat_of_nonneg (hm i)]
  exact congrArg Int.ofNat (congrFun he i)

private theorem residualProblem_aux_trace {P : TableGraph G n e k}
    (hs : Function.Injective (fun ji : Fin k × Fin 3 ↦ P.terminals ji.1 ji.2))
    {x : Vec ℤ e} {q r : Fin k → Triple}
    (hx : FlowBalance P 0 x q) (hr : FlowBalance P 0 x r) : q = r := by
  have he := add_left_cancel (hx.trans hr.symm)
  ext j i
  have hd (a b) : P.terminals a b = P.terminals j i ↔ a = j ∧ b = i :=
    ⟨fun h ↦ Prod.mk.inj (hs (a₁ := (a,b)) (a₂ := (j,i)) h),by rintro ⟨rfl,rfl⟩; rfl⟩
  simpa [contribution,hd,ite_and] using congrFun he (P.terminals j i)

end

section
open Finset Certificates
omit [Fintype G] [AddCommGroup G]

private def residualProblem_aux_clear (d : ℕ) (q : ℚ) := ∃ z : ℤ, (z : ℚ) = d*q

local notation "clearA" => residualProblem_aux_clear

variable {d : ℕ} {x y : ℚ}

private theorem residualProblem_aux_clearVal (v : Fractions e)
    (h : factor v ∣ d) (i : Fin e) : clearA d (v.val i) := by
  obtain ⟨u,rfl⟩ := h
  have hc : (clearVec v i : ℚ) = factor v * v.val i := congrFun (cleared v) i
  exact ⟨clearVec v i*u,by push_cast; rw [hc]; ring⟩

private theorem residualProblem_aux_clearSub (hx : clearA d x) (hy : clearA d y) :
    clearA d (x-y) := by
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb⟩ := hy
  exact ⟨a-b,by rw [Int.cast_sub,ha,hb,mul_sub]⟩

private theorem residualProblem_aux_clearNat (hx : clearA d x) (h : 0 ≤ x) :
    ∃ c : ℕ, (c : ℚ) = d*x := by
  obtain ⟨a,ha⟩ := hx
  have hh : (0 : ℚ) ≤ a := by rw [ha]; positivity
  have h' : 0 ≤ a := by exact_mod_cast hh
  exact ⟨a.toNat,by rw [← ha]; exact_mod_cast Int.toNat_of_nonneg h'⟩

private def residualProblem_aux_factor (P : TableGraph G n e k) (p : Fractions n) :=
  factor P.price * factor p * ∏ j, factor (P.prices j)

local notation "fA" => residualProblem_aux_factor
local notation "rateA" => residualProblem_aux_rate
local notation "tiltA" => residualProblem_aux_tilt

variable (P : TableGraph G n e k) (p : Fractions n)

private theorem residualProblem_aux_pos : 0 < fA P p :=
  Nat.mul_pos (Nat.mul_pos (positive _) (positive _)) (prod_pos fun _ _ ↦ positive _)

private theorem residualProblem_aux_multiplier (i : Fin n) : clearA (fA P p) (p.val i) :=
  residualProblem_aux_clearVal p (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) i

private theorem residualProblem_aux_clearPrices (i : Fin (e+e)) :
    ∃ c : ℕ, (c : ℚ) = fA P p * residualProblem_aux_prices (rateA P p.val) i := by
  refine residualProblem_aux_clearNat ?_ (residualProblem_aux_nonneg _ i)
  have hr (j : Fin e) : clearA (fA P p) (rateA P p.val j) :=
    residualProblem_aux_clearSub (residualProblem_aux_clearVal P.price
      (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) j)
      (residualProblem_aux_clearSub (residualProblem_aux_multiplier P p _)
        (residualProblem_aux_multiplier P p _))
  have zero : clearA (fA P p) 0 := ⟨0,by simp⟩
  have hm {x : ℚ} (h : clearA (fA P p) x) : clearA (fA P p) (max x 0) := by
    rcases le_total x 0 with t|t
    · rwa [max_eq_right t]
    · rwa [max_eq_left t]
  induction i using Fin.addCases with
  | left i => rw [residualProblem_aux_prices,residualProblem_aux_left]; exact hm (hr i)
  | right i =>
    rw [residualProblem_aux_prices,residualProblem_aux_right]
    exact hm (by simpa using residualProblem_aux_clearSub zero (hr i))

private theorem residualProblem_aux_clearTable (j : Fin k) {q : Triple} {h : G} {c : ℚ}
    (ho : (P.table j).offers q h c) : clearA (fA P p) c := by
  obtain ⟨i,hi⟩ := ho
  have he : (P.prices j).val i = c := by rw [P.displayed,hi]
  rw [← he]
  exact residualProblem_aux_clearVal _ (dvd_mul_of_dvd_right
    (dvd_prod_of_mem (fun a ↦ factor (P.prices a)) (mem_univ j)) _) i

private theorem residualProblem_aux_clearTilt (j : Fin k) (q : Triple) :
    clearA (fA P p) (tiltA P p.val j q) := by
  choose a ha using residualProblem_aux_multiplier P p
  refine ⟨∑ i, a (P.terminals j i) * q i,?_⟩
  simp [residualProblem_aux_tilt,ha,mul_sum,mul_assoc]

private def residualProblem_aux_fractions (w : Vec ℚ e) : Fractions e :=
  ⟨fun i ↦ ⌊w i⌋,fun _ ↦ 1,fun _ ↦ by decide⟩

private theorem residualProblem_aux_exact {w : Vec ℚ e} {i : Fin e} {t : ℕ}
    (h : w i = t) : (residualProblem_aux_fractions w).val i = w i := by
  simp [Fractions.val,residualProblem_aux_fractions,h]

end

private structure residualProblem_aux_origin (P : TableGraph G n e k) (b : Vec ℤ n) where
  X : TableAssignment G e k
  p : Fractions n
  feasible : Ordinary P (.inl b) 0 X
  minimal : ∀ Y, Ordinary P (.inl b) 0 Y → P.cost X ≤ P.cost Y
  support : residualProblem_aux_support P X p.val

section
open Graphic Finset
omit [Fintype G]

local notation "startA" => residualProblem_aux_origin
local notation "rateA" => residualProblem_aux_rate
local notation "tiltA" => residualProblem_aux_tilt
local notation "fA" => residualProblem_aux_factor
local notation "joinA" => residualProblem_aux_join
local notation "baseA" => residualProblem_aux_base

variable {P : TableGraph G n e k} {b : Vec ℤ n} (o : startA P b)

private def residualProblem_aux_cap := residualProblem_aux_capacities P.lo P.hi o.X.x

local notation "capA" => residualProblem_aux_cap

omit [AddCommGroup G] in
private theorem residualProblem_aux_capNonneg : 0 ≤ capA o := by
  have h (i) := And.intro (o.feasible.2.1 i) (o.feasible.2.2.1 i)
  exact fun i ↦ le_trans (residualProblem_aux_changes_bounds h h i).1
    (residualProblem_aux_changes_bounds h h i).2

private def residualProblem_aux_power : ℚ := (baseA (capA o) : ℚ) ^ (e+e) * fA P o.p

local notation "wA" => residualProblem_aux_power

omit [AddCommGroup G] in
private theorem residualProblem_aux_power_pos : 0 < wA o :=
  mul_pos (pow_pos (Nat.cast_pos.mpr (residualProblem_aux_base_pos _)) _)
    (Nat.cast_pos.mpr (residualProblem_aux_pos _ _))

private def residualProblem_aux_weights (i : Fin (e+e)) :=
  wA o * residualProblem_aux_prices (rateA P o.p.val) i + (baseA (capA o) : ℚ)^i.val

local notation "weightsA" => residualProblem_aux_weights

omit [AddCommGroup G] in
private theorem residualProblem_aux_weightEq (i : Fin (e+e)) :
    ∃ c : ℕ, weightsA o i = (baseA (capA o) : ℚ)^(e+e)*c + (baseA (capA o) : ℚ)^i.val := by
  obtain ⟨c,hc⟩ := residualProblem_aux_clearPrices P o.p i
  exact ⟨c,by rw [residualProblem_aux_weights,residualProblem_aux_power,hc,mul_assoc]⟩

omit [AddCommGroup G] in
private theorem residualProblem_aux_mem (j : Fin k) : o.X.q j ∈ W := by
  obtain ⟨i,hi⟩ := o.feasible.2.2.2 j
  simpa only [hi] using (P.table j).valid i

private def residualProblem_aux_table (j : Fin k) :=
  residualProblem_aux_scale (residualProblem_aux_translate (P.table j)
    (o.X.q j) (o.X.h j) (o.X.c j) (tiltA P o.p.val j)
      (residualProblem_aux_mem o j)) (wA o)

local notation "tabA" => residualProblem_aux_table

private theorem residualProblem_aux_tableEq (j : Fin k) (i : Fin (P.table j).size) :
    ∃ c : ℕ, ((tabA o j).row i).c = (baseA (capA o) : ℚ)^(e+e)*c := by
  let a := (P.table j).row i
  have ho : (P.table j).offers a.q a.h a.c := ⟨i,rfl⟩
  have he : 0 ≤ a.c - o.X.c j - tiltA P o.p.val j (a.q - o.X.q j) := by
    rw [map_sub]
    linarith [o.support.2 j _ _ _ ho]
  obtain ⟨c,hc⟩ := residualProblem_aux_clearNat
    (residualProblem_aux_clearSub (residualProblem_aux_clearSub
      (residualProblem_aux_clearTable P o.p j ho)
      (residualProblem_aux_clearTable P o.p j (o.feasible.2.2.2 j)))
      (residualProblem_aux_clearTilt P o.p j _)) he
  refine ⟨c,?_⟩
  rw [hc,← mul_assoc]; rfl

private def residualProblem_aux_graph : TableGraph G n (e+e) k where
  D := ⟨⟨joinA P.D.tail P.D.head,joinA P.D.head P.D.tail⟩,joinA P.D.gain (-P.D.gain)⟩
  price := residualProblem_aux_fractions (weightsA o)
  lo := 0
  hi := capA o
  terminals := P.terminals
  table := tabA o
  prices j := residualProblem_aux_fractions (fun i ↦ ((tabA o j).row i).c)
  displayed j i := by
    obtain ⟨c,hc⟩ := residualProblem_aux_tableEq o j i
    apply residualProblem_aux_exact (t := baseA (capA o)^(e+e)*c)
    simpa only [Nat.cast_mul,Nat.cast_pow] using hc
  target := P.target - totalLabel P o.X

local notation "graphA" => residualProblem_aux_graph

private theorem residualProblem_aux_arcEq (i : Fin (e+e)) :
    (graphA o).price.val i = weightsA o i := by
  obtain ⟨c,hc⟩ := residualProblem_aux_weightEq o i
  apply residualProblem_aux_exact (t := baseA (capA o)^(e+e)*c + baseA (capA o)^i.val)
  simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow] using hc

private theorem residualProblem_aux_digits : DigitCosts (graphA o) (graphA o).hi := by
  have hh : 0 ≤ (graphA o).hi := residualProblem_aux_capNonneg o
  unfold DigitCosts
  rw [← residualProblem_aux_castBase hh]
  exact ⟨fun i ↦ by rw [residualProblem_aux_arcEq]; exact residualProblem_aux_weightEq o i,
    residualProblem_aux_tableEq o⟩

private theorem residualProblem_aux_zero (j : Fin k) : ((graphA o).table j).offers 0 0 0 := by
  apply residualProblem_aux_scaled.mpr
  refine ⟨0,residualProblem_aux_entry.mpr ?_,(mul_zero _).symm⟩
  simpa only [zero_add,map_zero,add_zero] using o.feasible.2.2.2 j

private theorem residualProblem_aux_validGraph [Fintype G] (hv : P.Valid) : (graphA o).Valid := by
  refine ⟨?_,fun j ↦ residualProblem_aux_split (hv.2 j) (residualProblem_aux_power_pos o).le⟩
  intro i
  change joinA P.D.tail P.D.head i ≠ joinA P.D.head P.D.tail i
  induction i using Fin.addCases with
  | left i => simpa only [residualProblem_aux_left] using hv.1 i
  | right i => simpa only [residualProblem_aux_right] using (hv.1 i).symm

end

section
open Graphic Finset
omit [Fintype G]

local notation "startA" => residualProblem_aux_origin
local notation "tiltA" => residualProblem_aux_tilt
local notation "capA" => residualProblem_aux_cap
local notation "wA" => residualProblem_aux_power
local notation "tabA" => residualProblem_aux_table
local notation "graphA" => residualProblem_aux_graph
local notation "netA" => residualProblem_aux_net

variable {P : TableGraph G n e k} {b : Vec ℤ n} (o : startA P b)

private def residualProblem_aux_rebuild (Y : TableAssignment G (e+e) k) : TableAssignment G e k :=
  ⟨o.X.x + netA Y.x,Y.q + o.X.q,Y.h + o.X.h,
    fun j ↦ Y.c j / wA o + o.X.c j + tiltA P o.p.val j (Y.q j)⟩

private def residualProblem_aux_change (X : TableAssignment G e k) : TableAssignment G (e+e) k :=
  ⟨residualProblem_aux_changes o.X.x X.x,X.q-o.X.q,X.h-o.X.h,
    fun j ↦ wA o * (X.c j - o.X.c j - tiltA P o.p.val j (X.q j-o.X.q j))⟩

local notation "backA" => residualProblem_aux_rebuild
local notation "upA" => residualProblem_aux_change

private theorem residualProblem_aux_inverse (X : TableAssignment G e k) :
    backA o (upA o X) = X := by
  have hc : (fun j ↦ wA o * (X.c j - o.X.c j - tiltA P o.p.val j (X.q j-o.X.q j)) /
      wA o + o.X.c j + tiltA P o.p.val j (X.q j-o.X.q j)) = X.c := by
    ext j
    rw [mul_div_cancel_left₀ _ (residualProblem_aux_power_pos o).ne']
    abel
  simp only [residualProblem_aux_rebuild,residualProblem_aux_change,Pi.sub_apply,
    residualProblem_aux_net_changes,sub_add_cancel,hc,add_sub_cancel]

private theorem residualProblem_aux_balanceEq (Y : TableAssignment G (e+e) k) :
    FlowBalance (graphA o) 0 Y.x Y.q ↔ FlowBalance P b (backA o Y).x (backA o Y).q := by
  have he : (graphA o).D.outflow Y.x = P.D.outflow (netA Y.x) :=
    residualProblem_aux_boundary_net _ _ _
  have h₀ : boundary P.D.tail P.D.head o.X.x +
      ∑ j, send (P.terminals j) (o.X.q j) = b := o.feasible.1.2
  rw [FlowBalance,he]
  change boundary P.D.tail P.D.head (netA Y.x) + ∑ j, send (P.terminals j) (Y.q j) = 0 ↔
    boundary P.D.tail P.D.head (o.X.x + netA Y.x) +
      ∑ j, send (P.terminals j) (Y.q j + o.X.q j) = b
  simp only [map_add,sum_add_distrib]
  rw [add_comm (boundary _ _ o.X.x),add_add_add_comm,h₀,add_eq_right]

private theorem residualProblem_aux_labelEq (Y : TableAssignment G (e+e) k) :
    totalLabel (graphA o) Y + totalLabel P o.X = totalLabel P (backA o Y) := by
  have he : evaluate (graphA o).D.gain Y.x = evaluate P.D.gain (netA Y.x) :=
    residualProblem_aux_evaluate_net _ _
  rw [totalLabel,he]
  simp only [totalLabel,residualProblem_aux_rebuild,IP.evaluate,Pi.add_apply,
    add_smul,sum_add_distrib]
  abel

private theorem residualProblem_aux_entryEq (Y : TableAssignment G (e+e) k) (j : Fin k) :
    ((graphA o).table j).offers (Y.q j) (Y.h j) (Y.c j) ↔
      (P.table j).offers ((backA o Y).q j) ((backA o Y).h j) ((backA o Y).c j) := by
  change (tabA o j).offers _ _ _ ↔ _
  rw [residualProblem_aux_table,residualProblem_aux_scaled]
  constructor
  · rintro ⟨a,ha,he⟩
    simp only [residualProblem_aux_rebuild,Pi.add_apply,he,
      mul_div_cancel_left₀ _ (residualProblem_aux_power_pos o).ne']
    exact residualProblem_aux_entry.mp ha
  · intro h
    exact ⟨Y.c j / wA o,residualProblem_aux_entry.mpr h,
      (mul_div_cancel₀ _ (residualProblem_aux_power_pos o).ne').symm⟩

private theorem residualProblem_aux_down {Y : TableAssignment G (e+e) k}
    (hy : ResidualFlow (graphA o) Y) : Ordinary P (.inl b) 0 (backA o Y) := by
  have hz : ∀ i, 0 ≤ Y.x i ∧ Y.x i ≤ capA o i := fun i ↦ ⟨hy.2.1 i,hy.2.2.1 i⟩
  have h := residualProblem_aux_net_bounds hz
  exact ⟨⟨rfl,(residualProblem_aux_balanceEq o Y).mp hy.1.2⟩,fun i ↦ (h i).1,fun i ↦ (h i).2,
    fun j ↦ (residualProblem_aux_entryEq o Y j).mp (hy.2.2.2 j)⟩

private theorem residualProblem_aux_labelDown {Y : TableAssignment G (e+e) k}
    (hy : Labelled (graphA o) (.inl 0) 0 Y) : Labelled P (.inl b) 0 (backA o Y) := by
  refine ⟨residualProblem_aux_down o hy.1,?_⟩
  rw [← residualProblem_aux_labelEq,hy.2]
  exact sub_add_cancel _ _

private theorem residualProblem_aux_labelUp {X : TableAssignment G e k}
    (hx : Labelled P (.inl b) 0 X) : Labelled (graphA o) (.inl 0) 0 (upA o X) := by
  have h := residualProblem_aux_changes_bounds (fun i ↦ ⟨o.feasible.2.1 i,o.feasible.2.2.1 i⟩)
    (fun i ↦ ⟨hx.1.2.1 i,hx.1.2.2.1 i⟩)
  refine ⟨⟨⟨rfl,(residualProblem_aux_balanceEq o _).mpr ?_⟩,fun i ↦ (h i).1,fun i ↦ (h i).2,
    fun j ↦ (residualProblem_aux_entryEq o _ _).mpr ?_⟩,eq_sub_iff_add_eq.mpr ?_⟩
  · rw [residualProblem_aux_inverse]; exact hx.1.1.2
  · rw [residualProblem_aux_inverse]; exact hx.1.2.2.2 j
  · rw [residualProblem_aux_labelEq,residualProblem_aux_inverse,hx.2]

end

section
open Graphic Finset
omit [Fintype G]

local notation "startA" => residualProblem_aux_origin
local notation "rateA" => residualProblem_aux_rate
local notation "tiltA" => residualProblem_aux_tilt
local notation "fA" => residualProblem_aux_factor
local notation "baseA" => residualProblem_aux_base
local notation "capA" => residualProblem_aux_cap
local notation "wA" => residualProblem_aux_power
local notation "graphA" => residualProblem_aux_graph
local notation "netA" => residualProblem_aux_net

local notation "backA" => residualProblem_aux_rebuild

variable {P : TableGraph G n e k} {b : Vec ℤ n} (o : startA P b)

omit [AddCommGroup G] in
private theorem residualProblem_aux_cancel (p : Vec ℚ n) {x : Vec ℤ e} {q : Fin k → Triple}
    (h : FlowBalance P 0 x q) :
    (∑ i, (p (P.D.tail i)-p (P.D.head i)) * x i) + ∑ j, tiltA P p j (q j) = 0 := by
  change boundary P.D.tail P.D.head x + ∑ j, send (P.terminals j) (q j) = 0 at h
  have h' : boundary P.D.tail P.D.head (fun i ↦ (x i : ℚ)) +
      ∑ j, send (P.terminals j) (fun i ↦ (q j i : ℚ)) = 0 := by
    funext i
    simpa only [Pi.add_apply,Pi.zero_apply,Finset.sum_apply,Int.cast_add,Int.cast_sum,
      Int.cast_zero,send_int,boundary_int] using congrArg (Int.cast (R := ℚ)) (congrFun h i)
  have ht := congrArg (fun z ↦ p ⬝ᵥ z) h'
  simpa only [dotProduct_add,dotProduct_sum,boundary_dot,send_dot,dotProduct_zero,
    residualProblem_aux_tilt,AddMonoidHom.coe_mk,ZeroHom.coe_mk] using ht

omit [AddCommGroup G] in
private theorem residualProblem_aux_sign (i : Fin e) :
    (0 < rateA P o.p.val i → o.X.x i = P.lo i) ∧
    (rateA P o.p.val i < 0 → o.X.x i = P.hi i) := by
  have l := o.feasible.2.1 i
  have u := o.feasible.2.2.1 i
  constructor
  · intro h
    have ht := le_of_mul_le_mul_left (o.support.1 i _ le_rfl (l.trans u)) h
    exact l.antisymm' (by exact_mod_cast ht)
  · intro h
    refine u.antisymm (le_of_not_gt fun he ↦ ?_)
    exact (o.support.1 i _ (l.trans u) le_rfl).not_gt
      (mul_lt_mul_of_neg_left (by exact_mod_cast he) h)

private theorem residualProblem_aux_cost {Y : TableAssignment G (e+e) k}
    (h : ResidualFlow (graphA o) Y) :
    (graphA o).cost Y = wA o * (P.cost (backA o Y) - P.cost o.X) +
      ∑ i, (baseA (capA o) : ℚ)^i.val * Y.x i := by
  have hz : ∀ i, 0 ≤ Y.x i ∧ Y.x i ≤ capA o i := fun i ↦ ⟨h.2.1 i,h.2.2.1 i⟩
  have hb : FlowBalance P 0 (netA Y.x) Y.q := by
    have he : (graphA o).D.outflow Y.x = P.D.outflow (netA Y.x) :=
      residualProblem_aux_boundary_net _ _ _
    have ht := h.1.2
    rw [FlowBalance,he] at ht
    exact ht
  have hc := residualProblem_aux_cancel o.p.val hb
  have he := residualProblem_aux_prices_net (residualProblem_aux_sign o) hz
  have hd : evaluate (graphA o).price.val Y.x =
      wA o * evaluate (residualProblem_aux_prices (rateA P o.p.val)) Y.x +
      ∑ i, (baseA (capA o) : ℚ)^i.val * Y.x i := by
    simp only [IP.evaluate,residualProblem_aux_arcEq,residualProblem_aux_weights,
      zsmul_eq_mul,mul_add,sum_add_distrib,mul_sum]
    congr 1 <;> apply sum_congr rfl <;> intros <;> ring
  have hf : P.cost (backA o Y) - P.cost o.X =
      (∑ i, rateA P o.p.val i * netA Y.x i) + ∑ j, Y.c j / wA o := by
    have hg (z : Vec ℤ e) : evaluate P.price.val z = ∑ i, P.price.val i * z i := by
      simp [IP.evaluate,zsmul_eq_mul,mul_comm]
    simp only [TableGraph.cost,residualProblem_aux_rebuild,hg,Pi.add_apply,Int.cast_add,
      mul_add,residualProblem_aux_rate,sub_mul,sum_add_distrib,sum_sub_distrib]
    simp only [sub_mul,sum_sub_distrib] at hc
    linarith only [hc]
  rw [TableGraph.cost,hd,he,hf,mul_add,mul_sum (a := wA o) (f := fun j ↦ Y.c j / wA o)]
  simp only [mul_div_cancel₀ _ (residualProblem_aux_power_pos o).ne']
  abel

private theorem residualProblem_aux_identity {Y : TableAssignment G (e+e) k}
    (h : ResidualFlow (graphA o) Y) :
    ResidualCost (graphA o) Y (P.cost o.X) (P.cost (backA o Y)) (fA P o.p) := by
  obtain ⟨c,hc⟩ := residualProblem_aux_digit rfl (residualProblem_aux_digits o) h.2
  unfold ResidualCost
  rw [← residualProblem_aux_castBase (show 0 ≤ (graphA o).hi from residualProblem_aux_capNonneg o)]
  refine ⟨c,?_,hc⟩
  rw [residualProblem_aux_cost o h,residualProblem_aux_power,mul_assoc] at hc
  exact (mul_left_cancel₀ (pow_pos (Nat.cast_pos.mpr
    (residualProblem_aux_base_pos (capA o))) (e+e)).ne' (add_right_cancel hc)).symm

private theorem residualProblem_aux_compare {Y Z : TableAssignment G (e+e) k}
    (hy : ResidualFlow (graphA o) Y) (hz : ResidualFlow (graphA o) Z)
    (h : (graphA o).cost Y ≤ (graphA o).cost Z) :
    P.cost (backA o Y) ≤ P.cost (backA o Z) := by
  have ha := residualProblem_aux_identity o hy
  have hb := residualProblem_aux_identity o hz
  unfold ResidualCost at ha hb
  rw [← residualProblem_aux_castBase (show 0 ≤ (graphA o).hi from residualProblem_aux_capNonneg o)] at ha hb
  obtain ⟨a,ha,h₁⟩ := ha
  obtain ⟨b,hb,h₂⟩ := hb
  obtain ⟨he,hu⟩ := residualProblem_aux_pack rfl hy.2 h₁
  obtain ⟨hf,hv⟩ := residualProblem_aux_pack rfl hz.2 h₂
  rw [he,hf,Nat.cast_le] at h
  have hl : (a : ℚ) ≤ b := Nat.cast_le.mpr (residualProblem_aux_order hu hv h).1
  rw [ha,hb] at hl
  have := le_of_mul_le_mul_left hl (Nat.cast_pos.mpr (residualProblem_aux_pos _ _))
  linarith only [this]

end

section
open Graphic Finset
omit [Fintype G]

private def residualProblem_aux_rows (P : TableGraph G n e k) :=
  ∑ j, (P.table j).size

local notation "rowsA" => residualProblem_aux_rows

private def residualProblem_aux_crop (C : Table G) (i : ℕ) : Fin C.size :=
  ⟨if i < C.size then i else 0,by split; assumption; exact C.nonempty⟩

private def residualProblem_aux_row (P : TableGraph G n e k) (j : Fin k) (i : Fin (rowsA P)) :=
  (P.table j).row (residualProblem_aux_crop (P.table j) i.val)

local notation "rowA" => residualProblem_aux_row

omit [AddCommGroup G] in
private theorem residualProblem_aux_available (P : TableGraph G n e k)
    (j : Fin k) (i : Fin (P.table j).size) :
    ∃ a, rowA P j a = (P.table j).row i := by
  have h : (P.table j).size ≤ rowsA P := single_le_sum (f := fun j ↦ (P.table j).size)
    (fun _ _ ↦ Nat.zero_le _) (mem_univ j)
  exact ⟨⟨i.val,i.isLt.trans_le h⟩,by
    simp only [residualProblem_aux_row,residualProblem_aux_crop,ite_eq_left i.isLt]⟩

private def residualProblem_aux_poolZero (P : TableGraph G n e k) : Pool G k (rowsA P) where
  allowed j i := decide ((rowA P j i).q = 0 ∧ (rowA P j i).c = 0)
  label j i := (rowA P j i).h
  price _ _ := 0

local notation "poolA" => residualProblem_aux_poolZero

private def residualProblem_aux_zeroAssignment (P : TableGraph G n e k) (X : Plan k (rowsA P)) :
    TableAssignment G e k :=
  ⟨0,0,fun j ↦ ((X j).map ((poolA P).label j)).getD 0,0⟩

private def residualProblem_aux_testZero (P : TableGraph G n e k) :=
  ((poolA P).records k P.target).map (residualProblem_aux_zeroAssignment P)

end
section
open Graphic Finset
omit [Fintype G]

local notation "startA" => residualProblem_aux_origin
local notation "tabA" => residualProblem_aux_table
local notation "graphA" => residualProblem_aux_graph

variable {P : TableGraph G n e k} {b : Vec ℤ n} (o : startA P b)

local notation "rowA" => residualProblem_aux_row
local notation "poolA" => residualProblem_aux_poolZero
local notation "fromA" => residualProblem_aux_zeroAssignment
local notation "testA" => residualProblem_aux_testZero

private theorem residualProblem_aux_positive (i : Fin (e+e)) : 0 < (graphA o).price.val i := by
  rw [residualProblem_aux_arcEq,residualProblem_aux_weights]
  exact add_pos_of_nonneg_of_pos
    (mul_nonneg (residualProblem_aux_power_pos o).le (residualProblem_aux_nonneg _ _))
    (pow_pos (Nat.cast_pos.mpr (residualProblem_aux_base_pos _)) _)

private theorem residualProblem_aux_rowNonneg (j : Fin k) (i : Fin ((graphA o).table j).size) :
    0 ≤ (((graphA o).table j).row i).c := by
  obtain ⟨c,hc⟩ := residualProblem_aux_tableEq o j i
  change 0 ≤ ((tabA o j).row i).c
  rw [hc]
  positivity

private theorem residualProblem_aux_choiceNonneg {Y : TableAssignment G (e+e) k}
    (h : ResidualFlow (graphA o) Y) (j : Fin k) : 0 ≤ Y.c j := by
  obtain ⟨i,hi⟩ := h.2.2.2 j
  simpa only [hi] using residualProblem_aux_rowNonneg o j i

private theorem residualProblem_aux_totalNonneg {Y : TableAssignment G (e+e) k}
    (h : ResidualFlow (graphA o) Y) : 0 ≤ (graphA o).cost Y := by
  exact add_nonneg (sum_nonneg fun i _ ↦ zsmul_nonneg (residualProblem_aux_positive o i).le
    (show 0 ≤ Y.x i from h.2.1 i))
    (sum_nonneg fun j _ ↦ residualProblem_aux_choiceNonneg o h j)

private theorem residualProblem_aux_empty :
    ResidualFlow (graphA o) ⟨0,0,0,0⟩ := by
  refine ⟨⟨rfl,?_⟩,le_rfl,residualProblem_aux_capNonneg o,residualProblem_aux_zero o⟩
  ext v
  simp [ArcEndpoints.outflow,contribution]

private theorem residualProblem_aux_zeroCase
    (hs : Function.Injective (fun ji : Fin k × Fin 3 ↦ P.terminals ji.1 ji.2))
    {Y : TableAssignment G (e+e) k} (hy : ResidualFlow (graphA o) Y)
    (hc : (graphA o).cost Y = 0) :
    Y.x = 0 ∧ Y.q = 0 ∧ ∀ j, Y.c j = 0 := by
  have hn := residualProblem_aux_empty o
  have hx : Y.x = 0 := residualProblem_aux_unique rfl (residualProblem_aux_digits o) hy.2 hn.2
    (by rw [hc]; simp [TableGraph.cost,IP.evaluate])
  have hq : Y.q = 0 := residualProblem_aux_trace (P := graphA o) hs
    (x := 0) (by rw [← hx]; exact hy.1.2) hn.1.2
  have hz : ∑ j, Y.c j = 0 := by simpa [TableGraph.cost,hx,IP.evaluate] using hc
  have hh := (sum_eq_zero_iff_of_nonneg (s := univ) (f := Y.c)
    (fun j _ ↦ residualProblem_aux_choiceNonneg o hy j)).mp hz
  exact ⟨hx,hq,fun j ↦ hh j (mem_univ j)⟩

private theorem residualProblem_aux_testCorrect
    (hs : Function.Injective (fun ji : Fin k × Fin 3 ↦ P.terminals ji.1 ji.2)) :
    match testA (graphA o) with
    | none => ∀ Y, Labelled (graphA o) (.inl 0) 0 Y → 0 < (graphA o).cost Y
    | some Y => Labelled (graphA o) (.inl 0) 0 Y ∧ (graphA o).cost Y = 0 := by
  let R := graphA o
  have hr := (poolA R).records_best k le_rfl R.target
  change (match testA R with
    | none => ∀ Y, Labelled R (.inl 0) 0 Y → 0 < R.cost Y
    | some Y => Labelled R (.inl 0) 0 Y ∧ R.cost Y = 0)
  unfold residualProblem_aux_testZero
  cases he : (poolA R).records k R.target <;> rw [he] at hr
  · intro Y hy
    by_contra! hle
    obtain ⟨hx,hq,hc⟩ := residualProblem_aux_zeroCase o hs hy.1
      (hle.antisymm (residualProblem_aux_totalNonneg o hy.1))
    have h (j) : ∃ i, rowA R j i = ⟨0,Y.h j,0⟩ := by
      obtain ⟨l,hl⟩ := hy.1.2.2.2 j
      obtain ⟨i,hi⟩ := residualProblem_aux_available R j l
      exact ⟨i,by rw [hi,hl,hq,hc j]; rfl⟩
    choose a ha using h
    refine hr (fun j ↦ some (a j)) ⟨Pool.Prefix.full_iff.mpr fun j ↦ ⟨a j,rfl,?_⟩,?_⟩
    · simp [residualProblem_aux_poolZero,ha]
    · have hy' : totalLabel R Y = R.target := hy.2
      simpa [Plan.sum,totalLabel,residualProblem_aux_poolZero,ha,hx,IP.evaluate] using hy'
  · rename_i X
    have hz := residualProblem_aux_empty o
    refine ⟨⟨⟨hz.1,hz.2.1,hz.2.2.1,fun j ↦ ?_⟩,?_⟩,?_⟩
    · obtain ⟨i,hi,ha⟩ := hr.1.1.used j j.isLt
      have hq : (rowA R j i).q = 0 ∧ (rowA R j i).c = 0 := of_decide_eq_true ha
      change (R.table j).offers 0 ((fromA R X).h j) 0
      refine ⟨residualProblem_aux_crop _ i.val,?_⟩
      change rowA R j i = _
      simp [residualProblem_aux_zeroAssignment,hi,residualProblem_aux_poolZero,← hq.1,← hq.2]
    · simpa [Plan.sum,totalLabel,residualProblem_aux_zeroAssignment,IP.evaluate] using hr.1.2
    · simp [TableGraph.cost,residualProblem_aux_zeroAssignment,IP.evaluate]

private theorem residualProblem_aux_residual [Fintype G] (hv : P.Valid)
    (hs : Function.Injective (fun ji : Fin k × Fin 3 ↦ P.terminals ji.1 ji.2))
    (hg : 2 ≤ Fintype.card G) (hm : Fintype.card G ≤ m) (h : testA (graphA o) = none) :
    Residual (graphA o) m := by
  have he := residualProblem_aux_testCorrect o hs
  rw [h] at he
  refine ⟨hg,hm,residualProblem_aux_validGraph o hv,hs,rfl,residualProblem_aux_capNonneg o,
    residualProblem_aux_digits o,residualProblem_aux_positive o,
    fun j ↦ ⟨residualProblem_aux_zero o j,residualProblem_aux_rowNonneg o j⟩,
    fun Y hY ht ↦ he _ ⟨hY,ht⟩,fun X Y hx hy ↦
      ⟨residualProblem_aux_unique rfl (residualProblem_aux_digits o) hx.2 hy.2,fun hxy ↦ ?_⟩⟩
  exact residualProblem_aux_trace (P := graphA o) hs hx.1.2 (by rw [hxy]; exact hy.1.2)

end

section
open Graphic
local notation "rowsA" => residualProblem_aux_rows
local notation "poolA" => residualProblem_aux_poolZero
local notation "fromA" => residualProblem_aux_zeroAssignment
local notation "testA" => residualProblem_aux_testZero
local notation "startA" => residualProblem_aux_origin

variable {Ω : Type*} {E : Env Ω} {n e k m r : Ω → ℕ}
  {G : Ω → Type} [∀ u, AddCommGroup (G u)] {g : ∀ u, Fin (m u) ≃ G u}
  {P : ∀ u, TableGraph (G u) (n u) (e u) (k u)}
  {b : ∀ u, Vec ℤ (n u)} {o : ∀ u, startA (P u) (b u)}

private theorem residualProblem_aux_group
    (hg : SP E (fun u ↦ .fixedTable (g u))) :
    SP E (fun u ↦ .group (g u)) := by
  refine Run.both (P := fun _ _ ↦ True) (Q := fun _ _ ↦ True) ?_ hg
  let p := fun u i ↦ g u i = 0
  have he (u) : ∃ i, p u i := ⟨(g u).symm 0,Equiv.apply_symm_apply ..⟩
  refine (hg.len.selectIndex he ?_).congr fun u ↦ ?_
  swap
  · have h : g u (pick (he u)) = 0 := pick_spec (he u)
    rw [Value.element,← h,Equiv.symm_apply_apply]
  intro D k hi
  have z := ((hg.pull k).get (i := fun i ↦ i.2) hi).get (i := fun i ↦ i.2) hi
  exact (z.eq hi).iff fun i ↦ by simp [p,← Fin.ext_iff,Equiv.symm_apply_eq]

omit [∀ u, AddCommGroup (G u)] in
private theorem residualProblem_aux_same {x y : ∀ u, Vec ℤ (r u)}
    (hx : SP E (fun u ↦ .integerVector (x u))) (hy : SP E (fun u ↦ .integerVector (y u))) :
    SP E (fun u ↦ .bit (decide (x u = y u))) := by
  refine (hx.len.all (R := fun u i ↦ x u i = y u i) ?_).iff fun _ ↦ funext_iff.symm
  intro D l hi
  exact (((hx.pull l).entry hi).eqQ ((hy.pull l).entry hi)).iff fun _ ↦ by simp

omit [∀ u, AddCommGroup (G u)] in
private theorem residualProblem_aux_cropRun {i : Ω → ℕ} {C : ∀ u, Table (G u)}
    (hi : SP E (fun u ↦ .idx (i u))) (hc : SP E (fun u ↦ .idx (C u).size)) :
    SP E (fun u ↦ .idx (residualProblem_aux_crop (C u) (i u)).val) := by
  refine ((hi.lt hc).ite hi (.zero E)).congr fun u ↦ ?_
  unfold residualProblem_aux_crop
  split <;> rfl

private theorem residualProblem_aux_poolRun (hp : SP E (fun u ↦ (P u).input (g u))) :
    SP E (fun u ↦ .residualProblem_aux_pool (g u) (poolA (P u))) := by
  have ht := hp.snd.snd.snd
  have hr : SP E (fun u ↦ .idx (rowsA (P u))) :=
    ht.len.sumIdx fun _ l hj ↦ ((ht.pull l).get (i := fun j ↦ j.2) hj).snd.fst.len
  refine hr.both (ht.len.vec fun _ l hj ↦ (hr.pull l).vec fun D r hi ↦ ?_)
  have hm := (((ht.pull l).get (i := fun j ↦ j.2) hj).snd.pull r)
  let C := fun i : Steps (fun i : Steps k ↦ rowsA (P i.1)) ↦ (P i.1.1).table i.1.2
  let a := fun i : Steps (fun i : Steps k ↦ rowsA (P i.1)) ↦ residualProblem_aux_crop (C i) i.2.val
  have ix := residualProblem_aux_cropRun (C := C) hi hm.fst.len
  have row := hm.fst.get (i := a) ix
  have price := hm.snd.fractionValues.entry (j := a) ix
  have hq := residualProblem_aux_same row.fst (Run.const D 3).zeroHeights
  have hc := price.eqQ (Run.zeroQ D)
  exact ((hq.conj hc).both (row.snd.both (Run.zeroQ D))).congr fun i ↦ by
    simp only [residualProblem_aux_poolZero,residualProblem_aux_row,C,a,TableGraph.displayed]
    rfl

private theorem residualProblem_aux_planRun
    {X : ∀ u, Plan (k u) (rowsA (P u))}
    (hp : SP E (fun u ↦ (P u).input (g u)))
    (hm : SP E (fun u ↦ .residualProblem_aux_pool (g u) (poolA (P u))))
    (hx : SP E (fun u ↦ .residualProblem_aux_plan (X u))) :
    SP E (fun u ↦ flowOutput (g u) (fromA (P u) (X u))) := by
  have ht := residualProblem_aux_group hp.snd.fst.fst
  refine hp.snd.snd.fst.fst.len.zeroHeights.both
    ((hx.len.vec fun D _ _ ↦ (Run.const D 3).zeroHeights).both
      (hx.len.vec fun F l hj ↦ ?_))
  exact (ht.pull l).residualProblem_aux_planLabel (hm.pull l) hj
    ((hx.pull l).get (i := fun i ↦ i.2) hj)

private def residualProblem_aux_option {G : Type} {e k m : ℕ} (g : Fin m ≃ G)
    (y : Option (TableAssignment G e k)) :=
  Value.pair (.bit y.isSome) ((y.map (flowOutput g)).getD (.bit false))

private theorem residualProblem_aux_testRun (hp : SP E (fun u ↦ (P u).input (g u))) :
    SP E (fun u ↦ residualProblem_aux_option (g u) (testA (P u))) := by
  let t := fun u ↦ (poolA (P u)).records (k u) (P u).target
  have hg := residualProblem_aux_group hp.snd.fst.fst
  have hm := residualProblem_aux_poolRun hp
  have hr : SP E (fun u ↦ .residualProblem_aux_optionalPlan (t u)) :=
    (hg.residualProblem_aux_poolRecords hm).residualProblem_aux_readRecord hp.snd.fst.snd.snd
  refine hr.fst.holds.branchOn ?_ ?_
  · intro D l
    have hx := residualProblem_aux_planRun (hp.pull l) (hm.pull l) (hr.snd.pull l)
    refine ((Run.yes D).both hx).congr fun i ↦ ?_
    have he : t i.1 = some ((t i.1).getD Plan.blank) := by
      have ht := i.2
      cases hu : t i.1 <;> rw [hu] at ht
      · contradiction
      · rfl
    change _ = residualProblem_aux_option (g i.1) ((t i.1).map (fromA (P i.1)))
    rw [he]; rfl
  · intro D _
    refine ((Run.no D).both (Run.no D)).congr fun i ↦ ?_
    change _ = residualProblem_aux_option (g i.1) ((t i.1).map (fromA (P i.1)))
    rw [Option.not_isSome_iff_eq_none.mp i.2]; rfl

end

section
open Graphic
local notation "startA" => residualProblem_aux_origin
local notation "privA" => residualProblem_aux_private

variable {Ω : Type*} {E : Env Ω} {n e k m r : Ω → ℕ}
  {G : Ω → Type} [∀ u, AddCommGroup (G u)] {g : ∀ u, Fin (m u) ≃ G u}
  {P : ∀ u, TableGraph (G u) (n u) (e u) (k u)}
  {b : ∀ u, Vec ℤ (n u)} {o : ∀ u, startA (P u) (b u)}

private theorem residualProblem_aux_both {x y : Ω → Value} (hx : SP E x) (hy : SP E y) :
    SP E (fun u ↦ .pair (x u) (y u)) := hx.both hy

private theorem residualProblem_aux_ends (hn : SP E (fun u ↦ .idx (n u))) (hk : SP E (fun u ↦ .idx (k u))) :
    SP E (fun u ↦ .vec (k u) fun j ↦ .vec 3 fun i ↦ .idx ((Grid.pack j i).natAdd (n u))) := by
  refine hk.vec fun D l hj ↦ (Run.const D 3).vec fun F r hi ↦ ?_
  exact (hn.pull (r.trans l)).add ((Run.const F 3).packIndex (hj.pull r) hi)

private theorem residualProblem_aux_privateArcs (hp : SP E (fun u ↦ (P u).input (g u))) :
    SP E (fun u ↦ .vec (e u+k u*3) fun i ↦
      .endpoints ((privA (P u)).D.tail i,(privA (P u)).D.head i)) := by
  have ht := hp.snd.snd.snd
  have he := residualProblem_aux_ends hp.fst ht.len
  have hd := hp.snd.snd.fst.fst
  refine (hd.appendArray
    ((ht.len.vec (x := fun u j ↦ .vec 3 fun i ↦
      .pair (.idx ((P u).terminals j i)) (.idx ((Grid.pack j i).natAdd (n u))))
      fun D l hj ↦ (Run.const D 3).vec fun _ r hi ↦ ?_).gridBlock
        (Run.const E 3))).congr fun u ↦ congrArg (Value.vec _) ?_
  · exact ((((ht.pull l).get hj).fst.pull r).get hi).both
      ((((he.pull l).get hj).pull r).get hi)
  · funext i
    induction i using Fin.addCases <;>
      simp [residualProblem_aux_private,Grid.flat,Value.endpoints]

private theorem residualProblem_aux_privateBox (hp : SP E (fun u ↦ (P u).input (g u))) :
    SP E (fun u ↦ .pair (.integerVector (privA (P u)).lo) (.integerVector (privA (P u)).hi)) := by
  have ht := hp.snd.snd.snd
  have hl := hp.snd.snd.fst.snd.fst
  refine residualProblem_aux_both (hl.fst.joinIntegers (Run.const E 3)
    (ht.len.vec fun D l hj ↦ (Run.const D 3).vector fun F r hi ↦ ?_))
    (hl.snd.joinIntegers (Run.const E 3)
      (ht.len.vec fun D l hj ↦ (Run.const D 3).vector fun F r hi ↦ ?_))
  · have hm := (((ht.pull l).get hj).snd.fst.pull r)
    refine Run.infInt (hm.len.vector fun _ p ha ↦ ?_)
      (fun i ↦ residualProblem_aux_nonempty ((P i.1.1).table i.1.2))
    exact (((hm.pull p).get ha).fst.entry (hi.pull p))
  · have hm := (((ht.pull l).get hj).snd.fst.pull r)
    refine Run.supInt (hm.len.vector fun _ p ha ↦ ?_)
      (fun i ↦ residualProblem_aux_nonempty ((P i.1.1).table i.1.2))
    exact (((hm.pull p).get ha).fst.entry (hi.pull p))

private theorem residualProblem_aux_privateCosts (hp : SP E (fun u ↦ (P u).input (g u))) :
    SP E (fun u ↦ .fractions (privA (P u)).price) := by
  have hk := hp.snd.snd.snd.len
  have hc := hp.snd.snd.fst.snd.snd
  refine residualProblem_aux_both (hc.fst.joinIntegers (Run.const E 3)
    (hk.vec fun D _ _ ↦ (Run.const D 3).zeroHeights)) ?_
  exact Run.joinGrid (f := fun _ (a : ℕ) ↦ .rat a)
    (x := fun u ↦ (P u).price.den) (q := fun u (_ : Fin (k u)) (_ : Fin 3) ↦ 1)
    hc.snd (Run.const E 3) (hk.vec fun D _ _ ↦ (Run.const D 3).vec fun F _ _ ↦
      (Run.oneQ F).congr fun _ ↦ by simp)

private theorem residualProblem_aux_privateRun (hp : SP E (fun u ↦ (P u).input (g u)))
    (hb : SP E (fun u ↦ .integerVector (b u))) :
    SP E (fun u ↦ .pair ((privA (P u)).input (g u)) (.integerVector (Fin.append (b u) (0 : Vec ℤ (k u*3))))) := by
  have ht := hp.snd.snd.snd
  have he := residualProblem_aux_ends hp.fst ht.len
  have hg := hp.snd.fst
  have hz := (residualProblem_aux_group hg.fst).fst
  have hlabels : SP E (fun u ↦ .labels (g u) (privA (P u)).D.gain) :=
    Run.joinGrid (f := fun u ↦ .element (g u))
      (x := fun u ↦ (P u).D.gain) (q := fun u (_ : Fin (k u)) (_ : Fin 3) ↦ 0)
      hg.snd.fst (Run.const E 3) (ht.len.vec fun D l _ ↦
        (Run.const D 3).vec fun _ r _ ↦ hz.pull (r.trans l))
  have hs := ht.len.mul (Run.const E 3)
  exact ((hp.fst.add hs).both ((hg.fst.both (hlabels.both hg.snd.snd)).both
    (((residualProblem_aux_privateArcs hp).both
      ((residualProblem_aux_privateBox hp).both (residualProblem_aux_privateCosts hp))).both
        (ht.len.vec fun _ l hj ↦ ((he.pull l).get hj).both ((ht.pull l).get hj).snd)))).both
          (hb.appendHeights hs.zeroHeights)

end

section
open Graphic
local notation "startA" => residualProblem_aux_origin
local notation "backA" => residualProblem_aux_rebuild

variable {Ω : Type*} {E : Env Ω} {n e k m r : Ω → ℕ}
  {G : Ω → Type} [∀ u, AddCommGroup (G u)] {g : ∀ u, Fin (m u) ≃ G u}
  {P : ∀ u, TableGraph (G u) (n u) (e u) (k u)}
  {b : ∀ u, Vec ℤ (n u)} {o : ∀ u, startA (P u) (b u)}

private theorem residualProblem_aux_total {Y : ∀ u, TableAssignment (G u) (e u) (k u)}
    (hp : SP E (fun u ↦ (P u).input (g u)))
    (hy : SP E (fun u ↦ flowOutput (g u) (Y u))) (hs : ∀ u, E.oracle u = silent) :
    ISP E (fun u ↦ .element (g u) (totalLabel (P u) (Y u))) := by
  let L := fun u ↦ (⟨m u,G u,inferInstance,g u,(P u).D.gain,(P u).target⟩ :
    GroupSFM.Labelling (e u))
  have he : SP E (fun u ↦ (L u).input) := hp.snd.fst
  have ht := residualProblem_aux_group hp.snd.fst.fst
  have hh := ht.labelSum hy.snd.snd hy.snd.snd.len.univ
  exact (he.evaluateZ hy.fst hs).share hs fun D l hx ↦
    ((ht.pull l).plus hx (hh.pull l)).integer (l.silent hs)

private theorem residualProblem_aux_entryPrice {Y : ∀ u, TableAssignment (G u) (e u) (k u)}
    (hp : SP E (fun u ↦ (P u).input (g u)))
    (hy : SP E (fun u ↦ flowOutput (g u) (Y u)))
    (h : ∀ u, (P u).Choices (Y u)) : SP E (fun u ↦ .rats (Y u).c) := by
  have ht := hp.snd.snd.snd
  refine ht.len.vector fun D l hj ↦ ?_
  let C := fun i : Steps k ↦ (P i.1).table i.2
  let a := fun i : Steps k ↦ (Y i.1).q i.2
  let b := fun i : Steps k ↦ (Y i.1).h i.2
  let R := fun (i : Steps k) j ↦ ((C i).row j).q = a i ∧ ((C i).row j).h = b i
  have ex (i) : ∃ j, R i j := by
    obtain ⟨j,hj⟩ := (h i.1).2.2 i.2
    exact ⟨j,by simp [R,C,a,b,hj]⟩
  have hm := ((ht.pull l).get (i := fun i ↦ i.2) hj).snd
  have ha := (hy.snd.fst.pull l).get (i := fun i ↦ i.2) hj
  have hb := (hy.snd.snd.pull l).get (i := fun i ↦ i.2) hj
  have hi : SP D (fun i ↦ .idx (pick (ex i))) := by
    refine hm.fst.len.selectIndex (R := R) ex fun F r hi ↦ ?_
    have hr := (hm.fst.pull r).get (i := fun i ↦ i.2) hi
    exact (residualProblem_aux_same hr.fst (ha.pull r)).conj
      (hr.snd.elementEq (hb.pull r))
  refine (hm.snd.fractionValues.entry (j := fun i ↦ pick (ex i)) hi).congr fun i ↦ ?_
  obtain ⟨j,hj⟩ := (h i.1).2.2 i.2
  have hc : pick (ex i) = j := (C i).distinct (by
    change (((C i).row _).q,((C i).row _).h) = _
    have hh := pick_spec (ex i)
    simp only [C,hj]
    exact Prod.ext hh.1 hh.2)
  rw [TableGraph.displayed,hc,hj]

private theorem residualProblem_aux_subVec {x y : ∀ u, Vec ℤ (e u)}
    (hx : SP E (fun u ↦ .heights (x u))) (hy : SP E (fun u ↦ .heights (y u))) :
    SP E (fun u ↦ .heights (x u - y u)) := by
  refine hx.len.vector fun _ l hi ↦ ?_
  exact (((hx.pull l).entry hi).subQ ((hy.pull l).entry hi)).congr fun _ ↦ by simp

private theorem residualProblem_aux_netRun {x : ∀ u, Vec ℤ (e u+e u)}
    (hx : SP E (fun u ↦ .heights (x u))) (he : SP E (fun u ↦ .idx (e u))) :
    SP E (fun u ↦ .heights (residualProblem_aux_net (x u))) := by
  refine residualProblem_aux_subVec (he.vector fun _ l hi ↦ ?_)
    (he.vector fun _ l hi ↦ ?_)
  · exact (hx.pull l).entry (j := fun i : Steps e ↦ i.2.castAdd (e i.1)) hi
  · exact (hx.pull l).entry (j := fun i : Steps e ↦ i.2.natAdd (e i.1)) ((he.pull l).add hi)

private theorem residualProblem_aux_backRun
    {Y : ∀ u, TableAssignment (G u) (e u+e u) (k u)}
    (hp : SP E (fun u ↦ .fixedTable (g u)))
    (hx : SP E (fun u ↦ flowOutput (g u) (o u).X))
    (hy : SP E (fun u ↦ flowOutput (g u) (Y u))) :
    SP E (fun u ↦ flowOutput (g u) (backA (o u) (Y u))) := by
  have hg := residualProblem_aux_group hp
  refine (hx.fst.addHeights (residualProblem_aux_netRun hy.fst hx.fst.len)).both
    ((hx.snd.fst.len.vec fun _ l hj ↦ ?_).both (hx.snd.snd.len.vec fun _ l hj ↦ ?_))
  · exact ((hy.snd.fst.pull l).get hj).addHeights ((hx.snd.fst.pull l).get hj)
  · exact (hg.pull l).plus ((hy.snd.snd.pull l).get hj) ((hx.snd.snd.pull l).get hj)

end

section
open Graphic
local notation "startA" => residualProblem_aux_origin
local notation "graphA" => residualProblem_aux_graph

local notation "rateA" => residualProblem_aux_rate
local notation "fA" => residualProblem_aux_factor
local notation "joinA" => residualProblem_aux_join
local notation "baseA" => residualProblem_aux_base
local notation "capA" => residualProblem_aux_cap
local notation "wA" => residualProblem_aux_power

variable {Ω : Type*} {E : Env Ω} {n e k m r : Ω → ℕ}
  {G : Ω → Type} [∀ u, AddCommGroup (G u)] {g : ∀ u, Fin (m u) ≃ G u}
  {P : ∀ u, TableGraph (G u) (n u) (e u) (k u)}
  {b : ∀ u, Vec ℤ (n u)} {o : ∀ u, startA (P u) (b u)}

private theorem residualProblem_aux_integerDisplay {v : ∀ u, Fractions (e u)}
    (h : SP E (fun u ↦ .rats (v u).val)) (hv : ∀ u i, (v u).den i = 1) :
    SP E (fun u ↦ .fractions (v u)) := by
  refine residualProblem_aux_both (h.congr fun u ↦ ?_)
    (h.len.vector fun D _ _ ↦ (Run.oneQ D).congr fun i ↦ ?_)
  · apply congrArg Value.rats; funext i; simp [Fractions.val,hv]
  · simp [hv]

private theorem residualProblem_aux_factorRun (hp : SP E (fun u ↦ (P u).input (g u)))
    (hv : SP E (fun u ↦ .fractions (o u).p)) :
    SP E (fun u ↦ .rat (fA (P u) (o u).p)) := by
  have ht := hp.snd.snd.snd
  have hf := ht.len.prodQ (x := fun u j ↦ (Certificates.factor ((P u).prices j) : ℚ))
    fun _ l hj ↦ Certificates.factors (((ht.pull l).get hj).snd.snd)
  exact (((Certificates.factors hp.snd.snd.fst.snd.snd).mulQ (Certificates.factors hv)).mulQ
    hf).congr fun u ↦ by simp [residualProblem_aux_factor]

private theorem residualProblem_aux_capRun (hp : SP E (fun u ↦ (P u).input (g u)))
    (hx : SP E (fun u ↦ flowOutput (g u) (o u).X)) :
    SP E (fun u ↦ .heights (capA (o u))) := by
  have hb := hp.snd.snd.fst.snd.fst
  exact (residualProblem_aux_subVec hb.snd hx.fst).appendHeights
    (residualProblem_aux_subVec hx.fst hb.fst)

omit [∀ u, AddCommGroup (G u)] in
private theorem residualProblem_aux_baseRun (hc : SP E (fun u ↦ .heights (capA (o u)))) :
    SP E (fun u ↦ .rat (baseA (capA (o u)))) := by
  refine (((Run.oneQ E).addQ (Run.oneQ E)).addQ hc.sumQArray).congr fun u ↦ ?_
  rw [residualProblem_aux_castBase (residualProblem_aux_capNonneg _)]
  norm_num

private theorem residualProblem_aux_powerRun (hp : SP E (fun u ↦ (P u).input (g u)))
    (hx : SP E (fun u ↦ flowOutput (g u) (o u).X)) (hv : SP E (fun u ↦ .fractions (o u).p)) :
    SP E (fun u ↦ .rat (wA (o u))) := by
  have hb := residualProblem_aux_capRun (o := o) hp hx
  exact ((residualProblem_aux_baseRun hb).powQ hb.len).mulQ
    (residualProblem_aux_factorRun (o := o) hp hv)

private theorem residualProblem_aux_ratesRun (hp : SP E (fun u ↦ (P u).input (g u)))
    (hv : SP E (fun u ↦ .fractions (o u).p)) :
    SP E (fun u ↦ .rats (rateA (P u) (o u).p.val)) := by
  have he := hp.snd.snd.fst.fst
  have hc := hp.snd.snd.fst.snd.snd.fractionValues
  refine he.len.vector fun _ l hi ↦ ?_
  have ha := (he.pull l).get (i := fun i ↦ i.2) hi
  have p := hv.fractionValues.pull l
  exact ((hc.pull l).entry hi).subQ ((p.entry ha.fst).subQ (p.entry ha.snd))

private theorem residualProblem_aux_arcRun (hp : SP E (fun u ↦ (P u).input (g u)))
    (hx : SP E (fun u ↦ flowOutput (g u) (o u).X)) (hv : SP E (fun u ↦ .fractions (o u).p)) :
    SP E (fun u ↦ .fractions (graphA (o u)).price) := by
  have hr := residualProblem_aux_ratesRun (o := o) hp hv
  have ht : SP E (fun u ↦ .rats
      (residualProblem_aux_prices (rateA (P u) (o u).p.val))) := by
    have pos := hr.len.vector (x := fun u i ↦ max (rateA (P u) (o u).p.val i) 0)
      fun D l hi ↦ ((hr.pull l).entry hi).maxQ (Run.zeroQ D)
    have neg := hr.len.vector (x := fun u i ↦ max (-rateA (P u) (o u).p.val i) 0)
      fun D l hi ↦ ((hr.pull l).entry hi).negQ.maxQ (Run.zeroQ D)
    refine (pos.appendArray neg).congr fun u ↦ congrArg (Value.vec _) ?_
    funext i
    induction i using Fin.addCases <;> simp only [residualProblem_aux_prices,residualProblem_aux_join,Fin.append_left,Fin.append_right]
  have hw := residualProblem_aux_powerRun (o := o) hp hx hv
  have hb := residualProblem_aux_baseRun (residualProblem_aux_capRun (o := o) hp hx)
  refine residualProblem_aux_integerDisplay (ht.len.vector fun _ l hi ↦ ?_) (fun _ _ ↦ rfl)
  exact (((hw.pull l).mulQ ((ht.pull l).entry hi)).addQ ((hb.pull l).powQ hi)).congr
    fun i ↦ by rw [residualProblem_aux_arcEq]; rfl

private theorem residualProblem_aux_endsRun (hp : SP E (fun u ↦ (P u).input (g u))) :
    SP E (fun u ↦ .vec (e u+e u) fun i ↦ .endpoints
      (joinA (P u).D.tail (P u).D.head i, joinA (P u).D.head (P u).D.tail i)) := by
  have he := hp.snd.snd.fst.fst
  have hr := he.len.vec (x := fun u i ↦ .endpoints ((P u).D.head i,(P u).D.tail i))
    fun _ l hi ↦ by
      have t := (he.pull l).get (i := fun i ↦ i.2) hi
      exact t.snd.both t.fst
  refine (he.appendArray hr).congr fun u ↦ congrArg (Value.vec _) ?_
  funext i
  induction i using Fin.addCases <;> simp only [residualProblem_aux_join,Fin.append_left,Fin.append_right]

private theorem residualProblem_aux_gainsRun (hp : SP E (fun u ↦ (P u).input (g u))) :
    SP E (fun u ↦ .labels (g u) (joinA (P u).D.gain (-(P u).D.gain))) := by
  have hg := residualProblem_aux_group hp.snd.fst.fst
  have he := hp.snd.fst.snd.fst
  have hr := he.len.vec (x := fun u i ↦ .element (g u) (-(P u).D.gain i))
    fun _ l hi ↦ by
      exact ((hg.pull l).groupSub (hg.fst.pull l) ((he.pull l).get hi)).congr fun _ ↦ by simp
  refine (he.appendArray hr).congr fun u ↦ congrArg (Value.vec _) ?_
  funext i
  induction i using Fin.addCases <;> simp only [residualProblem_aux_join,Value.element,Value.groupIndex,Fin.append_left,Fin.append_right,Pi.neg_apply]

end

section
open Graphic
local notation "startA" => residualProblem_aux_origin
local notation "graphA" => residualProblem_aux_graph

variable {Ω : Type*} {E : Env Ω} {n e k m r : Ω → ℕ}
  {G : Ω → Type} [∀ u, AddCommGroup (G u)] {g : ∀ u, Fin (m u) ≃ G u}
  {P : ∀ u, TableGraph (G u) (n u) (e u) (k u)}
  {b : ∀ u, Vec ℤ (n u)} {o : ∀ u, startA (P u) (b u)}

private theorem residualProblem_aux_tableRun (hp : SP E (fun u ↦ (P u).input (g u)))
    (hx : SP E (fun u ↦ flowOutput (g u) (o u).X)) (hv : SP E (fun u ↦ .fractions (o u).p)) :
    SP E (fun u ↦ .vec (k u) ((graphA (o u)).tableInput (g u))) := by
  have hgroup := residualProblem_aux_group hp.snd.fst.fst
  have he := residualProblem_aux_entryPrice hp hx fun u ↦ (o u).feasible.2
  have hw := residualProblem_aux_powerRun (o := o) hp hx hv
  have ht := hp.snd.snd.snd
  refine ht.len.vec fun D l hj ↦ ?_
  have hm := (ht.pull l).get (i := fun i ↦ i.2) hj
  have hq := (hx.snd.fst.pull l).get (i := fun i ↦ i.2) hj
  have hh := (hx.snd.snd.pull l).get (i := fun i ↦ i.2) hj
  have hc := (he.pull l).entry hj
  have hπ : SP D (fun i ↦ .rats fun a ↦
      (o i.1).p.val ((P i.1).terminals i.2 a)) := by
    refine (Run.const D 3).vector fun _ r hi ↦ ?_
    exact (hv.fractionValues.pull (r.trans l)).entry ((hm.fst.pull r).get hi)
  refine hm.fst.both (residualProblem_aux_both (hm.snd.fst.len.vec fun _ r hi ↦ ?_)
    (residualProblem_aux_integerDisplay (hm.snd.fst.len.vector fun _ r hi ↦ ?_)
      (fun _ _ ↦ rfl)))
  · have hr := (hm.snd.fst.pull r).get (i := fun i ↦ i.2) hi
    exact (residualProblem_aux_subVec hr.fst (hq.pull r)).both
      ((hgroup.pull (r.trans l)).groupSub hr.snd (hh.pull r))
  · have hr := (hm.snd.fst.pull r).get (i := fun i ↦ i.2) hi
    have hp' := (hm.snd.snd.fractionValues.pull r).entry hi
    have hd := residualProblem_aux_subVec hr.fst (hq.pull r)
    exact ((hw.pull (r.trans l)).mulQ ((hp'.subQ (hc.pull r)).subQ
      ((hπ.pull r).dot hd))).congr fun i ↦ by
        rw [TableGraph.displayed]
        exact congrArg Value.rat ((graphA (o i.1.1)).displayed i.1.2 i.2).symm

private theorem residualProblem_aux_graphRun (hp : SP E (fun u ↦ (P u).input (g u)))
    (hx : SP E (fun u ↦ flowOutput (g u) (o u).X)) (hv : SP E (fun u ↦ .fractions (o u).p))
    (ht : SP E (fun u ↦ .element (g u) (totalLabel (P u) (o u).X))) :
    SP E (fun u ↦ (graphA (o u)).input (g u)) := by
  have hg := hp.snd.fst
  have hd := residualProblem_aux_capRun (o := o) hp hx
  have ha := (residualProblem_aux_group hg.fst).groupSub hg.snd.snd ht
  exact hp.fst.both ((hg.fst.both ((residualProblem_aux_gainsRun hp).both ha)).both
    (((residualProblem_aux_endsRun hp).both ((hd.len.zeroHeights.both hd).both
      (residualProblem_aux_arcRun (o := o) hp hx hv))).both
        (residualProblem_aux_tableRun (o := o) hp hx hv)))

private def residualProblem_aux_zeros (r : ℕ) : Fractions r := ⟨0,1,fun _ ↦ one_pos⟩

private theorem residualProblem_aux_priceRun {v : ∀ u, Fractions (n u)}
    (hv : SP E (fun u ↦ priceReply (v u)))
    (hn : SP E (fun u ↦ .idx (n u)))
    (h : ∀ u, (v u).val = 0 → v u = residualProblem_aux_zeros (n u)) :
    SP E (fun u ↦ .fractions (v u)) := by
  have htest : SP E (fun u ↦ .bit (decide ((v u).val = 0))) := by
    refine (hv.congr (y := fun u ↦ .pair (.bit (decide ((v u).val = 0)))
      (if (v u).val = 0 then .bit false else .fractions (v u))) ?_).fst
    intro u
    unfold priceReply; split <;> simp_all
  refine htest.branchOn ?_ ?_
  · intro D l
    have hz : SP D (fun i ↦ .fractions (residualProblem_aux_zeros (n i.1))) :=
      (hn.pull l).zeroHeights.both ((hn.pull l).vector fun F _ _ ↦
        (Run.oneQ F).congr fun _ ↦ by simp [residualProblem_aux_zeros])
    exact hz.congr fun i ↦ by rw [h i.1 i.2]
  · intro D l
    exact ((hv.pull l).congr (y := fun u ↦ .pair (.bit false) (.fractions (v u.1)))
      (fun u ↦ by rw [priceReply,ite_eq_right u.2])).snd

end

section
open Certificates
local notation "FlowData" => residualProblem_aux_input
attribute [local instance] residualProblem_aux_input.add residualProblem_aux_input.fin
local notation "dimA" => residualProblem_aux_dim
local notation "srcA" => residualProblem_aux_src
local notation "startA" => residualProblem_aux_origin
local notation "graphA" => residualProblem_aux_graph
local notation "backA" => residualProblem_aux_rebuild
local notation "privA" => residualProblem_aux_private
local notation "projectA" => residualProblem_aux_project
local notation "testA" => residualProblem_aux_testZero

private def residualProblem_aux_extended (u : FlowData) : FlowData :=
  ⟨u.G,u.n+u.k*3,u.e+u.k*3,u.k,u.g,privA u.P,Fin.append u.b 0⟩

local notation "extA" => residualProblem_aux_extended

private theorem residualProblem_aux_emptyInput (u : FlowData) (hu : u.k = 0) :
    srcA (extA u) = srcA u := by
  obtain @⟨G,_,_,n,e,k,g,P,b⟩ := u
  change k = 0 at hu
  subst k
  have hf {α : Type} {a : ℕ} (x : Fin a → α) (y : Fin 0 → α) : Fin.append x y = x := by
    funext i
    exact Fin.append_left x y i
  have hj {α : Type} {a : ℕ} (x : Fin a → α) (y : Fin 0 → Fin 3 → α) :
      Graphic.Grid.join x y = x := hf _ _
  have hzero (v : Fin 0 → Value) : Value.vec 0 v = .vec 0 (fun _ ↦ .bit true) :=
    congrArg (Value.vec 0) (Subsingleton.elim _ _)
  simp only [residualProblem_aux_src,residualProblem_aux_extended,TableGraph.input,
    residualProblem_aux_private,hj,hf,Value.fractions,hzero]
  rfl

private theorem residualProblem_aux_actCongr {Ω : Type*} {E : Env Ω} {x y : Ω → Value}
    (h : Act E x) (e : ∀ i, x i = y i) : Act E y := funext e ▸ h

private theorem residualProblem_aux_firstValue {Ω : Type*} {E : Env Ω} {r : Ω → ℕ}
    {f : ∀ u, Fin (r u) → Value} (h : Act E (fun u ↦ .vec (r u) (f u)))
    (hr : ∀ u, 0 < r u) :
    Act E (fun u ↦ f u ⟨0,hr u⟩) := by
  have z : Act E (fun _ ↦ .idx 0) :=
    (h.len.pair h.len).reg .sub .sub (fun _ ↦ by simp [WithLiterals.Prim.eval])
      (fun _ ↦ by simp [Prim.eval])
  exact (h.pair z).reg .get .get
    (fun i ↦ by simp [WithLiterals.Prim.eval,hr i])
    (fun i ↦ by simp [Prim.eval,hr i])

private theorem residualProblem_aux_before :
    ∃ (prep : ICode) (c d : ℕ), ∀ i : FlowData,
      Runs prep c d (dimA i) (srcA i) (fun y ↦ y = srcA (extA i)) := by
  let E := make dimA srcA residualProblem_aux_words
  have h : Act E (fun i ↦ .pair (i.P.input i.g) (.integerVector i.b)) := Act.arg E rfl
  have prep : Act E (fun i ↦ srcA (extA i)) := by
    apply h.fst.snd.snd.snd.len.byZero
    · let D := E.on fun i ↦ i.k = 0
      have h' : Act D (fun i ↦ srcA i.1) := Act.arg D rfl
      exact residualProblem_aux_actCongr h' fun i ↦ (residualProblem_aux_emptyInput i.1 i.2).symm
    · let D := E.on fun i ↦ ¬ i.k = 0
      have h' : Act D (fun i ↦ .pair (i.1.P.input i.1.g) (.integerVector i.1.b)) :=
        Act.arg D rfl
      have hw := (residualProblem_aux_firstValue h'.fst.snd.snd.snd
        (fun i ↦ Nat.pos_of_ne_zero i.2)).snd.snd
      have a : SP D (fun i ↦ .pair (i.1.P.input i.1.g) (.integerVector i.1.b)) := Run.arg D
      exact Act.begin (fun _ ↦ rfl) h' hw (fun i ↦ (i.1.P.table _).nonempty)
        (residualProblem_aux_privateRun a.fst a.snd)
  exact prep.finish (accept := fun (u : FlowData) y ↦ y = srcA (extA u)) (fun _ ↦ rfl)

private abbrev residualProblem_aux_at (i : FlowData) :=
  startA (privA i.P) (Fin.append i.b 0)

local notation "atA" => residualProblem_aux_at

private def residualProblem_aux_memory (i : FlowData) (o : atA i) :=
  Value.pair (.fractions (privA i.P).price) (flowOutput i.g o.X)

private def residualProblem_aux_recovered (i : FlowData) (o : atA i)
    (Y : Option (TableAssignment i.G ((i.e+i.k*3)+(i.e+i.k*3)) i.k)) :=
  residualProblem_aux_option i.g (Y.map fun y ↦ projectA (backA o y))

private def residualProblem_aux_send (i : FlowData) (o : atA i) : Value :=
  if i.e+i.k*3 = 0 then
    .pair (.bit true) (if i.P.target = 0 then withResult (flowOutput i.g (projectA o.X))
      else noResult)
  else match testA (graphA o) with
  | some Y => .pair (.bit true) (withResult (flowOutput i.g (projectA (backA o Y))))
  | none => .pair (.bit false) (.pair (residualProblem_aux_memory i o) ((graphA o).input i.g))

end

section
open Certificates
local notation "FlowData" => residualProblem_aux_input
attribute [local instance] residualProblem_aux_input.add residualProblem_aux_input.fin
local notation "srcA" => residualProblem_aux_src
local notation "backA" => residualProblem_aux_rebuild
local notation "projectA" => residualProblem_aux_project
local notation "atA" => residualProblem_aux_at
local notation "memA" => residualProblem_aux_memory
local notation "optA" => residualProblem_aux_option
local notation "recoverA" => residualProblem_aux_recovered

private abbrev residualProblem_aux_candidate (u : FlowData) :=
  TableAssignment u.G ((u.e+u.k*3)+(u.e+u.k*3)) u.k

local notation "candA" => residualProblem_aux_candidate

variable {Ω : Type*} {E : Env Ω} {r : Ω → FlowData} {o : ∀ u, atA (r u)}
  {Y : ∀ u, candA (r u)}

private theorem residualProblem_aux_recoverRun
    (hp : SP E (fun u ↦ srcA (r u)))
    (hx : SP E (fun u ↦ flowOutput (r u).g (o u).X))
    (hy : SP E (fun u ↦ flowOutput (r u).g (Y u))) :
    SP E (fun u ↦ flowOutput (r u).g (projectA (backA (o u) (Y u)))) := by
  have h := residualProblem_aux_backRun (o := o) (Y := Y) hp.fst.snd.fst.fst hx hy
  exact (h.fst.frontValues (k := fun u ↦ (r u).k)
    (s := fun _ ↦ 3) hp.fst.snd.snd.fst.fst.len).both h.snd

private theorem residualProblem_aux_open {V : ∀ u, Option (candA (r u))}
    (hv : SP E (fun u ↦ optA (r u).g (V u))) (h : ∀ u, (V u).isSome) :
    SP E (fun u ↦ flowOutput (r u).g ((V u).get (h u))) :=
  hv.snd.congr fun u ↦ Run.residualProblem_aux_mappedChoice _ (h u) _ _

private theorem residualProblem_aux_recoverOpt {V : ∀ u, Option (candA (r u))}
    (hp : SP E (fun u ↦ srcA (r u)))
    (hx : SP E (fun u ↦ flowOutput (r u).g (o u).X))
    (hv : SP E (fun u ↦ optA (r u).g (V u))) :
    SP E (fun u ↦ recoverA (r u) (o u) (V u)) := by
  refine hv.fst.holds.branchOn ?_ ?_
  · intro D l
    have hy := residualProblem_aux_open (E := D) (r := fun i ↦ r i.1)
      (V := fun i ↦ V i.1) (hv.pull l) fun i ↦ i.2
    have ht := residualProblem_aux_recoverRun (E := D) (r := fun i ↦ r i.1)
      (o := fun i ↦ o i.1) (hp.pull l) (hx.pull l) hy
    refine ((Run.yes D).both ht).congr fun i ↦ ?_
    unfold residualProblem_aux_recovered
    exact congrArg (fun t : Option (candA (r i.1)) ↦ optA (r i.1).g (t.map fun y ↦ projectA (backA (o i.1) y)))
      (Option.some_get i.2)
  · intro D _
    refine ((Run.no D).both (Run.no D)).congr fun i ↦ ?_
    rw [Option.not_isSome_iff_eq_none.mp i.2]; rfl

private structure residualProblem_aux_postData where
  i : FlowData
  x : atA i
  h : 0 < i.e+i.k*3
  y : Option (candA i)

private def residualProblem_aux_postSrc (i : FlowData) (x : atA i) (y : Option (candA i)) :=
  Value.pair (srcA i) (.pair (memA i x) (optA i.g y))

local notation "postSrcA" => residualProblem_aux_postSrc
local notation "DataA" => residualProblem_aux_postData

private theorem residualProblem_aux_post :
    ∃ (post : ICode) (c d : ℕ), ∀ (i : FlowData) (x : atA i), 0 < i.e+i.k*3 →
      ∀ y : Option (candA i), Runs post c d (postSrcA i x y).words (postSrcA i x y)
        (fun z ↦ z = recoverA i x y) := by
  let src := fun a : DataA ↦ postSrcA a.i a.x a.y
  let E := make (fun a ↦ (src a).words) src Small.base
  have act : Act E (fun a ↦ postSrcA a.i a.x a.y) := Act.arg E rfl
  have args : SP E (fun a ↦ postSrcA a.i a.x a.y) := Run.arg E
  have ha := residualProblem_aux_recoverOpt (E := E) (r := fun a ↦ a.i) (o := fun a ↦ a.x)
    (V := fun a ↦ a.y) args.fst args.snd.fst.snd args.snd.snd
  have hb := Act.begin (E := E) (fun _ ↦ rfl) act act.snd.fst.fst (fun a ↦ a.h) ha
  obtain ⟨q,d,b,hq⟩ := hb.finish (accept := fun (a : DataA) z ↦ z = recoverA a.i a.x a.y) (fun a ↦ rfl)
  exact ⟨q,d,b,fun i x h y ↦ hq ⟨i,x,h,y⟩⟩

end

section
open Certificates
local notation "FlowData" => residualProblem_aux_input
attribute [local instance] residualProblem_aux_input.add residualProblem_aux_input.fin
local notation "srcA" => residualProblem_aux_src
local notation "graphA" => residualProblem_aux_graph
local notation "testA" => residualProblem_aux_testZero
local notation "extA" => residualProblem_aux_extended
local notation "atA" => residualProblem_aux_at
local notation "ansA" => residualProblem_aux_send

private def residualProblem_aux_payload (u : FlowData) (x : atA u) (c : Fractions 1) :=
  Value.pair (flowOutput u.g x.X) (.pair (priceReply c) (priceReply x.p))

private def residualProblem_aux_afterSrc (u : FlowData) (w : Value) :=
  Value.pair (srcA u) (.pair (srcA (extA u)) w)

local notation "payloadA" => residualProblem_aux_payload
local notation "afterA" => residualProblem_aux_afterSrc

variable {Ω : Type*} {E : Env Ω} {r : Ω → FlowData} {o : ∀ u, atA (r u)}
  {c : Ω → Fractions 1}

private theorem residualProblem_aux_sendRun
    (ha : SP E (fun u ↦ afterA (r u) (withResult (payloadA (r u) (o u) (c u)))))
    (hp : SP E (fun u ↦ (graphA (o u)).input (r u).g))
    (hne : ∀ u, (r u).e+(r u).k*3 ≠ 0) : SP E (fun u ↦ ansA (r u) (o u)) := by
  have hx := ha.snd.snd.snd.fst
  have hv := residualProblem_aux_testRun hp
  refine hv.fst.holds.branchOn ?_ ?_
  · intro D l
    have hy := residualProblem_aux_open (E := D) (r := fun i ↦ r i.1)
      (V := fun i ↦ testA (graphA (o i.1))) (hv.pull l) fun i ↦ i.2
    have ht := residualProblem_aux_recoverRun (E := D) (r := fun i ↦ r i.1)
      (o := fun i ↦ o i.1) (ha.fst.pull l) (hx.pull l) hy
    refine ((Run.yes D).both ((Run.yes D).both ht)).congr fun i ↦ ?_
    simp only [residualProblem_aux_send,ite_eq_right (hne i.1)]
    conv_rhs => rw [← Option.some_get i.2]
    rfl
  · intro D l
    have hm := ha.snd.fst.fst.snd.snd.fst.snd.snd.both hx
    refine ((Run.no D).both ((hm.pull l).both (hp.pull l))).congr fun i ↦ ?_
    rw [residualProblem_aux_send,ite_eq_right (hne i.1),Option.not_isSome_iff_eq_none.mp i.2]
    rfl

private theorem residualProblem_aux_successRun
    (hs : ∀ u, E.oracle u = silent)
    (ha : SP E (fun u ↦ afterA (r u) (withResult (payloadA (r u) (o u) (c u)))))
    (h : ∀ u, (o u).p.val = 0 → (o u).p = residualProblem_aux_zeros ((r u).n+(r u).k*3))
    (hne : ∀ u, (r u).e+(r u).k*3 ≠ 0) : ISP E (fun u ↦ ansA (r u) (o u)) := by
  have hp := ha.snd.fst.fst
  have hx := ha.snd.snd.snd.fst
  have hv := residualProblem_aux_priceRun ha.snd.snd.snd.snd.snd hp.fst h
  refine (residualProblem_aux_total hp hx hs).share hs fun D l ht ↦ ?_
  have hg := residualProblem_aux_graphRun (o := o) (hp.pull l) (hx.pull l) (hv.pull l) ht
  exact (residualProblem_aux_sendRun (r := r) (o := o) (ha.pull l) hg hne).integer (l.silent hs)

end

section
open Certificates
local notation "FlowData" => residualProblem_aux_input
attribute [local instance] residualProblem_aux_input.add residualProblem_aux_input.fin
local notation "srcA" => residualProblem_aux_src
local notation "projectA" => residualProblem_aux_project
local notation "atA" => residualProblem_aux_at
local notation "ansA" => residualProblem_aux_send
local notation "payloadA" => residualProblem_aux_payload
local notation "afterA" => residualProblem_aux_afterSrc

private theorem residualProblem_aux_noArcs (u : FlowData) (o : atA u) (h : u.e+u.k*3 = 0) :
    flowOutput u.g o.X = flowOutput u.g (projectA o.X) := by
  obtain @⟨G,_,_,n,e,k,g,P,b⟩ := u
  change e+k*3 = 0 at h
  obtain ⟨rfl,rfl⟩ : e = 0 ∧ k = 0 := by omega
  rfl

private theorem residualProblem_aux_target {Ω : Type*} {E : Env Ω} {r : Ω → FlowData}
    (hp : Act E (fun u ↦ srcA (r u))) :
    Act E (fun u ↦ .bit (decide ((r u).P.target = 0))) := by
  let a := fun u ↦ (r u).g.symm (r u).P.target
  have ht : Act E (fun u ↦ .idx (a u).val) := hp.fst.snd.fst.snd.snd
  have hrow : Act E (fun u ↦ .vec (Fintype.card (r u).G) fun j ↦
      .groupIndex (r u).g ((r u).g (a u)+(r u).g j)) :=
    (hp.fst.snd.fst.fst.pair ht).reg .get .get
      (fun _ ↦ by simp [WithLiterals.Prim.eval,Value.fixedTable])
      (fun _ ↦ by simp [Prim.eval,Value.fixedTable])
  have hv : Act E (fun u ↦ .groupIndex (r u).g ((r u).g (a u)+(r u).g (a u))) :=
    (hrow.pair ht).reg .get .get (fun _ ↦ by simp [WithLiterals.Prim.eval])
      (fun _ ↦ by simp [Prim.eval])
  exact (hv.pair ht).reg .eq .eq
    (fun _ ↦ by simp [WithLiterals.Prim.eval,a,Value.groupIndex,← Fin.ext_iff])
    (fun _ ↦ by simp [Prim.eval,a,Value.groupIndex,← Fin.ext_iff])

private theorem residualProblem_aux_successAct {Ω : Type*} {E : Env Ω} {r : Ω → FlowData}
    {o : ∀ u, atA (r u)} {c : Ω → Fractions 1}
    (hs : ∀ u, E.oracle u = silent)
    (he : E.src = fun u ↦ afterA (r u) (withResult (payloadA (r u) (o u) (c u))))
    (h : ∀ u, (o u).p.val = 0 → (o u).p = residualProblem_aux_zeros ((r u).n+(r u).k*3)) :
    Act E (fun u ↦ ansA (r u) (o u)) := by
  have ha := Act.arg E he
  apply ha.snd.fst.fst.snd.snd.fst.fst.len.byZero
  · let D := E.on fun u ↦ (r u).e+(r u).k*3 = 0
    have hd : D.src = fun i ↦ afterA (r i.1)
        (withResult (payloadA (r i.1) (o i.1) (c i.1))) := funext fun i ↦ congrFun he i.1
    have t := Act.arg D hd
    obtain ⟨_,ht⟩ := residualProblem_aux_target (E := D) (r := fun i ↦ r i.1) t.fst
    apply Seed.Integral.split (E := D) (C := fun i ↦ (r i.1).P.target = 0) ht
    · let F := D.on fun i ↦ (r i.1).P.target = 0
      have hf := Act.arg F (funext fun i ↦ congrFun hd i.1)
      have yes := hf.fst.fst.fst.bool true
      exact residualProblem_aux_actCongr (yes.pair (yes.pair hf.snd.snd.snd.fst))
        fun i ↦ by rw [residualProblem_aux_send,ite_eq_left i.1.2,ite_eq_left i.2,
          residualProblem_aux_noArcs _ _ i.1.2]; rfl
    · let F := D.on fun i ↦ ¬ (r i.1).P.target = 0
      have hf := Act.arg F (funext fun i ↦ congrFun hd i.1)
      have flag := hf.fst.fst.fst.bool
      exact residualProblem_aux_actCongr ((flag true).pair ((flag false).pair (flag false)))
        fun i ↦ by rw [residualProblem_aux_send,ite_eq_left i.1.2,ite_eq_right i.2]; rfl
  · let D := E.on fun u ↦ ¬ (r u).e+(r u).k*3 = 0
    have hd : D.src = fun i ↦ afterA (r i.1)
        (withResult (payloadA (r i.1) (o i.1) (c i.1))) := funext fun i ↦ congrFun he i.1
    have t := Act.arg D hd
    have w := t.snd.fst.fst.snd.snd.fst.snd.snd
    refine Act.beginInteger (E := D) (hd.symm ▸ t) w (fun i ↦ Nat.pos_of_ne_zero i.2) ?_
    exact residualProblem_aux_successRun (E := D) (r := fun i ↦ r i.1)
      (o := fun i ↦ o i.1) (c := fun i ↦ c i.1) (fun i ↦ hs i.1)
      ((Run.arg D).congr fun i ↦ congrFun hd i) (fun i ↦ h i.1) (fun i ↦ i.2)

end

section
open Certificates
local notation "FlowData" => residualProblem_aux_input
attribute [local instance] residualProblem_aux_input.add residualProblem_aux_input.fin
local notation "privA" => residualProblem_aux_private
local notation "freeTrace" => residualProblem_aux_free
local notation "atA" => residualProblem_aux_at
local notation "ansA" => residualProblem_aux_send
local notation "payloadA" => residualProblem_aux_payload
local notation "afterA" => residualProblem_aux_afterSrc

private structure residualProblem_aux_reply where
  u : FlowData
  c : Fractions 1
  w : Option (atA u)
  normal : ∀ x, w = some x → x.p.val = 0 → x.p = residualProblem_aux_zeros (u.n+u.k*3)

local notation "replyA" => residualProblem_aux_reply

private def residualProblem_aux_incoming (z : replyA) :=
  afterA z.u (.pair (.bit z.w.isSome) ((z.w.map fun x ↦ payloadA z.u x z.c).getD (.bit false)))

private def residualProblem_aux_outgoing (z : replyA) :=
  (z.w.map (ansA z.u)).getD (.pair (.bit true) noResult)

local notation "inA" => residualProblem_aux_incoming
local notation "outA" => residualProblem_aux_outgoing

private theorem residualProblem_aux_after :
    ∃ (q : ICode) (d e : ℕ), ∀ z : replyA, Runs q d e (inA z).words (inA z)
      (fun y ↦ y = outA z) := by
  let E := make (fun z ↦ (inA z).words) inA Small.base
  have a : Act E (fun z ↦ inA z) := Act.arg E rfl
  have h : Act E outA := by
    have ht : Act E (fun z ↦ .bit (decide (z.w.isSome = true))) :=
      residualProblem_aux_actCongr a.snd.snd.fst fun z ↦ by simp
    obtain ⟨_,test⟩ := ht
    apply Seed.Integral.split (E := E) (C := fun z ↦ z.w.isSome = true) test
    · let D := E.on fun z ↦ z.w.isSome = true
      let r := fun i : {z : replyA // z.w.isSome = true} ↦ i.1.u
      let x := fun i : {z : replyA // z.w.isSome = true} ↦ i.1.w.get i.2
      have run := residualProblem_aux_successAct (E := D) (r := r) (o := x)
        (c := fun i ↦ i.1.c) (fun _ ↦ rfl) (by
          funext i
          change inA i.1 = _
          unfold residualProblem_aux_incoming
          rw [i.2,Run.residualProblem_aux_mappedChoice _ i.2]
          rfl) (fun i ↦ i.1.normal _ (Option.some_get i.2).symm)
      exact residualProblem_aux_actCongr run fun i ↦
        (Run.residualProblem_aux_mappedChoice _ i.2 _ _).symm
    · let D := E.on fun z ↦ ¬ z.w.isSome = true
      have hd : Act D (fun i ↦ inA i.1) := Act.arg D rfl
      have flag := hd.fst.fst.fst.bool
      exact residualProblem_aux_actCongr ((flag true).pair ((flag false).pair (flag false)))
        fun i ↦ by
          unfold residualProblem_aux_outgoing
          rw [Option.not_isSome_iff_eq_none.mp i.2]; rfl
  exact h.finish (accept := fun (z : replyA) y ↦ y = outA z) fun _ ↦ rfl

private def residualProblem_aux_decodes (u : FlowData) (y z : Value) :=
  (z = .pair (.bit true) noResult ∧
    ¬ ∃ X, Ordinary (privA u.P) (.inl (Fin.append u.b 0)) 0 X) ∨
  ∃ x : atA u, z = ansA u x ∧
    ∃ c, y = withResult (payloadA u x c)

private theorem residualProblem_aux_unpack (u : FlowData) {y : Value}
    (h : OrdinaryReply u.g (privA u.P) (.inl (Fin.append u.b 0))
      ⟨fun _ ↦ none,fun _ ↦ none⟩ (fun _ ↦ freeTrace) y) :
    ∃ a : replyA, inA a = afterA u y ∧ residualProblem_aux_decodes u y (outA a) := by
  have hres (X) :
      Restricted (privA u.P) (.inl (Fin.append u.b 0)) ⟨fun _ ↦ none,fun _ ↦ none⟩
        (fun _ ↦ freeTrace) 0 X ↔ Ordinary (privA u.P) (.inl (Fin.append u.b 0)) 0 X := by
    simp [Restricted,Bounds.holds,residualProblem_aux_free,RealIntervals]
  rcases h with ⟨rfl,hn⟩|⟨φ,X,c,p,v,hx,_,rfl,hd,ho,_⟩
  · exact ⟨⟨u,residualProblem_aux_zeros 1,none,by simp⟩,rfl,
      .inl ⟨rfl,by rintro ⟨X,hX⟩; exact hn ⟨0,X,(hres X).mpr hX⟩⟩⟩
  have hφ : φ = 0 := hx.1.1.1
  subst φ
  let z := residualProblem_aux_zeros (u.n+u.k*3)
  let q := if p.val = 0 then z else p
  have hz : z.val = 0 := by ext; simp [z,residualProblem_aux_zeros,Fractions.val]
  have hq : q.val = p.val := by unfold q; split <;> simp_all only
  have hp : q.val = 0 → q = z := fun h ↦ ite_eq_left (hq.symm.trans h)
  have he : priceReply q = priceReply p := by
    unfold priceReply
    rw [hq]
    split
    · rfl
    · rename_i h
      rw [show q = p from ite_eq_right h]
  have hs : residualProblem_aux_support (privA u.P) X q.val := by
    rw [hq]
    apply residualProblem_aux_dual (b := Fin.append u.b 0)
      (v := fun j ↦ ratVec ℝ (v j).val)
    rw [show intVec ℝ (0 : Vec ℤ (u.n+u.k*3)) = 0 by ext; simp [intVec]] at hd
    exact hd
  let x : atA u := ⟨X,q,hx.1,fun Y hy ↦ ho 0 Y ((hres Y).mpr hy),hs⟩
  have eq : ordinaryOutput u.g (.inl (Fin.append u.b 0)) 0 X c p v =
      payloadA u x c := by
    simp only [ordinaryOutput,residualProblem_aux_payload,x,he,flowOutput]
  exact ⟨⟨u,c,some x,by rintro w hw; cases hw; exact hp⟩,
    by rw [eq]; rfl,.inr ⟨x,rfl,c,congrArg withResult eq⟩⟩

end

section
open Certificates
local notation "FlowData" => residualProblem_aux_input
attribute [local instance] residualProblem_aux_input.add residualProblem_aux_input.fin
local notation "graphA" => residualProblem_aux_graph
local notation "backA" => residualProblem_aux_rebuild
local notation "privA" => residualProblem_aux_private
local notation "projectA" => residualProblem_aux_project
local notation "testA" => residualProblem_aux_testZero
local notation "atA" => residualProblem_aux_at
local notation "memA" => residualProblem_aux_memory
local notation "ansA" => residualProblem_aux_send
local notation "recoverA" => residualProblem_aux_recovered
local notation "candA" => residualProblem_aux_candidate
local notation "postSrcA" => residualProblem_aux_postSrc

local notation "extendA" => residualProblem_aux_extend
local notation "upA" => residualProblem_aux_change
local notation "fA" => residualProblem_aux_factor

variable (u : FlowData) (x : atA u)

private theorem residualProblem_aux_dimPrivate :
    (privA u.P).dimensions = u.P.dimensions + 6*u.k := by
  simp only [TableGraph.dimensions,residualProblem_aux_private]
  omega

private theorem residualProblem_aux_dimResidual :
    2 + (graphA x).dimensions ≤ 11 * (2 + u.P.dimensions) := by
  have he (j) : ((graphA x).table j).domain.card = (u.P.table j).domain.card :=
    residualProblem_aux_domains
  have ht := (testingCostEstimate_aux_count u.P).1
  simp only [TableGraph.dimensions,he] at *
  omega

private theorem residualProblem_aux_originOK :
    Ordinary u.P (.inl u.b) 0 (projectA x.X) ∧
    (∀ X, Ordinary u.P (.inl u.b) 0 X → u.P.cost (projectA x.X) ≤ u.P.cost X) ∧
    (privA u.P).cost x.X = u.P.cost (projectA x.X) := by
  obtain ⟨h,he⟩ := residualProblem_aux_in x.feasible
  have hc := (residualProblem_aux_price u.P (projectA x.X)).1
  rw [he] at hc
  exact ⟨h,fun X hx ↦ by
    rw [← hc,← (residualProblem_aux_price u.P X).1]
    exact x.minimal _ (residualProblem_aux_out hx),hc⟩

private theorem residualProblem_aux_feasible {Y : candA u}
    (hy : Labelled (graphA x) (.inl 0) 0 Y) :
    Labelled u.P (.inl u.b) 0 (projectA (backA x Y)) ∧
    (privA u.P).cost (backA x Y) = u.P.cost (projectA (backA x Y)) := by
  have ht := residualProblem_aux_labelDown x hy
  obtain ⟨h,he⟩ := residualProblem_aux_in ht.1
  have hc := residualProblem_aux_price u.P (projectA (backA x Y))
  rw [he] at hc
  exact ⟨⟨h,hc.2.symm.trans ht.2⟩,hc.1⟩

private theorem residualProblem_aux_lift {X : TableAssignment u.G u.e u.k}
    (hx : Labelled u.P (.inl u.b) 0 X) : Labelled (graphA x) (.inl 0) 0 (upA x (extendA X)) :=
  residualProblem_aux_labelUp x ⟨residualProblem_aux_out hx.1,
    (residualProblem_aux_price u.P X).2.trans hx.2⟩

private theorem residualProblem_aux_optimal {Y : candA u}
    (hy : Labelled (graphA x) (.inl 0) 0 Y)
    (ho : ∀ Z, Labelled (graphA x) (.inl 0) 0 Z → (graphA x).cost Y ≤ (graphA x).cost Z) :
    FlowOptimum u.g u.P u.b (withResult (flowOutput u.g (projectA (backA x Y)))) := by
  have hf := residualProblem_aux_feasible u x hy
  refine .inr ⟨_,rfl,hf.1,fun Z hz ↦ ?_⟩
  have hl := residualProblem_aux_lift u x hz
  have hc := residualProblem_aux_compare x hy.1 hl.1 (ho _ hl)
  rwa [hf.2,residualProblem_aux_inverse,(residualProblem_aux_price u.P Z).1] at hc

private theorem residualProblem_aux_infeasible :
    FlowOptimum u.g (graphA x) 0 noResult ↔ FlowOptimum u.g u.P u.b noResult := by
  constructor
  · rintro (⟨_,h⟩|⟨_,h,_⟩)
    · exact .inl ⟨rfl,fun X hx ↦ h _ (residualProblem_aux_lift u x hx)⟩
    · cases h
  · rintro (⟨_,h⟩|⟨_,h,_⟩)
    · exact .inl ⟨rfl,fun X hx ↦ h _ (residualProblem_aux_feasible u x hx).1⟩
    · cases h

private theorem residualProblem_aux_degenerate (h : u.e+u.k*3 = 0) :
    SolvedFlow u.g u.P u.b (ansA u x) := by
  have hl (X : TableAssignment u.G u.e u.k) : totalLabel u.P X = 0 := by
    have : IsEmpty (Fin u.e) := by rw [show u.e = 0 by omega]; infer_instance
    have : IsEmpty (Fin u.k) := by rw [show u.k = 0 by omega]; infer_instance
    simp [totalLabel,IP.evaluate]
  rw [residualProblem_aux_send,ite_eq_left h]
  split
  · rename_i ht
    have ho := residualProblem_aux_originOK u x
    exact ⟨_,rfl,.inr ⟨_,rfl,⟨ho.1,(hl _).trans ht.symm⟩,fun _ hy ↦ ho.2.1 _ hy.1⟩⟩
  · rename_i ht
    exact ⟨_,rfl,.inl ⟨rfl,fun X hx ↦ ht (hx.2.symm.trans (hl X))⟩⟩

private theorem residualProblem_aux_sendOK {m d f coeff : ℕ} {post : ICode}
    (hg : 2 ≤ Fintype.card u.G) (hm : Fintype.card u.G ≤ m) (valid : u.P.Valid)
    (hp : 0 < u.e+u.k*3 → ∀ y : Option (candA u),
      Runs post d f (postSrcA u x y).words (postSrcA u x y)
        (fun z ↦ z = recoverA u x y) coeff) :
    SolvedFlow u.g u.P u.b (ansA u x) ∨
      ReducedFlow u.g u.P u.b m 11 post d f coeff (ansA u x) := by
  by_cases he : u.e+u.k*3 = 0
  · exact .inl (residualProblem_aux_degenerate u x he)
  have hn := Nat.pos_of_ne_zero he
  have ht := residualProblem_aux_testCorrect x (residualProblem_aux_distinct u.P)
  rw [residualProblem_aux_send,ite_eq_right he]
  cases hz : testA (graphA x) <;> rw [hz] at ht
  · have hres := residualProblem_aux_residual x (residualProblem_aux_valid u.P valid)
      (residualProblem_aux_distinct u.P) hg hm hz
    have hi := residualProblem_aux_infeasible u x
    refine .inr ⟨_,_,_,graphA x,memA u x,rfl,hres,residualProblem_aux_dimResidual u x,hi,?_,?_⟩
    · rintro _ (⟨rfl,h⟩|⟨Y,rfl,hy,ho⟩)
      · obtain ⟨t,z,hr,hc,ht,hb,rfl⟩ := hp hn none
        exact ⟨t,_,hr,hc,ht,hb,hi.mp (.inl ⟨rfl,h⟩)⟩
      · obtain ⟨t,z,hr,hc,ht,hb,rfl⟩ := hp hn (some Y)
        exact ⟨t,_,hr,hc,ht,hb,residualProblem_aux_optimal u x hy ho⟩
    · obtain ⟨h,ho,hc⟩ := residualProblem_aux_originOK u x
      refine ⟨_,fA (privA u.P) x.p,h,ho,residualProblem_aux_pos _ _,fun Y hy ↦ ?_⟩
      obtain ⟨t,z,hr,ha,ht,hb,rfl⟩ := hp hn (some Y)
      obtain ⟨hf,hf'⟩ := residualProblem_aux_feasible u x hy
      refine ⟨t,_,hr,ha,ht,hb,_,rfl,hf,?_⟩
      rw [← hf',← hc]
      exact residualProblem_aux_identity x hy.1
  · rename_i Y
    exact .inl ⟨_,rfl,residualProblem_aux_optimal u x ht.1
      fun Z h ↦ ht.2.trans_le (residualProblem_aux_totalNonneg x h.1)⟩

end

private def residualProblem_aux_step (U V : ℕ) (p : ICode) (x y : Value) (d : ℕ) :=
  ∃ t, IExec p x t y ∧ t.time ≤ U^d ∧ t.bits ≤ V^d

private def residualProblem_aux_joinExp (a b : ℕ) := a+b+2
private def residualProblem_aux_pairExp (a b : ℕ) :=
  (a+b+2)+((a+b+2)+(a+b+2)+2)*2+2
private def residualProblem_aux_copyExp (a : ℕ) :=
  residualProblem_aux_pairExp ((a+a+2)*2) ((a+a+2)*2)
private def residualProblem_aux_callExp (a b : ℕ) := (a+a+5)*b+1

private def residualProblem_aux_copy := ICode.pair (.rational (.prim .fst)) (.rational (.prim .snd))

section
open Seed.Euclidean
local notation "stepA" => residualProblem_aux_step
local notation "joinExp" => residualProblem_aux_joinExp
local notation "pairExp" => residualProblem_aux_pairExp
local notation "copyExp" => residualProblem_aux_copyExp
local notation "callExp" => residualProblem_aux_callExp
local notation "copyA" => residualProblem_aux_copy

variable {x y z : Value} {p q : ICode} {U V a b : ℕ}

theorem addOneCost (hu : 2 ≤ U)
    (ha : a ≤ U^m) (hb : b ≤ U^n) : a+b+1 ≤ U^(m+n+2) := by
  have ho : 1 ≤ U^(m+n) := Nat.one_le_pow _ _ (by omega)
  have hl := ha.trans (Nat.pow_le_pow_right (by omega : U > 0) (Nat.le_add_right m n))
  have hr := hb.trans (Nat.pow_le_pow_right (by omega : U > 0) (Nat.le_add_left n m))
  rw [pow_add]
  exact le_trans (by omega : a+b+1 ≤ U^(m+n)*2^2) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hu _))

private theorem residualProblem_aux_comp (hu : 2 ≤ U) (hv : 2 ≤ V)
    (hp : stepA U V p x y a) (hq : stepA U V q y z b) :
    stepA U V (.comp p q) x z (joinExp a b) := by
  obtain ⟨_,ht,hc,hw⟩ := hp
  obtain ⟨_,ht',hc',hw'⟩ := hq
  exact ⟨_,.comp ht ht',addOneCost hu hc hc',
    le_trans (max_le (by omega) (by omega)) (addOneCost hv hw hw')⟩

private theorem residualProblem_aux_pairBound (hu : 2 ≤ U) (hv : 2 ≤ V)
    (hp : stepA U V p x y a) (hq : stepA U V q x z b) :
    stepA U V (.pair p q) x (.pair y z) (pairExp a b) := by
  obtain ⟨s,ht,hc,hw⟩ := hp
  obtain ⟨t,ht',hc',hw'⟩ := hq
  obtain ⟨hy,hy'⟩ := (integer_sized ht).2.2.2
  obtain ⟨hz,hz'⟩ := (integer_sized ht').2.2.2
  have ha := addOneCost hu hc hc'
  have hb := addOneCost hu (hy.trans hc) (hz.trans hc')
  have le : (Cost.formPair y z).time ≤ U^(((a+b+2)+(a+b+2)+2)*2) := by
    rw [pow_mul]
    apply Nat.pow_le_pow_left
    simp only [Value.words]
    exact le_trans (by omega : 1+y.words+z.words+(y.words+z.words+1) ≤
      (y.words+z.words+1)+(y.words+z.words+1)+1) (addOneCost hu hb hb)
  refine ⟨_,.pair ht ht',(Nat.le_succ _).trans (addOneCost hu ha le),?_⟩
  have h := (addOneCost hv hw hw').trans
    (Nat.pow_le_pow_right (by omega : 0 < V) (show a+b+2 ≤ pairExp a b by
      unfold residualProblem_aux_pairExp; omega))
  simp only [Cost.pair,Cost.join,Cost.formPair,Value.width]
  omega

private theorem residualProblem_aux_copyBound (hu : 2 ≤ U) (hv : 2 ≤ V)
    (hx : (x.pair y).words ≤ U^a) (hw : (x.pair y).width ≤ V^a) :
    stepA U V copyA (.pair x y) (.pair x y) (copyExp a) := by
  have le := addOneCost hu hx hx
  have hw' := hw.trans (Nat.pow_le_pow_right (by omega : 0 < V)
    (show a ≤ (a+a+2)*2 by omega))
  simp only [Value.width,Value.words] at hx hw'
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hw'
  apply residualProblem_aux_pairBound hu hv
  · refine ⟨_,.rational (.prim rfl),?_,max_le hw' h₁⟩
    rw [pow_mul]
    exact Nat.pow_le_pow_left ((show (x.pair y).words+x.words+1 ≤
      (x.pair y).words+(x.pair y).words+1 by simp only [Value.words]; omega).trans le) _
  · refine ⟨_,.rational (.prim rfl),?_,max_le hw' h₂⟩
    rw [pow_mul]
    exact Nat.pow_le_pow_left ((show (x.pair y).words+y.words+1 ≤
      (x.pair y).words+(x.pair y).words+1 by simp only [Value.words]; omega).trans le) _

private theorem residualProblem_aux_callBound {C t N w d : ℕ} (hu : 2 ≤ U) (hc : C ≤ U)
    (hn : N ≤ U^a) (hw : w ≤ U^a) (hd : d ≤ b) (ht : t ≤ C * (N+w+2)^d) :
    t ≤ U^(callExp a b) := by
  have hi : N+w+2 ≤ U^(a+a+5) := by
    have h := addOneCost hu (addOneCost hu hn hw)
      (show 0 ≤ U^1 by omega)
    rw [show a+a+5 = a+a+2+1+2 by omega]
    exact h
  rw [residualProblem_aux_callExp,pow_succ',pow_mul]
  exact ht.trans (Nat.mul_le_mul hc ((Nat.pow_le_pow_left hi d).trans
    (Nat.pow_le_pow_right (by positivity) hd)))

private theorem residualProblem_aux_runsStep {C N d f : ℕ} {ok : Value → Prop}
    (hu : 2 ≤ U) (hv : U ≤ V) (hc : C ≤ U)
    (hn : N ≤ U^a) (hw : x.width ≤ V^a) (hd : d ≤ b) (hf : f ≤ b)
    (ht : Runs p d f N x ok C) :
    ∃ y, stepA U V p x y (callExp a b) ∧ ok y := by
  obtain ⟨t,y,h,_,ht,hw',ho⟩ := ht
  exact ⟨y,⟨t,h,residualProblem_aux_callBound hu hc hn (w := 0) (Nat.zero_le _) hd ht,
    residualProblem_aux_callBound (hu.trans hv) (hc.trans hv)
      (hn.trans (Nat.pow_le_pow_left hv _)) hw hf hw'⟩,ho⟩

private theorem residualProblem_aux_boundMax (d : ℕ → ℕ) (hd : Computable d) :
    ∃ a : ℕ → ℕ, Computable a ∧ ∀ m i, i ≤ m → d i ≤ a m := by
  let a := Nat.rec (motive := fun _ ↦ ℕ) (d 0) fun i t ↦ t + d (i+1)
  have ha : Computable a := by
    apply Computable.nat_rec (h := fun (_ : ℕ) (p : ℕ × ℕ) ↦ p.2 + d (p.1+1))
      .id (.const (d 0))
    exact (Primrec.nat_add.to_comp.comp (Computable.snd.comp .snd)
      (hd.comp (Primrec.nat_add.to_comp.comp (Computable.fst.comp .snd) (.const 1)))).to₂
  refine ⟨a,ha,?_⟩
  intro m i h
  induction m with
  | zero => obtain rfl := Nat.eq_zero_of_le_zero h; exact le_rfl
  | succ m ih =>
    change d i ≤ a m + d (m+1)
    rcases h.eq_or_lt with rfl|h
    · exact Nat.le_add_left ..
    · exact (ih (Nat.le_of_lt_succ h)).trans (Nat.le_add_right ..)

end

section
open Certificates
local notation "FlowData" => residualProblem_aux_input
attribute [local instance] residualProblem_aux_input.add residualProblem_aux_input.fin
local notation "dimA" => residualProblem_aux_dim
local notation "srcA" => residualProblem_aux_src
local notation "privA" => residualProblem_aux_private
local notation "freeTrace" => residualProblem_aux_free
local notation "extA" => residualProblem_aux_extended
open Seed.Euclidean
local notation "stepA" => residualProblem_aux_step
local notation "joinExp" => residualProblem_aux_joinExp
local notation "pairExp" => residualProblem_aux_pairExp
local notation "copyExp" => residualProblem_aux_copyExp
local notation "callExp" => residualProblem_aux_callExp
local notation "copyA" => residualProblem_aux_copy
local notation "inA" => residualProblem_aux_incoming
local notation "outA" => residualProblem_aux_outgoing
local notation "replyA" => residualProblem_aux_reply

private def residualProblem_aux_pre (p q r : ICode) :=
  ((copyA).pair (p.comp ((copyA).pair q))).comp r

private def residualProblem_aux_exp (a b : ℕ) :=
  pairExp (copyExp a) (joinExp a (pairExp (copyExp a) (callExp a b)))

local notation "expA" => residualProblem_aux_exp
local notation "preA" => residualProblem_aux_pre

private theorem residualProblem_aux_degree (a f g : ℕ) {b : ℕ → ℕ} (hb : Computable b) :
    Computable (fun m ↦ joinExp (expA a (b m)) (callExp (expA a (b m)) f) + g) := by
  have add := Primrec.nat_add.to_comp
  have mul := Primrec.nat_mul.to_comp
  have hJ {d e : ℕ → ℕ} (hd : Computable d) (he : Computable e) :
      Computable (fun m ↦ joinExp (d m) (e m)) := add.comp (add.comp hd he) (.const 2)
  have hP {d e : ℕ → ℕ} (hd : Computable d) (he : Computable e) :
      Computable (fun m ↦ pairExp (d m) (e m)) := by
    have hj := hJ hd he
    exact hJ hj (mul.comp (hJ hj hj) (.const 2))
  have hC {d e : ℕ → ℕ} (hd : Computable d) (he : Computable e) :
      Computable (fun m ↦ callExp (d m) (e m)) :=
    add.comp (mul.comp (add.comp (add.comp hd hd) (.const 5)) he) (.const 1)
  have h₁ : Computable (fun m ↦ expA a (b m)) :=
    hP (.const _) (hJ (.const _) (hP (.const _) (hC (.const _) hb)))
  exact add.comp (hJ h₁ (hC h₁ (.const f))) (.const g)

private theorem residualProblem_aux_run (u : FlowData) (hm : Fintype.card u.G ≤ m)
    {p q r : ICode} {d w D W i j B C : ℕ} (hd : D ≤ B) (hw : W ≤ B)
    (h₁ : Runs p d w (dimA u) (srcA u) (fun y ↦ y = srcA (extA u)))
    (h₂ : Runs q D W (privA u.P).dimensions (srcA (extA u))
      (OrdinaryReply u.g (privA u.P) (.inl (Fin.append u.b 0))
        ⟨fun _ ↦ none,fun _ ↦ none⟩ (fun _ ↦ freeTrace)) C)
    (h₃ : ∀ z : replyA, Runs r i j (inA z).words (inA z) (fun y ↦ y = outA z)) :
    let a := d+w+1
    let t := expA a B
    let K := m+C+10
    let U := K*(u.P.dimensions+2)
    let V := K*(u.P.dimensions+(srcA u).width+2)
    ∃ y z, stepA U V (preA p q r) (srcA u) z (joinExp t (callExp t (i+j))) ∧
      residualProblem_aux_decodes u y z := by
  intro a t K U V
  have hu : 2 ≤ U := by unfold U K; rw [mul_add]; omega
  have hc : C ≤ U := by unfold U K; rw [mul_add]; omega
  have hv : U ≤ V := Nat.mul_le_mul_left K (by omega)
  have hv' := hu.trans hv
  have ht : dimA u + 2 ≤ U := by
    unfold residualProblem_aux_dim U K
    have hf : u.P.dimensions ≤ (m+C+10)*u.P.dimensions := Nat.le_mul_of_pos_left _ (by omega)
    rw [mul_add]; omega
  have hl : dimA u + (srcA u).width + 2 ≤ V := by
    have hf : (srcA u).width ≤ K*(srcA u).width := Nat.le_mul_of_pos_left _ (by unfold K; omega)
    unfold V
    rw [show u.P.dimensions+(srcA u).width+2 = u.P.dimensions+2+(srcA u).width by omega,mul_add]
    unfold U at ht
    omega
  have hn : (privA u.P).dimensions ≤ U^a := by
    refine le_trans ?_ (Nat.le_self_pow (by unfold a; omega) _)
    rw [residualProblem_aux_dimPrivate]
    have hh := (testingCostEstimate_aux_count u.P).1
    have h : 7*u.P.dimensions ≤ K*u.P.dimensions := Nat.mul_le_mul_right _ (by unfold K; omega)
    unfold U; rw [mul_add]; omega
  obtain ⟨s,_,hs,_,st,sw,rfl⟩ := h₁
  rw [one_mul] at st sw
  have st' : s.time ≤ U^a := st.trans ((Nat.pow_le_pow_left ht _).trans
    (Nat.pow_le_pow_right (by omega) (by unfold a; omega)))
  have sw' : s.bits ≤ V^a := sw.trans ((Nat.pow_le_pow_left hl _).trans
    (Nat.pow_le_pow_right (by omega) (by unfold a; omega)))
  have hp : stepA U V p (srcA u) (srcA (extA u)) a := ⟨s,hs,st',sw'⟩
  obtain ⟨_,h₀,h₀',h₄,h₄'⟩ := integer_sized hs
  have ca := residualProblem_aux_copyBound hu hv' (h₀.trans st') (h₀'.trans sw')
  have cb := residualProblem_aux_copyBound hu hv' (h₄.trans st') (h₄'.trans sw')
  obtain ⟨y,hq,ok⟩ := residualProblem_aux_runsStep hu hv hc hn (h₄'.trans sw') hd hw h₂
  obtain ⟨z,hz,dec⟩ := residualProblem_aux_unpack u ok
  have H : stepA U V ((copyA).pair (p.comp ((copyA).pair q))) (srcA u) (inA z) t := by
    rw [hz]
    exact residualProblem_aux_pairBound hu hv' ca (residualProblem_aux_comp hu hv' hp
      (residualProblem_aux_pairBound hu hv' cb hq))
  obtain ⟨s',hs',st'',sw''⟩ := H
  obtain ⟨ht',hw'⟩ := (integer_sized hs').2.2.2
  obtain ⟨_,hr,rfl⟩ := residualProblem_aux_runsStep hu hv (by omega) (ht'.trans st'')
    (hw'.trans sw'') (Nat.le_add_right i j) (Nat.le_add_left j i) (h₃ z)
  exact ⟨y,outA z,residualProblem_aux_comp hu hv' ⟨s',hs',st'',sw''⟩ hr,dec⟩

end

/-- Claim 9.A (Residual problem). In a nontrivial call of Theorem 9.1, solve or reduce
to zero balances, disjoint triples of distinct terminals, zero arc lower bounds, positive
arc costs and nonnegative table costs with Cⱼ(0,0) = 0. The digits distinguish arc counts,
which determine the traces. Target assignments cost strictly more than zero. Preserve
feasibility and decode every feasible target assignment with its original cost,
taking residual optima to original optima. Private terminals and residual arcs
increase the size by at most an absolute constant factor C. The cost coefficient for
preparation and recovery may depend on G, as in Lemma 4.6. -/
theorem residualProblem :
    ∃ (pre post : ICode) (C : ℕ) (time bits : ℕ → ℕ), Computable time ∧ Computable bits ∧
    ∀ m : ℕ,
      let d := time m
      let f := bits m
      ∀ (G : Type) [AddCommGroup G] [Fintype G], ∃ coeff : ℕ,
        ∀ (g : Fin (Fintype.card G) ≃ G) {n e k : ℕ} (P : TableGraph G n e k) (b : Vec ℤ n),
          2 ≤ Fintype.card G → Fintype.card G ≤ m → P.Valid →
          let input := Value.pair (P.input g) (.integerVector b)
          Runs pre d f P.dimensions input (fun out ↦
            SolvedFlow g P b out ∨ ReducedFlow g P b m C post d f coeff out) coeff := by
  obtain ⟨p,d,w,hp⟩ := residualProblem_aux_before
  obtain ⟨q,D,W,hD,hW,hq⟩ := residualProblem_aux_ordinary
  obtain ⟨r,i,j,hr⟩ := residualProblem_aux_after
  obtain ⟨post,a,b,hpost⟩ := residualProblem_aux_post
  obtain ⟨B,hB,hmax⟩ := residualProblem_aux_boundMax (fun m ↦ D m + W m)
    (Primrec.nat_add.to_comp.comp hD hW)
  have he := residualProblem_aux_degree (d+w+1) (i+j) (a+b) hB
  refine ⟨residualProblem_aux_pre p q r,post,11,_,_,he,he,?_⟩
  intro m
  let t := residualProblem_aux_exp (d+w+1) (B m)
  let s := residualProblem_aux_joinExp t (residualProblem_aux_callExp t (i+j))
  let e' := s + (a+b)
  intro _ _ G _ _
  obtain ⟨C,call⟩ := hq G
  let K := m+C+10
  refine ⟨K^e',?_⟩
  intro g n e k P balance hg hm hv
  let u : residualProblem_aux_input := ⟨G,n,e,k,g,P,balance⟩
  let input := Value.pair (P.input g) (.integerVector balance)
  have hle := hmax m _ hm
  have alg := call g (residualProblem_aux_private P) (Fin.append balance 0)
    (residualProblem_aux_valid _ hv)
  obtain ⟨y,z,⟨cost,run,ht,hw⟩,ok⟩ := residualProblem_aux_run u hm
    (le_trans (Nat.le_add_right _ _) hle) (le_trans (Nat.le_add_left _ _) hle)
    (hp u) alg hr
  refine ⟨cost,z,run,(Seed.Integral.noCalls run).1,?_,?_,?_⟩
  · change cost.time ≤ K^e' * (P.dimensions+2)^e'
    rw [← mul_pow]
    exact ht.trans (Nat.pow_le_pow_right (Nat.mul_pos (by omega) (by omega))
      (Nat.le_add_right s _))
  · change cost.bits ≤ K^e' * (P.dimensions+input.width+2)^e'
    rw [← mul_pow]
    exact hw.trans (Nat.pow_le_pow_right (Nat.mul_pos (by omega) (by omega))
      (Nat.le_add_right s _))
  · rcases ok with ⟨rfl,hn⟩|⟨x,rfl,_⟩
    · exact .inl ⟨noResult,rfl,.inl ⟨rfl,fun X hx ↦ hn ⟨_,residualProblem_aux_out hx.1⟩⟩⟩
    refine residualProblem_aux_sendOK u x hg hm hv ?_
    intro h Y
    obtain ⟨v,v',exec,zero,vt,vw,ans⟩ := hpost u x h Y
    have hc : 1 ≤ K^e' := Nat.one_le_pow _ _ (by unfold K; omega)
    refine ⟨v,v',exec,zero,?_,?_,ans⟩
    · exact vt.trans (Nat.mul_le_mul hc (Nat.pow_le_pow_right (by omega)
        (show a ≤ e' by unfold e'; omega)))
    · exact vw.trans (Nat.mul_le_mul hc (Nat.pow_le_pow_right (by omega)
        (show b ≤ e' by unfold e'; omega)))

/-! ### Calls in the cell subroutine

The first bit of a request chooses the solver. The first bit of either reply says
whether a feasible assignment follows. Both programs read the numbered instance
and balances. Neither receives the chosen optimum. -/

/-- Claim 9.D. The ordinary alternative uses Lemma 4.6 over the current group with
no extra intervals. Only the optimal assignment is needed after dropping the label. -/
def OrdinarySolver (q : ICode) (order d b : ℕ) :=
  ∀ (H : Type) [AddCommGroup H] [Fintype H], Fintype.card H = order → ∃ coeff : ℕ,
    ∀ {n e k : ℕ} (h : Fin (Fintype.card H) ≃ H)
      (P : TableGraph H n e k) (balance : Vec ℤ n), P.Valid →
      Runs q d b P.dimensions (.pair (P.input h) (.integerVector balance))
        (OrdinaryFlowOptimum h P balance) coeff

section
local notation "freeTrace" => residualProblem_aux_free

private def cellSubroutine_aux_strip : ICode :=
  .pair (.rational (.prim .fst)) (.branch (.rational (.prim .fst))
    (.rational (.comp (.prim .snd) (.prim .fst))) (.rational (.prim .snd)))

omit [AddCommGroup G] in
private theorem cellSubroutine_aux_plain {g : Fin (Fintype.card G) ≃ G} {b : Vec ℤ n}
    {y : Value} (hy : OrdinaryReply g P (.inl b)
      ⟨fun _ ↦ none,fun _ ↦ none⟩ (fun _ ↦ freeTrace) y) :
    ∃ t z, IExec cellSubroutine_aux_strip y t z ∧ t.time ≤ 100 * (y.words+2)^2 ∧
      t.bits ≤ y.width ∧ OrdinaryFlowOptimum g P b z := by
  have h (Y : TableAssignment G e k) :
      Restricted P (.inl b) ⟨fun _ ↦ none,fun _ ↦ none⟩ (fun _ ↦ freeTrace) 0 Y ↔
        Ordinary P (.inl b) 0 Y := by
    simp [Restricted,Bounds.holds,residualProblem_aux_free,RealIntervals]
  rcases hy with ⟨rfl,hn⟩|⟨φ,X,c,u,v,hx,_,rfl,_,ho,_⟩
  · have first : IExec (.rational (.prim .fst)) noResult
        (.step noResult (.bit false)) (.bit false) := .rational (.prim rfl)
    have second : IExec (.rational (.prim .snd)) noResult
        (.step noResult (.bit false)) (.bit false) := .rational (.prim rfl)
    exact ⟨_,noResult,.pair first (.branchF first second),by decide,by decide,
      .inl ⟨rfl,fun X hx ↦ hn ⟨0,X,(h X).mpr hx⟩⟩⟩
  · have hφ : φ = 0 := hx.1.1.1
    subst φ
    let r := Value.pair (priceReply c) (priceReply u)
    let z := flowOutput g X
    let y := withResult (.pair z r)
    have first : IExec (.rational (.prim .fst)) y
        (.step y (.bit true)) (.bit true) := .rational (.prim rfl)
    have second : IExec (.rational (.comp (.prim .snd) (.prim .fst))) y
        (.join (.step y (.pair z r)) (.step (.pair z r) z)) z :=
      .rational (.comp (.prim rfl) (.prim rfl))
    refine ⟨_,withResult z,.pair first (.branchT first second),?_,?_,
      .inr ⟨X,rfl,(h _).mp hx,fun Y hy ↦ ho 0 Y ((h _).mpr hy)⟩⟩
    · change _ ≤ 100 * (y.words+2)^2
      simp only [Cost.pair,Cost.step,Cost.join,Cost.formPair,y,withResult,Value.words]
      generalize z.words = Z
      generalize r.words = R
      nlinarith only [Nat.zero_le Z,Nat.zero_le R,Nat.zero_le (Z*R)]
    · change _ ≤ y.width
      simp only [Cost.pair,Cost.step,Cost.join,Cost.formPair,y,withResult,Value.width,
        Nat.zero_max,Nat.max_zero,max_self]
      omega

end

private theorem cellSubroutine_aux_square {s t v C : ℕ} (hs : 1 ≤ s)
    (ht : t ≤ C*s) (hv : v ≤ 100*(t+2)^2) :
    t + v + 1 ≤ (C + 100*(C+2)^2 + 1)*s^2 := by
  have hh := hv.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (show t+2 ≤ (C+2)*s by rw [add_mul]; omega) 2))
  rw [mul_pow,← mul_assoc] at hh
  have hl := ht.trans (Nat.mul_le_mul_left C (Nat.le_self_pow (by decide : 2 ≠ 0) s))
  rw [add_mul,add_mul,one_mul]
  have hn : 1 ≤ s^2 := Nat.one_le_pow _ _ hs
  omega

private theorem cellSubroutine_aux_solver :
    ∃ (q : ICode) (d b : ℕ → ℕ), Computable d ∧ Computable b ∧
      ∀ m, OrdinarySolver q m (d m) (b m) := by
  obtain ⟨q,d,b,hd,hb,h⟩ := residualProblem_aux_ordinary
  refine ⟨q.comp cellSubroutine_aux_strip,_,b,Primrec.nat_mul.to_comp.comp hd (.const 2),hb,?_⟩
  intro m H _ _ hm
  subst m
  obtain ⟨C,run⟩ := h H
  refine ⟨C + 100*(C+2)^2 + 1,?_⟩
  intro n e k g P b' valid
  obtain ⟨s,y,hs,_,ht,hw,hy⟩ := run g P b' valid
  obtain ⟨t,z,hz,tc,tb,ok⟩ := cellSubroutine_aux_plain hy
  refine ⟨_,_,hs.comp hz,(Seed.Integral.noCalls (hs.comp hz)).1,?_,?_,ok⟩
  · rw [pow_mul]
    exact cellSubroutine_aux_square (Nat.one_le_pow _ _ (by omega)) ht
      (tc.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
        (Nat.add_le_add_right (Seed.Euclidean.integer_sized hs).2.2.2.1 2) _)))
  · have hh := tb.trans (Seed.Euclidean.integer_sized hs).2.2.2.2
    exact (max_eq_left hh).le.trans (hw.trans (Nat.mul_le_mul_right _ (by omega)))

/-- Claim 9.D. The induction hypothesis supplies this very program for Theorem 9.1
on all smaller groups. Take maxima of its two degrees over the smaller orders.
Each group retains its own coefficient. The caller reads none of these bounds. -/
def SmallerGroups (subgroup : ICode) (order d b : ℕ) :=
  ∀ (H : Type) [AddCommGroup H] [Fintype H], Fintype.card H < order → ∃ coeff : ℕ,
    ∀ {n e k : ℕ} (h : Fin (Fintype.card H) ≃ H)
      (P : TableGraph H n e k) (balance : Vec ℤ n), P.Valid →
      Runs subgroup d b P.dimensions (.pair (P.input h) (.integerVector balance))
        (FlowOptimum h P balance) coeff

/-- Claim 9.D. A request specifies the type of optimization and a valid numbered
flow problem. A true tag asks for a prescribed label over L, a false tag for
ordinary optimization without a label constraint. Include even isolated vertices when
bounding the size of the requested instance by C times the parent size N. -/
def optimizationRequest {H : Type} [AddCommGroup H] [Fintype H]
    (h : Fin (Fintype.card H) ≃ H) (label : Bool) (C N : ℕ) (request args : Value) :=
  request = .pair (.bit label) args ∧
  ∃ (n e k : ℕ) (P : TableGraph H n e k) (b : Vec ℤ n), P.Valid ∧
    2 + P.dimensions ≤ C * N ∧ args = .pair (P.input h) (.integerVector b)

/-- Claim 9.D. Supply the surviving estimate, boundary choices, cell and numbering
of the subgroup L in the ambient group. -/
def cellInput (g : Fin (Fintype.card G) ≃ G) (T : Survivor P m κ)
    (B : Branch G n e k) (S : Finset (Fin n)) (h : Fin (Fintype.card T.L) ≃ T.L) :=
  Value.pair (T.input g) (.pair (B.input g)
    (.pair (.mask S) (.vec (Fintype.card T.L) fun i ↦ .groupIndex g (h i).val)))

/-- Claim 9.D. Either make at most one ordinary optimization request over the ambient
group G without a label constraint (false), or make at most |L| prescribed-label requests
to the supplied solver over the strictly smaller subgroup L (true). Zero calls are allowed.
Each request has size N′ ≤ C(m) N, including isolated vertices. CountedRuns charges the
caller, request and reply movement and the full execution of each solver. The coefficient
for this total cost may depend on G. The request-size factor C(m) is computable. -/
def CellOptimizations (q ordinary subgroup : ICode) (C d b coeff : ℕ)
    (g : Fin (Fintype.card G) ≃ G) (T : Survivor P m κ)
    (B : Branch G n e k) (S : Finset (Fin n)) (accept : Value → Prop) :=
  ∀ h : Fin (Fintype.card T.L) ≃ T.L,
    let input := packingInput m κ (cellInput g T B S h)
    let N := 2 + P.dimensions
    -- Each request has size at most C · N in either mode.
    (CountedRuns q (chargedCall ordinary (optimizationRequest g false C N))
      1 d b P.dimensions input accept coeff) ∨
    (CountedRuns q (chargedCall subgroup (optimizationRequest h true C N))
      (Fintype.card T.L) d b P.dimensions input accept coeff)

/-- Claim 9.D. Each local assignment carries its original label and cost. On every
preserved branch the list matches the local label of X at no higher cost. -/
def CellAnswer (g : Fin (Fintype.card G) ≃ G) (T : Survivor P m κ)
    (B : Branch G n e k) (S : Finset (Fin n)) (out : Value) :=
  ∃ xs : List (TableAssignment G e k), xs.length ≤ Fintype.card G ∧
    out = .ofList (fun A ↦ .pair (flowOutput g A)
      (.pair (.groupIndex g (totalLabel P A)) (.rat (P.cost A)))) xs ∧
    (∀ A ∈ xs, LocalChoice P B S A) ∧
    ∀ X, Chosen P X → Preserved T B X →
      ∃ A ∈ xs, totalLabel P A = totalLabel P (inCell P B S X) ∧
        P.cost A ≤ P.cost (inCell P B S X)

/-- Equation (9.4). Switch the cheap internal arcs in the short-return case. -/
def SwitchesInto (T : Survivor P m κ) (S : Finset (Fin n)) (φ : Fin n → G) :=
  ∀ i, T.D.D.tail i ∈ S → T.D.D.head i ∈ S → T.D.D.tail i ≠ T.D.D.head i →
    T.D.price.val i ≤ δ*T.scale →
    T.D.D.gain i + φ (T.D.D.tail i) - φ (T.D.D.head i) ∈ T.L

/-! ### Restricting a cell

Keep the original indices. Outside the cell, set capacities to zero and allow
only the zero entry at each table. A table assigned to the cell must have zero
trace at every outside terminal. In the short-return case also apply the cost
cutoff at a gap in the list of prices. -/

section
open Finset
variable {C : Table G} {q : Triple} {h : G} {c b : ℚ}
omit [AddCommGroup G] [Fintype G]

private theorem cellSubroutine_aux_price (ha : C.offers q h c) (hb : C.offers q h b) : c = b :=
  (Prod.mk.inj (Prod.mk.inj (LocalFlows.unique_entry ha hb rfl)).2).2

private def cellSubroutine_aux_gap (C : Table G) (s : ℚ) :=
  ∀ i, (C.row i).c ≤ 2*s → (C.row i).c ≤ s

local notation "gapD" => cellSubroutine_aux_gap

private theorem cellSubroutine_aux_gapExists {z : ℕ} {a : ℚ} (hz : C.size ≤ z) (ha : 0 < a) :
    ∃ i : Fin (z+1), gapD C (2^i.val * a) := by
  by_contra! h
  unfold cellSubroutine_aux_gap at h
  push Not at h
  choose f hh hl using h
  have ne (i j : Fin (z+1)) (hij : i < j) : f i ≠ f j := by
    intro he
    have h₁ : 2 * (2^i.val * a) ≤ 2^j.val * a := by
      rw [← mul_assoc,← pow_succ']
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hij) ha.le
    have h₂ := hh i
    rw [he] at h₂
    exact (hl j).not_ge (h₂.trans h₁)
  have hf : Function.Injective f := by
    intro i j h
    rcases lt_trichotomy i j with he|he|he
    · exact (ne i j he h).elim
    · exact he
    · exact (ne j i he h.symm).elim
  have hcard := Fintype.card_le_of_injective f hf
  simp only [Fintype.card_fin] at hcard
  omega

private theorem cellSubroutine_aux_gapApply {s : ℚ} (hg : gapD C s)
    (ho : C.offers q h c) (hc : c ≤ 2*s) : c ≤ s := by
  obtain ⟨i,hi⟩ := ho
  simpa [hi] using hg i (by simpa [hi] using hc)

private theorem cellSubroutine_aux_cutSplit [AddCommGroup G]
    {R : Table G} {s : ℚ} (hg : gapD C s)
    (hc : ∀ ⦃q h c⦄, C.offers q h c → 0 ≤ c)
    (hr : ∀ q h c, R.offers q h c ↔ C.offers q h c ∧ c ≤ s)
    (ht : C.Splitting) : R.Splitting := by
  intro q x c r y b hq hy
  obtain ⟨ha,hc'⟩ := (hr _ _ _).mp hq
  obtain ⟨hb,hd⟩ := (hr _ _ _).mp hy
  obtain ⟨D,h₁,h₂,h₃,hp⟩ := ht ha hb
  refine ⟨D,h₁,h₂,h₃,?_⟩
  intro m hm z
  obtain ⟨p,ho,hle⟩ := hp m hm z
  refine ⟨p,fun j ↦ (hr _ _ _).mpr ⟨ho j,?_⟩,hle⟩
  let f (i) : Fin 2 := if z i = j then 0 else 1
  obtain ⟨u,hu,hu'⟩ := hp 2 (by decide) f
  have he : p j = u 0 := cellSubroutine_aux_price (ho j) (by simpa [f] using hu 0)
  rw [Fin.sum_univ_two] at hu'
  exact cellSubroutine_aux_gapApply hg (ho j) (by linarith [hc (hu 1)])

private theorem cellSubroutine_aux_box [AddCommGroup G] [Fintype G] {R : Table G}
    (ht : C.Splitting) (l u : Triple)
    (hr : ∀ q h c, R.offers q h c ↔ C.offers q h c ∧ l ≤ q ∧ q ≤ u) :
    R.Splitting := by
  apply ((splittingAndInterpolation C).2 ht).2.2 l u 0 (fun _ ↦ 0) (fun _ ↦ 0)
    R (by simp [W]) ⟨0,0,by simp⟩ ⟨0,0,by simp⟩
  intro q h c
  rw [hr]
  simp [and_assoc,and_left_comm,and_comm]

private theorem cellSubroutine_aux_single [AddCommGroup G]
    (ht : ∀ q h c, C.offers q h c ↔ q = 0 ∧ h = 0 ∧ c = 0) :
    C.Splitting := by
  intro q x c r y d ha hb
  obtain ⟨rfl,rfl,rfl⟩ := (ht _ _ _).mp ha
  obtain ⟨rfl,rfl,rfl⟩ := (ht _ _ _).mp hb
  refine ⟨⟨0,0,0⟩,by simp,by simp,fun i ↦ Fin.elim0 i,fun s _ z ↦ ?_⟩
  exact ⟨0,by simp [ht],by simp⟩

private def cellSubroutine_aux_keep (C : Table G) (p : Entry G → Prop) :=
  (List.finRange C.size).filter fun i ↦ decide (p (C.row i))

local notation "keepD" => cellSubroutine_aux_keep

private def cellSubroutine_aux_slice (C : Table G) (p : Entry G → Prop)
    (hn : 0 < (keepD C p).length) : Table G where
  size := (keepD C p).length
  row i := C.row ((keepD C p).get i)
  nonempty := hn
  valid _ := C.valid _
  distinct := fun _ _ e ↦
    (List.nodup_iff_injective_get.mp ((List.nodup_finRange C.size).filter (fun i ↦ decide (p (C.row i))))) (C.distinct e)

private theorem cellSubroutine_aux_sliceEq {p : Entry G → Prop} {hn : 0 < (keepD C p).length} :
    (cellSubroutine_aux_slice C p hn).offers q h c ↔ C.offers q h c ∧ p ⟨q,h,c⟩ := by
  constructor
  · rintro ⟨i,hi⟩
    change C.row ((keepD C p).get i) = _ at hi
    exact ⟨⟨_,hi⟩,hi ▸ of_decide_eq_true (List.mem_filter.mp (List.get_mem (keepD C p) i)).2⟩
  · rintro ⟨⟨i,hi⟩,hp⟩
    have hh : i ∈ keepD C p := by simp [cellSubroutine_aux_keep,hi,hp]
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hh
    exact ⟨j,hi⟩

end

section
open Finset
variable (T : Survivor P m κ) (B : Branch G n e k) (S : Finset (Fin n))
local notation "keepD" => cellSubroutine_aux_keep
local notation "gapD" => cellSubroutine_aux_gap

include T in
private theorem cellSubroutine_aux_cap :
    P.Valid ∧ Function.Injective (fun ji : Fin k × Fin 3 ↦ P.terminals ji.1 ji.2) ∧
    (∀ i, 0 < P.price.val i) ∧ (∀ j q h c, (P.table j).offers q h c → 0 ≤ c) ∧
    ∀ X Y, ResidualFlow P X → ResidualFlow P Y → P.cost X = P.cost Y →
      X.x = Y.x ∧ X.q = Y.q := by
  obtain ⟨O,⟨_,_,hv,hs,_,_,_,hp,hz,_,hu⟩,⟨hd,hc,hl,ht,_⟩,cap,off⟩ := T.test.1
  refine ⟨⟨by rw [hd]; exact hv.1,fun j ↦ ?_⟩,by rw [ht]; exact hs,by rw [hc]; exact hp,
    ?_,?_⟩
  · apply cellSubroutine_aux_box (hv.2 j) (fun _ ↦ -((m-1 : ℕ) : ℤ))
      (fun _ ↦ ((m-1 : ℕ) : ℤ))
    intro q h c
    rw [off]
    refine and_congr_right fun _ ↦ ?_
    simp only [Pi.le_def]
    exact ⟨fun hh ↦ ⟨fun i ↦ by have := hh i; omega,fun i ↦ by have := hh i; omega⟩,
      fun ⟨a,b⟩ i ↦ by have := a i; have := b i; omega⟩
  · intro j q h c he
    obtain ⟨a,ha⟩ := ((off j _ _ _).mp he).1
    simpa [ha] using (hz j).2 a
  · have lift (X) (hx : ResidualFlow P X) : ResidualFlow O X := by
      refine ⟨⟨rfl,?_⟩,hl ▸ hx.2.1,fun i ↦ ?_,fun j ↦ ((off j _ _ _).mp (hx.2.2.2 j)).1⟩
      · simpa only [FlowBalance,hd,ht] using hx.1.2
      · have he := hx.2.2.1 i
        rw [cap] at he
        exact he.trans (min_le_left ..)
    intro X Y hx hy he
    have h := hu X Y (lift X hx) (lift Y hy)
    have eq := h.1 (by simpa only [TableGraph.cost,hc] using he)
    exact ⟨eq,h.2 eq⟩

include T in
private theorem cellSubroutine_aux_size (j : Fin k) : (P.table j).size ≤ Z m := by
  obtain ⟨O,⟨h,hg,_⟩,_,_,off⟩ := T.test.1
  let C := P.table j
  have hm : 2 ≤ m := h.trans hg
  have hb (i : Fin C.size) (a) : ((C.row i).q a).natAbs ≤ m-1 :=
    ((off j _ _ _).mp ⟨i,rfl⟩).2 a
  let f := fun i : Fin C.size ↦ ((C.row i).h,fun a : Fin 3 ↦
    (⟨((C.row i).q a + ↑(m-1 : ℕ)).toNat,by have := hb i a; omega⟩ : Fin (2*m-1)))
  have hf : Function.Injective f := by
    intro i l he
    obtain ⟨hh,hq⟩ := Prod.mk.inj he
    refine C.distinct (Prod.ext (funext fun a ↦ ?_) hh)
    have ht := congrArg Fin.val (congrFun hq a)
    dsimp only at ht ⊢
    have := hb i a
    have := hb l a
    omega
  have ht := Fintype.card_le_of_injective f hf
  simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin] at ht
  exact ht.trans (Nat.mul_le_mul_right _ hg)

private theorem cellSubroutine_aux_tau : 0 < τ m T.scale := by
  have := partitionSubroutine_aux_scale T
  unfold τ δ; positivity

private def cellSubroutine_aux_limit (j : Fin k) :=
  (2 : ℚ)^(pick (cellSubroutine_aux_gapExists (cellSubroutine_aux_size T j)
    (cellSubroutine_aux_tau T))).val * τ m T.scale

local notation "limitD" => cellSubroutine_aux_limit

private theorem cellSubroutine_aux_limitSpec (j : Fin k) :
    τ m T.scale ≤ limitD T j ∧ limitD T j ≤ δ*T.scale/2 ∧ gapD (P.table j) (limitD T j) := by
  have ht := cellSubroutine_aux_tau T
  let a := pick (cellSubroutine_aux_gapExists (cellSubroutine_aux_size T j) ht)
  refine ⟨le_mul_of_one_le_left ht.le (one_le_pow₀ (by norm_num)),?_,pick_spec (cellSubroutine_aux_gapExists (cellSubroutine_aux_size T j) ht)⟩
  calc
    _ ≤ (2:ℚ)^Z m * τ m T.scale := mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) (Nat.le_of_lt_succ a.isLt)) ht.le
    _ = _ := by unfold τ; rw [pow_succ]; field_simp

private def cellSubroutine_aux_here (j : Fin k) := j ∉ B.tables ∧ B.owner j ∈ S
private def cellSubroutine_aux_inside (P : TableGraph G n e k) (B : Branch G n e k)
    (S : Finset (Fin n)) (i : Fin e) := i ∉ B.arcs ∧ P.D.tail i ∈ S ∧ P.D.head i ∈ S

local notation "hereD" => cellSubroutine_aux_here
local notation "insideD" => cellSubroutine_aux_inside

private def cellSubroutine_aux_filter (cut : Bool) (j : Fin k) (a : Entry G) :=
  ((a.q,a.h) ≠ (0,0) → hereD B S j) ∧
  (∀ i, P.terminals j i ∉ S → a.q i = 0) ∧ (cut = true → a.c ≤ limitD T j)

local notation "filterD" => cellSubroutine_aux_filter

private theorem cellSubroutine_aux_hasZero (cut : Bool) (j : Fin k) :
    0 < (keepD (P.table j) (filterD T B S cut j)).length := by
  obtain ⟨i,hi⟩ := (partitionSubroutine_aux_bounds T).2.2 j
  have hl := (cellSubroutine_aux_tau T).le.trans (cellSubroutine_aux_limitSpec T j).1
  exact List.length_pos_of_mem (a := i) (by
    simp [cellSubroutine_aux_keep,hi,cellSubroutine_aux_filter,hl])

private def cellSubroutine_aux_local (cut : Bool) : TableGraph G n e k where
  D := P.D
  price := P.price
  lo := 0
  hi i := if insideD P B S i then P.hi i else 0
  terminals := P.terminals
  table j := cellSubroutine_aux_slice (P.table j) (filterD T B S cut j)
    (cellSubroutine_aux_hasZero T B S cut j)
  prices j :=
    let f := (keepD (P.table j) (filterD T B S cut j)).get
    ⟨(P.prices j).num ∘ f,(P.prices j).den ∘ f,fun _ ↦ (P.prices j).pos _⟩
  displayed _ _ := P.displayed _ _
  target := 0

end

section
open Finset
variable (T : Survivor P m κ) (B : Branch G n e k) (S : Finset (Fin n))
local notation "limitD" => cellSubroutine_aux_limit
local notation "hereD" => cellSubroutine_aux_here
local notation "insideD" => cellSubroutine_aux_inside
local notation "rawD" => cellSubroutine_aux_local

private theorem cellSubroutine_aux_offer (cut : Bool) (j : Fin k) (q h c) :
    ((rawD T B S cut).table j).offers q h c ↔
    (P.table j).offers q h c ∧ ((q,h) ≠ (0,0) → hereD B S j) ∧
      (∀ i, P.terminals j i ∉ S → q i = 0) ∧ (cut = true → c ≤ limitD T j) :=
  cellSubroutine_aux_sliceEq

private theorem cellSubroutine_aux_initial (j : Fin k) :
    ((rawD T B S false).table j).Splitting := by
  have hz := (partitionSubroutine_aux_bounds T).2.2 j
  by_cases hj : hereD B S j
  · let l := fun i ↦ if P.terminals j i ∈ S then residualProblem_aux_low (P.table j) i else 0
    let u := fun i ↦ if P.terminals j i ∈ S then residualProblem_aux_high (P.table j) i else 0
    apply cellSubroutine_aux_box ((cellSubroutine_aux_cap T).1.2 j) l u
    intro q h c
    rw [cellSubroutine_aux_offer]
    refine and_congr_right fun hq ↦ ?_
    obtain ⟨hl,hu⟩ := residualProblem_aux_box hq
    constructor
    · rintro ⟨_,he,_⟩
      constructor <;> intro i <;> by_cases hi : P.terminals j i ∈ S
      · simpa [l,hi] using hl i
      · simp [l,hi,he i hi]
      · simpa [u,hi] using hu i
      · simp [u,hi,he i hi]
    · rintro ⟨hl,hu⟩
      exact ⟨fun _ ↦ hj,fun i hi ↦ le_antisymm (by simpa [u,hi] using hu i)
        (by simpa [l,hi] using hl i),by simp⟩
  · apply cellSubroutine_aux_single
    intro q h c
    rw [cellSubroutine_aux_offer]
    constructor
    · rintro ⟨ha,hb,_⟩
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (not_not.mp (mt hb hj))
      exact ⟨rfl,rfl,cellSubroutine_aux_price ha hz⟩
    · rintro ⟨rfl,rfl,rfl⟩
      simp [hz]

private theorem cellSubroutine_aux_valid (cut : Bool) : (rawD T B S cut).Valid := by
  refine ⟨(cellSubroutine_aux_cap T).1.1,fun j ↦ ?_⟩
  cases cut
  · exact cellSubroutine_aux_initial T B S j
  · apply cellSubroutine_aux_cutSplit (s := limitD T j) _ _ _
      (cellSubroutine_aux_initial T B S j)
    · intro i hi
      have ho : ((rawD T B S false).table j).offers _ _ _ := ⟨i,rfl⟩
      exact cellSubroutine_aux_gapApply (cellSubroutine_aux_limitSpec T j).2.2
        ((cellSubroutine_aux_offer _ _ _ _ _ _ _ _).mp ho).1 hi
    · intro q h c ho
      exact (cellSubroutine_aux_cap T).2.2.2.1 j q h c
        ((cellSubroutine_aux_offer _ _ _ _ _ _ _ _).mp ho).1
    · intro q h c
      simp [cellSubroutine_aux_offer,and_assoc]

private theorem cellSubroutine_aux_dim (cut : Bool) :
    (rawD T B S cut).dimensions ≤ P.dimensions := by
  refine Nat.add_le_add_left (sum_le_sum fun j _ ↦ card_le_card ?_) _
  intro q h
  obtain ⟨i,_,rfl⟩ := mem_image.mp h
  exact ((cellSubroutine_aux_offer T B S cut j _ _ _).mp ⟨i,rfl⟩).1.mem

private def cellSubroutine_aux_balance (P : TableGraph G n e k) (B : Branch G n e k)
    (S : Finset (Fin n)) : Vec ℤ n :=
  fun v ↦ if v ∈ S then -(P.D.outflow B.fixed.x +
    ∑ j, contribution (P.terminals j) (B.fixed.q j)) v else 0

local notation "balD" => cellSubroutine_aux_balance

omit [Fintype G] in
private theorem cellSubroutine_aux_localBalance {A : TableAssignment G e k}
    (ha : LocalChoice P B S A) : FlowBalance P (balD P B S) A.x A.q := by
  funext v
  by_cases hv : v ∈ S
  · simpa only [cellSubroutine_aux_balance,ite_eq_left hv] using ha.2.2.2.2 v hv
  have ht (i) (h : P.D.tail i = v) : A.x i = 0 :=
    by_contra fun hn ↦ hv (h ▸ (ha.2.2.1 i hn).2.1)
  have hh (i) (h : P.D.head i = v) : A.x i = 0 :=
    by_contra fun hn ↦ hv (h ▸ (ha.2.2.1 i hn).2.2)
  have hq (j i) (h : P.terminals j i = v) : A.q j i = 0 :=
    (ha.2.2.2.1 j).2.2 i (h.symm ▸ hv)
  simp [cellSubroutine_aux_balance,hv,ArcEndpoints.outflow,contribution,Finset.sum_apply,
    show ∀ i, (if P.D.tail i = v then A.x i else 0) = 0 from fun i ↦ by split; exact ht i ‹_›; rfl,
    show ∀ i, (if P.D.head i = v then A.x i else 0) = 0 from fun i ↦ by split; exact hh i ‹_›; rfl,
    show ∀ j i, (if P.terminals j i = v then A.q j i else 0) = 0 from
      fun j i ↦ by split; exact hq j i ‹_›; rfl]

private theorem cellSubroutine_aux_ordinary (cut : Bool) (Y : TableAssignment G e k) :
    Ordinary (rawD T B S cut) (.inl (balD P B S)) 0 Y ↔
      LocalChoice P B S Y ∧ (cut = true → ∀ j, Y.c j ≤ limitD T j) := by
  have hh := (partitionSubroutine_aux_bounds T).2.1
  constructor
  · rintro ⟨⟨_,hb⟩,hl,hu,ht⟩
    have h (j) := (cellSubroutine_aux_offer T B S cut j _ _ _).mp (ht j)
    have he (i) (hi : ¬ insideD P B S i) : Y.x i = 0 :=
      le_antisymm (by simpa [cellSubroutine_aux_local,hi] using hu i) (hl i)
    refine ⟨⟨hl,fun i ↦ ?_,fun i h ↦ by_contra fun hn ↦ h (he i hn),
      fun j ↦ ⟨(h j).1,(h j).2.1,(h j).2.2.1⟩,fun v hv ↦ ?_⟩,
      fun ht j ↦ (h j).2.2.2 ht⟩
    · by_cases hi : insideD P B S i
      · simpa [cellSubroutine_aux_local,hi] using hu i
      · rw [he i hi]; exact hh i
    · simpa only [cellSubroutine_aux_balance,cellSubroutine_aux_local,ite_eq_left hv] using congrFun hb v
  · rintro ⟨ha,hc⟩
    refine ⟨⟨rfl,cellSubroutine_aux_localBalance (P := P) B S ha⟩,ha.1,fun i ↦ ?_,
      fun j ↦ (cellSubroutine_aux_offer _ _ _ _ _ _ _ _).mpr
        ⟨(ha.2.2.2.1 j).1,(ha.2.2.2.1 j).2.1,(ha.2.2.2.1 j).2.2,fun h ↦ hc h j⟩⟩
    by_cases h : insideD P B S i
    · simpa [cellSubroutine_aux_local,h] using ha.2.1 i
    · have he := not_not.mp (mt (ha.2.2.1 i) h)
      simp [cellSubroutine_aux_local,h,he]

end

section
open Finset
variable (T : Survivor P m κ) (B : Branch G n e k) (S : Finset (Fin n))
local notation "hereD" => cellSubroutine_aux_here
local notation "insideD" => cellSubroutine_aux_inside

local notation "balD" => cellSubroutine_aux_balance

variable {T B S}

private theorem cellSubroutine_aux_large (hb : CellBranch T B) {p : BallPair n}
    (hp : p ∈ B.pairs) (hc : CoversCell T p S) :
    (S : Set (Fin n)) ⊆ largeIntersection T.D.D T.dist p := by
  intro v hv
  have hr := (hb.2.1.2 p hp).2
  have hl : NearBy T.D.D T.dist p.u v p.plus := hc true hv
  have ht : NearBy T.D.D T.dist v p.v p.minus := hc false hv
  obtain ⟨W,a,b,c⟩ := hl
  obtain ⟨U,d,e,f⟩ := ht
  exact ⟨⟨W,a,b,c.trans (hr true).2.1⟩,⟨U,d,e,f.trans (hr false).2.1⟩⟩

private theorem cellSubroutine_aux_major (hb : CellBranch T B) (hs : Cell T B S)
    {j : Fin k} (hj : hereD B S j) : Majority P S j ∧ j ∉ T.reserved := by
  obtain ⟨F,_,hr,_,_,_,he,_,ha⟩ := hb.2.2
  have h : j ∉ F.guessedTables := fun H ↦ hj.1 (he.symm ▸ mem_union_left _ H)
  have hh := ha j h
  rw [AssignTable,ite_eq_right hj.1] at hh
  obtain ⟨U,hu,ho,hm⟩ := hh
  rw [partitionSubroutine_aux_equal hu hs ho hj.2] at hm
  exact ⟨hm,fun H ↦ h (hr H)⟩

omit [Fintype G] [AddCommGroup G] in
private theorem cellSubroutine_aux_mono {U V : Set (Fin n)} {j : Fin k}
    (h : U ⊆ V) (hm : Majority P U j) : Majority P V j :=
  hm.trans (card_le_card fun _ hi ↦ mem_filter.mpr ⟨mem_univ _,h (mem_filter.mp hi).2⟩)

open LocalFlows in
private theorem cellSubroutine_aux_replace (hb : CellBranch T B) (hs : Cell T B S)
    {p : BallPair n} (hp : p ∈ B.pairs) (hc : CoversCell T p S)
    (hl : ¬NearBy T.D.D T.dist p.v p.u (5*δ))
    {X Y : TableAssignment G e k} (hx : Chosen P X) (hr : Preserved T B X)
    (hy : LocalChoice P B S Y) (hle : P.cost Y ≤ P.cost (inCell P B S X)) :
    Y.x = (inCell P B S X).x ∧ Y.q = (inCell P B S X).q ∧
      P.cost Y = P.cost (inCell P B S X) := by
  let A := inCell P B S X
  have ha : LocalChoice P B S A := (hr.1.2.2 S hs).1
  let z := encode X + (encode Y - encode A)
  let W := decode z
  have arcEq (i) : W.x i = if insideD P B S i then Y.x i else X.x i := by
    change X.x i + (Y.x i - A.x i) = _
    by_cases hi : insideD P B S i
    · unfold cellSubroutine_aux_inside at hi ⊢
      simp only [A,inCell,ite_eq_left hi]
      abel
    · have H : Y.x i = 0 := not_not.mp (mt (hy.2.2.1 i) hi)
      unfold cellSubroutine_aux_inside at hi ⊢
      simp only [A,inCell,ite_eq_right hi,H,sub_zero,add_zero]
  have tableEq (j) :
      (W.q j,W.h j,W.c j) =
        if hereD B S j then (Y.q j,Y.h j,Y.c j) else (X.q j,X.h j,X.c j) := by
    change (X.q j,X.h j,X.c j) + ((Y.q j,Y.h j,Y.c j) - (A.q j,A.h j,A.c j)) = _
    by_cases hj : hereD B S j
    · unfold cellSubroutine_aux_here at hj ⊢
      simp only [A,inCell,ite_eq_left hj]
      abel
    · have he := unique_entry (hy.2.2.2.1 j).1 ((partitionSubroutine_aux_bounds T).2.2 j)
        (not_not.mp (mt (hy.2.2.2.1 j).2.1 hj))
      rw [he]
      unfold cellSubroutine_aux_here at hj ⊢
      simp only [A,inCell,ite_eq_right hj,sub_self,add_zero]
  have hw : ResidualFlow P W := by
    refine ⟨⟨rfl,?_⟩,fun i ↦ ?_,fun i ↦ ?_,fun j ↦ ?_⟩
    · have ha' : net P (encode A) = balD P B S := cellSubroutine_aux_localBalance B S ha
      have hy' : net P (encode Y) = balD P B S := cellSubroutine_aux_localBalance B S hy
      change net P z = 0
      unfold z
      rw [map_add,map_sub,ha',hy',sub_self,add_zero]
      exact hx.1.1.2
    · rw [arcEq]
      split
      · rw [(partitionSubroutine_aux_bounds T).1]; exact hy.1 i
      · exact hx.1.2.1 i
    · rw [arcEq]; split
      · exact hy.2.1 i
      · exact hx.1.2.2.1 i
    · have ht := tableEq j
      split at ht <;> simp only [Prod.mk.injEq] at ht <;> rw [ht.1,ht.2.1,ht.2.2]
      · exact (hy.2.2.2.1 j).1
      · exact hx.1.2.2.2 j
  have hprice : P.cost W = P.cost X + (P.cost Y - P.cost A) := by
    change price P z = _
    unfold z
    rw [map_add,map_sub]
    rfl
  have heq : P.cost Y = P.cost A := by
    refine le_antisymm hle (le_of_not_gt fun hlt ↦ ?_)
    have hin := cellSubroutine_aux_large hb hp hc
    refine hr.2.2 S hs p hp hc hl ⟨W,hw,by rw [hprice]; exact add_lt_of_neg_right _ (sub_neg.mpr hlt),
      fun i hi ↦ ?_,fun j hj ↦ ?_⟩
    · rw [arcEq] at hi
      split at hi
      · next h => exact ⟨hin h.2.1,hin h.2.2⟩
      · contradiction
    · have ht := tableEq j
      split at ht
      · next H =>
        simp only [Prod.mk.injEq] at ht
        refine ⟨cellSubroutine_aux_mono hin (cellSubroutine_aux_major hb hs H).1,fun i hi ↦ ?_⟩
        have h := mt (@hin (P.terminals j i)) hi
        have hq := (ha.2.2.2.1 j).2.2 i h
        unfold cellSubroutine_aux_here at H
        simp only [A,inCell,ite_eq_left H] at hq
        exact ⟨hq,ht.1.symm ▸ (hy.2.2.2.1 j).2.2 i h⟩
      · simp only [Prod.mk.injEq] at ht
        exact (hj (Prod.ext ht.1.symm ht.2.1.symm)).elim
  obtain ⟨he,hq⟩ := (cellSubroutine_aux_cap T).2.2.2.2 W X hw hx.1
    (by rw [hprice,heq,sub_self,add_zero])
  refine ⟨funext fun i ↦ ?_,funext fun j ↦ ?_,heq⟩
  · by_cases hi : insideD P B S i
    · have h := congrFun he i
      rw [arcEq,ite_eq_left hi] at h
      unfold cellSubroutine_aux_inside at hi
      simpa only [inCell,ite_eq_left hi] using h
    · exact (not_not.mp (mt (hy.2.2.1 i) hi)).trans (not_not.mp (mt (ha.2.2.1 i) hi)).symm
  · by_cases hj : hereD B S j
    · have h := tableEq j
      rw [ite_eq_left hj] at h
      unfold cellSubroutine_aux_here at hj
      simpa only [inCell,ite_eq_left hj] using (Prod.mk.inj h).1.symm.trans (congrFun hq j)
    · exact (Prod.mk.inj (not_not.mp (mt (hy.2.2.2.1 j).2.1 hj))).1.trans
        (Prod.mk.inj (not_not.mp (mt (ha.2.2.2.1 j).2.1 hj))).1.symm

end

/-! ### Short returns and equation (9.4)

The two walks closed by the same return path have gains in the subgroup.
Subtracting those gains gives the switched arc label. -/

section
open GroupSFM

omit [Fintype G] [AddCommGroup G] in
theorem walkHeadCost {V E : Type} {D : GainMultidigraph V E G} (d : E → ℚ)
    (y : V → ℚ) (h : ∀ a, y (D.head a) ≤ d a) (hy : ∀ x, 0 ≤ y x)
    {x z : V} {l : List E} (hf : Follows D x l z) (hx : x ≠ z) : y z ≤ (l.map d).sum := by
  induction l generalizing x with
  | nil => exact (hx hf).elim
  | cons a l ih =>
    have hn (a : E) := (hy _).trans (h a)
    rw [List.map_cons,List.sum_cons]
    by_cases he : D.head a = z
    · rw [← he]
      exact (h a).trans (le_add_of_nonneg_right
        (List.sum_nonneg (fun b hb ↦ by obtain ⟨a,_,rfl⟩ := List.mem_map.mp hb; exact hn a)))
    · exact (ih hf.2 he).trans (le_add_of_nonneg_left (hn _))

private theorem cellSubroutine_aux_switchAlong (T : Survivor P m κ) (u v : Fin n)
    (i : Fin T.f) (hneq : T.D.D.tail i ≠ T.D.D.head i)
    (hi : T.D.price.val i ≤ δ*T.scale)
    (W : Walk T.D.D) (hw : W.start = v) (hw' : W.finish = u)
    (hwc : (W.arcs.map T.dist).sum ≤ 5*δ)
    (φ : Fin n → G)
    (paths : ∀ x, x = T.D.D.tail i ∨ x = T.D.D.head i →
      (∃ Q : Walk T.D.D, Q.start = u ∧ Q.finish = x ∧ Q.gain = φ x ∧
        (Q.arcs.map T.dist).sum ≤ 2*δ) ∧
      (∃ R : Walk T.D.D, R.start = x ∧ R.finish = v ∧ (R.arcs.map T.dist).sum ≤ 2*δ)) :
    T.D.D.gain i + φ (T.D.D.tail i) - φ (T.D.D.head i) ∈ T.L := by
  let D := T.D.D
  have hscale := partitionSubroutine_aux_scale T
  have hle (a : Fin T.f) : T.y.val (D.head a) ≤ T.dist a :=
    le_add_of_nonneg_left (div_nonneg (testingCostEstimate_aux_nonneg T.test a) hscale.le)
  have hy := T.charges.1.1
  have closed (x z : Fin n) (l : List (Fin T.f)) (hf : Follows D x l z)
      (he : z = x) (hc : (l.map T.dist).sum < 1) : (l.map D.gain).sum ∈ T.L := by
    by_contra hn
    exact hc.not_ge (T.charges.2 ⟨x,z,l,hf⟩ he hn)
  obtain ⟨⟨Q,hq,hq',gq,bq⟩,R,hr,hr',br⟩ := paths _ (Or.inl rfl)
  obtain ⟨⟨U,hu,hu',gu,bu⟩,S,hs,hs',bs⟩ := paths _ (Or.inr rfl)
  have hf (L : Walk D) {a b : Fin n} (h : L.start = a) (h' : L.finish = b) :
      Follows D a L.arcs b := h ▸ h' ▸ L.follows
  have returnPath (L : Walk D) {x} (h : L.start = x) (h' : L.finish = v) :
      Follows D x (L.arcs ++ W.arcs) u :=
    (follows_append _ _).mpr ⟨v, hf L h h', hf W hw hw'⟩
  have back : ∃ l, Follows D (D.head i) l u ∧
      (l.map T.dist).sum ≤ 7*δ ∧ T.y.val (D.head i) + (l.map T.dist).sum ≤ 9*δ := by
    by_cases he : D.head i = u
    · have hc := walkHeadCost T.dist T.y.val hle hy (returnPath R hr hr') (by exact he ▸ hneq)
      rw [List.map_append, List.sum_append] at hc
      refine ⟨[], he, by norm_num [δ], ?_⟩
      rw [he, List.map_nil, List.sum_nil]
      unfold δ at *
      linarith
    · have hc := walkHeadCost T.dist T.y.val hle hy (hf U hu hu') (Ne.symm he)
      refine ⟨_, returnPath S hs hs', ?_, ?_⟩ <;>
        rw [List.map_append, List.sum_append] <;> unfold δ at * <;> linarith
  obtain ⟨l,hl,hb,hc⟩ := back
  have hdiv := (div_le_iff₀ hscale).mpr hi
  have h₁ := closed u u (Q.arcs ++ i :: l)
    ((follows_append _ _).mpr ⟨D.tail i, hf Q hq hq', rfl, hl⟩) rfl (by
      rw [List.map_append, List.sum_append,List.map_cons,List.sum_cons]
      change _ + (T.D.price.val i / T.scale + T.y.val (D.head i) + _) < 1
      unfold δ at *
      linarith)
  have h₂ := closed u u (U.arcs ++ l)
    ((follows_append _ _).mpr ⟨D.head i, hf U hu hu', hl⟩) rfl (by
      rw [List.map_append, List.sum_append]
      unfold δ at *
      linarith)
  rw [List.map_append,List.sum_append,List.map_cons,List.sum_cons] at h₁
  rw [List.map_append,List.sum_append] at h₂
  change Q.gain + (D.gain i + _) ∈ T.L at h₁
  change U.gain + _ ∈ T.L at h₂
  rw [gq] at h₁
  rw [gu] at h₂
  convert T.L.sub_mem h₁ h₂ using 1
  unfold D
  abel

end

section
open Finset
variable (T : Survivor P m κ) (B : Branch G n e k) (S : Finset (Fin n))

open Graphic
local notation "rowsA" => residualProblem_aux_rows
local notation "rowA" => residualProblem_aux_row

variable {B S T}

omit [Fintype G] [AddCommGroup G] in
private theorem cellSubroutine_aux_cheapest {b : Vec ℤ n}
    {Y A : TableAssignment G e k} (hy : Ordinary P (.inl b) 0 Y)
    (hmin : ∀ Z, Ordinary P (.inl b) 0 Z → P.cost Y ≤ P.cost Z)
    (ha : Ordinary P (.inl b) 0 A) (hq : Y.q = A.q) (j : Fin k) : Y.c j ≤ A.c j := by
  let W : TableAssignment G e k := ⟨Y.x,Y.q,Function.update Y.h j (A.h j),
    Function.update Y.c j (A.c j)⟩
  have hw : Ordinary P (.inl b) 0 W := by
    refine ⟨hy.1,hy.2.1,hy.2.2.1,fun i ↦ ?_⟩
    by_cases hi : i = j
    · subst i; simpa [W,hq] using ha.2.2.2 j
    · simpa [W,hi] using hy.2.2.2 i
  have he : ∑ i ∈ univ.erase j, W.c i = ∑ i ∈ univ.erase j, Y.c i :=
    sum_congr rfl fun i hi ↦ Function.update_of_ne (mem_erase.mp hi).1 _ _
  have h := hmin W hw
  unfold TableGraph.cost at h
  rw [← add_sum_erase _ Y.c (mem_univ j),← add_sum_erase _ W.c (mem_univ j),he] at h
  simpa only [W,Function.update_self,add_le_add_iff_left,add_le_add_iff_right] using h

private def cellSubroutine_aux_pool (P : TableGraph G n e k) (Y : TableAssignment G e k) :
    Pool G k (rowsA P) where
  allowed j i := decide ((rowA P j i).q = Y.q j ∧ (rowA P j i).c = Y.c j)
  label j i := (rowA P j i).h
  price _ _ := 0

local notation "poolD" => cellSubroutine_aux_pool

private def cellSubroutine_aux_from (P : TableGraph G n e k) (Y : TableAssignment G e k)
    (D : Plan k (rowsA P)) : TableAssignment G e k :=
  ⟨Y.x,Y.q,fun j ↦ ((D j).map ((poolD P Y).label j)).getD 0,Y.c⟩

local notation "fromD" => cellSubroutine_aux_from

private def cellSubroutine_aux_record (P : TableGraph G n e k) (Y : TableAssignment G e k)
    (a : G) := ((poolD P Y).records k a).map (fromD P Y)

local notation "recD" => cellSubroutine_aux_record

omit [Fintype G] in
private theorem cellSubroutine_aux_feasible {b : Vec ℤ n}
    {Y W : TableAssignment G e k} (hy : Ordinary P (.inl b) 0 Y)
    {a : G} (he : recD P Y a = some W) :
    Ordinary P (.inl b) 0 W ∧ (∑ j, W.h j) = a ∧ P.cost W = P.cost Y := by
  have hr := (poolD P Y).records_best k le_rfl a
  obtain ⟨D,hd,rfl⟩ := Option.map_eq_some_iff.mp he
  rw [hd] at hr
  refine ⟨⟨hy.1,hy.2.1,hy.2.2.1,fun j ↦ ?_⟩,?_,rfl⟩
  · obtain ⟨i,hi,ha⟩ := hr.1.1.used j j.isLt
    have he : (rowA P j i).q = Y.q j ∧ (rowA P j i).c = Y.c j := of_decide_eq_true ha
    refine ⟨residualProblem_aux_crop _ i.val,?_⟩
    change rowA P j i = _
    simp [cellSubroutine_aux_from,hi,cellSubroutine_aux_pool,← he.1,← he.2]
  · simpa [Plan.sum,cellSubroutine_aux_from] using hr.1.2

omit [Fintype G] in
private theorem cellSubroutine_aux_attains {b : Vec ℤ n}
    {Y A : TableAssignment G e k} (hy : Ordinary P (.inl b) 0 Y)
    (hmin : ∀ Z, Ordinary P (.inl b) 0 Z → P.cost Y ≤ P.cost Z)
    (ha : Ordinary P (.inl b) 0 A) (hx : Y.x = A.x) (hq : Y.q = A.q)
    (hc : P.cost Y = P.cost A) :
    ∃ W, recD P Y (∑ j, A.h j) = some W ∧ totalLabel P W = totalLabel P A ∧
      P.cost W ≤ P.cost A := by
  have hc' : Y.c = A.c := funext fun j ↦ le_antisymm
    (cellSubroutine_aux_cheapest hy hmin ha hq j)
    (cellSubroutine_aux_cheapest ha (fun Z hZ ↦ hc ▸ hmin Z hZ) hy hq.symm j)
  cases he : recD P Y (∑ j, A.h j) with
  | some W =>
    obtain ⟨_,ht,heq⟩ := cellSubroutine_aux_feasible hy he
    refine ⟨W,rfl,?_,(heq.trans hc).le⟩
    obtain ⟨D,_,rfl⟩ := Option.map_eq_some_iff.mp he
    unfold totalLabel
    rw [ht,show (fromD P Y D).x = A.x from hx]
  | none =>
    have hr := (poolD P Y).records_best k le_rfl (∑ j, A.h j)
    rw [Option.map_eq_none_iff.mp he] at hr
    have h (j) : ∃ i, rowA P j i = ⟨Y.q j,A.h j,Y.c j⟩ := by
      obtain ⟨l,hl⟩ := ha.2.2.2 j
      obtain ⟨i,hi⟩ := residualProblem_aux_available P j l
      exact ⟨i,by rw [hi,hl,hq,hc']⟩
    choose a ha using h
    exfalso
    refine hr (fun j ↦ some (a j)) ⟨Pool.Prefix.full_iff.mpr fun j ↦ ⟨a j,rfl,?_⟩,?_⟩
    · simp [cellSubroutine_aux_pool,ha]
    · simp [Plan.sum,cellSubroutine_aux_pool,ha]

end

section
open Finset
variable (T : Survivor P m κ) (B : Branch G n e k) (S : Finset (Fin n))
local notation "insideD" => cellSubroutine_aux_inside

private def cellSubroutine_aux_offset (P : TableGraph G n e k) (φ : Fin n → G)
    (j : Fin k) : Triple →+ G where
  toFun q := evaluate (φ ∘ P.terminals j) q
  map_zero' := by simp [evaluate]
  map_add' x y := by simp [evaluate,add_smul,sum_add_distrib]

private def cellSubroutine_aux_gain (P : TableGraph G n e k) (B : Branch G n e k)
    (S : Finset (Fin n)) (φ : Fin n → G) (i : Fin e) :=
  if insideD P B S i then P.D.gain i + φ (P.D.tail i) - φ (P.D.head i) else 0

end
section
open Finset
variable (T : Survivor P m κ) (B : Branch G n e k) (S : Finset (Fin n))
local notation "rawD" => cellSubroutine_aux_local

variable {T B S} {φ : Fin n → G}
local notation "offsetD" => cellSubroutine_aux_offset
local notation "gainD" => cellSubroutine_aux_gain

private theorem cellSubroutine_aux_arc (hsw : SwitchesInto T S φ)
    (a : TestArc G n)
    (ha : a ∈ (univ.filter fun i ↦ 0 < P.hi i).val.map (testArc P.toPricedGraph) +
      (T.reservedᶜ).val.bind (eligibleTransfers P T.scale))
    (ht : a.tail ∈ S) (hh : a.head ∈ S) (hn : a.tail ≠ a.head) (hc : a.cost ≤ δ*T.scale) :
    a.label + φ a.tail - φ a.head ∈ T.L := by
  have eq : univ.val.map (testArc T.D) = _ := T.test.2.2.2.2
  obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp (show a ∈ univ.val.map (testArc T.D) by
    rw [eq]; exact ha)
  exact hsw i ht hh hn hc

private theorem cellSubroutine_aux_insideGain (hb : CellBranch T B)
    (hsw : SwitchesInto T S φ) (i : Fin e) : gainD P B S φ i ∈ T.L := by
  unfold cellSubroutine_aux_gain
  split
  · next h =>
    obtain ⟨F,_,_,_,he,_,_,ha,_⟩ := hb.2.2
    have hg : i ∉ F.guessedArcs := fun H ↦ h.1 (he.symm ▸ mem_union_left _ H)
    obtain ⟨hp,hc,_⟩ := (ha i hg).1.mp h.1
    exact cellSubroutine_aux_arc hsw (testArc P.toPricedGraph i)
      (Multiset.mem_add.mpr (.inl (Multiset.mem_map.mpr ⟨i,by simp [hp],rfl⟩)))
      h.2.1 h.2.2 ((cellSubroutine_aux_cap T).1.1 i) hc
  · exact T.L.zero_mem

private theorem cellSubroutine_aux_step (hsw : SwitchesInto T S φ) {j : Fin k}
    (hj : j ∉ T.reserved) {q : Triple} {h : G} {c : ℚ}
    (ho : ((rawD T B S true).table j).offers q h c) (hu : q ∈ UnitTransferOrZero) :
    h + offsetD P φ j q ∈ T.L := by
  obtain ⟨ha,_,hh,hc⟩ := (cellSubroutine_aux_offer T B S true j _ _ _).mp ho
  have hs := partitionSubroutine_aux_scale T
  have he : c ≤ δ*T.scale/2 := (hc rfl).trans (cellSubroutine_aux_limitSpec T j).2.1
  have ht : c < T.scale := by unfold δ at *; linarith
  by_cases hq : q = 0
  · subst q
    rw [map_zero,add_zero]
    obtain ⟨O,⟨_,hm,_⟩,_⟩ := T.test.1
    exact T.contains ((Decoding.reserve T.test.2.2.2.1 hs hm
      (partitionSubroutine_aux_bounds T).2.2).outside hj ha (by
        change c < 3*T.scale
        linarith))
  obtain ⟨u,v,hq'⟩ := FlowCycles.unitNet_presentation hu
  change q = transfer u v at hq'
  have huv : u ≠ v := fun h ↦ hq (hq'.trans (by subst v; ext; simp [transfer]))
  have hne : P.terminals j u ≠ P.terminals j v := fun h ↦ huv
    (congrArg Prod.snd ((cellSubroutine_aux_cap T).2.1 (a₁ := (j,u)) (a₂ := (j,v)) h))
  have hu' : P.terminals j u ∈ S := by
    by_contra hn
    simpa [hq',transfer,huv.symm] using hh u hn
  have hv' : P.terminals j v ∈ S := by
    by_contra hn
    simpa [hq',transfer,huv] using hh v hn
  have hv : offsetD P φ j q = φ (P.terminals j u) - φ (P.terminals j v) := by
    simp [cellSubroutine_aux_offset,evaluate,hq',transfer,sub_smul,sum_sub_distrib,ite_smul]
  rw [hv,← add_sub_assoc]
  apply cellSubroutine_aux_arc hsw ⟨P.terminals j u,P.terminals j v,h,c⟩ _ hu' hv' hne
    (by change c ≤ δ*T.scale; unfold δ at *; linarith)
  obtain ⟨l,hl⟩ := ha
  apply Multiset.mem_add.mpr
  right
  refine Multiset.mem_bind.mpr ⟨j,mem_compl.mpr hj,?_⟩
  unfold eligibleTransfers
  refine Multiset.mem_bind.mpr ⟨l,by simp,?_⟩
  rw [hl]
  exact Multiset.mem_map.mpr ⟨(u,v),by simp [ht,huv,hq'],rfl⟩

end

/-! ### Switching a table to a subgroup

Lemma 4.2 gives splitting after the affine label shift in the ambient group.
Each increment is the difference of two retained labels, so the splitting
certificate also works in the subgroup. -/

section
open Finset
variable {G : Type*} [AddCommGroup G] (T : Table G) (f : Triple →+ G)

private def cellSubroutine_aux_shifted : Table G where
  size := T.size
  row i := {(T.row i) with h := (T.row i).h + f (T.row i).q}
  nonempty := T.nonempty
  valid i := T.valid i
  distinct := by
    intro i j he
    obtain ⟨hq,hh⟩ := Prod.mk.inj he
    dsimp only at hq hh
    rw [hq] at hh
    exact T.distinct (Prod.ext hq (add_right_cancel hh))

private theorem cellSubroutine_aux_shifted_iff {q x c} :
    (cellSubroutine_aux_shifted T f).offers q x c ↔ T.offers q (x - f q) c := by
  constructor
  · rintro ⟨i,hi⟩
    refine ⟨i,?_⟩
    change Entry.mk _ _ _ = _ at hi
    obtain ⟨rfl,rfl,rfl⟩ := Entry.mk.inj hi
    simp
  rintro ⟨i,hi⟩
  exact ⟨i,by simp [cellSubroutine_aux_shifted,hi]⟩

private theorem cellSubroutine_aux_shifted_row {q x c} (h : T.offers q x c) :
    (cellSubroutine_aux_shifted T f).offers q (x + f q) c := by
  simpa [cellSubroutine_aux_shifted_iff]

private def cellSubroutine_aux_Within (L : AddSubgroup G) := ∀ ⦃q x c⦄, T.offers q x c → x ∈ L

variable {T} {L : AddSubgroup G} (h : cellSubroutine_aux_Within T L)

private def cellSubroutine_aux_smaller : Table L where
  size := T.size
  row i := ⟨(T.row i).q,⟨(T.row i).h,h ⟨i,rfl⟩⟩,(T.row i).c⟩
  nonempty := T.nonempty
  valid i := T.valid i
  distinct := by
    intro i j he
    obtain ⟨hq,hh⟩ := Prod.mk.inj he
    exact T.distinct (Prod.ext hq (congrArg Subtype.val hh))

private theorem cellSubroutine_aux_smallerOffers {q} {x : L} {c} :
    (cellSubroutine_aux_smaller h).offers q x c ↔ T.offers q (x : G) c := by
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨i,congrArg (fun r : Entry L ↦ Entry.mk r.q r.h.val r.c) hi⟩
  rintro ⟨i,hi⟩
  refine ⟨i,?_⟩
  simp [cellSubroutine_aux_smaller,hi]

private theorem cellSubroutine_aux_smallerSplitting (hs : T.Splitting) : (cellSubroutine_aux_smaller h).Splitting := by
  intro q x c r y b hx hy
  obtain ⟨D,ht,hg,h₁,hp⟩ := hs ((cellSubroutine_aux_smallerOffers h).mp hx) ((cellSubroutine_aux_smallerOffers h).mp hy)
  have hm (i : Fin D.n) : D.label i ∈ L := by
    obtain ⟨p,ho,_⟩ := hp (D.n+1) (Nat.succ_pos _) Fin.castSucc
    have hv : (x : G) + D.label i ∈ L := by
      simpa [sum_filter] using h (ho i.castSucc)
    simpa using L.sub_mem hv x.property
  let D' : Changes L := ⟨D.n,D.step,fun i ↦ ⟨_,hm i⟩⟩
  refine ⟨D',ht,?_,h₁,?_⟩
  · apply Subtype.ext
    simpa [D'] using hg
  intro s hn z
  obtain ⟨p,ho,hb⟩ := hp s hn z
  refine ⟨p,fun j ↦ (cellSubroutine_aux_smallerOffers h).mpr ?_,hb⟩
  simpa [D'] using ho j

end
section
open Finset
variable (T : Survivor P m κ) (B : Branch G n e k) (S : Finset (Fin n))
local notation "rawD" => cellSubroutine_aux_local

variable {T B S} {φ : Fin n → G}
local notation "offsetD" => cellSubroutine_aux_offset

private theorem cellSubroutine_aux_within (hb : CellBranch T B) (hs : Cell T B S)
    (hsw : SwitchesInto T S φ) (j : Fin k) :
    cellSubroutine_aux_Within (cellSubroutine_aux_shifted ((rawD T B S true).table j) (offsetD P φ j)) T.L := by
  let R := rawD T B S true
  suffices ∀ q h c, (R.table j).offers q h c → h + offsetD P φ j q ∈ T.L by
    intro q x c ho
    simpa using this _ _ _ ((cellSubroutine_aux_shifted_iff _ _).mp ho)
  intro q h c ho
  by_cases hn : (q,h) = (0,0)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj hn
    simp
  have hj := (cellSubroutine_aux_major hb hs
    (((cellSubroutine_aux_offer T B S true j q h c).mp ho).2.1 hn)).2
  have hz : (R.table j).offers 0 0 0 := (cellSubroutine_aux_offer T B S true j _ _ _).mpr
    ⟨(partitionSubroutine_aux_bounds T).2.2 j,by simp,by simp,fun _ ↦
      (cellSubroutine_aux_tau T).le.trans (cellSubroutine_aux_limitSpec T j).1⟩
  obtain ⟨D,hd,hl,hu,hp⟩ := (cellSubroutine_aux_valid T B S true).2 j hz ho
  obtain ⟨p,hr,_⟩ := hp (D.n+1) (Nat.succ_pos _) Fin.castSucc
  have he : ∑ i, D.step i = q := by simpa using hd
  have hf : ∑ i, D.label i = h := by simpa using hl
  rw [← he,← hf,map_sum,← sum_add_distrib]
  refine T.L.sum_mem fun i _ ↦ cellSubroutine_aux_step (B := B) hsw hj
    (c := p i.castSucc) ?_ (hu i).1
  simpa [sum_filter] using hr i.castSucc

end

section
open Finset
variable (T : Survivor P m κ) (B : Branch G n e k) (S : Finset (Fin n))
local notation "rawD" => cellSubroutine_aux_local

local notation "balD" => cellSubroutine_aux_balance

variable {T B S} {φ : Fin n → G}
local notation "offsetD" => cellSubroutine_aux_offset
local notation "gainD" => cellSubroutine_aux_gain

local notation "smallD" => cellSubroutine_aux_smaller
local notation "shD" => cellSubroutine_aux_shifted
variable (hb : CellBranch T B) (hs : Cell T B S) (hsw : SwitchesInto T S φ)

private def cellSubroutine_aux_sub (a : T.L) : TableGraph T.L n e k where
  D := ⟨P.D.toArcEndpoints,fun i ↦ ⟨_,cellSubroutine_aux_insideGain hb hsw i⟩⟩
  price := P.price
  lo := 0
  hi := (rawD T B S true).hi
  terminals := P.terminals
  table j := smallD (cellSubroutine_aux_within hb hs hsw j)
  prices := (rawD T B S true).prices
  displayed := (rawD T B S true).displayed
  target := a

local notation "subD" => cellSubroutine_aux_sub

private theorem cellSubroutine_aux_shiftSplit (C : Table G) (f : Triple →+ G)
    (ht : C.Splitting) : (shD C f).Splitting := by
  apply ((splittingAndInterpolation C).2 ht).2.2 (residualProblem_aux_low C)
    (residualProblem_aux_high C) 0 f (fun _ ↦ 0) _ (by simp [W])
      ⟨f,0,by simp⟩ ⟨0,0,by simp⟩
  intro q h c
  rw [cellSubroutine_aux_shifted_iff]
  simp only [add_zero,sub_zero]
  constructor
  · intro ho
    have h := residualProblem_aux_box ho
    exact ⟨q,h.1,h.2,rfl,ho⟩
  · rintro ⟨u,_,_,rfl,ho⟩
    exact ho

private theorem cellSubroutine_aux_subValid (a : T.L) : (subD hb hs hsw a).Valid := by
  exact ⟨(cellSubroutine_aux_cap T).1.1,fun j ↦
    cellSubroutine_aux_smallerSplitting (cellSubroutine_aux_within hb hs hsw j)
      (cellSubroutine_aux_shiftSplit _ _ ((cellSubroutine_aux_valid T B S true).2 j))⟩

private theorem cellSubroutine_aux_subDim (a : T.L) :
    (subD hb hs hsw a).dimensions ≤ P.dimensions :=
  cellSubroutine_aux_dim T B S true

private def cellSubroutine_aux_undo (P : TableGraph G n e k) {L : AddSubgroup G}
    (φ : Fin n → G) (Y : TableAssignment L e k) : TableAssignment G e k :=
  ⟨Y.x,Y.q,fun j ↦ (Y.h j : G) - offsetD P φ j (Y.q j),Y.c⟩

local notation "undoD" => cellSubroutine_aux_undo

private theorem cellSubroutine_aux_equiv (a : T.L) (Y : TableAssignment T.L e k) :
    Ordinary (subD hb hs hsw a) (.inl (balD P B S)) 0 Y ↔
      Ordinary (rawD T B S true) (.inl (balD P B S)) 0 (undoD P φ Y) := by
  unfold Ordinary TableGraph.Choices
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    forall_congr' fun j ↦ (cellSubroutine_aux_smallerOffers
      (cellSubroutine_aux_within hb hs hsw j)).trans (cellSubroutine_aux_shifted_iff _ _)

private theorem cellSubroutine_aux_raise (a : T.L) {A : TableAssignment G e k}
    (ha : Ordinary (rawD T B S true) (.inl (balD P B S)) 0 A) :
    ∃ Y, Ordinary (subD hb hs hsw a) (.inl (balD P B S)) 0 Y ∧ undoD P φ Y = A := by
  let f (j : Fin k) : T.L := ⟨A.h j + offsetD P φ j (A.q j),
    cellSubroutine_aux_within hb hs hsw j (cellSubroutine_aux_shifted_row _ _ (ha.2.2.2 j))⟩
  let Y : TableAssignment T.L e k := ⟨A.x,A.q,f,A.c⟩
  have he : undoD P φ Y = A := by simp [cellSubroutine_aux_undo,Y,f]
  exact ⟨Y,(cellSubroutine_aux_equiv hb hs hsw a Y).mpr (he.symm ▸ ha),he⟩

omit [Fintype G] in
private theorem cellSubroutine_aux_contribution (v : Fin e → Fin n) (x : Fin e → ℤ) :
    evaluate φ (contribution v x) = evaluate (φ ∘ v) x := by
  simp only [evaluate,contribution,Finset.sum_smul]
  rw [sum_comm]
  simp [ite_smul]

private theorem cellSubroutine_aux_total (a : T.L) {Y : TableAssignment T.L e k}
    (hy : Ordinary (subD hb hs hsw a) (.inl (balD P B S)) 0 Y) :
    T.L.subtype (totalLabel (subD hb hs hsw a) Y) =
      totalLabel P (undoD P φ Y) + evaluate φ (balD P B S) := by
  have hh := ((cellSubroutine_aux_ordinary T B S true _).mp
    ((cellSubroutine_aux_equiv hb hs hsw a Y).mp hy)).1
  let w : Vec ℤ n →+ G := ⟨⟨evaluate φ,by simp [evaluate]⟩,by
    intro x y; simp [evaluate,add_smul,sum_add_distrib]⟩
  have hw (f : Fin e → Fin n) (x) :
      w (contribution f x) = evaluate (φ ∘ f) x := cellSubroutine_aux_contribution _ _
  have ht (j) : w (contribution (P.terminals j) (Y.q j)) = offsetD P φ j (Y.q j) :=
    cellSubroutine_aux_contribution _ _
  have hbal : evaluate φ (balD P B S) =
      evaluate (φ ∘ P.D.tail) Y.x - evaluate (φ ∘ P.D.head) Y.x +
        ∑ j, offsetD P φ j (Y.q j) := by
    have hf : P.D.outflow Y.x + ∑ j, contribution (P.terminals j) (Y.q j) = balD P B S :=
      hy.1.2
    change w (balD P B S) = _
    rw [← hf,ArcEndpoints.outflow,map_add,map_sub,hw,hw,map_sum]
    simp only [ht]
  have hg (i) : Y.x i • gainD P B S φ i =
      Y.x i • (P.D.gain i + φ (P.D.tail i) - φ (P.D.head i)) := by
    unfold cellSubroutine_aux_gain
    split
    · rfl
    · next h =>
      have he : Y.x i = 0 := not_not.mp (mt (hh.2.2.1 i) h)
      simp [he]
  rw [hbal]
  simp only [totalLabel,cellSubroutine_aux_undo,cellSubroutine_aux_sub,evaluate,
    map_add,map_sum,map_zsmul,AddSubgroup.subtype_apply,
    hg,smul_sub,smul_add,sum_sub_distrib,sum_add_distrib,Function.comp_apply]
  abel

end

section
local notation "eraseG" => partitionSubroutine_aux_forget
local notation "distB" => coverByPairsOfBalls_aux_dist
variable {G : Type} [AddCommGroup G] {n e : ℕ}
    (D : NetworkOpt.Digraph G n e) (d : Vec ℚ e) (v : Fin n)

private def cellSubroutine_aux_tight (i : ℕ) (x : Fin n) (a : Fin e) :=
  D.tail a = x ∧ d a + distB (eraseG D) d v i (D.head a) =
    distB (eraseG D) d v (i+1) x

local notation "tightD" => cellSubroutine_aux_tight

private def cellSubroutine_aux_tag : ℕ → Fin n → G
  | 0,_ => 0
  | i+1,x =>
    let y := cellSubroutine_aux_tag i
    if h : ∃ a, tightD D d v i x a then D.gain (pick h) + y (D.head (pick h)) else y x

local notation "tagD" => cellSubroutine_aux_tag

private theorem cellSubroutine_aux_route (hd : 0 ≤ d) (i : ℕ) (x : Fin n)
    (h : distB (eraseG D) d v i x < 1) :
    Balls.Route D d x v (distB (eraseG D) d v i x) (tagD D d v i x) := by
  induction i generalizing x with
  | zero =>
    by_cases he : x = v
    · subst x; simpa [coverByPairsOfBalls_aux_dist,cellSubroutine_aux_tag]
        using (Balls.Route.nil (D := D) (d := d) v)
    · simp [coverByPairsOfBalls_aux_dist,he] at h
  | succ i ih =>
    rw [cellSubroutine_aux_tag]
    split
    · next ha =>
      obtain ⟨ht,hc⟩ := pick_spec ha
      have hl : distB (eraseG D) d v i (D.head (pick ha)) < 1 :=
        (le_add_of_nonneg_left (show 0 ≤ d (pick ha) from hd _)).trans_lt (hc.trans_lt h)
      have p := (Balls.Route.edge (D := D) (d := d) (pick ha)).add (ih _ hl)
      rw [ht,hc] at p
      exact p
    · next ha =>
      rw [coverByPairsOfBalls_aux_dist] at h ⊢
      generalize hl : List.map _ (List.finRange e) = xs at h ⊢
      rcases (coverByPairsOfBalls_aux_minimum xs (distB (eraseG D) d v i x)).2.2 with he|he
      · rw [he] at h ⊢; exact ih _ h
      · rw [← hl] at he
        obtain ⟨a,_,he⟩ := List.mem_map.mp he
        rw [hl] at he
        split at he
        · exact (ha ⟨a,‹_›,by rw [coverByPairsOfBalls_aux_dist,hl]; exact he⟩).elim
        · exact (h.ne he.symm).elim

end

section
open Finset
variable (T : Survivor P m κ) (B : Branch G n e k) (S : Finset (Fin n))

private def cellSubroutine_aux_short (p : BallPair n) :=
  CoversCell T p S ∧ NearBy T.D.D T.dist p.v p.u (5*δ)

private def cellSubroutine_aux_phi (p : BallPair n) (w : Fin n) :=
  cellSubroutine_aux_tag T.D.D T.dist w n p.u

private theorem cellSubroutine_aux_switch (hb : CellBranch T B) {p : BallPair n} (hp : p ∈ B.pairs)
    (hh : cellSubroutine_aux_short T S p) :
    SwitchesInto T S (cellSubroutine_aux_phi T p) := by
  obtain ⟨hc,W,hw,hw',hwc⟩ := hh
  intro i ht hh hn hi
  refine cellSubroutine_aux_switchAlong T p.u p.v i hn hi W hw hw' hwc _ ?_
  intro x hx
  have h : x ∈ S := hx.elim (fun he ↦ he.symm ▸ ht) fun he ↦ he.symm ▸ hh
  obtain ⟨hf,hr⟩ := cellSubroutine_aux_large hb hp hc h
  have hd := partitionSubroutine_aux_positive T
  have lt : 2*δ < 1 := by norm_num [δ]
  have hle := (coverByPairsOfBalls_aux_iff hd lt).mp
    ((partitionSubroutine_aux_near _ _ _ _ _).mpr hf)
  obtain ⟨l,hl,hs,hg⟩ := cellSubroutine_aux_route T.D.D T.dist x hd n p.u (hle.trans_lt lt)
  exact ⟨⟨⟨p.u,x,l,hl⟩,rfl,rfl,hg,hs.trans hle⟩,hr⟩

end

section
open Finset
variable (T : Survivor P m κ) (B : Branch G n e k) (S : Finset (Fin n))
local notation "insideD" => cellSubroutine_aux_inside
local notation "rawD" => cellSubroutine_aux_local

local notation "balD" => cellSubroutine_aux_balance

variable {T B S} {φ : Fin n → G}

variable (hb : CellBranch T B) (hs : Cell T B S) (hsw : SwitchesInto T S φ)

local notation "subD" => cellSubroutine_aux_sub
local notation "undoD" => cellSubroutine_aux_undo
local notation "recD" => cellSubroutine_aux_record

private def cellSubroutine_aux_opt (P : TableGraph G n e k)
    (F : TableAssignment G e k → Prop) (z : Option (TableAssignment G e k)) :=
  match z with
  | none => ∀ A, ¬F A
  | some A => F A ∧ ∀ Y, F Y → P.cost A ≤ P.cost Y

local notation "optD" => cellSubroutine_aux_opt

omit [Fintype G] [AddCommGroup G] in
private theorem cellSubroutine_aux_reply {r : ℕ} {g : Fin r ≃ G} {y : Value}
    {F : TableAssignment G e k → Prop} (hy : MinimumFlow g P F y) :
    ∃ z, y = residualProblem_aux_option g z ∧ optD P F z := by
  rcases hy with ⟨he,h⟩|⟨A,he,h⟩
  · exact ⟨none,he,h⟩
  · exact ⟨some A,he,h⟩

private def cellSubroutine_aux_good (T : Survivor P m κ) (B : Branch G n e k)
    (S : Finset (Fin n)) {r : ℕ} (f : Fin r → Option (TableAssignment G e k)) :=
  r ≤ Fintype.card G ∧ (∀ i A, f i = some A → LocalChoice P B S A) ∧
  ∀ X, Chosen P X → Preserved T B X →
    ∃ i A, f i = some A ∧ totalLabel P A = totalLabel P (inCell P B S X) ∧
      P.cost A ≤ P.cost (inCell P B S X)

local notation "goodD" => cellSubroutine_aux_good

private def cellSubroutine_aux_result {m : ℕ} (g : Fin m ≃ G)
    (P : TableGraph G n e k) {r : ℕ} (f : Fin r → Option (TableAssignment G e k)) :=
  Value.ofList (fun A ↦ .pair (flowOutput g A)
    (.pair (.groupIndex g (totalLabel P A)) (.rat (P.cost A)))) ((List.finRange r).filterMap f)

private theorem cellSubroutine_aux_correct {r : ℕ}
    (g : Fin (Fintype.card G) ≃ G) {f : Fin r → Option (TableAssignment G e k)}
    (h : goodD T B S f) : CellAnswer g T B S (cellSubroutine_aux_result g P f) := by
  have hlen (l : List (Fin r)) : (l.filterMap f).length ≤ l.length := by
    induction l with
    | nil => exact le_rfl
    | cons i l ih => cases he : f i <;> simp [he] <;> omega
  refine ⟨(List.finRange r).filterMap f,
    (hlen _).trans (by simpa using h.1),rfl,?_,?_⟩
  · intro A ha
    obtain ⟨i,_,hi⟩ := List.mem_filterMap.mp ha
    exact h.2.1 i A hi
  · intro X hx hp
    obtain ⟨i,A,hi,hl,hc⟩ := h.2.2 X hx hp
    exact ⟨A,List.mem_filterMap.mpr ⟨i,by simp,hi⟩,hl,hc⟩

private def cellSubroutine_aux_blank (P : TableGraph G n e k)
    (B : Branch G n e k) (S : Finset (Fin n)) (_ : Fin 1) :
    Option (TableAssignment G e k) :=
  if balD P B S = 0 then some ⟨0,0,0,0⟩ else none

include hs in
private theorem cellSubroutine_aux_uncovered
    (h : ¬ ∃ p ∈ B.pairs, CoversCell T p S) :
    goodD T B S (cellSubroutine_aux_blank P B S) := by
  refine ⟨Fintype.card_pos,?_,?_⟩
  · intro i A ha
    unfold cellSubroutine_aux_blank at ha
    split at ha
    · next he =>
      cases ha
      refine ((cellSubroutine_aux_ordinary T B S false _).mp ?_).1
      rw [he]
      refine ⟨⟨rfl,?_⟩,le_rfl,fun i ↦ ?_,fun j ↦ ?_⟩
      · ext; simp [ArcEndpoints.outflow,contribution]
      · have hi := (partitionSubroutine_aux_bounds T).2.1 i
        change 0 ≤ if insideD P B S i then P.hi i else 0
        split; exact hi; exact le_rfl
      · exact (cellSubroutine_aux_offer _ _ _ _ _ _ _ _).mpr
          ⟨(partitionSubroutine_aux_bounds T).2.2 j,by simp⟩
    · contradiction
  · intro X _ hp
    obtain ⟨ha,hh⟩ := hp.1.2.2 S hs
    obtain ⟨hx,hq,hl⟩ := hh h
    have he := cellSubroutine_aux_localBalance B S ha
    have he' : balD P B S = 0 := by
      unfold FlowBalance at he
      rw [← he,hx,hq]
      ext; simp [ArcEndpoints.outflow,contribution]
    have hc : (inCell P B S X).c = 0 := by
      funext j
      have ht := (ha.2.2.2.1 j).1
      rw [hq,hl] at ht
      exact cellSubroutine_aux_price ht ((partitionSubroutine_aux_bounds T).2.2 j)
    exact ⟨0,_,ite_eq_left he',by simp [totalLabel,hx,hl],by simp [TableGraph.cost,hx,hc]⟩

include hb hs in
private theorem cellSubroutine_aux_long (g : Fin (Fintype.card G) ≃ G)
    {p : BallPair n} (hp : p ∈ B.pairs) (hc : CoversCell T p S)
    (hl : ¬NearBy T.D.D T.dist p.v p.u (5*δ))
    {z : Option (TableAssignment G e k)}
    (hz : optD (rawD T B S false) (Ordinary (rawD T B S false) (.inl (balD P B S)) 0) z) :
    goodD T B S (fun i ↦ z.bind fun Y ↦ recD (rawD T B S false) Y (g i)) := by
  have feas (X) (hr : Preserved T B X) :=
    (cellSubroutine_aux_ordinary T B S false (inCell P B S X)).mpr
      ⟨(hr.1.2.2 S hs).1,by simp⟩
  cases z with
  | none => exact ⟨le_rfl,by simp,fun X _ hr ↦ (hz _ (feas X hr)).elim⟩
  | some Y =>
    obtain ⟨hy,hm⟩ := hz
    refine ⟨le_rfl,fun i A ha ↦ ?_,fun X hx hr ↦ ?_⟩
    · exact ((cellSubroutine_aux_ordinary T B S false _).mp
        (cellSubroutine_aux_feasible hy (a := g i) ha).1).1
    · obtain ⟨he,hq,hc'⟩ := cellSubroutine_aux_replace hb hs hp hc hl hx hr
        ((cellSubroutine_aux_ordinary T B S false _).mp hy).1 (hm _ (feas X hr))
      obtain ⟨W,hw,ht,hc⟩ := cellSubroutine_aux_attains hy hm (feas X hr) he hq hc'
      exact ⟨g.symm (∑ j, (inCell P B S X).h j),W,by simp [hw],ht,hc⟩

private theorem cellSubroutine_aux_survives {X : TableAssignment G e k}
    (hr : Preserved T B X) (hs : Cell T B S) :
    Ordinary (rawD T B S true) (.inl (balD P B S)) 0 (inCell P B S X) := by
  refine (cellSubroutine_aux_ordinary T B S true _).mpr ⟨(hr.1.2.2 S hs).1,fun _ j ↦ ?_⟩
  apply le_trans _ (cellSubroutine_aux_limitSpec T j).1
  simp only [inCell]
  split
  · next h => exact hr.2.1 _ h.1
  · exact (cellSubroutine_aux_tau T).le

private theorem cellSubroutine_aux_shortAnswers (h : Fin (Fintype.card T.L) ≃ T.L)
    {z : Fin (Fintype.card T.L) → Option (TableAssignment T.L e k)}
    (hz : ∀ i, optD (subD hb hs hsw (h i))
      (Labelled (subD hb hs hsw (h i)) (.inl (balD P B S)) 0) (z i)) :
    goodD T B S (fun i ↦ (z i).map (undoD P φ)) := by
  refine ⟨Fintype.card_le_of_injective (fun x : T.L ↦ x.val) Subtype.val_injective,?_,?_⟩
  · intro i A ha
    obtain ⟨Y,he,rfl⟩ := Option.map_eq_some_iff.mp ha
    have hy := hz i
    rw [he] at hy
    exact ((cellSubroutine_aux_ordinary T B S true _).mp
      ((cellSubroutine_aux_equiv hb hs hsw _ Y).mp hy.1.1)).1
  · intro X _ hr
    obtain ⟨Y,hy,he⟩ := cellSubroutine_aux_raise hb hs hsw 0 (cellSubroutine_aux_survives hr hs)
    let i := h.symm (totalLabel (subD hb hs hsw 0) Y)
    have hY : Labelled (subD hb hs hsw (h i)) (.inl (balD P B S)) 0 Y :=
      ⟨hy,(h.apply_symm_apply _).symm⟩
    have hi := hz i
    cases hzi : z i with
    | none => rw [hzi] at hi; exact (hi _ hY).elim
    | some W =>
      rw [hzi] at hi
      obtain ⟨⟨hw,ht⟩,hc⟩ := hi
      refine ⟨i,undoD P φ W,by simp [hzi],?_,?_⟩
      · have ht' := cellSubroutine_aux_total hb hs hsw _ hw
        rw [ht,← hY.2,cellSubroutine_aux_total hb hs hsw _ hY.1,he] at ht'
        exact (add_right_cancel ht').symm
      · rw [← he]
        exact hc _ hY

end

section
variable {Ω : Type*} {E : Env Ω} {n e k m r : Ω → ℕ}
  {G : Ω → Type} [∀ u, AddCommGroup (G u)] {g : ∀ u, Fin (m u) ≃ G u}
  {P : ∀ u, TableGraph (G u) (n u) (e u) (k u)}

local notation "eraseG" => partitionSubroutine_aux_forget
local notation "tightD" => cellSubroutine_aux_tight
local notation "tagD" => cellSubroutine_aux_tag

private theorem cellSubroutine_aux_tagRun {D : ∀ u, NetworkOpt.Digraph (G u) (n u) (e u)}
    {d : ∀ u, Vec ℚ (e u)} {v : ∀ u, Fin (n u)}
    (hg : SP E (fun u ↦ .group (g u))) (hn : SP E (fun u ↦ .idx (n u)))
    (ha : SP E (fun u ↦ .vec (e u) fun a ↦ .endpoints ((D u).tail a,(D u).head a)))
    (hl : SP E (fun u ↦ .labels (g u) (D u).gain))
    (hc : SP E (fun u ↦ .rats (d u))) (hd : ∀ u, 0 ≤ d u)
    (hv : SP E (fun u ↦ .idx (v u).val)) :
    SP E (fun u ↦ .labels (g u) (tagD (D u) (d u) (v u) (n u))) := by
  refine hn.fold (s := fun u t ↦ .labels (g u) (tagD (D u) (d u) (v u) t))
    (hn.vec fun _ l _ ↦ hg.fst.pull l) ⟨?_,?_⟩ ?_
  · refine WordCost.vec (hn.idx_time.pull Sigma.fst)
      (((hg.snd.len.idx_time.pull Sigma.fst).pull Sigma.fst).mono fun i ↦ ?_)
    exact (Equiv.symm (g i.1.1) _).isLt
  · simp only [Value.labels,Value.groupIndex,Value.width]
    exact (Small.const 0).mono fun _ ↦ Finset.sup_le fun _ _ ↦ le_rfl
  intro F l hi prev
  have h₁ := coverByPairsOfBalls_aux_distSteps (D := fun i : Steps n ↦ eraseG (D i.1)) (v := fun i ↦ v i.1)
    hi (hn.pull l) (ha.pull l) (hc.pull l) (fun i ↦ hd _) (hv.pull l)
  have h₂ := coverByPairsOfBalls_aux_distSteps (D := fun i : Steps n ↦ eraseG (D i.1)) (v := fun i ↦ v i.1)
    (hi.add (.one F)) (hn.pull l) (ha.pull l) (hc.pull l) (fun i ↦ hd _) (hv.pull l)
  refine (hn.pull l).vec fun K b hx ↦ ?_
  let I := Steps (fun i : Steps n ↦ n i.1)
  let R := fun (i : I) ↦ tightD (D i.1.1) (d i.1.1) (v i.1.1) i.1.2.val i.2
  let p := b.trans l
  have test : SP K (fun i ↦ .vec (e i.1.1) fun a ↦ .bit (decide (R i a))) := by
    refine (ha.len.pull p).vec fun J w hj ↦ ?_
    have arc := (ha.pull (w.trans p)).get (i := fun i ↦ i.2) hj
    have cost := ((hc.pull (w.trans p)).entry hj).addQ
      ((h₁.pull (w.trans b)).entry arc.snd)
    exact (((arc.fst.eqFin (hx.pull w)).conj
      (cost.eqQ (((h₂.pull b).entry hx).pull w)))).iff fun _ ↦ Iff.rfl
  have hex := test.len.any (R := R) fun _ w hj ↦
    (test.pull w).get (i := fun i ↦ i.2) hj
  refine hex.branchOn ?_ ?_
  · intro J w
    have ix := (test.len.pull w).selectIndex (R := fun i ↦ R i.1)
      (fun i ↦ i.2) fun _ z hj ↦ (test.pull (z.trans w)).get (i := fun i ↦ i.2) hj
    let a := fun i : {i : I // ∃ a, R i a} ↦ pick i.2
    have arc := (ha.pull (w.trans p)).get (i := a) ix
    have gain := (hl.pull (w.trans p)).get (i := a) ix
    have rest := (prev.pull (w.trans b)).get (i := fun i ↦ (D i.1.1.1).head (a i)) arc.snd
    refine ((hg.pull (w.trans p)).plus gain rest).congr fun i ↦ ?_
    rw [cellSubroutine_aux_tag,dite_eq_left i.2]; rfl
  · intro J w
    refine (((prev.pull b).get (i := fun i ↦ i.2) hx).pull w).congr fun i ↦ ?_
    rw [cellSubroutine_aux_tag,dite_eq_right i.2]

end

section
variable {Ω : Type*} {E : Env Ω} {n e k m r : Ω → ℕ}
  {G : Ω → Type} [∀ u, AddCommGroup (G u)] {g : ∀ u, Fin (m u) ≃ G u}
  {P : ∀ u, TableGraph (G u) (n u) (e u) (k u)}

private theorem cellSubroutine_aux_select {p : ∀ u, Fin (n u) → Bool}
    (hn : SP E (fun u ↦ .idx (n u)))
    (hp : SP E (fun u ↦ .vec (n u) fun i ↦ .bit (p u i))) :
    SP E (fun u ↦ .list (fun i ↦ .idx i.val) ((List.finRange (n u)).filter (p u))) := by
  let f := fun u (i : Fin (n u)) ↦ Value.idx i.val
  let x := fun u ↦ List.finRange (n u)
  have sub (i : Scan x) :=
    (List.filter_sublist (p := p i.1)).trans
      (List.drop_sublist ((x i.1).length - i.2.val) (x i.1))
  refine hn.finRange.scan (g := fun u xs ↦ .list (f u) (xs.filter (p u)))
    (Run.nil E f) ⟨?_,?_⟩ ?_
  · have hx := hn.finRange.len.idx_time
    refine ((((hx.mul hn.finRange.words).add hx).add (.const 1)).pull Sigma.fst).mono fun i ↦ ?_
    refine (Value.list_words (w := (Value.list (f i.1) (x i.1)).words)
      (fun a ha ↦ (Value.list_mem ((sub i).subset ha)).1)).trans ?_
    have := (sub i).length_le
    exact Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_right _ this) this) _
  · exact (Small.const 0).mono fun _ ↦ Value.list_width (fun _ _ ↦ le_rfl)
  intro F l a xs ha ht
  have test := (hp.pull l).get (i := a) ha
  have h := (Run.singleton (e := fun i : Scan x ↦ f i.1) (a := a) ha).append ht
  exact (test.holds.ite h ht).congr fun i ↦ by
    dsimp only
    rw [List.filter_cons]; split <;> rfl

end

private def cellSubroutine_aux_indices {r : ℕ} (f : Fin r → Option (TableAssignment G e k)) :=
  (List.finRange r).filter fun i ↦ (f i).isSome

omit [Fintype G] in
private theorem cellSubroutine_aux_compress {r : ℕ} (f : Fin r → Option (TableAssignment G e k)) :
    (List.finRange r).filterMap f =
      (cellSubroutine_aux_indices f).map fun i ↦ (f i).getD ⟨0,0,0,0⟩ := by
  unfold cellSubroutine_aux_indices
  generalize List.finRange r = l
  induction l with
  | nil => rfl
  | cons a l ih => cases he : f a <;> simp [he,ih]

section
variable {Ω : Type*} {E : Env Ω} {n e k m r : Ω → ℕ}
  {G : Ω → Type} [∀ u, AddCommGroup (G u)] {g : ∀ u, Fin (m u) ≃ G u}
  {P : ∀ u, TableGraph (G u) (n u) (e u) (k u)}

local notation "optA" => residualProblem_aux_option
local notation "ixD" => cellSubroutine_aux_indices

private theorem cellSubroutine_aux_write {Y : ∀ u, TableAssignment (G u) (e u) (k u)}
    (hp : SP E (fun u ↦ (P u).input (g u)))
    (hy : SP E (fun u ↦ flowOutput (g u) (Y u)))
    (h : ∀ u, (P u).Choices (Y u)) (hs : ∀ u, E.oracle u = silent) :
    ISP E (fun u ↦ .pair (flowOutput (g u) (Y u))
      (.pair (.groupIndex (g u) (totalLabel (P u) (Y u))) (.rat ((P u).cost (Y u))))) := by
  have hv := residualProblem_aux_entryPrice hp hy h
  have hw := hp.snd.snd.fst.snd.snd.fractionValues
  have hc : SP E (fun u ↦ .rat ((P u).cost (Y u))) := by
    refine ((hw.dot hy.fst).addQ hv.sumQArray).congr fun u ↦ ?_
    simp [TableGraph.cost,dotProduct,evaluate,zsmul_eq_mul,mul_comm]
  exact (hy.integer hs).pair ((residualProblem_aux_total hp hy hs).pair (hc.integer hs))

private theorem cellSubroutine_aux_emit {f : ∀ u, Fin (r u) → Option (TableAssignment (G u) (e u) (k u))}
    (hp : SP E (fun u ↦ (P u).input (g u)))
    (hv : SP E (fun u ↦ .vec (r u) fun i ↦ optA (g u) (f u i)))
    (h : ∀ u i A, f u i = some A → (P u).Choices A) (hs : ∀ u, E.oracle u = silent) :
    ISP E (fun u ↦ cellSubroutine_aux_result (g u) (P u) (f u)) := by
  let a := fun u i ↦ ((f u) i).getD ⟨0,0,0,0⟩
  let y := fun u i ↦ Value.pair (flowOutput (g u) (a u i))
    (.pair (.groupIndex (g u) (totalLabel (P u) (a u i))) (.rat ((P u).cost (a u i))))
  have hl : SP E (fun u ↦ .list (fun i ↦ .idx i.val) (ixD (f u))) :=
    cellSubroutine_aux_select hv.len (hv.len.vec fun _ l hi ↦
      ((hv.pull l).get (i := fun i ↦ i.2) hi).fst)
  refine ((hl.len.integer hs).vec (x := fun u i ↦ y u ((ixD (f u)).get i)) ?_).congr ?_
  · intro D l hi
    let j := fun i : Scan (fun u ↦ ixD (f u)) ↦ (ixD (f i.1)).get i.2
    have he (i : Scan (fun u ↦ ixD (f u))) : f i.1 (j i) = some (a i.1 (j i)) := by
      have hc : (f i.1 (j i)).isSome :=
        (List.mem_filter.mp (List.get_mem (ixD (f i.1)) i.2)).2
      unfold a
      cases hh : f i.1 (j i) <;> simp [hh] at hc ⊢
    have ix := (hl.pull l).listGet (i := fun i ↦ i.2) hi
    have hw := ((hv.pull l).get (i := j) ix).snd
    exact cellSubroutine_aux_write (Y := fun i ↦ a i.1 (j i)) (hp.pull l)
      (hw.congr fun i ↦ by rw [he]; rfl) (fun i ↦ h _ _ _ (he i)) (l.silent hs)
  · intro u
    unfold cellSubroutine_aux_result
    rw [cellSubroutine_aux_compress]
    exact (Value.list_map (fun A ↦ Value.pair (flowOutput (g u) A)
      (.pair (.groupIndex (g u) (totalLabel (P u) A)) (.rat ((P u).cost A)))) (a u) (ixD (f u))).symm

end

section
variable {Ω : Type*} {E : Env Ω} {n e k m r : Ω → ℕ}
  {G : Ω → Type} [∀ u, AddCommGroup (G u)] {g : ∀ u, Fin (m u) ≃ G u}
  {P : ∀ u, TableGraph (G u) (n u) (e u) (k u)}

open Graphic
local notation "rowsA" => residualProblem_aux_rows
local notation "poolD" => cellSubroutine_aux_pool
local notation "fromD" => cellSubroutine_aux_from
local notation "recD" => cellSubroutine_aux_record
variable {Y : ∀ u, TableAssignment (G u) (e u) (k u)}

private theorem cellSubroutine_aux_poolRun
    (hp : SP E (fun u ↦ (P u).input (g u)))
    (hy : SP E (fun u ↦ flowOutput (g u) (Y u)))
    (hc : SP E (fun u ↦ .rats (Y u).c)) :
    SP E (fun u ↦ .residualProblem_aux_pool (g u) (poolD (P u) (Y u))) := by
  have ht := hp.snd.snd.snd
  have hr : SP E (fun u ↦ .idx (rowsA (P u))) :=
    ht.len.sumIdx fun _ l hj ↦ ((ht.pull l).get (i := fun j ↦ j.2) hj).snd.fst.len
  refine hr.both (ht.len.vec fun _ l hj ↦ (hr.pull l).vec fun D r hi ↦ ?_)
  have hm := (((ht.pull l).get (i := fun j ↦ j.2) hj).snd.pull r)
  let C := fun i : Steps (fun i : Steps k ↦ rowsA (P i.1)) ↦ (P i.1.1).table i.1.2
  let a := fun i : Steps (fun i : Steps k ↦ rowsA (P i.1)) ↦ residualProblem_aux_crop (C i) i.2.val
  have ix := residualProblem_aux_cropRun (C := C) hi hm.fst.len
  have row := hm.fst.get (i := a) ix
  have price := hm.snd.fractionValues.entry (j := a) ix
  have hq := residualProblem_aux_same row.fst (((hy.snd.fst.pull l).get (i := fun i ↦ i.2) hj).pull r)
  have hc := price.eqQ (((hc.pull l).entry hj).pull r)
  exact ((hq.conj hc).both (row.snd.both (Run.zeroQ D))).congr fun i ↦ by
    simp only [cellSubroutine_aux_pool,residualProblem_aux_row,C,a,TableGraph.displayed]
    rfl

private theorem cellSubroutine_aux_planRun
    {X : ∀ u, Plan (k u) (rowsA (P u))}
    (hp : SP E (fun u ↦ (P u).input (g u)))
    (hy : SP E (fun u ↦ flowOutput (g u) (Y u)))
    (hm : SP E (fun u ↦ .residualProblem_aux_pool (g u) (poolD (P u) (Y u))))
    (hx : SP E (fun u ↦ .residualProblem_aux_plan (X u))) :
    SP E (fun u ↦ flowOutput (g u) (fromD (P u) (Y u) (X u))) := by
  have ht := residualProblem_aux_group hp.snd.fst.fst
  refine hy.fst.both
    (hy.snd.fst.both
      (hx.len.vec fun F l hj ↦ ?_))
  exact (ht.pull l).residualProblem_aux_planLabel (hm.pull l) hj
    ((hx.pull l).get (i := fun i ↦ i.2) hj)

private theorem cellSubroutine_aux_recordRun {z : ∀ u, G u}
    (hp : SP E (fun u ↦ (P u).input (g u)))
    (hy : SP E (fun u ↦ flowOutput (g u) (Y u)))
    (h : ∀ u, (P u).Choices (Y u))
    (hz : SP E (fun u ↦ .element (g u) (z u))) :
    SP E (fun u ↦ residualProblem_aux_option (g u) (recD (P u) (Y u) (z u))) := by
  let t := fun u ↦ (poolD (P u) (Y u)).records (k u) (z u)
  have hg := residualProblem_aux_group hp.snd.fst.fst
  have hm := cellSubroutine_aux_poolRun hp hy (residualProblem_aux_entryPrice hp hy h)
  have hr : SP E (fun u ↦ .residualProblem_aux_optionalPlan (t u)) :=
    (hg.residualProblem_aux_poolRecords hm).residualProblem_aux_readRecord hz
  refine hr.fst.holds.branchOn ?_ ?_
  · intro D l
    have hx := cellSubroutine_aux_planRun (hp.pull l) (hy.pull l) (hm.pull l) (hr.snd.pull l)
    refine ((Run.yes D).both hx).congr fun i ↦ ?_
    have he : t i.1 = some ((t i.1).getD Plan.blank) := by
      have ht := i.2
      cases hu : t i.1 <;> rw [hu] at ht
      · contradiction
      · rfl
    change _ = residualProblem_aux_option (g i.1) ((t i.1).map (fromD (P i.1) (Y i.1)))
    rw [he]; rfl
  · intro D _
    refine ((Run.no D).both (Run.no D)).congr fun i ↦ ?_
    change _ = residualProblem_aux_option (g i.1) ((t i.1).map (fromD (P i.1) (Y i.1)))
    rw [Option.not_isSome_iff_eq_none.mp i.2]; rfl

end

section
attribute [local instance] partitionSubroutine_aux_Input.add partitionSubroutine_aux_Input.fin

private structure cellSubroutine_aux_Input where
  I : partitionSubroutine_aux_Input
  B : Branch I.G I.n I.e I.k
  S : Finset (Fin I.n)
  h : Fin (Fintype.card I.T.L) ≃ I.T.L
  hb : CellBranch I.T B
  hs : Cell I.T B S

private def cellSubroutine_aux_src (u : cellSubroutine_aux_Input) :=
  packingInput u.I.m u.I.κ (cellInput u.I.g u.I.T u.B u.S u.h)

private def cellSubroutine_aux_info (u : cellSubroutine_aux_Input) :=
  Value.pair (cellInput u.I.g u.I.T u.B u.S u.h)
    (.pair (.pair (partitionSubroutine_aux_edges u.I) (.rats u.I.T.dist))
      (.pair (.idx (Z u.I.m+1)) (.rat (τ u.I.m u.I.T.scale))))

end

section
open Graphic
attribute [local instance] partitionSubroutine_aux_Input.add partitionSubroutine_aux_Input.fin
local notation "TaskD" => cellSubroutine_aux_Input
local notation "srcD" => cellSubroutine_aux_src
local notation "infoD" => cellSubroutine_aux_info
local notation "insideD" => cellSubroutine_aux_inside
local notation "hereD" => cellSubroutine_aux_here
local notation "limitD" => cellSubroutine_aux_limit
variable {Ω : Type*} {E : Env Ω} {r : Ω → TaskD}

private theorem cellSubroutine_aux_prepare (arg : SP E (fun u ↦ srcD (r u)))
    (hm : Time E.N fun u ↦ 2^(r u).I.m) (hz : Time E.N fun u ↦ 2^(Z (r u).I.m+1)) :
    SP E (fun u ↦ infoD (r u)) := by
  obtain ⟨req,hs⟩ := partitionSubroutine_aux_prepare (r := fun u ↦ (r u).I)
    (arg.fst.both arg.snd.fst) hm hz
  have d : SP E (fun u ↦ .fractions (partitionSubroutine_aux_dist (r u).I)) := req.snd.snd.snd
  have hd : SP E (fun u ↦ .rats (r u).I.T.dist) :=
    d.fractionValues.congr fun u ↦ by rw [partitionSubroutine_aux_distEq]
  have m := arg.fst.fst
  have z := (((Run.const E 2).mul m).sub (.one E))
  have Z' : SP E (fun u ↦ .idx (Z (r u).I.m+1)) :=
    ((m.mul ((z.mul z).mul z)).add (.one E)).congr fun u ↦ by simp [Z,pow_succ]
  have two : SP E (fun _ ↦ .rat 2) := (Run.const E 2).castQ.congr fun _ ↦ by norm_num
  exact arg.snd.both ((req.snd.snd.fst.both hd).both (Z'.both
    (((coverByPairsOfBalls_aux_const E).mulQ hs).divQ (two.powQ Z') (fun _ ↦ by positivity))))

private theorem cellSubroutine_aux_limitRun (arg : SP E (fun u ↦ infoD (r u)))
    {j : ∀ u, Fin (r u).I.k} (hj : SP E (fun u ↦ .idx (j u).val)) :
    SP E (fun u ↦ .rat (limitD (r u).I.T (j u))) := by
  have hm := (arg.fst.fst.fst.fst.snd.snd.snd.get hj).snd
  have z := arg.snd.snd.fst
  have t := arg.snd.snd.snd
  have two : SP E (fun _ ↦ .rat 2) := (Run.const E 2).castQ.congr fun _ ↦ by norm_num
  let ex := fun u ↦ cellSubroutine_aux_gapExists (cellSubroutine_aux_size (r u).I.T (j u))
    (cellSubroutine_aux_tau (r u).I.T)
  have ix : SP E (fun u ↦ .idx (pick (ex u)).val) := by
    refine z.selectIndex (R := fun u i ↦ cellSubroutine_aux_gap ((r u).I.P.table (j u))
      (2^i.val * τ (r u).I.m (r u).I.T.scale)) ex fun D l hi ↦ ?_
    have h := ((two.pull l).powQ hi).mulQ (t.pull l)
    have c := hm.snd.fractionValues.pull l
    refine (c.len.all (R := fun i a ↦
      ((r i.1).I.P.prices (j i.1)).val a ≤ 2*(2^i.2.val * τ (r i.1).I.m (r i.1).I.T.scale) →
      ((r i.1).I.P.prices (j i.1)).val a ≤ 2^i.2.val * τ (r i.1).I.m (r i.1).I.T.scale)
      ?_).iff fun i ↦ ?_
    · intro J w ha
      have v := (c.pull w).entry ha
      exact (v.leQ (((two.pull l).mulQ h).pull w)).imp (v.leQ (h.pull w))
    · simp only [cellSubroutine_aux_gap,TableGraph.displayed]
  exact (two.powQ ix).mulQ t

private theorem cellSubroutine_aux_insideRun (arg : SP E (fun u ↦ infoD (r u)))
    {i : ∀ u, Fin (r u).I.e} (hi : SP E (fun u ↦ .idx (i u).val)) :
    SP E (fun u ↦ .bit (decide (insideD (r u).I.P (r u).B (r u).S (i u)))) := by
  have hs := arg.fst.snd.snd.fst
  have h := arg.fst.fst.fst.fst.snd.snd.fst.fst.get hi
  exact ((arg.fst.snd.fst.snd.fst.mem hi).neg.conj ((hs.mem h.fst).conj
    (hs.mem h.snd))).iff fun _ ↦ Iff.rfl

private theorem cellSubroutine_aux_hereRun (arg : SP E (fun u ↦ infoD (r u)))
    {j : ∀ u, Fin (r u).I.k} (hj : SP E (fun u ↦ .idx (j u).val)) :
    SP E (fun u ↦ .bit (decide (hereD (r u).B (r u).S (j u)))) := by
  have hb := arg.fst.snd.fst.snd.snd
  exact ((hb.fst.mem hj).neg.conj (arg.fst.snd.snd.fst.mem
    (i := fun u ↦ (r u).B.owner (j u)) (hb.snd.fst.get hj))).iff fun _ ↦ Iff.rfl

end

section
open Graphic
attribute [local instance] partitionSubroutine_aux_Input.add partitionSubroutine_aux_Input.fin
local notation "TaskD" => cellSubroutine_aux_Input
local notation "infoD" => cellSubroutine_aux_info
local notation "rawD" => cellSubroutine_aux_local
local notation "filterD" => cellSubroutine_aux_filter
variable {Ω : Type*} {E : Env Ω} {r : Ω → TaskD}

local notation "keepD" => cellSubroutine_aux_keep

private theorem cellSubroutine_aux_menuRun (arg : SP E (fun u ↦ infoD (r u)))
    {j : ∀ u, Fin (r u).I.k} (hj : SP E (fun u ↦ .idx (j u).val)) (cut : Bool) :
    SP E (fun u ↦ (rawD (r u).I.T (r u).B (r u).S cut).tableInput (r u).I.g (j u)) := by
  let C := fun u ↦ (r u).I.P.table (j u)
  let p := fun u ↦ filterD (r u).I.T (r u).B (r u).S cut (j u)
  have hp := arg.fst.fst.fst.fst
  have hg := residualProblem_aux_group hp.snd.fst.fst
  have ht := hp.snd.snd.snd.get hj
  have hm := ht.snd
  have hL := cellSubroutine_aux_limitRun arg hj
  have keep : SP E (fun u ↦ .list (fun i ↦ .idx i.val) (keepD (C u) (p u))) := by
    refine cellSubroutine_aux_select (p := fun u i ↦ decide (p u ((C u).row i)))
      hm.fst.len (hm.fst.len.vec fun D l hi ↦ ?_)
    have h := (hm.fst.pull l).get (i := fun i ↦ i.2) hi
    have hq := residualProblem_aux_same h.fst (Run.const D 3).zeroHeights
    have hh := h.snd.elementEq (hg.fst.pull l)
    have inside := (hq.conj hh).neg.imp ((cellSubroutine_aux_hereRun arg hj).pull l)
    have hzero := (Run.const D 3).all (R := fun i a ↦
        (r i.1).I.P.terminals (j i.1) a ∉ (r i.1).S → ((C i.1).row i.2).q a = 0)
      (fun J w ha ↦ by
        have v := (ht.fst.pull (w.trans l)).get (i := fun i ↦ i.2) ha
        have test := (arg.fst.snd.snd.fst.pull (w.trans l)).mem
          (i := fun i : Steps (fun _ : Steps (fun u ↦ (C u).size) ↦ 3) ↦ (r i.1.1).I.P.terminals (j i.1.1) i.2) v
        exact (test.neg.imp (((h.fst.pull w).entry ha).eqQ (.zeroQ J))).iff fun _ ↦ by simp [C])
    have cheap := ((hm.snd.fractionValues.pull l).entry hi).leQ (hL.pull l)
    cases cut
    · exact (inside.conj hzero).iff fun _ ↦ by
        simp [p,cellSubroutine_aux_filter,C]
    · exact (inside.conj (hzero.conj cheap)).iff fun _ ↦ by
        simp [p,cellSubroutine_aux_filter,C,TableGraph.displayed]
  refine ht.fst.both ((keep.len.vec fun _ l hi ↦ ?_).both
    (Run.both (P := fun _ _ ↦ True) (Q := fun _ _ ↦ True)
      (keep.len.vector fun _ l hi ↦ ?_) (keep.len.vector fun _ l hi ↦ ?_)))
  · exact (hm.fst.pull l).get (i := fun i ↦ (keepD (C i.1) (p i.1)).get i.2)
      ((keep.pull l).listGet (i := fun i ↦ i.2) hi)
  · exact (hm.snd.fst.pull l).entry (j := fun i : Scan (fun u ↦ keepD (C u) (p u)) ↦ (keepD (C i.1) (p i.1)).get i.2)
      ((keep.pull l).listGet (i := fun i ↦ i.2) hi)
  · exact (hm.snd.snd.pull l).entry (j := fun i : Scan (fun u ↦ keepD (C u) (p u)) ↦ (keepD (C i.1) (p i.1)).get i.2)
      ((keep.pull l).listGet (i := fun i ↦ i.2) hi)

private theorem cellSubroutine_aux_rawRun (arg : SP E (fun u ↦ infoD (r u))) (cut : Bool) :
    SP E (fun u ↦ (rawD (r u).I.T (r u).B (r u).S cut).input (r u).I.g) := by
  have hp := arg.fst.fst.fst.fst
  have hb := hp.snd.snd.fst
  have ht := hp.snd.fst
  have hg := residualProblem_aux_group ht.fst
  refine hp.fst.both ((ht.fst.both (ht.snd.fst.both hg.fst)).both
    ((hb.fst.both ((hb.fst.len.zeroHeights.both (hb.fst.len.vector fun D l hi ↦ ?_)).both
      hb.snd.snd)).both (hp.snd.snd.snd.len.vec fun D l hj ↦ ?_)))
  · have h := cellSubroutine_aux_insideRun (E := D) (r := fun i ↦ r i.1) (arg.pull l)
      (i := fun i ↦ i.2) hi
    exact (h.iteQ ((hb.snd.fst.snd.pull l).entry hi) (.zeroQ D)).congr fun _ ↦ by
      simp [cellSubroutine_aux_local]
  · exact cellSubroutine_aux_menuRun (E := D) (r := fun i ↦ r i.1) (arg.pull l) (j := fun i ↦ i.2) hj cut

end

section
variable {Ω : Type*} {E : Env Ω} {n e k m r : Ω → ℕ}
  {G : Ω → Type} [∀ u, AddCommGroup (G u)] {g : ∀ u, Fin (m u) ≃ G u}
  {P : ∀ u, TableGraph (G u) (n u) (e u) (k u)}

private theorem cellSubroutine_aux_netRun {f : ∀ u, Fin (e u) → Fin (n u)}
    {x : ∀ u, Vec ℤ (e u)} {v : ∀ u, Fin (n u)}
    (hf : SP E (fun u ↦ .vec (e u) fun i ↦ .idx (f u i).val))
    (hx : SP E (fun u ↦ .integerVector (x u))) (hv : SP E (fun u ↦ .idx (v u).val)) :
    SP E (fun u ↦ .rat (contribution (f u) (x u) (v u))) := by
  refine (hf.len.sumQ (x := fun u i ↦ if f u i = v u then (x u i : ℚ) else 0)
    (fun D l hi ↦ ((((hf.pull l).get (i := fun i ↦ i.2) hi).eqFin (hv.pull l)).iteQ
      ((hx.pull l).entry hi) (.zeroQ D)))).congr fun u ↦ ?_
  simp [contribution]

end
section
open Graphic
attribute [local instance] partitionSubroutine_aux_Input.add partitionSubroutine_aux_Input.fin
local notation "TaskD" => cellSubroutine_aux_Input
local notation "infoD" => cellSubroutine_aux_info
local notation "balD" => cellSubroutine_aux_balance
variable {Ω : Type*} {E : Env Ω} {r : Ω → TaskD}

private theorem cellSubroutine_aux_balanceRun (arg : SP E (fun u ↦ infoD (r u))) :
    SP E (fun u ↦ .integerVector (balD (r u).I.P (r u).B (r u).S)) := by
  have hp := arg.fst.fst.fst.fst
  have ha := hp.snd.snd.fst.fst
  have hx := arg.fst.snd.fst.snd.snd.snd.snd
  have h₁ := ha.len.vec (x := fun u i ↦ Value.idx ((r u).I.P.D.tail i).val)
    fun _ l hi ↦ ((ha.pull l).get (i := fun i ↦ i.2) hi).fst
  have h₂ := ha.len.vec (x := fun u i ↦ Value.idx ((r u).I.P.D.head i).val)
    fun _ l hi ↦ ((ha.pull l).get (i := fun i ↦ i.2) hi).snd
  refine hp.fst.vector fun D l hv ↦ ?_
  have t := cellSubroutine_aux_netRun (h₁.pull l) (hx.fst.pull l) (v := fun i ↦ i.2) hv
  have h := cellSubroutine_aux_netRun (h₂.pull l) (hx.fst.pull l) (v := fun i ↦ i.2) hv
  have tab := (hp.snd.snd.snd.len.pull l).sumQ (x := fun i j ↦
    (contribution ((r i.1).I.P.terminals j) ((r i.1).B.fixed.q j) i.2 : ℚ))
    fun F w hj ↦ cellSubroutine_aux_netRun
      (((hp.snd.snd.snd.pull (w.trans l)).get (i := fun i ↦ i.2) hj).fst)
      ((hx.snd.fst.pull (w.trans l)).get (i := fun i ↦ i.2) hj) (hv.pull w)
  exact (((arg.fst.snd.snd.fst.pull l).mem (i := fun i ↦ i.2) hv).iteQ
    (((t.subQ h).addQ tab).negQ) (.zeroQ D)).congr fun i ↦ by
      simp [cellSubroutine_aux_balance,ArcEndpoints.outflow,Finset.sum_apply]

end

section
open Graphic
attribute [local instance] partitionSubroutine_aux_Input.add partitionSubroutine_aux_Input.fin
local notation "TaskD" => cellSubroutine_aux_Input
variable {Ω : Type*} {E : Env Ω} {r : Ω → TaskD}

private def cellSubroutine_aux_quick (u : TaskD) (i : Fin u.B.pairs.length) :=
  cellSubroutine_aux_short u.I.T u.S (u.B.pairs.get i)
private def cellSubroutine_aux_yes (u : TaskD) := ∃ i, cellSubroutine_aux_quick u i
private def cellSubroutine_aux_covered (u : TaskD) :=
  ∃ p ∈ u.B.pairs, CoversCell u.I.T p u.S
private def cellSubroutine_aux_center {u : TaskD} (h : cellSubroutine_aux_yes u) :=
  u.B.pairs.get (pick (P := cellSubroutine_aux_quick u) h)
private theorem cellSubroutine_aux_witness {u : TaskD} (h : cellSubroutine_aux_yes u) :
    SwitchesInto u.I.T u.S (cellSubroutine_aux_phi u.I.T (cellSubroutine_aux_center h)) :=
  cellSubroutine_aux_switch _ _ _ u.hb (List.get_mem ..)
    (pick_spec (P := cellSubroutine_aux_quick u) h)

private theorem cellSubroutine_aux_slow {u : TaskD} (h : ¬cellSubroutine_aux_yes u)
    {p} (hp : p ∈ u.B.pairs) (hc : CoversCell u.I.T p u.S) :
    ¬NearBy u.I.T.D.D u.I.T.dist p.v p.u (5*δ) := by
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hp
  exact fun hn ↦ h ⟨i,hc,hn⟩

end

section
open Graphic
attribute [local instance] partitionSubroutine_aux_Input.add partitionSubroutine_aux_Input.fin
local notation "TaskD" => cellSubroutine_aux_Input
local notation "infoD" => cellSubroutine_aux_info
variable {Ω : Type*} {E : Env Ω} {r : Ω → TaskD}

local notation "quickD" => cellSubroutine_aux_quick
local notation "yesD" => cellSubroutine_aux_yes
local notation "coveredD" => cellSubroutine_aux_covered
local notation "centerD" => cellSubroutine_aux_center

private theorem cellSubroutine_aux_classify (arg : SP E (fun u ↦ infoD (r u)))
    {i : ∀ u, Fin (r u).B.pairs.length} (hi : SP E (fun u ↦ .idx (i u).val)) :
    SP E (fun u ↦ .bit (decide (CoversCell (r u).I.T ((r u).B.pairs.get (i u)) (r u).S))) ∧
    SP E (fun u ↦ .bit (decide (quickD (r u) (i u)))) := by
  let p := fun u ↦ (r u).B.pairs.get (i u)
  have h (u) (b) := ((r u).hb.2.1.2 (p u) (List.get_mem ..)).2 b
  have hp := arg.fst.snd.fst.fst.listGet hi
  have q : SP E (fun u ↦ .fractions (p u).radii) := hp.snd
  have a := q.fractionValues.entry (j := fun _ ↦ (0 : Fin 2)) (.zero E)
  have b := q.fractionValues.entry (j := fun _ ↦ (1 : Fin 2)) (.one E)
  have ht := arg.snd.fst
  have hn := arg.fst.fst.fst.fst.fst
  have hc : SP E (fun u ↦ .bit (decide (CoversCell (r u).I.T (p u) (r u).S))) := by
    refine (hn.all (R := fun u x ↦ x ∈ (r u).S →
      NearBy (r u).I.T.D.D (r u).I.T.dist (p u).u x (p u).plus ∧
      NearBy (r u).I.T.D.D (r u).I.T.dist x (p u).v (p u).minus) ?_).iff fun u ↦ ?_
    · intro D l hx
      have left := partitionSubroutine_aux_nearRun (r := fun i ↦ (r i.1).I) (E := D)
        (hn.pull l) (ht.fst.pull l) (ht.snd.pull l)
        (x := fun i ↦ (p i.1).u) (y := fun i ↦ i.2)
        (hp.fst.fst.pull l) hx (a.pull l) (fun i ↦
          lt_of_le_of_lt (h i.1 true).2.1 (by norm_num [δ]))
      have right := partitionSubroutine_aux_nearRun (r := fun i ↦ (r i.1).I) (E := D)
        (hn.pull l) (ht.fst.pull l) (ht.snd.pull l)
        (x := fun i ↦ i.2) (y := fun i ↦ (p i.1).v)
        hx (hp.fst.snd.pull l) (b.pull l) (fun i ↦
          lt_of_le_of_lt (h i.1 false).2.1 (by norm_num [δ]))
      exact ((arg.fst.snd.snd.fst.pull l).mem (i := fun i ↦ i.2) hx).imp (left.conj right)
    · exact ⟨fun h b x hx ↦ by cases b; exact (h x hx).2; exact (h x hx).1,
        fun h _ hx ↦ ⟨h true hx,h false hx⟩⟩
  have five : SP E (fun _ ↦ .rat (5*δ)) :=
    ((Run.const E 5).castQ.mulQ (coverByPairsOfBalls_aux_const E)).congr fun _ ↦ by norm_num
  have back := partitionSubroutine_aux_nearRun (r := fun u ↦ (r u).I) (E := E)
    hn ht.fst ht.snd (x := fun u ↦ (p u).v) (y := fun u ↦ (p u).u) hp.fst.snd hp.fst.fst
    five (fun _ ↦ by norm_num [δ])
  exact ⟨hc,(hc.conj back).iff fun _ ↦ Iff.rfl⟩

private theorem cellSubroutine_aux_cases (arg : SP E (fun u ↦ infoD (r u))) :
    SP E (fun u ↦ .bit (decide (yesD (r u)))) ∧
    SP E (fun u ↦ .bit (decide (coveredD (r u)))) := by
  have len := arg.fst.snd.fst.fst.len
  constructor
  · exact (len.any (R := fun u ↦ quickD (r u)) fun D l hi ↦
      (cellSubroutine_aux_classify (E := D) (r := fun i ↦ r i.1) (arg.pull l) (i := fun i ↦ i.2) hi).2).iff
      fun _ ↦ Iff.rfl
  · refine (len.any (R := fun u i ↦ CoversCell (r u).I.T ((r u).B.pairs.get i) (r u).S)
      fun D l hi ↦ (cellSubroutine_aux_classify (E := D) (r := fun i ↦ r i.1) (arg.pull l)
        (i := fun i ↦ i.2) hi).1).iff fun u ↦ ?_
    constructor
    · rintro ⟨i,h⟩; exact ⟨_,List.get_mem _ i,h⟩
    · rintro ⟨p,hp,h⟩
      obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hp
      exact ⟨i,h⟩

private theorem cellSubroutine_aux_phiRun (arg : SP E (fun u ↦ infoD (r u)))
    (h : ∀ u, yesD (r u)) :
    SP E (fun u ↦ .labels (r u).I.g (cellSubroutine_aux_phi (r u).I.T (centerD (h u)))) := by
  have hp := arg.fst.snd.fst.fst
  have ix := hp.len.selectIndex (R := fun u ↦ quickD (r u)) h
    fun D l hi ↦ (cellSubroutine_aux_classify (E := D) (r := fun i ↦ r i.1) (arg.pull l)
      (i := fun i ↦ i.2) hi).2
  have hu := (hp.listGet (i := fun u ↦ pick (P := quickD (r u)) (h u)) ix).fst.fst
  have hn := arg.fst.fst.fst.fst.fst
  have hg := residualProblem_aux_group arg.fst.fst.fst.fst.snd.fst.fst
  have graph := arg.fst.fst.fst.snd.snd.snd.snd
  refine hn.vec fun D l hw ↦ ?_
  have ht := cellSubroutine_aux_tagRun (E := D) (D := fun i ↦ (r i.1).I.T.D.D)
    (hg.pull l) (hn.pull l) (arg.snd.fst.fst.pull l) (graph.snd.snd.snd.snd.pull l)
    (arg.snd.fst.snd.pull l) (fun i ↦ partitionSubroutine_aux_positive _) (v := fun i ↦ i.2) hw
  exact ht.get (i := fun i ↦ (centerD (h i.1)).u) (hu.pull l)

end

section
open Graphic
attribute [local instance] partitionSubroutine_aux_Input.add partitionSubroutine_aux_Input.fin
local notation "TaskD" => cellSubroutine_aux_Input
local notation "infoD" => cellSubroutine_aux_info
local notation "subD" => cellSubroutine_aux_sub
variable {Ω : Type*} {E : Env Ω} {r : Ω → TaskD}

local notation "yesD" => cellSubroutine_aux_yes
local notation "centerD" => cellSubroutine_aux_center
local notation "phiD" => cellSubroutine_aux_witness

private theorem cellSubroutine_aux_indexRun {x : ∀ u, (r u).I.T.L}
    (arg : SP E (fun u ↦ infoD (r u)))
    (hx : SP E (fun u ↦ .element (r u).I.g (x u).val)) :
    SP E (fun u ↦ .element (r u).h (x u)) := by
  let R := fun u i ↦ ((r u).h i).val = (x u).val
  have ex (u) : ∃ i, R u i := ⟨(r u).h.symm (x u),by simp [R]⟩
  have h := arg.fst.snd.snd.snd
  refine (h.len.selectIndex (R := R) ex fun _ l hi ↦
    ((h.pull l).get (i := fun i ↦ i.2) hi).elementEq (hx.pull l)).congr fun u ↦ ?_
  have he : (r u).h (pick (ex u)) = x u := Subtype.ext (pick_spec (ex u))
  have hi := congrArg (r u).h.symm he
  rw [Equiv.symm_apply_apply] at hi
  rw [Value.element,hi]

private theorem cellSubroutine_aux_valRun {x : ∀ u, (r u).I.T.L}
    (arg : SP E (fun u ↦ infoD (r u)))
    (hx : SP E (fun u ↦ .element (r u).h (x u))) :
    SP E (fun u ↦ .element (r u).I.g (x u).val) := by
  refine (arg.fst.snd.snd.snd.get (i := fun u ↦ (r u).h.symm (x u)) hx).congr fun u ↦ ?_
  rw [Equiv.apply_symm_apply]
  rfl

private theorem cellSubroutine_aux_groupRun (arg : SP E (fun u ↦ infoD (r u))) :
    SP E (fun u ↦ .fixedTable (r u).h) := by
  have h := arg.fst.snd.snd.snd
  have hg := residualProblem_aux_group arg.fst.fst.fst.fst.snd.fst.fst
  refine h.len.vec fun D l hi ↦ (h.len.pull l).vec fun J w hj ↦ ?_
  exact cellSubroutine_aux_indexRun (E := J) (r := fun i ↦ r i.1.1)
    (x := fun i ↦ (r i.1.1).h i.1.2 + (r i.1.1).h i.2)
    (arg.pull (w.trans l)) ((hg.pull (w.trans l)).plus
      (((h.pull l).get (i := fun i ↦ i.2) hi).pull w)
      ((h.pull (w.trans l)).get (i := fun i ↦ i.2) hj))

private theorem cellSubroutine_aux_gainRun (arg : SP E (fun u ↦ infoD (r u)))
    (h : ∀ u, yesD (r u)) (a : ∀ u, (r u).I.T.L) :
    SP E (fun u ↦ .labels (r u).h
      (subD (r u).hb (r u).hs (phiD (h u)) (a u)).D.gain) := by
  have hp := arg.fst.fst.fst.fst
  have hφ := cellSubroutine_aux_phiRun arg h
  have hg := residualProblem_aux_group hp.snd.fst.fst
  have ha := hp.snd.snd.fst.fst
  refine ha.len.vec fun D l hi ↦ ?_
  have arc := (ha.pull l).get (i := fun i ↦ i.2) hi
  have label := (hp.snd.fst.snd.fst.pull l).get (i := fun i ↦ i.2) hi
  have tail := (hφ.pull l).get (i := fun i ↦ (r i.1).I.P.D.tail i.2) arc.fst
  have head := (hφ.pull l).get (i := fun i ↦ (r i.1).I.P.D.head i.2) arc.snd
  have incl := cellSubroutine_aux_insideRun (E := D) (r := fun i ↦ r i.1) (arg.pull l)
    (i := fun i ↦ i.2) hi
  have v := hg.pull l
  refine cellSubroutine_aux_indexRun (E := D) (r := fun i ↦ r i.1) (arg.pull l) (x := fun i ↦
    (subD (r i.1).hb (r i.1).hs (phiD (h i.1)) (a i.1)).D.gain i.2) ?_
  exact (incl.ite (v.groupSub (v.plus label tail) head) v.fst).congr fun i ↦ by
    simp only [cellSubroutine_aux_sub,cellSubroutine_aux_gain]
    split <;> rfl

private theorem cellSubroutine_aux_offsetRun
    {j : ∀ u, Fin (r u).I.k} {q : Ω → Triple}
    (arg : SP E (fun u ↦ infoD (r u))) (h : ∀ u, yesD (r u))
    (hj : SP E (fun u ↦ .idx (j u).val)) (hq : SP E (fun u ↦ .integerVector (q u)))
    (hs : ∀ u, E.oracle u = silent) :
    ISP E (fun u ↦ .element (r u).I.g (cellSubroutine_aux_offset (r u).I.P
      (cellSubroutine_aux_phi (r u).I.T (centerD (h u))) (j u) (q u))) := by
  let f := fun u ↦ cellSubroutine_aux_phi (r u).I.T (centerD (h u)) ∘ (r u).I.P.terminals (j u)
  let L := fun u ↦ (⟨_,(r u).I.G,inferInstance,(r u).I.g,f u,(r u).I.P.target⟩ :
    GroupSFM.Labelling 3)
  have hp := arg.fst.fst.fst.fst
  have hφ := cellSubroutine_aux_phiRun arg h
  have t := (hp.snd.snd.snd.get hj).fst
  have src : SP E (fun u ↦ (L u).input) := by
    refine hp.snd.fst.fst.both ((t.len.vec fun D l hi ↦ ?_).both hp.snd.fst.snd.snd)
    exact (hφ.pull l).get (i := fun i ↦ (r i.1).I.P.terminals (j i.1) i.2)
      ((t.pull l).get (i := fun i ↦ i.2) hi)
  exact src.evaluateZ hq hs

end

section
open Graphic
attribute [local instance] partitionSubroutine_aux_Input.add partitionSubroutine_aux_Input.fin
local notation "TaskD" => cellSubroutine_aux_Input
local notation "infoD" => cellSubroutine_aux_info
local notation "subD" => cellSubroutine_aux_sub
local notation "optA" => residualProblem_aux_option
variable {Ω : Type*} {E : Env Ω} {r : Ω → TaskD}

local notation "yesD" => cellSubroutine_aux_yes
local notation "centerD" => cellSubroutine_aux_center
local notation "phiD" => cellSubroutine_aux_witness

private theorem cellSubroutine_aux_subRun (arg : SP E (fun u ↦ infoD (r u)))
    (h : ∀ u, yesD (r u)) {a : ∀ u, (r u).I.T.L}
    (ht : SP E (fun u ↦ .element (r u).h (a u))) (hs : ∀ u, E.oracle u = silent) :
    ISP E (fun u ↦ (subD (r u).hb (r u).hs (phiD (h u)) (a u)).input (r u).h) := by
  have hp := cellSubroutine_aux_rawRun arg true
  have hg := residualProblem_aux_group hp.snd.fst.fst
  have hlabels := (cellSubroutine_aux_groupRun arg).both
    ((cellSubroutine_aux_gainRun arg h a).both ht)
  have tabs := hp.snd.snd.snd
  refine (hp.fst.integer hs).pair ((hlabels.integer hs).pair
    ((hp.snd.snd.fst.integer hs).pair ((tabs.len.integer hs).vec fun D l hj ↦ ?_)))
  have hm := (tabs.pull l).get (i := fun i ↦ i.2) hj
  have hD := l.silent hs
  refine (hm.fst.integer hD).pair (((hm.snd.fst.len.integer hD).vec fun J w hi ↦ ?_).pair
    (hm.snd.snd.integer hD))
  have row := (hm.snd.fst.pull w).get (i := fun i ↦ i.2) hi
  have hJ := w.silent hD
  have off := cellSubroutine_aux_offsetRun (E := J) (r := fun i ↦ r i.1.1)
    (arg.pull (w.trans l)) (fun i ↦ h i.1.1) (j := fun i ↦ i.1.2) (hj.pull w) row.fst hJ
  refine (row.fst.integer hJ).pair (off.share hJ fun K b hv ↦ ?_)
  let v := b.trans (w.trans l)
  exact (cellSubroutine_aux_indexRun (E := K) (r := fun i ↦ r i.1.1)
    (x := fun i ↦ (((subD (r i.1.1).hb (r i.1.1).hs (phiD (h i.1.1)) (a i.1.1)).table
      i.1.2).row i.2).h) (arg.pull v) ((hg.pull v).plus (row.snd.pull b) hv)).integer (b.silent hJ)

private theorem cellSubroutine_aux_undoRun (arg : SP E (fun u ↦ infoD (r u)))
    (h : ∀ u, yesD (r u)) {Y : ∀ u, TableAssignment (r u).I.T.L (r u).I.e (r u).I.k}
    (hy : SP E (fun u ↦ flowOutput (r u).h (Y u))) (hs : ∀ u, E.oracle u = silent) :
    ISP E (fun u ↦ flowOutput (r u).I.g (cellSubroutine_aux_undo (r u).I.P
      (cellSubroutine_aux_phi (r u).I.T (centerD (h u))) (Y u))) := by
  have hg := residualProblem_aux_group arg.fst.fst.fst.fst.snd.fst.fst
  refine (hy.fst.integer hs).pair ((hy.snd.fst.integer hs).pair
    ((hy.snd.snd.len.integer hs).vec fun D l hj ↦ ?_))
  have hD := l.silent hs
  have off := cellSubroutine_aux_offsetRun (E := D) (r := fun i ↦ r i.1)
    (arg.pull l) (fun i ↦ h i.1) (j := fun i ↦ i.2) hj
    ((hy.snd.fst.pull l).get (i := fun i ↦ i.2) hj) hD
  have label := cellSubroutine_aux_valRun (E := D) (r := fun i ↦ r i.1)
    (x := fun i ↦ (Y i.1).h i.2) (arg.pull l)
    ((hy.snd.snd.pull l).get (i := fun i ↦ i.2) hj)
  exact off.share hD fun J w he ↦
    ((hg.pull (w.trans l)).groupSub (label.pull w) he).integer (w.silent hD)

private theorem cellSubroutine_aux_branch {C : Ω → Prop} [DecidablePred C] {x : Ω → Value}
    (h : SP E (fun u ↦ .bit (decide (C u)))) (hs : ∀ u, E.oracle u = silent)
    (yes : ∀ D : Env {u // C u}, Lift D E Subtype.val → ISP D (fun u ↦ x u.1))
    (no : ∀ D : Env {u // ¬ C u}, Lift D E Subtype.val → ISP D (fun u ↦ x u.1)) :
    ISP E x :=
  (h.integer hs).branch (yes _ (E.on_lift _)) (no _ (E.on_lift _))

private def cellSubroutine_aux_zero (G : Type) [AddCommGroup G] (e k : ℕ) :
    TableAssignment G e k := ⟨0,0,0,0⟩

private theorem cellSubroutine_aux_backRun (arg : SP E (fun u ↦ infoD (r u)))
    (h : ∀ u, yesD (r u)) {z : ∀ u, Option (TableAssignment (r u).I.T.L (r u).I.e (r u).I.k)}
    (hy : SP E (fun u ↦ optA (r u).h (z u))) (hs : ∀ u, E.oracle u = silent) :
    ISP E (fun u ↦ optA (r u).I.g ((z u).map (cellSubroutine_aux_undo (r u).I.P
      (cellSubroutine_aux_phi (r u).I.T (centerD (h u)))))) := by
  refine cellSubroutine_aux_branch hy.fst.holds hs ?_ ?_
  · intro D l
    let Y := fun i : {u // (z u).isSome} ↦ (z i.1).getD (cellSubroutine_aux_zero _ _ _)
    have he (i : {u // (z u).isSome}) : z i.1 = some (Y i) := by
      have := i.2
      unfold Y
      cases hh : z i.1 <;> simp [hh] at this ⊢
    have hd := l.silent hs
    have run := cellSubroutine_aux_undoRun (E := D) (r := fun i ↦ r i.1) (Y := Y)
      (arg.pull l) (fun i ↦ h i.1) ((hy.snd.pull l).congr fun i ↦ by rw [he]; rfl) hd
    exact (((Run.yes D).integer hd).pair run).congr fun i ↦ by rw [he]; rfl
  · intro D l
    exact (((Run.no D).both (Run.no D)).integer (l.silent hs)).congr fun i ↦ by
      rw [Option.not_isSome_iff_eq_none.mp i.2]; rfl

end

section
open Graphic
attribute [local instance] partitionSubroutine_aux_Input.add partitionSubroutine_aux_Input.fin
local notation "TaskD" => cellSubroutine_aux_Input
local notation "infoD" => cellSubroutine_aux_info
local notation "rawD" => cellSubroutine_aux_local
local notation "balD" => cellSubroutine_aux_balance
local notation "subD" => cellSubroutine_aux_sub
local notation "optA" => residualProblem_aux_option
variable {Ω : Type*} {E : Env Ω} {r : Ω → TaskD}

local notation "yesD" => cellSubroutine_aux_yes
local notation "coveredD" => cellSubroutine_aux_covered
local notation "phiD" => cellSubroutine_aux_witness

private def cellSubroutine_aux_req (u : TaskD) : Value :=
  let b := Value.integerVector (balD u.I.P u.B u.S)
  if h : yesD u then
    .vec (Fintype.card u.I.T.L) fun i ↦ .pair (.bit true)
      (.pair ((subD u.hb u.hs (phiD h) (u.h i)).input u.h) b)
  else if coveredD u then
    .vec 1 fun _ ↦ .pair (.bit false) (.pair ((rawD u.I.T u.B u.S false).input u.I.g) b)
  else .vec 0 Fin.elim0

private theorem cellSubroutine_aux_requestRun (arg : SP E (fun u ↦ infoD (r u)))
    (hs : ∀ u, E.oracle u = silent) : ISP E (fun u ↦ cellSubroutine_aux_req (r u)) := by
  have b := cellSubroutine_aux_balanceRun arg
  obtain ⟨h,c⟩ := cellSubroutine_aux_cases arg
  refine cellSubroutine_aux_branch h hs ?_ ?_
  · intro D l
    have hD := l.silent hs
    let y := fun (u : {u // yesD (r u)}) i ↦ Value.pair (.bit true)
      (.pair ((subD (r u.1).hb (r u.1).hs (phiD u.2) ((r u.1).h i)).input (r u.1).h)
        (.integerVector (balD (r u.1).I.P (r u.1).B (r u.1).S)))
    refine (((arg.fst.snd.snd.snd.len.pull l).integer hD).vec (x := y)
      fun J w hi ↦ ?_).congr fun u ↦ by rw [cellSubroutine_aux_req,dite_eq_left u.2]
    have hJ := w.silent hD
    have p := w.trans l
    have ht := cellSubroutine_aux_subRun (E := J) (r := fun i ↦ r i.1.1)
      (arg.pull p) (fun i ↦ i.1.2) (a := fun i ↦ (r i.1.1).h i.2)
      (hi.congr fun _ ↦ by simp [Value.element]) hJ
    exact ((Run.yes J).integer hJ).pair (ht.pair ((b.pull p).integer hJ))
  · intro D l
    refine ((c.pull l).branchOn ?_ ?_).integer (l.silent hs)
    · intro J w
      have p := w.trans l
      have run := (Run.no J).both ((cellSubroutine_aux_rawRun (E := J) (r := fun i ↦ r i.1.1)
        (arg.pull p) false).both (b.pull p))
      refine ((Run.one J).vec (x := fun i _ ↦ Value.pair (.bit false)
          (.pair ((rawD (r i.1.1).I.T (r i.1.1).B (r i.1.1).S false).input (r i.1.1).I.g)
            (.integerVector (balD (r i.1.1).I.P (r i.1.1).B (r i.1.1).S))))
        (fun _ v _ ↦ run.pull v)).congr fun i ↦ ?_
      rw [cellSubroutine_aux_req,dite_eq_right i.1.2,ite_eq_left i.2]
    · intro J w
      refine ((Run.zero J).vec (x := fun _ ↦ Fin.elim0)
        (fun K _ _ ↦ (Run.arg K).congr fun i ↦ Fin.elim0 i.2)).congr fun i ↦ ?_
      rw [cellSubroutine_aux_req,dite_eq_right i.1.2,ite_eq_right i.2]

private def cellSubroutine_aux_ready (u : TaskD) (y : Value) :=
  (∀ h : yesD u, ∃ z : Fin (Fintype.card u.I.T.L) → Option (TableAssignment u.I.T.L u.I.e u.I.k),
    y = .vec (Fintype.card u.I.T.L) (fun i ↦ optA u.h (z i)) ∧
    ∀ i, let Q := subD u.hb u.hs (phiD h) (u.h i)
         cellSubroutine_aux_opt Q (Labelled Q (.inl (balD u.I.P u.B u.S)) 0) (z i)) ∧
  (¬ yesD u → coveredD u → ∃ z : Option (TableAssignment u.I.G u.I.e u.I.k),
    y = .vec 1 (fun _ ↦ optA u.I.g z) ∧
    let Q := rawD u.I.T u.B u.S false
    cellSubroutine_aux_opt Q (Ordinary Q (.inl (balD u.I.P u.B u.S)) 0) z)

private structure cellSubroutine_aux_Reply where
  u : TaskD
  y : Value
  ready : cellSubroutine_aux_ready u y

end

section
open Graphic
attribute [local instance] partitionSubroutine_aux_Input.add partitionSubroutine_aux_Input.fin
local notation "TaskD" => cellSubroutine_aux_Input
local notation "infoD" => cellSubroutine_aux_info
local notation "rawD" => cellSubroutine_aux_local
local notation "optA" => residualProblem_aux_option
variable {Ω : Type*} {E : Env Ω} {r : Ω → TaskD}

local notation "yesD" => cellSubroutine_aux_yes
local notation "coveredD" => cellSubroutine_aux_covered
local notation "centerD" => cellSubroutine_aux_center
local notation "phiD" => cellSubroutine_aux_witness

local notation "RepD" => cellSubroutine_aux_Reply
local notation "goodD" => cellSubroutine_aux_good
local notation "recD" => cellSubroutine_aux_record
local notation "resultD" => cellSubroutine_aux_result

private def cellSubroutine_aux_fastOutput (w : RepD) (h : yesD w.u) :=
  let z := (w.ready.1 h).choose
  fun i ↦ (z i).map (cellSubroutine_aux_undo w.u.I.P
    (cellSubroutine_aux_phi w.u.I.T (centerD h)))

private def cellSubroutine_aux_slowOutput (w : RepD) (h : ¬yesD w.u) (c : coveredD w.u) :=
  let z := (w.ready.2 h c).choose
  fun i ↦ z.bind fun Y ↦ recD (rawD w.u.I.T w.u.B w.u.S false) Y (w.u.I.g i)

private def cellSubroutine_aux_output (w : RepD) : Value :=
  if h : yesD w.u then resultD w.u.I.g w.u.I.P (cellSubroutine_aux_fastOutput w h)
  else if c : coveredD w.u then resultD w.u.I.g w.u.I.P (cellSubroutine_aux_slowOutput w h c)
  else resultD w.u.I.g w.u.I.P (cellSubroutine_aux_blank w.u.I.P w.u.B w.u.S)

private theorem cellSubroutine_aux_fastGood (w : RepD) (h : yesD w.u) :
    goodD w.u.I.T w.u.B w.u.S (cellSubroutine_aux_fastOutput w h) :=
  cellSubroutine_aux_shortAnswers w.u.hb w.u.hs (phiD h) w.u.h (w.ready.1 h).choose_spec.2

private theorem cellSubroutine_aux_slowGood (w : RepD) (h : ¬yesD w.u) (c : coveredD w.u) :
    goodD w.u.I.T w.u.B w.u.S (cellSubroutine_aux_slowOutput w h c) := by
  have hz := (w.ready.2 h c).choose_spec.2
  obtain ⟨p,hp,hc⟩ := c
  exact cellSubroutine_aux_long w.u.hb w.u.hs w.u.I.g hp hc
    (cellSubroutine_aux_slow h hp hc) hz

private theorem cellSubroutine_aux_outCorrect (w : RepD) :
    CellAnswer w.u.I.g w.u.I.T w.u.B w.u.S (cellSubroutine_aux_output w) := by
  unfold cellSubroutine_aux_output
  split
  · exact cellSubroutine_aux_correct _ (cellSubroutine_aux_fastGood _ _)
  split
  · exact cellSubroutine_aux_correct _ (cellSubroutine_aux_slowGood _ _ _)
  exact cellSubroutine_aux_correct _ (cellSubroutine_aux_uncovered w.u.hs ‹_›)

private theorem cellSubroutine_aux_emitGood {p : Ω → ℕ}
    {f : ∀ u, Fin (p u) → Option (TableAssignment (r u).I.G (r u).I.e (r u).I.k)}
    (arg : SP E (fun u ↦ infoD (r u)))
    (hv : SP E (fun u ↦ .vec (p u) fun i ↦ optA (r u).I.g (f u i)))
    (h : ∀ u, goodD (r u).I.T (r u).B (r u).S (f u))
    (hs : ∀ u, E.oracle u = silent) :
    ISP E (fun u ↦ resultD (r u).I.g (r u).I.P (f u)) := by
  refine cellSubroutine_aux_emit arg.fst.fst.fst.fst hv (fun u i A he ↦ ?_) hs
  have ha := (h u).2.1 i A he
  exact ⟨(partitionSubroutine_aux_bounds (r u).I.T).1.symm ▸ ha.1,
    ha.2.1,fun j ↦ (ha.2.2.2.1 j).1⟩

private theorem cellSubroutine_aux_blankRun (arg : SP E (fun u ↦ infoD (r u)))
    (h : ∀ u, ¬coveredD (r u)) (hs : ∀ u, E.oracle u = silent) :
    ISP E (fun u ↦ resultD (r u).I.g (r u).I.P
      (cellSubroutine_aux_blank (r u).I.P (r u).B (r u).S)) := by
  refine cellSubroutine_aux_emitGood arg ?_ (fun u ↦ cellSubroutine_aux_uncovered (r u).hs
    (h u)) hs
  have hp := arg.fst.fst.fst.fst
  have hg := residualProblem_aux_group hp.snd.fst.fst
  have b := cellSubroutine_aux_balanceRun arg
  have test := residualProblem_aux_same b b.len.zeroHeights
  have nil := (Run.no E).both (Run.no E)
  have k := hp.snd.snd.snd.len
  have yes := (Run.yes E).both (hp.snd.snd.fst.fst.len.zeroHeights.both
    ((k.vec (x := fun _ _ ↦ Value.integerVector (0 : Triple)) fun D _ _ ↦ (Run.const D 3).zeroHeights).both
      (k.vec (x := fun u _ ↦ Value.element (r u).I.g 0) fun _ l _ ↦ hg.fst.pull l)))
  refine (Run.one E).vec fun D l _ ↦ ((test.ite yes nil).pull l).congr fun i ↦ ?_
  unfold cellSubroutine_aux_blank
  split <;> rfl

variable {w : Ω → RepD}

private theorem cellSubroutine_aux_slowRun (arg : SP E (fun u ↦ infoD (w u).u))
    (hy : SP E (fun u ↦ (w u).y)) (h : ∀ u, ¬yesD (w u).u) (c : ∀ u, coveredD (w u).u)
    (hs : ∀ u, E.oracle u = silent) :
    ISP E (fun u ↦ resultD (w u).u.I.g (w u).u.I.P (cellSubroutine_aux_slowOutput
      (w u) (h u) (c u))) := by
  let z := fun u ↦ ((w u).ready.2 (h u) (c u)).choose
  have spec := fun u ↦ ((w u).ready.2 (h u) (c u)).choose_spec
  have h₁ : SP E (fun u ↦ .vec 1 fun _ ↦ optA (w u).u.I.g (z u)) :=
    hy.congr fun u ↦ (spec u).1
  have hz := h₁.get (i := fun _ ↦ 0) (.zero E)
  have hp := cellSubroutine_aux_rawRun (r := fun u ↦ (w u).u) arg false
  refine cellSubroutine_aux_emitGood (r := fun u ↦ (w u).u) arg ?_
    (fun u ↦ cellSubroutine_aux_slowGood (w u) (h u) (c u)) hs
  refine hz.fst.holds.branchOn ?_ ?_
  · intro D l
    let Y := fun i : {u // (z u).isSome} ↦ (z i.1).getD (cellSubroutine_aux_zero _ _ _)
    have he (i : {u // (z u).isSome}) : z i.1 = some (Y i) := by
      have := i.2
      unfold Y
      cases hh : z i.1 <;> simp [hh] at this ⊢
    let Q := fun u ↦ rawD (w u).u.I.T (w u).u.B (w u).u.S false
    have hf (i : {u // (z u).isSome}) : (Q i.1).Choices (Y i) := by
      have ht := (spec i.1).2
      rw [show ((w i.1).ready.2 (h i.1) (c i.1)).choose = some (Y i) from he i] at ht
      exact ht.1.2
    have hY : SP D (fun i ↦ flowOutput (w i.1).u.I.g (Y i)) :=
      (hz.snd.pull l).congr fun i ↦ by rw [he]; rfl
    refine (hp.snd.fst.fst.len.pull l).vec fun J b hi ↦ ?_
    refine (cellSubroutine_aux_recordRun (E := J) (hp.pull (b.trans l)) (hY.pull b)
      (fun i ↦ hf i.1) (z := fun i ↦ (w i.1.1).u.I.g i.2)
      (hi.congr fun _ ↦ by simp [Value.element])).congr fun i ↦ ?_
    unfold cellSubroutine_aux_slowOutput
    dsimp only
    rw [show ((w i.1.1).ready.2 (h i.1.1) (c i.1.1)).choose = some (Y i.1) from he _]
    rfl
  · intro D l
    refine (hp.snd.fst.fst.len.pull l).vec fun J b _ ↦ ?_
    refine ((Run.no J).both (Run.no J)).congr fun i ↦ ?_
    unfold cellSubroutine_aux_slowOutput
    dsimp only
    rw [show ((w i.1.1).ready.2 (h i.1.1) (c i.1.1)).choose = none from Option.not_isSome_iff_eq_none.mp i.1.2]; rfl

private theorem cellSubroutine_aux_fastRun (arg : SP E (fun u ↦ infoD (w u).u))
    (hy : SP E (fun u ↦ (w u).y)) (h : ∀ u, yesD (w u).u)
    (hs : ∀ u, E.oracle u = silent) :
    ISP E (fun u ↦ resultD (w u).u.I.g (w u).u.I.P
      (cellSubroutine_aux_fastOutput (w u) (h u))) := by
  let z := fun u ↦ ((w u).ready.1 (h u)).choose
  have h₁ : SP E (fun u ↦ .vec (Fintype.card (w u).u.I.T.L)
      fun i ↦ optA (w u).u.h (z u i)) := hy.congr fun u ↦ ((w u).ready.1 (h u)).choose_spec.1
  have hx : ISP E (fun u ↦ .vec (Fintype.card (w u).u.I.T.L) fun i ↦
      optA (w u).u.I.g (cellSubroutine_aux_fastOutput (w u) (h u) i)) :=
    (h₁.len.integer hs).vec fun D l hi ↦
      cellSubroutine_aux_backRun (E := D) (r := fun i ↦ (w i.1).u) (arg.pull l)
        (fun i ↦ h i.1) ((h₁.pull l).get (i := fun i ↦ i.2) hi) (l.silent hs)
  exact hx.share hs fun _ l hf ↦ cellSubroutine_aux_emitGood (r := fun u ↦ (w u).u)
    (arg.pull l) hf (fun u ↦ cellSubroutine_aux_fastGood (w u) (h u)) (l.silent hs)

private theorem cellSubroutine_aux_finishRun (arg : SP E (fun u ↦ infoD (w u).u))
    (hy : SP E (fun u ↦ (w u).y)) (hs : ∀ u, E.oracle u = silent) :
    ISP E (fun u ↦ cellSubroutine_aux_output (w u)) := by
  obtain ⟨h,c⟩ := cellSubroutine_aux_cases (r := fun u ↦ (w u).u) arg
  refine cellSubroutine_aux_branch h hs ?_ ?_
  · intro D l
    refine (cellSubroutine_aux_fastRun (E := D) (w := fun i ↦ w i.1) (arg.pull l) (hy.pull l)
      (fun i ↦ i.2) (l.silent hs)).congr fun i ↦ ?_
    rw [cellSubroutine_aux_output,dite_eq_left i.2]
  · intro D l
    refine cellSubroutine_aux_branch (c.pull l) (l.silent hs) ?_ ?_
    · intro J b
      have p := b.trans l
      refine (cellSubroutine_aux_slowRun (E := J) (w := fun i ↦ w i.1.1) (arg.pull p)
        (hy.pull p) (fun i ↦ i.1.2) (fun i ↦ i.2) (p.silent hs)).congr fun i ↦ ?_
      rw [cellSubroutine_aux_output,dite_eq_right i.1.2,dite_eq_left i.2]
    · intro J b
      have p := b.trans l
      refine (cellSubroutine_aux_blankRun (E := J) (r := fun i ↦ (w i.1.1).u)
        (arg.pull p) (fun i ↦ i.2) (p.silent hs)).congr fun i ↦ ?_
      rw [cellSubroutine_aux_output,dite_eq_right i.1.2,dite_eq_right i.2]

end

section
open Graphic
attribute [local instance] partitionSubroutine_aux_Input.add partitionSubroutine_aux_Input.fin
local notation "TaskD" => cellSubroutine_aux_Input
local notation "srcD" => cellSubroutine_aux_src
variable {Ω : Type*} {E : Env Ω} {r : Ω → TaskD}

local notation "RepD" => cellSubroutine_aux_Reply
local notation "readyD" => cellSubroutine_aux_ready
local notation "reqD" => cellSubroutine_aux_req

open Certificates
local notation "baseC" => partitionSubroutine_aux_base
local notation "preC" => partitionSubroutine_aux_previous

private def cellSubroutine_aux_sizeParam (m κ : ℕ) :=
  m + κ + 2^m + 2^(Z m+1) + boundaryBudget m κ

private def cellSubroutine_aux_base (u : TaskD) :=
  u.I.P.dimensions + cellSubroutine_aux_sizeParam u.I.m u.I.κ

local notation "baseD" => cellSubroutine_aux_base

private theorem cellSubroutine_aux_time :
    Time baseD (fun u ↦ (srcD u).words) ∧ Time baseD (fun u ↦ 2^u.I.m) ∧
    Time baseD (fun u ↦ 2^(Z u.I.m+1)) := by
  have old (u : TaskD) : baseC u.I ≤ baseD u := by
    simp only [cellSubroutine_aux_base,cellSubroutine_aux_sizeParam,partitionSubroutine_aux_base,
      partitionSubroutine_aux_previous,testingCostEstimate_aux_dim,add_assoc]
    omega
  obtain ⟨_,a,b,c,_⟩ := partitionSubroutine_aux_time
  refine ⟨?_,partitionSubroutine_aux_widen (a.pull cellSubroutine_aux_Input.I) old,
    partitionSubroutine_aux_widen (b.pull cellSubroutine_aux_Input.I) old⟩
  have hd : Time baseD fun u ↦ u.I.P.dimensions := Small.base.mono fun u ↦ Nat.le_add_right ..
  have hn : Time baseD fun u ↦ u.I.n := hd.mono fun _ ↦ by unfold TableGraph.dimensions; omega
  have he : Time baseD fun u ↦ u.I.e := hd.mono fun _ ↦ by unfold TableGraph.dimensions; omega
  have hk : Time baseD fun u ↦ u.I.k := hd.mono fun _ ↦ (testingCostEstimate_aux_count _).1
  have hg : Time baseD fun u ↦ Fintype.card u.I.G := Small.base.mono fun u ↦
    (testingCostEstimate_aux_order (preC u.I)).2.trans (by
      change u.I.m ≤ _
      unfold cellSubroutine_aux_base cellSubroutine_aux_sizeParam
      exact (Nat.le_add_right ..).trans ((Nat.le_add_right ..).trans ((Nat.le_add_right ..).trans
        ((Nat.le_add_right ..).trans (Nat.le_add_left ..)))))
  have hL : Time baseD fun u ↦ Fintype.card u.I.T.L := hg.mono fun u ↦
    Fintype.card_le_of_injective (fun x : u.I.T.L ↦ x.val) Subtype.val_injective
  have hp : Time baseD fun u ↦ u.B.pairs.length := Small.base.mono fun u ↦
    u.hb.2.1.1.trans (by
      exact (Nat.le_add_left ..).trans ((Nat.le_add_left ..).trans ((Nat.le_add_left ..).trans
        (Nat.le_add_left ..))))
  have pairs : Time baseD fun u ↦ (Value.ofList ballCode u.B.pairs).words := by
    apply WordCost.vec hp
    exact WordCost.pair
      (WordCost.pair (WordCost.index (hn.pull Sigma.fst))
        (WordCost.index (hn.pull Sigma.fst))) (WordCost.fractions (.const 2))
  have fix : Time baseD fun u ↦ (flowOutput u.I.g u.B.fixed).words := by
    exact WordCost.pair (WordCost.vec he (.const 1))
      (WordCost.pair (WordCost.vec hk
        (WordCost.vec (.const 3) (.const 1)))
        (WordCost.vec hk (WordCost.index (hg.pull Sigma.fst))))
  have br : Time baseD fun u ↦ (u.B.input u.I.g).words := by
    exact WordCost.pair pairs (WordCost.pair
      (WordCost.vec he (.const 1)) (WordCost.pair
        (WordCost.vec hk (.const 1)) (WordCost.pair
          (WordCost.vec hk (WordCost.index (hn.pull Sigma.fst))) fix)))
  have prev := partitionSubroutine_aux_widen (c.pull cellSubroutine_aux_Input.I) old
  have tail : Time baseD fun u ↦ (Value.pair (.mask u.S)
      (.vec (Fintype.card u.I.T.L) fun i ↦ .groupIndex u.I.g (u.h i).val)).words :=
    WordCost.pair (WordCost.vec hn (.const 1))
      (WordCost.vec hL (WordCost.index (hg.pull Sigma.fst)))
  exact (((prev.add br).add tail).add (.const 2)).mono fun u ↦ by
    simp only [cellSubroutine_aux_src,cellInput,packingInput,partitionSubroutine_aux_src,Value.words]
    omega

private theorem cellSubroutine_aux_pre :
    ∃ (p : ICode) (d b : ℕ), ∀ u : TaskD, Runs p d b (baseD u) (srcD u) (· = reqD u) := by
  obtain ⟨hw,hm,hz⟩ := cellSubroutine_aux_time
  let E := make baseD srcD hw
  have a : Act E srcD := Act.arg E rfl
  have t := cellSubroutine_aux_prepare (r := id) (Run.arg E) hm hz
  have z : Act E (fun u ↦ .fractions u.I.T.zHat) := a.snd.fst.fst.snd.fst
  have out := Act.beginInteger (E := E) a z (fun _ ↦ Nat.one_pos)
    (cellSubroutine_aux_requestRun (r := id) t (fun _ ↦ rfl))
  exact out.finish (fun _ ↦ rfl)

private theorem cellSubroutine_aux_post :
    ∃ (p : ICode) (d b : ℕ), ∀ (u : TaskD) (y : Value), readyD u y →
      Runs p d b (baseD u + y.words) (.pair (srcD u) y) (CellAnswer u.I.g u.I.T u.B u.S) := by
  let N := fun w : RepD ↦ baseD w.u + w.y.words
  let s := fun w : RepD ↦ Value.pair (srcD w.u) w.y
  obtain ⟨hw,hm,hz⟩ := cellSubroutine_aux_time
  have le (w : RepD) : baseD w.u ≤ N w := Nat.le_add_right ..
  have h : Time N (fun w ↦ (s w).words) := WordCost.pair
    (partitionSubroutine_aux_widen (hw.pull cellSubroutine_aux_Reply.u) le) (Small.base.mono fun w ↦ Nat.le_add_left ..)
  let E := make N s h
  have a : Act E s := Act.arg E rfl
  have z : Act E (fun w ↦ .fractions w.u.I.T.zHat) := a.fst.snd.fst.fst.snd.fst
  have t := cellSubroutine_aux_prepare (r := cellSubroutine_aux_Reply.u) (Run.arg E).fst
    (partitionSubroutine_aux_widen (hm.pull cellSubroutine_aux_Reply.u) le)
    (partitionSubroutine_aux_widen (hz.pull cellSubroutine_aux_Reply.u) le)
  have out := Act.beginInteger (E := E) a z (fun _ ↦ Nat.one_pos)
    (cellSubroutine_aux_finishRun (w := id) t (Run.arg E).snd (fun _ ↦ rfl))
  obtain ⟨p,d,b,run⟩ := out.finish (accept := fun w ↦ CellAnswer w.u.I.g w.u.I.T w.u.B w.u.S)
    cellSubroutine_aux_outCorrect
  exact ⟨p,d,b,fun u y hy ↦ run ⟨u,y,hy⟩⟩

end

section
open Finset Seed.Euclidean
local notation "costD" => RequestBatch.cost
variable {U V W Z' A d b : ℕ}

private theorem cellSubroutine_aux_at {r : Fin n → Value} (i : Fin n) :
    (r i).words ≤ (Value.vec n r).words ∧ (r i).width ≤ (Value.vec n r).width := by
  exact ⟨(single_le_sum (f := fun j ↦ (r j).words) (fun _ _ ↦ Nat.zero_le _) (mem_univ i)).trans
    ((Nat.le_add_right _ n).trans (Nat.le_succ _)), le_sup (f := fun j ↦ (r j).width) (mem_univ i)⟩

private def cellSubroutine_aux_charge (r v : Fin n → Value) (t : Fin n → Cost) :=
  fun i ↦ Cost.join (.answer (r i) (v i)) (t i)

local notation "chargeD" => cellSubroutine_aux_charge

private theorem cellSubroutine_aux_costs {x : Value} {r v : Fin n → Value} {a b c : Cost}
    {t : Fin n → Cost} (ha : a.time ≤ W) (hb : b.time ≤ W) (hc : c.time ≤ W)
    (wa : a.bits ≤ Z') (wb : b.bits ≤ Z') (wc : c.bits ≤ Z')
    (hr : (Value.vec n r).words ≤ W) (wr : (Value.vec n r).width ≤ Z')
    (hv : (x.pair (.vec n v)).words ≤ W) (wv : (x.pair (.vec n v)).width ≤ Z')
    (ht : ∀ i, (t i).time ≤ W) (wt : ∀ i, (t i).bits ≤ Z') :
    let z := (Cost.pair a (b.join (costD r (chargeD r v t))) x (.vec n v)).join c
    z.time ≤ (W+W+2)^6 ∧ z.bits ≤ Z' := by
  let y := Value.vec n v
  let q := Value.vec n r
  have hn : n+1 ≤ W := by
    simp only [Value.words] at hr
    omega
  have hY : y.words ≤ W := by change x.words + y.words + 1 ≤ W at hv; omega
  have wY : y.width ≤ Z' := (max_le_iff.mp wv).2
  let work := fun i : Fin n ↦ Cost.join (.step (.pair q (.idx i.val)) (r i)) (chargeD r v t i)
  have each (i : Fin n) : (work i).time ≤ (W+W+W+2)^2 + ((W+W+1)^2+W+1)+1 ∧
      (work i).bits ≤ Z' := by
    have h₁ := (cellSubroutine_aux_at (r := r) i).1.trans hr
    have h₂ := (cellSubroutine_aux_at (r := v) i).1.trans hY
    have w₁ := (cellSubroutine_aux_at (r := r) i).2.trans wr
    have w₂ := (cellSubroutine_aux_at (r := v) i).2.trans wY
    change (q.words+(i.val+1)+1+(r i).words+1)^2+(((r i).words+(v i).words+1)^2+
      (t i).time+1)+1 ≤ _ ∧ max (max (max q.width 0) (r i).width)
        (max (max (r i).width (v i).width) (t i).bits) ≤ _
    change q.words ≤ W at hr
    change q.width ≤ Z' at wr
    have := ht i
    have := wt i
    constructor
    · apply Nat.add_le_add_right
      apply Nat.add_le_add
      · exact Nat.pow_le_pow_left (by omega) _
      · gcongr
    · omega
  have hs := sum_le_sum (s := univ) (fun i _ ↦ (each i).1)
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at hs
  have hw : (Cost.many work).bits ≤ Z' := by
    change (univ.sup fun i ↦ (work i).bits) ≤ Z'
    exact Finset.sup_le fun i _ ↦ (each i).2
  have le : (costD r (chargeD r v t)).time ≤
      (W+W+1)^2 + (W*((W+W+W+2)^2 + ((W+W+1)^2+W+1)+1)+W^2)+1 := by
    change (q.words+(n+1)+1)^2 + ((∑ i, (work i).time)+(n+1)^2)+1 ≤ _
    exact Nat.add_le_add_right (Nat.add_le_add
      (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.add_le_add hr hn) _) _)
      (Nat.add_le_add (hs.trans (Nat.mul_le_mul_right _ (by omega))) (Nat.pow_le_pow_left hn _))) _
  have bits : (costD r (chargeD r v t)).bits ≤ Z' :=
    max_le (max_le wr (Nat.zero_le _)) hw
  have pair : (Cost.formPair x y).time ≤ (W+W)^2 := by
    apply Nat.pow_le_pow_left
    change x.words + y.words + 1 ≤ W at hv
    change 1 + x.words + y.words + (x.words+y.words+1) ≤ W+W
    omega
  constructor
  · change a.time+(b.time+(costD r (chargeD r v t)).time+1)+1+
      (Cost.formPair x y).time+c.time+1 ≤ _
    refine (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add
      (Nat.add_le_add_right (Nat.add_le_add ha (Nat.add_le_add_right (Nat.add_le_add hb le) _)) _) pair)
      hc) 1).trans ?_
    ring_nf
    omega
  · exact max_le (max_le (max_le wa (max_le wb bits)) wv) wc

end

section
open Finset Seed.Euclidean
local notation "copyA" => residualProblem_aux_copy
local notation "copyExp" => residualProblem_aux_copyExp
local notation "callExp" => residualProblem_aux_callExp
local notation "batchD" => RequestBatch.batch
variable {U V W Z' A d b : ℕ}

private theorem cellSubroutine_aux_pack {p j : ℕ} {v : Fin n → Value} (hu : 2 ≤ U)
    (hn : n ≤ U^p) (hv : ∀ i, (v i).words ≤ U^j) :
    (Value.vec n v).words ≤ U^(p+j+p+2) := by
  have h : (∑ i, (v i).words) ≤ U^(p+j) := by
    rw [pow_add]
    refine (sum_le_sum (fun i _ ↦ hv i)).trans ?_
    rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
    exact Nat.mul_le_mul_right _ hn
  exact addOneCost hu h hn

private def cellSubroutine_aux_caller (pre post : ICode) :=
  ICode.comp (.pair copyA (.comp pre batchD)) post

private def cellSubroutine_aux_payloadExp (p d : ℕ) :=
  p + callExp p d + p + 2 + p + 2

private def cellSubroutine_aux_common (p f d : ℕ) :=
  copyExp p + p + callExp p d + callExp (cellSubroutine_aux_payloadExp p d) f + d + 1

private def cellSubroutine_aux_degree (p f d : ℕ) :=
  callExp (cellSubroutine_aux_common p f d) 6

local notation "commonD" => cellSubroutine_aux_common
local notation "degreeD" => cellSubroutine_aux_degree

private theorem cellSubroutine_aux_finalBound {p f d : ℕ} (hu : 2 ≤ U) :
    (U^(commonD p f d)+U^(commonD p f d)+2)^6 ≤ U^(degreeD p f d) :=
  residualProblem_aux_callBound (a := commonD p f d) hu (C := 1) (by omega)
    le_rfl le_rfl (le_refl 6) (by rw [one_mul])

private theorem cellSubroutine_aux_leDegree (p f d : ℕ) : d ≤ degreeD p f d := by
  unfold cellSubroutine_aux_degree residualProblem_aux_callExp cellSubroutine_aux_common
  omega

private theorem cellSubroutine_aux_solverCall {q : ICode} {req : Value → Value → Prop}
    {x r v : Value} {t : Cost} (hx : req r x) (hu : ∀ y, req r y → y = x)
    (ht : IExec q x t v) (c : Cost) (y : Value) :
    chargedCall q req r c y ↔ (c = Cost.join (.answer r v) t ∧ y = v) ∧ True := by
  constructor
  · rintro ⟨a,b,hb,h,_,rfl⟩
    obtain rfl := hu _ hb
    obtain ⟨rfl,rfl⟩ := RequestBatch.unique h ht
    exact ⟨⟨rfl,rfl⟩,trivial⟩
  · rintro ⟨⟨rfl,rfl⟩,_⟩
    exact ⟨x,t,hx,ht,(Seed.Integral.noCalls ht).1,rfl⟩

end

section
open Finset Seed.Euclidean
local notation "stepA" => residualProblem_aux_step
local notation "copyExp" => residualProblem_aux_copyExp
local notation "callExp" => residualProblem_aux_callExp
local notation "costD" => RequestBatch.cost
variable {U V W Z' A d b : ℕ}

local notation "chargeD" => cellSubroutine_aux_charge

local notation "commonD" => cellSubroutine_aux_common
local notation "degreeD" => cellSubroutine_aux_degree
local notation "payloadExp" => cellSubroutine_aux_payloadExp
local notation "callerD" => cellSubroutine_aux_caller

private theorem cellSubroutine_aux_perCall {r : Fin n → Value} {i : Fin n}
    {q : ICode} {req : Value → Value → Prop} {p N j l c : ℕ}
    {x : Value} {ok : Value → Prop}
    (hu : 2 ≤ U) (hv : U ≤ V) (hn : N ≤ U^p)
    (hr : (Value.vec n r).width ≤ V^p) (hc : c ≤ U)
    (hd : j ≤ d) (hb : l ≤ d)
    (hx : req (r i) x) (uniq : ∀ y, req (r i) y → y = x) (hwidth : x.width ≤ (r i).width)
    (ha : Runs q j l N x ok c) :
    ∃ t v, (∀ a y, chargedCall q req (r i) a y ↔
      (a = Cost.join (.answer (r i) v) t ∧ y = v) ∧ True) ∧
      ok v ∧ t.calls = 0 ∧ t.time ≤ U^(callExp p d) ∧ t.bits ≤ V^(callExp p d) ∧
      v.words ≤ U^(callExp p d) ∧ v.width ≤ V^(callExp p d) := by
  have hw := hwidth.trans ((cellSubroutine_aux_at (r := r) i).2.trans hr)
  obtain ⟨v,⟨t,ht,ht',hw'⟩,ok⟩ := residualProblem_aux_runsStep hu hv hc hn hw hd hb ha
  obtain ⟨hy,hv⟩ := (integer_sized ht).2.2.2
  exact ⟨t,v,cellSubroutine_aux_solverCall hx uniq ht,ok,(Seed.Integral.noCalls ht).1,
    ht',hw',hy.trans ht',hv.trans hw'⟩

set_option maxHeartbeats 800000 in
private theorem cellSubroutine_aux_counted {x₁ x₂ : Value} {r : Fin n → Value}
    {pre post q : ICode} {req : Value → Value → Prop} {ok : Fin n → Value → Prop}
    {p s f₁ f₂ j l c limit K N : ℕ} {accept : Value → Prop}
    (hu : 2 ≤ U) (hv : U ≤ V) (eu : U = K*(s+2)) (ev : V = K*(s+(x₁.pair x₂).width+2))
    (hn : N ≤ U^p) (hs : s ≤ U^p) (hc : c ≤ U)
    (hd : j ≤ d) (hb : l ≤ d) (hl : n ≤ limit)
    (hp : stepA U V pre (.pair x₁ x₂) (.vec n r) p)
    (run : ∀ i, ∃ a M, req (r i) a ∧ (∀ y, req (r i) y → y = a) ∧
      a.width ≤ (r i).width ∧ M ≤ s ∧ Runs q j l M a (ok i) c)
    (hf : ∀ v, (∀ i, ok i (v i)) → Runs post f₁ f₂ (N+(Value.vec n v).words)
      (.pair (.pair x₁ x₂) (.vec n v)) accept) :
    CountedRuns (callerD pre post) (chargedCall q req) limit (degreeD p (f₁+f₂) d)
      (degreeD p (f₁+f₂) d) s (.pair x₁ x₂) accept (K^(degreeD p (f₁+f₂) d)) := by
  let f := f₁+f₂
  let A := commonD p f d
  have hu' : 0 < U := by omega
  have hv' : 0 < V := by omega
  obtain ⟨b,hpre,bt,bw⟩ := hp
  obtain ⟨_,sx,wx,sr,wr⟩ := integer_sized hpre
  obtain ⟨a,ha,at',aw⟩ := residualProblem_aux_copyBound hu (hu.trans hv) (sx.trans bt) (wx.trans bw)
  choose x M hx uniq hwidth hM alg using run
  have each := fun i ↦ cellSubroutine_aux_perCall (r := r) (i := i) hu hv ((hM i).trans hs)
    (wr.trans bw) hc hd hb (hx i) (uniq i) (hwidth i) (alg i)
  choose t v call hit zero ht hw vs vw using each
  let z := Value.vec n v
  have hz : z.words ≤ U^(p + callExp p d + p + 2) :=
    cellSubroutine_aux_pack hu (le_trans (by simp only [Value.words]; omega : n ≤ (Value.vec n r).words)
      (sr.trans bt)) vs
  have hN : N + z.words ≤ U^(payloadExp p d) :=
    (by rw [add_comm]; exact (Nat.le_succ _).trans (addOneCost hu hz hn))
  have hW : ((x₁.pair x₂).pair z).width ≤ V^(payloadExp p d) := by
    refine max_le ((wx.trans bw).trans (Nat.pow_le_pow_right hv' ?_))
      (Finset.sup_le fun i _ ↦ (vw i).trans (Nat.pow_le_pow_right hv' ?_)) <;>
      unfold cellSubroutine_aux_payloadExp <;> omega
  obtain ⟨out,⟨c',hpost,ct,cw⟩,ans⟩ := residualProblem_aux_runsStep hu hv (by omega : 1 ≤ U)
    hN hW (Nat.le_add_right f₁ f₂) (Nat.le_add_left f₂ f₁) (hf v hit)
  have pa : p ≤ A := by unfold A cellSubroutine_aux_common; omega
  have ca : copyExp p ≤ A := by unfold A cellSubroutine_aux_common; omega
  have ta : callExp p d ≤ A := by unfold A cellSubroutine_aux_common; omega
  have fa : callExp (payloadExp p d) f ≤ A := by unfold A cellSubroutine_aux_common; omega
  have a₁ := at'.trans (Nat.pow_le_pow_right hu' ca)
  have a₂ := aw.trans (Nat.pow_le_pow_right hv' ca)
  have b₁ := bt.trans (Nat.pow_le_pow_right hu' pa)
  have b₂ := bw.trans (Nat.pow_le_pow_right hv' pa)
  have c₁ := ct.trans (Nat.pow_le_pow_right hu' fa)
  have c₂ := cw.trans (Nat.pow_le_pow_right hv' fa)
  have sizes := integer_sized hpost
  obtain ⟨time,bits⟩ := cellSubroutine_aux_costs (t := t) (r := r) (v := v) a₁ b₁ c₁ a₂ b₂ c₂
    (sr.trans b₁) (wr.trans b₂) (sizes.2.1.trans c₁) (sizes.2.2.1.trans c₂)
    (fun i ↦ (ht i).trans (Nat.pow_le_pow_right hu' ta))
    (fun i ↦ (hw i).trans (Nat.pow_le_pow_right hv' ta))
  apply (RequestBatch.batch_run (t := chargeD r v t) (P := fun _ ↦ True) ha hpre hpost
    call _).mpr
  refine ⟨fun _ ↦ trivial,?_,?_,?_,ans⟩
  · have calls := RequestBatch.batch_calls (r := r) (t := chargeD r v t)
      (fun i ↦ by simp [cellSubroutine_aux_charge,Cost.join,Cost.answer,zero])
    change a.calls+(b.calls+(costD r (chargeD r v t)).calls)+c'.calls ≤ limit
    rw [(Seed.Integral.noCalls ha).1,(Seed.Integral.noCalls hpre).1,calls,
      (Seed.Integral.noCalls hpost).1]
    omega
  · rw [← mul_pow,← eu]
    exact time.trans (cellSubroutine_aux_finalBound hu)
  · rw [← mul_pow,← ev]
    apply bits.trans
    apply Nat.pow_le_pow_right hv'
    unfold cellSubroutine_aux_degree residualProblem_aux_callExp
    change A ≤ (A+A+5)*6+1
    omega

end

section
open Graphic
attribute [local instance] partitionSubroutine_aux_Input.add partitionSubroutine_aux_Input.fin
local notation "TaskD" => cellSubroutine_aux_Input
local notation "srcD" => cellSubroutine_aux_src
local notation "balD" => cellSubroutine_aux_balance
variable {Ω : Type*} {E : Env Ω} {r : Ω → TaskD}

local notation "readyD" => cellSubroutine_aux_ready
local notation "reqD" => cellSubroutine_aux_req

open Certificates

open Finset Seed.Euclidean
local notation "callExp" => residualProblem_aux_callExp
local notation "degreeD" => cellSubroutine_aux_degree
local notation "callerD" => cellSubroutine_aux_caller
local notation "baseD" => cellSubroutine_aux_base
local notation "padD" => cellSubroutine_aux_sizeParam

private theorem cellSubroutine_aux_execute
    {pre post q : ICode} {p f₁ f₂ d j l c limit K z : ℕ} (u : TaskD)
    {H : Type} [AddCommGroup H] [Fintype H]
    (g : Fin (Fintype.card H) ≃ H) (tag : Bool)
    (Q : Fin z → TableGraph H u.I.n u.I.e u.I.k) (ok : Fin z → Value → Prop)
    (hK : padD u.I.m u.I.κ + 2 ≤ K)
    (hc : c ≤ K) (hd : j ≤ d) (hb : l ≤ d) (hl : z ≤ limit)
    (hp : Runs pre p p (baseD u) (srcD u) (· = reqD u))
    (hf : ∀ y, readyD u y → Runs post f₁ f₂ (baseD u+y.words) (.pair (srcD u) y)
      (CellAnswer u.I.g u.I.T u.B u.S))
    (he : reqD u = .vec z fun i ↦ .pair (.bit tag)
      (.pair ((Q i).input g) (.integerVector (balD u.I.P u.B u.S))))
    (valid : ∀ i, (Q i).Valid)
    (dim : ∀ i, (Q i).dimensions ≤ u.I.P.dimensions)
    (run : ∀ i, Runs q j l (Q i).dimensions
      (.pair ((Q i).input g) (.integerVector (balD u.I.P u.B u.S))) (ok i) c)
    (ans : ∀ v : Fin z → Value, (∀ i, ok i (v i)) → readyD u (.vec z v)) :
    let D := degreeD (callExp 1 p) (f₁+f₂) d
    CountedRuns (callerD pre post) (chargedCall q (optimizationRequest g tag 1
      (2+u.I.P.dimensions))) limit D D u.I.P.dimensions (srcD u)
        (CellAnswer u.I.g u.I.T u.B u.S) (K^D) := by
  let s := u.I.P.dimensions
  let U := K*(s+2)
  let V := K*(s+(srcD u).width+2)
  have hk : 2 ≤ K := by omega
  have ku : K ≤ U := Nat.le_mul_of_pos_right _ (by omega)
  have hu : 2 ≤ U := hk.trans ku
  have hv : U ≤ V := Nat.mul_le_mul_left K (by omega)
  have hn : baseD u ≤ U := by
    change s + padD u.I.m u.I.κ ≤ K*(s+2)
    rw [Nat.mul_add]
    have := Nat.le_mul_of_pos_left s (by omega : 0 < K)
    omega
  have hs : s ≤ baseD u := Nat.le_add_right ..
  have wx : (srcD u).width ≤ V := (show (srcD u).width ≤ s+(srcD u).width+2 by omega).trans
    (Nat.le_mul_of_pos_left _ (by omega))
  obtain ⟨out,hp',hout⟩ := residualProblem_aux_runsStep hu hv (by omega : 1 ≤ U)
    (a := 1) (by simpa using hn) (by simpa using wx) le_rfl le_rfl hp
  change out = reqD u at hout
  rw [hout,he] at hp'
  have hN := hn.trans (le_self_pow₀ (by omega : 1 ≤ U)
    (show callExp 1 p ≠ 0 by unfold residualProblem_aux_callExp; omega))
  apply cellSubroutine_aux_counted (d := d) (ok := ok) (f₁ := f₁) (f₂ := f₂) hu hv
    rfl rfl hN (hs.trans hN) (hc.trans ku) hd hb hl hp'
  · intro i
    refine ⟨_,_,⟨rfl,_,_,_,Q i,balD u.I.P u.B u.S,valid i,?_,rfl⟩,
      fun y hy ↦ (Value.pair.inj hy.1).2.symm,le_max_right _ _,dim i,run i⟩
    rw [one_mul]
    exact Nat.add_le_add_left (dim i) 2
  · exact fun v h ↦ hf _ (ans v h)

end

section
open Graphic
attribute [local instance] partitionSubroutine_aux_Input.add partitionSubroutine_aux_Input.fin
local notation "TaskD" => cellSubroutine_aux_Input
local notation "srcD" => cellSubroutine_aux_src
local notation "rawD" => cellSubroutine_aux_local
local notation "balD" => cellSubroutine_aux_balance
local notation "subD" => cellSubroutine_aux_sub
variable {Ω : Type*} {E : Env Ω} {r : Ω → TaskD}

local notation "yesD" => cellSubroutine_aux_yes
local notation "coveredD" => cellSubroutine_aux_covered
local notation "phiD" => cellSubroutine_aux_witness

local notation "readyD" => cellSubroutine_aux_ready
local notation "reqD" => cellSubroutine_aux_req

open Certificates

open Finset Seed.Euclidean
local notation "callExp" => residualProblem_aux_callExp
local notation "degreeD" => cellSubroutine_aux_degree
local notation "callerD" => cellSubroutine_aux_caller
local notation "baseD" => cellSubroutine_aux_base
local notation "padD" => cellSubroutine_aux_sizeParam

private theorem cellSubroutine_aux_run {pre post ordinary subgroup : ICode}
    {p f₁ f₂ d j l j' l' c c' K : ℕ} (u : TaskD)
    (hK : padD u.I.m u.I.κ + 2 ≤ K) (hc : c ≤ K) (hc' : c' ≤ K)
    (hd : j ≤ d) (hb : l ≤ d) (hd' : j' ≤ d) (hb' : l' ≤ d)
    (hp : Runs pre p p (baseD u) (srcD u) (· = reqD u))
    (hf : ∀ y, readyD u y → Runs post f₁ f₂ (baseD u+y.words) (.pair (srcD u) y)
      (CellAnswer u.I.g u.I.T u.B u.S))
    (ho : ∀ Q : TableGraph u.I.G u.I.n u.I.e u.I.k, Q.Valid →
      Runs ordinary j l Q.dimensions
        (.pair (Q.input u.I.g) (.integerVector (balD u.I.P u.B u.S)))
        (OrdinaryFlowOptimum u.I.g Q (balD u.I.P u.B u.S)) c)
    (hr : ∀ Q : TableGraph u.I.T.L u.I.n u.I.e u.I.k, Q.Valid →
      Runs subgroup j' l' Q.dimensions
        (.pair (Q.input u.h) (.integerVector (balD u.I.P u.B u.S)))
        (FlowOptimum u.h Q (balD u.I.P u.B u.S)) c') :
    let D := degreeD (callExp 1 p) (f₁+f₂) d
    let accept := CellAnswer u.I.g u.I.T u.B u.S
    CountedRuns (callerD pre post) (chargedCall ordinary (optimizationRequest u.I.g false 1
      (2+u.I.P.dimensions))) 1 D D u.I.P.dimensions (srcD u) accept (K^D) ∨
    CountedRuns (callerD pre post) (chargedCall subgroup (optimizationRequest u.h true 1
      (2+u.I.P.dimensions))) (Fintype.card u.I.T.L) D D u.I.P.dimensions (srcD u) accept (K^D) := by
  let b := balD u.I.P u.B u.S
  by_cases h : yesD u
  · right
    let Q := fun i ↦ subD u.hb u.hs (phiD h) (u.h i)
    have valid (i) : (Q i).Valid := cellSubroutine_aux_subValid u.hb u.hs (phiD h) _
    refine cellSubroutine_aux_execute u u.h true Q (fun i ↦ FlowOptimum u.h (Q i) b)
      hK hc' hd' hb' le_rfl hp hf (by rw [cellSubroutine_aux_req,dite_eq_left h])
      valid (fun i ↦ cellSubroutine_aux_subDim u.hb u.hs (phiD h) _) (fun i ↦ hr _ (valid i)) ?_
    intro v hv
    choose z he hz using fun i ↦ cellSubroutine_aux_reply (hv i)
    exact ⟨fun _ ↦ ⟨z,congrArg (Value.vec _) (funext he),hz⟩,fun hn ↦ (hn h).elim⟩
  left
  let Q := rawD u.I.T u.B u.S false
  have valid : Q.Valid := cellSubroutine_aux_valid _ _ _ _
  by_cases cov : coveredD u
  · refine cellSubroutine_aux_execute (z := 1) u u.I.g false (fun _ ↦ Q)
      (fun _ ↦ OrdinaryFlowOptimum u.I.g Q b) hK hc hd hb le_rfl hp hf
      (by rw [cellSubroutine_aux_req,dite_eq_right h,ite_eq_left cov]) (fun _ ↦ valid)
      (fun _ ↦ cellSubroutine_aux_dim _ _ _ _) (fun _ ↦ ho _ valid) ?_
    intro v hv
    obtain ⟨z,he,hz⟩ := cellSubroutine_aux_reply (hv 0)
    exact ⟨fun ht ↦ (h ht).elim,fun _ _ ↦ ⟨z,congrArg (Value.vec _) (funext fun i ↦
      by rw [Fin.eq_zero i]; exact he),hz⟩⟩
  · refine cellSubroutine_aux_execute (z := 0) u u.I.g false (fun _ ↦ Q)
      (fun _ ↦ OrdinaryFlowOptimum u.I.g Q b) hK hc hd hb (Nat.zero_le _) hp hf
      ?_ (fun _ ↦ valid) (fun _ ↦ cellSubroutine_aux_dim _ _ _ _) (fun _ ↦ ho _ valid) ?_
    · rw [cellSubroutine_aux_req,dite_eq_right h,ite_eq_right cov]
      exact congrArg (Value.vec _) (funext fun i ↦ Fin.elim0 i)
    · exact fun _ _ ↦ ⟨fun ht ↦ (h ht).elim,fun _ ht ↦ (cov ht).elim⟩

private theorem cellSubroutine_aux_widen {q : ICode} {a b c d N : ℕ} {x : Value}
    {ok : Value → Prop} (ha : a ≤ d) (hb : b ≤ d) (h : Runs q a b N x ok c) :
    Runs q d d N x ok c := by
  obtain ⟨t,y,he,hz,ht,hw,ho⟩ := h
  exact ⟨t,y,he,hz,ht.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) ha)),
    hw.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hb)),ho⟩

private theorem cellSubroutine_aux_subcoeff {subgroup : ICode} {d b : ℕ}
    (h : SmallerGroups subgroup (Fintype.card G) d b) :
    ∃ C : ℕ, ∀ L : AddSubgroup G, L ≠ ⊤ → ∃ c ≤ C,
      ∀ {n e k : ℕ} (g : Fin (Fintype.card L) ≃ L)
        (P : TableGraph L n e k) (v : Vec ℤ n), P.Valid →
        Runs subgroup d b P.dimensions (.pair (P.input g) (.integerVector v))
          (FlowOptimum g P v) c := by
  have each (L : AddSubgroup G) : ∃ c : ℕ, L ≠ ⊤ →
      ∀ {n e k : ℕ} (g : Fin (Fintype.card L) ≃ L)
        (P : TableGraph L n e k) (v : Vec ℤ n), P.Valid →
        Runs subgroup d b P.dimensions (.pair (P.input g) (.integerVector v))
          (FlowOptimum g P v) c := by
    by_cases ht : L = ⊤
    · exact ⟨0,fun hn ↦ (hn ht).elim⟩
    have hl : Fintype.card L < Fintype.card G := by
      apply Fintype.card_lt_of_injective_not_surjective (fun x : L ↦ x.val) Subtype.val_injective
      intro hs
      apply ht
      apply top_unique
      intro x _
      obtain ⟨y,rfl⟩ := hs x
      exact y.property
    obtain ⟨c,hc⟩ := h L hl
    exact ⟨c,fun _ ↦ hc⟩
  choose c hc using each
  let _ : Fintype (AddSubgroup G) := Fintype.ofFinite _
  exact ⟨univ.sup c,fun L hl ↦ ⟨c L,le_sup (f := c) (mem_univ L),hc L hl⟩⟩

end

private def cellSubroutine_aux_growth (M : ℕ → ℕ) (a : CellParameters) :=
  M a.orderBound + a.recursiveTimeDegree + a.recursiveWidthDegree

set_option maxHeartbeats 1000000 in
private theorem cellSubroutine_aux_computable (p f : ℕ) {M : ℕ → ℕ} (hM : Computable M) :
    Computable (fun a ↦ cellSubroutine_aux_degree p f (cellSubroutine_aux_growth M a)) := by
  let enc : CellParameters ≃ ℕ × ℕ × ℕ × ℕ :=
    { toFun := fun a ↦
        (a.orderBound,a.deletionBound,a.recursiveTimeDegree,a.recursiveWidthDegree)
      invFun := fun (m,κ,d,w) ↦ ⟨m,κ,d,w⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have h : Computable enc := (Primrec.of_equiv (e := enc)).to_comp
  have add := Primrec.nat_add.to_comp
  have mul := Primrec.nat_mul.to_comp
  have hC {d e : CellParameters → ℕ} (hd : Computable d) (he : Computable e) :
      Computable (fun a ↦ residualProblem_aux_callExp (d a) (e a)) :=
    add.comp (mul.comp (add.comp (add.comp hd hd) (.const 5)) he) (.const 1)
  have x := Computable.snd.comp (Computable.snd.comp h)
  have d : Computable (cellSubroutine_aux_growth M) :=
    add.comp (add.comp (hM.comp (Computable.fst.comp h)) (Computable.fst.comp x))
      (Computable.snd.comp x)
  have t := hC (.const p) d
  have y : Computable (fun a ↦ cellSubroutine_aux_payloadExp p (cellSubroutine_aux_growth M a)) :=
    add.comp (add.comp (add.comp (add.comp (add.comp (.const p) t) (.const p))
      (.const 2)) (.const p)) (.const 2)
  have z : Computable (fun a ↦ cellSubroutine_aux_common p f (cellSubroutine_aux_growth M a)) :=
    add.comp (add.comp (add.comp (add.comp (.const (residualProblem_aux_copyExp p + p)) t)
      (hC y (.const f))) d) (.const 1)
  exact hC z (.const 6)

/-- Claim 9.D (Cell subroutine). Assume Theorem 9.1 for smaller groups and take a cell
of a branch constructed in Section 9.4. The standing hypothesis CellBranch includes the
construction rules as well as IndependentCells. Return at most |G| feasible local assignments
with labels and costs. Under Claim 9.C (a)–(c), one matches the local label of X at no
higher cost. Use at most one ordinary optimization or at most |L| optimizations over L.
Each request has size at most C(m) times the parent size. One caller works with
any supplied inductive solver. The two degrees are computable from m, κ and the solver's
time and width degrees. For each fixed G one coefficient bounds the complete runs. -/
theorem cellSubroutine :
    ∃ (q ordinary : ICode) (C : ℕ → ℕ) (time width : CellParameters → ℕ),
      Computable C ∧ Computable time ∧ Computable width ∧
    ∀ (a : CellParameters) (order : ℕ), order ≤ a.orderBound →
    ∀ subgroup : ICode, SmallerGroups subgroup order a.recursiveTimeDegree a.recursiveWidthDegree →
      OrdinarySolver ordinary order (time a) (width a) ∧
      ∀ (G : Type) [AddCommGroup G] [Fintype G], Fintype.card G = order → ∃ coeff : ℕ,
        ∀ (g : Fin (Fintype.card G) ≃ G) {n e k : ℕ} (P : TableGraph G n e k)
          (T : Survivor P a.orderBound a.deletionBound) (B : Branch G n e k) S,
          CellBranch T B → Cell T B S →
          CellOptimizations q ordinary subgroup (C a.orderBound) (time a) (width a) coeff
            g T B S (CellAnswer g T B S) := by
  obtain ⟨ordinary,j,l,hj,hl,ord⟩ := cellSubroutine_aux_solver
  obtain ⟨pre,z,w,prep⟩ := cellSubroutine_aux_pre
  obtain ⟨post,f₁,f₂,finish⟩ := cellSubroutine_aux_post
  obtain ⟨M,hM,hmax⟩ := residualProblem_aux_boundMax (fun m ↦ j m + l m)
    (Primrec.nat_add.to_comp.comp hj hl)
  let p := residualProblem_aux_callExp 1 (z+w)
  let D := fun a ↦ cellSubroutine_aux_degree p (f₁+f₂) (cellSubroutine_aux_growth M a)
  have hc : Computable D := cellSubroutine_aux_computable _ _ hM
  refine ⟨cellSubroutine_aux_caller pre post,ordinary,fun _ ↦ 1,D,D,.const 1,hc,hc,?_⟩
  intro a order hm subgroup hsub
  let d := cellSubroutine_aux_growth M a
  have bound := hmax _ _ hm
  have h₁ : j order ≤ d := by unfold d cellSubroutine_aux_growth; omega
  have h₂ : l order ≤ d := by unfold d cellSubroutine_aux_growth; omega
  have h₃ : a.recursiveTimeDegree ≤ d := by unfold d cellSubroutine_aux_growth; omega
  have h₄ : a.recursiveWidthDegree ≤ d := by unfold d cellSubroutine_aux_growth; omega
  have he : d ≤ D a := cellSubroutine_aux_leDegree _ _ _
  constructor
  · intro H _ _ ho
    obtain ⟨c,run⟩ := ord order H ho
    exact ⟨c,fun g Q b hv ↦
      cellSubroutine_aux_widen (h₁.trans he) (h₂.trans he) (run g Q b hv)⟩
  intro G _ _ hg
  obtain ⟨c,run⟩ := ord order G hg
  obtain ⟨C,sub⟩ := cellSubroutine_aux_subcoeff (G := G) (hg.symm ▸ hsub)
  let K := cellSubroutine_aux_sizeParam a.orderBound a.deletionBound + 2 + c + C
  refine ⟨K^(D a),?_⟩
  intro g n e k P T B S hb hs h
  let i : partitionSubroutine_aux_Input := ⟨G,g,n,e,k,a.orderBound,a.deletionBound,P,T⟩
  let u : cellSubroutine_aux_Input := ⟨i,B,S,h,hb,hs⟩
  obtain ⟨c',hle,alg⟩ := sub T.L T.proper
  have hk : cellSubroutine_aux_sizeParam u.I.m u.I.κ + 2 ≤ K :=
    (Nat.le_add_right _ c).trans (Nat.le_add_right _ C)
  exact cellSubroutine_aux_run u hk (by unfold K; omega : c ≤ K) (by unfold K; omega : c' ≤ K)
    h₁ h₂ h₃ h₄ (cellSubroutine_aux_widen (Nat.le_add_right z w) (Nat.le_add_left w z) (prep u))
    (finish u) (fun Q hv ↦ run g Q _ hv) (fun Q hv ↦ alg h Q _ hv)

end GroupOptimization.GroupConstrainedIP
