import GroupOptimization.Minimization.Seed.Layers
import GroupOptimization.Assembly.Branch
import GroupOptimization.GroupConstrainedIP.Programs.TableBounds
import GroupOptimization.GroupConstrainedIP.Lemmas.Columns.BoxInitial
import GroupOptimization.GroupConstrainedIP.Lemmas.Traces.Node

noncomputable section

namespace GroupOptimization.GroupConstrainedIP

open Polyhedra Matrix IP GroupSFM.Machine
open scoped Classical

open Assembly Signed Circuits Ports ResiduePatterns

variable {n b k : ℕ}

/-- Section 5.2. Original elements in column order, then three entries per tree edge.
This fixed order also encodes a subset by a bit at each position. -/
def coordinateArray (a : Coordinates n k → Value) : Value :=
  .pair (.vec n fun i ↦ a (.inl i)) (.vec k fun j ↦ .vec 3 fun i ↦ a (.inr (j,i)))

/-- Lemmas 5.2 and 5.3. A TU entry is −1, 0 or 1. Two bits indicate negative and
positive entries, respectively. Positions outside the indicated submatrix are zero. -/
def tuEntry (a : ℤ) : Value := .pair (.bit (decide (a < 0))) (.bit (decide (0 < a)))

/-- Lemma 5.2. Return all rows, using the coordinate order of the tree. The vector
length records the row count even when the node has no variables. -/
def replacementOutput {p : ℕ} {I : Set (Coordinates n k)} (A : Matrix (Fin p) I ℤ) : Value :=
  .vec p fun r ↦ coordinateArray fun i ↦ tuEntry (if h : i ∈ I then A r ⟨i,h⟩ else 0)

open GroupSFM hiding Table
open StarRefinement Traces

section
variable {p m r : ℕ}

private abbrev replacingMarkerSets_aux_pair (p m r : ℕ) := Mat ℤ p m × Mat ℤ p r

private def replacingMarkerSets_aux_step (A : replacingMarkerSets_aux_pair p m r) (j : Fin m) :
    replacingMarkerSets_aux_pair p m r :=
  if h : ∃ i, A.1 i j ≠ 0 then
    let i := Machine.pick h
    let a := fun t ↦ A.1 t j * A.1 i j
    (reduce i a A.1, reduce i a A.2)
  else A

private def replacingMarkerSets_aux_scan (A : replacingMarkerSets_aux_pair p m r) :
    ℕ → replacingMarkerSets_aux_pair p m r
  | 0 => A
  | t + 1 =>
    let B := replacingMarkerSets_aux_scan A t
    if h : t < m then replacingMarkerSets_aux_step B ⟨t,h⟩ else B

private def replacingMarkerSets_aux_elim (M : Mat ℤ p m) (N : Mat ℤ p r) :=
  (replacingMarkerSets_aux_scan (M,N) m).2

private theorem replacingMarkerSets_aux_inv (M : Mat ℤ p m) (N : Mat ℤ p r)
    (h : TotallyUnimodular (M.fromCols N)) (t : ℕ) :
      let A := replacingMarkerSets_aux_scan (M,N) t
      TotallyUnimodular (A.1.fromCols A.2) ∧ (∀ i j, j.val < t → A.1 i j = 0) ∧
      ∀ (R : Type) [CommRing R] (x : Fin r → R),
        (∃ y, castM R A.1 *ᵥ y = castM R A.2 *ᵥ x) ↔
          ∃ y, castM R M *ᵥ y = castM R N *ᵥ x := by
    induction t with
    | zero => exact ⟨h,by simp,fun _ _ _ ↦ Iff.rfl⟩
    | succ t ih =>
      let A := replacingMarkerSets_aux_scan (M,N) t
      obtain ⟨hu,hz,he⟩ := ih
      rw [replacingMarkerSets_aux_scan]
      by_cases ht : t < m
      · rw [dite_eq_left ht]
        let c : Fin m := ⟨t,ht⟩
        change let B := replacingMarkerSets_aux_step A c; _
        unfold replacingMarkerSets_aux_step
        split
        · next hx =>
          let i := Machine.pick hx
          have hc : A.1 i c = 1 ∨ A.1 i c = -1 := by
            have hn : A.1 i c ≠ 0 := Machine.pick_spec hx
            have hb : |A.1 i c| ≤ 1 := (sign_iff_abs_le _).mp (hu.apply i (.inl c))
            have := abs_le.mp hb
            omega
          let a := fun j ↦ A.1 j c * A.1 i c
          refine ⟨reduce_tu hu i c hc,?_,fun R _ x ↦ Iff.trans ?_ (he R x)⟩
          · intro l j hj
            change reduce i a A.1 l j = 0
            by_cases hj' : j = c
            · subst j
              rcases hc with e|e <;> simp [reduce,a,e]
            have lt : j.val < t := by have := mt Fin.ext hj'; dsimp [c] at this; omega
            exact show A.1 l j - a l * A.1 i j = 0 by rw [hz l j lt,hz i j lt,mul_zero,sub_zero]
          constructor
          · rintro ⟨y,hy⟩
            let w : R := (castM R A.2 *ᵥ x) i - (castM R A.1 *ᵥ y) i
            refine ⟨y + Pi.single c ((A.1 i c : R) * w),?_⟩
            rw [mulVec_add,mulVec_single]
            ext l
            have e : (castM R (reduce i a A.1) *ᵥ y) l =
                (castM R (reduce i a A.2) *ᵥ x) l := congrFun hy l
            rw [reduce_apply,reduce_apply] at e
            change (castM R A.1 *ᵥ y) l + (A.1 l c : R) * ((A.1 i c : R) * w) =
              (castM R A.2 *ᵥ x) l
            unfold a at e
            rw [Int.cast_mul] at e
            unfold w
            linear_combination e
          · rintro ⟨y,hy⟩
            refine ⟨y,?_⟩
            change castM R (reduce i a A.1) *ᵥ y = castM R (reduce i a A.2) *ᵥ x
            ext l
            rw [reduce_apply,reduce_apply,hy]
        next hx =>
          refine ⟨hu,fun i j hj ↦ ?_,he⟩
          by_cases h' : j.val < t
          · exact hz _ _ h'
          have eq : j = c := Fin.ext (by dsimp [c]; omega)
          exact eq.symm ▸ not_not.mp (fun hn ↦ hx ⟨i,hn⟩)
      · rw [dite_eq_right ht]
        exact ⟨hu,fun i j _ ↦ hz i j (by omega),he⟩

private theorem replacingMarkerSets_aux_correct (M : Mat ℤ p m) (N : Mat ℤ p r)
    (h : TotallyUnimodular (M.fromCols N)) :
    let B := replacingMarkerSets_aux_elim M N
    TotallyUnimodular B ∧ ∀ (R : Type) [CommRing R] (x : Fin r → R),
      castM R B *ᵥ x = 0 ↔ ∃ y, castM R M *ᵥ y = castM R N *ᵥ x := by
  obtain ⟨hu,hz,he⟩ := replacingMarkerSets_aux_inv M N h m
  refine ⟨hu.submatrix id Sum.inr,fun R _ x ↦ Iff.trans ?_ (he R x)⟩
  have z : (replacingMarkerSets_aux_scan (M,N) m).1 = 0 :=
    Matrix.ext fun i j ↦ hz i j j.isLt
  rw [z,show castM R (0 : Mat ℤ p m) = 0 by ext; simp [castM]]
  exact ⟨fun h ↦ ⟨0,by rw [zero_mulVec]; exact h.symm⟩,
    by rintro ⟨y,hy⟩; rw [zero_mulVec] at hy; exact hy.symm⟩

private def replacingMarkerSets_aux_mat (M : Mat ℤ p m) :=
  Value.vec p fun i ↦ .vec m fun j ↦ tuEntry (M i j)

private def replacingMarkerSets_aux_state (A : replacingMarkerSets_aux_pair p m r) :=
  Value.pair (replacingMarkerSets_aux_mat A.1) (replacingMarkerSets_aux_mat A.2)

end

section
variable {Ω : Type*} {E : Env Ω} {p m r : Ω → ℕ}
  {M : ∀ u, Mat ℤ (p u) (m u)} {N : ∀ u, Mat ℤ (p u) (r u)}
  {x y : Ω → ℤ}

private theorem replacingMarkerSets_aux_times
    (a : Seed.SP E (fun u ↦ tuEntry (x u))) (b : Seed.SP E (fun u ↦ tuEntry (y u))) :
    Seed.SP E (fun u ↦ tuEntry (x u * y u)) :=
  (((a.fst.conj b.snd).disj (a.snd.conj b.fst)).iff
    (B := fun u ↦ x u * y u < 0) fun _ ↦ by rw [mul_neg_iff]; tauto).both
    (((a.snd.conj b.snd).disj (a.fst.conj b.fst)).iff fun _ ↦ mul_pos_iff.symm)

private theorem replacingMarkerSets_aux_minus
    (a : Seed.SP E (fun u ↦ tuEntry (x u))) (b : Seed.SP E (fun u ↦ tuEntry (y u)))
    (hx : ∀ u, |x u| ≤ 1) (hy : ∀ u, |y u| ≤ 1) :
    Seed.SP E (fun u ↦ tuEntry (x u - y u)) := by
  refine Seed.Run.both (((a.fst.conj b.fst.neg).disj (a.snd.neg.conj b.snd)).iff ?_)
    (((b.fst.conj a.fst.neg).disj (b.snd.neg.conj a.snd)).iff ?_) <;>
    intro u <;> have := abs_le.mp (hx u) <;> have := abs_le.mp (hy u) <;> omega

private theorem replacingMarkerSets_aux_zero (E : Env Ω) :
    Seed.SP E (fun _ ↦ tuEntry 0) := (Seed.Run.no E).both (Seed.Run.no E)

private theorem replacingMarkerSets_aux_eq {P : Ω → Prop} [DecidablePred P]
    (h : Seed.SP E (fun u ↦ .bit (decide (P u)))) :
    Seed.SP E (fun u ↦ tuEntry (if P u then 1 else 0)) := by
  exact ((Seed.Run.no E).both h).congr fun u ↦ by by_cases hu : P u <;> simp [hu,tuEntry]

private theorem replacingMarkerSets_aux_nz (a : Seed.SP E (fun u ↦ tuEntry (x u))) :
    Seed.SP E (fun u ↦ .bit (decide (x u ≠ 0))) :=
  (a.fst.disj a.snd).iff fun _ ↦ by omega

private theorem replacingMarkerSets_aux_reduce
    (a : Seed.SP E (fun u ↦ replacingMarkerSets_aux_mat (M u)))
    (b : Seed.SP E (fun u ↦ replacingMarkerSets_aux_mat (N u)))
    (hr : Seed.SP E (fun u ↦ .idx (r u)))
    (hm : ∀ u, TotallyUnimodular (M u)) (hn : ∀ u, TotallyUnimodular (N u))
    {i : ∀ u, Fin (p u)} {j : ∀ u, Fin (m u)}
    (hi : Seed.SP E (fun u ↦ .idx (i u).val)) (hj : Seed.SP E (fun u ↦ .idx (j u).val)) :
    Seed.SP E (fun u ↦ replacingMarkerSets_aux_mat
      (reduce (i u) (fun t ↦ M u t (j u) * M u (i u) (j u)) (N u))) := by
  have z := (a.get hi).get hj
  have row := b.get hi
  refine b.len.vec fun _ l ht ↦ (hr.pull l).vec fun _ f hk ↦ ?_
  have w := replacingMarkerSets_aux_times (((a.pull l).get ht).get (hj.pull l)) (z.pull l)
  refine replacingMarkerSets_aux_minus ((((b.pull l).get ht).pull f).get hk)
    (replacingMarkerSets_aux_times (w.pull f) ((row.pull (f.trans l)).get hk))
    (fun u ↦ (sign_iff_abs_le _).mp ((hn _).apply _ _)) ?_
  intro u
  simp only [abs_mul]
  have bound {a b : ℤ} (ha : a ≤ 1) (hb : b ≤ 1) (hb₀ : 0 ≤ b) : a * b ≤ 1 :=
    (mul_le_of_le_one_left hb₀ ha).trans hb
  exact bound (bound ((sign_iff_abs_le _).mp ((hm _).apply _ _))
      ((sign_iff_abs_le _).mp ((hm _).apply _ _)) (abs_nonneg _))
    ((sign_iff_abs_le _).mp ((hn _).apply _ _)) (abs_nonneg _)

private theorem replacingMarkerSets_aux_pivot {j : ∀ u, Fin (m u)}
    (a : Seed.SP E (fun u ↦ replacingMarkerSets_aux_mat (M u)))
    (b : Seed.SP E (fun u ↦ replacingMarkerSets_aux_mat (N u)))
    (hm : Seed.SP E (fun u ↦ .idx (m u))) (hr : Seed.SP E (fun u ↦ .idx (r u)))
    (hj : Seed.SP E (fun u ↦ .idx (j u).val))
    (hu : ∀ u, TotallyUnimodular ((M u).fromCols (N u))) :
    Seed.SP E (fun u ↦ replacingMarkerSets_aux_state
      (replacingMarkerSets_aux_step (M u,N u) (j u))) := by
  let R := fun u i ↦ M u i (j u) ≠ 0
  let C := fun u ↦ ∃ i, R u i
  have h : Seed.SP E (fun u ↦ .bit (decide (C u))) := a.len.any (R := R) fun _ l hi ↦
    replacingMarkerSets_aux_nz (((a.pull l).get hi).get (hj.pull l))
  apply h.branch
  · have l := Seed.liftOn E C
    have m' : ∀ u : {u // C u}, TotallyUnimodular (M u.val) :=
      fun u ↦ (hu u.val).submatrix id Sum.inl
    have n' : ∀ u : {u // C u}, TotallyUnimodular (N u.val) :=
      fun u ↦ (hu u.val).submatrix id Sum.inr
    have i := (a.len.pull l).selectIndex (R := fun u ↦ R u.1) (fun u ↦ u.2)
      fun _ f hi ↦ replacingMarkerSets_aux_nz (((a.pull (f.trans l)).get hi).get (hj.pull (f.trans l)))
    have v := replacingMarkerSets_aux_reduce (a.pull l) (a.pull l) (hm.pull l) m' m' i (hj.pull l)
    have w := replacingMarkerSets_aux_reduce (a.pull l) (b.pull l) (hr.pull l) m' n' i (hj.pull l)
    exact (v.both w).congr fun u ↦ by
      unfold replacingMarkerSets_aux_step
      rw [dite_eq_left u.2]; rfl
  exact ((a.both b).pull (Seed.liftOn E fun u ↦ ¬ C u)).congr fun u ↦ by
    unfold replacingMarkerSets_aux_step
    rw [dite_eq_right u.2]; rfl

private theorem replacingMarkerSets_aux_program
    (a : Seed.SP E (fun u ↦ replacingMarkerSets_aux_mat (M u)))
    (b : Seed.SP E (fun u ↦ replacingMarkerSets_aux_mat (N u)))
    (hm : Seed.SP E (fun u ↦ .idx (m u))) (hr : Seed.SP E (fun u ↦ .idx (r u)))
    (hu : ∀ u, TotallyUnimodular ((M u).fromCols (N u))) :
    Seed.SP E (fun u ↦ replacingMarkerSets_aux_mat (replacingMarkerSets_aux_elim (M u) (N u))) := by
  let s := fun u t ↦ replacingMarkerSets_aux_state (replacingMarkerSets_aux_scan (M u,N u) t)
  have st : Seed.Storage E m s (fun _ _ _ ↦ True) := by
    constructor
    · refine ((a.both b).words.pull Sigma.fst).mono fun i ↦ ?_
      simp [s,replacingMarkerSets_aux_state,replacingMarkerSets_aux_mat,tuEntry,Value.words]
    · refine (Small.const 0).mono fun i ↦ ?_
      simp [s,replacingMarkerSets_aux_state,replacingMarkerSets_aux_mat,tuEntry,Value.width]
  refine (hm.fold (s := s) (a.both b) st ?_).snd
  intro _ l hj hs
  have h := replacingMarkerSets_aux_pivot hs.fst hs.snd (hm.pull l) (hr.pull l) hj
    (fun i ↦ (replacingMarkerSets_aux_inv _ _ (hu i.1) i.2.val).1)
  exact h.congr fun i ↦ by
    unfold s
    rw [replacingMarkerSets_aux_scan,dite_eq_left i.2.isLt]

end

section
variable {v m : ℕ}

-- Only endpoint rows are needed. This avoids indexing by the numerical vertex count.
private def replacingMarkerSets_aux_vertex (G : Graph v m) (i : Fin (m+m)) :=
  Sum.elim G.tail G.head (finSumFinEquiv.symm i)

private def replacingMarkerSets_aux_inc (G : Graph v m) :=
  G.incidence.submatrix (replacingMarkerSets_aux_vertex G) id

private theorem replacingMarkerSets_aux_cover (G : Graph v m) (i : Fin v) :
    (∃ j, replacingMarkerSets_aux_vertex G j = i) ∨ G.incidence i = 0 := by
  by_cases h : ∃ j, replacingMarkerSets_aux_vertex G j = i
  · exact Or.inl h
  right
  ext j
  have ht : G.tail j ≠ i := fun e ↦ h ⟨finSumFinEquiv (.inl j),by
    rw [replacingMarkerSets_aux_vertex,Equiv.symm_apply_apply]; exact e⟩
  have hh : G.head j ≠ i := fun e ↦ h ⟨finSumFinEquiv (.inr j),by
    rw [replacingMarkerSets_aux_vertex,Equiv.symm_apply_apply]; exact e⟩
  simp [Digraph.incidence,ht,hh]

private theorem replacingMarkerSets_aux_dual (G : Graph v m) :
    TotallyUnimodular ((replacingMarkerSets_aux_inc G)ᵀ.fromCols (1 : Mat ℤ m m)) := by
  apply Traces.append ((incidence_tu G).submatrix _ _).transpose
  intro i
  exact ⟨i,by ext; simp [Pi.single_apply,Matrix.one_apply]⟩

private def replacingMarkerSets_aux_count : Display m → ℕ
  | .graphic .. => m + m
  | .cographic .. => m
  | .matrix p _ => p

private def replacingMarkerSets_aux_display (D : Display m) :
    Mat ℤ (replacingMarkerSets_aux_count D) m :=
  match D with
  | .graphic _ G => replacingMarkerSets_aux_inc G
  | .cographic _ G => replacingMarkerSets_aux_elim (replacingMarkerSets_aux_inc G)ᵀ (1 : Mat ℤ m m)
  | .matrix _ A => A

private theorem replacingMarkerSets_aux_kernel (D : Display m) (s : Fin k → Slot m)
    (h : StrictShape s D) :
    let A := replacingMarkerSets_aux_display D
    TotallyUnimodular A ∧ ∀ (R : Type) [CommRing R] (x : Fin m → R),
      castM R A *ᵥ x = 0 ↔ Kernel D x := by
  cases D with
  | matrix p A => exact ⟨h.1,fun _ _ _ ↦ Iff.rfl⟩
  | graphic v G =>
    refine ⟨(incidence_tu _).submatrix _ _,fun R _ x ↦ ⟨fun z ↦ ?_,fun z ↦ ?_⟩⟩
    · change castM R G.incidence *ᵥ x = 0
      funext i
      rcases replacingMarkerSets_aux_cover G i with ⟨j,rfl⟩|e
      · exact congrFun z j
      change (fun j ↦ (G.incidence i j : R)) ⬝ᵥ x = 0
      simp [e]
    · exact funext fun i ↦ congrFun (show castM R G.incidence *ᵥ x = 0 from z)
        (replacingMarkerSets_aux_vertex G i)
  | cographic v G =>
    obtain ⟨hu,hey⟩ := replacingMarkerSets_aux_correct _ _ (replacingMarkerSets_aux_dual G)
    refine ⟨hu,fun R _ x ↦ ?_⟩
    let B := castM R (replacingMarkerSets_aux_inc G)ᵀ
    let C := castM R G.incidenceᵀ
    have hr : LinearMap.range B.mulVecLin = LinearMap.range C.mulVecLin := by
      rw [range_mulVecLin,range_mulVecLin]
      apply le_antisymm
      · exact Submodule.span_mono (by rintro _ ⟨i,rfl⟩; exact ⟨replacingMarkerSets_aux_vertex G i,rfl⟩)
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      rcases replacingMarkerSets_aux_cover G i with ⟨j,rfl⟩|e
      · exact Submodule.subset_span ⟨j,rfl⟩
      have hi : C.col i = 0 := by ext; simp [C,castM,Matrix.col,e]
      rw [hi]; exact Submodule.zero_mem _
    refine (hey R x).trans ?_
    rw [cast_one]
    change x ∈ LinearMap.range B.mulVecLin ↔ _
    rw [hr]
    change (∃ φ, C *ᵥ φ = x) ↔ ∃ φ : Fin v → R, ∀ i, x i = φ (G.head i) - φ (G.tail i)
    apply exists_congr
    intro φ
    rw [eq_comm,funext_iff]
    simp [C,mulVec,dotProduct,castM,Digraph.incidence,sub_mul,ite_mul,Finset.sum_sub_distrib]
end

section
variable {Ω : Type*} {E : Env Ω} {m n v : Ω → ℕ}

private theorem replacingMarkerSets_aux_concat {x : ∀ u, Fin (m u + n u) → Value}
    (a : Seed.SP E (fun u ↦ .vec (m u) fun i ↦ x u (Fin.castAdd (n u) i)))
    (b : Seed.SP E (fun u ↦ .vec (n u) fun i ↦ x u (Fin.natAdd (m u) i))) :
    Seed.SP E (fun u ↦ .vec (m u + n u) (x u)) := by
  refine (a.len.add b.len).vec fun D l hi ↦ ?_
  let C := fun i : Steps (fun u ↦ m u + n u) ↦ i.2.val < m i.1
  apply (hi.lt (a.len.pull l)).branch
  · let j := fun i : {i // C i} ↦ (⟨i.1.2.val,i.2⟩ : Fin (m i.1.1))
    have f := Seed.liftOn D C
    exact ((a.pull (f.trans l)).get (i := j) (hi.pull f)).congr fun _ ↦ rfl
  · let j := fun i : {i // ¬ C i} ↦ (⟨i.1.2.val - m i.1.1,by
      have hlt : i.1.2.val < m i.1.1 + n i.1.1 := i.1.2.isLt; have : ¬ i.1.2.val < m i.1.1 := i.2; omega⟩ : Fin (n i.1.1))
    have f := Seed.liftOn D fun i ↦ ¬ C i
    exact ((b.pull (f.trans l)).get (i := j)
      ((hi.pull f).sub (a.len.pull (f.trans l)))).congr fun i ↦
        congrArg (x i.1.1) (Fin.ext <| Nat.add_sub_of_le (le_of_not_gt i.2))

private theorem replacingMarkerSets_aux_graph {G : ∀ u, Graph (v u) (m u)}
    (hg : Seed.SP E (fun u ↦ .signedGraph (G u))) :
    Seed.SP E (fun u ↦ replacingMarkerSets_aux_mat (replacingMarkerSets_aux_inc (G u))) := by
  have hv : Seed.SP E (fun u ↦ .slotIDs fun i ↦ (replacingMarkerSets_aux_vertex (G u) i).val) := by
    apply replacingMarkerSets_aux_concat
    · simpa only [Value.slotIDs,Value.rats,replacingMarkerSets_aux_vertex,
        finSumFinEquiv_symm_apply_castAdd,Sum.elim_inl] using hg.snd.fst
    · simpa only [Value.slotIDs,Value.rats,replacingMarkerSets_aux_vertex,
        finSumFinEquiv_symm_apply_natAdd,Sum.elim_inr] using hg.snd.snd
  refine hv.len.vec fun _ l hi ↦ (hg.snd.fst.len.pull l).vec fun _ f hj ↦ ?_
  have w := ((hv.pull l).get hi).pull f
  have row := hg.snd.pull (f.trans l)
  have a := replacingMarkerSets_aux_eq ((row.snd.get hj).eqQ w)
  have b := replacingMarkerSets_aux_eq ((row.fst.get hj).eqQ w)
  refine (replacingMarkerSets_aux_minus a b (fun _ ↦ by split <;> decide)
    (fun _ ↦ by split <;> decide)).congr fun i ↦ ?_
  simp [replacingMarkerSets_aux_inc,Digraph.incidence,Fin.ext_iff]

private def replacingMarkerSets_aux_tag {e : ℕ} : Display e → ℕ
  | .graphic .. => 0
  | .cographic .. => 1
  | .matrix .. => 2

private theorem replacingMarkerSets_aux_read {D : ∀ u, Display (m u)}
    (hd : Seed.SP E (fun u ↦ .signedDisplay (D u)))
    (hm : Seed.SP E (fun u ↦ .idx (m u))) :
    Seed.SP E (fun u ↦ replacingMarkerSets_aux_mat (replacingMarkerSets_aux_display (D u))) := by
  let tag := fun u ↦ replacingMarkerSets_aux_tag (D u)
  let payload : ∀ {e}, Display e → Value
    | _, .graphic _ G | _, .cographic _ G => .signedGraph G
    | _, .matrix _ A => .integerMatrix A
  have a : Seed.SP E (fun u ↦ .pair (.idx (tag u)) (payload (D u))) :=
    hd.congr fun u ↦ by unfold tag; cases D u <;> rfl
  let C := fun u ↦ tag u = 0
  apply (a.fst.eq (Seed.Run.zero E)).branch
  · have h (u : {u // C u}) : ∃ (v : ℕ) (G : Graph v (m u.1)), D u.1 = .graphic v G := by
      have hu : replacingMarkerSets_aux_tag (D u.1) = 0 := u.2
      revert hu
      cases D u.1 <;> simp [replacingMarkerSets_aux_tag]
    choose v G he using h
    exact (replacingMarkerSets_aux_graph (G := G)
      ((a.snd.pull (Seed.liftOn E C)).congr fun i ↦ by rw [he])).congr fun i ↦ by rw [he]; rfl
  let F := E.on fun u ↦ ¬ C u
  have l := Seed.liftOn E fun u ↦ ¬ C u
  let T := fun u : {u // ¬ C u} ↦ tag u.1 = 1
  apply ((a.fst.pull l).eq (Seed.Run.one F)).branch
  · have h (u : {u // T u}) : ∃ (v : ℕ) (G : Graph v (m u.1.1)), D u.1.1 = .cographic v G := by
      have hu : replacingMarkerSets_aux_tag (D u.1.1) = 1 := u.2
      revert hu
      cases D u.1.1 <;> simp [replacingMarkerSets_aux_tag]
    choose v G he using h
    have f := (Seed.liftOn F T).trans l
    have g := replacingMarkerSets_aux_graph (G := G)
      ((a.snd.pull f).congr fun i ↦ by rw [he])
    have hn := hm.pull f
    have ht : Seed.SP (F.on T) (fun u ↦ replacingMarkerSets_aux_mat
        (replacingMarkerSets_aux_inc (G u))ᵀ) :=
      hn.vec fun _ t hi ↦ (g.len.pull t).vec fun _ w hj ↦
        ((g.pull (w.trans t)).get hj).get (hi.pull w)
    have idm : Seed.SP (F.on T) (fun u ↦ replacingMarkerSets_aux_mat (1 : Mat ℤ (m u.1.1) (m u.1.1))) :=
      hn.vec fun _ t hi ↦ (hn.pull t).vec fun _ w hj ↦
        (replacingMarkerSets_aux_eq ((hi.pull w).eqFin hj)).congr fun _ ↦ by rw [Matrix.one_apply]
    exact (replacingMarkerSets_aux_program ht idm g.len hn
      (fun u ↦ replacingMarkerSets_aux_dual (G u))).congr fun i ↦ by rw [he]; rfl
  have h (u : {u // ¬ T u}) : ∃ (p : ℕ) (A : Mat ℤ p (m u.1.1)), D u.1.1 = .matrix p A := by
    have h₀ : replacingMarkerSets_aux_tag (D u.1.1) ≠ 0 := u.1.2
    have h₁ : replacingMarkerSets_aux_tag (D u.1.1) ≠ 1 := u.2
    revert h₀ h₁
    cases D u.1.1 <;> simp [replacingMarkerSets_aux_tag]
  choose p A he using h
  have f := (Seed.liftOn F fun u ↦ ¬ T u).trans l
  have a' : Seed.SP (F.on fun u ↦ ¬ T u) (fun u ↦ .integerMatrix (A u)) :=
    (a.snd.pull f).congr fun u ↦ by rw [he]
  refine (a'.len.vec (x := fun u i ↦ .vec (m u.1.1) fun j ↦ tuEntry (A u i j)) ?_).congr
    fun u ↦ by rw [he]; rfl
  intro _ t hi
  refine (hm.pull (t.trans f)).vec fun _ w hj ↦ ?_
  have z := (((a'.pull t).get hi).pull w).get hj
  have y := z.subQ z
  exact ((z.ltQ y).both (y.ltQ z)).congr fun _ ↦ by simp [tuEntry]
end

private def replacingMarkerSets_aux_flat (n k : ℕ) : Coordinates n k ≃ Fin (n + k*3) :=
  (Equiv.sumCongr (Equiv.refl _) finProdFinEquiv).trans finSumFinEquiv

section
variable (S : SignedTree n b k) (u : Fin b)

private def replacingMarkerSets_aux_row (a : Coordinates n k) : Fin (S.cols u) → ℤ :=
  match a with
  | .inl x => match S.pos u x with
    | none => 0
    | some i => Pi.single i 1
  | .inr (j,i) => slotRow (S.slot u j) i

private def replacingMarkerSets_aux_bottom : Mat ℤ (n + k*3) (S.cols u) :=
  fun i ↦ replacingMarkerSets_aux_row S u ((replacingMarkerSets_aux_flat n k).symm i)

private abbrev replacingMarkerSets_aux_p := replacingMarkerSets_aux_count (S.display u)

private def replacingMarkerSets_aux_stack {p m r : ℕ} (M : Mat ℤ p m) (N : Mat ℤ r m) :=
  (M.fromRows N).submatrix finSumFinEquiv.symm id

private def replacingMarkerSets_aux_left :=
  replacingMarkerSets_aux_stack (replacingMarkerSets_aux_display (S.display u))
    (replacingMarkerSets_aux_bottom S u)

private def replacingMarkerSets_aux_right (p r : ℕ) :=
  replacingMarkerSets_aux_stack (0 : Mat ℤ p r) (1 : Mat ℤ r r)

private def replacingMarkerSets_aux_full :=
  replacingMarkerSets_aux_elim (replacingMarkerSets_aux_left S u)
    (replacingMarkerSets_aux_right (replacingMarkerSets_aux_p S u) (n + k*3))

private def replacingMarkerSets_aux_result :=
  (replacingMarkerSets_aux_full S u).submatrix id
    (fun a : Cols S u ↦ replacingMarkerSets_aux_flat n k a.val)

private theorem replacingMarkerSets_aux_off (V : S.Valid) (a : Coordinates n k)
    (ha : a ∉ scope S {u}) : replacingMarkerSets_aux_row S u a = 0 := by
  rcases a with a|⟨j,i⟩
  · rw [position] at ha
    cases e : S.pos u a <;> simp_all only [replacingMarkerSets_aux_row,Option.isSome_some,not_true_eq_false]
  rw [Traces.marker] at ha
  simp [replacingMarkerSets_aux_row,V.off u j ha,slotRow]

private theorem replacingMarkerSets_aux_tu (V : S.Valid) :
    TotallyUnimodular ((replacingMarkerSets_aux_left S u).fromCols
      (replacingMarkerSets_aux_right (replacingMarkerSets_aux_p S u) (n + k*3))) := by
  let A := replacingMarkerSets_aux_display (S.display u)
  let M := A.fromRows (replacingMarkerSets_aux_bottom S u)
  let N := (0 : Mat ℤ (replacingMarkerSets_aux_p S u) (n + k*3)).fromRows (1 : Mat ℤ (n+k*3) (n+k*3))
  obtain ⟨hA,H⟩ := replacingMarkerSets_aux_kernel _ _ (V.shape u)
  have hm : TotallyUnimodular M := by
    apply (by_signs M).mpr
    intro s
    have eq (x) : A *ᵥ x = 0 ↔ Kernel (S.display u) x := by simpa [A] using H ℤ x
    obtain ⟨w,hw,bw,t⟩ := coherent S u V A hA eq .univ s
    refine ⟨w,hw,?_⟩
    rintro (i|i)
    · exact bw i
    let a := (replacingMarkerSets_aux_flat n k).symm i
    change |replacingMarkerSets_aux_row S u a ⬝ᵥ w| ≤ 1
    by_cases h : a ∈ scope S {u}
    · exact rows_bound S u s w hw (fun j ↦ t j (by simp)) ⟨a,h⟩
    rw [replacingMarkerSets_aux_off S u V _ h,zero_dotProduct]
    simp
  have hmn : TotallyUnimodular (M.fromCols N) := by
    apply Traces.append hm
    intro j
    refine ⟨.inr j,?_⟩
    ext (i|i)
    · change (0 : ℤ) = _
      simp
    · change (1 : Mat ℤ (n+k*3) (n+k*3)) i j = _
      simp [Pi.single_apply,Matrix.one_apply]
  convert hmn.submatrix finSumFinEquiv.symm id using 1
  ext i (j|j) <;> rfl

private theorem replacingMarkerSets_aux_spec (V : S.Valid) :
    let A := replacingMarkerSets_aux_result S u
    TotallyUnimodular A ∧ ∀ (R : Type) [CommRing R] (x : Coordinates n k → R),
      castM R A *ᵥ (fun i ↦ x i.val) = 0 ↔ Joint S {u} x := by
  obtain ⟨hB,h⟩ := replacingMarkerSets_aux_correct _ _ (replacingMarkerSets_aux_tu S u V)
  refine ⟨hB.submatrix _ _,fun R _ x ↦ ?_⟩
  let f := replacingMarkerSets_aux_flat n k
  let z := fun i ↦ if f.symm i ∈ scope S {u} then x (f.symm i) else 0
  have prod : castM R (replacingMarkerSets_aux_result S u) *ᵥ (fun i ↦ x i.val) =
      castM R (replacingMarkerSets_aux_full S u) *ᵥ z := by
    ext i
    simp only [mulVec,dotProduct,replacingMarkerSets_aux_result,castM,submatrix_apply,
      Matrix.map_apply,id_eq]
    rw [← Equiv.sum_comp f]
    rw [← Finset.sum_subtype (Finset.univ.filter fun a ↦ a ∈ scope S {u})
      (p := fun a ↦ a ∈ scope S {u}) (by simp)
      (fun a ↦ (Int.castRingHom R) (replacingMarkerSets_aux_full S u i
        (replacingMarkerSets_aux_flat n k a)) * x a)]
    simp [z,Finset.sum_filter,mul_ite,f]
  rw [prod,replacingMarkerSets_aux_full,h,projects]
  apply exists_congr
  intro y
  let D := replacingMarkerSets_aux_display (S.display u)
  have H := (replacingMarkerSets_aux_kernel _ _ (V.shape u)).2 R y
  change castM R D *ᵥ y = 0 ↔ _ at H
  rw [← H]
  have split : ∀ {l t : ℕ} (P : Mat ℤ l t) (Q : Mat ℤ (n+k*3) t) (w : Fin t → R)
      (i : Fin l ⊕ Fin (n+k*3)),
      (castM R (replacingMarkerSets_aux_stack P Q) *ᵥ w) (finSumFinEquiv i) =
      Sum.elim (castM R P *ᵥ w) (castM R Q *ᵥ w) i := by
    intro l t P Q w i
    simp only [mulVec,castM,replacingMarkerSets_aux_stack,Matrix.map_apply,
      submatrix_apply,Equiv.symm_apply_apply,id_eq]
    cases i <;> rfl
  unfold replacingMarkerSets_aux_left replacingMarkerSets_aux_right
  rw [funext_iff,← finSumFinEquiv.forall_congr_right]
  simp only [split,Sum.forall,Sum.elim_inl,Sum.elim_inr,cast_one,
    show castM R (0 : Mat ℤ (replacingMarkerSets_aux_p S u) (n+k*3)) = 0 by ext; simp [castM],
    zero_mulVec]
  refine and_congr (funext_iff.symm) ?_
  constructor
  · intro hz
    ext a
    have hh := hz (f a.val)
    simp only [replacingMarkerSets_aux_bottom,show replacingMarkerSets_aux_flat n k = f from rfl,
      z,Equiv.symm_apply_apply,a.property,ite_true,castM,mulVec,Matrix.map_apply] at hh
    exact hh
  intro hy i
  change (fun j ↦ (replacingMarkerSets_aux_row S u (f.symm i) j : R)) ⬝ᵥ y = z i
  unfold z
  split
  · next hi => exact congrFun hy ⟨_,hi⟩
  next hi => simp [replacingMarkerSets_aux_off S u V _ hi]

end

section
variable {Ω : Type*} {E : Env Ω} {m n b k : Ω → ℕ}

private theorem replacingMarkerSets_aux_unpack {j : ∀ u, Fin (k u * m u)}
    (hm : Seed.SP E (fun u ↦ .idx (m u))) (hk : Seed.SP E (fun u ↦ .idx (k u)))
    (hj : Seed.SP E (fun u ↦ .idx (j u).val)) :
    Seed.SP E (fun u ↦ .idx (finProdFinEquiv.symm (j u)).1.val) := by
  have v := hm.unpackVertex hk hj
  let R := fun u (i : Fin (k u)) ↦ finProdFinEquiv (i,(finProdFinEquiv.symm (j u)).2) = j u
  have eq (u) (i : Fin (k u)) : R u i ↔ i = (finProdFinEquiv.symm (j u)).1 := by
    unfold R
    rw [← Equiv.eq_symm_apply]
    exact ⟨fun h ↦ congrArg Prod.fst h,by rintro rfl; rfl⟩
  have hex : ∀ u, ∃ i, R u i := fun u ↦ ⟨_,(eq u _).mpr rfl⟩
  refine (hk.selectIndex (R := R) hex ?_).congr fun u ↦ ?_
  · intro _ l hi
    exact ((hm.pull l).packIndex hi (v.pull l)).eqFin (hj.pull l)
  rw [(eq u _).mp (Machine.pick_spec (hex u))]

private theorem replacingMarkerSets_aux_flatten {x : ∀ u, Coordinates (n u) (k u) → Value}
    (a : Seed.SP E (fun u ↦ coordinateArray (x u))) :
    Seed.SP E (fun u ↦ .vec (n u + k u*3)
      fun i ↦ x u ((replacingMarkerSets_aux_flat _ _).symm i)) := by
  apply replacingMarkerSets_aux_concat
  · exact a.fst.congr fun u ↦ by
      simp [replacingMarkerSets_aux_flat,Equiv.sumCongr]
  · have c := Seed.Run.const E 3
    refine (a.snd.len.mul c).vec fun _ l hi ↦ ?_
    have j := replacingMarkerSets_aux_unpack (c.pull l) (a.snd.len.pull l) hi
    have i := (c.pull l).unpackVertex (a.snd.len.pull l) hi
    exact (((a.snd.pull l).get j).get i).congr fun _ ↦ by
      simp [replacingMarkerSets_aux_flat,Equiv.sumCongr]

private theorem replacingMarkerSets_aux_unflatten {x : ∀ u, Coordinates (n u) (k u) → Value}
    (hn : Seed.SP E (fun u ↦ .idx (n u))) (hk : Seed.SP E (fun u ↦ .idx (k u)))
    (a : Seed.SP E (fun u ↦ .vec (n u + k u*3)
      fun i ↦ x u ((replacingMarkerSets_aux_flat _ _).symm i))) :
    Seed.SP E (fun u ↦ coordinateArray (x u)) := by
  refine Seed.Run.both (hn.vec ?_) (hk.vec ?_)
  · intro _ l hi
    exact ((a.pull l).get (i := fun i ↦ Fin.castAdd _ i.2) hi).congr fun _ ↦ by
      simp [replacingMarkerSets_aux_flat,Equiv.sumCongr]
  intro D l hj
  refine (Seed.Run.const D 3).vec fun F t hi ↦ ?_
  have f := t.trans l
  have idx := (hn.pull f).add ((Seed.Run.const F 3).packIndex (hj.pull t) hi)
  exact ((a.pull f).get (i := fun i ↦ Fin.natAdd _ (finProdFinEquiv (i.1.2,i.2))) idx).congr
    fun _ ↦ by simp [replacingMarkerSets_aux_flat,Equiv.sumCongr]

private theorem replacingMarkerSets_aux_slot {s : ∀ u, Slot (m u)}
    {i : Ω → Fin 3} {j : ∀ u, Fin (m u)}
    (hs : Seed.SP E (fun u ↦ .bagSlot (s u)))
    (hi : Seed.SP E (fun u ↦ .idx (i u).val))
    (hj : Seed.SP E (fun u ↦ .idx (j u).val)) :
    Seed.SP E (fun u ↦ tuEntry (slotRow (s u) (i u) (j u))) := by
  let pay : ∀ {e}, Slot e → Value
    | _, .empty => .bit false
    | _, .single t => .idx t.val
    | _, .triple f => .vec 3 fun t ↦ .idx (f t).val
  have a : Seed.SP E (fun u ↦ .pair (.idx (arity (s u))) (pay (s u))) :=
    hs.congr fun u ↦ by cases s u <;> rfl
  let C := fun u ↦ arity (s u) = 0
  apply (a.fst.eq (.zero E)).branch
  · refine (replacingMarkerSets_aux_zero _).congr fun u ↦ ?_
    have hz : arity (s u.1) = 0 := u.2
    revert hz
    cases s u.1 <;> simp [arity,slotRow]
  let F := E.on fun u ↦ ¬ C u
  have l := Seed.liftOn E fun u ↦ ¬ C u
  let T := fun u : {u // ¬ C u} ↦ arity (s u.1) = 1
  apply ((a.fst.pull l).eq (.one F)).branch
  · have h (u : {u // T u}) : ∃ t, s u.1.1 = .single t := by
      have hu : arity (s u.1.1) = 1 := u.2
      revert hu
      cases s u.1.1 <;> simp [arity]
    choose t he using h
    have f := (Seed.liftOn F T).trans l
    have v : Seed.SP (F.on T) (fun u ↦ .idx (t u).val) :=
      (a.snd.pull f).congr fun u ↦ by rw [he]
    have same := (hj.pull f).eqFin v
    have neg := ((hi.pull f).eq (.one _)).conj same
    have pos := ((hi.pull f).eq (.zero _)).conj same
    refine (neg.both pos).congr fun u ↦ ?_
    rw [he]
    generalize i u.val.val = r
    fin_cases r <;> by_cases h : j u.val.val = t u <;> simp [slotRow,tuEntry,h]
  have h (u : {u // ¬ T u}) : ∃ t, s u.1.1 = .triple t := by
    have h₀ : arity (s u.1.1) ≠ 0 := u.1.2
    have h₁ : arity (s u.1.1) ≠ 1 := u.2
    revert h₀ h₁
    cases s u.1.1 <;> simp [arity]
  choose t he using h
  have f := (Seed.liftOn F fun u ↦ ¬ T u).trans l
  have v : Seed.SP (F.on fun u ↦ ¬ T u) (fun u ↦ .vec 3 fun i ↦ .idx (t u i).val) :=
    (a.snd.pull f).congr fun u ↦ by rw [he]
  have prev : Seed.SP E (fun u ↦ .idx (i u - 1).val) :=
    ((hi.eq (.zero E)).iteIdx (.const E 2) (hi.sub (.one E))).congr fun u ↦ by
      generalize i u = r
      fin_cases r <;> rfl
  have x := replacingMarkerSets_aux_eq ((hj.pull f).eq (v.get (hi.pull f)))
  have y := replacingMarkerSets_aux_eq ((hj.pull f).eq (v.get (prev.pull f)))
  exact (replacingMarkerSets_aux_minus x y (fun _ ↦ by split <;> decide)
    (fun _ ↦ by split <;> decide)).congr fun u ↦ by
      rw [he]; simp [slotRow,Pi.single_apply,Fin.ext_iff]

variable {S : ∀ u, SignedTree (n u) (b u) (k u)} {v : ∀ u, Fin (b u)}

private theorem replacingMarkerSets_aux_construct
    (hs : Seed.SP E (fun u ↦ (S u).encode))
    (hv : Seed.SP E (fun u ↦ .idx (v u).val)) (V : ∀ u, (S u).Valid) :
    Seed.SP E (fun u ↦ replacingMarkerSets_aux_mat (replacingMarkerSets_aux_full (S u) (v u))) := by
  have node := hs.snd.get hv
  have hm := node.snd.fst.len
  have pos := node.snd.snd.fst
  have slots := node.snd.snd.snd
  have top := replacingMarkerSets_aux_read node.fst hm
  have bot : Seed.SP E (fun u ↦ replacingMarkerSets_aux_mat
      (replacingMarkerSets_aux_bottom (S u) (v u))) := by
    apply replacingMarkerSets_aux_flatten
      (x := fun u a ↦ .vec ((S u).cols (v u)) fun j ↦ tuEntry
        (replacingMarkerSets_aux_row (S u) (v u) a j))
    refine Seed.Run.both (pos.len.vec ?_) (slots.len.vec ?_)
    · intro _ l hi
      have hp := (pos.pull l).get hi
      refine (hm.pull l).vec fun _ f hj ↦ ?_
      have t := (hp.pull f)
      refine (replacingMarkerSets_aux_eq (t.fst.holds.conj (hj.eq t.snd))).congr fun i ↦ ?_
      dsimp only [replacingMarkerSets_aux_row]
      cases (S i.1.1).pos (v i.1.1) i.1.2 <;> simp [Pi.single_apply,Fin.ext_iff]
    intro D l hi
    refine (Seed.Run.const D 3).vec fun _ f hj ↦ (hm.pull (f.trans l)).vec fun _ w hz ↦ ?_
    exact replacingMarkerSets_aux_slot (((slots.pull l).get hi).pull (w.trans f)) (hj.pull w) hz
  have left : Seed.SP E (fun u ↦ replacingMarkerSets_aux_mat (replacingMarkerSets_aux_left (S u) (v u))) := by
    apply replacingMarkerSets_aux_concat
    · simpa [replacingMarkerSets_aux_left,replacingMarkerSets_aux_stack,replacingMarkerSets_aux_mat] using top
    simpa [replacingMarkerSets_aux_left,replacingMarkerSets_aux_stack,replacingMarkerSets_aux_mat] using bot
  refine replacingMarkerSets_aux_program left ?_ hm bot.len (fun u ↦ replacingMarkerSets_aux_tu _ _ (V u))
  apply replacingMarkerSets_aux_concat
  · refine top.len.vec fun _ l _ ↦ (bot.len.pull l).vec fun F _ _ ↦ ?_
    exact (replacingMarkerSets_aux_zero F).congr fun _ ↦ by
      simp [replacingMarkerSets_aux_right,replacingMarkerSets_aux_stack]
  refine bot.len.vec fun _ l hi ↦ (bot.len.pull l).vec fun _ f hj ↦ ?_
  exact (replacingMarkerSets_aux_eq ((hi.pull f).eqFin hj)).congr fun _ ↦ by
    simp [replacingMarkerSets_aux_right,replacingMarkerSets_aux_stack,Matrix.one_apply]

end

section
variable {Ω : Type*} {E : Env Ω} {n b k : Ω → ℕ}
    {S : ∀ u, SignedTree (n u) (b u) (k u)} {v : ∀ u, Fin (b u)}

private theorem replacingMarkerSets_aux_scope (hs : Seed.SP E (fun u ↦ (S u).encode))
    (hv : Seed.SP E (fun u ↦ .idx (v u).val)) :
    Seed.SP E (fun u ↦ coordinateArray fun a ↦ .bit (decide (a ∈ scope (S u) {v u}))) := by
  have pos := (hs.snd.get hv).snd.snd.fst
  have ends := hs.fst.snd
  refine Seed.Run.both (pos.len.vec ?_) (ends.len.vec ?_)
  · intro _ l hi
    exact ((pos.pull l).get hi).fst.holds.iff fun _ ↦ (position ..).symm
  intro D l hj
  have e := (ends.pull l).get hj
  have h := (e.fst.eqFin (hv.pull l)).disj (e.snd.eqFin (hv.pull l))
  exact (Seed.Run.const D 3).vec fun _ t _ ↦ (h.pull t).iff fun _ ↦ (Traces.marker ..).symm

private theorem replacingMarkerSets_aux_output (hs : Seed.SP E (fun u ↦ (S u).encode))
    (hv : Seed.SP E (fun u ↦ .idx (v u).val)) (V : ∀ u, (S u).Valid) :
    Seed.SP E (fun u ↦ replacementOutput (replacingMarkerSets_aux_result (S u) (v u))) := by
  have m := replacingMarkerSets_aux_scope hs hv
  have mask := replacingMarkerSets_aux_flatten m
  have a := replacingMarkerSets_aux_construct hs hv V
  refine a.len.vec fun _ l hi ↦ replacingMarkerSets_aux_unflatten
    (m.fst.len.pull l) (m.snd.len.pull l) ?_
  have row := (a.pull l).get hi
  refine row.len.vec fun F f hj ↦ ?_
  have h := (mask.pull (f.trans l)).get hj
  refine (h.ite ((row.pull f).get hj) (replacingMarkerSets_aux_zero F)).congr fun i ↦ ?_
  simp only [replacingMarkerSets_aux_result,submatrix_apply,id_eq,Equiv.apply_symm_apply]
  split <;> rfl

private def replacingMarkerSets_aux_env (x : Ω → Value) : Env Ω :=
  ⟨fun _ ↦ silent,fun u ↦ (x u).words + (x u).width,x,fun u B ↦ (x u).width ≤ B,
    Small.base.mono fun _ ↦ Nat.le_add_right ..,Small.budget fun _ _ h ↦ h⟩

private theorem replacingMarkerSets_aux_run {src out : Ω → Value}
    (h : Seed.SP (replacingMarkerSets_aux_env src) out)
    {f : ∀ u, Fin (b u) → Value}
    (input : Seed.Integral.Fits (replacingMarkerSets_aux_env src).N
      (replacingMarkerSets_aux_env src).pre src →
      ∃ p, Seed.Integral.Runs (replacingMarkerSets_aux_env src).N
        (replacingMarkerSets_aux_env src).pre src p (fun u ↦ .vec (b u) (f u)))
    (pos : ∀ u, 0 < b u)
    (same : Seed.Integral.Fits (replacingMarkerSets_aux_env src).N
      (replacingMarkerSets_aux_env src).pre src →
      ∃ p, Seed.Integral.Runs (replacingMarkerSets_aux_env src).N
        (replacingMarkerSets_aux_env src).pre src p src) :
    ∃ (q : ICode) (d e : ℕ), ∀ u, let x := src u
      Runs q d e (x.words + x.width) x (fun y ↦ y = out u ∧ y.words ≤ (x.words + x.width + 2)^d) := by
  let F := replacingMarkerSets_aux_env src
  have fit : Seed.Integral.Fits F.N F.pre src := ⟨F.words,F.width⟩
  obtain ⟨_,a⟩ := input fit
  obtain ⟨_,w⟩ := same fit
  have pad := w.pair (a.pair w)
  have start := pad.comp (Seed.Integral.start pos pad.out)
  have unit := (start.comp start.out.first).pair w
  obtain ⟨_,r⟩ := Seed.Integral.discrete (fun _ ↦ rfl) h
  obtain ⟨t,ht,tw,e,hw⟩ := unit.comp r
  obtain ⟨d,hd⟩ := tw.bound
  refine ⟨_,d,e,fun u ↦ ⟨t u,out u,ht u,(Seed.Integral.noCalls (ht u)).1,?_,?_,rfl,?_⟩⟩
  · rw [one_mul]; exact hd u
  · rw [one_mul]; exact hw u _ le_rfl
  exact (Seed.Euclidean.integer_sized (ht u)).2.2.2.1.trans (hd u)
end

/-- Lemma 5.2 (Replacing the marker sets at one node). Construct the replacement TU
system in polynomial bit time from the signed tree and node. Its kernel is exactly the
trace image over both ℤ and ℝ, including integral lifts in the first case. -/
theorem replacingMarkerSets :
    ∃ (q : ICode) (d e : ℕ), ∀ {n b k : ℕ} (S : SignedTree n b k), S.Valid → ∀ u,
      let I := scope S {u}
      let input := Value.pair S.encode (.idx u.val)
      let size := input.words + input.width
      Runs q d e size input fun out ↦
        ∃ (p : ℕ) (A : Matrix (Fin p) I ℤ), p ≤ (size+2)^d ∧ out = replacementOutput A ∧
          TotallyUnimodular A ∧
          (∀ x, A *ᵥ (fun i ↦ x i.val) = 0 ↔ Joint S {u} x) ∧
          ∀ x, realMat A *ᵥ (fun i ↦ x i.val) = 0 ↔ Joint S {u} x := by
  let Ω := Σ (n b k : ℕ), {S : SignedTree n b k // S.Valid} × Fin b
  let S := fun i : Ω ↦ i.2.2.2.1.1
  let v := fun i : Ω ↦ i.2.2.2.2
  let src := fun i ↦ Value.pair (S i).encode (.idx (v i).val)
  let E := replacingMarkerSets_aux_env src
  have a : Seed.SP E src := Seed.Run.arg E
  have h := replacingMarkerSets_aux_output (S := S) (v := v) a.fst a.snd fun i ↦ i.2.2.2.1.2
  let nodes := fun (i : Ω) (u : Fin i.2.1) ↦ Value.pair (.signedDisplay ((S i).display u))
    (.pair (.vec ((S i).cols u) fun j ↦ .occurrence ((S i).name u j))
      (.pair (.vec i.1 fun a ↦ .occurrence ((S i).pos u a))
        (.vec i.2.2.1 fun j ↦ .bagSlot ((S i).slot u j))))
  obtain ⟨q,d,e,run⟩ := replacingMarkerSets_aux_run (src := src) (b := fun i ↦ i.2.1)
    (f := nodes) h
    (fun x ↦ by
      have y := x.first.comp x.first.out.second
      exact ⟨_,y⟩) (fun i ↦ (v i).pos)
    (fun x ↦ ⟨_,x.first.pair x.second⟩)
  refine ⟨q,d,e,?_⟩
  intro n b k T V u
  obtain ⟨t,y,ht,hc,hw,hb,rfl,hy⟩ := run ⟨n,b,k,⟨T,V⟩,u⟩
  obtain ⟨hu,H⟩ := replacingMarkerSets_aux_spec T u V
  refine ⟨t,_,ht,hc,hw,hb,_,replacingMarkerSets_aux_result T u,?_,rfl,hu,
    fun x ↦ by simpa using H ℤ x,H ℝ⟩
  apply le_trans _ hy
  rw [replacementOutput,Value.words]
  exact (Nat.le_add_left ..).trans (Nat.le_succ _)

namespace Traces

/-- The matrix constructed in Lemma 5.2 works over any commutative ring.
The projection program also uses this fact over the field of three elements. -/
theorem node (S : SignedTree n b k) (u : Fin b) (V : S.Valid) :
    ∃ (p : ℕ) (B : Matrix (Fin p) (Cols S u) ℤ), TotallyUnimodular B ∧
      ∀ (R : Type) [CommRing R] (x : Coordinates n k → R),
        castM R B *ᵥ (fun i ↦ x i.val) = 0 ↔ Joint S {u} x := by
  exact ⟨_,_,replacingMarkerSets_aux_spec S u V⟩

end Traces

end GroupOptimization.GroupConstrainedIP
