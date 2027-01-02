import GroupOptimization.DeltaModularIP.ApproximationThroughSignedGraphs.TerminalTest
import GroupOptimization.DeltaModularIP.SignedGraphsAndTransversals.GraphicHostReductionHelpers
import GroupOptimization.DeltaModularIP.SignedGraphsAndTransversals.TerminalDifferencesInConnectedBlocks
import GroupOptimization.DeltaModularIP.SignedGraphsAndTransversals.ThreeTerminalsAndTheMinorSetHelpers

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Matrix GroupSFM.Machine ResiduePatterns GainGraphs
open scoped Classical
open SignedCycles

namespace threeTerminalsAndTheMinorSet_aux_charts

open Finset hiding restrict
open graphicHostReduction_aux_construction

variable {n : ℕ} {S : TUBlocks n} {D : ∀ i, Description S i}

private theorem coupling {i : Fin S.t} {d : Description S i} (h : d.Valid) :
    overQ (S.coupling i) = overQ (differences d.B.a) * overQ d.B.A := by
  rw [h.1.2.2.2.2.1]
  ext v j
  simp [overQ,Matrix.mul_apply]

private theorem telescoping {i : Fin S.t} {d : Description S i} (h : d.Valid)
    (x : ↥(S.part i) → ℚ) :
    overQ (S.coupling i) *ᵥ x = d.B.contribution x := by
  rw [coupling h,← mulVec_mulVec]
  let z := overQ d.B.A *ᵥ x
  funext u
  change (∑ j : Fin d.B.r, (overQ (differences d.B.a) u j) * z j) =
    (∑ j, ((Fin.snoc z (0:ℚ) : Fin (d.B.r+1) → ℚ) - (Fin.cons 0 z : Fin (d.B.r+1) → ℚ)) j • (fun v ↦ (d.B.a j v : ℚ))) u
  simp only [Finset.sum_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,sub_mul,sum_sub_distrib]
  conv => rhs; lhs; rw [Fin.sum_univ_castSucc]
  conv => rhs; rhs; rw [Fin.sum_univ_succ]
  simp only [Fin.snoc_castSucc, Fin.snoc_last,Fin.cons_zero,Fin.cons_succ,
    zero_mul,add_zero,zero_add,← sum_sub_distrib]
  exact sum_congr rfl fun j _ ↦ by simp [overQ,differences]; ring

private theorem private_row (good : ∀ i, (D i).Valid) (i) (u : Fin (D i).B.p)
    (x : Fin n → ℚ) :
    (overQ (D i).B.T *ᵥ restrict S i x) u = (overQ S.M *ᵥ x) ((D i).index u) := by
  refine Fintype.sum_of_injective (Subtype.val : ↥(S.part i) → Fin n) Subtype.val_injective _ _ ?_ ?_
  · intro j hj
    have ne : j ∉ S.part i := fun h ↦ hj ⟨⟨j,h⟩,rfl⟩
    simp [overQ,(good i).2.1,ne]
  intro j
  simp [overQ,(good i).2.1,restrict]

theorem assemble (sys : System S) (indices :
    Function.Bijective (fun u : Σ i, Fin (D i).B.p ↦ (D u.1).index u.2))
    (good : ∀ i, (D i).Valid) : Charts S D := by
  refine ⟨indices,good,fun x ↦ ⟨?_,?_⟩⟩
  · rw [kernel_iff,sum_split S sys]
    simp_rw [fun i ↦ telescoping (good i)]
    refine and_congr ?_ Iff.rfl
    constructor
    · intro h i
      exact funext fun u ↦ (private_row good i u x).trans (congrFun h _)
    intro h
    change overQ S.M *ᵥ x = 0
    funext j
    obtain ⟨⟨i,u⟩,rfl⟩ := indices.surjective j
    exact (private_row good i u x).symm.trans (congrFun (h i) u)
  let idx := Equiv.ofBijective _ indices
  have formula (a : Fin S.m → ℚ) (φ : Fin S.v → ℚ) (i : Fin S.t) :
      restrict S i ((overQ (S.M.fromRows S.P))ᵀ *ᵥ Sum.elim a φ) =
      (overQ (D i).B.T)ᵀ *ᵥ (a ∘ (D i).index) +
      (overQ (D i).B.A)ᵀ *ᵥ ((overQ (differences (D i).B.a))ᵀ *ᵥ φ) := by
    rw [mulVec_mulVec,← transpose_mul,← coupling (good i)]
    funext j
    simp only [restrict,Pi.add_apply,mulVec,dotProduct,Fintype.sum_sum_type,transpose_apply,
      Sum.elim_inl,Sum.elim_inr]
    refine congrArg₂ (· + ·) ?_ rfl
    rw [← idx.sum_comp,Fintype.sum_sigma]
    rw [sum_eq_single i]
    · exact sum_congr rfl fun u _ ↦ by
        change overQ S.M ((D i).index u) j.val * _ = _
        simp [overQ,(good i).2.1,idx]
    · intro k _ hk
      refine sum_eq_zero fun u _ ↦ ?_
      have off := disjoint_left.mp (sys.1.2.1 (Ne.symm hk)) j.property
      change overQ S.M ((D k).index u) j.val * _ = _
      simp [overQ,(good k).2.1,off]
    simp
  change x ∈ row (S.M.fromRows S.P) ↔ _
  rw [row_exists]
  constructor
  · rintro ⟨v,rfl⟩
    let a := v ∘ Sum.inl
    let φ := v ∘ Sum.inr
    have eq : v = Sum.elim a φ := by ext (i|i) <;> rfl
    exact ⟨φ,fun i ↦ ⟨a ∘ (D i).index,by
      conv => lhs; rw [eq]
      exact formula a φ i⟩⟩
  rintro ⟨φ,h⟩
  choose r hr using h
  let a : Fin S.m → ℚ := fun u ↦ r (idx.symm u).1 (idx.symm u).2
  have read (i) : a ∘ (D i).index = r i := by
    funext j
    exact congrArg (fun t : Σ i, Fin (D i).B.p ↦ r t.1 t.2) (idx.symm_apply_apply ⟨i,j⟩)
  refine ⟨Sum.elim a φ,?_⟩
  funext j
  obtain ⟨i,hj⟩ := sys.2.1 j
  have e := formula a φ i
  rw [read] at e
  exact congrFun ((hr i).trans e.symm) ⟨j,hj⟩

open Approx

theorem columns {r v : ℕ} (a : Fin (r+1) → Fin v → ℤ) (hr : r ≤ 2)
    {i j : Fin (r+1)} (lt : i < j) :
    ∃ k, overQ (differences a) *ᵥ (overQ (Approx.J r)).col k =
      fun u ↦ ((a i u : ℚ) - a j u) := by
  let k : Fin (portCount r) :=
    ⟨if j.val = i.val+1 then i.val else 2,by unfold portCount; split_ifs <;> omega⟩
  refine ⟨k,?_⟩
  funext u
  interval_cases r <;> fin_cases i <;> fin_cases j <;> norm_num at lt
  all_goals simp [mulVec,dotProduct,overQ,Approx.J,k,differences,Fin.sum_univ_two]
  ring

private theorem test {E : Type} [Fintype E] {v : ℕ} (B : BlockChart v E)
    (tu : TU B.T) (unit : B.T.submatrix id B.basis = 1) (hr : B.r ≤ 2)
    (zero : B.A.submatrix id B.basis = 0)
    (indep : LinearIndependent ℚ (overQ (differences B.a)).col)
    (h : ∀ z, Circuit (kernel B.T) z → let y := differences B.a *ᵥ (B.A *ᵥ z)
      y = 0 ∨ ∃ i j, y = B.a i - B.a j) :
    TU (fromBlocks B.T 0 B.A (Approx.J B.r)) := by
  have H (i j) : overQ B.A i (B.basis j) = 0 := by
    have hz : B.A i (B.basis j) = 0 := congrArg (fun M ↦ M i j) zero
    simp [overQ,hz]
  have aug := (terminalTest B.T B.basis (overQ B.A) ⟨tu,unit⟩ hr H).mpr
  have ok : (fromBlocks (overQ B.T) 0 (overQ B.A) (overQ (Approx.J B.r))).IsTotallyUnimodular := by
    apply aug
    intro z hz
    let x := overQ B.A *ᵥ fun e ↦ (z e : ℚ)
    let Q := overQ (differences B.a)
    have eq : Q *ᵥ x = fun u ↦ ((differences B.a *ᵥ (B.A *ᵥ z)) u : ℚ) := by
      ext
      simp [Q,x,overQ,mulVec,dotProduct]
    have inj := Matrix.mulVec_injective_iff.mpr indep
    rcases h z hz with he|⟨i,j,he⟩
    · exact Or.inl (inj (eq.trans (by ext; simp [he])))
    rw [he] at eq
    rcases lt_trichotomy i j with lt|rfl|lt
    · obtain ⟨k,hk⟩ := columns B.a hr lt
      exact Or.inr ⟨k,Or.inl (inj (eq.trans (by rw [hk]; simp)))⟩
    · exact Or.inl (inj (eq.trans (by ext; simp)))
    obtain ⟨k,hk⟩ := columns B.a hr lt
    exact Or.inr ⟨k,Or.inr (inj (eq.trans (by rw [mulVec_neg,hk]; ext; simp)))⟩
  have cast : overQ (fromBlocks B.T 0 B.A (Approx.J B.r)) =
      fromBlocks (overQ B.T) 0 (overQ B.A) (overQ (Approx.J B.r)) := by
    ext (i|i) (j|j) <;> simp [overQ]
  rw [← cast] at ok
  intro k f g hf hg
  obtain ⟨s,hs⟩ := ok k f g hf hg
  refine ⟨s,Int.cast_injective (α := ℚ) ?_⟩
  rw [Int.cast_det]
  exact Eq.trans (b := (s.cast : ℚ)) (by cases s <;> simp) hs

section

variable {E I : Type} [Fintype I] {k : ℕ}

def packed (U : Matrix I (E ⊕ Fin k) ℤ) (e : Fin (Fintype.card I) ≃ I) :
    PairBasis E k := ⟨_,U.submatrix e id⟩

private lemma packed_valid (U : Matrix I (E ⊕ Fin k) ℤ) (e : Fin (Fintype.card I) ≃ I)
    (tu : TU U) (li : LinearIndependent ℚ (overQ U).row)
    (p : (E → ℚ) → (Fin k → ℚ) → Prop)
    (hp : ∀ x t, Sum.elim x t ∈ row U ↔ p x t) :
    (packed U e).Describes p := by
  refine ⟨tu.submatrix _ _,li.comp e e.injective,fun x t ↦ ?_⟩
  have eq : row (packed U e).matrix = row U := by
    change Submodule.span ℚ (Set.range ((overQ U).row ∘ e)) = _
    rw [Set.range_comp,e.surjective.range_eq,Set.image_univ]
    rfl
  rw [eq,hp]

end

section

variable {E : Type} {v : ℕ} (B : BlockChart v E)

def cyclic (r : ℕ) : Matrix (Fin r) (Fin (portCount r)) ℤ :=
  Matrix.of fun i t ↦ if t.val < r then (if t.val = i.val then 1 else 0) else -1

def rows : Matrix (Fin B.p ⊕ Fin B.r) (E ⊕ Fin (portCount B.r)) ℤ :=
  fromBlocks B.T 0 B.A (cyclic B.r)

private lemma rows_tu (hr : B.r ≤ 2) (h : TU (fromBlocks B.T 0 B.A (Approx.J B.r))) :
    TU (rows B) := by
  let signs : E ⊕ Fin (portCount B.r) → ℤˣ :=
    Sum.elim (fun _ ↦ 1) (fun i ↦ if i.val < B.r then 1 else -1)
  have g := Polyhedra.tu_signs h (fun _ ↦ 1) signs
  have eq : rows B = Matrix.of (fun i j ↦ ((1 : ℤˣ) : ℤ) *
      fromBlocks B.T 0 B.A (Approx.J B.r) i j * (signs j : ℤ)) := by
    ext (i | i) (j | j) <;> simp [rows,signs,cyclic,Approx.J]
    have w := j.isLt
    unfold portCount at w
    by_cases h : j.val < B.r
    · have ne : j.val ≠ 2 := by omega
      simp [h,ne]
    have he : j.val = 2 := by split at w <;> omega
    simp [he,show ¬ 2 < B.r by omega]
  rw [eq]
  exact g

private lemma rows_li (li : LinearIndependent ℚ (overQ (B.T.fromRows B.A)).row) :
    LinearIndependent ℚ (overQ (rows B)).row := by
  apply LinearIndependent.of_comp (read ℚ Sum.inl)
  convert li using 1
  funext i j
  cases i <;> rfl

private lemma cyclic_value (θ : Fin B.r → ℚ) :
    (overQ (cyclic B.r))ᵀ *ᵥ θ = B.rowTrace θ := by
  ext j
  change ∑ i, (overQ (cyclic B.r)) i j * θ i = _
  by_cases h : j.val < B.r
  · rw [sum_eq_single (⟨j.val,h⟩ : Fin B.r)]
    · simp [overQ,cyclic,BlockChart.rowTrace,h]
    · intro i _ ne
      have diff : j.val ≠ i.val := fun t ↦ ne (Fin.ext t.symm)
      simp [overQ,cyclic,h,diff]
    simp
  simp [overQ,cyclic,BlockChart.rowTrace,h]

private theorem rows_ok (x : E → ℚ) (t : Fin (portCount B.r) → ℚ) :
    Sum.elim x t ∈ row (rows B) ↔ ∃ θ, B.RowAt x θ ∧ t = B.rowTrace θ := by
  have eq (u : Fin B.p ⊕ Fin B.r → ℚ) :
      (overQ (rows B))ᵀ *ᵥ u =
        Sum.elim ((overQ B.T)ᵀ *ᵥ (u ∘ Sum.inl) + (overQ B.A)ᵀ *ᵥ (u ∘ Sum.inr))
          (B.rowTrace (u ∘ Sum.inr)) := by
    rw [← cyclic_value]
    funext j
    cases j with
    | inl j =>
      change _ = ((overQ B.T)ᵀ *ᵥ (u ∘ Sum.inl) + (overQ B.A)ᵀ *ᵥ (u ∘ Sum.inr)) j
      simp [rows,mulVec,dotProduct,Fintype.sum_sum_type,overQ]
    | inr j =>
      change _ = ((overQ (cyclic B.r))ᵀ *ᵥ (u ∘ Sum.inr)) j
      simp [rows,mulVec,dotProduct,Fintype.sum_sum_type,overQ]
  rw [row_exists]
  constructor
  · rintro ⟨u,h⟩
    rw [eq] at h
    exact ⟨u ∘ Sum.inr,⟨u ∘ Sum.inl,funext fun j ↦ congrFun h (.inl j)⟩,
      funext fun j ↦ congrFun h (.inr j)⟩
  rintro ⟨θ,⟨a,rfl⟩,rfl⟩
  exact ⟨Sum.elim a θ,(eq (Sum.elim a θ)).symm⟩

def rowBasis := packed (rows B)
    ((finSumFinEquiv : (Fin B.p ⊕ Fin B.r) ≃ Fin (B.p+B.r)).trans
      (finCongr (by simp))).symm

private lemma rowBasis_valid (hr : B.r ≤ 2) (h : TU (fromBlocks B.T 0 B.A (Approx.J B.r)))
    (li : LinearIndependent ℚ (overQ (B.T.fromRows B.A)).row) :
    (rowBasis B).Describes (fun x t ↦ ∃ θ, B.RowAt x θ ∧ t = B.rowTrace θ) :=
  packed_valid _ _ (rows_tu B hr h) (rows_li B li) _ (rows_ok B)

end

section

variable {E I H : Type}

def Δ {r : ℕ} (A : Matrix (Fin r) E ℤ) : Matrix (Fin (r+1)) E ℤ :=
  Matrix.of fun k j ↦
    (Fin.snoc (A.col j) (0 : ℤ) : Fin (r+1) → ℤ) k -
      (Fin.cons 0 (A.col j) : Fin (r+1) → ℤ) k

private lemma signed_rows {M : Matrix I E ℤ} (tu : TU M) (N : Matrix H E ℤ)
    (h : ∀ u, ∃ i, N u = M i ∨ N u = -M i) : TU N := by
  choose f hf using h
  let s (u : H) : ℤˣ := if N u = M (f u) then 1 else -1
  have hu : TU (Matrix.of fun i e ↦ (s i : ℤ) * M (f i) e * ((1 : ℤˣ) : ℤ)) :=
    Polyhedra.tu_signs (tu.submatrix f id) s (fun _ ↦ 1)
  convert hu using 1
  ext i j
  by_cases he : N i = M (f i)
  · simp only [Matrix.of_apply,s,ite_eq_left he]
    simp [he]
  simp only [Matrix.of_apply,s,ite_eq_right he]
  simp [(hf i).resolve_left he]

/-- When the middle trace row is used alone, expand on the interval column. -/
private lemma lone {T : Matrix I E ℤ} {A : Matrix (Fin 2) E ℤ}
    (tu : TU (fromBlocks T 0 A (Approx.J 2))) :
    TU (T.fromRows (Matrix.of fun (_ : Fin 1) e ↦ A 1 e - A 0 e)) := by
  let B : Matrix (Fin 1) E ℤ := Matrix.of fun _ e ↦ A 0 e
  let C : Matrix (I ⊕ Fin 1) (Fin 1) ℤ := fromRows 0 1
  let D := T.fromRows (Matrix.of fun (_ : Fin 1) e ↦ A 1 e)
  let f : Fin 1 ⊕ (I ⊕ Fin 1) → I ⊕ Fin 2 :=
    Sum.elim (fun _ ↦ .inr 0) (Sum.map id fun _ ↦ 1)
  let g : Fin 1 ⊕ E → E ⊕ Fin (portCount 2) :=
    Sum.elim (fun _ ↦ .inr ⟨2,by decide⟩) Sum.inl
  have eq1 (i j : Fin 1) : i = j := Subsingleton.elim _ _
  have sub : fromBlocks 1 B C D = (fromBlocks T 0 A (Approx.J 2)).submatrix f g := by
    ext (i|i|i) (j|j) <;> simp [B,C,D,f,g,Approx.J,Matrix.one_apply] <;> exact eq1 i j
  have hab : TU (fromBlocks 1 B C D) := by rw [sub]; exact tu.submatrix f g
  have ht := Polyhedra.tu_schur 1 B C D hab (by simp)
  rw [inv_one,Matrix.mul_one] at ht
  change TU (D - C * B) at ht
  convert ht using 1
  ext (i|i) j <;> simp [B,C,D]

private lemma original {r : ℕ} {T : Matrix I E ℤ} {A : Matrix (Fin r) E ℤ}
    (tu : TU (fromBlocks T 0 A (Approx.J r))) : TU (T.fromRows A) := by
  have he : T.fromRows A = (fromBlocks T 0 A (Approx.J r)).submatrix id Sum.inl := by
    ext (i|i) j <;> rfl
  rw [he]
  exact tu.submatrix _ _

private lemma double {T : Matrix I E ℤ} {A : Matrix (Fin 2) E ℤ}
    (tu : TU (fromBlocks T 0 A (Approx.J 2))) : TU (T.fromRows (Δ A)) := by
  have old := original tu
  have first : Δ A 0 = A 0 := by ext j; change A 0 j - 0 = _; simp
  have mid : Δ A 1 = A 1 - A 0 := by ext j; rfl
  have last : Δ A 2 = -A 1 := by ext j; change 0 - A 1 j = _; simp
  intro k f g hf hg
  let W := (T.fromRows (Δ A)).submatrix f id
  have readW (i) : W i = (T.fromRows (Δ A)) (f i) := rfl
  have ordinary (i : Fin k) (ne : f i ≠ .inr 1) :
      ∃ j, W i = (T.fromRows A) j ∨ W i = -(T.fromRows A) j := by
    rw [readW]
    cases he : f i with
    | inl j => exact ⟨.inl j,Or.inl rfl⟩
    | inr j =>
      fin_cases j
      · exact ⟨.inr 0,Or.inl first⟩
      · exact (ne he).elim
      · exact ⟨.inr 1,Or.inr last⟩
  by_cases loneRow : ∀ i, f i ≠ .inr 0 ∧ f i ≠ .inr 2
  · have sw : TU W := by
      apply signed_rows (lone tu)
      intro i
      rw [readW]
      cases he : f i with
      | inl j => exact ⟨.inl j,Or.inl rfl⟩
      | inr j =>
        fin_cases j
        · exact ((loneRow i).1 he).elim
        · exact ⟨.inr 0,Or.inl mid⟩
        · exact ((loneRow i).2 he).elim
    exact sw k id g Function.injective_id hg
  by_cases no : ∀ i, f i ≠ .inr 1
  · exact signed_rows old W (fun i ↦ ordinary i (no i)) k id g Function.injective_id hg
  obtain ⟨i,hi⟩ := not_forall.mp no
  replace hi := not_ne_iff.mp hi
  obtain ⟨j,hj⟩ := not_forall.mp loneRow
  have alt : f j = .inr 0 ∨ f j = .inr 2 := by by_contra! h; exact hj h
  have ne : i ≠ j := by rintro rfl; simp [hi] at alt
  have add : TU (W.updateRow i (W i + W j)) := by
    apply signed_rows old
    intro a
    by_cases eq : a = i
    · subst a
      rw [updateRow_self]
      have wi : W i = A 1 - A 0 := by rw [readW,hi]; exact mid
      rw [wi,readW]
      rcases alt with h|h
      · rw [h]
        exact ⟨.inr 1,Or.inl (show A 1 - A 0 + Δ A 0 = A 1 by rw [first,sub_add_cancel])⟩
      rw [h]
      exact ⟨.inr 0,Or.inr (show A 1 - A 0 + Δ A 2 = - A 0 by rw [last]; abel)⟩
    rw [updateRow_ne eq]
    exact ordinary a (fun e ↦ eq (hf (e.trans hi.symm)))
  have a := add k id g Function.injective_id hg
  have eq : (W.updateRow i (W i + W j)).submatrix id g =
      (W.submatrix id g).updateRow i (W.submatrix id g i + W.submatrix id g j) := by
    ext u v
    by_cases hu : u = i
    · subst u; rw [submatrix_apply,id_eq,updateRow_self,updateRow_self]; rfl
    rw [submatrix_apply,id_eq,updateRow_ne hu,updateRow_ne hu]; rfl
  rw [eq,det_updateRow_add_self _ ne] at a
  exact a

private lemma stack {r : ℕ} {T : Matrix I E ℤ} {A : Matrix (Fin r) E ℤ}
    (hr : r ≤ 2) (tu : TU (fromBlocks T 0 A (Approx.J r))) :
    TU (T.fromRows (Δ A)) := by
  have old := original tu
  interval_cases r
  · have hT := old.submatrix Sum.inl id
    change TU T at hT
    apply hT.fromRows_unitlike
    intro hn i
    refine ⟨hn.some,0,?_⟩
    fin_cases i
    ext j
    change (0 : ℤ) - 0 = _
    simp [Pi.single_apply]
  · apply signed_rows old
    rintro (i|i)
    · exact ⟨.inl i,Or.inl rfl⟩
    fin_cases i
    · refine ⟨.inr 0,Or.inl ?_⟩
      ext j
      change A 0 j - 0 = A 0 j
      simp
    refine ⟨.inr 0,Or.inr ?_⟩
    ext j
    change 0 - A 0 j = -A 0 j
    simp
  exact double tu

end

section

variable {E : Type} [Fintype E] {v : ℕ} (B : BlockChart v E)

open terminalDifferencesInConnectedBlocks_aux_basis

def free : Finset E := univ.filter fun j ↦ j ∉ Set.range B.basis

lemma not_basic (e : ↥(free B)) : e.val ∉ Set.range B.basis :=
  (mem_filter.mp e.property).2

private def kerRows : Matrix ↥(free B) (E ⊕ Fin (B.r+1)) ℤ :=
  Matrix.of fun j ↦ Sum.elim (fund B.T B.basis j.val) ((Δ B.A).col j.val)

private lemma ker_tu (hr : B.r ≤ 2) (h : TU (fromBlocks B.T 0 B.A (Approx.J B.r))) :
    TU (kerRows B) := by
  let X := ((B.T.fromRows (Δ B.A)).submatrix id (Subtype.val : ↥(free B) → E))
  let Y : Matrix ↥(free B) ↥(free B) ℤ := 1
  have extTU : TU (X.fromRows Y) := by
    apply ((stack hr h).submatrix id (Subtype.val : ↥(free B) → E)).fromRows_unitlike
    intro _ i
    refine ⟨i,1,?_⟩
    ext j
    simp [Y,Matrix.one_apply,Pi.single_apply,eq_comm]
  apply (transpose_isTotallyUnimodular_iff _).mp
  apply signed_rows extTU
  rintro (e|k)
  · by_cases he : e ∈ Set.range B.basis
    · obtain ⟨i,rfl⟩ := he
      refine ⟨.inl (.inl i),Or.inr ?_⟩
      exact funext fun j ↦ on_basis (T := B.T) (not_basic B j) i
    let i : ↥(free B) := ⟨e,mem_filter.mpr ⟨mem_univ e,he⟩⟩
    refine ⟨.inr i,Or.inl ?_⟩
    ext j
    change fund B.T B.basis j.val i.val = (1 : Matrix ↥(free B) ↥(free B) ℤ) i j
    simp [off (not_basic B i),Matrix.one_apply]
  exact ⟨.inl (.inr k),Or.inl rfl⟩

private lemma ker_li : LinearIndependent ℚ (overQ (kerRows B)).row := by
  apply LinearIndependent.of_comp (GroupOptimization.DeltaModularIP.read ℚ
    (fun j : ↥(free B) ↦ (Sum.inl j.val : E ⊕ Fin (B.r+1))))
  convert Pi.linearIndependent_single_one ↥(free B) ℚ using 1
  ext i j
  change ((fund B.T B.basis i.val j.val : ℤ) : ℚ) = _
  simp [off (not_basic B j),Pi.single_apply]

private def extend (u : ↥(free B) → ℚ) : E → ℚ :=
  ∑ i, u i • rat (fund B.T B.basis i.val)

private lemma extend_free (u : ↥(free B) → ℚ) (j : ↥(free B)) : extend B u j.val = u j := by
  simp [extend,Finset.sum_apply,rat,off (not_basic B j)]

private lemma extend_mem (unit : B.T.submatrix id B.basis = 1) (u) : extend B u ∈ kernel B.T :=
  (kernel B.T).sum_mem fun i _ ↦ (kernel B.T).smul_mem _ (inside unit i.val)

private lemma extend_eq (unit : B.T.submatrix id B.basis = 1) (x : E → ℚ) (h : x ∈ kernel B.T) :
    extend B (fun j ↦ x j.val) = x := by
  apply sub_eq_zero.mp
  refine zero_on_free unit ((kernel B.T).sub_mem (extend_mem B unit _) h) ?_
  intro j hj
  exact sub_eq_zero.mpr (extend_free B (fun i ↦ x i.val) ⟨j,mem_filter.mpr ⟨mem_univ j,hj⟩⟩)

private lemma trace_eq (zero : B.A.submatrix id B.basis = 0) (u : ↥(free B) → ℚ) :
    B.kernelTrace (extend B u) =
      overQ ((Δ B.A).submatrix id (Subtype.val : ↥(free B) → E)) *ᵥ u := by
  have actual (k : Fin B.r) : (overQ B.A *ᵥ extend B u) k =
      ∑ i : ↥(free B), (B.A k i.val : ℚ) * u i := by
    refine (Fintype.sum_of_injective (Subtype.val : ↥(free B) → E) Subtype.val_injective _ _ ?_ ?_).symm
    · intro j hj
      have hb : j ∈ Set.range B.basis := by
        by_contra h
        exact hj ⟨⟨j,mem_filter.mpr ⟨mem_univ _,h⟩⟩,rfl⟩
      obtain ⟨i,rfl⟩ := hb
      have h : B.A k (B.basis i) = 0 := congrArg (fun M ↦ M k i) zero
      simp [overQ,h]
    intro i
    simp [overQ,extend_free]
  ext k
  simp only [BlockChart.kernelTrace,Pi.sub_apply,overQ,Matrix.map_apply,Matrix.submatrix_apply,
    id_eq,Δ,Matrix.of_apply,Int.coe_castRingHom,Int.cast_sub,mulVec,dotProduct,sub_mul,sum_sub_distrib]
  congr 1
  · cases k using Fin.lastCases with
    | last => simp
    | cast j => simpa [mulVec,dotProduct,overQ] using actual j
  cases k using Fin.cases with
  | zero => simp
  | succ j => simpa [mulVec,dotProduct,overQ] using actual j

private lemma ker_ok (unit : B.T.submatrix id B.basis = 1) (zero : B.A.submatrix id B.basis = 0)
    (x : E → ℚ) (t : Fin (B.r+1) → ℚ) :
    Sum.elim x t ∈ row (kerRows B) ↔ x ∈ kernel B.T ∧ t = B.kernelTrace x := by
  have eq (u : ↥(free B) → ℚ) : (overQ (kerRows B))ᵀ *ᵥ u =
      Sum.elim (extend B u) (B.kernelTrace (extend B u)) := by
    rw [trace_eq B zero]
    ext (j|j)
    · simp [kerRows,extend,mulVec,dotProduct,rat,overQ,Finset.sum_apply,mul_comm]
    rfl
  rw [row_exists]
  constructor
  · rintro ⟨u,h⟩
    rw [eq] at h
    have hx : x = extend B u := funext fun j ↦ congrFun h (.inl j)
    rw [hx]
    exact ⟨extend_mem B unit _,funext fun j ↦ congrFun h (.inr j)⟩
  rintro ⟨hx,rfl⟩
  refine ⟨fun i ↦ x i.val,?_⟩
  rw [eq,extend_eq B unit x hx]

def kernelBasis [LinearOrder E] : PairBasis E (B.r+1) :=
  packed (kerRows B) ((free B).orderIsoOfFin (by simp)).toEquiv

private lemma kernelBasis_valid [LinearOrder E] (hr : B.r ≤ 2)
    (unit : B.T.submatrix id B.basis = 1) (zero : B.A.submatrix id B.basis = 0)
    (h : TU (fromBlocks B.T 0 B.A (Approx.J B.r))) :
    (kernelBasis B).Describes (fun x t ↦ x ∈ kernel B.T ∧ t = B.kernelTrace x) :=
  packed_valid _ _ (ker_tu B hr h) (ker_li B) _ (ker_ok B unit zero)

end
end threeTerminalsAndTheMinorSet_aux_charts

namespace threeTerminalsAndTheMinorSet_aux_local

open Finset hiding restrict
open terminalDifferencesInConnectedBlocks_aux_basis
open threeTerminalsAndTheMinorSet_aux_charts

variable {n v p : ℕ} {E : Type} [Fintype E]

def ε (L : TerminalList v) (j : Fin v) : ℤˣ := (L.sign j).getD 1

def node (L : TerminalList v) : Option (Fin v) → Fin v → ℤ
  | none => 0
  | some u => signedUnit u (ε L u)

private def point (L : TerminalList v) (i : Option (Fin v)) := rat (node L i)

private lemma independent (L : TerminalList v) : AffineIndependent ℚ (point L) := by
  apply (affineIndependent_iff_linearIndependent_vsub ℚ _ none).mpr
  let f : {i : Option (Fin v) // i ≠ none} → Fin v :=
    fun i ↦ i.val.get (Option.isSome_iff_ne_none.mpr i.property)
  have val (i) : some (f i) = i.val := Option.some_get _
  have inj : Function.Injective f := fun i j h ↦ Subtype.ext
    ((val i).symm.trans ((congrArg some h).trans (val j)))
  have li : LinearIndependent ℚ (fun j : Fin v ↦ Pi.single j ((ε L j : ℤ) : ℚ)) :=
    Pi.linearIndependent_single_of_ne_zero fun j ↦ Int.cast_ne_zero.mpr (ε L j).ne_zero
  convert li.comp f inj using 1
  funext i j
  change (point L i.val - point L none) j = (Pi.single (f i) ((ε L (f i) : ℤ) : ℚ) : Fin v → ℚ) j
  rw [← val i]
  simp [point,rat,node,signedUnit,Pi.single_apply]

private lemma listed {L : TerminalList v} (x) (hx : x ∈ L.entries) : ∃ i, x = node L i := by
  rcases hx with ⟨_,rfl⟩|⟨u,s,h,rfl⟩
  · exact ⟨none,rfl⟩
  exact ⟨some u,by simp [node,ε,h]⟩

private def Condition (T : Matrix (Fin p) E ℤ) (P : Matrix (Fin v) E ℤ)
    (L : TerminalList v) : Prop :=
  ∀ z, Circuit (kernel T) z → P *ᵥ z = 0 ∨ ∃ x ∈ L.entries, ∃ y ∈ L.entries, P *ᵥ z = x-y

private lemma images {T : Matrix (Fin p) E ℤ} {P : Matrix (Fin v) E ℤ} {L : TerminalList v}
    (h : Condition T P L) : Images T (overQ P) (point L) := by
  intro z hz
  have he : overQ P *ᵥ rat z = rat (P *ᵥ z) := by
    ext
    simp [mulVec,dotProduct,overQ,rat]
  rw [he]
  rcases h _ hz with e|⟨x,hx,y,hy,e⟩
  · left; ext; simp [rat,e]
  obtain ⟨i,rfl⟩ := listed x hx
  obtain ⟨j,rfl⟩ := listed y hy
  exact Or.inr ⟨i,j,by ext; simp [e,rat,point]⟩

def coeff (L : TerminalList v) (i : Option (Fin v)) :
    (Fin v → ℚ) →ₗ[ℚ] ℚ :=
  match i with
  | some j => ((ε L j : ℤ) : ℚ) • LinearMap.proj j
  | none => -∑ j, ((ε L j : ℤ) : ℚ) • (LinearMap.proj j : (Fin v → ℚ) →ₗ[ℚ] ℚ)

private lemma coeff_node (L : TerminalList v) (i j) :
    coeff L i (point L j) = (if i = j then 1 else 0) - (if i = none then 1 else 0) := by
  have sq (j) : ((ε L j : ℤ) : ℚ) * (ε L j : ℤ) = 1 := by
    rw [← Int.cast_mul,Int.units_coe_mul_self,Int.cast_one]
  cases i <;> cases j <;>
    simp [coeff,point,node,rat,signedUnit,LinearMap.sum_apply,mul_ite,sq]
  split
  · subst_vars; simp [sq]
  rfl

private lemma coeff_diff (L : TerminalList v) (i j k) :
    coeff L i (point L j - point L k) =
      (if i = j then 1 else 0) - (if i = k then 1 else 0) := by
  rw [map_sub,coeff_node,coeff_node]
  abel

def active (P : Matrix (Fin v) E ℤ) (L : TerminalList v) (i : Option (Fin v)) :=
  ∃ e, coeff L i ((overQ P).col e) ≠ 0

variable {T : Matrix (Fin p) E ℤ} {b : Fin p ↪ E} {P : Matrix (Fin v) E ℤ} {L : TerminalList v}

omit [Fintype E] in
private lemma clearQ (zero : P.submatrix id b = 0) : (overQ P).submatrix id b = 0 := by
  change overQ (P.submatrix id b) = _
  simp [zero,overQ]

private lemma hit (i : Option (Fin v)) (z : E → ℤ)
    (ne : coeff L i (overQ P *ᵥ rat z) ≠ 0) : active P L i := by
  by_contra hn
  unfold active at hn
  push Not at hn
  apply ne
  have he : overQ P *ᵥ rat z = ∑ e, rat z e • (overQ P).col e := by
    ext j
    simp [Finset.sum_apply,mulVec,dotProduct,mul_comm]
  rw [he]
  simp [map_sum,hn]

private lemma active_iff (unit : T.submatrix id b = 1) (zero : P.submatrix id b = 0)
    (h : Condition T P L) (i : Option (Fin v)) :
    active P L i ↔ point L i ∈ used T (overQ P) (Set.range (point L)) := by
  constructor
  · rintro ⟨e,he⟩
    obtain ⟨j,k,hj,hk,eq⟩ := terminalDifferencesInConnectedBlocks_aux_basis.columns
      unit (clearQ zero) (images h) e (fun ht ↦ he (by rw [ht,map_zero]))
    rw [eq,coeff_diff] at he
    by_cases hi : i = j
    · exact hi.symm ▸ hj
    by_cases hk' : i = k
    · exact hk'.symm ▸ hk
    simp [hi,hk'] at he
  rintro ⟨_,_,⟨j,rfl⟩,ne,occ⟩
  obtain ⟨z,_,hz⟩ := occ.elim id terminalDifferencesInConnectedBlocks_aux_basis.reverse
  apply hit i z
  have hij : i ≠ j := fun he ↦ ne (by rw [he])
  change overQ P *ᵥ rat z = _ at hz
  simp [hz,coeff_diff,hij]

lemma active_listed (unit : T.submatrix id b = 1) (zero : P.submatrix id b = 0)
    (h : Condition T P L) (i) (ha : active P L i) : node L i ∈ L.entries := by
  obtain ⟨_,_,⟨j,rfl⟩,ne,occ⟩ := (active_iff unit zero h i).mp ha
  obtain ⟨z,hz,he⟩ := occ.elim id terminalDifferencesInConnectedBlocks_aux_basis.reverse
  have hij : i ≠ j := fun e ↦ ne (by rw [e])
  have eq : rat (P *ᵥ z) = point L i - point L j := by
    refine Eq.trans (b := overQ P *ᵥ rat z) ?_ he
    ext; simp [overQ,rat,mulVec,dotProduct]
  rcases h z hz with h0 |⟨x,hx,y,hy,hxy⟩
  · exact (ne (sub_eq_zero.mp (eq.symm.trans (by ext; simp [rat,h0])))).elim
  obtain ⟨k,rfl⟩ := listed x hx
  obtain ⟨l,rfl⟩ := listed y hy
  have hd : point L k - point L l = point L i - point L j := by
    rw [← eq,hxy]; ext; simp [point,rat]
  have en := congrArg (coeff L i) hd
  rw [coeff_diff,coeff_diff] at en
  by_cases e : i = k
  · exact e.symm ▸ hx
  rw [ite_eq_right e,ite_eq_left rfl,ite_eq_right hij] at en
  split at en <;> norm_num at en

def trim (P : Matrix (Fin v) E ℤ) (L : TerminalList v) : TerminalList v where
  grounded := decide (active P L none)
  sign u := if active P L (some u) then some (ε L u) else none

omit [Fintype E] in
private lemma trim_iff (x) :
    x ∈ (trim P L).entries ↔ ∃ i, active P L i ∧ x = node L i := by
  constructor
  · rintro (⟨hg,rfl⟩|⟨j,s,he,rfl⟩)
    · exact ⟨none,of_decide_eq_true hg,rfl⟩
    simp only [trim] at he
    split at he
    · cases he; exact ⟨some j,by assumption,rfl⟩
    contradiction
  rintro ⟨_|j,h,rfl⟩
  · exact Or.inl ⟨decide_eq_true h,rfl⟩
  exact Or.inr ⟨j,ε L j,by simp [trim,h],rfl⟩

private lemma trim_condition (h : Condition T P L) : Condition T P (trim P L) := by
  intro z hz
  rcases h z hz with he|⟨x,hx,y,hy,he⟩
  · exact Or.inl he
  obtain ⟨i,rfl⟩ := listed x hx
  obtain ⟨j,rfl⟩ := listed y hy
  by_cases e : i = j
  · exact Or.inl (by rw [he,e,sub_self])
  have h' : overQ P *ᵥ rat z = point L i - point L j := by
    refine Eq.trans (b := rat (P *ᵥ z)) ?_ ?_
    · ext; simp [overQ,rat,mulVec,dotProduct]
    rw [he]; ext; simp [point,rat]
  exact Or.inr ⟨_,(trim_iff _).mpr ⟨i,hit i z (by simp [h',coeff_diff,e]),rfl⟩,
    _,(trim_iff _).mpr ⟨j,hit j z (by simp [h',coeff_diff,Ne.symm e]),rfl⟩,he⟩

def slots (P : Matrix (Fin v) E ℤ) (L : TerminalList v) :=
  univ.filter fun j : Fin (v+1) ↦ active P L (finSuccEquiv v j)

private lemma node_inj (L : TerminalList v) : Function.Injective (node L) :=
  fun _ _ h ↦ (independent L).injective (congrArg rat h)

private lemma count (unit : T.submatrix id b = 1) (zero : P.submatrix id b = 0)
    (h : Condition T P L) : (slots P L).card ≤ terminalCount L := by
  have legal (i) (ha : active P L i) :
      (match i with | none => L.grounded | some u => (L.sign u).isSome) = true := by
    rcases active_listed unit zero h _ ha with ⟨hg,he⟩|⟨j,s,hs,he⟩
    · have eq : i = none := node_inj L he
      subst i; exact hg
    have eq : i = some j := node_inj L (he.trans (by simp [node,ε,hs]))
    subst i; simp [hs]
  unfold terminalCount TerminalList.arity slots
  rw [card_filter,Fin.sum_univ_succ,add_comm,card_filter]
  apply Nat.add_le_add
  · refine sum_le_sum fun u _ ↦ ?_
    split
    · rename_i hu
      rw [finSuccEquiv_succ] at hu
      rw [ite_eq_left (show (L.sign u).isSome = true from legal _ hu)]
    omega
  split
  · rename_i hu
    rw [finSuccEquiv_zero] at hu
    rw [ite_eq_left (show L.grounded = true from legal _ hu)]
  omega

def r (P : Matrix (Fin v) E ℤ) (L : TerminalList v) := (slots P L).card - 1

def idx (P : Matrix (Fin v) E ℤ) (L : TerminalList v) :
    Fin (r P L+1) → Option (Fin v) :=
  if h : 0 < (slots P L).card then fun j ↦
    finSuccEquiv v ((slots P L).orderIsoOfFin (by unfold r; omega) j).val
  else fun _ ↦ none

omit [Fintype E] in
private lemma idx_ok (pos : 0 < (slots P L).card) :
    Function.Injective (idx P L) ∧ ∀ i, i ∈ Set.range (idx P L) ↔ active P L i := by
  let e := (slots P L).orderIsoOfFin (show (slots P L).card = r P L+1 by unfold r; omega)
  simp only [idx,dite_eq_left pos]
  refine ⟨(finSuccEquiv _).injective.comp (Subtype.val_injective.comp e.injective),fun i ↦ ?_⟩
  constructor
  · rintro ⟨j,rfl⟩
    exact (mem_filter.mp (e j).property).2
  intro hi
  have hm : (finSuccEquiv v).symm i ∈ slots P L := by simp [slots,hi]
  obtain ⟨j,hj⟩ := e.surjective ⟨_,hm⟩
  exact ⟨j,(congrArg (fun x : ↥(slots P L) ↦ finSuccEquiv v x.val) hj).trans
    ((finSuccEquiv v).apply_symm_apply i)⟩

private def terminals (P : Matrix (Fin v) E ℤ) (L : TerminalList v) :=
  node L ∘ idx P L

private lemma nonempty (hn : P ≠ 0) (L : TerminalList v) : 0 < (slots P L).card := by
  obtain ⟨u,e,ne⟩ : ∃ u e, P u e ≠ 0 := by
    by_contra! h
    exact hn (Matrix.ext fun i j ↦ h i j)
  apply card_pos.mpr
  refine ⟨u.succ,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
  rw [finSuccEquiv_succ]
  exact ⟨e,by simp [coeff,overQ,(ε L u).ne_zero,ne]⟩

private lemma occurrences (unit : T.submatrix id b = 1) (zero : P.submatrix id b = 0)
    (h : Condition T P L) (hn : P ≠ 0) :
    Set.range (rat ∘ terminals P L) = used T (overQ P) (Set.range (point L)) := by
  have range := (idx_ok (nonempty hn L)).2
  ext x
  constructor
  · rintro ⟨i,rfl⟩
    exact (active_iff unit zero h _).mp ((range _).mp ⟨i,rfl⟩)
  intro hx
  obtain ⟨i,rfl⟩ := hx.1
  obtain ⟨j,hj⟩ := (range _).mpr ((active_iff unit zero h i).mpr hx)
  exact ⟨j,congrArg (point L) hj⟩

private lemma rank_pos (hn : P ≠ 0) : 0 < (overQ P).rank := by
  by_contra! h
  have hz := Nat.eq_zero_of_le_zero h
  rw [rank_eq_finrank_span_cols,Submodule.finrank_eq_zero] at hz
  apply hn
  ext i j
  have z : (overQ P).col j ∈ (⊥ : RationalSpace (Fin v)) :=
    hz ▸ (Submodule.subset_span (Set.mem_range_self j) :
      (overQ P).col j ∈ Submodule.span ℚ (Set.range (overQ P).col))
  exact (Int.cast_eq_zero (α := ℚ)).mp (congrFun (show (overQ P).col j = 0 from z) i)

private lemma rank_eq (unit : T.submatrix id b = 1) (zero : P.submatrix id b = 0)
    (h : Condition T P L) (conn : ConnectedBlock T b) (hn : P ≠ 0) :
    r P L = (overQ P).rank := by
  obtain ⟨u,hu,_⟩ := terminalDifferencesInConnectedBlocks T b (overQ P) (point L) _
    unit (clearQ zero) (independent L) (images h) conn rfl (rank_pos hn)
  have eq := congrArg Set.ncard ((occurrences unit zero h hn).trans hu.symm)
  have inj : Function.Injective (rat ∘ terminals P L) :=
    (independent L).injective.comp (idx_ok (nonempty hn L)).1
  rw [Set.ncard_range_of_injective inj,Set.ncard_range_of_injective u.injective,
    Nat.card_fin,Nat.card_fin] at eq
  omega

omit [Fintype E] in
private lemma stack_independent {d : ℕ} (A : Matrix (Fin d) E ℤ)
    (unit : T.submatrix id b = 1) (zero : A.submatrix id b = 0)
    (li : LinearIndependent ℚ (overQ A).row) :
    LinearIndependent ℚ (overQ (T.fromRows A)).row := by
  apply Matrix.vecMul_injective_iff.mp
  intro x y h
  change x ᵥ* overQ (T.fromRows A) = y ᵥ* overQ (T.fromRows A) at h
  have eq (u : Fin p ⊕ Fin d → ℚ) (e) :
      (u ᵥ* overQ (T.fromRows A)) e =
        ∑ i, u (.inl i) * (T i e : ℚ) + ∑ j, u (.inr j) * (A j e : ℚ) := by
    simp [vecMul,dotProduct,overQ,Fintype.sum_sum_type]
  have pivot (u) (i) : (u ᵥ* overQ (T.fromRows A)) (b i) = u (.inl i) := by
    have a (j) : A j (b i) = 0 := congrArg (fun M ↦ M j i) zero
    simp [eq,a,basic unit,mul_ite]
  have l (i) : x (.inl i) = y (.inl i) := by
    rw [← pivot x,← pivot y,h]
  have r' : x ∘ Sum.inr = y ∘ Sum.inr := by
    apply Matrix.vecMul_injective_iff.mpr li
    funext e
    have he := congrFun h e
    simp only [eq,l,add_right_inj] at he
    exact he
  funext i
  cases i with
  | inl j => exact l j
  | inr j => exact congrFun r' j

def coord (L : TerminalList v) (i : Option (Fin v)) (x : Fin v → ℤ) : ℤ :=
  match i with
  | some j => (ε L j : ℤ) * x j
  | none => -∑ j, (ε L j : ℤ) * x j

lemma coord_cast (L : TerminalList v) (i : Option (Fin v)) (x : Fin v → ℤ) :
    (coord L i x : ℚ) = coeff L i (rat x) := by
  cases i <;> simp [coord,coeff,rat,LinearMap.sum_apply]

/-- Taking initial sums in the ordered list inverts its successive differences. -/
private def coordinates (P : Matrix (Fin v) E ℤ) (L : TerminalList v) :
    Matrix (Fin (r P L)) E ℤ :=
  Matrix.of fun i e ↦ ∑ j : Fin (r P L + 1),
    if j.val ≤ i.val then coord L (idx P L j) (P.col e) else 0

private lemma read_coords (hn : P ≠ 0)
    (A : Matrix (Fin (r P L)) E ℤ)
    (fac : overQ P = differences (rat ∘ terminals P L) * overQ A) :
    coordinates P L = A := by
  let Q := differences (rat ∘ terminals P L)
  have inj := (idx_ok (nonempty hn L)).1
  have eval (j) (k : Fin (r P L)) :
      coeff L (idx P L j) (Q.col k) =
      (if j = k.castSucc then 1 else 0) - (if j = k.succ then 1 else 0) := by
    change coeff L _ (point L (idx P L k.castSucc) - point L (idx P L k.succ)) = _
    simp only [coeff_diff,inj.eq_iff]
  ext i e
  apply Int.cast_injective (α := ℚ)
  have he : rat (P.col e) = ∑ k, (A k e : ℚ) • Q.col k := by
    ext u
    have h := congrArg (fun M ↦ M u e) fac
    simpa [Q,rat,overQ,Matrix.mul_apply,Finset.sum_apply,mul_comm] using h
  simp only [coordinates,Matrix.of_apply,Int.cast_sum,Int.cast_ite,Int.cast_zero,coord_cast,
    he,map_sum,map_smul,eval,smul_eq_mul,mul_sub,mul_ite,mul_zero,mul_one]
  rw [← sum_filter,sum_comm]
  rw [sum_eq_single i]
  · rw [sum_sub_distrib]
    simp
  · intro k _ hki
    rw [sum_sub_distrib]
    have iff : k ≤ i ↔ k < i := by omega
    simp [iff]
  simp

private def chart (T : Matrix (Fin p) E ℤ) (b : Fin p ↪ E) (P : Matrix (Fin v) E ℤ)
    (L : TerminalList v) : BlockChart v E :=
  ⟨p,T,b,r P L,terminals P L,coordinates P L⟩

omit [Fintype E] in
private lemma inactive (L : TerminalList v) (i) :
    ¬ active (0 : Matrix (Fin v) E ℤ) L i := by
  rintro ⟨e,he⟩
  have zero : (overQ (0 : Matrix (Fin v) E ℤ)).col e = 0 := by ext; simp [overQ]
  exact he (by rw [zero,map_zero])

private lemma factorization (unit : T.submatrix id b = 1) (zero : P.submatrix id b = 0)
    (h : Condition T P L) (conn : ConnectedBlock T b) :
    P = differences (terminals P L) * coordinates P L ∧
    LinearIndependent ℚ (overQ (coordinates P L)).row ∧
    (coordinates P L).submatrix id b = 0 ∧
    LinearIndependent ℚ (overQ (differences (terminals P L))).col := by
  by_cases hn : P = 0
  · subst P
    have emp : r (0 : Matrix (Fin v) E ℤ) L = 0 := by simp [r,slots,inactive]
    have : IsEmpty (Fin (r (0 : Matrix (Fin v) E ℤ) L)) := by rw [emp]; infer_instance
    refine ⟨?_,linearIndependent_empty_type,?_,linearIndependent_empty_type⟩
    · ext; simp [Matrix.mul_apply]
    ext i
    exact isEmptyElim i
  let u := rat ∘ terminals P L
  have rk := (rank_eq unit zero h conn hn).le
  have cols (e) (ne : (overQ P).col e ≠ 0) : ∃ i j, (overQ P).col e = u i - u j := by
    obtain ⟨i,j,hi,hj,eq⟩ := terminalDifferencesInConnectedBlocks_aux_basis.columns unit
      (clearQ zero) (images h) e ne
    rw [← occurrences unit zero h hn] at hi hj
    obtain ⟨k,hk⟩ := hi
    obtain ⟨l,hl⟩ := hj
    exact ⟨k,l,by rw [eq]; exact congrArg₂ (· - ·) hk.symm hl.symm⟩
  obtain ⟨A,fac⟩ := factor u cols
  obtain ⟨U,⟨fu,li,clr⟩,_⟩ := terminalDifferencesInConnectedBlocks_aux_basis.unique
    u (clearQ zero) A fac rk
  have diff : differences u = overQ (differences (terminals P L)) := by
    ext; simp [differences,u,rat,overQ]
  rw [read_coords hn U fu]
  refine ⟨?_,li,clr,?_⟩
  · ext i j
    apply Int.cast_injective (α := ℚ)
    rw [diff] at fu
    simpa [overQ,Matrix.mul_apply] using congrArg (fun M ↦ M i j) fu
  rw [← diff,linearIndependent_iff_card_le_finrank_span,Fintype.card_fin,Set.finrank,
    ← rank_eq_finrank_span_cols]
  exact rk.trans (by rw [fu]; exact Matrix.rank_mul_le_left _ _)

private lemma valid (unit : T.submatrix id b = 1) (zero : P.submatrix id b = 0)
    (h : Condition T P L) (conn : ConnectedBlock T b) (small : terminalCount L ≤ 3) :
    (chart T b P L).Valid (trim P L) P ∧
    LinearIndependent ℚ (overQ (differences (terminals P L))).col := by
  have hi := (count unit zero h).trans small
  obtain ⟨fac,li,clr,indep⟩ := factorization unit zero h conn
  refine ⟨⟨show r P L ≤ 2 by unfold r; omega,?_,unit,clr,fac,
    stack_independent _ unit clr li⟩,indep⟩
  · change if r P L = 0 then (trim P L).entries = ∅ ∧ terminals P L = 0
      else Function.Injective (terminals P L) ∧ Set.range (terminals P L) = (trim P L).entries
    by_cases hn : P = 0
    · subst P
      have empty : slots (0 : Matrix (Fin v) E ℤ) L = ∅ := by ext; simp [slots,inactive]
      rw [ite_eq_left (by simp [r,empty])]
      constructor
      · ext x; simp [trim_iff,inactive]
      ext j u
      simp [terminals,idx,empty,node]
    have pos := (rank_eq unit zero h conn hn).symm ▸ rank_pos hn
    rw [ite_eq_right pos.ne']
    obtain ⟨inj,mem⟩ := idx_ok (nonempty hn L)
    refine ⟨(node_inj L).comp inj,?_⟩
    ext x
    simp only [trim_iff,← mem,terminals,Set.range_comp,Set.mem_image]
    exact exists_congr fun i ↦ and_congr_right fun _ ↦ eq_comm

def block (B : BlockChart v E) : Approx.Block E := ⟨B.p,B.r,B.basis,B.T,B.A⟩

private lemma good (unit : T.submatrix id b = 1) (zero : P.submatrix id b = 0)
    (h : Condition T P L) (conn : ConnectedBlock T b) (small : terminalCount L ≤ 3)
    (tu : TU T) : (block (chart T b P L)).Good := by
  let B := chart T b P L
  obtain ⟨⟨hr,lst,one,clr,fac,li⟩,inj⟩ := valid unit zero h conn small
  have chartConn : (Approx.chartGraph T b).Connected := by
    have eq : Approx.chartGraph T b = SimpleGraph.fromRel (fun x y ↦ y ∉ Set.range b ∧
        ∃ i, b i = x ∧ T i y ≠ 0) := by
      unfold Approx.chartGraph
      congr 1
      funext x y
      apply propext
      constructor
      · rintro ⟨i,rfl,hy,ne⟩; exact ⟨hy,i,rfl,ne⟩
      rintro ⟨hy,i,rfl,ne⟩; exact ⟨i,rfl,hy,ne⟩
    rw [eq]
    exact conn
  refine ⟨⟨tu,unit⟩,chartConn,hr,fun i j ↦ congrArg (fun M ↦ M i j) clr,li,
    test B tu one hr clr inj ?_⟩
  intro z hz
  dsimp only
  rw [mulVec_mulVec,← show P = differences B.a * B.A from fac]
  rcases trim_condition h z hz with he|⟨x,hx,y,hy,he⟩
  · exact Or.inl he
  split at lst
  · rw [lst.1] at hx
    contradiction
  rw [← lst.2] at hx hy
  obtain ⟨i,rfl⟩ := hx
  obtain ⟨j,rfl⟩ := hy
  exact Or.inr ⟨i,j,he⟩

open graphicHostReduction_aux_construction

variable {t : ℕ}

structure Prepared (n v : ℕ) where
  W : Piece n v
  basis : Fin W.r ↪ ↥W.F
  ok : W.Valid
  unit : (W.M.submatrix id (Subtype.val : ↥W.F → Fin n)).submatrix id basis = 1
  zero : (W.P.submatrix id (Subtype.val : ↥W.F → Fin n)).submatrix id basis = 0
  conn : ConnectedBlock (W.M.submatrix id (Subtype.val : ↥W.F → Fin n)) basis

namespace Prepared

variable (U : Prepared n v)

def localT := U.W.M.submatrix id (Subtype.val : ↥U.W.F → Fin n)

def localP := U.W.P.submatrix id (Subtype.val : ↥U.W.F → Fin n)

def B := chart U.localT U.basis U.localP U.W.L

def piece : Piece n v := { U.W with L := trim U.localP U.W.L }

private lemma bound : terminalCount U.piece.L ≤ 3 := by
  have le := (count U.unit U.zero U.ok.2.2.2.2).trans U.ok.2.2.2.1
  change (slots U.localP U.W.L).card ≤ 3 at le
  change terminalCount (trim U.localP U.W.L) ≤ 3
  unfold terminalCount TerminalList.arity
  unfold slots at le
  rw [card_filter,Fin.sum_univ_succ,add_comm] at le
  rw [card_filter]
  simpa [trim,apply_ite Option.isSome] using! le

lemma piece_ok : U.piece.Valid :=
  ⟨U.ok.1,U.ok.2.1,U.ok.2.2.1,U.bound,trim_condition U.ok.2.2.2.2⟩

lemma shape : (block U.B).Good :=
  good U.unit U.zero U.ok.2.2.2.2 U.conn U.ok.2.2.2.1 U.ok.2.1

private lemma chart_valid : U.B.Valid U.piece.L U.localP :=
  (valid U.unit U.zero U.ok.2.2.2.2 U.conn U.ok.2.2.2.1).1

variable (F : Fin t → Prepared n v)

def out := Piece.system (fun i ↦ (F i).piece)

def desc (i : Fin t) : Description (out F) i where
  B := (F i).B
  index j := Piece.rowIndex (fun i ↦ (F i).piece) ⟨i,j⟩
  K := kernelBasis (F i).B
  R := rowBasis (F i).B

lemma correct (part : Pairwise fun i j ↦ Disjoint (F i).W.F (F j).W.F)
    (cover : ∀ e, ∃ i, e ∈ (F i).W.F) : System (out F) ∧ Charts (out F) (desc F) := by
  let W := fun i ↦ (F i).piece
  have ok : ∀ i, (W i).Valid := fun i ↦ (F i).piece_ok
  have sys := (Piece.correct W ok part cover).1
  refine ⟨sys,threeTerminalsAndTheMinorSet_aux_charts.assemble sys (Piece.rowIndex W).bijective ?_⟩
  intro i
  have g := (F i).shape
  have a := (F i).chart_valid
  have tu : TU (fromBlocks (F i).B.T 0 (F i).B.A (Approx.J (F i).B.r)) := g.2.2.2.2.2
  refine ⟨?_,?_,kernelBasis_valid _ a.1 (F i).unit a.2.2.2.1 tu,
    rowBasis_valid _ a.1 tu a.2.2.2.2.2⟩
  · have e : (out F).coupling i = (F i).localP :=
      Matrix.ext fun u j ↦ Piece.coupling_entry W ok part i _ j.property u
    rw [e]
    exact a
  intro u j
  change Piece.fullM W (Piece.rowIndex W ⟨i,u⟩) j = _
  refine (Piece.entry W i u j).trans ?_
  split
  · rfl
  rename_i h
  exact congrFun ((ok i).2.2.1 j h).1 u

end Prepared
end threeTerminalsAndTheMinorSet_aux_local

namespace threeTerminalsAndTheMinorSet_aux_normal

open Finset hiding restrict
open terminalDifferencesInConnectedBlocks_aux_basis threeTerminalsAndTheMinorSet_aux_local
open graphicHostReduction_aux_construction findingSeparation_aux_search

variable {n m v : ℕ} {S : TUBlocks n}

lemma lift_circuit {E F I : Type} [Fintype E] [Fintype F] (M : Matrix I E ℤ)
    (f : F ↪ E) {z : F → ℤ} (hz : Circuit (kernel (M.submatrix id f)) z) :
    ∃ w, Circuit (kernel M) w ∧ w ∘ f = z ∧ ∀ e, e ∉ Set.range f → w e = 0 := by
  let w := Function.extend f z 0
  have back : w ∘ f = z := funext fun i ↦ f.injective.extend_apply z 0 i
  have off (j) (h : j ∉ Set.range f) : w j = 0 := Function.extend_apply' _ _ _ h
  refine ⟨w,⟨fun h ↦ hz.1 (by rw [← back,h]; rfl),?_,?_,?_⟩,back,off⟩
  · change overQ M *ᵥ rat w = 0
    have comp : rat w ∘ f = rat z := congrArg rat back
    rw [absorption_aux_submul _ f _ (fun j hj ↦ by simp [rat,off j hj]),comp]
    exact hz.2.1
  · apply Nat.eq_one_of_dvd_one
    rw [← hz.2.2.1]
    apply Finset.dvd_gcd
    intro j _
    rw [← back]
    exact Finset.gcd_dvd (s := univ) (f := fun e ↦ (w e).natAbs) (mem_univ (f j))
  intro y ne hy sy
  have outside (j) (h : j ∉ Set.range f) : y j = 0 := by
    by_contra a
    exact sy a (off j h)
  have inner : y ∘ f ∈ kernel (M.submatrix id f) := by
    change overQ M *ᵥ y = 0 at hy
    rw [absorption_aux_submul _ f _ outside] at hy
    exact hy
  have nz : y ∘ f ≠ 0 := by
    intro eq
    apply ne
    funext j
    by_cases h : j ∈ Set.range f
    · obtain ⟨k,rfl⟩ := h; exact congrFun eq k
    exact outside j h
  have sub : Function.support (y ∘ f) ⊆ Function.support z := by
    rw [← back]
    exact fun j hj ↦ sy (show f j ∈ Function.support y from hj)
  have eq := hz.2.2.2 _ nz inner sub
  refine Set.Subset.antisymm sy ?_
  intro j hj
  by_cases h : j ∈ Set.range f
  · obtain ⟨k,rfl⟩ := h
    change k ∈ Function.support (y ∘ f)
    rw [eq,← back]
    exact hj
  exact (hj (off j h)).elim

section

variable {p : ℕ} {T : Matrix (Fin p) (Fin n) ℤ} {b : Fin p ↪ Fin n}
    {P : Matrix (Fin v) (Fin n) ℤ} {L : Fin n → TerminalList v}

def graph (T : Matrix (Fin p) (Fin n) ℤ) (b : Fin p ↪ Fin n) :=
  SimpleGraph.fromRel fun x y ↦ y ∉ Set.range b ∧
    ∃ i, b i = x ∧ T i y ≠ 0

private lemma same (unit : T.submatrix id b = 1) (h : Coherent T P L)
    {j k} (link : (graph T b).Reachable j k) : L j = L k := by
  have eq (e) (he : e ∉ Set.range b) (i) (hi : T i e ≠ 0) : L (b i) = L e := by
    have circ := fund_circuit unit he
    exact (h _ circ e (by simp [off he])).2 _ (by simp [on_basis he,hi])
  rw [SimpleGraph.reachable_iff_reflTransGen] at link
  induction link with
  | refl => rfl
  | @tail a c _ edge ih =>
    apply ih.trans
    rcases edge.2 with ⟨hc,i,rfl,ne⟩|⟨ha,i,rfl,ne⟩
    · exact eq c hc i ne
    exact (eq a ha i ne).symm

lemma reach_nz (unit : T.submatrix id b = 1) {i e}
    (h : T i e ≠ 0) : (graph T b).Reachable (b i) e := by
  by_cases he : e ∈ Set.range b
  · obtain ⟨j,rfl⟩ := he
    have hij : i = j := by by_contra hh; simp [basic unit,hh] at h
    rw [hij]
  exact SimpleGraph.Adj.reachable (G := graph T b)
    (show (graph T b).Adj (b i) e from
      ⟨fun heq ↦ he ⟨i,heq⟩,Or.inl ⟨he,i,rfl,h⟩⟩)

end

namespace Split

variable (D : Split n v)

abbrev G := graph D.T D.b

def roots := univ.filter fun i ↦ ∀ j, D.G.Reachable i j → i ≤ j

def root := D.roots.orderEmbOfFin rfl

def F (i : Fin D.roots.card) := univ.filter (D.G.Reachable (D.root i))

def rows (i : Fin D.roots.card) := univ.filter fun j ↦ D.b j ∈ D.F i

def pick (i : Fin D.roots.card) := (D.rows i).orderEmbOfFin rfl

private lemma pivot_in (i) (j) : D.b (D.pick i j) ∈ D.F i :=
  (mem_filter.mp ((D.rows i).orderEmbOfFin_mem rfl j)).2

def basis (i) : Fin (D.rows i).card ↪ ↥(D.F i) where
  toFun j := ⟨D.b (D.pick i j),D.pivot_in i j⟩
  inj' := fun _ _ e ↦ (D.pick i).injective (D.b.injective (congrArg Subtype.val e))

private lemma root_mem (i) : D.root i ∈ D.F i :=
  mem_filter.mpr ⟨mem_univ _,SimpleGraph.Reachable.rfl⟩

private lemma min (i) (j) (hj : j ∈ D.F i) : D.root i ≤ j :=
  (mem_filter.mp (D.roots.orderEmbOfFin_mem rfl i)).2 j (mem_filter.mp hj).2

lemma across (i) {j k} (hj : j ∈ D.F i) (h : D.G.Reachable j k) : k ∈ D.F i :=
  mem_filter.mpr ⟨mem_univ _,((mem_filter.mp hj).2).trans h⟩

lemma disjoint : Pairwise fun i j ↦ Disjoint (D.F i) (D.F j) := by
  intro i j ne
  apply disjoint_left.mpr
  intro k hi hj
  apply ne
  apply D.root.injective
  exact le_antisymm (D.min i _ (D.across i hi ((mem_filter.mp hj).2).symm))
    (D.min j _ (D.across j hj ((mem_filter.mp hi).2).symm))

lemma cover (e) : ∃ i, e ∈ D.F i := by
  let s := univ.filter (D.G.Reachable e)
  have he : e ∈ s := mem_filter.mpr ⟨mem_univ _,SimpleGraph.Reachable.rfl⟩
  obtain ⟨j,hj,least⟩ := s.exists_min_image id ⟨e,he⟩
  have reach := (mem_filter.mp hj).2
  have small : j ∈ D.roots := mem_filter.mpr ⟨mem_univ _,fun k h ↦
    least k (mem_filter.mpr ⟨mem_univ _,reach.trans h⟩)⟩
  obtain ⟨i,hi⟩ := (D.roots.orderIsoOfFin rfl).surjective ⟨j,small⟩
  have eq : D.root i = j := congrArg Subtype.val hi
  exact ⟨i,mem_filter.mpr ⟨mem_univ _,eq.symm ▸ reach.symm⟩⟩

private lemma pick_range (i) (u) (h : D.b u ∈ D.F i) : ∃ j, D.pick i j = u := by
  obtain ⟨j,hj⟩ := ((D.rows i).orderIsoOfFin rfl).surjective
    ⟨u,mem_filter.mpr ⟨mem_univ _,h⟩⟩
  exact ⟨j,congrArg Subtype.val hj⟩

def localT (i) := D.T.submatrix (D.pick i) (Subtype.val : ↥(D.F i) → Fin n)

def localP (i) := D.P.submatrix id (Subtype.val : ↥(D.F i) → Fin n)

lemma iden (i) : (D.localT i).submatrix id (D.basis i) = 1 := by
  ext j k
  change D.T (D.pick i j) (D.b (D.pick i k)) = _
  simp [basic D.unit,Matrix.one_apply,(D.pick i).injective.eq_iff]

lemma clear (i) : (D.localP i).submatrix id (D.basis i) = 0 := by
  ext j k
  exact congrArg (fun M ↦ M j (D.pick i k)) D.zero

private lemma off (i) (u) (e) (he : e ∉ D.F i) : D.T (D.pick i u) e = 0 := by
  by_contra h
  exact he (D.across i (D.pivot_in i u) (reach_nz D.unit h))

lemma connected (i) : ConnectedBlock (D.localT i) (D.basis i) := by
  let H := SimpleGraph.fromRel fun x y : ↥(D.F i) ↦ y ∉ Set.range (D.basis i) ∧
    ∃ a, D.basis i a = x ∧ D.localT i a y ≠ 0
  have step {x y : ↥(D.F i)} (h : y.val ∉ Set.range D.b ∧
      ∃ a, D.b a = x.val ∧ D.T a y.val ≠ 0) :
      y ∉ Set.range (D.basis i) ∧ ∃ a, D.basis i a = x ∧ D.localT i a y ≠ 0 := by
    obtain ⟨hn,a,ha,ne⟩ := h
    obtain ⟨u,rfl⟩ := D.pick_range i a (ha.symm ▸ x.property)
    exact ⟨fun ⟨k,e⟩ ↦ hn ⟨D.pick i k,congrArg Subtype.val e⟩,u,Subtype.ext ha,ne⟩
  let root : ↥(D.F i) := ⟨D.root i,D.root_mem i⟩
  have path {j} (h : D.G.Reachable (D.root i) j) :
      ∃ x : ↥(D.F i), x.val = j ∧ H.Reachable root x := by
    rw [SimpleGraph.reachable_iff_reflTransGen] at h
    induction h with
    | refl => exact ⟨root,rfl,.rfl⟩
    | @tail u w _ edge ih =>
      obtain ⟨x,rfl,hx⟩ := ih
      let y : ↥(D.F i) := ⟨w,D.across i x.property edge.reachable⟩
      have he : H.Adj x y :=
        ⟨fun e ↦ edge.1 (congrArg Subtype.val e),edge.2.imp (step (x:=x) (y:=y))
          (step (x:=y) (y:=x))⟩
      exact ⟨y,rfl,hx.trans he.reachable⟩
  have toRoot (x : ↥(D.F i)) : H.Reachable root x := by
    obtain ⟨y,hy,h⟩ := path (mem_filter.mp x.property).2
    exact (Subtype.ext hy : y = x) ▸ h
  have : Nonempty ↥(D.F i) := ⟨root⟩
  exact ⟨fun x y ↦ (toRoot x).symm.trans (toRoot y)⟩

private lemma local_kernel (i) :
    kernel (D.T.submatrix id (Subtype.val : ↥(D.F i) → Fin n)) = kernel (D.localT i) := by
  ext x
  constructor
  · exact fun h ↦ funext fun j ↦ congrFun h (D.pick i j)
  intro h
  change overQ (D.T.submatrix id Subtype.val) *ᵥ x = 0
  funext a
  by_cases ha : D.b a ∈ D.F i
  · obtain ⟨j,rfl⟩ := D.pick_range i a ha
    exact congrFun h j
  change (∑ j : ↥(D.F i), overQ D.T a j.val * x j) = 0
  apply sum_eq_zero
  intro e _
  have z : D.T a e.val = 0 := by
    by_contra ne
    exact ha (D.across i e.property (reach_nz D.unit ne).symm)
  simp [overQ,z]

lemma condition (i) : Condition (D.localT i) (D.localP i) (D.L (D.root i)) := by
  intro z hz
  rw [← D.local_kernel] at hz
  let f : ↥(D.F i) ↪ Fin n := ⟨Subtype.val,Subtype.val_injective⟩
  obtain ⟨w,hw,back,outside⟩ := lift_circuit D.T f hz
  obtain ⟨e,he⟩ := Function.ne_iff.mp hz.1
  have ne : w (f e) ≠ 0 := fun h ↦ he ((congrFun back e).symm.trans h)
  have a := (D.ok w hw (f e) ne).1
  have hl : D.L (D.root i) = D.L (f e) := same D.unit D.ok (mem_filter.mp e.property).2
  rw [absorption_aux_submul _ f _ outside,back,← hl] at a
  exact a

def piece (i : Fin D.roots.card) (L : TerminalList v) : Piece n v where
  F := D.F i
  r := (D.rows i).card
  M := D.T.submatrix (D.pick i) id
  P := Matrix.of fun j e ↦ if e ∈ D.F i then D.P j e else 0
  L := L

lemma piece_eq (i) (L) : (D.piece i L).P.submatrix id
    (Subtype.val : ↥(D.F i) → Fin n) = D.localP i := by
  ext j e; simp [piece,localP,e.property]

private lemma prepared_ok (i) (small : terminalCount (D.L (D.root i)) ≤ 3) :
    (D.piece i (D.L (D.root i))).Valid := by
  refine ⟨⟨_,D.root_mem i⟩,D.tu.submatrix (D.pick i) Subtype.val,?_,small,?_⟩
  · intro e he
    exact ⟨funext fun k ↦ D.off i k e he,by ext; simp [piece,show e ∉ D.F i from he]⟩
  intro z hz
  have eq := D.piece_eq i (D.L (D.root i))
  exact (congrArg (fun A ↦ allows (D.L (D.root i)) (A *ᵥ z)) eq).mpr (D.condition i z hz)

def prepared (small : ∀ e, terminalCount (D.L e) ≤ 3) (i : Fin D.roots.card) : Prepared n v where
  W := D.piece i (D.L (D.root i))
  basis := D.basis i
  ok := D.prepared_ok i (small _)
  unit := D.iden i
  zero := by
    change ((D.piece i (D.L (D.root i))).P.submatrix id (Subtype.val : ↥(D.F i) → Fin n)).submatrix id (D.basis i) = 0
    rw [D.piece_eq]; exact D.clear i
  conn := D.connected i

lemma private_rows (x : Fin n → ℚ) :
    (∀ i, x ∈ kernel (D.T.submatrix (D.pick i) id)) ↔ x ∈ kernel D.T := by
  constructor
  · intro h
    change overQ D.T *ᵥ x = 0
    funext u
    obtain ⟨i,hi⟩ := D.cover (D.b u)
    obtain ⟨j,rfl⟩ := D.pick_range i u hi
    exact congrFun (h i) j
  intro h i
  change overQ (D.T.submatrix (D.pick i) id) *ᵥ x = 0
  exact funext fun j ↦ congrFun h (D.pick i j)

end Split
end threeTerminalsAndTheMinorSet_aux_normal

namespace threeTerminalsAndTheMinorSet_aux_signs

open Finset terminalDifferencesInConnectedBlocks_aux_basis
open threeTerminalsAndTheMinorSet_aux_normal threeTerminalsAndTheMinorSet_aux_local

variable {p v k : ℕ} {E : Type}
  {T : Matrix (Fin p) E ℤ} {b : Fin p ↪ E} {P : Matrix (Fin v) E ℤ}
  {u w : Fin v} {j : E} {s : ℤˣ}

/-- A step crosses one private row and carries the sign that cancels on that row. -/
def Step (T : Matrix (Fin p) E ℤ) (b : Fin p ↪ E) (i j : E) (a c : ℤˣ) :=
  j ∉ Set.range b ∧ ∃ h, T h i ≠ 0 ∧ T h j ≠ 0 ∧ T h i * a + T h j * c = 0

def hop (T : Matrix (Fin p) E ℤ) (b : Fin p ↪ E) (P : Matrix (Fin v) E ℤ)
    (u : Fin v) : ℕ → E → ℤˣ → Prop
  | 0, j, s => j ∉ Set.range b ∧ P u j = s
  | k+1, j, s => ∃ i a, hop T b P u k i a ∧ Step T b i j a s

private def Short (T : Matrix (Fin p) E ℤ) (b : Fin p ↪ E) (P : Matrix (Fin v) E ℤ)
    (u : Fin v) (k : ℕ) (j : E) :=
  ∀ t a, hop T b P u t j a → k ≤ t

private structure Route (T : Matrix (Fin p) E ℤ) (b : Fin p ↪ E)
    (P : Matrix (Fin v) E ℤ) (u : Fin v) (k : ℕ) where
  c : Fin (k+1) → E
  a : Fin (k+1) → ℤˣ
  path : ∀ i, hop T b P u i.val (c i) (a i)
  dist : ∀ i, Short T b P u i.val (c i)
  steps : ∀ i : Fin k, Step T b (c i.castSucc) (c i.succ) (a i.castSucc) (a i.succ)

private lemma extract (path : hop T b P u k j s) (dist : Short T b P u k j) :
    ∃ R : Route T b P u k, R.c (Fin.last k) = j ∧ R.a (Fin.last k) = s := by
  induction k generalizing j s with
  | zero =>
    exact ⟨⟨fun _ ↦ j,fun _ ↦ s,by intro i; fin_cases i; exact path,
      by intro i; fin_cases i; exact dist,Fin.elim0⟩,rfl,rfl⟩
  | succ k ih =>
    obtain ⟨i,a,prev,step⟩ := (show ∃ i a, hop T b P u k i a ∧ Step T b i j a s from path)
    have bound : Short T b P u k i := by
      intro l t h
      let r := t * a⁻¹
      apply Nat.le_of_succ_le_succ
      apply dist (l+1) (s*r)
      refine ⟨i,t,h,?_⟩
      obtain ⟨hj,q,x,y,eq⟩ := step
      refine ⟨hj,q,x,y,?_⟩
      have he : t = a*r := by unfold r; rw [mul_comm t,mul_inv_cancel_left]
      have H : (t : ℤ) = (a : ℤ) * r := congrArg Units.val he
      change T q i * (t : ℤ) + T q j * ((s : ℤ) * (r : ℤ)) = 0
      rw [H,← mul_assoc,← mul_assoc,← add_mul,eq,zero_mul]
    obtain ⟨R,hi,ha⟩ := ih prev bound
    refine ⟨⟨Fin.snoc R.c j,Fin.snoc R.a s,?_,?_,?_⟩,by simp,by simp⟩
    · intro l
      cases l using Fin.lastCases with
      | last => simpa using path
      | cast l => simpa using R.path l
    · intro l
      cases l using Fin.lastCases with
      | last => simpa using dist
      | cast l => simpa using R.dist l
    intro l
    cases l using Fin.lastCases with
    | last => simpa [hi,ha] using step
    | cast l => simpa only [Fin.succ_castSucc,Fin.snoc_castSucc] using R.steps l

private lemma entry {i j} (tu : TU T) (ne : T i j ≠ 0) : ∃ a : ℤˣ, T i j = a := by
  obtain ⟨a,h⟩ := tu.apply i j
  cases a
  · exact (ne h.symm).elim
  · exact ⟨-1,h.symm⟩
  · exact ⟨1,h.symm⟩

private lemma advance (tu : TU T) {i j r} (hj : j ∉ Set.range b)
    (hi : T r i ≠ 0) (h : T r j ≠ 0) (s : ℤˣ) : ∃ t, Step T b i j s t := by
  obtain ⟨a,ha⟩ := entry tu hi
  obtain ⟨c,hc⟩ := entry tu h
  refine ⟨c⁻¹ * (-(a*s)),hj,r,hi,h,?_⟩
  rw [ha,hc,← Units.val_mul,← Units.val_mul,mul_inv_cancel_left]
  simp

private lemma free_end (h : hop T b P u k j s) : j ∉ Set.range b := by
  cases k with
  | zero => exact h.1
  | succ k => obtain ⟨_,_,_,step⟩ := h; exact step.1

namespace Route

variable (R : Route T b P u k)

private lemma injective : Function.Injective R.c := by
  intro i j e
  exact Fin.ext (le_antisymm (R.dist i _ _ (e.symm ▸ R.path j))
    (R.dist j _ _ (e ▸ R.path i)))

include R in
private lemma size [Fintype E] : k < Fintype.card E := by
  simpa [Nat.succ_le_iff] using Fintype.card_le_of_injective _ R.injective

private lemma free (i) : R.c i ∉ Set.range b := free_end (R.path i)

private lemma adjacent (tu : TU T) {i j h} (a : T h (R.c i) ≠ 0) (d : T h (R.c j) ≠ 0) :
    j.val ≤ i.val+1 := by
  obtain ⟨t,ht⟩ := advance tu (R.free j) a d (R.a i)
  exact R.dist j _ t (show hop T b P u (i.val+1) (R.c j) t from ⟨_,_,R.path i,ht⟩)

private lemma chordless (tu : TU T) (i : Fin k) :
    ∃ h, T h (R.c i.castSucc) ≠ 0 ∧ T h (R.c i.succ) ≠ 0 ∧
      T h (R.c i.castSucc) * R.a i.castSucc + T h (R.c i.succ) * R.a i.succ = 0 ∧
      ∀ j, j ≠ i.castSucc → j ≠ i.succ → T h (R.c j) = 0 := by
  obtain ⟨_,h,a,d,eq⟩ := R.steps i
  refine ⟨h,a,d,eq,fun j l r ↦ ?_⟩
  by_contra ne
  have h₁ := R.adjacent tu a ne
  have h₂ := R.adjacent tu ne d
  have el : j.val ≠ i.val := fun e ↦ l (Fin.ext e)
  have er : j.val ≠ i.val+1 := fun e ↦ r (Fin.ext e)
  simp only [Fin.val_castSucc,Fin.val_succ] at h₁ h₂
  omega

private def z : E → ℤ := ∑ i, (R.a i : ℤ) • fund T b (R.c i)

private lemma on (i) : R.z (R.c i) = R.a i := by
  simp [z,Finset.sum_apply,off (R.free i),R.injective.eq_iff]

private lemma supported (e) (he : e ∉ Set.range b) (ne : R.z e ≠ 0) : e ∈ Set.range R.c := by
  by_contra h
  exact ne (by simp [z,Finset.sum_apply,off he,show ∀ i, e ≠ R.c i from fun i e ↦ h ⟨i,e.symm⟩])

private lemma inside [Fintype E] (unit : T.submatrix id b = 1) : rat R.z ∈ kernel T := by
  have eq : rat R.z = ∑ i, ((R.a i : ℤ) : ℚ) • rat (fund T b (R.c i)) := by
    ext; simp [rat,z,Finset.sum_apply]
  rw [eq]
  exact (kernel T).sum_mem fun i _ ↦ (kernel T).smul_mem _
    (terminalDifferencesInConnectedBlocks_aux_basis.inside unit _)

private lemma zero (tu : TU T) (i : Fin k) :
    ∃ h, R.z (b h) = 0 ∧ T h (R.c i.succ) ≠ 0 ∧
      ∀ j, j ≠ i.castSucc → j ≠ i.succ → T h (R.c j) = 0 := by
  obtain ⟨h,_,ne,eq,off⟩ := R.chordless tu i
  refine ⟨h,?_,ne,off⟩
  have eval (j) : ((R.a j : ℤ) • fund T b (R.c j)) (b h) = (R.a j : ℤ) * -T h (R.c j) := by
    rw [Pi.smul_apply,on_basis (R.free j),zsmul_eq_mul,Int.cast_id]
  simp only [z,Finset.sum_apply,eval]
  rw [← add_sum_erase _ _ (mem_univ i.castSucc),
    ← add_sum_erase _ _ (mem_erase.mpr ⟨show i.succ ≠ i.castSucc by simp [Fin.ext_iff],mem_univ i.succ⟩)]
  rw [sum_eq_zero (fun j hj ↦ by
    rw [off j (mem_erase.mp (mem_erase.mp hj).2).1 (mem_erase.mp hj).1]; simp)]
  linear_combination -eq

variable [Fintype E]

private lemma expand (unit : T.submatrix id b = 1) (y : E → ℚ) (hy : y ∈ kernel T)
    (sub : Function.support y ⊆ Function.support R.z) :
    y = ∑ i, y (R.c i) • rat (fund T b (R.c i)) := by
  apply sub_eq_zero.mp
  refine zero_on_free unit ((kernel T).sub_mem hy ((kernel T).sum_mem fun i _ ↦
    (kernel T).smul_mem _ (terminalDifferencesInConnectedBlocks_aux_basis.inside unit _))) ?_
  intro e he
  by_cases h : e ∈ Set.range R.c
  · obtain ⟨j,rfl⟩ := h
    simp [Finset.sum_apply,rat,off he,R.injective.eq_iff]
  have eq : y e = 0 := by
    by_contra ne
    exact h (R.supported e he (sub ne))
  simp [eq,Finset.sum_apply,rat,off he,show ∀ i, e ≠ R.c i from fun i e ↦ h ⟨i,e.symm⟩]

private lemma forces (tu : TU T) (unit : T.submatrix id b = 1) (y : E → ℚ) (hy : y ∈ kernel T)
    (sub : Function.support y ⊆ Function.support R.z) (start : y (R.c 0) = 0) : y = 0 := by
  have eq := R.expand unit y hy sub
  have van (j) : y (R.c j) = 0 := by
    induction j using Fin.induction with
    | zero => exact start
    | succ i ih =>
      obtain ⟨h,zh,ne,others⟩ := R.zero tu i
      have ev : y (b h) = 0 := by by_contra a; exact sub a zh
      have row := congrFun eq (b h)
      simp only [ev,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,rat,on_basis (R.free _)] at row
      rw [sum_eq_single_of_mem i.succ (mem_univ _)] at row
      · exact (mul_eq_zero.mp row.symm).resolve_right (Int.cast_ne_zero.mpr (neg_ne_zero.mpr ne))
      intro j _ hj
      by_cases e : j = i.castSucc
      · rw [e,ih,zero_mul]
      simp [others j e hj]
  simpa [van] using eq

private lemma circuit (tu : TU T) (unit : T.submatrix id b = 1) : Circuit (kernel T) R.z := by
  have nz : R.z (R.c 0) ≠ 0 := by rw [R.on]; exact (R.a 0).ne_zero
  refine ⟨fun e ↦ nz (by rw [e]; rfl),R.inside unit,?_,?_⟩
  · apply Nat.eq_one_of_dvd_one
    have h := Finset.gcd_dvd (s := univ) (f := fun e ↦ (R.z e).natAbs) (mem_univ (R.c 0))
    rw [R.on] at h
    rcases Int.units_eq_one_or (R.a 0) with e|e <;> simpa [e] using h
  intro y ny hy sub
  let a := y (R.c 0) / rat R.z (R.c 0)
  have nz' : rat R.z (R.c 0) ≠ 0 := Int.cast_ne_zero.mpr nz
  have ne : a ≠ 0 := div_ne_zero (fun h ↦ ny (R.forces tu unit y hy sub h)) nz'
  apply terminalDifferencesInConnectedBlocks_aux_basis.support ne
  apply sub_eq_zero.mp
  refine R.forces tu unit _ ((kernel T).sub_mem hy ((kernel T).smul_mem _ (R.inside unit))) ?_ ?_
  · intro e he eq
    have z : y e = 0 := by by_contra h; exact sub h eq
    exact he (by simp [z,rat,eq])
  simp [a,div_mul_cancel₀ _ nz']

private lemma image_at (zero : P.submatrix id b = 0) (v) :
    (P *ᵥ R.z) v = ∑ i, (R.a i : ℤ) * P v (R.c i) := by
  have term (e) : (P *ᵥ fund T b e) v = P v e := by
    have eq := terminalDifferencesInConnectedBlocks_aux_basis.read (T := T)
      (basis := b) (overQ P) e v
    have hz (i) : P v (b i) = 0 := congrArg (fun M ↦ M v i) zero
    apply Int.cast_injective (α := ℚ)
    simpa [overQ,mulVec,dotProduct,rat,hz] using eq
  simp only [z,Matrix.mulVec_sum,Matrix.mulVec_smul,Finset.sum_apply,Pi.smul_apply,term,smul_eq_mul]

end Route

variable [Fintype E] {L : TerminalList v}

lemma point_coord (L : TerminalList v) (u : Fin v) (i) :
    node L i u = if i = some u then (ε L u : ℤ) else 0 := by
  cases i with
  | none => simp [node]
  | some j =>
    by_cases e : u = j
    · subst j; simp [node,signedUnit]
    simp [node,signedUnit,e,Ne.symm e]

private lemma col_unit (unit : T.submatrix id b = 1) (zero : P.submatrix id b = 0)
    (h : Condition T P L) (ne : P u j ≠ 0) : ∃ a : ℤˣ, P u j = a := by
  have nz : (overQ P).col j ≠ 0 := fun e ↦ ne (Int.cast_eq_zero.mp
    (show (P u j : ℚ) = 0 from congrFun e u))
  obtain ⟨i,k,_,_,eq⟩ := terminalDifferencesInConnectedBlocks_aux_basis.columns unit
    (clearQ zero) (images h) j nz
  have e : P u j = node L i u - node L k u := by
    apply Int.cast_injective (α := ℚ)
    rw [Int.cast_sub]; exact congrFun eq u
  rw [point_coord,point_coord] at e
  split_ifs at e
  · exact (ne (by simpa using e)).elim
  · exact ⟨ε L u,by simpa using e⟩
  · exact ⟨-ε L u,by simpa using e⟩
  exact (ne (by simpa using e)).elim

private lemma relative (h : Condition T P L) {z : E → ℤ} (hz : Circuit (kernel T) z)
    (diff : u ≠ w) (a : (P *ᵥ z) u = 1) (d : (P *ᵥ z) w ≠ 0) :
    (P *ᵥ z) w = -((ε L u : ℤ) * ε L w) := by
  rcases h z hz with e|⟨x,hx,y,hy,e⟩
  · exact (d (by rw [e]; rfl)).elim
  obtain ⟨i,rfl⟩ := listed x hx
  obtain ⟨j,rfl⟩ := listed y hy
  rw [e,Pi.sub_apply,point_coord,point_coord] at a d ⊢
  split_ifs at a d ⊢ <;> subst_vars <;> simp_all [Ne.symm diff]
  linear_combination -(ε L w : ℤ) * a

private lemma reachable (unit : T.submatrix id b = 1) (zero : P.submatrix id b = 0)
    (tu : TU T) (conn : ConnectedBlock T b) (h : Condition T P L)
    (hu : ∃ i, P u i ≠ 0) (hw : ∃ e, P w e ≠ 0) :
    ∃ k e a, hop T b P u k e a ∧ P w e ≠ 0 := by
  obtain ⟨i,hi⟩ := hu
  obtain ⟨e,he⟩ := hw
  have free (v j) (ne : P v j ≠ 0) : j ∉ Set.range b := by
    rintro ⟨q,rfl⟩
    exact ne (congrArg (fun M ↦ M v q) zero)
  obtain ⟨s,hs⟩ := col_unit unit zero h hi
  let hit (j) := ∃ l t, hop T b P u l j t
  let reached (j) := hit j ∨ ∃ a, b a = j ∧ ∃ f, hit f ∧ T a f ≠ 0
  have walk (j) : reached j := by
    have path := (SimpleGraph.reachable_iff_reflTransGen _ _).mp (conn.preconnected i j)
    induction path with
    | refl => exact Or.inl ⟨0,s,free _ _ hi,hs⟩
    | @tail x y _ edge ih =>
      rcases edge.2 with ⟨fy,q,rfl,nq⟩|⟨fx,q,rfl,nq⟩
      · rcases ih with ⟨l,t,path⟩|⟨r,hr,f,⟨l,t,path⟩,nf⟩
        · exact (free_end path ⟨q,rfl⟩).elim
        have er := b.injective hr
        subst r
        obtain ⟨a,step⟩ := advance tu fy nf nq t
        exact Or.inl ⟨l+1,a,f,t,path,step⟩
      exact Or.inr ⟨q,rfl,x,ih.resolve_right (fun ⟨a,ha,_⟩ ↦ fx ⟨a,ha⟩),nq⟩
  obtain ⟨l,a,path⟩ := (walk e).resolve_right (fun ⟨r,hr,_⟩ ↦ free _ _ he ⟨r,hr⟩)
  exact ⟨l,e,a,path,he⟩

def sign (T : Matrix (Fin p) E ℤ) (b : Fin p ↪ E) (P : Matrix (Fin v) E ℤ)
    (u w : Fin v) : ℤˣ :=
  if ∃ k : Fin (Fintype.card E), (∃ j s, hop T b P u k.val j s ∧ (s : ℤ) * P w j = 1) ∧
      ∀ i : Fin (Fintype.card E), i < k → ∀ j s, hop T b P u i.val j s → P w j = 0
  then -1 else 1

private lemma contact (unit : T.submatrix id b = 1) (zero : P.submatrix id b = 0)
    (tu : TU T) (h : Condition T P L) (diff : u ≠ w)
    (path : hop T b P u k j s) (endpt : P w j ≠ 0)
    (least : ∀ l e t, hop T b P u l e t → P w e ≠ 0 → k ≤ l) :
    k < Fintype.card E ∧ (s : ℤ) * P w j = -((ε L u : ℤ) * ε L w) := by
  obtain ⟨R,rj,rs⟩ := extract path (fun l t h ↦ least l _ t h endpt)
  have first : (P *ᵥ R.z) u = 1 := by
    rw [R.image_at zero,sum_eq_single_of_mem 0 (mem_univ _)]
    · have e : P u (R.c 0) = R.a 0 := (R.path 0).2
      rw [e,Int.units_coe_mul_self]
    intro i _ ne
    have off : P u (R.c i) = 0 := by
      by_contra a
      obtain ⟨c,hc⟩ := col_unit unit zero h a
      have := R.dist i 0 c ⟨R.free i,hc⟩
      exact ne (Fin.ext (Nat.eq_zero_of_le_zero this))
    rw [off,mul_zero]
  have last : (P *ᵥ R.z) w = (s : ℤ) * P w j := by
    rw [R.image_at zero,sum_eq_single_of_mem (Fin.last k) (mem_univ _),rs,rj]
    intro i _ ne
    have off : P w (R.c i) = 0 := by
      by_contra a
      have := least i.val (R.c i) _ (R.path i) a
      exact ne (Fin.ext (by simp; omega))
    rw [off,mul_zero]
  have d : (P *ᵥ R.z) w ≠ 0 := last.symm ▸ mul_ne_zero s.ne_zero endpt
  exact ⟨R.size,last.symm.trans (relative h (R.circuit tu unit) diff first d)⟩

lemma sign_correct (unit : T.submatrix id b = 1) (zero : P.submatrix id b = 0)
    (tu : TU T) (conn : ConnectedBlock T b) (h : Condition T P L)
    (hu : ∃ i, P u i ≠ 0) (hw : ∃ e, P w e ≠ 0) (diff : u ≠ w) :
    sign T b P u w = ε L u * ε L w := by
  unfold sign
  split
  · rename_i yes
    obtain ⟨k,⟨j,s,path,he⟩,min⟩ := yes
    have ne : P w j ≠ 0 := by intro e; simp [e] at he
    have least (l e t) (h : hop T b P u l e t) (a : P w e ≠ 0) : k.val ≤ l := by
      by_contra! lt
      exact a (min ⟨l,lt_trans lt k.isLt⟩ lt e t h)
    have eq := (contact unit zero tu h diff path ne least).2
    apply Units.ext
    rw [Units.val_mul,← neg_eq_iff_eq_neg.mpr (he.symm.trans eq)]
    rfl
  rename_i no
  obtain ⟨k,⟨j,s,path,ne⟩,min⟩ := Nat.findX (reachable unit zero tu conn h hu hw)
  have least (l e t) (h : hop T b P u l e t) (a : P w e ≠ 0) : k ≤ l :=
    le_of_not_gt fun lt ↦ min l lt ⟨_,_,h,a⟩
  obtain ⟨hk,eq⟩ := contact unit zero tu h diff path ne least
  rcases Int.units_eq_one_or (ε L u * ε L w) with h1|h1
  · exact h1.symm
  apply False.elim
  refine no ⟨⟨k,hk⟩,⟨j,s,path,?_⟩,?_⟩
  · rw [eq,← Units.val_mul,h1]; simp
  intro i lt e t hi
  exact by_contra fun a ↦ (Nat.not_lt_of_le (least _ _ _ hi a)) lt

def first (P : Matrix (Fin v) E ℤ) (u : Fin v) :=
  (∃ e, P u e ≠ 0) ∧ ∀ w, w < u → ∀ e, P w e = 0

def recover (T : Matrix (Fin p) E ℤ) (b : Fin p ↪ E)
    (P : Matrix (Fin v) E ℤ) : TerminalList v :=
  trim P ⟨true,fun w ↦ some (if ∃ u, first P u ∧ u ≠ w ∧ sign T b P u w = -1
    then -1 else 1)⟩

private lemma recover_ok (unit : T.submatrix id b = 1) (zero : P.submatrix id b = 0)
    (tu : TU T) (conn : ConnectedBlock T b) (h : Condition T P L) :
    Condition T P (recover T b P) := by
  let s (w) : ℤˣ := if ∃ u, first P u ∧ u ≠ w ∧ sign T b P u w = -1 then -1 else 1
  let N : TerminalList v := ⟨true,fun w ↦ some (s w)⟩
  apply trim_condition (L := N)
  intro z hz
  by_cases iz : P *ᵥ z = 0
  · exact Or.inl iz
  obtain ⟨x,hx,y,hy,e⟩ := (h z hz).resolve_left iz
  obtain ⟨i,rfl⟩ := listed x hx
  obtain ⟨j,rfl⟩ := listed y hy
  have seen (w) (ne : (P *ᵥ z) w ≠ 0) : ∃ e, P w e ≠ 0 := by
    by_contra! he
    exact ne (by simp [mulVec,dotProduct,he])
  obtain ⟨w,hw⟩ := Function.ne_iff.mp iz
  let F := univ.filter fun w ↦ ∃ e, P w e ≠ 0
  have hn : F.Nonempty := ⟨w,mem_filter.mpr ⟨mem_univ _,seen w hw⟩⟩
  let u := F.min' hn
  have f : first P u := by
    refine ⟨(mem_filter.mp (F.min'_mem hn)).2,fun w lt e ↦ ?_⟩
    by_contra ne
    exact (F.min'_le w (mem_filter.mpr ⟨mem_univ _,e,ne⟩)).not_gt lt
  have sc (w) (hw : ∃ e, P w e ≠ 0) : s w = ε L u * ε L w := by
    have un (a) (ha : first P a) : a = u := by
      obtain ⟨d,hd⟩ := ha.1
      obtain ⟨c,hc⟩ := f.1
      exact le_antisymm (le_of_not_gt fun lt ↦ hc (ha.2 u lt c))
        (le_of_not_gt fun lt ↦ hd (f.2 a lt d))
    unfold s
    split
    · rename_i yes
      obtain ⟨a,ha,ne,eq⟩ := yes
      rw [un a ha] at ne eq
      exact eq.symm.trans (sign_correct unit zero tu conn h f.1 hw ne)
    rename_i no
    by_cases diff : u = w
    · rw [diff]; apply Units.ext; simp
    rcases Int.units_eq_one_or (ε L u * ε L w) with e|e
    · exact e.symm
    exact (no ⟨u,f,diff,(sign_correct unit zero tu conn h f.1 hw diff).trans e⟩).elim
  have inc (a : Option (Fin v)) (ha : a = i ∨ a = j) :
      (ε L u : ℤ) • node L a ∈ N.entries := by
    cases a with
    | none => exact Or.inl ⟨rfl,by simp [node]⟩
    | some w =>
      have hij : i ≠ j := fun he ↦ iz (by rw [e,he,sub_self])
      have ne : (P *ᵥ z) w ≠ 0 := by
        rw [e,Pi.sub_apply,point_coord,point_coord]
        rcases ha with rfl|rfl
        · simp [Ne.symm hij]
        simp [hij]
      refine Or.inr ⟨w,s w,rfl,?_⟩
      ext a
      simp [node,signedUnit,sc w (seen _ ne),mul_ite]
  have xi := inc i (.inl rfl)
  have xj := inc j (.inr rfl)
  rcases Int.units_eq_one_or (ε L u) with a|a
  · simp [a] at xi xj
    exact Or.inr ⟨_,xi,_,xj,e⟩
  simp [a] at xi xj
  exact Or.inr ⟨_,xj,_,xi,by rw [e]; abel⟩

end threeTerminalsAndTheMinorSet_aux_signs

namespace threeTerminalsAndTheMinorSet_aux_ground

open Finset hiding restrict
open threeTerminalsAndTheMinorSet_aux_local threeTerminalsAndTheMinorSet_aux_normal
open threeTerminalsAndTheMinorSet_aux_signs

variable {v n : ℕ}

/-- The extra coordinate is the coefficient of the ground in an affine difference. -/
def missing (L : TerminalList v) (x : Fin v → ℤ) : ℤ :=
  -∑ j, (ε L j : ℤ) * x j

private def raised (L : TerminalList v) (x : Fin v → ℤ) : Fin (v+2) → ℤ :=
  Fin.append x (fun j ↦ if j = 0 then 1 + missing L x else 0)

private lemma listed_up (L : TerminalList v) (x) (h : x ∈ L.entries) :
    raised L x ∈ (up L).entries := by
  rcases h with ⟨g,rfl⟩|⟨u,s,hs,rfl⟩
  · refine .inr ⟨Fin.natAdd v 0,1,by simp [up,g],?_⟩
    ext i
    refine Fin.addCases ?_ ?_ i <;> intro j <;> simp [raised,signedUnit,missing]
  have neg : missing L (signedUnit u s) = -1 := by
    simp [missing,signedUnit,mul_ite,ε,hs,Int.units_coe_mul_self]
  refine .inr ⟨Fin.castAdd 2 u,s,by simp [up,hs],?_⟩
  ext i
  refine Fin.addCases ?_ ?_ i <;> intro j <;> simp [raised,neg,signedUnit]

def extraSign (i : Fin 2) : ℤˣ := if i = 0 then -1 else 1

def extraList (v : ℕ) (i : Fin 2) : TerminalList (v+2) :=
  ⟨false,Fin.append (fun _ ↦ none) (fun j ↦ some (if j = 0 then 1 else extraSign i))⟩

def extra (v : ℕ) (i : Fin 2) :=
  signedUnit (Fin.natAdd v (0 : Fin 2)) 1 - signedUnit (Fin.natAdd v 1) (extraSign i)

private lemma extra_ok (v : ℕ) (i : Fin 2) (z : ℤ) (hz : z.natAbs = 1) :
    allows (extraList v i) (fun j ↦ extra v i j * z) := by
  have x : signedUnit (Fin.natAdd v (0 : Fin 2)) 1 ∈ (extraList v i).entries :=
    .inr ⟨_,_,by simp [extraList],rfl⟩
  have y : signedUnit (Fin.natAdd v (1 : Fin 2)) (extraSign i) ∈ (extraList v i).entries :=
    .inr ⟨_,_,by simp [extraList],rfl⟩
  rcases (show z = 1 ∨ z = -1 by omega) with rfl|rfl
  · exact .inr ⟨_,x,_,y,by ext; simp [extra]⟩
  exact .inr ⟨_,y,_,x,by ext; simp [extra]⟩

variable (D : Split n v)

def family (i : Fin D.roots.card) := recover (D.localT i) (D.basis i) (D.localP i)

private lemma family_ok (i) : Condition (D.localT i) (D.localP i) (family D i) :=
  recover_ok (D.iden i) (D.clear i) (D.tu.submatrix _ _) (D.connected i) (D.condition i)

def which (j) := (D.cover j).choose

lemma which_mem (j) : j ∈ D.F (which D j) := (D.cover j).choose_spec

lemma which_eq {i j} (h : j ∈ D.F i) : which D j = i := by
  by_contra ne
  exact disjoint_left.mp (D.disjoint ne) (which_mem D j) h

def exportCol (e : Fin n) : Fin (v+2) → ℤ :=
  Fin.append (D.P.col e) (fun j ↦ if j = 0 then missing (family D (which D e)) (D.P.col e) else 0)

abbrev added : TUBlocks (n+2) where
  m := D.p
  t := D.roots.card+2
  v := v+2
  M := Matrix.of fun a ↦ Fin.append (D.T a) (0 : Fin 2 → ℤ)
  P := Matrix.of fun u j ↦ Fin.append (exportCol D) (extra v) j u
  part := Fin.append (fun i ↦ (D.F i).image (Fin.castAdd 2))
    (fun i : Fin 2 ↦ {Fin.natAdd n i})
  Λ := Fin.append (fun i ↦ up (family D i)) (extraList v)

def owner (u : Fin D.p) : Fin (D.roots.card+2) := Fin.castAdd 2 (which D (D.b u))

lemma own : PrivateRows (added D) (owner D) := by
  intro u e
  simp only [owner,Fin.append_left,Matrix.of_apply]
  refine Fin.addCases ?_ ?_ e
  · intro j
    simp only [Fin.append_left]
    intro h
    by_contra ne
    exact h (mem_image_of_mem _ (D.across _ (which_mem D _) (reach_nz D.unit ne)))
  intro j; simp

private lemma total : TU (added D).M := by
  have h : TU (D.T.fromCols (Matrix.replicateCol (Fin 2) 0)) :=
    (Matrix.fromCols_replicateCol0_isTotallyUnimodular_iff _).mpr D.tu
  have he : (added D).M = (D.T.fromCols (Matrix.replicateCol (Fin 2) 0)).submatrix id
      (finSumFinEquiv.symm : Fin (n+2) ≃ Fin n ⊕ Fin 2) := by
    ext i j
    refine Fin.addCases ?_ ?_ j <;> intro e <;> simp
  rw [he]
  exact h.submatrix _ _

private def cols (i : Fin D.roots.card) : Matrix (Fin (v+2)) ↥(D.F i) ℤ :=
  Matrix.of fun u j ↦ exportCol D j u

private lemma value (i) (z : ↥(D.F i) → ℤ) :
    cols D i *ᵥ z = Fin.append (D.localP i *ᵥ z)
      (fun j : Fin 2 ↦ if j = 0 then missing (family D i) (D.localP i *ᵥ z) else 0) := by
  ext u
  refine Fin.addCases ?_ ?_ u
  · intro a; simp [mulVec,cols,exportCol,Split.localP,Matrix.col]
  intro a
  have wh (e : ↥(D.F i)) : which D e = i := which_eq D e.property
  by_cases ha : a = 0
  · simp only [mulVec,dotProduct,cols,exportCol,Matrix.of_apply,Fin.append_right,ite_eq_left ha,
      wh,missing,neg_mul,sum_mul,Finset.sum_neg_distrib,mul_sum,mul_assoc]
    rw [sum_comm]
    rfl
  simp [mulVec,cols,exportCol,ha]

private lemma old_condition (i) :
    Condition (D.T.submatrix id (Subtype.val : ↥(D.F i) → Fin n)) (cols D i)
      (up (family D i)) := by
  intro z hz
  rw [D.local_kernel] at hz
  rw [value]
  rcases family_ok D i z hz with e|⟨x,hx,y,hy,e⟩
  · left
    rw [e]
    ext a
    refine Fin.addCases ?_ ?_ a <;> simp [missing]
  refine .inr ⟨_,listed_up _ _ hx,_,listed_up _ _ hy,?_⟩
  rw [e]
  ext a
  refine Fin.addCases ?_ ?_ a
  · intro j; simp [raised]
  intro j
  by_cases hj : j = 0 <;> simp [raised,hj,missing,mul_sub,sum_sub_distrib]
  ring

private lemma old_part (i) (F : Finset (Fin (n+2))) (eq : F = (D.F i).image (Fin.castAdd 2)) :
    Condition ((added D).M.submatrix id (Subtype.val : ↥F → Fin (n+2)))
      ((added D).P.submatrix id (Subtype.val : ↥F → Fin (n+2))) (up (family D i)) := by
  subst F
  let f : ↥(D.F i) → ↥((D.F i).image (Fin.castAdd 2)) :=
    fun j ↦ ⟨_,mem_image_of_mem _ j.property⟩
  have bij : Function.Bijective f := by
    refine ⟨fun x y eq ↦ Subtype.ext ((Fin.castAddEmb 2).injective (congrArg Subtype.val eq)),?_⟩
    intro e
    obtain ⟨j,hj,eq⟩ := mem_image.mp e.property
    exact ⟨⟨j,hj⟩,Subtype.ext eq⟩
  let a := Equiv.ofBijective f bij
  have hM : (added D).M.submatrix id (Subtype.val : ↥((D.F i).image (Fin.castAdd 2)) → _) =
      (D.T.submatrix id (Subtype.val : ↥(D.F i) → _)).submatrix id a.symm := by
    ext u e
    obtain ⟨j,rfl⟩ := a.surjective e
    rw [submatrix_apply,submatrix_apply,Equiv.symm_apply_apply]
    exact Fin.append_left _ _ _
  have hP : (added D).P.submatrix id (Subtype.val : ↥((D.F i).image (Fin.castAdd 2)) → _) =
      (cols D i).submatrix id a.symm := by
    ext u e
    obtain ⟨j,rfl⟩ := a.surjective e
    rw [submatrix_apply,submatrix_apply,Equiv.symm_apply_apply]
    exact congrFun (Fin.append_left (exportCol D) (extra v) j.val) u
  rw [hM,hP]
  intro z hz
  rw [← firstConfiguration_aux_reindex]
  exact old_condition D i _ (firstConfiguration_aux_transport _ a.symm hz)

private lemma new_part (i : Fin 2) (F : Finset (Fin (n+2))) (eq : F = {Fin.natAdd n i}) :
    Condition ((added D).M.submatrix id (Subtype.val : ↥F → Fin (n+2)))
      ((added D).P.submatrix id (Subtype.val : ↥F → Fin (n+2))) (extraList v i) := by
  let j : ↥F := ⟨Fin.natAdd n i,by simp [eq]⟩
  have only : (univ : Finset ↥F) = {j} := by
    ext e
    have he : e.val = Fin.natAdd n i := mem_singleton.mp ((congrArg (fun S ↦ e.val ∈ S) eq).mp e.property)
    simp [show e = j from Subtype.ext he]
  intro z hz
  have h := hz.2.2.1
  rw [only,gcd_singleton] at h
  have he : ((added D).P.submatrix id (Subtype.val : ↥F → Fin (n+2))) *ᵥ z =
      fun u ↦ extra v i u * z j := by
    ext u
    simp [mulVec,dotProduct,only,added,j]
  rw [he]
  exact extra_ok _ _ _ (by simpa using h)

lemma mem_old (i) (j : Fin n) :
    Fin.castAdd 2 j ∈ (added D).part (Fin.castAdd 2 i) ↔ j ∈ D.F i := by simp

private lemma partition : Pairwise fun i j ↦ Disjoint ((added D).part i) ((added D).part j) := by
  intro i j ne
  apply disjoint_left.mpr
  intro e hi hj
  apply ne
  revert hi hj
  induction i using Fin.addCases <;> induction j using Fin.addCases <;>
    induction e using Fin.addCases <;> simp [added]
  · rename_i a b e
    exact fun x y ↦ by_contra fun h ↦ disjoint_left.mp (D.disjoint h) x y
  exact fun x y ↦ x.symm.trans y

lemma correct : System (added D) := by
  refine ⟨⟨fun i ↦ ⟨?_,(total D).submatrix _ _⟩,partition D,
    fun u ↦ ⟨_,own D u⟩⟩,?_,?_⟩
  · refine Fin.addCases ?_ ?_ i
    · intro j
      exact ⟨_,(mem_old D _ _).mpr (D.root_mem j)⟩
    intro j; exact ⟨Fin.natAdd n j,by simp⟩
  · intro e
    refine Fin.addCases ?_ ?_ e
    · intro j
      exact ⟨_,(mem_old D _ _).mpr (which_mem D j)⟩
    intro j
    exact ⟨Fin.natAdd D.roots.card j,by simp⟩
  intro i
  change Condition ((added D).block i) ((added D).coupling i) ((added D).Λ i)
  refine Fin.addCases ?_ ?_ i
  · intro j
    rw [show (added D).Λ (Fin.castAdd 2 j) = up (family D j) by simp [added]]
    exact old_part D j _ (by simp)
  intro j
  rw [show (added D).Λ (Fin.natAdd D.roots.card j) = extraList v j by simp [added]]
  exact new_part D j _ (by simp)

lemma ungrounded (i) : ((added D).Λ i).grounded = false := by
  refine Fin.addCases ?_ ?_ i <;> intro j <;> simp [added,up,extraList]

end threeTerminalsAndTheMinorSet_aux_ground
end GroupOptimization.DeltaModularIP
end
