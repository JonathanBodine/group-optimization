import GroupOptimization.GroupConstrainedIP.Lemmas.Normalization.RowFinish
import GroupOptimization.GroupConstrainedIP.Lemmas.LinearProgrammingAndFiniteIntervals
import GroupOptimization.GroupConstrainedIP.Lemmas.InwardExchange
import Challenges.GroupConstrainedIP.Lemmas.TrialData

noncomputable section

namespace GroupOptimization.GroupConstrainedIP

open Polyhedra Matrix IP GroupSFM GroupSFM.Machine
open scoped Classical

open OrderedRow Circuits

variable {p n k : ℕ}

section

open RowBound Finset

variable {D r : ℕ} {T : Mat ℤ p n} {w : Fin k → OrderedRow n} {b : Vec ℤ p}

open MinorBounds in
/-- On an adapted basis, the cofactor at the omitted support column is the basis
determinant up to sign. Lemma E.2 supplies its common multiple of the circuit. -/
private theorem rowNormalization_aux_expansion {A : Mat ℤ n r} (ha : MinorBounds.Full A)
    {f : Vec ℤ n} (hf : Circuit (kernel Aᵀ) f) (u : Vec ℤ n) :
    content A * (u ⬝ᵥ f).natAbs ≤ MinorBounds.height (prepend A u) * content (prepend A u) := by
  obtain ⟨K,j,hk,hj,hs⟩ := adapted_support ha hf
  have hz := MinorBounds.mem_null.mp hf.2.1
  have hoff : j ∉ Set.range K := by
    rintro ⟨l, rfl⟩
    have he := expand_on_support hk hz hs (Pi.single (K l) 1)
    rw [single_dotProduct,one_mul,← residual_minor _ _ _ hk,raw_zero,zero_mul] at he
    exact mul_ne_zero hk hj he
  let L : Fin (r+1) ↪ Fin n :=
    ⟨Fin.cons j K, Fin.cons_injective_iff.mpr ⟨hoff,MinorBounds.injective_of_det hk⟩⟩
  have hsub : Function.support f ⊆ Set.range L := by
    intro a ha
    by_cases he : a = j
    · exact ⟨0,by simp [L,he]⟩
    obtain ⟨l,rfl⟩ := hs a ha he
    exact ⟨l.succ,by simp [L]⟩
  have hr : (overQ Aᵀ).rank = r := by
    change (overQ A)ᵀ.rank = r
    rw [rank_transpose]
    exact (Distance.columns_rank A).symm.trans ha.dim
  have det (J : Fin r → Fin n) : (Aᵀ.submatrix id J).det = MinorBounds.orderedDet A J :=
    det_transpose (A.submatrix J id)
  have hl : L ∘ (0 : Fin (r+1)).succAbove = K := by ext; simp [L]
  obtain ⟨_,a,ha',hc⟩ := circuitEntries.2 r n Aᵀ hr f hf L 0
    (by simpa [L] using hj) hsub (by rw [hl,det]; exact hk)
  have hc0 := congrArg Int.natAbs (hc 0)
  have hj0 : L 0 = j := by simp [L]
  simp only [signedCofactor,hl,det,hj0,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_neg,
    Int.natAbs_one,one_pow,one_mul,Int.natAbs_natCast] at hc0
  change MinorBounds.magn A K = a.natAbs * content A * (f j).natAbs at hc0
  have hle : content A * (f j).natAbs ≤ MinorBounds.magn A K := by
    rw [hc0,mul_assoc]
    exact Nat.le_mul_of_pos_left _ (Int.natAbs_pos.mpr ha')
  have he := congrArg Int.natAbs (expand_on_support hk hz hs u)
  rw [Int.natAbs_mul,Int.natAbs_mul] at he
  apply Nat.le_of_mul_le_mul_right _ (Int.natAbs_pos.mpr hj)
  rw [mul_right_comm]
  exact (Nat.mul_le_mul_right _ hle).trans
    (he.trans_le (Nat.mul_le_mul_right _ (minor_bound _ _)))

/-- Transfer the minor bound to the divided residual. -/
private theorem rowNormalization_aux_gain (h : Retained T w D) (i : Fin k)
    {f : Vec ℤ n} (hf : Circuit (kernel (frameAt T w i)ᵀ) f) :
    (short h i ⬝ᵥ f).natAbs ≤ D ^ 2 := by
  let A := frameAt T w i
  let K := pivot h i
  let u := (w i).w
  have hk := pivot_ne h i
  have ha : μ (columns A) ≤ D := by unfold A; rw [frame_eq]; exact h.2.2.1 _ _
  have hd : μ (columns (prepend A u)) ≤ D := by
    unfold A u; rw [next_eq]; exact h.2.2.1 _ _
  by_cases hn : raw A K u = 0
  · have he : short h i = 0 := by
      change divided D (raw A K u) = 0
      ext; simp [hn,divided]
    simp [he]
  have ht := row_divisor hk hn hd
  have hv : MinorBounds.Full (prepend A u) := by
    obtain ⟨j,hj⟩ := Function.ne_iff.mp hn
    exact MinorBounds.full_iff.mpr ⟨Fin.cons j K,by rw [← residual_minor _ _ _ hk]; exact hj⟩
  rw [(fullAt h i).mu_eq] at ha
  rw [hv.mu_eq] at hd
  have he := congrArg Int.natAbs (congrArg (fun v ↦ v ⬝ᵥ f) (scale_divided D (raw A K u)))
  rw [smul_dotProduct,smul_eq_mul,raw_eq,MinorBounds.mem_null.mp hf.2.1,dotProduct_zero,
    sub_zero,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_mul] at he
  apply Nat.le_of_mul_le_mul_left _ (divisor_ok D (raw A K u)).1
  change divisor D (raw A K u) * (divided D (raw A K u) ⬝ᵥ f).natAbs ≤ _
  rw [he]
  calc
    _ ≤ D * content A * (u ⬝ᵥ f).natAbs :=
      Nat.mul_le_mul_right _ ((minor_bound A K).trans (Nat.mul_le_mul_right _ ha))
    _ ≤ D * (D * divisor D (raw A K u)) := by
      rw [mul_assoc]
      exact Nat.mul_le_mul_left _ ((rowNormalization_aux_expansion (fullAt h i) hf u).trans
        (Nat.mul_le_mul hd ht))
    _ = _ := by ring

/-- Choose the sign so that some entry can be scaled to one by a positive factor. -/
private def rowNormalization_aux_sign (z : Vec ℤ n) : ℤ :=
  if ∃ a, 0 < z a then 1 else -1

private theorem rowNormalization_aux_cases (z : Vec ℤ n) :
    rowNormalization_aux_sign z = 1 ∨ rowNormalization_aux_sign z = -1 := by
  unfold rowNormalization_aux_sign
  split <;> simp

private def rowNormalization_aux_turn (u : OrderedRow n) : OrderedRow n :=
  let s := rowNormalization_aux_sign u.w
  ⟨s • u.w, s * u.num, u.den, u.pos⟩

private abbrev rowNormalization_aux_rows (b : Vec ℤ p) (h : Retained T w D) (i : Fin k) :=
  rowNormalization_aux_turn (result b h i)

private theorem rowNormalization_aux_bound (b : Vec ℤ p) (h : Retained T w D) (i : Fin k)
    (a : Fin n) : ((rowNormalization_aux_rows b h i).w a).natAbs ≤ D := by
  have he : μ (columns (prepend (frameAt T w i) (w i).w)) ≤ D := by
    rw [next_eq]; exact h.2.2.1 _ _
  have hu : (short h i a).natAbs ≤ D := divided_le (pivot_ne h i) he a
  change ((rowNormalization_aux_sign (short h i) • short h i) a).natAbs ≤ D
  rcases rowNormalization_aux_cases (short h i) with hs|hs <;> simpa [hs] using hu

private theorem rowNormalization_aux_positive (b : Vec ℤ p) (h : Retained T w D)
    (hc : ∃ x, PrefixSolution T b w k x) (i : Fin k) :
    ∃ e, 0 < (rowNormalization_aux_rows b h i).w e := by
  have hn : short h i ≠ 0 := by
    obtain ⟨x,hx⟩ := hc
    let v := Function.update (rhs w).val i ((rhs w).val i + 1)
    obtain ⟨y,hy⟩ := h.2.2.2.mulVec_surjective (Sum.elim (intVec ℚ b) v)
    have hi : PrefixSolution T b w i.val y := by
      refine ⟨funext fun a ↦ congrFun hy (.inl a),fun l hl ↦ ?_⟩
      rw [condition,← Function.update_of_ne (show l ≠ i by omega) ((rhs w).val i + 1) (rhs w).val]
      exact congrFun hy (.inr l)
    have he := (scaled_eq h i ⟨hx.1,fun j _ ↦ hx.2 j j.isLt⟩).mpr (hx.2 i i.isLt)
    intro hz
    have h₁ := (condition i y).mp ((scaled_eq h i hi).mp (by
      rw [← he,hz,show intVec ℚ (0 : Vec ℤ n) = 0 by ext; simp [intVec],
        zero_dotProduct,zero_dotProduct]))
    have h₂ : intVec ℚ (w i).w ⬝ᵥ y = v i := congrFun hy (.inr i)
    simp [v,h₁] at h₂
  change ∃ e, 0 < (rowNormalization_aux_sign (short h i) • short h i) e
  unfold rowNormalization_aux_sign
  split
  next hp => simpa using hp
  next hp =>
    obtain ⟨e,he⟩ := Function.ne_iff.mp hn
    have hn' : ¬ 0 < short h i e := fun h' ↦ hp ⟨e,h'⟩
    exact ⟨e,by simp; exact lt_of_le_of_ne (le_of_not_gt hn') he⟩

private def rowNormalization_aux_unit (c : Vec ℤ n) (e : Fin n) : Vec ℚ n :=
  (c e : ℚ)⁻¹ • intVec ℚ c

/-- A competing clearing multiplier d forces the absolute pivot of the raw
residual to divide d times its content. For d ≤ D the quotient search therefore
includes that content, so the selected multiplier is no larger than d. -/
private theorem rowNormalization_aux_least {x c : Vec ℤ n} {e : Fin n}
    (hc : c = rowNormalization_aux_sign (divided D x) • divided D x)
    (he : 0 < c e) (hu : (c e).natAbs ≤ D) :
    IsLeast {a : ℕ | 0 < a ∧ ∃ z, (a : ℚ) • rowNormalization_aux_unit c e = intVec ℚ z}
      (c e).natAbs ∧ ((c e).natAbs : ℚ) • rowNormalization_aux_unit c e = intVec ℚ c := by
  have he' : (c e : ℚ) ≠ 0 := by exact_mod_cast he.ne'
  have hv : ((c e).natAbs : ℚ) • rowNormalization_aux_unit c e = intVec ℚ c := by
    rw [← Int.cast_natCast,Int.natAbs_of_nonneg he.le,rowNormalization_aux_unit,
      smul_smul,mul_inv_cancel₀ he',one_smul]
  refine ⟨⟨⟨Int.natAbs_pos.mpr he.ne',c,hv⟩,?_⟩,hv⟩
  rintro d ⟨hd,z,hz⟩
  by_cases hl : d ≤ D
  · have scale (a : Fin n) : (x a).natAbs = divisor D x * (c a).natAbs := by
      have h := congrArg Int.natAbs (congrFun (scale_divided D x) a)
      simp only [Pi.smul_apply,smul_eq_mul,Int.natAbs_mul,Int.natAbs_natCast] at h
      rcases rowNormalization_aux_cases (divided D x) with hs|hs <;> simp [hc,hs,h]
    let g := univ.gcd fun a ↦ (x a).natAbs
    have hm := (divisor_ok D x).1
    have hx : x e ≠ 0 := Int.natAbs_ne_zero.mp (by
      rw [scale]; exact mul_ne_zero hm.ne' (Int.natAbs_ne_zero.mpr he.ne'))
    have hgp : 0 < g := Nat.pos_of_ne_zero fun hg ↦
      hx (Int.natAbs_eq_zero.mp (gcd_eq_zero_iff.mp hg _ (mem_univ e)))
    have mul : (x e).natAbs ∣ d*g := by
      unfold g
      rw [← show normalize d = d by simp,← Finset.gcd_mul_left]
      apply Finset.dvd_gcd
      intro a _
      have h := congrFun hz a
      change (d : ℚ) * ((c e : ℚ)⁻¹ * (c a : ℚ)) = (z a : ℚ) at h
      have eq : (d : ℤ) * c a = c e * z a := by
        have : (d : ℚ) * (c a : ℚ) = (c e : ℚ) * (z a : ℚ) := by rw [← h]; field_simp
        exact_mod_cast this
      have hh := congrArg Int.natAbs eq
      simp only [Int.natAbs_mul,Int.natAbs_natCast] at hh
      refine ⟨(z a).natAbs,?_⟩
      rw [scale,scale,mul_left_comm,hh,mul_assoc]
    have hle := Nat.le_of_dvd (Nat.mul_pos hd hgp) mul
    have hg := divisor_large (D := D) (t := g) ⟨hgp,fun a ↦
      Int.natCast_dvd.mpr (gcd_dvd (mem_univ a))⟩ hx (hle.trans (Nat.mul_le_mul_right _ hl))
    apply Nat.le_of_mul_le_mul_left _ hm
    rw [← scale,mul_comm _ d]
    exact hle.trans (Nat.mul_le_mul_left _ hg)
  exact hu.trans (le_of_not_ge hl)

private theorem rowNormalization_aux_basis (h : Retained T w D) (i : Fin k) :
    let M := overQ (H T w i.val i.isLt.le)
    LinearIndependent ℚ (M.col ∘ pivot h i) ∧ M.rank = p + i.val := by
  intro M
  constructor
  · let g : Fin (p + i.val) → Fin p ⊕ Fin i.val := finSumFinEquiv.symm
    apply LinearIndependent.of_comp (LinearMap.funLeft ℚ ℚ g)
    have eq : (LinearMap.funLeft ℚ ℚ g) ∘ (M.col ∘ pivot h i) =
        overQ (frameAt T w i) ∘ pivot h i := by
      funext l j
      change M (g j) (pivot h i l) = overQ (frameAt T w i) (pivot h i l) j
      cases j using Fin.addCases with
      | left j => simp [g,M,H,frameAt,overQ]
      | right j => simp [g,M,H,frameAt,overQ]
    rw [eq]
    exact (Greedy.order_spec _ _ (rankAt h i)).2
  have hr := (fullAt h i).dim
  rw [frame_eq,Distance.columns_rank] at hr
  exact (rank_transpose M).symm.trans hr

/-- The same pivot is used on both branches. Integrality of its scaled target
is exactly the divisibility test on the computed numerator and denominator. -/
private theorem rowNormalization_aux_certificate (h : Retained T w D)
    (hc : ∃ x, PrefixSolution T b w k x) (i : Fin k) :
    ∃ y t, Trial.RowPivot T b w i y t ∧
      (denom h i ∣ numer b h i → Trial.Normalize y t D (rowNormalization_aux_rows b h i)) ∧
      ((∃ u, Trial.Normalize y t D u) → denom h i ∣ numer b h i) := by
  let s := rowNormalization_aux_sign (short h i)
  let c := (rowNormalization_aux_rows b h i).w
  obtain ⟨e,he⟩ : ∃ e, 0 < c e := rowNormalization_aux_positive b h hc i
  have he' : (c e : ℚ) ≠ 0 := by exact_mod_cast he.ne'
  have hs : (s : ℚ) ≠ 0 := by
    rcases rowNormalization_aux_cases (short h i) with h'|h' <;> simp [s,h']
  let a := s * numer b h i
  let t := (c e : ℚ)⁻¹ * ((a : ℚ) / (denom h i : ℚ))
  have hd : (denom h i : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (denom_ne h i)
  have hb : ∀ j, (c j).natAbs ≤ D := rowNormalization_aux_bound b h i
  have hp : Trial.RowPivot T b w i (rowNormalization_aux_unit c e) t := by
    refine ⟨?_,⟨e,inv_mul_cancel₀ he'⟩,fun x hx ↦ ?_⟩
    · obtain ⟨hi,hr⟩ := rowNormalization_aux_basis h i
      refine ⟨univ.image (pivot h i),?_,?_,?_⟩
      · rw [card_image_of_injective _ (Function.Injective.of_comp hi.injective),
          card_univ,Fintype.card_fin,hr]
      · rw [coe_image,coe_univ,Set.image_univ]
        exact (linearIndepOn_range_iff (Function.Injective.of_comp hi.injective) _).mpr hi
      intro j hj
      obtain ⟨l,_,rfl⟩ := mem_image.mp hj
      change rowNormalization_aux_unit (s • short h i) e (pivot h i l) = 0
      simp [rowNormalization_aux_unit,intVec,short,divided,raw_zero]
    have ec : intVec ℚ c = (s : ℚ) • intVec ℚ (short h i) := by
      change intVec ℚ (s • short h i) = _
      ext; simp [intVec]
    unfold rowNormalization_aux_unit t a
    rw [smul_dotProduct,smul_eq_mul,mul_right_inj' (inv_ne_zero he'),eq_div_iff hd,ec,
      smul_dotProduct,smul_eq_mul,Int.cast_mul,mul_assoc,mul_right_inj' hs,mul_comm,
      scaled_eq h i hx]
    constructor
    · intro hi
      refine ⟨hx.1,fun j hj ↦ ?_⟩
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt|heq
      · exact hx.2 j hlt
      rw [Fin.ext heq]
      exact hi
    exact fun hy ↦ hy.2 i (Nat.lt_succ_self _)
  obtain ⟨hm,hv⟩ := rowNormalization_aux_least
    (D := D) (x := raw (frameAt T w i) (pivot h i) (w i).w) (c := c) rfl he (hb e)
  have ht : ((c e).natAbs : ℚ) * t = (a : ℚ) / (denom h i : ℚ) := by
    unfold t
    rw [← Int.cast_natCast,Int.natAbs_of_nonneg he.le,← mul_assoc,mul_inv_cancel₀ he',one_mul]
  refine ⟨_,_,hp,fun ok ↦ ⟨_,hm,hb e,hv,hb,rfl,?_⟩,?_⟩
  · rw [ht,div_eq_iff hd]
    change (a : ℚ) = ((s * (numer b h i / denom h i) : ℤ) : ℚ) * (denom h i : ℚ)
    exact_mod_cast (show a = s * (numer b h i / denom h i) * denom h i by
      rw [mul_assoc,Int.ediv_mul_cancel ok])
  rintro ⟨u,d,hm',_,_,_,_,ht'⟩
  have eq : d = (c e).natAbs := hm'.unique hm
  rw [eq,ht,div_eq_iff hd,mul_comm] at ht'
  have hdiv : denom h i ∣ a := ⟨u.num,by exact_mod_cast ht'⟩
  rcases rowNormalization_aux_cases (short h i) with h'|h' <;> simpa [a,s,h'] using hdiv

private theorem rowNormalization_aux_spaces (b : Vec ℤ p) (h : Retained T w D)
    (j : ℕ) (hj : j ≤ k) :
    columns (H T w j hj)ᵀ = columns (H T (rowNormalization_aux_rows b h) j hj)ᵀ := by
  rw [spans (v := result b h) h (fun _ ↦ rfl) j hj]
  have eq (U : Submodule ℝ (Vec ℝ n)) :
      columns (H T (result b h) j hj)ᵀ ≤ U ↔
      columns (H T (rowNormalization_aux_rows b h) j hj)ᵀ ≤ U := by
    rw [prefix_le,prefix_le]
    refine and_congr_right fun _ ↦ forall_congr' fun i ↦ forall_congr' fun _ ↦ ?_
    have neg (x : Vec ℤ n) : MinorBounds.realVec (-x) = -MinorBounds.realVec x := by
      ext; simp [MinorBounds.realVec]
    rcases rowNormalization_aux_cases (result b h i).w with hs|hs <;>
      simp [rowNormalization_aux_rows,rowNormalization_aux_turn,hs,neg]
  exact le_antisymm ((eq _).mpr le_rfl) ((eq _).mp le_rfl)

private theorem rowNormalization_aux_preserves (h : Retained T w D) (hi : integral b h)
    (j : ℕ) (hj : j ≤ k) (x : Vec ℚ n) :
    PrefixSolution T b w j x ↔ PrefixSolution T b (rowNormalization_aux_rows b h) j x := by
  rw [preserves h hi j hj]
  refine and_congr_right fun _ ↦ forall_congr' fun i ↦ forall_congr' fun _ ↦ ?_
  have neg (u : Vec ℤ n) : intVec ℚ (-u) = -intVec ℚ u := by ext; simp [intVec]
  rcases rowNormalization_aux_cases (result b h i).w with hs|hs <;>
    simp [rowNormalization_aux_rows,rowNormalization_aux_turn,hs,neg,neg_dotProduct]

private theorem rowNormalization_aux_normal (b : Vec ℤ p) (h : Retained T w D) :
    Normalized T (rowNormalization_aux_rows b h) D := by
  refine ⟨⟨h.1,h.2.1,?_,?_⟩,fun i ↦ ⟨rfl,rowNormalization_aux_bound b h i,fun f hf ↦ ?_⟩⟩
  · intro j hj
    rw [← rowNormalization_aux_spaces b h j hj]
    exact h.2.2.1 _ _
  · rw [indep_iff,← rowNormalization_aux_spaces b h,← indep_iff]
    exact h.2.2.2
  rw [← orthRows,← rowNormalization_aux_spaces b h,← frame_eq _ _ i,
    ← transpose_transpose (frameAt T w i),orthRows] at hf
  change ((rowNormalization_aux_sign (short h i) • short h i) ⬝ᵥ f).natAbs ≤ D^2
  rcases rowNormalization_aux_cases (short h i) with hs|hs <;>
    simpa [hs,neg_dotProduct] using rowNormalization_aux_gain h i hf

private theorem rowNormalization_aux_turnCode {Ω : Type*} {E : Env Ω} {N : Ω → ℕ}
    {u : ∀ a, OrderedRow (N a)} (hu : SP E (fun a ↦ (u a).input)) :
    SP E (fun a ↦ (rowNormalization_aux_turn (u a)).input) := by
  have hz : SP E (fun a ↦ .heights (u a).w) := hu.fst
  have hp := hz.len.any (R := fun a i ↦ 0 < (u a).w i) fun F l hi ↦
    (Run.zeroQ F |>.congr (y := fun _ ↦ .rat (↑(0 : ℤ))) fun _ ↦ by simp).ltZ
      ((hz.pull l).entry hi)
  have hs : SP E (fun a ↦ .rat (rowNormalization_aux_sign (u a).w)) :=
    (hp.ite (Run.oneQ E) (Run.oneQ E).negQ).congr fun _ ↦ by
      unfold rowNormalization_aux_sign; split_ifs <;> simp
  have hn : SP E (fun a ↦ .rat (rowNormalization_aux_sign (u a).w * (u a).num : ℤ)) :=
    (hs.mulQ hu.snd.fst).congr fun _ ↦ by simp
  exact (hs.timesHeights hz).both (hn.both hu.snd.snd)

private def rowNormalization_aux_answer (b : Vec ℤ p) (h : Retained T w D) : Value :=
  if integral b h then withResult (.vec k fun i ↦ (rowNormalization_aux_rows b h i).input)
  else noResult

/-- Keep the divisibility bit from the residual computation and orient the
returned integral equations before assembling the vector of rows. -/
private theorem rowNormalization_aux_program {Ω : Type*} {E : Env Ω} {P N : Ω → ℕ}
    {A : ∀ u, Mat ℤ (P u) (N u)} {b : ∀ u, Vec ℤ (P u)}
    {W : ∀ u, Fin k → OrderedRow (N u)}
    (hs : ∀ u, E.oracle u = silent)
    (ha : SP E (fun u ↦ data (A u) (b u) (W u)))
    (hr : ∀ u, Retained (A u) (W u) D) :
    ISP E (fun u ↦ rowNormalization_aux_answer (b u) (hr u)) := by
  have tab : ISP E (fun u ↦ .vec k (entry (b u) (hr u))) := by
    refine (ha.snd.snd.len.integer hs).vec fun _ l hi ↦ ?_
    exact oneRow (Ω := Steps (fun _ : Ω ↦ k)) (D := D) (k := k)
      (A := fun j ↦ A j.1) (b := fun j ↦ b j.1) (W := fun j ↦ W j.1) (i := fun j ↦ j.2)
      (l.silent hs) (ha.pull l) (fun j ↦ hr j.1) hi
  refine tab.share hs fun U l ht ↦ ?_
  have ok : SP U (fun u ↦ .bit (decide (integral (b u) (hr u)))) := by
    refine ht.len.all (R := fun u i ↦ denom (hr u) i ∣ numer (b u) (hr u) i) ?_
    exact fun _ r hi ↦ ((ht.pull r).get (i := fun j ↦ j.2) hi).fst
  have rows : SP U (fun u ↦ .vec k fun i ↦ (rowNormalization_aux_rows (b u) (hr u) i).input) := by
    refine ht.len.vec fun F r hi ↦ ?_
    exact rowNormalization_aux_turnCode (E := F) (N := fun j ↦ N j.1)
      (u := fun j ↦ result (b j.1) (hr j.1) j.2)
      ((ht.pull r).get (i := fun j ↦ j.2) hi).snd
  exact (ok.ite ((Run.yes U).both rows) ((Run.no U).both (Run.no U))).integer (l.silent hs)

open RowBound.Task in
private theorem rowNormalization_aux_assembled :
    ∃ q, Seed.Integral.Runs (@env k D).N env.pre src q
      (fun I ↦ rowNormalization_aux_answer I.b I.retained) := by
  by_cases hk : k = 0
  · subst k
    have he : (fun I : RowBound.Task 0 D ↦ rowNormalization_aux_answer I.b I.retained) = out := by
      funext I
      have h : integral I.b I.retained := fun i ↦ Fin.elim0 i
      rw [rowNormalization_aux_answer,out,answer,ite_eq_left h,ite_eq_left h]
      exact congrArg withResult (Value.vec_eq rfl fun i ↦ Fin.elim0 i)
    rw [he]
    exact assembled
  have fit : Seed.Integral.Fits (@env k D).N env.pre src := ⟨env.words,env.width⟩
  have rows := fit.second.comp fit.second.out.second
  have same := fit.first.pair fit.second
  have padded := same.pair (rows.pair same)
  have start := padded.comp (Seed.Integral.start (fun _ ↦ Nat.pos_of_ne_zero hk) padded.out)
  have unit := (start.comp start.out.first).pair same
  obtain ⟨_,prep⟩ := Seed.Integral.discrete (fun _ ↦ rfl) (@prepared k D (Nat.pos_of_ne_zero hk))
  have run := rowNormalization_aux_program (E := @env k D) (A := fun I ↦ I.T)
    (b := fun I ↦ I.b) (W := fun I ↦ I.w) (fun _ ↦ rfl) (Run.arg _) (fun I ↦ I.retained)
  obtain ⟨_,solve⟩ := Seed.Integral.simulated run
  exact ⟨_,unit.comp (prep.comp solve)⟩

end

/-- Claim 10.A (Row normalization). In the proof of Theorem 10.1 assume rational consistency
and independent retained equations. Report integer inconsistency or give rows with integral
targets, entries of magnitude at most D and changes of magnitude at most D² on circuits
of the preceding kernel. Preserve the row space and solution set of every prefix.
Appendix G.1 clears a basis and scales a pivot to one before taking the least clearing
multiplier. The witnesses describe the computation without adding output fields. -/
theorem rowNormalization :
    ∀ k D : ℕ, ∃ (q : ICode) (d e : ℕ), ∀ (p n : ℕ) (T : Mat ℤ p n) (b : Vec ℤ p)
      (w : Fin k → OrderedRow n), Retained T w D → (∃ x, PrefixSolution T b w k x) →
      let input := Value.pair (.pair (.idx n) (.integerMatrix T))
        (.pair (.integerVector b) (.vec k fun i ↦ (w i).input))
      Runs q d e (p+n+k) input fun out ↦
        (out = noResult ∧ (∀ x, ¬PrefixSolution T b w k (intVec ℚ x)) ∧
          ∃ i y t, Trial.RowPivot T b w i y t ∧ ¬∃ row, Trial.Normalize y t D row) ∨
        ∃ v : Fin k → OrderedRow n, out = withResult (.vec k fun i ↦ (v i).input) ∧
          (∀ i, ∃ y t, Trial.RowPivot T b w i y t ∧ Trial.Normalize y t D (v i)) ∧
          Normalized T v D ∧
          ∀ j (hj : j ≤ k),
            -- Preserve the row space of this prefix.
            columns (H T w j hj)ᵀ = columns (H T v j hj)ᵀ ∧
            -- Preserve its entire solution set.
            (∀ x, PrefixSolution T b w j x ↔ PrefixSolution T b v j x) := by
  intro k D
  obtain ⟨q,t,he,ht,e,hb⟩ := @rowNormalization_aux_assembled k D
  obtain ⟨d,hd⟩ := ht.bound
  refine ⟨q,d,e,?_⟩
  intro p n T b w h hc
  let I : RowBound.Task k D := ⟨p,n,T,b,w,h⟩
  refine ⟨t I,rowNormalization_aux_answer b h,he I,(Seed.Integral.noCalls (he I)).1,?_,?_,?_⟩
  · rw [one_mul]; exact hd I
  · rw [one_mul]; exact hb I I.src.width le_rfl
  unfold rowNormalization_aux_answer
  split
  · rename_i hi
    refine .inr ⟨rowNormalization_aux_rows b h,rfl,?_,rowNormalization_aux_normal b h,
      fun j hj ↦ ⟨rowNormalization_aux_spaces b h j hj,rowNormalization_aux_preserves h hi j hj⟩⟩
    intro i
    obtain ⟨y,t,hp,ok,_⟩ := rowNormalization_aux_certificate h hc i
    exact ⟨y,t,hp,ok (hi i)⟩
  · rename_i hi
    refine .inl ⟨rfl,fun _ hx ↦ hi (RowBound.required h hx),?_⟩
    obtain ⟨i,hn⟩ := not_forall.mp hi
    obtain ⟨y,t,hp,_,need⟩ := rowNormalization_aux_certificate h hc i
    exact ⟨i,y,t,hp,mt need hn⟩

/-- Lemma 10.2 (Conformal length). For every nonnegative conformal circuit expansion
of a Graver vector in a normalized prefix, (G.1) bounds the sum of the coefficients.
It also bounds the change on the next row after multiplication by D². -/
theorem conformalLength :
    Computable (fun z : ℕ × ℕ ↦ Λ z.1 z.2) ∧
    ∀ (p n k D : ℕ) (T : Mat ℤ p n) (w : Fin k → OrderedRow n), Normalized T w D →
      (∀ j (hj : j ≤ k), LengthBound (H T w j hj) (Λ D j)) ∧
      ∀ i : Fin k, ∀ h, Graver (H T w i.val i.isLt.le) h →
        ((w i).w ⬝ᵥ h).natAbs ≤ D^2 * Λ D i.val := by
  refine ⟨Stages.computable_length,fun p n k D T w hw ↦ ?_⟩
  have hl := fun j hj ↦ Stages.length_of_detection hw.1.1 (Stages.detection hw j hj)
  refine ⟨hl,fun i h hh ↦ ?_⟩
  have hg := Stages.gain hw i (hl _ i.isLt.le) h (Stages.graver_iff.mp hh)
  rw [← Int.natCast_natAbs] at hg
  exact Int.ofNat_le.mp hg

/-- Section 10.2.1. X at stage i.val precedes paper step i.val + 1.
Use real coordinates for convex combinations. -/
def Levels (I : Center.Data) (w : Fin k → OrderedRow I.n) (M : Fin k → ℕ) (i : Fin k) :=
  {x : Vec ℝ I.n | ∃ z, x = intVec ℝ z ∧ I.problem.Feasible z ∧
    ∀ j, if j < i then (w j).w ⬝ᵥ z = (w j).num
         else (w j).w ⬝ᵥ z ≡ (w j).num [ZMOD (M j : ℤ)]}

namespace Stages
open Activity Finset

variable {I : Center.Data} {w : Fin k → OrderedRow I.n} {M : Fin k → ℕ} {D : ℕ}

def priorRows (I : Center.Data) (w : Fin k → OrderedRow I.n) (i : Fin k) :=
  {x | I.sys.Contains x ∧ ∀ j, j < i → (w j).w ⬝ᵥ x = (w j).num}

theorem prior_moves (i : Fin k) :
    Movable (priorRows I w i) (moves (H I.sys.T w i.val i.isLt.le)) := by
  constructor
  · rintro x y ⟨⟨hx,_⟩,ex⟩ ⟨⟨hy,_⟩,ey⟩
    rw [mem_prefix]
    exact ⟨by rw [mulVec_sub,hx,hy,sub_self],fun j hj ↦ by
      rw [dotProduct_sub,ex j hj,ey j hj,sub_self]⟩
  · rintro x y d ⟨⟨hx,lx,ux⟩,ex⟩ ⟨⟨hy,ly,uy⟩,ey⟩ hd hc
    obtain ⟨hk,he⟩ := mem_prefix.mp hd
    refine ⟨⟨by rw [mulVec_add,hk,hx,add_zero],fun a t h ↦ ?_,fun a t h ↦ ?_⟩,
      fun j hj ↦ by rw [dotProduct_add,ex j hj,he j hj,add_zero]⟩
    · have := lx a t h
      have := ly a t h
      have := hc a
      simp only [Pi.add_apply,Pi.sub_apply] at *
      omega
    · have := ux a t h
      have := uy a t h
      have := hc a
      simp only [Pi.add_apply,Pi.sub_apply] at *
      omega

theorem split_moves (hw : Normalized I.sys.T w D) (i : Fin k) :
    Splits (moves (H I.sys.T w i.val i.isLt.le)) {(w i).w} (D^2 * Λ D i.val) := by
  intro z hz
  obtain ⟨r,v,hv,ha⟩ := decomposition hz
  refine ⟨r,v,hv.total,fun j ↦ ⟨hv.mem j,hv.sign j,?_⟩⟩
  rintro a ha'
  obtain rfl : a = (w i).w := ha'
  by_cases h : v j = 0
  · simp [h]; positivity
  have hg := (conformalLength.2 _ _ _ _ _ _ hw).2 i _ (graver_iff.mpr (ha j h))
  exact (Int.natCast_natAbs _).symm.le.trans (Int.ofNat_le.mpr hg)

def points (I : Center.Data) (w : Fin k → OrderedRow I.n) (M : Fin k → ℕ) (i : Fin k) :=
  {z | I.problem.Feasible z ∧ ∀ j, if j < i then (w j).w ⬝ᵥ z = (w j).num
         else (w j).w ⬝ᵥ z ≡ (w j).num [ZMOD (M j : ℤ)]}

theorem finite_points (h : ∀ a, (I.sys.lower a).isSome ∧ (I.sys.upper a).isSome)
    (i : Fin k) : (points I w M i).Finite := by
  choose l hl using fun a ↦ Option.isSome_iff_exists.mp (h a).1
  choose u hu using fun a ↦ Option.isSome_iff_exists.mp (h a).2
  apply (Set.Finite.pi' fun a ↦ Set.finite_Icc (l a) (u a)).subset
  exact fun x hx a ↦ ⟨hx.1.1.2.1 a _ (hl a),hx.1.1.2.2 a _ (hu a)⟩

theorem label_order (I : Center.Data) : Fintype.card I.L.G = I.L.m :=
  (Fintype.card_congr I.L.e).symm.trans (Fintype.card_fin _)

theorem mod_pos (hw : Normalized I.sys.T w D) (hm : Moduli D I.L.m M) (i : Fin k) :
    0 < M i := by
  have ht : 0 < I.L.m := (label_order I) ▸ Fintype.card_pos
  induction i using WellFounded.induction (wellFounded_gt (α := Fin k)) with
  | h i ih =>
    rw [hm i]
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos ht
      (prod_pos (fun j hj ↦ ih j (mem_filter.mp hj).2))) (pow_pos hw.1.2.1 _))
      (positive_length _ _)) (Nat.factorial_pos _)

abbrev TailGroup (I : Center.Data) (i : Fin k) (M : Fin k → ℕ) :=
  I.L.G × ((j : {j // i < j}) → ZMod (M j.val))

def tailMap (I : Center.Data) (w : Fin k → OrderedRow I.n) (M : Fin k → ℕ) (i : Fin k) :
    Vec ℤ I.n →+ TailGroup I i M where
  toFun x := (evaluate I.L.γ x,fun j ↦ ((w j.val).w ⬝ᵥ x : ℤ))
  map_zero' := by ext <;> simp [evaluate]
  map_add' := by
    intro x y
    ext <;> simp [evaluate,add_smul,Finset.sum_add_distrib,dotProduct_add]

theorem level_exchange (hw : Normalized I.sys.T w D) (hm : Moduli D I.L.m M) (i : Fin k) :
    Exchange (points I w M i) (w i).w (M i) := by
  let _ : ∀ j, NeZero (M j) := fun j ↦ ⟨(mod_pos hw hm j).ne'⟩
  let G := TailGroup I i M
  let f := tailMap I w M i
  let r : G := (I.L.r,fun j ↦ (w j.val).num)
  let Y := Activity.restrict (priorRows I w i) f r
  have he : Exchange Y (w i).w (M i) := by
    have hsplit := (split_moves hw i).labels f
    have hex := exchange ((prior_moves i).restrict f r) hsplit (w := (w i).w) rfl
    have eq : modulus (Fintype.card G * (D^2 * Λ D i.val)) = M i := by
      have hc : Fintype.card G = I.L.m * (∏ j with i < j, M j) := by
        unfold G TailGroup
        rw [Fintype.card_prod,label_order,Fintype.card_pi]
        simpa only [ZMod.card] using congrArg (I.L.m * ·)
          (Finset.prod_subtype (univ.filter (i < ·)) (p := fun j ↦ i < j)
            (fun j ↦ by simp) M).symm
      have hp : 0 < Fintype.card G * (D^2 * Λ D i.val) :=
        Nat.mul_pos Fintype.card_pos (Nat.mul_pos (pow_pos hw.1.2.1 _) (positive_length _ _))
      rw [modulus,max_eq_right hp,hc,hm i,← mul_assoc]
    rw [← eq]
    exact hex
  have iff_mem (x : Vec ℤ I.n) : x ∈ points I w M i ↔ x ∈ Y ∧
      rowMap (w i).w x ≡ (w i).num [ZMOD (M i : ℤ)] := by
    constructor
    · rintro ⟨⟨hx,hγ⟩,hj⟩
      refine ⟨⟨⟨hx,fun j h ↦ by simpa [h] using hj j⟩,Prod.ext hγ ?_⟩,?_⟩
      · funext j
        apply (ZMod.intCast_eq_intCast_iff _ _ (M j.val)).mpr
        simpa [not_lt_of_ge j.property.le] using hj j.val
      · simpa [evaluate_int] using hj i
    rintro ⟨⟨⟨hx,hj⟩,he⟩,hi⟩
    refine ⟨⟨hx,congrArg Prod.fst he⟩,fun j ↦ ?_⟩
    split
    · exact hj _ ‹_›
    next hn =>
      rcases (le_of_not_gt hn).eq_or_lt with rfl | h
      · exact hi
      exact (ZMod.intCast_eq_intCast_iff _ _ _).mp
        (congrFun (congrArg Prod.snd he) ⟨j,h⟩)
  intro x y hx hy hxy
  obtain ⟨hx,ax⟩ := (iff_mem x).mp hx
  obtain ⟨hy,ay⟩ := (iff_mem y).mp hy
  obtain ⟨u,hu,v,hv,he,ha,hb⟩ := he hx hy hxy
  refine ⟨u,(iff_mem u).mpr ⟨hu,?_⟩,v,(iff_mem v).mpr ⟨hv,?_⟩,he,ha,hb⟩
  · rw [ha,← ZMod.intCast_eq_intCast_iff]
    simpa using (ZMod.intCast_eq_intCast_iff _ _ _).mpr ax
  · rw [hb,← ZMod.intCast_eq_intCast_iff]
    simpa using (ZMod.intCast_eq_intCast_iff _ _ _).mpr ay

end Stages

/-- Lemma 10.3 (Interpolation). In a finite box a combination at an admissible level can be
formed entirely from points on that level. -/
theorem interpolation :
    ∀ (I : Center.Data) (D : ℕ) (w : Fin k → OrderedRow I.n) (M : Fin k → ℕ),
      (∀ a, (I.sys.lower a).isSome ∧ (I.sys.upper a).isSome) →
      Normalized I.sys.T w D → Moduli D I.L.m M →
      ∀ (i : Fin k) (t : ℤ), t ≡ (w i).num [ZMOD (M i : ℤ)] →
        let X := Levels I w M i
        let s := fun x ↦ intVec ℝ (w i).w ⬝ᵥ x
        ∀ x ∈ convexHull ℝ X, s x = t → x ∈ convexHull ℝ {z ∈ X | s z = t} := by
  intro I D w M h hw hm i t ht X s x hx he
  have eq : X = intVec ℝ '' Stages.points I w M i := by
    ext y
    simp only [X,Levels,Stages.points,Set.mem_ofPred_eq,Set.mem_image]
    exact ⟨fun ⟨a,ha,hh⟩ ↦ ⟨a,hh,ha.symm⟩,fun ⟨a,hh,ha⟩ ↦ ⟨a,ha.symm,hh⟩⟩
  rw [eq] at hx ⊢
  refine (Stages.level_exchange hw hm i).slice (Stages.mod_pos hw hm i) ?_
    (Stages.finite_points h i) hx he
  intro y hy
  have ha : (w i).w ⬝ᵥ y ≡ (w i).num [ZMOD (M i : ℤ)] := by simpa using hy.2 i
  exact Int.modEq_iff_dvd.mp (ht.trans ha.symm)

end GroupOptimization.GroupConstrainedIP
