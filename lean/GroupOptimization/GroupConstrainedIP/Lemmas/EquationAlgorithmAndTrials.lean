import GroupOptimization.GroupConstrainedIP.Programs.EquationPrograms

noncomputable section

namespace GroupOptimization.GroupConstrainedIP

open Polyhedra Matrix IP GroupSFM GroupSFM.Machine
open scoped Classical

open OrderedRow

variable {p n k : ℕ}

/-- Before Claim G.A, rⱼ(h) for A = Hⱼ counts the largest number of nonzero
nonnegative integral kernel summands of h. For h ≥ 0 each summand contributes
at least one to the sum of its coordinates, so the maximum is finite. -/
def summandCount {ι : Type} (A : Matrix ι (Fin n) ℤ) (h : Vec ℤ n) : ℕ :=
  sSup {r | ∃ v : Fin r → Vec ℤ n, (∑ i, v i) = h ∧
    ∀ i, 0 ≤ v i ∧ v i ≠ 0 ∧ A *ᵥ v i = 0}

namespace Stages

open Finset

variable {ι : Type} {A : Matrix ι (Fin n) ℤ} {h : Vec ℤ n}

private theorem parts_of_sum {r : ℕ} {v : Fin r → Vec ℤ n} (hs : (∑ i, v i) = h)
    (hv : ∀ i, 0 ≤ v i ∧ v i ≠ 0 ∧ A *ᵥ v i = 0) :
    Parts (moves A) h v ∧ terms v = r := by
  refine ⟨⟨hs,fun i ↦ (hv i).2.2,fun i j ↦ ?_⟩,?_⟩
  · refine ⟨(min_le_left _ _).trans ((hv i).1 j),le_trans ?_ (le_max_right _ _)⟩
    rw [← hs,Finset.sum_apply]
    exact single_le_sum (f := fun i ↦ v i j) (fun i _ ↦ (hv i).1 j) (mem_univ i)
  · simp [terms,unit,fun i ↦ (hv i).2.1]

theorem count_le {L : ℕ} (hb : Budget (moves A) h L) : summandCount A h ≤ L := by
  apply csSup_le'
  rintro r ⟨v,hs,hv⟩
  obtain ⟨hp,he⟩ := parts_of_sum hs hv
  exact he ▸ hb r v hp

theorem count_budget (hh : 0 ≤ h) : Budget (moves A) h (summandCount A h) := by
  intro r v hv
  unfold summandCount
  apply le_csSup
  · refine ⟨weight h univ,?_⟩
    rintro r ⟨v,hs,hv⟩
    obtain ⟨hp,he⟩ := parts_of_sum hs hv
    exact he ▸ hp.le
  let S := univ.filter fun i ↦ v i ≠ 0
  have he : terms v = S.card := by
    simp [terms,S,card_filter,unit,ite_not]
  rw [he]
  let e := S.equivFin.symm
  refine ⟨fun i ↦ v (e i),?_,fun i ↦ ⟨fun j ↦ ?_,(mem_filter.mp (e i).property).2,hv.mem _⟩⟩
  · rw [← hv.total,← sum_filter_ne_zero (f := v)]
    exact (Fintype.sum_equiv e _ (fun i : S ↦ v i) (fun _ ↦ rfl)).trans
      (sum_subtype S (fun _ ↦ Iff.rfl) v).symm
  · have hb := (hv.sign (e i) j).1
    rw [min_eq_left (show 0 ≤ h j from hh j)] at hb
    exact hb

end Stages

/-- Claim G.A (Earlier stages). In the proof of Lemma 10.2 work in the nonnegative orthant,
with h in the new kernel and the length bounds known through the preceding stage.
Then r_{j−1}(h) ≤ (2D²Λ_{j−1}+1)r_j(h). -/
theorem earlierStages :
    ∀ (D : ℕ) (T : Mat ℤ p n) (w : Fin k → OrderedRow n), Normalized T w D →
      ∀ (i : Fin k) (h : Vec ℤ n), 0 ≤ h →
        let j := i.val + 1
        let previous := H T w i.val i.isLt.le
        let current := H T w j i.isLt
        (∀ r (hr : r < j), LengthBound (H T w r (hr.le.trans i.isLt)) (Λ D r)) →
        current *ᵥ h = 0 → summandCount previous h ≤
          (2 * D^2 * Λ D (j-1) + 1) * summandCount current h := by
  intro D T w hw i h hh j previous current _ hc
  have hg : Stages.Gain (Stages.moves previous) (w i).w (D^2 * Λ D i.val) := by
    intro z hz
    rw [← Int.natCast_natAbs]
    exact Int.ofNat_le.mpr ((conformalLength.2 _ _ _ _ _ _ hw).2 i z (Stages.graver_iff.mpr hz))
  have he := Stages.next_kernel T w i
  have hm : h ∈ Stages.moves current := hc
  have hs : Stages.Budget (Stages.moves current) h (summandCount current h) :=
    Stages.count_budget hh
  unfold current j at hm hs
  rw [he] at hm
  rw [he] at hs
  have ha := Stages.count_le (hg.earlier hm hs)
  simpa only [j,previous,current,Nat.succ_sub_one,← mul_assoc] using ha

/-- Claim G.B (Enforcing the rows). In the proof of Lemma 10.2 assume h is nonnegative
in the normalized stage-j kernel. Deleting coordinates of total h-weight at most
(Λ_j − 1)r_j(h) enforces the added rows on the remaining nonnegative subvectors. -/
theorem enforcingRows :
    ∀ (D : ℕ) (T : Mat ℤ p n) (w : Fin k → OrderedRow n), Normalized T w D →
      ∀ j (hj : j ≤ k) (h : Vec ℤ n), 0 ≤ h →
        let A := H T w j hj
        A *ᵥ h = 0 → ∃ S : Finset (Fin n),
          (∑ a ∈ S, (h a).toNat) ≤ (Λ D j - 1) * summandCount A h ∧
          ∀ y, 0 ≤ y → y ≤ h → T *ᵥ y = 0 → (∀ a ∈ S, y a = 0) → A *ᵥ y = 0 := by
  intro D T w hw j hj h hh
  have length := (conformalLength.2 _ _ _ _ _ _ hw).1
  induction j with
  | zero =>
    intro A _
    exact ⟨∅,by simp,fun y _ _ ht _ ↦
      Stages.mem_prefix.mpr ⟨ht,fun i hi ↦ False.elim (Nat.not_lt_zero _ hi)⟩⟩
  | succ j ih =>
    intro A hk
    let i : Fin k := ⟨j,hj⟩
    let B := H T w j i.isLt.le
    let r := summandCount B h
    let a := D^2 * Λ D j
    have hprev : h ∈ Stages.moves B := by
      have hcur : h ∈ Stages.moves (H T w (i.val+1) i.isLt) := hk
      rw [Stages.next_kernel] at hcur
      exact hcur.1
    obtain ⟨S,hs,hS⟩ := ih i.isLt.le hprev
    have prior (z : Vec ℤ n) (ht : T *ᵥ z = 0) (hz : Ports.Within z h)
        (hm : Stages.Miss z S) : z ∈ Stages.moves B := by
      exact hS z (fun t ↦ by change 0 ≤ z t; simpa only [min_eq_left (show 0 ≤ h t from hh t)] using (hz t).1)
        (fun t ↦ by simpa only [max_eq_right (show 0 ≤ h t from hh t)] using (hz t).2) ht hm
    have gain := Stages.gain hw i (length _ i.isLt.le)
    obtain ⟨V,hv,hcost,he⟩ := Stages.more hw.1.1 (w := (w i).w) (h := h)
      (S := S) (L := a * r) (fun z ht hz hm ↦
        gain.bound (Stages.count_budget hh) hprev (prior z ht hz hm) hz)
    have counts : r ≤ (2*a+1) * summandCount A h := by
      simpa only [a,i,Nat.succ_sub_one,← mul_assoc] using
        earlierStages D T w hw i h hh (fun l hl ↦ length l (hl.le.trans hj)) hk
    refine ⟨V,?_,?_⟩
    · have cost : Stages.weight h S ≤ (Λ D j - 1) * r := by
        refine le_trans (Finset.sum_le_sum fun t _ ↦ ?_) hs
        have ht : 0 ≤ h t := hh t
        omega
      calc
        _ ≤ Stages.weight h V := Finset.sum_le_sum fun t _ ↦ by omega
        _ ≤ (Λ D j - 1) * r + 2 * (a * r) := hcost.trans (Nat.add_le_add_right cost _)
        _ = (Λ D j - 1 + 2*a) * r := by ring
        _ ≤ _ := by
          simpa only [Λ,a,Nat.add_sub_cancel_left,← mul_assoc] using
            Nat.mul_le_mul_left (Λ D j - 1 + 2*a) counts
    · intro y hy hl ht hm
      have hz : Ports.Within y h := fun t ↦
        ⟨(min_le_left _ _).trans (hy t),(hl t).trans (le_max_right _ _)⟩
      change y ∈ Stages.moves (H T w (i.val+1) i.isLt)
      rw [Stages.next_kernel]
      exact ⟨prior y ht hz (fun t h ↦ hm t (hv h)),he y ht hz hm⟩

/-! ## Lemma G.1

The trial follows the recursion in Section 10.2.2. We first prove optimality for
checked executions under the prefix bounds. A separate potential bounds the
number of transitions even without those bounds. We then implement the verifier,
the recursive steps and the preparation of the equations. Finally we bound the
storage of all reachable states and charge the entire loop.

### Distinguishing objectives and interpolation
-/

open Trial Finset

private def tryingUnverifiedEquations_aux_width (I : Center.Data) : Vec ℤ I.n :=
  fun a ↦ (I.sys.upper a).getD 0 - (I.sys.lower a).getD 0

private def tryingUnverifiedEquations_aux_box (I : Center.Data) (R : ℕ) : Prop :=
  ∀ a, ∃ l u, I.sys.lower a = some l ∧ I.sys.upper a = some u ∧ u - l ≤ R

section
variable {I : Center.Data} {R : ℕ} {A : Trial.Data I.n} {i : ℕ}

private theorem tryingUnverifiedEquations_aux_spread
    (h : tryingUnverifiedEquations_aux_box I R) {x y : Vec ℤ I.n}
    (hx : AtStage I A i x) (hy : AtStage I A i y) (a : Fin I.n) :
    |x a - y a| ≤ tryingUnverifiedEquations_aux_width I a ∧
      tryingUnverifiedEquations_aux_width I a ≤ R := by
  obtain ⟨l,u,hl,hu,hr⟩ := h a
  have h₁ := hx.1.1.2.1 a _ hl
  have h₂ := hx.1.1.2.2 a _ hu
  have h₃ := hy.1.1.2.1 a _ hl
  have h₄ := hy.1.1.2.2 a _ hu
  simp only [tryingUnverifiedEquations_aux_width,hl,hu,Option.getD_some,abs_le]
  omega

private theorem tryingUnverifiedEquations_aux_range
    (h : tryingUnverifiedEquations_aux_box I R) {x y : Vec ℤ I.n}
    (hx : AtStage I A i x) (hy : AtStage I A i y) (w : Vec ℤ I.n) :
    w ⬝ᵥ x - w ⬝ᵥ y ≤ ∑ a, |w a| * tryingUnverifiedEquations_aux_width I a := by
  rw [← dotProduct_sub]
  refine (le_abs_self _).trans ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ ↦ ?_))
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (tryingUnverifiedEquations_aux_spread h hx hy a).1
    (abs_nonneg _)

private theorem tryingUnverifiedEquations_aux_digits {b : ℤ} (hb : 0 < b)
    (v : Vec ℤ n) (hv : ∀ j, |v j| < b) :
    |∑ j, b ^ j.val * v j| < b ^ n ∧ ((∑ j, b ^ j.val * v j) = 0 → v = 0) := by
  induction n with
  | zero => exact ⟨by simp, fun _ ↦ Subsingleton.elim _ _⟩
  | succ n ih =>
    let u : Vec ℤ n := fun j ↦ v j.succ
    obtain ⟨hu,he⟩ := ih u (fun j ↦ hv j.succ)
    let t := ∑ j, b ^ j.val * u j
    change |t| < b^n at hu
    have eq : (∑ j, b ^ j.val * v j) = v 0 + b * t := by
      rw [Fin.sum_univ_succ]
      simp [t,u,pow_succ',mul_assoc,mul_sum]
    rw [eq,pow_succ']
    have h₀ := hv 0
    constructor
    · apply lt_of_le_of_lt (abs_add_le ..)
      rw [abs_mul,abs_of_pos hb]
      have ht := mul_le_mul_of_nonneg_left (show |t| ≤ b^n - 1 by omega) hb.le
      rw [mul_sub,mul_one] at ht
      omega
    intro hz
    have hd : b ∣ v 0 := ⟨-t, by rw [mul_neg]; omega⟩
    have he₀ := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by
      apply Int.ofNat_lt.mp
      rw [Int.natCast_natAbs, Int.natCast_natAbs, abs_of_pos hb]
      exact h₀)
    rw [he₀,zero_add,mul_eq_zero,or_iff_right hb.ne'] at hz
    exact funext (Fin.cases he₀ fun j ↦ congrFun (he hz) j)

private theorem tryingUnverifiedEquations_aux_order
    (h : tryingUnverifiedEquations_aux_box I R) {x y : Vec ℤ I.n}
    (hx : AtStage I A i x) (hy : AtStage I A i y) (c : Vec ℤ I.n)
    (hc : digits (tryingUnverifiedEquations_aux_width I) c ⬝ᵥ x ≤
      digits (tryingUnverifiedEquations_aux_width I) c ⬝ᵥ y) :
    c ⬝ᵥ x ≤ c ⬝ᵥ y ∧
      (digits (tryingUnverifiedEquations_aux_width I) c ⬝ᵥ y ≤
       digits (tryingUnverifiedEquations_aux_width I) c ⬝ᵥ x → x = y) := by
  let d := tryingUnverifiedEquations_aux_width I
  let b := 2 + ∑ a, d a
  have hw (a) : |x a - y a| ≤ d a := (tryingUnverifiedEquations_aux_spread h hx hy a).1
  have hn (a) : 0 ≤ d a := (abs_nonneg _).trans (hw a)
  have hb : 0 < b := add_pos_of_pos_of_nonneg (by decide) (sum_nonneg fun a _ ↦ hn a)
  have hv (a) : |(x-y) a| < b :=
    lt_of_le_of_lt ((hw a).trans (single_le_sum (f := d) (fun j _ ↦ hn j) (mem_univ a)))
      (lt_add_of_pos_left _ (by decide))
  obtain ⟨hu,he⟩ := tryingUnverifiedEquations_aux_digits hb _ hv
  let z := ∑ j, b ^ j.val * (x-y) j
  have eq : digits d c ⬝ᵥ x - digits d c ⬝ᵥ y = b^I.n * (c ⬝ᵥ x - c ⬝ᵥ y) + z := by
    rw [← dotProduct_sub,← dotProduct_sub]
    simp only [dotProduct,digits,add_mul,sum_add_distrib,mul_assoc,← mul_sum,z,b]
  have hle : b^I.n * (c ⬝ᵥ x - c ⬝ᵥ y) + z ≤ 0 := eq ▸ sub_nonpos.mpr hc
  have hl := (abs_lt.mp hu).1
  have ht := (abs_lt.mp hu).2
  have hp := pow_pos hb I.n
  constructor
  · by_contra! hgt
    have := le_mul_of_one_le_right hp.le (show 1 ≤ c ⬝ᵥ x - c ⬝ᵥ y by omega)
    omega
  intro hge
  have heq := sub_eq_zero.mpr (le_antisymm hc hge)
  rw [show tryingUnverifiedEquations_aux_width I = d from rfl,eq] at heq
  have hd : b ^ I.n ∣ z := ⟨-(c ⬝ᵥ x - c ⬝ᵥ y),by rw [mul_neg]; omega⟩
  exact sub_eq_zero.mp (he (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by
    apply Int.ofNat_lt.mp
    rw [Int.natCast_natAbs,Int.natCast_natAbs,abs_of_pos hp]
    exact hu)))

end

/-- A supporting linear functional with a unique point of contact stays
strict off that point on the convex hull. -/
private theorem tryingUnverifiedEquations_aux_face (c z : Vec ℝ n) :
    Convex ℝ {v | v = z ∨ c ⬝ᵥ z < c ⬝ᵥ v} := by
  rw [convex_iff_forall_pos]
  intro x hx y hy a b ha hb hab
  change x = z ∨ _ at hx
  change y = z ∨ _ at hy
  have eq : c ⬝ᵥ (a • x + b • y) = a * (c ⬝ᵥ x) + b * (c ⬝ᵥ y) := by
    rw [dotProduct_add,dotProduct_smul,dotProduct_smul]; rfl
  have h : a * (c ⬝ᵥ z) + b * (c ⬝ᵥ z) = c ⬝ᵥ z := by rw [← add_mul,hab,one_mul]
  rcases hx with rfl|hx <;> rcases hy with rfl|hy
  · exact Or.inl (by rw [← add_smul,hab,one_smul])
  · right; rw [eq]; linarith only [h,mul_lt_mul_of_pos_left hy hb]
  · right; rw [eq]; linarith only [h,mul_lt_mul_of_pos_left hx ha]
  right; rw [eq]; linarith only [h,mul_lt_mul_of_pos_left hx ha,mul_lt_mul_of_pos_left hy hb]

private def tryingUnverifiedEquations_aux_slice (X : Vec ℤ n → Prop) (w : Vec ℤ n) :=
  ∀ x y z, X x → X y → X z → w ⬝ᵥ x < w ⬝ᵥ z → w ⬝ᵥ z < w ⬝ᵥ y →
    ∀ q : Vec ℤ n, (∀ u, X u → w ⬝ᵥ u = w ⬝ᵥ z → u = z ∨ q ⬝ᵥ z < q ⬝ᵥ u) →
      let a := w ⬝ᵥ y - w ⬝ᵥ z
      let b := w ⬝ᵥ z - w ⬝ᵥ x
      (a • x + b • y = (a+b) • z ∧
       (a+b) * (q ⬝ᵥ z) = a * (q ⬝ᵥ x) + b * (q ⬝ᵥ y)) ∨
      (a+b) * (q ⬝ᵥ z) < a * (q ⬝ᵥ x) + b * (q ⬝ᵥ y)

private theorem tryingUnverifiedEquations_aux_interpolate
    (I : Center.Data) (A : Trial.Data I.n) (D R : ℕ)
    (hb : tryingUnverifiedEquations_aux_box I R) (hn : Normalized I.sys.T A.rows D)
    (hm : Moduli D I.L.m A.M) (i : Fin A.r) :
    tryingUnverifiedEquations_aux_slice (AtStage I A i.val) (A.rows i).w := by
  intro x y z hx hy hz hl hu q hq
  let w := (A.rows i).w
  let a := w ⬝ᵥ y - w ⬝ᵥ z
  let b := w ⬝ᵥ z - w ⬝ᵥ x
  let α := (a : ℝ) / (a+b : ℝ)
  let β := (b : ℝ) / (a+b : ℝ)
  have ha : 0 < (a : ℝ) := Int.cast_pos.mpr (sub_pos.mpr hu)
  have hb' : 0 < (b : ℝ) := Int.cast_pos.mpr (sub_pos.mpr hl)
  have hp := add_pos ha hb'
  have hsum : α + β = 1 := by unfold α β; rw [← add_div,div_self hp.ne']
  let v := α • intVec ℝ x + β • intVec ℝ y
  have dot (c t : Vec ℤ I.n) : intVec ℝ c ⬝ᵥ intVec ℝ t = ((c ⬝ᵥ t : ℤ) : ℝ) := by
    simp [dotProduct,intVec]
  have valq (c : Vec ℤ I.n) :
      (a+b : ℝ) * (intVec ℝ c ⬝ᵥ v) =
        a * ((c ⬝ᵥ x : ℤ) : ℝ) + b * ((c ⬝ᵥ y : ℤ) : ℝ) := by
    simp only [v,dotProduct_add,dotProduct_smul,smul_eq_mul,dot,α,β]
    field_simp
  have lvl : intVec ℝ w ⬝ᵥ v = ((w ⬝ᵥ z : ℤ) : ℝ) := by
    apply mul_left_cancel₀ hp.ne'
    rw [valq]
    simp only [a,b,Int.cast_sub]
    ring
  let X := Levels I A.rows A.M i
  have atX (t) (ht : AtStage I A i.val t) : intVec ℝ t ∈ convexHull ℝ X :=
    subset_convexHull ℝ X ⟨t,rfl,ht⟩
  have hv : v ∈ convexHull ℝ X :=
    convex_convexHull ℝ X (atX _ hx) (atX _ hy) (div_pos ha hp).le (div_pos hb' hp).le hsum
  have ht : w ⬝ᵥ z ≡ (A.rows i).num [ZMOD (A.M i : ℤ)] := by
    simpa [w] using hz.2 i
  have hb₀ (j) : (I.sys.lower j).isSome ∧ (I.sys.upper j).isSome := by
    obtain ⟨l,u,h,h',_⟩ := hb j
    simp [h,h']
  have hi := interpolation I D A.rows A.M hb₀ hn hm i _ ht v hv lvl
  have hface : v = intVec ℝ z ∨ intVec ℝ q ⬝ᵥ intVec ℝ z < intVec ℝ q ⬝ᵥ v := by
    refine convexHull_min ?_ (tryingUnverifiedEquations_aux_face _ _) hi
    rintro _ ⟨⟨u,rfl,ht⟩,he⟩
    change intVec ℝ w ⬝ᵥ intVec ℝ u = ((w ⬝ᵥ z : ℤ) : ℝ) at he
    rw [dot,Int.cast_inj] at he
    rcases hq u ht he with rfl|hu'
    · exact Or.inl rfl
    right; rw [dot,dot]; exact_mod_cast hu'
  change (_ ∧ (a+b) * (q ⬝ᵥ z) = _) ∨ (a+b) * (q ⬝ᵥ z) < _
  rcases hface with he | hlt
  · left
    have eq : a • x + b • y = (a+b) • z := by
      funext j
      have h : (a : ℝ) * x j + (b : ℝ) * y j = (a+b : ℝ) * z j := by
        have h := congrFun he j
        simp only [v,α,β,Pi.add_apply,Pi.smul_apply,smul_eq_mul,intVec] at h
        field_simp at h
        linarith
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      exact_mod_cast h
    refine ⟨eq,?_⟩
    have h := congrArg (fun u ↦ q ⬝ᵥ u) eq.symm
    simpa only [dotProduct_add,dotProduct_smul,smul_eq_mul] using h
  right
  have h := mul_lt_mul_of_pos_left hlt hp
  rw [valq,dot] at h
  exact_mod_cast h

section
variable {X : Vec ℤ n → Prop} {c w x y z : Vec ℤ n} {t : ℤ}

private def tryingUnverifiedEquations_aux_best (X : Vec ℤ n → Prop) (c x : Vec ℤ n) :=
  X x ∧ ∀ u, X u → c ⬝ᵥ x ≤ c ⬝ᵥ u

private def tryingUnverifiedEquations_aux_cheap (X : Vec ℤ n → Prop) (c w x : Vec ℤ n) :=
  tryingUnverifiedEquations_aux_best (fun u ↦ X u ∧ w ⬝ᵥ u = w ⬝ᵥ x) c x

private def tryingUnverifiedEquations_aux_line (c w x y : Vec ℤ n) :=
  (w ⬝ᵥ y - w ⬝ᵥ x) • c - (c ⬝ᵥ y - c ⬝ᵥ x) • w

private theorem tryingUnverifiedEquations_aux_secant
    (hs : tryingUnverifiedEquations_aux_slice X w)
    (hf : {u | X u}.Finite) (ht : ∃ u, X u ∧ w ⬝ᵥ u = t)
    (hi : ∀ u v, X u → X v → c ⬝ᵥ u = c ⬝ᵥ v → u = v)
    (hx : tryingUnverifiedEquations_aux_cheap X c w x)
    (hy : tryingUnverifiedEquations_aux_cheap X c w y)
    (hl : w ⬝ᵥ x < t) (hu : t < w ⬝ᵥ y)
    (hz : tryingUnverifiedEquations_aux_best X (tryingUnverifiedEquations_aux_line c w x y) z) :
    let s := fun u ↦ w ⬝ᵥ u
    tryingUnverifiedEquations_aux_cheap X c w z ∧
    ((s x < s z ∧ s z < s y ∧
      secantStep s t c x y z = .keep (if s z < t then [z,y] else [x,z])) ∨
      ∃ v, secantStep s t c x y z = .give v ∧
        tryingUnverifiedEquations_aux_best (fun u ↦ X u ∧ s u = t) c v) := by
  let q := tryingUnverifiedEquations_aux_line c w x y
  let g := w ⬝ᵥ y - w ⬝ᵥ x
  have hg : 0 < g := sub_pos.mpr (hl.trans hu)
  have valq (u) : q ⬝ᵥ u = g * (c ⬝ᵥ u) - (c ⬝ᵥ y - c ⬝ᵥ x) * (w ⬝ᵥ u) := by
    simp only [q,tryingUnverifiedEquations_aux_line,sub_dotProduct,smul_dotProduct,smul_eq_mul,g]
  have eq : q ⬝ᵥ x = q ⬝ᵥ y := by rw [valq,valq]; unfold g; ring
  have unique {u} (h : tryingUnverifiedEquations_aux_cheap X c w u) (v) (hv : X v)
      (he : w ⬝ᵥ v = w ⬝ᵥ u) : v = u ∨ q ⬝ᵥ u < q ⬝ᵥ v := by
    rcases (h.2 v ⟨hv,he⟩).eq_or_lt with h'|h'
    · exact Or.inl (hi _ _ hv h.1.1 h'.symm)
    right
    rw [valq,valq,he]
    exact (sub_lt_sub_iff_right _).mpr (mul_lt_mul_of_pos_left h' hg)
  have cheap : tryingUnverifiedEquations_aux_cheap X c w z := by
    refine ⟨⟨hz.1,rfl⟩,fun v hv ↦ ?_⟩
    have h : q ⬝ᵥ z ≤ q ⬝ᵥ v := hz.2 _ hv.1
    rwa [valq,valq,hv.2,sub_le_sub_iff_right,mul_le_mul_iff_right₀ hg] at h
  refine ⟨cheap,?_⟩
  have test : g * (c ⬝ᵥ z - c ⬝ᵥ x) < (c ⬝ᵥ y - c ⬝ᵥ x) * (w ⬝ᵥ z - w ⬝ᵥ x) ↔
      q ⬝ᵥ z < q ⬝ᵥ x := by rw [valq,valq,mul_sub,mul_sub]; omega
  have hg' := hg
  unfold g at hg' test
  simp only [secantStep,ite_eq_right (not_le.mpr hg'),test]
  by_cases imp : q ⬝ᵥ z < q ⬝ᵥ x
  · have lo : w ⬝ᵥ x < w ⬝ᵥ z := by
      by_contra! he
      rcases he.eq_or_lt with he|he
      · exact imp.not_ge ((unique hx z hz.1 he).elim (by rintro rfl; exact le_rfl) LT.lt.le)
      have hc := hs z y x hz.1 hy.1.1 hx.1.1 he (hl.trans hu) q (unique hx)
      have h := mul_lt_mul_of_pos_left imp hg
      dsimp only at hc
      rw [← eq] at hc
      unfold g at h
      rcases hc with ⟨_,h'⟩|h' <;> linarith only [h,h']
    have up : w ⬝ᵥ z < w ⬝ᵥ y := by
      by_contra! he
      rcases he.eq_or_lt with he|he
      · rw [eq] at imp
        exact imp.not_ge ((unique hy z hz.1 he.symm).elim (by rintro rfl; exact le_rfl) LT.lt.le)
      have hc := hs x z y hx.1.1 hz.1 hy.1.1 (hl.trans hu) he q (unique hy)
      have h := mul_lt_mul_of_pos_left imp hg
      dsimp only at hc
      rw [← eq] at hc
      unfold g at h
      rcases hc with ⟨_,h'⟩|h' <;> linarith only [h,h']
    refine Or.inl ⟨lo,up,?_⟩
    simp only [ite_eq_left imp,ite_eq_left (And.intro lo up)]
    split <;> rfl
  right
  let Y := {u | X u ∧ w ⬝ᵥ u = t}
  obtain ⟨v,hv,hmin⟩ := Set.exists_min_image Y (fun u ↦ c ⬝ᵥ u)
    (hf.subset fun _ h ↦ h.1) ht
  have hv' : tryingUnverifiedEquations_aux_cheap X c w v :=
    ⟨⟨hv.1,rfl⟩,fun u h ↦ hmin u ⟨h.1,h.2.trans hv.2⟩⟩
  refine ⟨v,?_,hv,fun u h ↦ hmin u h⟩
  have hc := hs x y v hx.1.1 hy.1.1 hv.1 (hl.trans_eq hv.2.symm) (hv.2.trans_lt hu) q (unique hv')
  have hh : q ⬝ᵥ x ≤ q ⬝ᵥ v := (le_of_not_gt imp).trans (hz.2 v hv.1)
  have ha := mul_le_mul_of_nonneg_left hh hg.le
  dsimp only at hc
  rw [hv.2,← eq,show w ⬝ᵥ y - t + (t - w ⬝ᵥ x) = g by unfold g; ring] at hc
  have he := hc.resolve_right (by unfold g at *; linarith)
  rw [ite_eq_right imp,interpolateAt]
  rw [he.1]
  have hd (j : Fin n) : g ∣ (g • v) j := ⟨v j,rfl⟩
  rw [ite_eq_left (And.intro hg hd)]
  congr 2
  funext j
  exact Int.mul_ediv_cancel_left _ hg.ne'

end

/-- Before the next call the integer gap and calls used fit together
within the cap. The first two calls establish the extreme levels. -/
private def tryingUnverifiedEquations_aux_bracket (X : Vec ℤ n → Prop) (c : Vec ℤ n)
    (r : OrderedRow n) (L j : ℕ) (ends : List (Vec ℤ n)) : Prop :=
  (ends = [] ∧ j = 0) ∨
  (∃ x, ends = [x] ∧ j = 1 ∧ tryingUnverifiedEquations_aux_cheap X c r.w x ∧
    r.w ⬝ᵥ x < r.num) ∨
  ∃ x y, ends = [x,y] ∧ tryingUnverifiedEquations_aux_cheap X c r.w x ∧
    tryingUnverifiedEquations_aux_cheap X c r.w y ∧ r.w ⬝ᵥ x < r.num ∧ r.num < r.w ⬝ᵥ y ∧
    (j : ℤ) + (r.w ⬝ᵥ y - r.w ⬝ᵥ x) ≤ (L : ℤ) + 2

section
variable {X : Vec ℤ n → Prop} {c d : Vec ℤ n} {r : OrderedRow n} {L j : ℕ}
    {ends : List (Vec ℤ n)}

private theorem tryingUnverifiedEquations_aux_query
    (h : tryingUnverifiedEquations_aux_bracket X c r L j ends) :
    j < L + 2 ∧ ∃ u, Trial.query d c r.w ends = some u := by
  rcases h with ⟨rfl,rfl⟩|⟨x,rfl,rfl,_⟩|⟨x,y,rfl,_,_,hx,hy,h⟩
  · exact ⟨by omega,_,rfl⟩
  · exact ⟨by omega,_,rfl⟩
  exact ⟨by omega,_,by rw [Trial.query,ite_eq_left (show 0 < r.w ⬝ᵥ y - r.w ⬝ᵥ x by omega)]⟩

private theorem tryingUnverifiedEquations_aux_bracketStep
    (hs : tryingUnverifiedEquations_aux_slice X r.w)
    (hf : {u | X u}.Finite) (ht : ∃ u, X u ∧ r.w ⬝ᵥ u = r.num)
    (hi : ∀ u v, X u → X v → c ⬝ᵥ u = c ⬝ᵥ v → u = v)
    (hr : ∀ u v, X u → X v → r.w ⬝ᵥ u - r.w ⬝ᵥ v ≤ (L : ℤ))
    (hm : ∀ u v, X u → X v → c ⬝ᵥ u - c ⬝ᵥ v < 1 + ∑ a, |c a| * d a)
    (h : tryingUnverifiedEquations_aux_bracket X c r L j ends)
    {cost z : Vec ℤ n} (hq : Trial.query d c r.w ends = some cost)
    (hz : tryingUnverifiedEquations_aux_best X cost z) :
    (∃ u, bracketStep r c z ends = .give u ∧
      tryingUnverifiedEquations_aux_best (fun x ↦ X x ∧ r.w ⬝ᵥ x = r.num) c u) ∨
    ∃ es, bracketStep r c z ends = .keep es ∧
      tryingUnverifiedEquations_aux_bracket X c r L (j+1) es := by
  have hit (hc : tryingUnverifiedEquations_aux_cheap X c r.w z) (he : r.w ⬝ᵥ z = r.num) :
      tryingUnverifiedEquations_aux_best (fun x ↦ X x ∧ r.w ⬝ᵥ x = r.num) c z :=
    ⟨⟨hz.1,he⟩,fun _ hu ↦ hc.2 _ ⟨hu.1,hu.2.trans he.symm⟩⟩
  let K := 1 + ∑ a, |c a| * d a
  obtain ⟨v,hv,he⟩ := ht
  have hh : c ⬝ᵥ v - c ⬝ᵥ z < K := hm v z hv hz.1
  have hp : 0 < K := by simpa only [sub_self] using hm v v hv hv
  have hd (a : ℤ) (ha : 0 < a) : K ≤ K * a := le_mul_of_one_le_right hp.le ha
  rcases h with ⟨rfl,rfl⟩|⟨x,rfl,rfl,hx,hl⟩|⟨x,y,rfl,hx,hy,hl,hu,hg⟩
  · obtain rfl := Option.some.inj (show some (c + K • r.w) = some cost from hq)
    have hc : tryingUnverifiedEquations_aux_cheap X c r.w z := by
      refine ⟨⟨hz.1,rfl⟩,fun u h ↦ ?_⟩
      have h' := hz.2 u h.1
      rwa [add_dotProduct,add_dotProduct,smul_dotProduct,smul_dotProduct,h.2,
        add_le_add_iff_right] at h'
    by_cases e : r.w ⬝ᵥ z = r.num
    · exact Or.inl ⟨z,by simp [bracketStep,e],hit hc e⟩
    have hl : r.w ⬝ᵥ z < r.num := by
      by_contra! hv'
      have h₁ := hd (r.w ⬝ᵥ z - r.w ⬝ᵥ v) (by omega)
      rw [mul_sub] at h₁
      have h₂ := hz.2 v hv
      simp only [add_dotProduct,smul_dotProduct,smul_eq_mul] at h₂
      omega
    exact Or.inr ⟨[z],by simp [bracketStep,e,hl],Or.inr (Or.inl ⟨z,rfl,rfl,hc,hl⟩)⟩
  · obtain rfl := Option.some.inj (show some (c - K • r.w) = some cost from hq)
    have hc : tryingUnverifiedEquations_aux_cheap X c r.w z := by
      refine ⟨⟨hz.1,rfl⟩,fun u h ↦ ?_⟩
      have h' := hz.2 u h.1
      rwa [sub_dotProduct,sub_dotProduct,smul_dotProduct,smul_dotProduct,h.2,
        sub_le_sub_iff_right] at h'
    by_cases e : r.w ⬝ᵥ z = r.num
    · exact Or.inl ⟨z,by simp [bracketStep,e],hit hc e⟩
    have hu : r.num < r.w ⬝ᵥ z := by
      by_contra! hv'
      have h₁ := hd (r.w ⬝ᵥ v - r.w ⬝ᵥ z) (by omega)
      rw [mul_sub] at h₁
      have h₂ := hz.2 v hv
      simp only [sub_dotProduct,smul_dotProduct,smul_eq_mul] at h₂
      omega
    exact Or.inr ⟨[x,z],by simp [bracketStep,e,hu],Or.inr (Or.inr ⟨x,z,rfl,hx,hc,hl,hu,
      by have := hr z x hz.1 hx.1.1; omega⟩)⟩
  · rw [Trial.query,ite_eq_left (show 0 < r.w ⬝ᵥ y - r.w ⬝ᵥ x by omega)] at hq
    obtain rfl := Option.some.inj hq
    obtain ⟨hc,hs'⟩ := tryingUnverifiedEquations_aux_secant hs hf ⟨v,hv,he⟩ hi hx hy hl hu hz
    by_cases e : r.w ⬝ᵥ z = r.num
    · exact Or.inl ⟨z,by simp [bracketStep,e],hit hc e⟩
    simp only [bracketStep,ite_eq_right e]
    dsimp only at hs'
    rcases hs' with ⟨ha,hb,hc'⟩|h'
    · right
      refine ⟨_,hc',Or.inr (Or.inr ?_)⟩
      split
      · exact ⟨z,y,rfl,hc,hy,by assumption,hu,by omega⟩
      exact ⟨x,z,rfl,hx,hc,hl,by omega,by omega⟩
    exact Or.inl h'

end

section
variable {I : Center.Data} {A : Trial.Data I.n} {D R : ℕ} {w : Fin k → OrderedRow I.n}

private theorem tryingUnverifiedEquations_aux_next (i : Fin A.r) (x : Vec ℤ I.n) :
    AtStage I A (i.val+1) x ↔ AtStage I A i.val x ∧ (A.rows i).w ⬝ᵥ x = (A.rows i).num := by
  constructor
  · rintro ⟨h,h'⟩
    have he : (A.rows i).w ⬝ᵥ x = (A.rows i).num := by simpa using h' i
    refine ⟨⟨h,fun j ↦ ?_⟩,he⟩
    by_cases hj : j = i
    · subst j; simp [he]
    simpa only [show (j.val < i.val + 1) = (j.val < i.val) by apply propext; omega] using h' j
  rintro ⟨⟨h,h'⟩,he⟩
  refine ⟨h,fun j ↦ ?_⟩
  by_cases hj : j = i
  · subst j; simp [he]
  simpa only [show (j.val < i.val + 1) = (j.val < i.val) by apply propext; omega] using h' j

private theorem tryingUnverifiedEquations_aux_original
    (x : Vec ℤ I.n) (hx : I.problem.Feasible x) :
    Original I w x ↔ PrefixSolution I.sys.T I.sys.b w k (intVec ℚ x) := by
  have he : overQ I.sys.T *ᵥ intVec ℚ x = intVec ℚ I.sys.b := by
    rw [← show I.sys.T *ᵥ x = I.sys.b from hx.1.1]
    exact (funext ((Int.castRingHom ℚ).map_mulVec I.sys.T x)).symm
  simp only [Original,PrefixSolution,hx,he,true_and,Fin.isLt,forall_true_left]
  apply forall_congr'
  intro j
  rw [← show (((w j).w ⬝ᵥ x : ℤ) : ℚ) = intVec ℚ (w j).w ⬝ᵥ intVec ℚ x from
    (Int.castRingHom ℚ).map_dotProduct _ _]
  norm_cast

private theorem tryingUnverifiedEquations_aux_top (h : Prepared I w D A) (x : Vec ℤ I.n) :
    AtStage I A A.r x ↔ Original I w x := by
  obtain ⟨_,_,f,hf,hp⟩ := h
  have he : ∀ i, (A.rows i).den = 1 := by
    intro i
    obtain ⟨_,_,_,_,_,_,_,_,hi,_⟩ := hf i
    exact hi
  have hh := (hp k le_rfl).1 (intVec ℚ x)
  simp only [Fin.isLt,filter_true,card_univ,Fintype.card_fin] at hh
  by_cases hx : I.problem.Feasible x
  · rw [tryingUnverifiedEquations_aux_original x hx,hh]
    have hr : overQ I.sys.T *ᵥ intVec ℚ x = intVec ℚ I.sys.b := by
      rw [← show I.sys.T *ᵥ x = I.sys.b from hx.1.1]
      exact (funext ((Int.castRingHom ℚ).map_mulVec I.sys.T x)).symm
    simp only [AtStage,PrefixSolution,hx,hr,true_and,Fin.isLt,forall_true_left,ite_true,he,
      Nat.cast_one,one_mul]
    exact forall_congr' fun j ↦ by
      rw [← show (((A.rows j).w ⬝ᵥ x : ℤ) : ℚ) = intVec ℚ (A.rows j).w ⬝ᵥ intVec ℚ x from
        (Int.castRingHom ℚ).map_dotProduct _ _,Int.cast_inj]
  simp [AtStage,Original,hx]

private theorem tryingUnverifiedEquations_aux_entries (h : Prepared I w D A)
    (i : Fin A.r) (a : Fin I.n) : |(A.rows i).w a| ≤ D := by
  obtain ⟨_,_,_,hf,_⟩ := h
  obtain ⟨_,_,_,_,_,_,_,hc,_⟩ := hf i
  rw [← Int.natCast_natAbs]
  exact Int.ofNat_le.mpr (hc a)

private theorem tryingUnverifiedEquations_aux_levelRange
    (hb : tryingUnverifiedEquations_aux_box I R) (h : Prepared I w D A)
    (i : Fin A.r) (x y : Vec ℤ I.n)
    (hx : AtStage I A i.val x) (hy : AtStage I A i.val y) :
    (A.rows i).w ⬝ᵥ x - (A.rows i).w ⬝ᵥ y ≤ (↑(I.n * D * R) : ℤ) := by
  refine (tryingUnverifiedEquations_aux_range hb hx hy _).trans ?_
  calc
    _ ≤ ∑ _a : Fin I.n, (D : ℤ) * R := by
      refine sum_le_sum fun a _ ↦ ?_
      have hw := tryingUnverifiedEquations_aux_spread hb hx hy a
      exact mul_le_mul (tryingUnverifiedEquations_aux_entries h i a) hw.2
        ((abs_nonneg _).trans hw.1) (by simp)
    _ = _ := by simp [mul_assoc]

private theorem tryingUnverifiedEquations_aux_clear (c : Fractions n) :
    clearedObjective c = Certificates.clearVec c := by
  funext j
  simp only [clearedObjective,Certificates.clearVec,Nat.cast_prod]
  rw [← prod_erase_mul _ _ (mem_univ j),ite_eq_left rfl,mul_one]
  exact congrArg (c.num j * ·) (prod_congr rfl fun i hi ↦ ite_eq_right (mem_erase.mp hi).1)

private theorem tryingUnverifiedEquations_aux_price (c : Fractions n) (x : Vec ℤ n) :
    ((clearedObjective c ⬝ᵥ x : ℤ) : ℚ) = Certificates.factor c * evaluate c.val x := by
  rw [tryingUnverifiedEquations_aux_clear,← show intVec ℚ (Certificates.clearVec c) ⬝ᵥ
    intVec ℚ x = ((Certificates.clearVec c ⬝ᵥ x : ℤ) : ℚ) from
      ((Int.castRingHom ℚ).map_dotProduct _ _).symm,Certificates.cleared,smul_dotProduct,
      IP.evaluate_eq_dot]
  rfl

private def tryingUnverifiedEquations_aux_ready (I : Center.Data) (A : Trial.Data I.n)
    (D R : ℕ) (i : Fin A.r) (f : Frame I.n) :=
  tryingUnverifiedEquations_aux_bracket (AtStage I A i.val)
    (digits (tryingUnverifiedEquations_aux_width I) f.c) (A.rows i) (I.n * D * R) f.calls f.ends

/-- Each suspended caller stores the bracket used for the outstanding
query. The query itself determines the child's unperturbed cost. -/
private inductive tryingUnverifiedEquations_aux_callers (I : Center.Data) (A : Trial.Data I.n)
    (D R : ℕ) : List (Frame I.n) → ℕ → Vec ℤ I.n → Prop where
  | root : tryingUnverifiedEquations_aux_callers I A D R [] A.r (clearedObjective I.c)
  | push {rest} {f : Frame I.n} {i : Fin A.r} {q} (prev : tryingUnverifiedEquations_aux_callers I A D R rest (i.val+1) f.c)
      (ready : tryingUnverifiedEquations_aux_ready I A D R i f)
      (query : Trial.query (tryingUnverifiedEquations_aux_width I)
        (digits (tryingUnverifiedEquations_aux_width I) f.c) (A.rows i).w f.ends = some q) :
      tryingUnverifiedEquations_aux_callers I A D R
        ({f with stage := i.val+1, calls := f.calls+1} :: rest) i.val q

private def tryingUnverifiedEquations_aux_valid (I : Center.Data) (A : Trial.Data I.n)
    (D R : ℕ) : Option (State I.n) → Prop
  | some ⟨fs,some z⟩ => ∃ j c, tryingUnverifiedEquations_aux_callers I A D R fs j c ∧
      tryingUnverifiedEquations_aux_best (AtStage I A j) c z
  | some ⟨f :: fs,none⟩ =>
    tryingUnverifiedEquations_aux_callers I A D R fs f.stage f.c ∧
      (f.stage = 0 ∨ ∃ i : Fin A.r, f.stage = i.val+1 ∧
        tryingUnverifiedEquations_aux_ready I A D R i f)
  | _ => False

private theorem tryingUnverifiedEquations_aux_checked (h : Prepared I w D A)
    {s : Option (State I.n)} (hv : tryingUnverifiedEquations_aux_valid I A D R s) :
    checkPoint I w A s = s := by
  rcases s with _|⟨fs,_|z⟩
  · rfl
  · cases fs <;> rfl
  obtain ⟨_,_,hf,hz⟩ := hv
  cases hf with
  | root => exact ite_eq_left ⟨hz.1,(tryingUnverifiedEquations_aux_top h _).mp hz.1⟩
  | push => exact ite_eq_left hz.1

end

section
variable {I : Center.Data} {A : Trial.Data I.n} {D R : ℕ} {w : Fin k → OrderedRow I.n}

private theorem tryingUnverifiedEquations_aux_unperturb
    (hb : tryingUnverifiedEquations_aux_box I R) {j : ℕ} {c x : Vec ℤ I.n}
    (h : tryingUnverifiedEquations_aux_best (AtStage I A j)
      (digits (tryingUnverifiedEquations_aux_width I) c) x) :
    tryingUnverifiedEquations_aux_best (AtStage I A j) c x :=
  ⟨h.1, fun y hy ↦ (tryingUnverifiedEquations_aux_order hb h.1 hy c (h.2 y hy)).1⟩

private theorem tryingUnverifiedEquations_aux_finite
    (hb : tryingUnverifiedEquations_aux_box I R) (A : Trial.Data I.n) (i : Fin A.r) :
    {x | AtStage I A i.val x}.Finite := by
  apply Stages.finite_points (I := I) (w := A.rows) (M := A.M) _ i
  intro a
  obtain ⟨_,_,h,h',_⟩ := hb a
  simp [h,h']

private theorem tryingUnverifiedEquations_aux_resume
    (h : Prepared I w D A) (hb : tryingUnverifiedEquations_aux_box I R)
    (i : Fin A.r) (hs : tryingUnverifiedEquations_aux_slice (AtStage I A i.val) (A.rows i).w)
    (ht : ∃ x, AtStage I A (i.val+1) x)
    {f : Frame I.n} {rest} {q z : Vec ℤ I.n}
    (hp : tryingUnverifiedEquations_aux_callers I A D R rest (i.val+1) f.c)
    (hr : tryingUnverifiedEquations_aux_ready I A D R i f)
    (hq : Trial.query (tryingUnverifiedEquations_aux_width I)
      (digits (tryingUnverifiedEquations_aux_width I) f.c) (A.rows i).w f.ends = some q)
    (hz : tryingUnverifiedEquations_aux_best (AtStage I A i.val) q z) :
    tryingUnverifiedEquations_aux_valid I A D R
      (resume (A.rows i) (digits (tryingUnverifiedEquations_aux_width I) f.c)
        {f with stage := i.val+1, calls := f.calls+1} rest z) := by
  let c := digits (tryingUnverifiedEquations_aux_width I) f.c
  have he : AtStage I A (i.val+1) =
      fun x ↦ AtStage I A i.val x ∧ (A.rows i).w ⬝ᵥ x = (A.rows i).num :=
    funext fun x ↦ propext (tryingUnverifiedEquations_aux_next _ _)
  rw [he] at ht
  have hi (u v) (hu : AtStage I A i.val u) (hv : AtStage I A i.val v)
      (hc : c ⬝ᵥ u = c ⬝ᵥ v) : u = v :=
    (tryingUnverifiedEquations_aux_order hb hu hv f.c hc.le).2 hc.ge
  have hm (u v) (hu : AtStage I A i.val u) (hv : AtStage I A i.val v) :
      c ⬝ᵥ u - c ⬝ᵥ v < 1 + ∑ a, |c a| * tryingUnverifiedEquations_aux_width I a :=
    lt_of_le_of_lt (tryingUnverifiedEquations_aux_range hb hu hv c) (lt_add_of_pos_left _ one_pos)
  unfold resume
  rcases tryingUnverifiedEquations_aux_bracketStep hs (tryingUnverifiedEquations_aux_finite hb A i)
    ht hi (tryingUnverifiedEquations_aux_levelRange hb h i) hm hr hq hz with
    ⟨v,heq,hv⟩|⟨es,heq,hv⟩
  · simp only [c] at heq
    simp only [heq]
    rw [← he] at hv
    exact ⟨_,_,hp,tryingUnverifiedEquations_aux_unperturb hb hv⟩
  simp only [c] at heq
  simp only [heq]
  exact ⟨hp,Or.inr ⟨i,rfl,hv⟩⟩

private theorem tryingUnverifiedEquations_aux_active
    (h : Prepared I w D A) (hb : tryingUnverifiedEquations_aux_box I R)
    (hs : ∀ i : Fin A.r, tryingUnverifiedEquations_aux_slice (AtStage I A i.val) (A.rows i).w)
    (ht : ∀ j ≤ A.r, ∃ x, AtStage I A j x)
    {s t : Option (State I.n)}
    (hv : tryingUnverifiedEquations_aux_valid I A D R s)
    (he : Step I A D R (tryingUnverifiedEquations_aux_width I) s t) :
    tryingUnverifiedEquations_aux_valid I A D R t := by
  rcases s with _|⟨fs,_|z⟩
  · exact False.elim hv
  · rcases fs with _|⟨f,rest⟩
    · exact False.elim hv
    obtain ⟨hp,hf⟩ := hv
    simp only [Step] at he
    rcases hf with h₀|⟨i,hi,hr⟩
    · rw [ite_eq_left h₀] at he
      rcases he with ⟨_,hno⟩|⟨x,rfl,hx,ho⟩
      · exact (hno (ht 0 (Nat.zero_le _))).elim
      rw [h₀] at hp
      exact ⟨0,f.c,hp,tryingUnverifiedEquations_aux_unperturb hb ⟨hx,ho⟩⟩
    rw [ite_eq_right (show f.stage ≠ 0 by omega)] at he
    obtain ⟨j,hj,rfl⟩ := he
    have hji : j = i := by omega
    subst j
    obtain ⟨hcap,q,hq⟩ := tryingUnverifiedEquations_aux_query
      (d := tryingUnverifiedEquations_aux_width I) hr
    rw [Descend,ite_eq_left hcap,hq,Option.map_some]
    rw [hi] at hp
    have hc := tryingUnverifiedEquations_aux_callers.push hp hr hq
    rw [show ({f with stage := i.val+1,calls := f.calls+1} : Frame I.n) =
        {f with calls := f.calls+1} by rw [← hi]] at hc
    refine ⟨hc,?_⟩
    by_cases hi₀ : i.val = 0
    · exact Or.inl hi₀
    exact Or.inr ⟨⟨i.val-1,by omega⟩,by simp only; omega,Or.inl ⟨rfl,rfl⟩⟩
  obtain ⟨j,c,hf,hz⟩ := hv
  cases hf with
  | root => exact he.symm ▸ (show tryingUnverifiedEquations_aux_valid I A D R
      (some ⟨[],some z⟩) from ⟨_,_,.root,hz⟩)
  | @push rest f i q prev ready query =>
    simp only [Step,Nat.succ_ne_zero,ite_false] at he
    obtain ⟨j,hj,rfl⟩ := he
    have hji : j = i := by omega
    subst j
    exact tryingUnverifiedEquations_aux_resume h hb i (hs i) (ht _ i.isLt)
      prev ready query hz

private theorem tryingUnverifiedEquations_aux_optimum
    (h : Prepared I w D A) (hb : tryingUnverifiedEquations_aux_box I R)
    (hs : ∀ i : Fin A.r, tryingUnverifiedEquations_aux_slice (AtStage I A i.val) (A.rows i).w)
    {N : ℕ} {state raw : ℕ → Option (State I.n)} {ans : Option (Vec ℤ I.n)}
    (init : state 0 = some (initialStack I A))
    (steps : CheckedSteps I w D R A (tryingUnverifiedEquations_aux_width I) N state raw)
    (done : state N = ans.map (fun x ↦ State.mk [] (some x)))
    {y : Vec ℤ I.n} (hy : Original I w y) :
    ∃ x, ans = some x ∧ evaluate I.c.val x ≤ evaluate I.c.val y := by
  have ht : ∀ j ≤ A.r, ∃ x, AtStage I A j x := by
    intro j hj
    refine ⟨y,?_⟩
    induction hj using Nat.decreasingInduction with
    | self => exact (tryingUnverifiedEquations_aux_top h _).mpr hy
    | of_succ j hj ih =>
      exact ((tryingUnverifiedEquations_aux_next ⟨j,hj⟩ _).mp ih).1
  have hv : ∀ j ≤ N, tryingUnverifiedEquations_aux_valid I A D R (state j) := by
    intro j hj
    induction j with
    | zero =>
      rw [init]
      refine ⟨.root,?_⟩
      by_cases h₀ : A.r = 0
      · exact Or.inl h₀
      exact Or.inr ⟨⟨A.r-1,by omega⟩,by simp only; omega,Or.inl ⟨rfl,rfl⟩⟩
    | succ j ih =>
      obtain ⟨ha,hc⟩ := steps j hj
      have ht' := tryingUnverifiedEquations_aux_active h hb hs ht (ih (by omega)) ha
      rwa [hc,tryingUnverifiedEquations_aux_checked h ht']
  specialize hv N le_rfl
  rw [done] at hv
  cases ans with
  | none => exact False.elim hv
  | some x =>
    obtain ⟨_,_,hp,ho⟩ := hv
    cases hp
    refine ⟨x,rfl,?_⟩
    have le := ho.2 y ((tryingUnverifiedEquations_aux_top h y).mpr hy)
    apply (mul_le_mul_iff_right₀ (Certificates.posQ I.c)).mp
    rw [← tryingUnverifiedEquations_aux_price,← tryingUnverifiedEquations_aux_price]
    exact_mod_cast le

end

/-- Charge each remaining child call by a power of the branching bound.
Two units pay for popping the frame and handing the reply to its caller. -/
private def tryingUnverifiedEquations_aux_fuel (m : ℕ) : List (Frame n) → ℕ
  | [] => 0
  | f :: fs => (m - f.calls) * (m+4)^f.stage + 2 + tryingUnverifiedEquations_aux_fuel m fs

private def tryingUnverifiedEquations_aux_time (m : ℕ) : Option (State n) → ℕ
  | none => 0
  | some ⟨fs,p⟩ => tryingUnverifiedEquations_aux_fuel m fs + p.toList.length

private def tryingUnverifiedEquations_aux_count (k D R n : ℕ) :=
  let m := n*D*R+2
  m * (m+4)^k + 2

section
variable {I : Center.Data} {A : Trial.Data I.n} {D R : ℕ} {w : Fin k → OrderedRow I.n}

private def tryingUnverifiedEquations_aux_finished (I : Center.Data)
    (w : Fin k → OrderedRow I.n) (A : Trial.Data I.n) (s : Option (State I.n)) :=
  s = none ∨ ∃ x, s = some ⟨[],some x⟩ ∧ AtStage I A A.r x ∧ Original I w x

private theorem tryingUnverifiedEquations_aux_progress
    {f : Frame I.n} {fs p t}
    (he : Step I A D R (tryingUnverifiedEquations_aux_width I) (some ⟨f::fs,p⟩) t) :
    let m := I.n*D*R+2
    tryingUnverifiedEquations_aux_time m t <
      tryingUnverifiedEquations_aux_time m (some ⟨f::fs,p⟩) ∧ t ≠ some ⟨[],none⟩ := by
  intro m
  simp only [Step] at he
  split at he
  · rcases he with ⟨rfl,_⟩|⟨x,rfl,_⟩ <;>
      simp [tryingUnverifiedEquations_aux_time,tryingUnverifiedEquations_aux_fuel]
    omega
  obtain ⟨i,hi,he⟩ := he
  cases p with
  | none =>
    simp only [Descend] at he
    split at he
    next ha =>
      cases hq : Trial.query (tryingUnverifiedEquations_aux_width I)
          (digits (tryingUnverifiedEquations_aux_width I) f.c) (A.rows i).w f.ends with
      | none =>
        rw [hq] at he
        subst t
        simp [tryingUnverifiedEquations_aux_time,tryingUnverifiedEquations_aux_fuel]
      | some q =>
        rw [hq] at he
        subst t
        change f.calls < m at ha
        have h₁ : m - f.calls = m - (f.calls+1) + 1 := by omega
        have h₂ : 0 < (m+4)^i.val := by positivity
        simp only [Option.map_some,tryingUnverifiedEquations_aux_time,
          tryingUnverifiedEquations_aux_fuel,Option.toList_none,List.length_nil,hi,
          tsub_zero,add_zero,h₁,add_mul,one_mul]
        constructor
        · rw [pow_succ]
          linarith only [h₂]
        simp
    subst t
    simp [tryingUnverifiedEquations_aux_time,tryingUnverifiedEquations_aux_fuel]
  | some z =>
    simp only [resume] at he
    split at he <;> subst t <;>
      simp [tryingUnverifiedEquations_aux_time,tryingUnverifiedEquations_aux_fuel]

private theorem tryingUnverifiedEquations_aux_check (m : ℕ) {t : Option (State I.n)}
    (ht : t ≠ some ⟨[],none⟩) :
    tryingUnverifiedEquations_aux_time m (checkPoint I w A t) ≤
      tryingUnverifiedEquations_aux_time m t ∧
    (tryingUnverifiedEquations_aux_finished I w A (checkPoint I w A t) ∨
      ∃ f fs p, checkPoint I w A t = some ⟨f::fs,p⟩) := by
  rcases t with _|⟨_|⟨f,fs⟩,_|x⟩
  · exact ⟨le_rfl,.inl (.inl rfl)⟩
  · exact (ht rfl).elim
  · rw [checkPoint]
    split
    next h => exact ⟨le_rfl,.inl (.inr ⟨_,rfl,h⟩)⟩
    exact ⟨Nat.zero_le _,.inl (.inl rfl)⟩
  · exact ⟨le_rfl,.inr ⟨_,_,_,rfl⟩⟩
  rw [checkPoint]
  split
  · exact ⟨le_rfl,.inr ⟨_,_,_,rfl⟩⟩
  exact ⟨Nat.zero_le _,.inl (.inl rfl)⟩

private theorem tryingUnverifiedEquations_aux_finish {K N : ℕ}
    (hk : k ≤ K) (hn : tryingUnverifiedEquations_aux_count K D R I.n ≤ N)
    {state raw : ℕ → Option (State I.n)}
    (init : Start I w D A (tryingUnverifiedEquations_aux_width I) (state 0))
    (steps : CheckedSteps I w D R A (tryingUnverifiedEquations_aux_width I) N state raw) :
    tryingUnverifiedEquations_aux_finished I w A (state N) := by
  let m := I.n*D*R+2
  have ht : ∀ j ≤ N, tryingUnverifiedEquations_aux_finished I w A (state j) ∨
      (∃ f fs p, state j = some ⟨f::fs,p⟩) ∧
      j + tryingUnverifiedEquations_aux_time m (state j) ≤ N := by
    intro j hj
    induction j with
    | zero =>
      rcases init with ⟨_,⟨_,_,f,_⟩,he⟩|⟨_,he⟩
      · right
        have hle : A.r ≤ K := (Fin.le_of_embedding f.toEmbedding).trans hk
        rw [he]
        refine ⟨⟨_,_,_,rfl⟩,le_trans ?_ hn⟩
        simp only [initialStack,tryingUnverifiedEquations_aux_time,
          tryingUnverifiedEquations_aux_fuel,Option.toList_none,List.length_nil,
          tsub_zero,add_zero,zero_add,tryingUnverifiedEquations_aux_count]
        exact Nat.add_le_add_right (Nat.mul_le_mul_left m
          (Nat.pow_le_pow_right (by omega) hle)) _
      exact Or.inl (.inl he)
    | succ j ih =>
      obtain ⟨ha,hc⟩ := steps j hj
      rw [hc]
      rcases ih (by omega) with (h|⟨x,h,hx⟩)|⟨⟨f,fs,p,h⟩,ht⟩
      · rw [h] at ha
        exact Or.inl (.inl (by rw [show raw j = none from ha];rfl))
      · rw [h] at ha
        rw [show raw j = some ⟨[],some x⟩ from ha,checkPoint,ite_eq_left hx]
        exact .inl (.inr ⟨_,rfl,hx⟩)
      rw [h] at ha ht
      obtain ⟨hdec,hok⟩ := tryingUnverifiedEquations_aux_progress ha
      obtain ⟨hle,hf|hf⟩ := tryingUnverifiedEquations_aux_check (w := w) (A := A) m hok
      · exact Or.inl hf
      exact Or.inr ⟨hf,by have := hle.trans_lt hdec; unfold m at *; omega⟩
  rcases ht N le_rfl with hf|⟨⟨f,fs,p,h⟩,ht⟩
  · exact hf
  rw [h,tryingUnverifiedEquations_aux_time,tryingUnverifiedEquations_aux_fuel] at ht
  omega

end

section
variable {Ω : Type*} {E : Env Ω} {I : Ω → Center.Data} {j : Ω → ℕ}
    {A : ∀ u, Trial.Data (I u).n} {x : ∀ u, Vec ℤ (I u).n}
    {w : ∀ u, Fin (j u) → OrderedRow (I u).n}

/-! ### Verification of pending points -/

private def tryingUnverifiedEquations_aux_rows (A : Trial.Data n) : Value :=
  .vec A.r fun i ↦ .pair (A.rows i).input (.idx (A.M i))

private def tryingUnverifiedEquations_aux_frame (f : Frame n) : Value :=
  .pair (.idx f.stage) (.pair (.integerVector f.c)
    (.pair (.idx f.calls) (.ofList .integerVector f.ends)))

private theorem tryingUnverifiedEquations_aux_constraints
    (hi : SP E (fun u ↦ (I u).input)) (hx : SP E (fun u ↦ .integerVector (x u))) :
    SP E (fun u ↦ .bit (decide ((I u).sys.Contains (x u)))) := by
  have eq := (Run.matrixVecZ (A := fun u ↦ (I u).sys.T) (x := x) hi.snd.fst hx).heightsEq
    (y := fun u ↦ (I u).sys.b) hi.snd.snd.fst
  have lo : SP E (fun u ↦ .bit (decide (∀ a b, (I u).sys.lower a = some b → b ≤ x u a))) := by
    refine hx.len.all (R := fun u a ↦ ∀ b, (I u).sys.lower a = some b → b ≤ x u a) ?_
    intro F l ha
    have he := (hi.snd.snd.snd.fst.pull l).get (i := fun i ↦ i.2) ha
    refine (he.fst.holds.imp (he.snd.leQ ((hx.pull l).entry ha))).iff fun i ↦ ?_
    cases (I i.1).sys.lower i.2 <;> simp
  have up : SP E (fun u ↦ .bit (decide (∀ a b, (I u).sys.upper a = some b → x u a ≤ b))) := by
    refine hx.len.all (R := fun u a ↦ ∀ b, (I u).sys.upper a = some b → x u a ≤ b) ?_
    intro F l ha
    have he := (hi.snd.snd.snd.snd.fst.pull l).get (i := fun i ↦ i.2) ha
    refine (he.fst.holds.imp (((hx.pull l).entry ha).leQ he.snd)).iff fun i ↦ ?_
    cases (I i.1).sys.upper i.2 <;> simp
  exact (eq.conj (lo.conj up)).iff fun _ ↦ Iff.rfl

private theorem tryingUnverifiedEquations_aux_origCode
    (hw : SP E (fun u ↦ .vec (j u) fun i ↦ (w u i).input))
    (hx : SP E (fun u ↦ .integerVector (x u))) :
    SP E (fun u ↦ .bit (decide (∀ i, ((w u i).den : ℤ) * ((w u i).w ⬝ᵥ x u) = (w u i).num))) := by
  refine hw.len.all (R := fun u i ↦ ((w u i).den : ℤ) * ((w u i).w ⬝ᵥ x u) = (w u i).num) ?_
  intro F l hi
  have hr := (hw.pull l).get (i := fun i ↦ i.2) hi
  have hd := Run.dotZ (E := F) (x := fun i ↦ (w i.1 i.2).w) (y := fun i ↦ x i.1) hr.fst (hx.pull l)
  exact ((hr.snd.snd.mulQ hd).eqQ hr.snd.fst).iff fun i ↦ by norm_cast

private theorem tryingUnverifiedEquations_aux_rowsCode
    (hs : ∀ u, E.oracle u = silent)
    (ha : SP E (fun u ↦ tryingUnverifiedEquations_aux_rows (A u)))
    (hj : SP E (fun u ↦ .idx (j u))) (hx : SP E (fun u ↦ .integerVector (x u))) :
    ISP E (fun u ↦ .bit (decide (∀ i, let r := (A u).rows i
      if i.val < j u then r.w ⬝ᵥ x u = r.num else r.w ⬝ᵥ x u ≡ r.num [ZMOD ((A u).M i : ℤ)]))) := by
  let P := fun u (i : Fin (A u).r) ↦
    let r := (A u).rows i
    if i.val < j u then r.w ⬝ᵥ x u = r.num else r.w ⬝ᵥ x u ≡ r.num [ZMOD ((A u).M i : ℤ)]
  have ht : ISP E (fun u ↦ .vec (A u).r fun i ↦ .bit (decide (P u i))) := by
    refine (ha.len.integer hs).vec fun F l hi ↦ ?_
    have hr := (ha.pull l).get (i := fun i ↦ i.2) hi
    have hd := Run.dotZ (E := F) (x := fun i ↦ ((A i.1).rows i.2).w) (y := fun i ↦ x i.1)
      hr.fst.fst (hx.pull l)
    have hm : SP F (fun i ↦ .rat ((↑((A i.1).M i.2) : ℤ) : ℚ)) :=
      hr.snd.castQ.congr fun _ ↦ by simp
    have hy := hr.fst.snd.fst
    have hv := ISP.dividesZ (l.silent hs) hm (hy.subZ hd)
    refine hv.share (l.silent hs) fun U r h ↦ ?_
    refine (((hi.lt (hj.pull l)).pull r).ite ((hd.eqZ hy).pull r) h).integer
      ((r.trans l).silent hs) |>.congr fun i ↦ ?_
    simp only [P,Int.modEq_iff_dvd,id_eq]
    split_ifs <;> rfl
  refine ht.share hs fun F l h ↦ ?_
  exact (h.len.all (R := P) fun _ r hi ↦ (h.pull r).get (i := fun i ↦ i.2) hi).integer
    (l.silent hs)

private theorem tryingUnverifiedEquations_aux_verifyCode {R : Ω → ℕ} {stage : Ω → ℕ}
    {final : Ω → Prop} [DecidablePred final] (hs : ∀ u, E.oracle u = silent)
    (hi : SP E (fun u ↦ trialInput (I u) (w u) (R u)))
    (ha : SP E (fun u ↦ tryingUnverifiedEquations_aux_rows (A u)))
    (hf : SP E (fun u ↦ .bit (decide (final u))))
    (hj : SP E (fun u ↦ .idx (stage u))) (hx : SP E (fun u ↦ .integerVector (x u))) :
    ISP E (fun u ↦ .bit (decide (AtStage (I u) (A u) (stage u) (x u) ∧
      (final u → Original (I u) (w u) (x u))))) := by
  have ht := tryingUnverifiedEquations_aux_rowsCode (A := A) (x := x) hs ha hj hx
  have hl := Run.evaluateZ (L := fun u ↦ (I u).L) (x := x) hi.fst.fst hx hs
  have hb := tryingUnverifiedEquations_aux_constraints (I := I) (x := x) hi.fst hx
  have hw := tryingUnverifiedEquations_aux_origCode (I := I) (w := w) (x := x) hi.snd.snd hx
  refine (hl.pair ht).share hs fun U l h ↦ ?_
  have he := Run.elementEq (e := fun u ↦ (I u).L.e) (a := fun u ↦ evaluate (I u).L.γ (x u))
    (b := fun u ↦ (I u).L.r) h.fst (hi.fst.fst.snd.snd.pull l)
  have hfeas := (hb.pull l).conj he
  refine Run.integer (hs := l.silent hs) ?_
  exact ((hfeas.conj h.snd).conj ((hf.pull l).imp (hfeas.conj (hw.pull l)))).iff fun _ ↦ Iff.rfl

end

open Certificates (Act)

private def tryingUnverifiedEquations_aux_stage (A : Trial.Data n) : List (Frame n) → ℕ
  | [] => A.r
  | f :: _ => f.stage - 1

section
variable {Ω : Type*} {E : Env Ω} {I : Ω → Center.Data} {j R : Ω → ℕ}
    {A : ∀ u, Trial.Data (I u).n} {x : ∀ u, Vec ℤ (I u).n}
    {w : ∀ u, Fin (j u) → OrderedRow (I u).n}
    {fs : ∀ u, List (Frame (I u).n)}

private theorem tryingUnverifiedEquations_aux_stageCode
    (ha : SP E (fun u ↦ tryingUnverifiedEquations_aux_rows (A u)))
    (hf : SP E (fun u ↦ .ofList tryingUnverifiedEquations_aux_frame (fs u))) :
    SP E (fun u ↦ .idx (tryingUnverifiedEquations_aux_stage (A u) (fs u))) := by
  refine (hf.len.eq (Run.zero E)).branchOn ?_ ?_
  · intro F l
    refine (ha.len.pull l).congr fun i ↦ ?_
    rw [List.length_eq_zero_iff.mp i.2]
    rfl
  intro F l
  let k := fun i : {u // ¬ (fs u).length = 0} ↦
    (⟨0,Nat.pos_of_ne_zero i.2⟩ : Fin (fs i.1).length)
  have h := ((hf.pull l).get (i := k) (Run.zero F)).fst
  refine (h.sub (Run.one F)).congr fun i ↦ ?_
  have eq (L : List (Frame (I i.1).n)) (hp : 0 < L.length) :
      (L.get ⟨0,hp⟩).stage - 1 = tryingUnverifiedEquations_aux_stage (A i.1) L := by
    cases L
    · simp at hp
    rfl
  exact congrArg Value.idx (eq _ (Nat.pos_of_ne_zero i.2))

private theorem tryingUnverifiedEquations_aux_candidate
    (hs : ∀ u, E.oracle u = silent)
    (h : SP E (fun u ↦ tape (trialInput (I u) (w u) (R u)) (A u)
        (some ⟨fs u,some (x u)⟩))) :
    ISP E (fun u ↦ tape (trialInput (I u) (w u) (R u)) (A u)
      (checkPoint (I u) (w u) (A u) (some ⟨fs u,some (x u)⟩))) := by
  have hf : SP E (fun u ↦ .ofList tryingUnverifiedEquations_aux_frame (fs u)) := h.snd.snd.snd.fst
  have ha : SP E (fun u ↦ tryingUnverifiedEquations_aux_rows (A u)) := h.snd.snd.fst
  have hx : SP E (fun u ↦ .integerVector (x u)) :=
    h.snd.snd.snd.snd.snd.get (i := fun _ ↦ (⟨0,by decide⟩ : Fin 1)) (Run.zero E)
  have hc := tryingUnverifiedEquations_aux_verifyCode (I := I) (w := w) (R := R)
    (A := A) (x := x) hs h.snd.fst ha (hf.len.eq (Run.zero E))
    (tryingUnverifiedEquations_aux_stageCode (I := I) (A := A) (fs := fs) ha hf) hx
  refine hc.share hs fun F l ht ↦ ?_
  refine ((ht.ite (h.pull l) ((Run.no F).both (Run.no F))).integer
    (l.silent hs)).congr fun u ↦ ?_
  simp only [id_eq]
  cases fs u with
  | nil =>
    simp only [List.length_nil,tryingUnverifiedEquations_aux_stage,true_implies,checkPoint]
    split_ifs <;> rfl
  | cons f rest =>
    simp only [List.length_cons,Nat.succ_ne_zero,false_implies,and_true,
      tryingUnverifiedEquations_aux_stage,checkPoint]
    split_ifs <;> rfl

private theorem tryingUnverifiedEquations_aux_someCode
    {s : ∀ u, State (I u).n} (hs : ∀ u, E.oracle u = silent)
    (h : SP E (fun u ↦ tape (trialInput (I u) (w u) (R u)) (A u) (some (s u)))) :
    ISP E (fun u ↦ tape (trialInput (I u) (w u) (R u)) (A u)
      (checkPoint (I u) (w u) (A u) (some (s u)))) := by
  let C := fun u ↦ (s u).point.isSome = true
  refine ISP.branch (C := C) (h.snd.snd.snd.snd.fst.holds.integer hs) ?_ ?_
  · let l := E.on_lift C
    choose y hy using fun u : {u // C u} ↦ Option.isSome_iff_exists.mp u.2
    have e (u : {u // C u}) : s u.1 = ⟨(s u.1).stack,some (y u)⟩ := by rw [← hy]
    have hh := (h.pull l).congr (fun u ↦ congrArg
      (fun a ↦ tape (trialInput (I u.1) (w u.1) (R u.1)) (A u.1) (some a)) (e u))
    refine (tryingUnverifiedEquations_aux_candidate (I := fun u ↦ I u.1) (R := fun u ↦ R u.1)
      (w := fun u ↦ w u.1) (A := fun u ↦ A u.1) (fs := fun u ↦ (s u.1).stack)
      (x := y) (l.silent hs) hh).congr fun i ↦ ?_
    rw [← e]
  · let l := E.on_lift (fun u ↦ ¬ C u)
    refine ((h.pull l).integer (l.silent hs)).congr fun i ↦ ?_
    have hp : (s i.val).point = none := Option.not_isSome_iff_eq_none.mp i.property
    generalize s i.val = t at hp ⊢
    rcases t with ⟨_|⟨f,l⟩,p⟩ <;> simp only at hp <;> subst p <;> rfl

private theorem tryingUnverifiedEquations_aux_someAct
    {s : ∀ u, State (I u).n} (hs : ∀ u, E.oracle u = silent)
    (he : E.src = fun u ↦ tape (trialInput (I u) (w u) (R u)) (A u) (some (s u)))
    (hz : ∀ u, (I u).n = 0 → checkPoint (I u) (w u) (A u) (some (s u)) = some (s u)) :
    Act E (fun u ↦ tape (trialInput (I u) (w u) (R u)) (A u)
      (checkPoint (I u) (w u) (A u) (some (s u)))) := by
  have a : Act E (fun u ↦ tape (trialInput (I u) (w u) (R u)) (A u) (some (s u))) :=
    Act.arg E he
  have cost : Act E (fun u ↦ .fractions (I u).c) := a.snd.fst.fst.snd.snd.snd.snd.snd
  apply cost.fst.len.byZero
  · let F := E.on fun u ↦ (I u).n = 0
    have eq : F.src = fun i ↦ tape (trialInput (I i.1) (w i.1) (R i.1)) (A i.1)
        (some (s i.1)) := funext fun _ ↦ congrFun he _
    convert Act.arg F eq using 1
    funext i
    rw [hz _ i.2]
    rfl
  let F := E.on fun u ↦ ¬ (I u).n = 0
  have eq : F.src = fun i ↦ tape (trialInput (I i.1) (w i.1) (R i.1)) (A i.1)
      (some (s i.1)) := funext fun _ ↦ congrFun he _
  have aa := Act.arg F eq
  have cc : Act F (fun i ↦ .fractions (I i.1).c) := aa.snd.fst.fst.snd.snd.snd.snd.snd
  refine Act.beginInteger (eq.symm ▸ aa) cc (fun i ↦ Nat.pos_of_ne_zero i.2) ?_
  exact tryingUnverifiedEquations_aux_someCode (I := fun i ↦ I i.1) (w := fun i ↦ w i.1)
    (R := fun i ↦ R i.1) (A := fun i ↦ A i.1) (s := fun i ↦ s i.1)
    (fun i ↦ hs i.1) ((Run.arg F).congr (congrFun eq))

end

private structure tryingUnverifiedEquations_aux_site where
  I : Center.Data
  j : ℕ
  R : ℕ
  w : Fin j → OrderedRow I.n
  A : Trial.Data I.n
  s : Option (State I.n)
  zero : I.n = 0 → checkPoint I w A s = s

private def tryingUnverifiedEquations_aux_src (u : tryingUnverifiedEquations_aux_site) :=
  tape (trialInput u.I u.w u.R) u.A u.s

private def tryingUnverifiedEquations_aux_dst (u : tryingUnverifiedEquations_aux_site) :=
  tape (trialInput u.I u.w u.R) u.A (checkPoint u.I u.w u.A u.s)

/-- One verifier for every return, including candidate substitutions. -/
private theorem tryingUnverifiedEquations_aux_verifier :
    ∃ q : ICode, ∃ d e : ℕ, ∀ u : tryingUnverifiedEquations_aux_site,
      Runs q d e (tryingUnverifiedEquations_aux_src u).words (tryingUnverifiedEquations_aux_src u)
        fun out ↦ out = tryingUnverifiedEquations_aux_dst u := by
  let src := tryingUnverifiedEquations_aux_src
  let E := Certificates.make (fun u ↦ (src u).words) src Small.base
  let C := fun u : tryingUnverifiedEquations_aux_site ↦ u.s.isSome = true
  have ht : Act E (fun u ↦ .bit (decide (C u))) := by
    let tail := fun u ↦ match src u with
      | .pair _ y => y
      | _ => .bit false
    have e : src = fun u ↦ Value.pair (.bit (decide (C u))) (tail u) := by
      funext u
      simp only [C,tail,src,tryingUnverifiedEquations_aux_src]
      cases u.s <;> rfl
    exact (Act.arg E e).fst
  have act : Act E tryingUnverifiedEquations_aux_dst := by
    obtain ⟨_,test⟩ := ht
    refine Seed.Integral.split (E := E) (C := C) (a := tryingUnverifiedEquations_aux_dst)
      test ?_ ?_
    · choose s he using fun u : {u // C u} ↦ Option.isSome_iff_exists.mp u.2
      have hz (u : {u // C u}) : u.1.I.n = 0 →
          checkPoint u.1.I u.1.w u.1.A (some (s u)) = some (s u) := by
        rw [← he]
        exact u.1.zero
      have h := tryingUnverifiedEquations_aux_someAct (E := E.on C)
        (I := fun u ↦ u.1.I) (w := fun u ↦ u.1.w) (R := fun u ↦ u.1.R)
        (A := fun u ↦ u.1.A) (s := s) (fun _ ↦ rfl)
        (funext fun u ↦ congrArg (tape _ _) (he u)) hz
      have eq : (fun u : {u // C u} ↦ tryingUnverifiedEquations_aux_dst u.val) =
          fun u ↦ tape (trialInput u.1.I u.1.w u.1.R) u.1.A
            (checkPoint u.1.I u.1.w u.1.A (some (s u))) := by
        funext u; simp only [tryingUnverifiedEquations_aux_dst,he]
      rw [eq]
      exact h
    let F := E.on fun u ↦ ¬ C u
    have e : F.src = fun _ ↦ Value.pair (.bit false) (.bit false) := by
      funext i
      change src i.1 = _
      simp only [src,tryingUnverifiedEquations_aux_src,Option.not_isSome_iff_eq_none.mp i.2]
      rfl
    have eq : (fun i : {u // ¬ C u} ↦ tryingUnverifiedEquations_aux_dst i.1) =
        fun _ ↦ Value.pair (.bit false) (.bit false) := by
      funext i
      simp only [tryingUnverifiedEquations_aux_dst,Option.not_isSome_iff_eq_none.mp i.2]
      rfl
    rw [eq]
    exact Act.arg F e
  exact Act.finish (accept := fun u v ↦ v = tryingUnverifiedEquations_aux_dst u) act (fun _ ↦ rfl)

local notation "PB" => EquationProgram.Bound
local notation "Fast" => EquationProgram.Fast
local notation "envOf" => EquationProgram.env

open EquationProgram.Fast EquationProgram.labels

section
variable {D m r : ℕ} {M : Fin (r+1) → ℕ}

private theorem tryingUnverifiedEquations_aux_last (h : Moduli D m M) :
    M (Fin.last r) = modulus D r m := by
  rw [h]
  simp [not_lt_of_ge (Fin.le_last _),modulus,changeBound]

private theorem tryingUnverifiedEquations_aux_front (h : Moduli D m M) :
    Moduli D (m * M (Fin.last r)) (M ∘ Fin.castSucc) := by
  intro i
  have eq : m * ((∏ l : Fin r, if i < l then M l.castSucc else 1) * M (Fin.last r)) =
      m * M (Fin.last r) * ∏ l with i < l, M l.castSucc := by rw [prod_filter]; ring
  have hi := h i.castSucc
  rw [prod_filter,Fin.prod_univ_castSucc] at hi
  simpa only [Fin.castSucc_lt_last,ite_true,Fin.castSucc_lt_castSucc_iff,
    Fin.val_castSucc,eq,Function.comp_apply] using hi

private def tryingUnverifiedEquations_aux_result (X : Vec ℤ n → Prop) (c : Vec ℤ n) :
    Answer n → Prop
  | .infeasible => ¬∃ x, X x
  | .optimal x => tryingUnverifiedEquations_aux_best X c x
  | .unbounded _ _ => False

private def tryingUnverifiedEquations_aux_whole (c : Vec ℤ n) : Fractions n :=
  ⟨c,fun _ ↦ 1,fun _ ↦ Nat.one_pos⟩

private theorem tryingUnverifiedEquations_aux_tu {I : Center.Data} {R : ℕ}
    (hb : tryingUnverifiedEquations_aux_box I R) (c : Vec ℤ I.n) (a : Answer I.n)
    (h : (Center.Data.mk I.p I.n I.L I.sys (tryingUnverifiedEquations_aux_whole c)).problem.Correct a) :
    tryingUnverifiedEquations_aux_result I.problem.Feasible c a := by
  cases a with
  | infeasible => exact fun ⟨x,hx⟩ ↦ h x hx
  | optimal x =>
    refine ⟨h.1,fun y hy ↦ ?_⟩
    have le := h.2 y hy
    simp only [Center.Data.problem,tryingUnverifiedEquations_aux_whole,Fractions.val,
      Nat.cast_one,div_one,evaluate_eq_dot,dotProduct] at le
    unfold dotProduct
    exact_mod_cast le
  | unbounded x d =>
    have hz : d = 0 := by
      funext j
      obtain ⟨l,u,hl,hu,_⟩ := hb j
      exact le_antisymm (h.2.1.1.2.2 j u hu) (h.2.1.1.2.1 j l hl)
    have hc := h.2.2
    rw [hz] at hc
    simp [evaluate] at hc

private theorem tryingUnverifiedEquations_aux_solve {Ω : Type*} {X : Ω → Value}
    {R : Ω → ℕ} {I : Ω → Center.Data} {w : ∀ u, Fin r → OrderedRow (I u).n}
    {M : Ω → Fin r → ℕ} {c : ∀ u, Vec ℤ (I u).n}
    (hD : 1 ≤ D) (ht : ∀ u, TotallyUnimodular (I u).sys.T)
    (hb : ∀ u, tryingUnverifiedEquations_aux_box (I u) (R u))
    (hm : ∀ u, Moduli D (I u).L.m (M u))
    (hi : SP (envOf X) (fun u ↦ (I u).input))
    (hw : SP (envOf X) (fun u ↦ tryingUnverifiedEquations_aux_rows ⟨r,w u,M u⟩))
    (hc : SP (envOf X) (fun u ↦ .integerVector (c u))) :
    ∃ a : ∀ u, Answer (I u).n, Fast (fun u ↦ (I u).L.m) X (fun u ↦ .ipAnswer (a u)) ∧
    ∀ u, tryingUnverifiedEquations_aux_result (AtStage (I u) ⟨r,w u,M u⟩ 0) (c u) (a u) := by
  induction r generalizing I X with
  | zero =>
    let J := fun u ↦ Center.Data.mk (I u).p (I u).n (I u).L (I u).sys
      (tryingUnverifiedEquations_aux_whole (c u))
    have cc : SP (envOf X) (fun u ↦ .fractions (J u).c) :=
      hc.both (hc.len.vector fun F _ _ ↦ (Run.oneQ F).congr fun _ ↦ by
        simp [J,tryingUnverifiedEquations_aux_whole])
    have hj : SP (envOf X) (fun u ↦ (J u).input) :=
      hi.fst.both (hi.snd.fst.both (hi.snd.snd.fst.both (hi.snd.snd.snd.fst.both
        (hi.snd.snd.snd.snd.fst.both cc))))
    obtain ⟨a,ha,ho⟩ := tuCall J ht
    refine ⟨a,(ofSP hj).comp ha,fun u ↦ ?_⟩
    have e : AtStage (I u) ⟨0,w u,M u⟩ 0 = (I u).problem.Feasible := by
      funext x
      exact propext ⟨fun h ↦ h.1,fun h ↦ ⟨h,fun i ↦ Fin.elim0 i⟩⟩
    rw [e]
    exact tryingUnverifiedEquations_aux_tu (hb u) (c u) (a u) (ho u)
  | succ r ih =>
    let b := fun u ↦ M u (Fin.last r)
    have he (u) : b u = modulus D r (I u).L.m := tryingUnverifiedEquations_aux_last (hm u)
    have hp (u) : 0 < b u := (he u).symm ▸ positive r hD ((I u).L.e.symm 0).pos
    let J := fun u ↦ Center.Data.mk (I u).p (I u).n
      (EquationProgram.labels.extend (I u).L (w u (Fin.last r)) (b u) (hp u))
      (I u).sys (I u).c
    let B := fun u ↦ Trial.Data.mk r (w u ∘ Fin.castSucc) (M u ∘ Fin.castSucc)
    let Y := fun u ↦ Value.pair (J u).input (.pair (tryingUnverifiedEquations_aux_rows (B u))
      (.integerVector (c u)))
    have hY : ISP (envOf X) Y := by
      have hl := hw.get (i := fun _ ↦ Fin.last r) (Run.const _ r)
      have h' := extendCode (L := fun u ↦ (I u).L) (e := fun u ↦ w u (Fin.last r))
        (fun _ ↦ rfl) hi.fst hl.fst hl.snd hp
      have hf : SP (envOf X) (fun u ↦ tryingUnverifiedEquations_aux_rows (B u)) :=
        (Run.const _ r).vec fun _ l hj ↦
          (hw.pull l).get (i := fun i ↦ i.2.castSucc) hj
      exact (h'.pair (hi.snd.integer fun _ ↦ rfl)).pair ((hf.both hc).integer fun _ ↦ rfl)
    have hy : SP (envOf Y) Y := Run.arg _
    obtain ⟨a,ha,ho⟩ := ih (I := J) (w := fun u ↦ (B u).rows) (M := fun u ↦ (B u).M)
      (c := c) (X := Y) ht hb (fun u ↦ tryingUnverifiedEquations_aux_front (hm u))
      hy.fst hy.snd.fst hy.snd.snd
    refine ⟨a,(ofISP hY).comp ?_,fun u ↦ ?_⟩
    · have e : (fun u ↦ (J u).L.m) = fun u ↦ (I u).L.m * modulus D r (I u).L.m :=
        funext fun u ↦ congrArg ((I u).L.m * ·) (he u)
      rw [e] at ha
      exact ha.reindex (computed D r)
    have eq : AtStage (I u) ⟨r+1,w u,M u⟩ 0 = AtStage (J u) (B u) 0 := by
      funext x
      apply propext
      simp only [AtStage,J,B,Center.Data.problem,Instance.Feasible,
        EquationProgram.labels.extend_iff,not_lt_zero,ite_false,Function.comp_apply]
      constructor
      · rintro ⟨⟨ht,hl⟩,hw⟩
        exact ⟨⟨ht,hl,hw (Fin.last r)⟩,fun i ↦ hw i.castSucc⟩
      rintro ⟨⟨ht,hl,he⟩,hw⟩
      exact ⟨⟨ht,hl⟩,Fin.lastCases he hw⟩
    rw [eq]
    exact ho u

end

section
variable {Ω : Type*} {E : Env Ω} {n i : Ω → ℕ}
  {x y z c d : ∀ u, Vec ℤ (n u)} {w : ∀ u, OrderedRow (n u)}
  {A : ∀ u, Trial.Data (n u)} {src : Ω → Value}
  {f : ∀ u, Frame (n u)} {fs : ∀ u, List (Frame (n u))}

private theorem tryingUnverifiedEquations_aux_priceCode
    (hd : SP E (fun u ↦ .heights (d u))) (hc : SP E (fun u ↦ .heights (c u))) :
    SP E (fun u ↦ .heights (digits (d u) (c u))) := by
  have ht := hd.len.sumQ (x := fun u j ↦ (d u j : ℚ)) fun _ l hj ↦ (hd.pull l).entry hj
  have hb := ((Run.oneQ E).addQ (Run.oneQ E)).addQ ht
  have hn := hb.powQ hc.len
  refine hc.len.vector fun _ l hj ↦ ?_
  refine (((hn.pull l).mulQ ((hc.pull l).entry hj)).addQ ((hb.pull l).powQ hj)).congr fun _ ↦ ?_
  simp [digits,one_add_one_eq_two]

private theorem tryingUnverifiedEquations_aux_marginCode
    (hd : SP E (fun u ↦ .heights (d u))) (hc : SP E (fun u ↦ .heights (c u))) :
    SP E (fun u ↦ .rat ((1 + ∑ a, |c u a| * d u a : ℤ) : ℚ)) := by
  have ht := hd.len.sumQ (x := fun u j ↦ |(c u j : ℚ)| * d u j) fun _ l hj ↦
    ((hc.pull l).entry hj).absQ.mulQ ((hd.pull l).entry hj)
  exact ((Run.oneQ E).addQ ht).congr fun _ ↦ by simp

private theorem tryingUnverifiedEquations_aux_widthCode {I : Ω → Center.Data}
    (hi : SP E (fun u ↦ (I u).input)) :
    SP E (fun u ↦ .heights (tryingUnverifiedEquations_aux_width (I u))) := by
  have h := hi.snd.snd.snd
  refine h.fst.len.vector fun _ l hj ↦ ?_
  exact ((h.snd.fst.pull l).get (i := fun i ↦ i.2) hj).snd.subZ
    ((h.fst.pull l).get (i := fun i ↦ i.2) hj).snd

private theorem tryingUnverifiedEquations_aux_cons {B : Ω → Type} {e : ∀ u, B u → Value}
    {a : ∀ u, B u} {t : ∀ u, List (B u)}
    (h : SP E (fun u ↦ .list (e u) (a u :: t u))) :
    SP E (fun u ↦ e u (a u)) ∧ SP E (fun u ↦ .list (e u) (t u)) := by
  refine ⟨h.get (i := fun _ ↦ ⟨0,Nat.succ_pos _⟩) (Run.zero _),?_⟩
  have ht : SP E (fun u ↦ .idx (t u).length) := h.len.sub (Run.one E)
  exact ht.vec fun F l hi ↦ (h.pull l).get (i := fun i ↦ i.2.succ) (hi.add (Run.one F))

private theorem tryingUnverifiedEquations_aux_at {es : ∀ u, List (Vec ℤ (n u))}
    (he : SP E (fun u ↦ .list .integerVector (es u)))
    (hx : SP E (fun u ↦ .heights (x u))) (j : ℕ) :
    SP E (fun u ↦ .heights ((es u)[j]?.getD (x u))) := by
  refine ((Run.const E j).lt he.len).branchOn ?_ ?_
  · intro F l
    refine ((he.pull l).get (i := fun i ↦ ⟨j,i.property⟩) (Run.const F j)).congr fun i ↦ ?_
    rw [List.getElem?_eq_getElem i.property]
    rfl
  intro F l
  refine (hx.pull l).congr fun i ↦ ?_
  rw [List.getElem?_eq_none (le_of_not_gt i.property)]
  rfl

private def tryingUnverifiedEquations_aux_send {n : ℕ} (src : Value) (A : Trial.Data n)
    (rest : List (Frame n)) (x : Vec ℤ n) : Value :=
  tape src A (some ⟨rest,some x⟩)

private def tryingUnverifiedEquations_aux_wait {n : ℕ} (src : Value) (A : Trial.Data n)
    (rest : List (Frame n)) : Value := tape src A (some ⟨rest,none⟩)

private theorem tryingUnverifiedEquations_aux_sendCode (hs : SP E src)
    (ha : SP E (fun u ↦ tryingUnverifiedEquations_aux_rows (A u)))
    (hf : SP E (fun u ↦ .list tryingUnverifiedEquations_aux_frame (fs u)))
    (hx : SP E (fun u ↦ .heights (x u))) :
    SP E (fun u ↦ tryingUnverifiedEquations_aux_send (src u) (A u) (fs u) (x u)) :=
  (Run.yes E).both (hs.both (ha.both (hf.both ((Run.yes E).both
    (hx.singleton (e := fun _ ↦ Value.integerVector) (a := x))))))

private theorem tryingUnverifiedEquations_aux_waitCode (hs : SP E src)
    (ha : SP E (fun u ↦ tryingUnverifiedEquations_aux_rows (A u)))
    (hf : SP E (fun u ↦ .list tryingUnverifiedEquations_aux_frame (fs u))) :
    SP E (fun u ↦ tryingUnverifiedEquations_aux_wait (src u) (A u) (fs u)) :=
  (Run.yes E).both (hs.both (ha.both (hf.both ((Run.no E).both
    (Run.nil E (fun u ↦ @Value.integerVector (n u)))))))

private theorem tryingUnverifiedEquations_aux_descendCode {R : Ω → ℕ}
    (D : ℕ) (hs : SP E src)
    (ha : SP E (fun u ↦ tryingUnverifiedEquations_aux_rows (A u)))
    (hf : SP E (fun u ↦ .list tryingUnverifiedEquations_aux_frame (fs u)))
    (hp : SP E (fun u ↦ tryingUnverifiedEquations_aux_frame (f u)))
    (hi : SP E (fun u ↦ .idx (i u))) (hr : SP E (fun u ↦ .idx (R u)))
    (hd : SP E (fun u ↦ .heights (d u))) (hc : SP E (fun u ↦ .heights (c u)))
    (hw : SP E (fun u ↦ (w u).input)) :
    SP E (fun u ↦ tape (src u) (A u) (Descend (i u) D (R u) (d u) (c u) (w u) (f u) (fs u))) := by
  have push (q : ∀ u, Vec ℤ (n u)) (hq : SP E (fun u ↦ .heights (q u))) :
      SP E (fun u ↦ tryingUnverifiedEquations_aux_wait (src u) (A u)
        (⟨i u,q u,0,[]⟩ :: {f u with calls := (f u).calls+1} :: fs u)) := by
    refine tryingUnverifiedEquations_aux_waitCode hs ha (Run.cons (Run.cons hf ?_) ?_)
    · exact hp.fst.both (hp.snd.fst.both ((hp.snd.snd.fst.add (Run.one E)).both hp.snd.snd.snd))
    exact hi.both (hq.both ((Run.zero E).both (Run.nil E (fun u ↦ @Value.integerVector (n u)))))
  have he : SP E (fun u ↦ .list Value.integerVector (f u).ends) := hp.snd.snd.snd
  have hrow : SP E (fun u ↦ .heights (w u).w) := hw.fst
  have hm := tryingUnverifiedEquations_aux_marginCode hd hc
  have hx := tryingUnverifiedEquations_aux_at he hc 0
  have hy := tryingUnverifiedEquations_aux_at he hc 1
  have gap := (hrow.dotZ hy).subZ (hrow.dotZ hx)
  have sec := (gap.timesHeights hc).subHeights
    (((hc.dotZ hy).subZ (hc.dotZ hx)).timesHeights hrow)
  have low := hc.addHeights (hm.timesHeights hrow)
  have high := hc.subHeights (hm.timesHeights hrow)
  have cap := ((hc.len.mul (Run.const E D)).mul hr).add (Run.const E 2)
  have stop := (Run.no E).both (Run.no E)
  have pos := ((Run.zeroQ E).ltQ gap).iff (B := fun u ↦
    0 < (w u).w ⬝ᵥ ((f u).ends[1]?.getD (c u)) -
      (w u).w ⬝ᵥ ((f u).ends[0]?.getD (c u))) (fun _ ↦ by norm_cast)
  refine ((hp.snd.snd.fst.lt cap).ite ((he.len.eq (Run.zero E)).ite (push _ low)
    ((he.len.eq (Run.one E)).ite (push _ high)
    ((he.len.eq (Run.const E 2)).ite (pos.ite (push _ sec) stop) stop))) stop).congr fun u ↦ ?_
  simp only [Descend]
  split
  · rcases h : (f u).ends with _|⟨a,_|⟨b,_|⟨z,l⟩⟩⟩ <;>
      simp [Trial.query] <;> first | rfl | split <;> rfl
  rfl

end

private def tryingUnverifiedEquations_aux_update (src : Value) (A : Trial.Data n)
    (f : Frame n) (fs : List (Frame n)) : Update n → Value
  | .stop => noResult
  | .give x => tryingUnverifiedEquations_aux_send src A fs x
  | .keep es => tryingUnverifiedEquations_aux_wait src A ({f with ends := es} :: fs)

section
variable {Ω : Type*} {E : Env Ω} {n : Ω → ℕ}
  {x y z c : ∀ u, Vec ℤ (n u)} {w : ∀ u, OrderedRow (n u)}
  {A : ∀ u, Trial.Data (n u)} {src : Ω → Value}
  {f : ∀ u, Frame (n u)} {fs : ∀ u, List (Frame (n u))}

private theorem tryingUnverifiedEquations_aux_keep {es : ∀ u, List (Vec ℤ (n u))}
    (hs : SP E src)
    (ha : SP E (fun u ↦ tryingUnverifiedEquations_aux_rows (A u)))
    (hf : SP E (fun u ↦ .list tryingUnverifiedEquations_aux_frame (fs u)))
    (hp : SP E (fun u ↦ tryingUnverifiedEquations_aux_frame (f u)))
    (he : SP E (fun u ↦ .list Value.integerVector (es u))) :
    SP E (fun u ↦ tryingUnverifiedEquations_aux_update (src u) (A u) (f u) (fs u) (.keep (es u))) :=
  tryingUnverifiedEquations_aux_waitCode hs ha (Run.cons hf
    (hp.fst.both (hp.snd.fst.both (hp.snd.snd.fst.both he))))

private theorem tryingUnverifiedEquations_aux_exactCode {a : Ω → ℤ}
    (hs : ∀ u, E.oracle u = silent)
    (ha : SP E (fun u ↦ .rat (a u))) (hx : SP E (fun u ↦ .heights (x u))) :
    ISP E (fun u ↦ Value.pair (.bit (decide (0 < a u ∧ ∀ j, a u ∣ x u j)))
        (.heights fun j ↦ x u j / a u)) := by
  have hb : ISP E (fun u ↦ .vec (n u) fun j ↦ .bit (decide (a u ∣ x u j))) :=
    (hx.len.integer hs).vec fun _ l hj ↦ ISP.dividesZ (l.silent hs)
      (ha.pull l) ((hx.pull l).entry hj)
  refine ISP.pair ?_ ((hx.len.integer hs).vec fun _ l hj ↦
    ISP.quotientZ (l.silent hs) ((hx.pull l).entry hj) (ha.pull l))
  refine hb.share hs fun F l ht ↦ ?_
  have h := ht.len.all (R := fun u j ↦ a u ∣ x u j) fun _ r hj ↦
    (ht.pull r).get (i := fun i ↦ i.2) hj
  have hp := ((Run.zeroQ F).ltQ (ha.pull l)).iff (B := fun u ↦ 0 < a u)
    (fun _ ↦ by norm_cast)
  exact (hp.conj h).integer (l.silent hs)

private theorem tryingUnverifiedEquations_aux_pairCode
    (hx : SP E (fun u ↦ .heights (x u))) (hy : SP E (fun u ↦ .heights (y u))) :
    SP E (fun u ↦ .list Value.integerVector [x u,y u]) :=
  Run.cons (hy.singleton (e := fun _ ↦ Value.integerVector) (a := y)) hx

private theorem tryingUnverifiedEquations_aux_secantCode
    (silent' : ∀ u, E.oracle u = silent)
    (hs : SP E src)
    (ha : SP E (fun u ↦ tryingUnverifiedEquations_aux_rows (A u)))
    (hf : SP E (fun u ↦ .list tryingUnverifiedEquations_aux_frame (fs u)))
    (hp : SP E (fun u ↦ tryingUnverifiedEquations_aux_frame (f u)))
    (hc : SP E (fun u ↦ .heights (c u))) (hw : SP E (fun u ↦ (w u).input))
    (hx : SP E (fun u ↦ .heights (x u))) (hy : SP E (fun u ↦ .heights (y u)))
    (hz : SP E (fun u ↦ .heights (z u))) :
    ISP E (fun u ↦ tryingUnverifiedEquations_aux_update (src u) (A u) (f u) (fs u)
      (secantStep (fun v ↦ (w u).w ⬝ᵥ v) (w u).num (c u) (x u) (y u) (z u))) := by
  have hrow : SP E (fun u ↦ .heights (w u).w) := hw.fst
  have hl := hrow.dotZ hx
  have hr := hrow.dotZ hy
  have hm := hrow.dotZ hz
  have ht := hw.snd.fst
  have gap := hr.subZ hl
  have v := ((hr.subZ ht).timesHeights hx).addHeights ((ht.subZ hl).timesHeights hy)
  have h₁ := tryingUnverifiedEquations_aux_keep hs ha hf hp
    (tryingUnverifiedEquations_aux_pairCode hz hy)
  have h₂ := tryingUnverifiedEquations_aux_keep hs ha hf hp
    (tryingUnverifiedEquations_aux_pairCode hx hz)
  have inside := (hl.ltZ hm).conj (hm.ltZ hr)
  have improve := ((gap.mulQ ((hc.dotZ hz).subZ (hc.dotZ hx))).ltQ
    (((hc.dotZ hy).subZ (hc.dotZ hx)).mulQ (hm.subZ hl))).iff
    (B := fun u ↦ ((w u).w ⬝ᵥ y u - (w u).w ⬝ᵥ x u) * (c u ⬝ᵥ z u - c u ⬝ᵥ x u) <
      (c u ⬝ᵥ y u - c u ⬝ᵥ x u) * ((w u).w ⬝ᵥ z u - (w u).w ⬝ᵥ x u)) (fun _ ↦ by norm_cast)
  have bad := (gap.leQ (Run.zeroQ E)).iff
    (B := fun u ↦ (w u).w ⬝ᵥ y u - (w u).w ⬝ᵥ x u ≤ 0) (fun _ ↦ by norm_cast)
  refine (tryingUnverifiedEquations_aux_exactCode silent' gap v).share silent' fun F l h ↦ ?_
  have stop := (Run.no F).both (Run.no F)
  have give := tryingUnverifiedEquations_aux_sendCode (hs.pull l) (ha.pull l) (hf.pull l) h.snd
  refine (((bad.pull l).ite stop ((improve.pull l).ite
    ((inside.pull l).ite (((hm.ltZ ht).pull l).ite (h₁.pull l) (h₂.pull l)) stop)
    (h.fst.ite give stop))).integer (l.silent silent')).congr fun u ↦ ?_
  simp only [id_eq,secantStep,interpolateAt]
  split_ifs <;> rfl

private theorem tryingUnverifiedEquations_aux_resumeCode
    (silent' : ∀ u, E.oracle u = silent) (hs : SP E src)
    (ha : SP E (fun u ↦ tryingUnverifiedEquations_aux_rows (A u)))
    (hf : SP E (fun u ↦ .list tryingUnverifiedEquations_aux_frame (fs u)))
    (hp : SP E (fun u ↦ tryingUnverifiedEquations_aux_frame (f u)))
    (hc : SP E (fun u ↦ .heights (c u))) (hw : SP E (fun u ↦ (w u).input))
    (hz : SP E (fun u ↦ .heights (z u))) :
    ISP E (fun u ↦ tape (src u) (A u) (resume (w u) (c u) (f u) (fs u) (z u))) := by
  have he : SP E (fun u ↦ .list Value.integerVector (f u).ends) := hp.snd.snd.snd
  have hx := tryingUnverifiedEquations_aux_at he hc 0
  have hy := tryingUnverifiedEquations_aux_at he hc 1
  have hrow : SP E (fun u ↦ .heights (w u).w) := hw.fst
  have hm := hrow.dotZ hz
  have ht := hw.snd.fst
  have lo := tryingUnverifiedEquations_aux_keep hs ha hf hp
    (hz.singleton (e := fun _ ↦ Value.integerVector) (a := z))
  have hi := tryingUnverifiedEquations_aux_keep hs ha hf hp
    (tryingUnverifiedEquations_aux_pairCode hx hz)
  have give := tryingUnverifiedEquations_aux_sendCode hs ha hf hz
  refine (tryingUnverifiedEquations_aux_secantCode silent' hs ha hf hp hc hw hx hy hz).share
    silent' fun F l sec ↦ ?_
  have stop := (Run.no F).both (Run.no F)
  have h := he.len.pull l
  refine ((((hm.eqZ ht).pull l).ite (give.pull l)
    ((h.eq (Run.zero F)).ite (((hm.ltZ ht).pull l).ite (lo.pull l) stop)
    ((h.eq (Run.one F)).ite (((ht.ltZ hm).pull l).ite (hi.pull l) stop)
    ((h.eq (Run.const F 2)).ite sec stop)))).integer (l.silent silent')).congr fun u ↦ ?_
  have eq : tape (src u) (A u) (resume (w u) (c u) (f u) (fs u) (z u)) =
      tryingUnverifiedEquations_aux_update (src u) (A u) (f u) (fs u)
        (bracketStep (w u) (c u) (z u) (f u).ends) := by
    unfold resume
    cases bracketStep (w u) (c u) (z u) (f u).ends <;> rfl
  rw [eq]
  simp only [id_eq,bracketStep]
  by_cases hit : (w u).w ⬝ᵥ z u = (w u).num
  · simp only [ite_eq_left hit]; rfl
  simp only [ite_eq_right hit]
  have shapes (l : List (Vec ℤ (n u))) : l = [] ∨ (∃ a, l = [a]) ∨
      (∃ a b, l = [a,b]) ∨ ∃ a b y t, l = a::b::y::t := by
    rcases l with _|⟨a,_|⟨b,_|⟨y,l⟩⟩⟩ <;> simp
  rcases shapes (f u).ends with h'|⟨a,h'⟩|⟨a,b,h'⟩|⟨a,b,y,t,h'⟩ <;>
    simp [h'] <;> first | rfl | split <;> rfl

end

private def tryingUnverifiedEquations_aux_reply {n : ℕ} : Option (State n) → Answer n
  | some ⟨_,some x⟩ => .optimal x
  | _ => .infeasible

private theorem tryingUnverifiedEquations_aux_unique {I : Center.Data} {R : ℕ}
    {A : Trial.Data I.n} {t : Option (State I.n)} {fs} {c : Vec ℤ I.n}
    (hb : tryingUnverifiedEquations_aux_box I R)
    (hs : BaseStep I A (digits (tryingUnverifiedEquations_aux_width I) c) fs t)
    {a : Answer I.n} (ha : tryingUnverifiedEquations_aux_result (AtStage I A 0)
      (digits (tryingUnverifiedEquations_aux_width I) c) a) :
    a = tryingUnverifiedEquations_aux_reply t := by
  rcases hs with ⟨rfl,hno⟩|⟨x,rfl,hx,ho⟩
  · cases a with
    | infeasible => rfl
    | optimal x => exact (hno ⟨x,ha.1⟩).elim
    | unbounded => exact False.elim ha
  cases a with
  | infeasible => exact (ha ⟨x,hx⟩).elim
  | optimal y =>
    rw [(tryingUnverifiedEquations_aux_order hb ha.1 hx c (ha.2 x hx)).2 (ho y ha.1)]
    rfl
  | unbounded => exact False.elim ha

section
universe v
variable {Ω : Type v} {X : Ω → Value} {D K : ℕ} {I : Ω → Center.Data}
  {A : ∀ u, Trial.Data (I u).n} {R : Ω → ℕ} {src : Ω → Value}
  {f : ∀ u, Frame (I u).n} {fs : ∀ u, List (Frame (I u).n)}
  {t : ∀ u, Option (State (I u).n)}

private theorem tryingUnverifiedEquations_aux_baseCase
    (hD : 1 ≤ D) (ht : ∀ u, TotallyUnimodular (I u).sys.T)
    (hb : ∀ u, tryingUnverifiedEquations_aux_box (I u) (R u))
    (hm : ∀ u, Moduli D (I u).L.m (A u).M)
    (hk : ∀ u, (A u).r ≤ K)
    (hi : SP (envOf X) (fun u ↦ (I u).input))
    (ha : SP (envOf X) (fun u ↦ tryingUnverifiedEquations_aux_rows (A u)))
    (hc : SP (envOf X) (fun u ↦ .heights (f u).c))
    (he : ∀ u, BaseStep (I u) (A u) (digits (tryingUnverifiedEquations_aux_width (I u)) (f u).c)
      (fs u) (t u)) :
    Fast (fun u ↦ (I u).L.m) X (fun u ↦ .ipAnswer (tryingUnverifiedEquations_aux_reply (t u))) := by
  have exactSize {U : Type v} (g : U → Ω) (j : ℕ) (h : ∀ v, (A (g v)).r = j)
      (l : Lift (envOf (X ∘ g)) (envOf X) g) :
      Fast (fun v ↦ (I (g v)).L.m) (X ∘ g) (fun v ↦ .ipAnswer
        (tryingUnverifiedEquations_aux_reply (t (g v)))) := by
    let B := fun v ↦ A (g v)
    have split (v) : ∃ w M, B v = Trial.Data.mk j w M := by
      rw [← h v]; exact ⟨_,_,rfl⟩
    choose w M H using split
    have hh : SP (envOf (X ∘ g)) (fun v ↦ tryingUnverifiedEquations_aux_rows ⟨j,w v,M v⟩) :=
      (ha.pull l).congr fun v ↦ congrArg tryingUnverifiedEquations_aux_rows (H v)
    have hmi (v) : Moduli D (I (g v)).L.m (M v) := by
      have hmi : Moduli D (I (g v)).L.m (B v).M := hm _
      rwa [H] at hmi
    have hd := tryingUnverifiedEquations_aux_priceCode
      (tryingUnverifiedEquations_aux_widthCode (I := I) hi) hc
    obtain ⟨a,hp,ho⟩ := tryingUnverifiedEquations_aux_solve (I := I ∘ g)
      (R := R ∘ g) (w := w) (M := M) (c := fun v ↦ digits
        (tryingUnverifiedEquations_aux_width (I (g v))) (f (g v)).c)
      hD (fun v ↦ ht _) (fun v ↦ hb _) hmi (hi.pull l) hh (hd.pull l)
    refine hp.congr fun v ↦ congrArg Value.ipAnswer ?_
    apply tryingUnverifiedEquations_aux_unique (hb (g v)) (he (g v))
    rw [show A (g v) = _ from H v]
    exact ho v
  suffices ∀ (k : ℕ) (P : Ω → Prop) [DecidablePred P], (∀ u, P u → (A u).r ≤ k) →
      Fast (fun u : {i // P i} ↦ (I u.1).L.m) (fun u ↦ X u.val)
        (fun u ↦ .ipAnswer (tryingUnverifiedEquations_aux_reply (t u.val))) by
    have h := this K (fun _ ↦ True) (fun i _ ↦ hk i)
    exact h.pull fun u ↦ ⟨u,trivial⟩
  intro k
  induction k with
  | zero =>
    intro P _ h
    exact exactSize (U := {i // P i}) Subtype.val 0 (fun v ↦ Nat.eq_zero_of_le_zero (h _ v.2)) ((envOf X).on_lift P)
  | succ j ih =>
    intro P _ h
    let l := (envOf X).on_lift P
    let C := fun v : {u // P u} ↦ (A v.1).r = j + 1
    have test := (ha.len.pull l).eq (Run.const _ (j+1))
    refine branch (P := C) (ofSP test) ?_ ?_
    · exact exactSize (fun v : {i // C i} ↦ v.val.val) (j+1) (fun v ↦ v.2)
        ((((envOf X).on P).on_lift C).trans l)
    have hh := ih (fun u ↦ P u ∧ (A u).r ≠ j+1) fun u hu ↦
      Nat.le_of_lt_succ (lt_of_le_of_ne (h _ hu.1) hu.2)
    exact hh.pull fun v : {i // ¬ C i} ↦ ⟨v.1.1,v.1.2,v.2⟩

end

section
variable {Ω : Type*} {X : Ω → Value} {D K : ℕ} {I : Ω → Center.Data}
  {A : ∀ u, Trial.Data (I u).n} {R j : Ω → ℕ} {w : ∀ u, Fin (j u) → OrderedRow (I u).n}
  {f : ∀ u, Frame (I u).n} {fs : ∀ u, List (Frame (I u).n)}
  {p : ∀ u, Option (Vec ℤ (I u).n)} {t : ∀ u, Option (State (I u).n)}
  {src : Ω → Value} {m : Ω → ℕ}

private theorem tryingUnverifiedEquations_aux_returnCode {x : ∀ u, Option (Vec ℤ (I u).n)}
    (hs : SP (envOf X) src)
    (ha : SP (envOf X) (fun u ↦ tryingUnverifiedEquations_aux_rows (A u)))
    (hf : SP (envOf X) (fun u ↦ .list tryingUnverifiedEquations_aux_frame (fs u)))
    (hh : Fast m X (fun u ↦ .ipAnswer
      (tryingUnverifiedEquations_aux_reply ((x u).map (fun v ↦ State.mk (fs u) (some v)))))) :
    Fast m X (fun u ↦ tape (src u) (A u) ((x u).map (fun v ↦ State.mk (fs u) (some v)))) := by
  let C := fun u ↦ (x u).isSome = true
  have h : Fast m X (fun u ↦ .pair (.bit (decide (C u)))
      (if C u then .pair (.bit false) (.integerVector ((x u).getD 0)) else .bit false)) := by
    refine hh.congr fun u ↦ ?_
    unfold C
    cases x u <;> rfl
  refine h.fst.branch ?_ (ofSP (((Run.no _).both (Run.no _)).congr fun u ↦ ?_))
  · let g := @Subtype.val Ω C
    have hv : Fast (fun u ↦ m (g u)) (fun u ↦ X (g u)) (fun u ↦
        .pair (.bit false) (.integerVector ((x (g u)).getD 0))) :=
      (h.snd.pull g).congr fun u ↦ ite_eq_left u.property
    have st := ((ofSP (m := m) (hs.both (ha.both hf))).pull g).pair hv.snd
    refine st.post ?_
    have hsrc := Run.arg (envOf (fun u ↦ Value.pair ((src (g u)).pair
      ((tryingUnverifiedEquations_aux_rows (A (g u))).pair
        (.list tryingUnverifiedEquations_aux_frame (fs (g u)))))
      (.integerVector ((x (g u)).getD 0))))
    refine (tryingUnverifiedEquations_aux_sendCode (A := fun u ↦ A (g u))
        (fs := fun u ↦ fs (g u)) (x := fun u ↦ (x (g u)).getD 0)
        hsrc.fst.fst hsrc.fst.snd.fst hsrc.fst.snd.snd hsrc.snd).congr fun u ↦ ?_
    obtain ⟨v,hv'⟩ := Option.isSome_iff_exists.mp u.property
    simp only [g,hv']
    rfl
  · rw [Option.not_isSome_iff_eq_none.mp u.property]
    rfl

end

section
variable {Ω : Type*} {X : Ω → Value} {D K : ℕ} {I : Ω → Center.Data}
  {A : ∀ u, Trial.Data (I u).n} {R j : Ω → ℕ} {w : ∀ u, Fin (j u) → OrderedRow (I u).n}
  {f : ∀ u, Frame (I u).n} {fs : ∀ u, List (Frame (I u).n)}
  {p : ∀ u, Option (Vec ℤ (I u).n)} {t : ∀ u, Option (State (I u).n)}

private theorem tryingUnverifiedEquations_aux_stepCode
    (hD : 1 ≤ D) (ht : ∀ u, TotallyUnimodular (I u).sys.T)
    (hb : ∀ u, tryingUnverifiedEquations_aux_box (I u) (R u))
    (hm : ∀ u, Moduli D (I u).L.m (A u).M)
    (hk : ∀ u, (A u).r ≤ K)
    (hs : SP (envOf X) (fun u ↦ tape (trialInput (I u) (w u) (R u)) (A u)
      (some ⟨f u :: fs u,p u⟩)))
    (he : ∀ u, Step (I u) (A u) D (R u) (tryingUnverifiedEquations_aux_width (I u))
      (some ⟨f u :: fs u,p u⟩) (t u)) :
    Fast (fun u ↦ (I u).L.m) X (fun u ↦ tape (trialInput (I u) (w u) (R u)) (A u) (t u)) := by
  let E := envOf X
  let input := fun u ↦ trialInput (I u) (w u) (R u)
  have hx : SP E input := hs.snd.fst
  have hi : SP E (fun u ↦ (I u).input) := hx.fst
  have ha : SP E (fun u ↦ tryingUnverifiedEquations_aux_rows (A u)) := hs.snd.snd.fst
  have hl : SP E (fun u ↦ .list tryingUnverifiedEquations_aux_frame (f u :: fs u)) :=
    hs.snd.snd.snd.fst
  obtain ⟨hp,hf⟩ := tryingUnverifiedEquations_aux_cons (a := f) (t := fs)
    (e := fun _ ↦ tryingUnverifiedEquations_aux_frame) hl
  have hc : SP E (fun u ↦ .heights (f u).c) := hp.snd.fst
  let C := fun u ↦ (f u).stage = 0
  simp only [Step] at he
  refine branch (P := C) (ofSP (hp.fst.eq (Run.zero E))) ?_ ?_
  · let l := E.on_lift C
    let g := @Subtype.val Ω C
    have h (u : {u // C u}) : BaseStep (I (g u)) (A (g u))
        (digits (tryingUnverifiedEquations_aux_width (I (g u))) (f (g u)).c)
        (fs (g u)) (t (g u)) := by
      simpa only [ite_eq_left (show (f (g u)).stage = 0 from u.2)] using he (g u)
    have hq := tryingUnverifiedEquations_aux_baseCase (X := X ∘ g) (I := I ∘ g)
      (R := R ∘ g) (A := fun u ↦ A (g u)) (fs := fun u ↦ fs (g u))
      (f := fun u ↦ f (g u)) (t := fun u ↦ t (g u))
      hD (fun u ↦ ht _) (fun u ↦ hb _) (fun u ↦ hm _) (fun u ↦ hk _)
      (hi.pull l) (ha.pull l) (hc.pull l) h
    have ex (u : {u // C u}) : ∃ y : Option (Vec ℤ (I (g u)).n),
        t (g u) = y.map (fun a ↦ State.mk (fs (g u)) (some a)) := by
      rcases h u with ⟨ho,_⟩|⟨y,ho,_⟩
      · exact ⟨none,ho⟩
      exact ⟨some y,ho⟩
    choose y hy using ex
    refine (tryingUnverifiedEquations_aux_returnCode (I := I ∘ g) (A := fun u ↦ A (g u))
      (x := y) (fs := fun u ↦ fs (g u)) (hx.pull l) (ha.pull l) (hf.pull l)
      (hq.congr fun u ↦ by rw [hy]; rfl)).congr fun u ↦ ?_
    exact congrArg (tape _ _) (hy u).symm
  let B := fun u ↦ ¬ C u
  let l := E.on_lift B
  let g := @Subtype.val Ω B
  have h (u : {u // B u}) := he (g u)
  have hn (u) : (f (g u)).stage ≠ 0 := u.2
  simp only [hn,ite_false] at h
  choose i heq hstep using h
  have hidx : SP (E.on B) (fun u ↦ .idx (i u).val) :=
    ((hp.fst.pull l).sub (Run.one _)).congr fun u ↦ by simp [g,heq u]
  have hw := ((ha.pull l).get hidx).fst
  have hd := tryingUnverifiedEquations_aux_widthCode (I := I) hi
  have cost := tryingUnverifiedEquations_aux_priceCode hd hc
  let P := fun u ↦ (p (g u)).isSome = true
  refine ofISP (ISP.branch (C := P)
    ((hs.snd.snd.snd.snd.fst.pull l).holds.integer fun _ ↦ rfl) ?_ ?_)
  · let r := (E.on B).on_lift P
    let a := @Subtype.val {u // B u} P
    choose z hz using fun u : {u // P u} ↦ Option.isSome_iff_exists.mp u.2
    have hz' : SP ((E.on B).on P) (fun u ↦ .heights (z u)) := by
      have hv := hs.snd.snd.snd.snd.snd.pull (r.trans l)
      have hh : SP ((E.on B).on P) (fun u ↦ .list Value.integerVector [z u]) :=
        hv.congr fun u ↦ congrArg (Value.ofList Value.integerVector)
          (congrArg Option.toList (hz u))
      exact hh.get (i := fun _ ↦ ⟨0,by simp⟩) (Run.zero _)
    let b := r.trans l
    refine (tryingUnverifiedEquations_aux_resumeCode (A := fun u ↦ A (g (a u)))
      (f := fun u ↦ f (g (a u))) (fs := fun u ↦ fs (g (a u)))
      (w := fun u ↦ (A (g (a u))).rows (i (a u)))
      (fun _ ↦ rfl) (hx.pull b) (ha.pull b) (hf.pull b) (hp.pull b) (cost.pull b)
        (hw.pull r) hz').congr fun u ↦ ?_
    have h' := hstep (a u)
    rw [show p (g (a u)) = some (z u) from hz u] at h'
    exact congrArg (tape _ _) (Eq.symm h')
  let r := (E.on B).on_lift (fun u ↦ ¬ P u)
  let a := @Subtype.val {u // B u} (fun u ↦ ¬ P u)
  let b := r.trans l
  refine Run.integer (hs := fun _ ↦ rfl) ?_
  refine (tryingUnverifiedEquations_aux_descendCode (A := fun u ↦ A (g (a u)))
    (f := fun u ↦ f (g (a u))) (fs := fun u ↦ fs (g (a u)))
    (w := fun u ↦ (A (g (a u))).rows (i (a u))) D
    (hx.pull b) (ha.pull b) (hf.pull b) (hp.pull b) (hidx.pull r)
    (hx.snd.fst.pull b) (hd.pull b) (cost.pull b) (hw.pull r)).congr fun u ↦ ?_
  have h' := hstep (a u)
  rw [show p (g (a u)) = none from Option.not_isSome_iff_eq_none.mp u.2] at h'
  exact congrArg (tape _ _) (Eq.symm h')

end

/-! ### Existence and correctness of a checked trace -/

namespace tryingUnverifiedEquations_aux_trace

variable {I : Center.Data} {A : Trial.Data I.n} {D R K : ℕ} {w : Fin k → OrderedRow I.n}

private def legal (A : Trial.Data n) (s : Option (State n)) :=
  ∀ v, s = some v → ∀ f ∈ v.stack, f.stage ≤ A.r

private theorem advance (hb : tryingUnverifiedEquations_aux_box I R)
    {s : Option (State I.n)} (h : legal A s) :
    ∃ t, Step I A D R (tryingUnverifiedEquations_aux_width I) s t ∧ legal A t := by
  rcases s with _|⟨_|⟨f,fs⟩,p⟩
  · exact ⟨none,rfl,h⟩
  · exact ⟨_,rfl,h⟩
  have hm := h _ rfl
  simp only [List.forall_mem_cons] at hm
  simp only [Step]
  by_cases hf : f.stage = 0
  · simp only [hf,ite_true]
    by_cases hx : ∃ x, AtStage I A 0 x
    · have ht : Set.Finite {x | AtStage I A 0 x} := by
        apply (Set.finite_Icc (fun a ↦ (I.sys.lower a).getD 0)
          (fun a ↦ (I.sys.upper a).getD 0)).subset
        intro x (hx : AtStage I A 0 x)
        constructor <;> intro a <;> obtain ⟨l,u,hl,hu,_⟩ := hb a
        · simpa [hl] using hx.1.1.2.1 a _ hl
        simpa [hu] using hx.1.1.2.2 a _ hu
      obtain ⟨x,hx,ho⟩ := Set.exists_min_image _
        (fun y ↦ digits (tryingUnverifiedEquations_aux_width I) f.c ⬝ᵥ y) ht hx
      refine ⟨_,.inr ⟨x,rfl,hx,ho⟩,?_⟩
      rintro v hv; cases hv
      exact hm.2
    exact ⟨none,.inl ⟨rfl,hx⟩,by simp [legal]⟩
  let i : Fin A.r := ⟨f.stage-1,by have := hm.1; omega⟩
  simp only [hf,ite_false]
  cases p with
  | none =>
    refine ⟨_,⟨i,by simp [i]; omega,rfl⟩,?_⟩
    unfold Descend
    split
    · generalize Trial.query .. = q
      cases q with
      | none => simp [legal]
      | some q =>
        rintro v hv
        cases hv
        simp [hm.1,i.isLt.le]; exact hm.2
    simp [legal]
  | some z =>
    refine ⟨_,⟨i,by simp [i]; omega,rfl⟩,?_⟩
    unfold resume
    split
    · rintro v hv; cases hv; exact hm.2
    · rintro v hv; cases hv; simp [hm.1]; exact hm.2
    simp [legal]

private theorem steps (hb : tryingUnverifiedEquations_aux_box I R)
    {s : Option (State I.n)} (init : Start I w D A (tryingUnverifiedEquations_aux_width I) s)
    (N : ℕ) : ∃ state raw, state 0 = s ∧
      CheckedSteps I w D R A (tryingUnverifiedEquations_aux_width I) N state raw := by
  let S := {t // legal A t}
  have start : legal A s := by
    rcases init with ⟨_,_,rfl⟩|⟨_,rfl⟩ <;> simp [legal,initialStack]
  choose out ho hl using fun t : S ↦ advance (D := D) hb t.2
  let step : S → S := fun t ↦ ⟨checkPoint I w A (out t),by
    have h := hl t
    generalize out t = q at *
    unfold checkPoint
    split <;> first | exact h | split <;> first | exact h | simp [legal]⟩
  let run : ℕ → S := Nat.rec ⟨s,start⟩ (fun _ ↦ step)
  exact ⟨fun i ↦ (run i).1,fun i ↦ out (run i),rfl,fun i _ ↦ ⟨ho _,rfl⟩⟩

/-- The two obligations of preparation under the height promises. -/
private def safe (I : Center.Data) (w : Fin k → OrderedRow I.n) (D : ℕ)
    (A : Trial.Data I.n) (s : Option (State I.n)) : Prop :=
  PrefixBounds I.sys.T w D → (∃ x, Original I w x) →
    Prepared I w D A ∧ s = some (initialStack I A) ∧
      ∀ i : Fin A.r, tryingUnverifiedEquations_aux_slice (AtStage I A i.val) (A.rows i).w

private theorem specification (hb : tryingUnverifiedEquations_aux_box I R) (hk : k ≤ K)
    {s : Option (State I.n)} (init : Start I w D A (tryingUnverifiedEquations_aux_width I) s)
    (ok : safe I w D A s) :
    let N := tryingUnverifiedEquations_aux_count K D R I.n
    ∃ state raw ans, state 0 = s ∧ Specification I w D R A N state raw ans := by
  intro N
  obtain ⟨state,raw,rfl,h⟩ := steps hb init N
  have opt {ans : Option (Vec ℤ I.n)}
      (he : state N = ans.map (fun x ↦ State.mk [] (some x)))
      (hp : PrefixBounds I.sys.T w D) {y} (hy : Original I w y) :
      ∃ x, ans = some x ∧ evaluate I.c.val x ≤ evaluate I.c.val y := by
    obtain ⟨ha,hi,hs⟩ := ok hp ⟨_,hy⟩
    exact tryingUnverifiedEquations_aux_optimum ha hb hs hi h he hy
  rcases tryingUnverifiedEquations_aux_finish hk (N := N) le_rfl init h with he|⟨x,he,_,hx⟩
  · refine ⟨state,raw,none,rfl,init,h,he,?_⟩
    rintro hp ⟨y,hy⟩
    obtain ⟨_,hf,_⟩ := opt (ans := none) he hp hy
    cases hf
  refine ⟨state,raw,some x,rfl,init,h,he,hx,?_⟩
  intro hp y hy
  obtain ⟨z,hz,hle⟩ := opt (ans := some x) he hp hy
  cases hz
  exact hle

end tryingUnverifiedEquations_aux_trace

/-! ### Preparation without height promises

The rank increase at each row determines which equations to retain. On the
retained system we use the pivot construction of Claim 10.A. The auxiliary
height used to witness independence never enters the computation. Only the
supplied bound D is used in the divisor search and the coefficient test.
-/

namespace tryingUnverifiedEquations_aux_reduce
open Circuits (columns realMat μ)
open MinorBounds (realVec)
variable {r j q : ℕ} {T : Mat ℤ p n} {w : Fin k → OrderedRow n}

private theorem row_rank {ι : Type} [Fintype ι] (M : Matrix ι (Fin n) ℤ) :
    Module.finrank ℝ (columns Mᵀ) = (overQ M).rank := by
  rw [Distance.columns_rank]
  exact rank_transpose (overQ M)

private theorem same {ι κ : Type} [Fintype ι] [Fintype κ] {A : Matrix ι (Fin n) ℚ}
    {B : Matrix κ (Fin n) ℚ} {b : ι → ℚ} {c : κ → ℚ}
    (hr : A.rank = B.rank) (hs : ∃ x, A *ᵥ x = b)
    (hi : ∀ x, A *ᵥ x = b → B *ᵥ x = c) (x : Vec ℚ n) :
    A *ᵥ x = b ↔ B *ᵥ x = c := by
  obtain ⟨z,hz⟩ := hs
  have hw := hi z hz
  have sub : LinearMap.ker A.mulVecLin ≤ LinearMap.ker B.mulVecLin := by
    intro d hd
    change A *ᵥ d = 0 at hd
    have h := hi (z+d) (by rw [mulVec_add,hz,hd,add_zero])
    rw [mulVec_add,hw] at h
    exact add_left_cancel (h.trans (add_zero c).symm)
  have hk := Submodule.eq_of_le_of_finrank_eq sub (by
    have h₁ := A.mulVecLin.finrank_range_add_finrank_ker
    have h₂ := B.mulVecLin.finrank_range_add_finrank_ker
    unfold Matrix.rank at hr
    omega)
  have he : (x-z) ∈ LinearMap.ker A.mulVecLin ↔ (x-z) ∈ LinearMap.ker B.mulVecLin := by rw [hk]
  change A *ᵥ (x-z) = 0 ↔ B *ᵥ (x-z) = 0 at he
  rwa [mulVec_sub,mulVec_sub,hz,hw,sub_eq_zero,sub_eq_zero] at he

private theorem rows_le (T : Mat ℤ p n) (U : Submodule ℝ (Vec ℝ n)) :
    columns Tᵀ ≤ U ↔ ∀ i, MinorBounds.realVec (T i) ∈ U := by
  rw [columns,range_mulVecLin,Submodule.span_le,Set.range_subset_iff]
  rfl

private abbrev pick (T : Mat ℤ p n) := Greedy.order (overQ T) ∅ rfl
private abbrev reduced (T : Mat ℤ p n) := T.submatrix (pick T) id

private theorem pick_li (T : Mat ℤ p n) : LinearIndependent ℚ (overQ (reduced T)).row :=
  (Greedy.order_spec (overQ T) ∅ rfl).2

private theorem pick_space (T : Mat ℤ p n) : columns Tᵀ = columns (reduced T)ᵀ := by
  symm
  apply Submodule.eq_of_le_of_finrank_eq
  · rw [rows_le]
    exact fun i ↦ (rows_le T _).mp le_rfl (pick T i)
  rw [← (RowBound.indep_iff _).mp (pick_li T),Fintype.card_fin,row_rank]

private def size (f : Fin r ↪o Fin k) (j : ℕ) :=
  (univ.filter fun i ↦ (f i).val < j).card

private theorem size_le (f : Fin r ↪o Fin k) (j : ℕ) : size f j ≤ r :=
  (card_filter_le ..).trans_eq (by simp)

private theorem seen (f : Fin r ↪o Fin k) (j : ℕ) (i : Fin r) :
    i.val < size f j ↔ (f i).val < j := by
  have h : (univ.filter fun l ↦ l < i).card = i.val := by
    rw [show univ.filter (fun l ↦ l < i) = Iio i by ext; simp,Fin.card_Iio]
  by_cases hi : (f i).val < j
  · rw [iff_true_intro hi,iff_true,← h]
    apply card_lt_card
    refine ⟨fun l hl ↦ mem_filter.mpr ⟨mem_univ _,?_⟩,fun hs ↦ ?_⟩
    · exact lt_trans (show (f l).val < (f i).val from f.strictMono (mem_filter.mp hl).2) hi
    exact lt_irrefl _ (mem_filter.mp (hs (mem_filter.mpr ⟨mem_univ i,hi⟩))).2
  rw [iff_false_intro hi,iff_false,not_lt,← h]
  exact card_le_card fun l hl ↦ mem_filter.mpr ⟨mem_univ _,
    f.lt_iff_lt.mp (show (f l).val < (f i).val from
      lt_of_lt_of_le (mem_filter.mp hl).2 (le_of_not_gt hi))⟩

private theorem before (f : Fin r ↪o Fin k) (i : Fin r) : size f (f i).val = i.val := by
  unfold size
  rw [show (univ.filter fun l ↦ (f l).val < (f i).val) = Iio i by
    ext l; simp only [mem_filter,mem_univ,true_and,mem_Iio]; exact f.lt_iff_lt,Fin.card_Iio]

private theorem after (f : Fin r ↪o Fin k) (i : Fin r) : size f ((f i).val+1) = i.val+1 := by
  unfold size
  rw [show (univ.filter fun l ↦ (f l).val < (f i).val+1) = Iic i by
    ext l; simp only [mem_filter,mem_univ,true_and,mem_Iic,Nat.lt_succ_iff]; exact f.le_iff_le,
    Fin.card_Iic]

private def changeAt (T : Mat ℤ p n) (w : Fin k → OrderedRow n) (i : Fin k) :=
  (overQ (H T w i.val i.isLt.le)).rank < (overQ (H T w (i.val+1) i.isLt)).rank

private def chosen (T : Mat ℤ p n) (w : Fin k → OrderedRow n) :=
  univ.filter (changeAt T w)

private abbrev keep (T : Mat ℤ p n) (w : Fin k → OrderedRow n) :=
  (chosen T w).orderEmbOfFin rfl

private theorem kept (i : Fin k) :
    changeAt T w i ↔ ∃ l, keep T w l = i := by
  change _ ↔ i ∈ Set.range (keep T w)
  rw [keep,range_orderEmbOfFin]
  simp [chosen]

private theorem spaces (T : Mat ℤ p n) (w : Fin k → OrderedRow n) (j : ℕ) (hj : j ≤ k) :
    let f := keep T w
    columns (H T w j hj)ᵀ =
      columns (H (reduced T) (w ∘ f) (size f j) (size_le f j))ᵀ := by
  intro f
  let U := columns (H (reduced T) (w ∘ f) (size f j) (size_le f j))ᵀ
  have hu : columns Tᵀ ≤ U ∧ ∀ l, (f l).val < j → realVec (w (f l)).w ∈ U := by
    rw [pick_space,rows_le]
    simp only [← seen]
    exact (RowBound.prefix_le _ (size_le f j)).mp le_rfl
  apply le_antisymm
  · suffices ∀ b (h : b ≤ k), b ≤ j → columns (H T w b h)ᵀ ≤ U from this j hj le_rfl
    intro b hb hbj
    induction b with
    | zero =>
      rw [RowBound.prefix_le,← rows_le]
      exact ⟨hu.1,fun i h ↦ (Nat.not_lt_zero _ h).elim⟩
    | succ b ih =>
      let i : Fin k := ⟨b,hb⟩
      have le := ih i.isLt.le (by omega)
      by_cases hi : changeAt T w i
      · rw [RowBound.next_le i,RowBound.frame_eq]
        obtain ⟨l,hl⟩ := (kept i).mp hi
        refine ⟨le,?_⟩
        change realVec (w i).w ∈ U
        rw [← hl]; exact hu.2 l (by change (keep T w l).val < j; rw [hl]; exact hbj)
      have hsub := (RowBound.next_le (T := T) (w := w) i).mp
        (le_refl (columns (H T w _ i.isLt)ᵀ))
      rw [RowBound.frame_eq] at hsub
      have eq := Submodule.eq_of_le_of_finrank_le hsub.1 (by
        rw [row_rank,row_rank]; exact le_of_not_gt hi)
      exact eq ▸ le
  rw [RowBound.prefix_le,← rows_le,← pick_space]
  have h := (RowBound.prefix_le (T := T) (w := w) j hj).mp le_rfl
  exact ⟨(rows_le T _).mpr h.1,fun i hi ↦ h.2 _ ((seen _ _ _).mp hi)⟩

private theorem spacesAt (T : Mat ℤ p n) (w : Fin k → OrderedRow n)
    (j : ℕ) (hj : j ≤ k) (l : ℕ) (hl : l ≤ (chosen T w).card)
    (he : size (keep T w) j = l) :
    columns (H T w j hj)ᵀ = columns (H (reduced T) (w ∘ keep T w) l hl)ᵀ := by
  subst l; apply spaces

private theorem rank_eq (T : Mat ℤ p n) (w : Fin k → OrderedRow n)
    (l : ℕ) (hl : l ≤ (chosen T w).card) :
    (overQ (H (reduced T) (w ∘ keep T w) l hl)).rank = (overQ T).rank + l := by
  have upper := Matrix.rank_le_card_height (overQ (H (reduced T) (w ∘ keep T w) l hl))
  simp only [Fintype.card_sum,Fintype.card_fin] at upper
  apply le_antisymm upper
  clear upper
  induction l with
  | zero =>
    rw [← row_rank (H _ _ _ _)]
    have hh : (overQ T).rank = Module.finrank ℝ (columns (reduced T)ᵀ) := by
      exact (row_rank T).symm.trans (by rw [pick_space])
    exact hh.le.trans (Submodule.finrank_mono
      ((rows_le _ _).mpr ((RowBound.prefix_le _ _).mp le_rfl).1))
  | succ l ih =>
    let i : Fin (chosen T w).card := ⟨l,hl⟩
    let f := keep T w
    have ht : changeAt T w (f i) := (kept _).mpr ⟨_,rfl⟩
    unfold changeAt at ht
    rw [← row_rank,← row_rank,spacesAt T w _ (f i).isLt.le _ i.isLt.le (before f i),
      spacesAt T w _ (f i).isLt _ hl (after f i),row_rank,row_rank] at ht
    exact Nat.succ_le_of_lt ((ih i.isLt.le).trans_lt ht)

private theorem prefixSpace (T : Mat ℤ p n) (w : Fin k → OrderedRow n)
    (l : ℕ) (hl : l ≤ (chosen T w).card) :
    ∃ j hj, columns (H T w j hj)ᵀ =
      columns (H (reduced T) (w ∘ keep T w) l hl)ᵀ := by
  rcases lt_or_eq_of_le hl with h|rfl
  · let i : Fin (chosen T w).card := ⟨l,h⟩
    refine ⟨_,(keep T w i).isLt.le,?_⟩
    exact spacesAt T w _ _ _ _ (before (keep T w) i)
  exact ⟨k,le_rfl,spacesAt T w k le_rfl _ _ (by simp [size])⟩

private theorem retained {D : ℕ} (ht : TotallyUnimodular T) (hd : 1 ≤ D)
    (hp : PrefixBounds T w D) : Retained (reduced T) (w ∘ keep T w) D := by
  refine ⟨ht.submatrix _ _,hd,fun j hj ↦ ?_,?_⟩
  · obtain ⟨j,hj,e⟩ := prefixSpace T w j hj
    rw [← e]; exact hp _ _
  rw [RowBound.indep_iff,row_rank,rank_eq,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin]

private theorem arbitraryHeight (T : Mat ℤ p n) (w : Fin k → OrderedRow n) :
    ∃ D, 1 ≤ D ∧ PrefixBounds T w D := by
  let d (i : Fin (k+1)) := μ (columns (H T w i.val (Nat.le_of_lt_succ i.isLt))ᵀ)
  exact ⟨univ.sup d + 1,by omega,fun j hj ↦ (le_sup (f := d) (mem_univ
    (⟨j,Nat.lt_succ_of_le hj⟩ : Fin (k+1)))).trans (Nat.le_succ _)⟩

private def targets (b : Vec ℤ p) (w : Fin k → OrderedRow n) (j : ℕ) (hj : j ≤ k) :=
  Sum.elim (intVec ℚ b) (fun l : Fin j ↦ (RowBound.rhs w).val (l.castLE hj))

private theorem system (T : Mat ℤ p n) (b : Vec ℤ p) (w : Fin k → OrderedRow n)
    (j : ℕ) (hj : j ≤ k) (x : Vec ℚ n) :
    PrefixSolution T b w j x ↔ overQ (H T w j hj) *ᵥ x = targets b w j hj := by
  constructor
  · rintro ⟨ht,hw⟩
    funext l
    cases l with
    | inl l => exact congrFun ht l
    | inr l => exact (RowBound.condition _ _).mp (hw (l.castLE hj) l.isLt)
  intro h
  exact ⟨funext fun l ↦ congrFun h (.inl l),fun i hi ↦
    (RowBound.condition _ _).mpr (congrFun h (.inr ⟨_,hi⟩))⟩

private theorem solutions {b : Vec ℤ p} (hc : ∃ x, PrefixSolution T b w k x)
    (j : ℕ) (hj : j ≤ k) (x : Vec ℚ n) :
    PrefixSolution T b w j x ↔ PrefixSolution (reduced T) (b ∘ pick T)
      (w ∘ keep T w) (size (keep T w) j) x := by
  rw [system _ _ _ j hj,system _ _ _ _ (size_le _ j)]
  refine same (by rw [← row_rank,← row_rank,spaces]) ?_ ?_ x
  · obtain ⟨z,ht,hw⟩ := hc
    exact ⟨z,(system _ _ _ _ _ _).mp ⟨ht,fun i _ ↦ hw i i.isLt⟩⟩
  intro y hy
  obtain ⟨ht,hw⟩ := (system _ _ _ _ _ _).mpr hy
  exact (system _ _ _ _ _ _).mp ⟨funext fun i ↦ congrFun ht (pick T i),
    fun i hi ↦ hw _ ((seen _ _ _).mp hi)⟩

open RowBound

private def orient (z : Vec ℤ n) : ℤ := if ∃ a, 0 < z a then 1 else -1

private theorem orient_cases (z : Vec ℤ n) : orient z = 1 ∨ orient z = -1 := by
  unfold orient; split <;> simp

private theorem positiveEntry {z : Vec ℤ n} (hz : z ≠ 0) :
    ∃ e, 0 < (orient z • z) e := by
  unfold orient
  split
  next h => simpa using h
  next h =>
    obtain ⟨e,he⟩ := Function.ne_iff.mp hz
    have h' : ¬ 0 < z e := fun h' ↦ h ⟨e,h'⟩
    exact ⟨e,by simp; exact lt_of_le_of_ne (le_of_not_gt h') he⟩

private def unitRow (c : Vec ℤ n) (e : Fin n) : Vec ℚ n :=
  (c e : ℚ)⁻¹ • intVec ℚ c

private theorem scale_abs {D : ℕ} {x c : Vec ℤ n}
    (hc : c = orient (divided D x) • divided D x) (a : Fin n) :
    (x a).natAbs = divisor D x * (c a).natAbs := by
  have h := congrArg Int.natAbs (congrFun (scale_divided D x) a)
  simp only [Pi.smul_apply,smul_eq_mul,Int.natAbs_mul,Int.natAbs_natCast] at h
  rcases orient_cases (divided D x) with hs|hs <;> simp [hc,hs,h]

/-- A clearing multiplier up to D exposes the content among the tested divisors. -/
private theorem lower {D d : ℕ} {x c : Vec ℤ n} {e : Fin n}
    (hc : c = orient (divided D x) • divided D x) (he : 0 < c e)
    (hd : 0 < d) (hu : d ≤ D) {z : Vec ℤ n}
    (hz : (d : ℚ) • unitRow c e = intVec ℚ z) :
    (c e).natAbs ≤ d := by
  let g := univ.gcd fun a ↦ (x a).natAbs
  have hm := (divisor_ok D x).1
  have hx : x e ≠ 0 := Int.natAbs_ne_zero.mp (by
    rw [scale_abs hc]; exact mul_ne_zero hm.ne' (Int.natAbs_ne_zero.mpr he.ne'))
  have hgp : 0 < g := Nat.pos_of_ne_zero fun hg ↦
    hx (Int.natAbs_eq_zero.mp (gcd_eq_zero_iff.mp hg _ (mem_univ e)))
  have mul : (x e).natAbs ∣ d*g := by
    unfold g
    rw [← show normalize d = d by simp,← Finset.gcd_mul_left]
    apply Finset.dvd_gcd
    intro a _
    have h := congrFun hz a
    change (d : ℚ) * ((c e : ℚ)⁻¹ * (c a : ℚ)) = (z a : ℚ) at h
    have he' : (c e : ℚ) ≠ 0 := by exact_mod_cast he.ne'
    have eq : (d : ℤ) * c a = c e * z a := by
      have : (d : ℚ) * (c a : ℚ) = (c e : ℚ) * (z a : ℚ) := by rw [← h]; field_simp
      exact_mod_cast this
    have hv := congrArg Int.natAbs eq
    simp only [Int.natAbs_mul,Int.natAbs_natCast] at hv
    refine ⟨(z a).natAbs,?_⟩
    rw [scale_abs hc,scale_abs hc,mul_left_comm,hv,mul_assoc]
  have hl := Nat.le_of_dvd (Nat.mul_pos hd hgp) mul
  have hg := divisor_large (D := D) (t := g) ⟨hgp,fun a ↦
    Int.natCast_dvd.mpr (gcd_dvd (mem_univ a))⟩ hx (hl.trans (Nat.mul_le_mul_right _ hu))
  apply Nat.le_of_mul_le_mul_left _ hm
  rw [← scale_abs hc,mul_comm _ d]
  exact hl.trans (Nat.mul_le_mul_left _ hg)

private theorem test {D : ℕ} {x c : Vec ℤ n} {e : Fin n}
    (hc : c = orient (divided D x) • divided D x) (he : 0 < c e)
    {a b : ℤ} (hb : b ≠ 0) :
    let t := (c e : ℚ)⁻¹ * (a / (b : ℚ))
    let row : OrderedRow n := ⟨c,a / b,1,by decide⟩
    ((∀ i, (c i).natAbs ≤ D) ∧ b ∣ a → Normalize (unitRow c e) t D row) ∧
      ((∃ u, Normalize (unitRow c e) t D u) → (∀ i, (c i).natAbs ≤ D) ∧ b ∣ a) := by
  intro t row
  have hq : (c e : ℚ) ≠ 0 := by exact_mod_cast he.ne'
  have hq' : ((c e).natAbs : ℚ) = (c e : ℚ) := by
    rw [← Int.cast_natCast,Int.natAbs_of_nonneg he.le]
  have hv : ((c e).natAbs : ℚ) • unitRow c e = intVec ℚ c := by
    rw [hq',unitRow,smul_smul,mul_inv_cancel₀ hq,one_smul]
  have ht : ((c e).natAbs : ℚ) * t = a / (b : ℚ) := by
    unfold t; rw [hq',← mul_assoc,mul_inv_cancel₀ hq,one_mul]
  have hp := Int.natAbs_pos.mpr he.ne'
  constructor
  · rintro ⟨hw,hm⟩
    refine ⟨_,⟨⟨hp,c,hv⟩,?_⟩,hw e,hv,hw,rfl,?_⟩
    · rintro d ⟨hd,z,hz⟩
      by_cases hl : d ≤ D
      · exact lower hc he hd hl hz
      exact (hw e).trans (le_of_not_ge hl)
    rw [ht,div_eq_iff (Int.cast_ne_zero.mpr hb)]
    exact_mod_cast (Int.ediv_mul_cancel hm).symm
  rintro ⟨u,d,⟨⟨hd,z,hz⟩,hl⟩,hu,hr,hw,_,ht'⟩
  have eq := le_antisymm (hl ⟨hp,c,hv⟩) (lower hc he hd hu hz)
  subst d
  have heq : c = u.w := by
    funext j
    exact Int.cast_injective (α := ℚ) (congrFun (hv.symm.trans hr) j)
  rw [ht,div_eq_iff (Int.cast_ne_zero.mpr hb),mul_comm] at ht'
  exact ⟨heq.symm ▸ hw, u.num, by exact_mod_cast ht'⟩

open Certificates MinorBounds
variable {D B : ℕ} {b : Vec ℤ p} {x : Vec ℚ n}

private abbrev residual (h : Retained T w B) (i : Fin k) :=
  raw (frameAt T w i) (pivot h i) (w i).w

private abbrev vec (D : ℕ) (h : Retained T w B) (i : Fin k) :=
  divided D (residual h i)

private abbrev den (D : ℕ) (h : Retained T w B) (i : Fin k) : ℤ :=
  (factor (rhs w) : ℤ) * divisor D (residual h i)

private theorem den_ne (D : ℕ) (h : Retained T w B) (i : Fin k) : den D h i ≠ 0 :=
  mul_ne_zero (Int.natCast_ne_zero.mpr (Certificates.positive _).ne')
    (Int.natCast_ne_zero.mpr (divisor_ok _ _).1.ne')

private theorem scaled (D : ℕ) (h : Retained T w B) (i : Fin k) (hx : PrefixSolution T b w i.val x) :
    (den D h i : ℚ) * (intVec ℚ (vec D h i) ⬝ᵥ x) = (numer b h i : ℚ) ↔
      ((w i).den : ℚ) * (intVec ℚ (w i).w ⬝ᵥ x) = (w i).num := by
  let A := frameAt T w i
  let K := pivot h i
  let c := coeff A K (w i).w
  let m := factor (rhs w)
  let d := divisor D (raw A K (w i).w)
  have he : (d : ℚ) • intVec ℚ (vec D h i) =
      (orderedDet A K : ℚ) • intVec ℚ (w i).w - overQ A *ᵥ intVec ℚ c := by
    rw [← show intVec ℚ (A *ᵥ c) = overQ A *ᵥ intVec ℚ c from funext ((Int.castRingHom ℚ).map_mulVec A c)]
    ext j
    have eq := congrFun (scale_divided D (raw A K (w i).w)) j
    change (d : ℤ) * vec D h i j = orderedDet A K * (w i).w j - (A *ᵥ c) j at eq
    simp only [Pi.smul_apply,intVec,smul_eq_mul,Pi.sub_apply]
    exact_mod_cast eq
  have hn : (numer b h i : ℚ) = (orderedDet A K : ℚ) *
      (m * (rhs w).val i) - intVec ℚ c ⬝ᵥ (m • ((overQ A)ᵀ *ᵥ x)) := by
    have ht := firstRows hx
    have hr := congrFun (cleared (rhs w)) i
    rw [Pi.smul_apply, smul_eq_mul] at hr
    rw [← hr, ← Nat.cast_smul_eq_nsmul ℚ, ← ht]
    simp only [numer,Int.cast_sub,Int.cast_mul]
    exact congrArg (_ - ·) ((Int.castRingHom ℚ).map_dotProduct c (baseTargets b w i))
  have hh : (den D h i : ℚ) = m * (d : ℚ) := by simp [den,d,m,A,K]
  have hp : (orderedDet A K : ℚ) ≠ 0 := by exact_mod_cast pivot_ne h i
  have hm : (m : ℚ) ≠ 0 := (posQ _).ne'
  rw [condition,hh,hn,mul_assoc,← smul_eq_mul (d : ℚ),← smul_dotProduct,he,sub_dotProduct,
    smul_dotProduct,smul_eq_mul,
    ← Nat.cast_smul_eq_nsmul ℚ,dotProduct_smul,smul_eq_mul,dotProduct_mulVec,vecMul_transpose,mul_sub,sub_left_inj,
    mul_left_comm, mul_right_inj' hp, mul_right_inj' hm]

private def row (D : ℕ) (b : Vec ℤ p) (h : Retained T w B) (i : Fin k) : OrderedRow n :=
  let s := orient (vec D h i)
  ⟨s • vec D h i, (s * numer b h i) / den D h i,1,by decide⟩

private def passes (D : ℕ) (b : Vec ℤ p) (h : Retained T w B) (i : Fin k) :=
  (∀ a, ((row D b h i).w a).natAbs ≤ D) ∧ den D h i ∣ orient (vec D h i) * numer b h i

private theorem bind (T : Mat ℤ p n) (b : Vec ℤ p) (w : Fin k → OrderedRow n)
    (i : Fin k) (x : Vec ℚ n) :
    PrefixSolution T b w (i.val+1) x ↔ PrefixSolution T b w i.val x ∧
      ((w i).den : ℚ) * (intVec ℚ (w i).w ⬝ᵥ x) = (w i).num := by
  constructor
  · rintro ⟨ht,hw⟩
    exact ⟨⟨ht,fun j hj ↦ hw j (by omega)⟩,hw _ (by omega)⟩
  rintro ⟨⟨ht,hw⟩,hh⟩
  refine ⟨ht,fun j hj ↦ ?_⟩
  rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hl|hl
  · exact hw j hl
  rw [Fin.ext hl]
  exact hh

private theorem strict (b : Vec ℤ p) (h : Retained T w B) (i : Fin k) :
    ∃ x, PrefixSolution T b w i.val x ∧ ¬PrefixSolution T b w (i.val+1) x := by
  let v := Function.update (rhs w).val i ((rhs w).val i + 1)
  obtain ⟨x,hx⟩ := h.2.2.2.mulVec_surjective (Sum.elim (intVec ℚ b) v)
  refine ⟨x,⟨funext fun a ↦ congrFun hx (.inl a),fun l hl ↦ ?_⟩,fun he ↦ ?_⟩
  · rw [condition,← Function.update_of_ne (show l ≠ i by omega) ((rhs w).val i + 1) (rhs w).val]
    exact congrFun hx (.inr l)
  have h₁ := (condition i x).mp (he.2 i (by omega))
  have h₂ : intVec ℚ (w i).w ⬝ᵥ x = v i := congrFun hx (.inr i)
  simp [v,h₁] at h₂

private theorem vec_ne (D : ℕ) (h : Retained T w B) (i : Fin k) : vec D h i ≠ 0 := by
  obtain ⟨y,hy,hn⟩ := strict (0 : Vec ℤ p) h i
  obtain ⟨x,hx⟩ := h.2.2.2.mulVec_surjective (targets 0 w k le_rfl)
  have hx' := (system T 0 w k le_rfl x).mpr hx
  have he := (scaled D h i ⟨hx'.1,fun j _ ↦ hx'.2 j j.isLt⟩).mpr (hx'.2 i i.isLt)
  intro hz
  apply hn
  rw [bind]
  refine ⟨hy,(scaled D h i hy).mp ?_⟩
  rw [← he,hz,show intVec ℚ (0 : Vec ℤ n) = 0 by ext; simp [intVec],zero_dotProduct,zero_dotProduct]

private def level (D : ℕ) (b : Vec ℤ p) (h : Retained T w B) (i : Fin k) :=
  ((orient (vec D h i) * numer b h i : ℤ) : ℚ) / (den D h i : ℚ)

private theorem conditionRow (D : ℕ) (h : Retained T w B) (i : Fin k)
    (hx : PrefixSolution T b w i.val x) :
    intVec ℚ (row D b h i).w ⬝ᵥ x = level D b h i ↔ PrefixSolution T b w (i.val+1) x := by
  rw [bind,and_iff_right hx,← scaled D h i hx,level,eq_div_iff (Int.cast_ne_zero.mpr (den_ne _ _ _))]
  have e : intVec ℚ (row D b h i).w = (orient (vec D h i) : ℚ) • intVec ℚ (vec D h i) := by
    ext; simp [row,intVec]
  have hs : (orient (vec D h i) : ℚ) ≠ 0 := by
    rcases orient_cases (vec D h i) with hs|hs <;> simp [hs]
  rw [e,smul_dotProduct,smul_eq_mul,Int.cast_mul (orient _) _,mul_assoc,mul_right_inj' hs,mul_comm]

private theorem preserves (h : Retained T w B) (ok : ∀ i, passes D b h i)
    (j : ℕ) (hj : j ≤ k) (x : Vec ℚ n) :
    PrefixSolution T b w j x ↔ PrefixSolution T b (row D b h) j x := by
  induction j with
  | zero => simp [PrefixSolution]
  | succ j ih =>
    let i : Fin k := ⟨j,hj⟩
    rw [bind _ _ (row D b h) i,← ih i.isLt.le]
    have eq : ((row D b h i).num : ℚ) = level D b h i := by
      rw [level,eq_div_iff (Int.cast_ne_zero.mpr (den_ne _ _ _))]
      exact_mod_cast (Int.ediv_mul_cancel (ok i).2)
    rw [eq,show (row D b h i).den = 1 from rfl,Nat.cast_one,one_mul]
    constructor
    · intro hx
      have hh := ((bind T b w i x).mp hx).1
      exact ⟨hh,(conditionRow D h i hh).mpr hx⟩
    exact fun ⟨hh,he⟩ ↦ (conditionRow D h i hh).mp he

private theorem vec_mem {U : Submodule ℝ (Vec ℝ n)} (D : ℕ) (h : Retained T w B) (i : Fin k) (hu : columns (frameAt T w i) ≤ U) :
    realVec (vec D h i) ∈ U ↔ realVec (w i).w ∈ U := by
  let A := frameAt T w i
  let K := pivot h i
  let x := (w i).w
  let c := coeff A K x
  let d := divisor D (raw A K x)
  have hd : (d : ℝ) ≠ 0 := by exact_mod_cast (divisor_ok D (raw A K x)).1.ne'
  have ht : (orderedDet A K : ℝ) ≠ 0 := by exact_mod_cast pivot_ne h i
  have he : (d : ℝ) • realVec (vec D h i) =
      (orderedDet A K : ℝ) • realVec x - realVec (A *ᵥ c) := by
    ext j
    have eq := congrFun (scale_divided D (raw A K x)) j
    change (d : ℤ) * vec D h i j = orderedDet A K * x j - (A *ᵥ c) j at eq
    simp only [Pi.smul_apply,realVec,smul_eq_mul,Pi.sub_apply]
    exact_mod_cast eq
  have hm : realVec (A *ᵥ c) ∈ U := by
    rw [realVec_mulVec]
    exact hu ⟨realVec c,rfl⟩
  rw [← U.smul_mem_iff hd,he, U.sub_mem_iff_left hm,U.smul_mem_iff ht]

private theorem rowSpan (D : ℕ) (b : Vec ℤ p) (h : Retained T w B) :
    let v := row D b h;
    ∀ j hj, columns (H T w j hj)ᵀ = columns (H T v j hj)ᵀ := by
  intro v j
  induction j with
  | zero =>
    intro hj
    apply le_antisymm
    · rw [prefix_le]
      exact ⟨((prefix_le _ hj).mp le_rfl).1, fun i hi ↦ by omega⟩
    rw [prefix_le]
    exact ⟨((prefix_le _ hj).mp le_rfl).1, fun i hi ↦ by omega⟩
  | succ j ih =>
    intro hj
    let i : Fin k := ⟨j,hj⟩
    have e : columns (frameAt T w i) = columns (frameAt T v i) := by
      rw [frame_eq,frame_eq]
      exact ih _
    have iff (U : Submodule ℝ (Vec ℝ n)) :
        columns (H T w (i.val+1) i.isLt)ᵀ ≤ U ↔ columns (H T v (i.val+1) i.isLt)ᵀ ≤ U := by
      rw [next_le i,next_le i,← e]
      apply and_congr_right
      intro hh
      rw [← vec_mem D h i hh]
      change _ ↔ realVec (orient (vec D h i) • vec D h i) ∈ U
      have eh (a : Vec ℤ n) : realVec (-a) = - realVec a := by ext; simp [realVec]
      rcases orient_cases (vec D h i) with hs|hs <;> simp [hs,eh]
    exact le_antisymm ((iff _).mpr le_rfl) ((iff _).mp le_rfl)

private theorem normalRow (b : Vec ℤ p) (h : Retained T w D) : Normalized T (row D b h) D := by
  refine ⟨⟨h.1,h.2.1,?_,?_⟩,?_⟩
  · intro j hj
    rw [← rowSpan D b h j hj]
    exact h.2.2.1 _ _
  · rw [indep_iff,← rowSpan D b h,← indep_iff]
    exact h.2.2.2
  intro i
  have he : μ (columns (prepend (frameAt T w i) (w i).w)) ≤ D := by
    rw [next_eq]; exact h.2.2.1 _ _
  have ha : μ (columns (frameAt T w i)) ≤ D := by rw [frame_eq]; exact h.2.2.1 _ _
  have hl : ∀ a, (vec D h i a).natAbs ≤ D := divided_le (pivot_ne h i) he
  refine ⟨rfl,fun a ↦ ?_,fun f hf ↦ ?_⟩
  · rcases orient_cases (vec D h i) with hs|hs <;> simpa [row,hs] using hl a
  rw [← orthRows,← rowSpan D b h,← frame_eq _ _ i,← transpose_transpose (frameAt T w i),
    orthRows] at hf
  have hb : (vec D h i ⬝ᵥ f).natAbs ≤ D^2 := divided_gain (pivot_ne h i) ha he hf
  rcases orient_cases (vec D h i) with hs|hs <;> simpa [row,hs] using hb

private theorem passes_of_solution (h : Retained T w D) {y : Vec ℤ n}
    (hy : PrefixSolution T b w k (intVec ℚ y)) : ∀ i, passes D b h i := by
  intro i
  exact ⟨((normalRow b h).2 i).2.1,dvd_mul_of_dvd_right (required h hy i) _⟩

private theorem cleared (h : Retained T w B) (i : Fin k) (D : ℕ) (b : Vec ℤ p)
    (j : Fin (p+i.val)) : (row D b h i).w (pivot h i j) = 0 := by
  simp [row,vec,divided,residual,raw_zero]

private theorem basisColumns {I : Center.Data} {v : Fin k → OrderedRow I.n}
    (h : Retained (reduced I.sys.T) (v ∘ keep I.sys.T v) B)
    (i : Fin (chosen I.sys.T v).card) :
    let f := keep I.sys.T v
    let M := overQ (H I.sys.T v (f i).val (f i).isLt.le)
    let a := pivot h i
    LinearIndependent ℚ (M.col ∘ a) ∧ M.rank = (overQ I.sys.T).rank + i.val := by
  intro f M a
  constructor
  · let g : Fin ((overQ I.sys.T).rank + i.val) → Fin I.p ⊕ Fin (f i).val :=
      Fin.append (Sum.inl ∘ pick I.sys.T) (fun j ↦ Sum.inr
        ⟨(f (j.castLE i.isLt.le)).val,f.strictMono (show j.castLE i.isLt.le < i from j.isLt)⟩)
    apply LinearIndependent.of_comp (LinearMap.funLeft ℚ ℚ g)
    have eq : (LinearMap.funLeft ℚ ℚ g) ∘ (M.col ∘ a) =
        overQ (frameAt (reduced I.sys.T) (v ∘ f) i) ∘ a := by
      funext l j
      change M (g j) (a l) = ((stack (reduced I.sys.T)
        (Matrix.of fun l : Fin i.val ↦ (v (f (l.castLE i.isLt.le))).w) j (a l) : ℤ) : ℚ)
      unfold g
      cases j using Fin.addCases with
      | left j => rw [Fin.append_left,stack_left]; rfl
      | right j => rw [Fin.append_right,stack_right]; rfl
    rw [eq]
    exact (Greedy.order_spec _ _ (rankAt h i)).2
  unfold M
  rw [← row_rank,spacesAt _ _ _ _ _ i.isLt.le (before f i),row_rank,rank_eq]

variable {I : Center.Data} {v : Fin k → OrderedRow I.n}

private theorem atRow (D : ℕ) (hc : ∃ x, PrefixSolution I.sys.T I.sys.b v k x)
    (h : Retained (reduced I.sys.T) (v ∘ keep I.sys.T v) B)
    (i : Fin (chosen I.sys.T v).card) :
    let f := keep I.sys.T v
    let b := I.sys.b ∘ pick I.sys.T
    (passes D b h i → ∃ y t, Pivot I v (f i) y t ∧ Normalize y t D (row D b h i)) ∧
      (¬passes D b h i → Stop I v D) := by
  intro f b
  let c := (row D b h i).w
  obtain ⟨e,he⟩ : ∃ e, 0 < c e := positiveEntry (vec_ne D h i)
  have heq : (c e : ℚ) ≠ 0 := by exact_mod_cast he.ne'
  let t := (c e : ℚ)⁻¹ * level D b h i
  have left (x) : PrefixSolution I.sys.T I.sys.b v (f i).val x ↔
      PrefixSolution (reduced I.sys.T) b (v ∘ f) i.val x := by
    rw [solutions hc _ (f i).isLt.le, before]
  have right (x) : PrefixSolution I.sys.T I.sys.b v ((f i).val+1) x ↔
      PrefixSolution (reduced I.sys.T) b (v ∘ f) (i.val+1) x := by
    rw [solutions hc _ (f i).isLt, after]
  have hp : Pivot I v (f i) (unitRow c e) t := by
    refine ⟨?_,⟨e,?_⟩,fun x hx ↦ ?_⟩
    · obtain ⟨hi,hr⟩ := basisColumns (I := I) (v := v) h i
      refine ⟨univ.image (pivot h i),?_,?_,?_⟩
      · rw [card_image_of_injective _ (Function.Injective.of_comp hi.injective),
          card_univ,Fintype.card_fin,hr]
      · rw [coe_image,coe_univ,Set.image_univ]
        exact (linearIndepOn_range_iff (Function.Injective.of_comp hi.injective) _).mpr hi
      intro a ha
      obtain ⟨l,_,rfl⟩ := mem_image.mp ha
      simp [unitRow,intVec,c,cleared]
    · exact inv_mul_cancel₀ heq
    rw [right,← conditionRow D h i ((left x).mp hx)]
    unfold unitRow t
    rw [smul_dotProduct,smul_eq_mul,mul_right_inj' (inv_ne_zero heq)]
  have ht := test (a := orient (vec D h i) * numer b h i)
    (D := D) (x := residual h i) (c := c) rfl he (den_ne D h i)
  refine ⟨fun ok ↦ ⟨_,_,hp,ht.1 ok⟩,fun bad ↦ Or.inr (Or.inr ⟨_,_,_,hp,?_,mt ht.2 bad⟩)⟩
  obtain ⟨x,hx,hn⟩ := strict b h i
  exact ⟨x,(left x).mpr hx,mt (right x).mp hn⟩

private theorem restored (T : Mat ℤ p n) (b : Vec ℤ p) (v : Fin k → OrderedRow n)
    (hc : ∃ z, overQ T *ᵥ z = intVec ℚ b) (j : ℕ) (x : Vec ℚ n) :
    PrefixSolution T b v j x ↔ PrefixSolution (reduced T) (b ∘ pick T) v j x := by
  have hr : (overQ T).rank = (overQ (reduced T)).rank := by
    rw [← row_rank (reduced T)]
    exact (row_rank T).symm.trans (congrArg (fun U : Submodule ℝ (Vec ℝ n) ↦ Module.finrank ℝ U)
      (pick_space T))
  exact and_congr_left' (same hr hc (fun _ hy ↦ funext fun i ↦ congrFun hy (pick T i)) x)

private theorem prefixRank (T : Mat ℤ p n) (v : Fin k → OrderedRow n)
    (j : ℕ) (hj : j ≤ k) :
    (overQ (H T v j hj)).rank = (overQ (H (reduced T) v j hj)).rank := by
  rw [← row_rank,← row_rank (H _ _ _ _)]
  have e (U : Submodule ℝ (Vec ℝ n)) :
      columns (H T v j hj)ᵀ ≤ U ↔ columns (H (reduced T) v j hj)ᵀ ≤ U := by
    rw [prefix_le,prefix_le,← rows_le,← rows_le,pick_space]
  rw [le_antisymm ((e _).mpr le_rfl) ((e _).mp le_rfl)]

private theorem prepared (hc : ∃ x, PrefixSolution I.sys.T I.sys.b v k x)
    (h : Retained (reduced I.sys.T) (v ∘ keep I.sys.T v) B)
    (ok : ∀ i, passes D (I.sys.b ∘ pick I.sys.T) h i)
    {M} (hm : Moduli D I.L.m M) :
    Prepared I v D ⟨_,row D (I.sys.b ∘ pick I.sys.T) h,M⟩ := by
  let f := keep I.sys.T v
  let b := I.sys.b ∘ pick I.sys.T
  refine ⟨hc,hm,f,fun i ↦ (atRow (I := I) D hc h i).1 (ok i),fun j hj ↦ ?_⟩
  change (∀ x, PrefixSolution _ _ _ _ x ↔ PrefixSolution _ _ (row D b h) (size f j) x) ∧ _
  refine ⟨fun x ↦ (solutions hc j hj x).trans ((preserves h ok _ (size_le f j) x).trans
    (restored _ _ _ (hc.imp fun _ h ↦ h.1) _ _).symm),size_le f j,?_⟩
  change (overQ (H I.sys.T (row D b h) (size f j) _)).rank = _
  rw [prefixRank,← row_rank (H _ _ _ _),← rowSpan D b h,row_rank,rank_eq]
  rfl

private abbrev trim (I : Center.Data) : Center.Data :=
  ⟨_,I.n,I.L,⟨reduced I.sys.T,I.sys.b ∘ pick I.sys.T,I.sys.lower,I.sys.upper⟩,I.c⟩

private theorem sameStage (hc : ∃ x, PrefixSolution I.sys.T I.sys.b v k x)
    (A : Trial.Data I.n) (j : ℕ) :
    AtStage I A j = AtStage (trim I) A j := by
  funext x
  apply propext
  refine and_congr_left' (and_congr_left' (and_congr_left' ?_))
  change I.sys.T *ᵥ x = I.sys.b ↔ reduced I.sys.T *ᵥ x = I.sys.b ∘ pick I.sys.T
  have e {p : ℕ} (T : Mat ℤ p I.n) (b : Vec ℤ p) :
      T *ᵥ x = b ↔ overQ T *ᵥ intVec ℚ x = intVec ℚ b := by
    rw [← show intVec ℚ (T *ᵥ x) = overQ T *ᵥ intVec ℚ x from
      funext ((Int.castRingHom ℚ).map_mulVec T x)]
    simp [funext_iff,intVec]
  rw [e,e]
  have h := restored _ _ v (hc.imp fun _ h ↦ h.1) 0 (intVec ℚ x)
  simpa [PrefixSolution] using h

private def modList (D m : ℕ) (k : ℕ) : Fin k → ℕ :=
  match k with
  | 0 => Fin.elim0
  | k+1 => (lastModuli D k m).choose

private theorem mod_spec (D m k : ℕ) : Moduli D m (modList D m k) := by
  cases k with
  | zero => exact fun i ↦ Fin.elim0 i
  | succ l => exact (lastModuli D l m).choose_spec.1

private abbrev high (T : Mat ℤ p n) (v : Fin k → OrderedRow n) := (arbitraryHeight T v).choose

private theorem independentRows (ht : TotallyUnimodular I.sys.T) (v : Fin k → OrderedRow I.n) :
    Retained (trim I).sys.T (v ∘ keep I.sys.T v) (high I.sys.T v) :=
  retained ht (arbitraryHeight I.sys.T v).choose_spec.1 (arbitraryHeight I.sys.T v).choose_spec.2

private def setup (D : ℕ) (ht : TotallyUnimodular I.sys.T) (v : Fin k → OrderedRow I.n) :
    Trial.Data I.n :=
  ⟨_,row D (trim I).sys.b (independentRows ht v),modList D I.L.m _⟩

private def ready (D : ℕ) (ht : TotallyUnimodular I.sys.T) (v : Fin k → OrderedRow I.n) :=
  0 ≤ tryingUnverifiedEquations_aux_width I ∧
    (∃ x, PrefixSolution I.sys.T I.sys.b v k x) ∧
    ∀ i, passes D (trim I).sys.b (independentRows ht v) i

private def first (D : ℕ) (ht : TotallyUnimodular I.sys.T) (v : Fin k → OrderedRow I.n) :=
  if ready D ht v then some (initialStack I (setup D ht v)) else none

private theorem start {R : ℕ} (hd : 1 ≤ D) (ht : TotallyUnimodular I.sys.T)
    (hb : tryingUnverifiedEquations_aux_box I R) (v : Fin k → OrderedRow I.n) :
    Start I v D (setup D ht v) (tryingUnverifiedEquations_aux_width I) (first D ht v) ∧
    tryingUnverifiedEquations_aux_trace.safe I v D (setup D ht v) (first D ht v) := by
  have prep (ok : ready D ht v) : Prepared I v D (setup D ht v) :=
    prepared (I := I) ok.2.1 (independentRows ht v) ok.2.2 (mod_spec _ _ _)
  constructor
  · unfold first
    split
    next h => exact .inl ⟨h.1,prep h,rfl⟩
    next h =>
      refine Or.inr ⟨?_,rfl⟩
      by_cases hw : 0 ≤ tryingUnverifiedEquations_aux_width I
      · by_cases hc : ∃ x, PrefixSolution I.sys.T I.sys.b v k x
        · have hn : ¬∀ i, passes D (trim I).sys.b (independentRows ht v) i :=
            fun hy ↦ h ⟨hw,hc,hy⟩
          obtain ⟨i,hi⟩ := not_forall.mp hn
          exact (atRow (I := I) D hc (independentRows ht v) i).2 hi
        exact .inr (.inl hc)
      obtain ⟨a,ha⟩ := not_forall.mp (show ¬∀ a, 0 ≤ tryingUnverifiedEquations_aux_width I a from hw)
      obtain ⟨l,u,hl,hu,_⟩ := hb a
      simp only [tryingUnverifiedEquations_aux_width,hl,hu,Option.getD_some] at ha
      exact .inl ⟨a,l,u,hl,hu,by omega⟩
  rintro hp ⟨y,hy⟩
  have hx := (tryingUnverifiedEquations_aux_original y hy.1).mp hy
  have hc : ∃ x, PrefixSolution I.sys.T I.sys.b v k x := ⟨_,hx⟩
  have h := retained ht hd hp
  have ok : ready D ht v := by
    refine ⟨fun a ↦ ?_,hc,passes_of_solution (y := y) h ?_⟩
    · obtain ⟨l,u,hl,hu,_⟩ := hb a
      have hlo := hy.1.1.2.1 a _ hl
      have hhi := hy.1.1.2.2 a _ hu
      simp only [Pi.zero_apply,tryingUnverifiedEquations_aux_width,hl,hu,Option.getD_some]
      omega
    exact ⟨funext fun i ↦ congrFun hx.1 (pick I.sys.T i),fun i _ ↦ hx.2 _ (Fin.isLt _)⟩
  refine ⟨prep ok,ite_eq_left ok,fun i ↦ ?_⟩
  rw [sameStage hc]
  exact tryingUnverifiedEquations_aux_interpolate (trim I) (setup (I := I) D ht v) D R hb
    (normalRow (trim I).sys.b h) (mod_spec _ _ _) i

section
variable {Ω : Type*} {E : Env Ω} {P N J B' : Ω → ℕ} {A : ∀ u, Mat ℤ (P u) (N u)}
    {b : ∀ u, Vec ℤ (P u)} {W : ∀ u, Fin (J u) → OrderedRow (N u)}
    {i : ∀ u, Fin (J u)}

private theorem denominatorsCode (ha : SP E (fun u ↦ data (A u) (b u) (W u))) :
    SP E (fun u ↦ .fractions (rhs (W u))) := by
  have hw := ha.snd.snd
  exact (hw.len.vec fun _ l hi ↦ ((hw.pull l).get (i := fun j ↦ j.2) hi).snd.fst).both
    (hw.len.vec fun _ l hi ↦ ((hw.pull l).get (i := fun j ↦ j.2) hi).snd.snd)

private theorem baseValuesCode (ha : SP E (fun u ↦ data (A u) (b u) (W u)))
    (hi : SP E (fun u ↦ .idx (i u).val)) :
    SP E (fun u ↦ .heights (baseTargets (b u) (W u) (i u))) := by
  have hw := denominatorsCode ha
  have hs : SP E (fun u ↦ .rat ((factor (rhs (W u))) : ℤ)) :=
    (factors hw).congr fun _ ↦ by simp
  have pref : SP E (fun u ↦ .integerVector fun j : Fin (i u).val ↦
      clearVec (rhs (W u)) (j.castLE (i u).isLt.le)) := by
    refine hi.vec fun _ l hj ↦ ?_
    exact ((clearProgram hw).pull l).get (i := fun j ↦ j.2.castLE (i j.1).isLt.le) hj
  exact appendProgram (hs.timesHeights ha.snd.fst) pref

private theorem frameMatrixCode (ha : SP E (fun u ↦ data (A u) (b u) (W u)))
    (hi : SP E (fun u ↦ .idx (i u).val)) :
    SP E (fun u ↦ .mat (overQ (frameAt (A u) (W u) (i u)))) := by
  let M := fun u ↦ Matrix.of fun j : Fin (i u).val ↦ (W u (j.castLE (i u).isLt.le)).w
  have ht : SP E (fun u ↦ .integerMatrix (M u)) := by
    refine hi.vec fun _ l hj ↦ ?_
    exact ((ha.snd.snd.pull l).get (i := fun j ↦ j.2.castLE (i j.1).isLt.le) hj).fst
  have st : SP E (fun u ↦ .mat (overQ (stack (A u) (M u)))) := stackProgram ha.fst.snd ht
  exact ha.fst.fst.vec fun _ l hj ↦ (st.pull l).matrixColumn hj

private theorem computeCode (ha : SP E (fun u ↦ data (A u) (b u) (W u)))
    (hr : ∀ u, Retained (A u) (W u) (B' u)) (hi : SP E (fun u ↦ .idx (i u).val)) :
    SP E (fun u ↦ .pair (.heights (raw (frameAt (A u) (W u) (i u))
      (pivot (hr u) (i u)) (W u (i u)).w)) (.rat (numer (b u) (hr u) (i u)))) := by
  let L := fun u ↦ frameAt (A u) (W u) (i u)
  let K := fun u ↦ pivot (hr u) (i u)
  have hw := (ha.snd.snd.get (i := i) hi).fst
  have hm := frameMatrixCode ha hi
  have hk := hm.greedyOrder hm.len.empty (fun u ↦ rankAt (hr u) (i u))
  have sub : SP E (fun u ↦ .mat (overQ ((L u).submatrix (K u) id))) := hm.pickRows hk
  have hd : SP E (fun u ↦ .rat (orderedDet (L u) (K u))) :=
    sub.determinant.congr fun _ ↦ by rw [orderedDet,IP.Lattice.Inverse.detCast]
  have adj := sub.adjugateZ (fun u ↦ pivot_ne (hr u) (i u))
  have hc : SP E (fun u ↦ .heights (coeff (L u) (K u) (W u (i u)).w)) :=
    Run.matrixVecZ (A := fun u ↦ ((L u).submatrix (K u) id).adjugate)
      adj (hw.selectedHeights hk)
  have hx := (hd.timesHeights hw).subHeights (Run.matrixVecZ (A := L) hm hc)
  have ht := (clearProgram (denominatorsCode ha)).get (i := i) hi
  have prod : SP E (fun u ↦ .rat (orderedDet (L u) (K u) * clearVec (rhs (W u)) (i u) : ℤ)) :=
    (hd.mulQ ht).congr fun _ ↦ by simp
  exact hx.both (prod.subZ (hc.dotZ (baseValuesCode ha hi)))

private theorem oneCode (D : ℕ) (hs : ∀ u, E.oracle u = silent)
    (ha : SP E (fun u ↦ data (A u) (b u) (W u)))
    (hr : ∀ u, Retained (A u) (W u) (B' u)) (hi : SP E (fun u ↦ .idx (i u).val)) :
    ISP E (fun u ↦ .pair (.bit (decide (passes D (b u) (hr u) (i u))))
      (row D (b u) (hr u) (i u)).input) := by
  let x := fun u ↦ residual (hr u) (i u)
  let z := fun u ↦ vec D (hr u) (i u)
  have h := computeCode ha hr hi
  refine (ISP.rowDivisor hs h.fst D).share hs fun U l hd ↦ ?_
  have ht : SP U (fun u ↦ .rat (↑(divisor D (x u)) : ℤ)) :=
    hd.congr fun _ ↦ by simp [x,residual]
  have hden : SP U (fun u ↦ .rat (den D (hr u) (i u))) :=
    (((factors (denominatorsCode ha)).pull l).mulQ ht).congr fun _ ↦ by simp [den,x]
  have hx : ISP U (fun u ↦ .heights (z u)) := by
    refine ((h.fst.len.pull l).integer (l.silent hs)).vec fun _ r hj ↦ ?_
    exact ISP.quotientZ ((r.trans l).silent hs) ((h.fst.pull (r.trans l)).entry hj) (ht.pull r)
  refine hx.share (l.silent hs) fun F r hz ↦ ?_
  let s := (r.trans l).silent hs
  have hpos := hz.len.any (R := fun u a ↦ 0 < z u a) fun V t ha ↦
    (Run.zeroQ V |>.congr (y := fun _ ↦ .rat (↑(0 : ℤ))) fun _ ↦ by simp).ltZ
      ((hz.pull t).entry ha)
  have hor : SP F (fun u ↦ .rat (orient (z u))) :=
    (hpos.ite (Run.oneQ F) (Run.oneQ F).negQ).congr fun _ ↦ by unfold orient; split_ifs <;> simp
  have hw : SP F (fun u ↦ .heights (row D (b u) (hr u) (i u)).w) := hor.timesHeights hz
  have hnum : SP F (fun u ↦ .rat ((orient (z u) * numer (b u) (hr u) (i u) : ℤ) : ℚ)) :=
    (hor.mulQ (h.snd.pull (r.trans l))).congr fun _ ↦ by simp
  have valid := hw.len.all (R := fun u a ↦ ((row D (b u) (hr u) (i u)).w a).natAbs ≤ D)
    fun V t ha ↦ (((hw.pull t).entry ha).absQ.leQ (Run.const V D).castQ).iff fun _ ↦ by
      rw [← Int.cast_abs,← Int.cast_natCast,Int.cast_le,← Int.natCast_natAbs,Int.ofNat_le]
  have ok := ISP.dividesZ s (hden.pull r) hnum
  have one : SP F (fun _ ↦ .rat (↑(1 : ℕ))) := (Run.oneQ F).congr fun _ ↦ by simp
  have both : ISP F (fun u ↦ .bit (decide (passes D (b u) (hr u) (i u)))) := by
    refine ok.share s fun V t hg ↦ ?_
    exact (((valid.pull t).conj hg).iff (B := fun u ↦ passes D (b u) (hr u) (i u)) fun _ ↦ Iff.rfl).integer (t.silent s)
  exact both.pair ((hw.integer s).pair ((ISP.quotientZ s hnum (hden.pull r)).pair (one.integer s)))

private theorem rowsCode (D : ℕ) (hs : ∀ u, E.oracle u = silent)
    (ha : SP E (fun u ↦ data (A u) (b u) (W u)))
    (hr : ∀ u, Retained (A u) (W u) (B' u)) :
    ISP E (fun u ↦ .pair (.bit (decide (∀ j, passes D (b u) (hr u) j)))
      (.vec (J u) fun i ↦ (row D (b u) (hr u) i).input)) := by
  have h : ISP E (fun u ↦ .vec (J u) fun i ↦ .pair
      (.bit (decide (passes D (b u) (hr u) i))) (row D (b u) (hr u) i).input) := by
    refine (ha.snd.snd.len.integer hs).vec fun F l hj ↦ ?_
    exact oneCode (i := fun i ↦ i.2) (A := fun i ↦ A i.1) (W := fun i ↦ W i.1)
      (b := fun i ↦ b i.1) (B' := fun i ↦ B' i.1) D (l.silent hs) (ha.pull l)
      (fun i ↦ hr i.1) hj
  refine h.share hs fun F l ht ↦ ?_
  have ok := ht.len.all (R := fun u j ↦ passes D (b u) (hr u) j)
    fun _ t hi ↦ ((ht.pull t).get (i := fun j ↦ j.2) hi).fst
  exact (ok.both (ht.len.vec fun _ t hi ↦
    ((ht.pull t).get (i := fun j ↦ j.2) hi).snd)).integer (l.silent hs)

end

private def aug (A : Mat ℚ p n) (b : Vec ℚ p) : Mat ℚ p (n+1) :=
  Matrix.of fun i ↦ Fin.cons (b i) (A i)

private theorem aug_rank (A : Mat ℚ p n) (b : Vec ℚ p) :
    A.rank = (aug A b).rank ↔ ∃ x, A *ᵥ x = b := by
  let B := aug A b
  let U := LinearMap.range A.mulVecLin
  let V := LinearMap.range B.mulVecLin
  have h₀ : B.col 0 = b := by ext i; simp [Matrix.col,B,aug]
  have hs (i : Fin n) : B.col i.succ = A.col i := by ext j; simp [Matrix.col,B,aug]
  have incl : U ≤ V := by
    unfold U V
    rw [range_mulVecLin,range_mulVecLin]
    apply Submodule.span_mono
    rintro _ ⟨i,rfl⟩
    exact ⟨i.succ,hs i⟩
  change Module.finrank ℚ U = Module.finrank ℚ V ↔ b ∈ U
  constructor
  · intro h
    rw [Submodule.eq_of_le_of_finrank_eq incl h, show V = _ from B.range_mulVecLin]
    exact Submodule.subset_span ⟨_,h₀⟩
  intro h
  suffices U = V by rw [this]
  apply le_antisymm incl
  unfold V
  rw [range_mulVecLin,Submodule.span_le,Set.range_subset_iff]
  intro i
  cases i using Fin.cases with
  | zero => rw [h₀]; exact h
  | succ i =>
    rw [hs, show U = _ from A.range_mulVecLin]
    exact Submodule.subset_span (Set.mem_range_self i)

section
variable {Ω : Type*} {E : Env Ω} {I : Ω → Center.Data} {j R : Ω → ℕ}
  {v : ∀ u, Fin (j u) → OrderedRow (I u).n}
  {L : Ω → ℕ}

private abbrev stacked (T : Mat ℤ p n) (w : Fin k → OrderedRow n) (j : ℕ) (hj : j ≤ k) :=
  stack T (Matrix.of fun i : Fin j ↦ (w (i.castLE hj)).w)

private theorem stackedRank (T : Mat ℤ p n) (w : Fin k → OrderedRow n) (j : ℕ) (hj : j ≤ k) :
    (overQ (stacked T w j hj)).rank = (overQ (H T w j hj)).rank := by
  rw [← row_rank,← row_rank]
  have e (U : Submodule ℝ (Vec ℝ n)) : columns (stacked T w j hj)ᵀ ≤ U ↔
      columns (H T w j hj)ᵀ ≤ U := by
    rw [rows_le,prefix_le]
    have ha (i : Fin p) : stacked T w j hj (i.castAdd j) = T i :=
      Fin.append_left T _ i
    have hb (l : Fin j) : stacked T w j hj (l.natAdd p) = (w (l.castLE hj)).w :=
      Fin.append_right T (fun l : Fin j ↦ (w (l.castLE hj)).w) l
    simp only [Fin.forall_fin_add,ha,hb]
    exact and_congr_right' ⟨fun hh l hl ↦ hh ⟨l.val,hl⟩,
      fun hh l ↦ hh (l.castLE hj) l.isLt⟩
  rw [le_antisymm ((e _).mpr le_rfl) ((e _).mp le_rfl)]

private theorem stackedCode (hi : SP E (fun u ↦ trialInput (I u) (v u) (R u)))
    (hl : SP E (fun u ↦ .idx (L u))) (hle : ∀ u, L u ≤ j u) :
    SP E (fun u ↦ .mat (overQ (stacked (I u).sys.T (v u) (L u) (hle u)))) := by
  refine stackProgram (C := fun u ↦ Matrix.of fun i : Fin (L u) ↦
    (v u (i.castLE (hle u))).w) hi.fst.snd.fst (hl.vec fun _ l hj ↦ ?_)
  exact ((hi.snd.snd.pull l).get (i := fun i ↦ i.2.castLE (hle i.1)) hj).fst

private theorem consistentCode (hi : SP E (fun u ↦ trialInput (I u) (v u) (R u))) :
    SP E (fun u ↦ .bit (decide (∃ x, PrefixSolution (I u).sys.T (I u).sys.b (v u) (j u) x))) := by
  let a := fun u ↦ stacked (I u).sys.T (v u) (j u) le_rfl
  let b := fun u ↦ Fin.append (intVec ℚ (I u).sys.b) (rhs (v u)).val
  have ha := stackedCode (I := I) (v := v) (R := R) hi hi.snd.snd.len (fun _ ↦ le_rfl)
  have hd : SP E (fun u ↦ data (I u).sys.T (I u).sys.b (v u)) :=
    (hi.fst.snd.snd.snd.fst.len.both hi.fst.snd.fst).both (hi.fst.snd.snd.fst.both hi.snd.snd)
  have hb : SP E (fun u ↦ .rats (b u)) :=
    Run.concat (U := fun _ ↦ ℚ) (encode := fun _ ↦ Value.rat)
      (x := fun u ↦ intVec ℚ (I u).sys.b) (y := fun u ↦ (rhs (v u)).val)
      hd.snd.fst (denominatorsCode hd).fractionValues
  have hc : SP E (fun u ↦ .mat (aug (overQ (a u)) (b u))) :=
    ha.len.vec fun _ l hi ↦ ((hb.pull l).entry hi).consQ ((ha.pull l).line hi)
  refine (ha.matrixRank.eq hc.matrixRank).iff fun u ↦ (aug_rank _ _).trans
    (exists_congr fun x ↦ ?_)
  simp only [PrefixSolution,funext_iff,Fin.forall_fin_add,b,Fin.append_left,Fin.append_right,
    show ∀ i : Fin (j u), i.val < j u from fun i ↦ i.isLt,forall_const,RowBound.condition,
    mulVec,stacked,overQ,Matrix.map_apply,stack_left,stack_right,of_apply]
  rfl

private theorem reducedCode (hi : SP E (fun u ↦ trialInput (I u) (v u) (R u))) :
    SP E (fun u ↦ data (trim (I u)).sys.T (trim (I u)).sys.b
      (v u ∘ keep (I u).sys.T (v u))) := by
  have mask : SP E (fun u ↦ .mask (chosen (I u).sys.T (v u))) := by
    refine hi.snd.snd.len.vec fun F l hj ↦ ?_
    have a := stackedCode (I := fun i ↦ I i.1) (v := fun i ↦ v i.1)
      (R := fun i ↦ R i.1) (hi.pull l) hj (fun i ↦ i.2.isLt.le)
    have b := stackedCode (I := fun i ↦ I i.1) (v := fun i ↦ v i.1)
      (R := fun i ↦ R i.1) (hi.pull l) (hj.add (Run.one F)) (fun i ↦ i.2.isLt)
    refine (a.matrixRank.lt b.matrixRank).iff fun i ↦ ?_
    simp [chosen,changeAt,stackedRank]
  have hw := mask.orderedIndices (fun _ ↦ rfl)
  have ha : SP E (fun u ↦ .mat (overQ (I u).sys.T)) := hi.fst.snd.fst
  have hb := ha.greedyOrder ha.len.empty (fun _ ↦ rfl)
  refine (hi.fst.snd.snd.snd.fst.len.both (ha.pickRows hb)).both
    ((hi.fst.snd.snd.fst.selectedHeights hb).both (hw.len.vec fun _ l h ↦ ?_))
  exact (hi.snd.snd.pull l).get (i := fun i ↦ keep (I i.1).sys.T (v i.1) i.2)
    ((hw.pull l).get (i := fun i ↦ i.2) h)

end

section
variable {Ω : Type*} {m j R : Ω → ℕ} {X : Ω → Value} {K : ℕ}

private theorem moduliCode (D r : ℕ) (m : Ω → ℕ) (M : Ω → Fin r → ℕ)
    (hm : ∀ u, Moduli D (m u) (M u)) :
    Fast m (fun u ↦ .idx (m u)) (fun u ↦ .indices (M u)) := by
  induction r generalizing m with
  | zero =>
    exact ofSP ((Run.zero _).vec fun _ _ _ ↦ by
      exact (Run.zero _).congr fun i ↦ Fin.elim0 i.2)
  | succ r ih =>
    let s := fun u ↦ m u * modulus D r (m u)
    let Y := fun u ↦ Value.idx (m u)
    have last := factorialCode m D r
    have next : Fast m Y (fun u ↦ .idx (s u)) :=
      (arg.pair last).post ((Run.arg _).fst.mul (Run.arg _).snd)
    have prev := ih s (fun u ↦ M u ∘ Fin.castSucc) fun u ↦ by
      have h := tryingUnverifiedEquations_aux_front (hm u)
      rw [tryingUnverifiedEquations_aux_last (hm u)] at h
      exact h
    let Z := fun u ↦ Value.pair (.indices (M u ∘ Fin.castSucc)) (.idx (modulus D r (m u)))
    have hz : Fast m Y Z := (next.comp (prev.reindex (computed D r))).pair last
    refine hz.post ?_
    let E := envOf Z
    have hf : SP E Z := Run.arg _
    have hl : SP E (fun u ↦ .vec 1 fun _ ↦ .idx (M u (Fin.last r))) :=
      (Run.one E).vec fun _ l _ ↦ (hf.snd.pull l).congr fun i ↦ by
        rw [tryingUnverifiedEquations_aux_last (hm _)]
    refine (Run.concat (U := fun _ ↦ ℕ) (encode := fun _ ↦ Value.idx)
      (x := fun u ↦ M u ∘ Fin.castSucc) (y := fun u _ ↦ M u (Fin.last r))
      hf.fst hl).congr fun u ↦ ?_
    change Value.indices _ = Value.indices _
    congr 1
    funext i
    cases i using Fin.addCases with
    | left i => rw [Fin.append_left]; rfl
    | right i =>
      rw [Fin.append_right]
      have e : Fin.last r = i.natAdd r := by ext; simp
      rw [e]

private theorem boundedModuli (D K : ℕ) (hr : SP (envOf X) (fun u ↦ .idx (j u)))
    (h : ∀ u, j u ≤ K) (hs : SP (envOf X) (fun u ↦ .idx (m u))) :
    Fast m X (fun u ↦ .indices (modList D (m u) (j u))) := by
  induction K generalizing Ω with
  | zero =>
    exact ((ofSP hs).comp (moduliCode D 0 m _ (fun _ ↦ mod_spec _ _ _))).congr fun u ↦ by
      rw [Nat.eq_zero_of_le_zero (h u)]
  | succ K ih =>
    let C := fun u ↦ j u = K+1
    refine branch (P := C) (ofSP (hr.eq (Run.const _ (K+1)))) ?_ ?_
    · let l := (envOf X).on_lift C
      exact ((ofSP (hs.pull l)).comp (moduliCode D (K+1) (fun i : {u // C u} ↦ m i.1)
        _ (fun _ ↦ mod_spec _ _ _))).congr fun u ↦ by rw [u.2]
    let l := (envOf X).on_lift (fun u ↦ ¬ C u)
    exact ih (hr.pull l) (fun u ↦ Nat.le_of_lt_succ (lt_of_le_of_ne (h u.1) u.2)) (hs.pull l)

variable {I : Ω → Center.Data} {v : ∀ u, Fin (j u) → OrderedRow (I u).n}

private theorem initCode (D : ℕ) (ht : ∀ u, TotallyUnimodular (I u).sys.T) (hk : ∀ u, j u ≤ K)
    (hi : SP (envOf X) (fun u ↦ trialInput (I u) (v u) (R u))) :
    Fast (fun u ↦ (I u).L.m) X (fun u ↦ tape (trialInput (I u) (v u) (R u))
      (setup D (ht u) (v u)) (first D (ht u) (v u))) := by
  let E := envOf X
  let A := fun u ↦ setup D (ht u) (v u)
  let m := fun u ↦ (I u).L.m
  let inp := fun u ↦ trialInput (I u) (v u) (R u)
  let ok := fun u ↦ ∀ i, passes D (trim (I u)).sys.b (independentRows (ht u) (v u)) i
  let cond := fun u ↦ 0 ≤ tryingUnverifiedEquations_aux_width (I u) ∧
    ∃ x, PrefixSolution (I u).sys.T (I u).sys.b (v u) (j u) x
  have red := reducedCode (I := I) (v := v) (R := R) hi
  have hh := rowsCode D (fun _ ↦ rfl) red (fun u ↦ independentRows (ht u) (v u))
  have hm := boundedModuli D K red.snd.snd.len
    (fun u ↦ (Fin.le_of_embedding (keep (I u).sys.T (v u)).toEmbedding).trans (hk u))
    hi.fst.fst.fst.len
  have hw := tryingUnverifiedEquations_aux_widthCode (I := I) hi.fst
  have hw' : SP E (fun u ↦ .bit (decide (0 ≤ tryingUnverifiedEquations_aux_width (I u)))) :=
    (hw.len.all (R := fun u i ↦ 0 ≤ tryingUnverifiedEquations_aux_width (I u) i)
      fun F l h ↦ ((Run.zeroQ F).leQ ((hw.pull l).entry h)).iff fun _ ↦ by norm_cast).iff
        fun _ ↦ Iff.rfl
  have hc : SP E (fun u ↦ .bit (decide (cond u))) :=
    (hw'.conj (consistentCode (I := I) (R := R) (v := v) hi)).iff fun _ ↦ Iff.rfl
  let Y := fun u ↦ Value.pair (inp u) (.pair (.bit (decide (cond u)))
    (.pair (.pair (.bit (decide (ok u))) (.vec (A u).r fun i ↦ ((A u).rows i).input))
      (.indices (A u).M)))
  have hy : Fast m X Y := (ofSP hi).pair ((ofSP hc).pair ((ofISP hh).pair hm))
  refine hy.post ?_
  let F := envOf Y
  have h : SP F Y := Run.arg _
  have hout : SP F (fun u ↦ tryingUnverifiedEquations_aux_rows (A u)) :=
    h.snd.snd.snd.len.vec fun _ l hi ↦
      ((h.snd.snd.fst.snd.pull l).get (i := fun i ↦ i.2) hi).both
        ((h.snd.snd.snd.pull l).get (i := fun i ↦ i.2) hi)
  have hd : SP F (fun u ↦ .heights (clearedObjective (I u).c)) :=
    (clearProgram (v := fun u ↦ (I u).c) h.fst.fst.snd.snd.snd.snd.snd).congr fun u ↦ by
      rw [tryingUnverifiedEquations_aux_clear]; rfl
  have hframe := hout.len.both (hd.both ((Run.zero F).both
    (Run.nil F (fun u ↦ @Value.integerVector (I u).n))))
  have live : SP F (fun u ↦ tape (inp u) (A u) (some (initialStack (I u) (A u)))) :=
    tryingUnverifiedEquations_aux_waitCode (A := A)
      (fs := fun u ↦ (initialStack (I u) (A u)).stack) h.fst hout
      (hframe.singleton (e := fun _ ↦ tryingUnverifiedEquations_aux_frame)
        (a := fun u ↦ ⟨(A u).r,clearedObjective (I u).c,0,[]⟩))
  have guard := (h.snd.fst.conj h.snd.snd.fst.fst).iff
    (B := fun u ↦ ready D (ht u) (v u)) fun _ ↦ and_assoc
  refine (guard.ite live ((Run.no F).both (Run.no F))).congr fun u ↦ ?_
  unfold first
  split_ifs <;> rfl

end

end tryingUnverifiedEquations_aux_reduce

/-! ### Execution on the integer machine -/

private def tryingUnverifiedEquations_aux_Plain {Ω : Type*} (m : Ω → ℕ) (x y : Ω → Value) :=
  ∃ (p : ICode) (t : Ω → Cost), (∀ u, IExec p (x u) (t u) (y u)) ∧
    PB m (fun u ↦ (x u).words) (fun u ↦ (t u).time) ∧
    PB m (fun u ↦ (x u).words + (x u).width) (fun u ↦ (t u).bits)

local notation "Plain" => tryingUnverifiedEquations_aux_Plain

namespace tryingUnverifiedEquations_aux_Plain
open EquationProgram.Bound
variable {Ω : Type*} {m : Ω → ℕ} {x y : Ω → Value}

private theorem ofAct (h : Act (envOf x) y) : Plain m x y := by
  obtain ⟨p,t,h,ht,e,hb⟩ := h
  exact ⟨p,t,h,ofTime ht,fun _ ↦ e,fun _ ↦ 1,.const _,fun u ↦
    by rw [one_mul]; exact hb u (x u).width le_rfl⟩

private theorem withGroup {I : Ω → Center.Data} (h : Act (envOf x) x)
    (hi : Act (envOf x) (fun u ↦ (I u).input)) (hy : Seed.SP (envOf x) y) :
    Plain m x y := by
  apply ofAct
  obtain ⟨_,tab⟩ := hi.fst.fst
  obtain ⟨_,same⟩ := h
  have pad := same.pair (tab.pair same)
  have init := pad.comp (Seed.Integral.start (fun i ↦ ((I i).L.e.symm 0).pos) pad.out)
  obtain ⟨_,run⟩ := Seed.Integral.discrete (fun _ ↦ rfl) hy
  exact ⟨_,((init.comp init.out.first).pair same).comp run⟩

private theorem withCost {I : Ω → Center.Data} (h : Act (envOf x) x)
    (hi : Act (envOf x) (fun u ↦ (I u).input)) (hp : ∀ u, 0 < (I u).n) (hy : Fast m x y) :
    Plain m x y := by
  have init : Act (envOf x) (fun u ↦ .pair (Seed.seed true) (x u)) :=
    Act.beginInteger (w := fun u ↦ (I u).c) h hi.snd.snd.snd.snd.snd hp
      ((((Run.one _).both (Run.oneQ _)).both (Run.arg _)).integer fun _ ↦ rfl)
  obtain ⟨a,r,hr,tr,br⟩ := ofAct (m := m) init
  obtain ⟨p,t,ht,wt,bt⟩ := hy
  choose s he hs sb _ using fun u ↦ Seed.Integral.simulate (ht u) (le_max_right (t u).bits 3)
    le_rfl (le_max_left _ _)
  have st := (wt.mul ((const 64).mul ((((const 8).mul wt).add (const 80)).powB 2))).mono
    (x := fun u ↦ (s u).time) fun u ↦ le_trans (Nat.le_add_right ..) (hs u)
  exact ⟨.comp a _,fun u ↦ (r u).join (s u),fun u ↦ .comp (hr u) (he u),
    (tr.add st).add (.const 1),br.maxB ((bt.maxB (.const 3)).mono sb)⟩

private theorem branch {P : Ω → Prop} [DecidablePred P]
    (h : Plain m x (fun u ↦ .bit (decide (P u))))
    (yes : Plain (fun u : {i // P i} ↦ m u.1) (fun u ↦ x u.1) (fun u ↦ y u.1))
    (no : Plain (fun u : {i // ¬ P i} ↦ m u.1) (fun u ↦ x u.1) (fun u ↦ y u.1)) :
    Plain m x y := by
  obtain ⟨p,s,hs,ht,hb⟩ := h
  obtain ⟨q,b,hf,bt,bw⟩ := yes
  obtain ⟨r,c,hg,ct,cw⟩ := no
  let d := fun u ↦ if t : P u then b ⟨u,t⟩ else c ⟨u,t⟩
  have db : (fun u : {u // P u} ↦ d u.1) = b := by funext u; simp [d,u.2]
  have dc : (fun u : {u // ¬ P u} ↦ d u.1) = c := by funext u; simp [d,u.2]
  refine ⟨.branch p q r,fun u ↦ (s u).join (d u),?_,
    (ht.add (y := fun u ↦ (d u).time) (casesB (P := P) ?_ ?_)).add (.const 1),
    hb.maxB (y := fun u ↦ (d u).bits) (casesB (P := P) ?_ ?_)⟩
  · intro u
    dsimp only
    have hh := hs u
    dsimp only at hh
    by_cases hu : P u
    · rw [decide_eq_true hu] at hh
      rw [show d u = _ from congrFun db ⟨u,hu⟩]
      exact .branchT hh (hf ⟨u,hu⟩)
    rw [decide_eq_false hu] at hh
    rw [show d u = _ from congrFun dc ⟨u,hu⟩]
    exact .branchF hh (hg ⟨u,hu⟩)
  · rw [← db] at bt; exact bt
  · rw [← dc] at ct; exact ct
  · rw [← db] at bw; exact bw
  · rw [← dc] at cw; exact cw


end tryingUnverifiedEquations_aux_Plain

namespace tryingUnverifiedEquations_aux_machine
open tryingUnverifiedEquations_aux_reduce tryingUnverifiedEquations_aux_trace

private structure Case (K D : ℕ) where
  I : Center.Data
  R : ℕ
  j : ℕ
  w : Fin j → OrderedRow I.n
  tu : TotallyUnimodular I.sys.T
  box : tryingUnverifiedEquations_aux_box I R
  le : j ≤ K
  state : ℕ → Option (State I.n)
  raw : ℕ → Option (State I.n)
  ans : Option (Vec ℤ I.n)
  init : state 0 = first D tu w
  spec : Specification I w D R (setup D tu w) (tryingUnverifiedEquations_aux_count K D R I.n)
    state raw ans

variable {K D : ℕ}
private abbrev input (u : Case K D) := trialInput u.I u.w u.R
private abbrev m (u : Case K D) := u.I.L.m
private abbrev A (u : Case K D) := setup D u.tu u.w
private abbrev N (u : Case K D) := tryingUnverifiedEquations_aux_count K D u.R u.I.n
private abbrev atTime (u : Case K D) (i : ℕ) := tape (input u) (A u) (u.state i)
private abbrev Site (K D : ℕ) := Steps (N (K := K) (D := D))
private abbrev args (v : Site K D) :=
  Value.pair (input v.1) (.pair (.idx v.2.val) (atTime v.1 v.2.val))
private abbrev rawTape (v : Site K D) := tape (input v.1) (A v.1) (v.1.raw v.2.val)

private theorem step (v : Site K D) :
    Step v.1.I (A v.1) D v.1.R (tryingUnverifiedEquations_aux_width v.1.I)
      (v.1.state v.2.val) (v.1.raw v.2.val) := (v.1.spec.2.1 v.2.val v.2.isLt).1

private theorem rankBound (u : Case K D) : (A u).r ≤ K :=
  (Fin.le_of_embedding (keep u.I.sys.T u.w).toEmbedding).trans u.le

private theorem advanceCode {Ω : Type*} (g : Ω → Site K D) (hd : 1 ≤ D) :
    Fast (fun i ↦ m (g i).1) (args ∘ g) (rawTape ∘ g) := by
  let E := envOf (args ∘ g)
  let u := fun i ↦ (g i).1
  let t := fun i ↦ (g i).2.val
  let b := fun i ↦ (u i).state (t i)
  let C := fun i ↦ (b i).isSome = true
  have h : SP E (fun i ↦ tape (input (u i)) (A (u i)) (b i)) := (Run.arg E).snd.snd
  have hc : SP E (fun i ↦ .pair (.bit (b i).isSome)
      (tape (input (u i)) (A (u i)) (b i))) := by
    have h' : SP E (fun i ↦ .bit (b i).isSome) := by
      have hh : SP E (fun i ↦ .pair (.bit (b i).isSome)
          (match b i with
          | none => .bit false
          | some s => .pair (input (u i)) (.pair (tryingUnverifiedEquations_aux_rows (A (u i)))
              (.pair (.ofList tryingUnverifiedEquations_aux_frame s.stack)
                (.pair (.bit s.point.isSome) (.ofList .integerVector s.point.toList)))))) :=
        h.congr fun i ↦ by cases b i <;> rfl
      exact hh.fst
    exact h'.both h
  refine branch (P := C) (ofSP hc.fst.holds) ?_ ?_
  · let a := @Subtype.val Ω C
    let l := E.on_lift C
    choose s hs using fun i : {i // C i} ↦ Option.isSome_iff_exists.mp i.2
    have hh : SP (E.on C) (fun i ↦ tape (input (u i.1)) (A (u i.1)) (some (s i))) :=
      (h.pull l).congr fun i ↦ congrArg (tape _ _) (hs i)
    let P := fun i ↦ (s i).stack.length = 0
    refine branch (P := P) (ofSP (hh.snd.snd.snd.fst.len.eq (Run.zero _))) ?_ ?_
    · refine (ofSP (hh.pull ((E.on C).on_lift P))).congr fun i ↦ ?_
      have he := step (g i.val.val)
      rw [show (g i.val.val).1.state (g i.val.val).2.val = _ from hs i.val] at he
      have hz : (s i.val).stack = [] := List.length_eq_zero_iff.mp i.2
      have hb : s i.val = ⟨[],(s i.val).point⟩ := by rw [← hz]
      rw [hb] at he
      rw [hb]
      exact congrArg (tape _ _) (Eq.symm (show _ = some _ from he))
    let F := fun i ↦ ¬ P i
    let p := @Subtype.val {i // C i} F
    let z := fun i ↦ u (a (p i))
    have hex (i : {i // F i}) : ∃ f fs, (s (p i)).stack = f :: fs :=
      List.exists_cons_of_ne_nil fun e ↦ i.2 (List.length_eq_zero_iff.mpr e)
    choose f fs hf using hex
    have e (i) : s (p i) = ⟨f i :: fs i,(s (p i)).point⟩ := by rw [← hf]
    refine tryingUnverifiedEquations_aux_stepCode (I := fun i ↦ (z i).I)
      (A := fun i ↦ A (z i)) (R := fun i ↦ (z i).R) (w := fun i ↦ (z i).w)
      (f := f) (fs := fs) (p := fun i ↦ (s (p i)).point)
      (t := fun i ↦ (z i).raw (t (a (p i)))) (K := K) hd
      (fun _ ↦ Case.tu _) (fun _ ↦ Case.box _) (fun _ ↦ mod_spec _ _ _) (fun _ ↦ rankBound _)
      ((hh.pull ((E.on C).on_lift F)).congr fun i ↦ congrArg (fun s ↦ tape _ _ (some s)) (e i)) ?_
    intro i
    rw [← e,← hs]
    exact step _
  refine (ofSP (h.pull (E.on_lift fun i ↦ ¬ C i))).congr fun i ↦ ?_
  have hz : b i.val = none := Option.not_isSome_iff_eq_none.mp i.2
  have he := step (g i.val)
  rw [show (g i.val).1.state (g i.val).2.val = none from hz] at he
  rw [hz]
  exact congrArg (tape _ _) (Eq.symm (show _ = none from he))

/-! ### Empty coordinate sets

With no variables there is only one possible candidate. The input contains no
objective denominator, so the Boolean tests use the group table and equality
of the supplied targets with zero.
-/

private def homogeneous (u : Case K D) :=
  (∀ a, u.I.sys.b a = 0) ∧ (∀ i, (u.w i).num = 0)

private theorem zeroRank (u : Case K D) (hn : u.I.n = 0) : (A u).r = 0 := by
  change (chosen u.I.sys.T u.w).card = 0
  rw [card_eq_zero,eq_empty_iff_forall_notMem]
  intro i hi
  have h := (mem_filter.mp hi).2
  have t := rank_le_card_width (overQ (H u.I.sys.T u.w (i.val+1) i.isLt))
  rw [Fintype.card_fin] at t
  exact (Nat.not_lt_zero _) (lt_of_lt_of_le h (t.trans_eq hn))

private theorem trivialReady (u : Case K D) (hn : u.I.n = 0) :
    ready D u.tu u.w ↔ homogeneous u := by
  let _ : IsEmpty (Fin u.I.n) := ⟨fun i ↦ Fin.elim0 (i.cast hn)⟩
  constructor
  · rintro ⟨_,⟨x,hx,hw⟩,_⟩
    have e : x = 0 := Subsingleton.elim _ _
    subst x
    rw [mulVec_zero] at hx
    refine ⟨fun a ↦ ?_,fun i ↦ ?_⟩
    · simpa [intVec] using congrFun hx.symm a
    simpa using (hw i i.isLt).symm
  rintro ⟨hb,hw⟩
  exact ⟨fun a ↦ isEmptyElim a,⟨0,by simp [hb,intVec,funext_iff],
    fun i _ ↦ by simp [hw]⟩,fun i ↦ Fin.elim0 (i.cast (zeroRank u hn))⟩

private theorem zeroStep (u : Case K D) (hn : u.I.n = 0) (t : ℕ) (ht : t < N u) :
    u.raw t = (if (u.state t).isSome = true ∧ u.I.L.r = 0 then
      some ⟨[],some 0⟩ else none) ∧ checkPoint u.I u.w (A u) (u.raw t) = u.raw t := by
  let _ : IsEmpty (Fin u.I.n) := ⟨fun i ↦ Fin.elim0 (i.cast hn)⟩
  have hr := zeroRank u hn
  let _ : IsEmpty (Fin (A u).r) := ⟨fun i ↦ Fin.elim0 (i.cast hr)⟩
  let done := some (State.mk [] (some (0 : Vec ℤ u.I.n)))
  have feasible (h : homogeneous u) : AtStage u.I (A u) 0 0 ↔ u.I.L.r = 0 := by
    have hb : u.I.sys.b = 0 := funext h.1
    simp [AtStage,Center.Data.problem,Instance.Feasible,System.Contains,Within,hb,evaluate,eq_comm]
  have check (h : homogeneous u) (hz : u.I.L.r = 0) :
      checkPoint u.I u.w (A u) done = done := by
    have h₀ := (feasible h).mpr hz
    have hx : AtStage u.I (A u) (A u).r 0 := by rw [hr]; exact h₀
    exact ite_eq_left ⟨hx,h₀.1,fun i ↦ by simp [h.2]⟩
  have idle : ∀ l ≤ N u, u.state l = none ∨
      homogeneous u ∧ (u.state l = some (initialStack u.I (A u)) ∨
        u.state l = done ∧ u.I.L.r = 0) := by
    intro l hl
    induction l with
    | zero =>
      rw [u.init,first]
      split
      next h => exact .inr ⟨(trivialReady u hn).mp h,.inl rfl⟩
      exact .inl rfl
    | succ l ih =>
      obtain ⟨hs,hc⟩ := u.spec.2.1 l hl
      rw [hc]
      rcases ih (by omega) with h|⟨hw,h|⟨h,hz⟩⟩
      · rw [h] at hs
        exact .inl (by rw [show u.raw l = none from hs]; rfl)
      · rw [h] at hs
        simp only [initialStack,Step,hr,ite_true] at hs
        rcases hs with ⟨he,_⟩|⟨x,he,hx,_⟩
        · exact .inl (by rw [he]; rfl)
        have ex : x = 0 := Subsingleton.elim _ _
        subst x
        have hz := (feasible hw).mp hx
        rw [show u.raw l = done from he,check hw hz]
        exact .inr ⟨hw,.inr ⟨rfl,hz⟩⟩
      rw [h] at hs
      rw [show u.raw l = done from hs,check hw hz]
      exact .inr ⟨hw,.inr ⟨rfl,hz⟩⟩
  have hs := (u.spec.2.1 t ht).1
  rcases idle t ht.le with h|⟨hw,h|⟨h,hz⟩⟩ <;> rw [h] at hs ⊢
  · rw [show u.raw t = none from hs]; exact ⟨rfl,rfl⟩
  · simp only [initialStack,Step,hr,ite_true] at hs
    rcases hs with ⟨he,hno⟩|⟨x,he,hx,_⟩
    · have hz : u.I.L.r ≠ 0 := fun e ↦ hno ⟨_,(feasible hw).mpr e⟩
      rw [he,ite_eq_right (fun h ↦ hz h.2)]
      exact ⟨rfl,rfl⟩
    have ex : x = 0 := Subsingleton.elim _ _
    subst x
    have hz := (feasible hw).mp hx
    rw [show u.raw t = done from he,ite_eq_left ⟨rfl,hz⟩]
    exact ⟨rfl,check hw hz⟩
  rw [show u.raw t = done from hs,ite_eq_left ⟨rfl,hz⟩]
  exact ⟨rfl,check hw hz⟩

private theorem zeroVector {Ω : Type*} {n : Ω → ℕ} (E : Env Ω) (h : ∀ i, n i = 0)
    (f : ∀ i, Fin (n i) → Value) :
    Seed.SP E (fun i ↦ .vec (n i) (f i)) :=
  (Seed.Run.nil E (fun _ ↦ id (α := Value))).congr fun i ↦
    Value.vec_eq (h i).symm fun j ↦ Fin.elim0 j

private theorem zeroInit {Ω : Type*} (g : Ω → Case K D) (hn : ∀ i, (g i).I.n = 0) :
    Seed.SP (envOf (input ∘ g)) (fun i ↦ atTime (g i) 0) := by
  let E := envOf (input ∘ g)
  have a : Seed.SP E (input ∘ g) := Seed.Run.arg _
  have h := a.fst.snd.snd.fst
  have hb := h.len.all (R := fun i j ↦ (g i).I.sys.b j = 0) fun _ l hj ↦ by
    have v := (h.pull l).get (i := fun j ↦ j.2) hj
    exact (v.eqQ (v.subQ v)).iff fun _ ↦ by simp
  have w := a.snd.snd
  have hw := w.len.all (R := fun i j ↦ ((g i).w j).num = 0) fun _ l hj ↦ by
    have v := ((w.pull l).get (i := fun j ↦ j.2) hj).snd.fst
    exact (v.eqQ (v.subQ v)).iff fun _ ↦ by simp
  have guard := (hb.conj hw).iff (B := fun i ↦ ready D (g i).tu (g i).w)
    fun i ↦ (trivialReady _ (hn i)).symm
  have z : Seed.SP E (fun i ↦ .idx (A (g i)).r) :=
    (Seed.Run.zero E).congr fun i ↦ congrArg Value.idx (zeroRank _ (hn i)).symm
  have ha : Seed.SP E (fun i ↦ tryingUnverifiedEquations_aux_rows (A (g i))) :=
    zeroVector E (fun i ↦ zeroRank _ (hn i)) _
  have hc : Seed.SP E (fun i ↦ .integerVector (clearedObjective (g i).I.c)) := zeroVector E hn _
  have nil := Seed.Run.nil E (fun i ↦ @Value.integerVector (g i).I.n)
  have hf := (z.both (hc.both ((Seed.Run.zero E).both nil))).singleton
    (e := fun _ ↦ tryingUnverifiedEquations_aux_frame)
    (a := fun i ↦ ⟨(A (g i)).r,clearedObjective (g i).I.c,0,[]⟩)
  have yes := (Seed.Run.yes E).both (a.both (ha.both (hf.both ((Seed.Run.no E).both nil))))
  refine (guard.ite yes ((Seed.Run.no E).both (Seed.Run.no E))).congr fun i ↦ ?_
  rw [atTime,Case.init,first]
  split_ifs <;> rfl

private theorem zeroAdvance {Ω : Type*} (g : Ω → Site K D) (hn : ∀ i, (g i).1.I.n = 0) :
    Seed.SP (envOf (args ∘ g)) (rawTape ∘ g) := by
  let E := envOf (args ∘ g)
  let u := fun i ↦ (g i).1
  let t := fun i ↦ (g i).2.val
  let b := fun i ↦ (u i).state (t i)
  have a : Seed.SP E (args ∘ g) := Seed.Run.arg _
  let y := fun i ↦ match atTime (u i) (t i) with
    | .pair _ y => y
    | _ => .bit false
  have h : Seed.SP E (fun i ↦ .pair (.bit (b i).isSome) (y i)) := by
    refine a.snd.snd.congr fun i ↦ ?_
    change atTime (u i) (t i) = _
    simp only [y,atTime,b]
    cases (u i).state (t i) <;> rfl
  let r := fun i ↦ (u i).I.L.e.symm (u i).I.L.r
  have target := a.fst.fst.fst.snd.snd
  have cell := ((a.fst.fst.fst.fst.get (i := r) target).get (i := r) target)
  have hz := (cell.eq target).iff (B := fun i ↦ (u i).I.L.r = 0) fun i ↦ by
    change ((u i).I.L.e.symm ((u i).I.L.e (r i) + (u i).I.L.e (r i))).val = (r i).val ↔ _
    simp [r,← Fin.ext_iff]
  have ha : Seed.SP E (fun i ↦ tryingUnverifiedEquations_aux_rows (A (u i))) :=
    zeroVector E (fun i ↦ zeroRank _ (hn i)) _
  have hx : Seed.SP E (fun i ↦ .integerVector (0 : Vec ℤ (u i).I.n)) := zeroVector E hn _
  have nil := Seed.Run.nil E (fun i ↦ @tryingUnverifiedEquations_aux_frame (u i).I.n)
  have point := hx.singleton (e := fun _ ↦ Value.integerVector)
    (a := fun i ↦ (0 : Vec ℤ (u i).I.n))
  have ok := (Seed.Run.yes E).both (a.fst.both (ha.both (nil.both ((Seed.Run.yes E).both point))))
  refine ((h.fst.holds.conj hz).ite ok ((Seed.Run.no E).both (Seed.Run.no E))).congr fun i ↦ ?_
  change _ = tape (input (u i)) (A (u i)) ((u i).raw (t i))
  rw [(zeroStep (u i) (hn i) _ (g i).2.isLt).1]
  unfold b
  split_ifs <;> rfl

private theorem initPlain : Plain (@m K D) input (fun u ↦ atTime u 0) := by
  let X := @input K D
  let C := fun u : Case K D ↦ u.I.n = 0
  have h : Act (envOf X) X := Act.arg _ rfl
  refine tryingUnverifiedEquations_aux_Plain.branch (P := C)
    (tryingUnverifiedEquations_aux_Plain.ofAct h.fst.snd.snd.snd.fst.len.empty) ?_ ?_
  · let g := @Subtype.val (Case K D) C
    have a : Act (envOf (X ∘ g)) (X ∘ g) := Act.arg _ rfl
    exact tryingUnverifiedEquations_aux_Plain.withGroup (I := fun i ↦ (g i).I)
      a a.fst (zeroInit g fun i ↦ i.2)
  let g := @Subtype.val (Case K D) (fun u ↦ ¬ C u)
  have a : Act (envOf (X ∘ g)) (X ∘ g) := Act.arg _ rfl
  refine tryingUnverifiedEquations_aux_Plain.withCost (I := fun i ↦ (g i).I)
    a a.fst (fun i ↦ Nat.pos_of_ne_zero i.2) ?_
  refine (initCode (I := fun i ↦ (g i).I) (v := fun i ↦ (g i).w)
    (R := fun i ↦ (g i).R) D (fun _ ↦ Case.tu _) (fun _ ↦ Case.le _) (Run.arg _)).congr
    fun i ↦ ?_
  rw [atTime,Case.init]

private theorem advancePlain (hd : 1 ≤ D) :
    Plain (fun i : Site K D ↦ m i.1) args rawTape := by
  let X := @args K D
  let C := fun u : Site K D ↦ u.1.I.n = 0
  have h : Act (envOf X) X := Act.arg _ rfl
  refine tryingUnverifiedEquations_aux_Plain.branch (P := C)
    (tryingUnverifiedEquations_aux_Plain.ofAct h.fst.fst.snd.snd.snd.fst.len.empty) ?_ ?_
  · let g := @Subtype.val (Site K D) C
    have a : Act (envOf (X ∘ g)) (X ∘ g) := Act.arg _ rfl
    exact tryingUnverifiedEquations_aux_Plain.withGroup (I := fun i ↦ (g i).1.I)
      a a.fst.fst (zeroAdvance g fun i ↦ i.2)
  let g := @Subtype.val (Site K D) (fun u ↦ ¬ C u)
  have a : Act (envOf (X ∘ g)) (X ∘ g) := Act.arg _ rfl
  exact tryingUnverifiedEquations_aux_Plain.withCost (I := fun i ↦ (g i).1.I)
    a a.fst.fst (fun i ↦ Nat.pos_of_ne_zero i.2) (advanceCode g hd)

private theorem countPlain : Plain (@m K D) input (fun u ↦ .idx (N u)) := by
  let X := @input K D
  let E := envOf X
  have a : Act E X := Act.arg _ rfl
  refine tryingUnverifiedEquations_aux_Plain.withGroup (I := Case.I) a a.fst ?_
  have b : Seed.SP E X := Seed.Run.arg _
  let c := fun u : Case K D ↦ u.I.n * D * u.R + 2
  have hc : Seed.SP E (fun u ↦ .idx (c u)) :=
    ((b.fst.snd.snd.snd.fst.len.mul (Seed.Run.const E D)).mul b.snd.fst).add (Seed.Run.const E 2)
  have hp : ∀ k : ℕ, Seed.SP E (fun u ↦ .idx ((c u+4)^k)) := by
    intro k
    induction k with
    | zero => simp; exact Seed.Run.one E
    | succ k ih => simp only [pow_succ]; exact ih.mul (hc.add (Seed.Run.const E 4))
  exact (hc.mul (hp K)).add (Seed.Run.const E 2)

private def out (u : Case K D) := (u.ans.map Value.integerVector).getD (.bit false)

private theorem finishPlain : Plain (@m K D) (fun u ↦ atTime u (N u)) out := by
  let X := fun u : Case K D ↦ atTime u (N u)
  let E := envOf X
  let P := fun u : Case K D ↦ u.ans.isSome = true
  let y := fun u ↦ match X u with
    | .pair _ y => y
    | _ => .bit false
  have e : X = fun u ↦ Value.pair (.bit (decide (P u))) (y u) := by
    funext u
    simp only [P,y,X,atTime,u.spec.2.2.1]
    cases u.ans <;> rfl
  have h := Act.arg E e
  apply tryingUnverifiedEquations_aux_Plain.ofAct
  obtain ⟨_,test⟩ := h.fst
  refine Seed.Integral.split (E := E) (C := P) test ?_ ?_
  · let F := E.on P
    choose z hz using fun i : {i // P i} ↦ Option.isSome_iff_exists.mp i.2
    have eq : F.src = fun i ↦ tape (input i.1) (A i.1) (some ⟨[],some (z i)⟩) := by
      funext i
      change atTime i.1 (N i.1) = _
      rw [atTime,i.1.spec.2.2.1,hz]
      rfl
    have a := Act.arg F eq
    have v := a.snd.snd.snd.snd.snd
    have b : Act F (fun _ ↦ .idx 0) := a.snd.snd.snd.fst.len
    have he : (fun i : {i // P i} ↦ out i.val) = fun i ↦ Value.integerVector (z i) := by
      funext i; simp [out,hz]
    rw [he]
    exact (v.pair b).reg .get .get (fun _ ↦ rfl) (fun _ ↦ rfl)
  let F := E.on (fun i ↦ ¬ P i)
  have eq : F.src = fun _ ↦ Value.pair (.bit false) (.bit false) := by
    funext i
    change atTime i.1 (N i.1) = _
    rw [atTime,i.1.spec.2.2.1,Option.not_isSome_iff_eq_none.mp i.2]
    rfl
  have he : (fun i : {i // ¬ P i} ↦ out i.val) = fun _ ↦ Value.bit false := by
    funext i; simp [out,Option.not_isSome_iff_eq_none.mp i.2]
  rw [he]
  exact (Act.arg F eq).fst

/-! ### Space bounds for the stack -/

private theorem pointWidth (b : Case K D) (x : Vec ℤ b.I.n) (hx : b.I.problem.Feasible x) :
    (Value.integerVector x).width ≤ (input b).width := by
  have le (a z : ℤ) (h : a.natAbs ≤ z.natAbs) :
      (Value.rat a).width ≤ (Value.rat z).width := by
    simp only [Value.width,RationalTape.ratSize,Rat.num_intCast,Rat.den_intCast]
    exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.size_le_size h) _) _
  let l := b.I.sys.lower
  let u := b.I.sys.upper
  have entry (v : Vec (Option ℤ) b.I.n) (j : Fin b.I.n) (a : ℤ) (e : v j = some a) :
      (Value.rat a).width ≤ (Value.ends v).width := by
    have h := Finset.le_sup (s := Finset.univ) (f := fun i ↦ (Value.endpoint (v i)).width)
      (Finset.mem_univ j)
    rw [e] at h
    exact (le_max_right ..).trans h
  apply Finset.sup_le (s := Finset.univ)
  intro i _
  obtain ⟨a,z,ha,hz,_⟩ := b.box i
  have := hx.1.2.1 i a ha
  have := hx.1.2.2 i z hz
  have lo := entry l i a ha
  have hi := entry u i z hz
  have hv : (Value.rat (x i)).width ≤ max (Value.ends l).width (Value.ends u).width := by
    rcases le_total (x i) 0 with h|h
    · exact (le _ a (by omega)).trans (lo.trans (le_max_left ..))
    exact (le _ z (by omega)).trans (hi.trans (le_max_right ..))
  unfold l u at hv
  simp only [input,trialInput,Center.Data.input,Value.width]
  exact hv.trans (by omega)

/-- Bound one new cost using just the parent frame, so that no width estimate
is iterated more often than the depth of the recursion. -/
private structure Push (K D : ℕ) where
  u : Case K D
  f : Frame u.I.n
  i : Fin (A u).r
  stage : f.stage = i.val + 1

private def feed (p : Push K D) := Value.pair (input p.u)
  (.pair (tryingUnverifiedEquations_aux_rows (A p.u)) (tryingUnverifiedEquations_aux_frame p.f))

private def pushed (p : Push K D) :=
  let d := tryingUnverifiedEquations_aux_width p.u.I
  tape (input p.u) (A p.u)
    (Descend p.i.val D p.u.R d (digits d p.f.c) ((A p.u).rows p.i) p.f [])

private theorem degree (K D : ℕ) : ∃ e, ∀ p : Push K D,
    (pushed p).width ≤ ((feed p).words + (feed p).width + 2)^e := by
  let E := envOf (@feed K D)
  have a : SP E feed := Run.arg _
  have hj : SP E (fun p ↦ .idx p.i.val) :=
    (a.snd.snd.fst.sub (Run.one E)).congr fun p ↦ by simp [p.stage]
  have hd := tryingUnverifiedEquations_aux_widthCode (I := fun p : Push K D ↦ p.u.I) a.fst.fst
  have hc := tryingUnverifiedEquations_aux_priceCode (n := fun p : Push K D ↦ p.u.I.n) (c := fun p ↦ p.f.c) hd a.snd.snd.snd.fst
  have ht : SP E pushed :=
    tryingUnverifiedEquations_aux_descendCode (n := fun p : Push K D ↦ p.u.I.n) (A := fun p ↦ A p.u) (f := fun p ↦ p.f)
      (fs := fun _ ↦ []) (w := fun p ↦ (A p.u).rows p.i)
      D a.fst a.snd.fst (Run.nil E (fun _ ↦ tryingUnverifiedEquations_aux_frame))
      a.snd.snd hj a.fst.snd.fst hd hc ((a.snd.fst.get (i := Push.i) hj).fst)
  obtain ⟨_,t,he,_,e,hb⟩ := ht.integer (fun _ ↦ rfl)
  exact ⟨e,fun p ↦ (he p).sized.2.2.2.2.trans (hb p (feed p).width le_rfl)⟩

private abbrev cap (u : Case K D) := u.I.n*D*u.R+2
private abbrev vw (u : Case K D) := u.I.n + u.I.n + 1
private def fw (u : Case K D) := K + cap u + 3 * vw u + 10
private def baseWords (u : Case K D) := (input u).words + (atTime u 0).words + fw u + 2

private def budget (e : ℕ) (u : Case K D) : ℕ → ℕ
  | 0 => (input u).width + (atTime u 0).width
  | l+1 => budget e u l + (baseWords u + budget e u l + 2)^e

private theorem increasing (e : ℕ) (u : Case K D) : Monotone (budget e u) :=
  monotone_nat_of_le_succ fun _ ↦ Nat.le_add_right ..

private def good (e : ℕ) (u : Case K D) (f : Frame u.I.n) :=
  f.stage ≤ K ∧ f.calls ≤ cap u ∧ f.ends.length ≤ 2 ∧
  (∀ x ∈ f.ends, (Value.integerVector x).width ≤ (input u).width) ∧
  (Value.integerVector f.c).width ≤ budget e u (K-f.stage)

private def header (u : Case K D) :=
  (tryingUnverifiedEquations_aux_rows (A u)).words ≤ (atTime u 0).words ∧
  (tryingUnverifiedEquations_aux_rows (A u)).width ≤ (atTime u 0).width

private theorem vecWords (u : Case K D) (x : Vec ℤ u.I.n) :
    (Value.integerVector x).words = vw u := by
  simp [Value.integerVector,Value.rats,Value.words,vw]

private theorem frameSize {e : ℕ} {u : Case K D} {f : Frame u.I.n} (h : good e u f) :
    (tryingUnverifiedEquations_aux_frame f).words ≤ fw u ∧
    (tryingUnverifiedEquations_aux_frame f).width ≤ budget e u (K-f.stage) := by
  obtain ⟨hs,hc,hl,he,hx⟩ := h
  have hw := Value.list_words (xs := f.ends) (enc := Value.integerVector)
    (fun x _ ↦ (vecWords u x).le)
  have ht := Nat.mul_le_mul_right (vw u) hl
  have hb := Value.list_width (xs := f.ends) (enc := Value.integerVector) he
  have ho := increasing e u (Nat.zero_le (K-f.stage))
  rw [budget] at ho
  unfold tryingUnverifiedEquations_aux_frame fw
  simp only [Value.words,Value.width,vecWords]
  change (Value.ofList Value.integerVector f.ends).words ≤ _ at hw
  change (Value.ofList Value.integerVector f.ends).width ≤ _ at hb
  omega

private theorem child {u : Case K D} {e : ℕ}
    (he : ∀ p : Push K D, (pushed p).width ≤ ((feed p).words + (feed p).width + 2)^e)
    (ha : header u) {f : Frame u.I.n} (hf : good e u f)
    (i : Fin (A u).r) (hi : f.stage = i.val+1) (hl : f.calls < cap u)
    {q} (hq : Trial.query (tryingUnverifiedEquations_aux_width u.I)
      (digits (tryingUnverifiedEquations_aux_width u.I) f.c) ((A u).rows i).w f.ends = some q) :
    good e u ⟨i.val,q,0,[]⟩ := by
  have h := hf.1
  refine ⟨by dsimp; omega,Nat.zero_le _,by simp,by simp,?_⟩
  let p : Push K D := ⟨u,f,i,hi⟩
  have hw : (feed p).words ≤ baseWords u := by
    have h₁ := (frameSize hf).1
    have h₂ := ha.1
    simp only [feed,p,Value.words,baseWords]
    omega
  have hb : (feed p).width ≤ budget e u (K-f.stage) := by
    have h₁ := (frameSize hf).2
    have h₂ := ha.2
    have h₃ := increasing e u (Nat.zero_le (K-f.stage))
    rw [budget] at h₃
    simp only [feed,p,Value.width]
    omega
  have hh : (Value.integerVector q).width ≤ (pushed p).width := by
    simp only [pushed,p,Descend,show f.calls < u.I.n*D*u.R+2 from hl,ite_true,hq,Option.map_some]
    let g : Frame u.I.n := ⟨i.val,q,0,[]⟩
    let r := {f with calls := f.calls+1}
    have h₁ : (Value.integerVector q).width ≤ (tryingUnverifiedEquations_aux_frame g).width :=
      le_trans (le_max_left ..) (le_max_right ..)
    have h₂ := (Value.list_mem (enc := tryingUnverifiedEquations_aux_frame)
      (show g ∈ [g,r] by simp)).2
    exact (h₁.trans h₂).trans ((le_max_left ..).trans ((le_max_right ..).trans
      ((le_max_right ..).trans (le_max_right ..))))
  change _ ≤ budget e u (K-i.val)
  rw [show K-i.val = K-f.stage+1 by omega,budget]
  exact hh.trans ((he p).trans (le_trans (Nat.pow_le_pow_left
    (Nat.add_le_add_right (Nat.add_le_add hw hb) _) _) (Nat.le_add_left ..)))

private theorem keepEnds {w : OrderedRow n} {c z : Vec ℤ n} {l a : List (Vec ℤ n)}
    (h : bracketStep w c z l = .keep a) : a.length ≤ 2 ∧ ∀ x ∈ a, x = z ∨ x ∈ l := by
  rcases l with _|⟨x,_|⟨y,_|⟨t,ts⟩⟩⟩ <;>
    simp only [bracketStep,secantStep,interpolateAt] at h <;>
    split_ifs at h <;> cases h <;> simp

private def stackOK (e : ℕ) (u : Case K D) (s : Option (State u.I.n)) :=
  ∀ t, s = some t → header u ∧ (∀ f ∈ t.stack, good e u f)

private def pointOK (u : Case K D) (s : Option (State u.I.n)) :=
  ∀ t, s = some t → ∀ x ∈ t.point, (Value.integerVector x).width ≤ (input u).width

private theorem checkOK (e : ℕ) (u : Case K D) {s : Option (State u.I.n)} (h : stackOK e u s) :
    stackOK e u (checkPoint u.I u.w (A u) s) ∧ pointOK u (checkPoint u.I u.w (A u) s) := by
  rcases s with _|⟨_|⟨f,fs⟩,_|x⟩
  · exact ⟨h,by simp [checkPoint,pointOK]⟩
  · exact ⟨h,by simp [checkPoint,pointOK]⟩
  · rw [checkPoint]
    split
    next hx => exact ⟨h,by simpa [pointOK] using pointWidth u x hx.1.1⟩
    simp [stackOK,pointOK]
  · exact ⟨h,by simp [checkPoint,pointOK]⟩
  rw [checkPoint]
  split
  next hx => exact ⟨h,by simpa [pointOK] using pointWidth u x hx.1⟩
  simp [stackOK,pointOK]

private theorem rawOK {e : ℕ}
    (he : ∀ p : Push K D, (pushed p).width ≤ ((feed p).words + (feed p).width + 2)^e)
    (u : Case K D) {s r : Option (State u.I.n)}
    (hs : stackOK e u s) (hp : pointOK u s)
    (ht : Step u.I (A u) D u.R (tryingUnverifiedEquations_aux_width u.I) s r) :
    stackOK e u r := by
  rcases s with _|⟨_|⟨f,fs⟩,z⟩
  · exact (show r = none from ht).symm ▸ hs
  · exact (show r = some ⟨[],z⟩ from ht).symm ▸ hs
  obtain ⟨hu,hl⟩ := hs _ rfl
  simp only [List.forall_mem_cons] at hl
  obtain ⟨hf,hr⟩ := hl
  simp only [Step] at ht
  split at ht
  · rcases ht with ⟨rfl,_⟩|⟨x,rfl,_⟩
    · simp [stackOK]
    rintro _ h; cases h; exact ⟨hu,hr⟩
  obtain ⟨i,hi,ht⟩ := ht
  cases z with
  | none =>
    simp only [Descend] at ht
    split at ht
    next hc =>
      cases hq : Trial.query (tryingUnverifiedEquations_aux_width u.I)
          (digits (tryingUnverifiedEquations_aux_width u.I) f.c) ((A u).rows i).w f.ends with
      | none => rw [hq] at ht; subst r; simp [stackOK]
      | some q =>
        rw [hq] at ht
        subst r
        rintro _ h; cases h
        refine ⟨hu,?_⟩
        simp only [List.forall_mem_cons]
        exact ⟨child he hu hf i hi hc hq,⟨hf.1,hc,hf.2.2⟩,hr⟩
    subst r; simp [stackOK]
  | some z =>
    have hz := hp _ rfl z rfl
    simp only [resume] at ht
    split at ht
    · subst r; rintro _ h; cases h; exact ⟨hu,hr⟩
    next l hkeep =>
      subst r
      rintro _ h; cases h
      obtain ⟨ht,hmem⟩ := keepEnds hkeep
      refine ⟨hu,?_⟩
      simp only [List.forall_mem_cons]
      refine ⟨⟨hf.1,hf.2.1,ht,?_,hf.2.2.2.2⟩,hr⟩
      intro x hx
      rcases hmem x hx with rfl|h
      · exact hz
      exact hf.2.2.2.1 _ h
    subst r; simp [stackOK]

private theorem invariant {e : ℕ}
    (he : ∀ p : Push K D, (pushed p).width ≤ ((feed p).words + (feed p).width + 2)^e)
    (u : Case K D) (j : ℕ) (hj : j ≤ N u) :
    stackOK e u (u.state j) ∧ pointOK u (u.state j) ∧
      tryingUnverifiedEquations_aux_time (cap u) (u.state j) ≤ N u := by
  induction j with
  | zero =>
    rcases u.spec.1 with ⟨_,_,hs⟩|⟨_,hs⟩
    · change u.state 0 = some (initialStack u.I (A u)) at hs
      have h := rankBound u
      rw [hs]
      refine ⟨?_,by simp [initialStack,pointOK],?_⟩
      · let f : Frame u.I.n := ⟨(A u).r,clearedObjective u.I.c,0,[]⟩
        have hwidth : (tryingUnverifiedEquations_aux_frame f).width ≤ (atTime u 0).width := by
          rw [atTime,hs]
          exact (Value.list_mem (enc := tryingUnverifiedEquations_aux_frame)
            (show f ∈ [f] by simp)).2.trans ((le_max_left ..).trans ((le_max_right ..).trans
              ((le_max_right ..).trans (le_max_right ..))))
        have hc : (Value.integerVector f.c).width ≤ (atTime u 0).width :=
          (le_max_left ..).trans ((le_max_right ..).trans hwidth)
        rintro _ ht; cases ht
        constructor
        · unfold header
          rw [atTime,hs]
          simp only [tape,tryingUnverifiedEquations_aux_rows,Value.words,Value.width]
          omega
        simp only [initialStack,List.forall_mem_cons]
        refine ⟨⟨h,Nat.zero_le _,by simp,by simp,?_⟩,by simp⟩
        exact (hc.trans (Nat.le_add_left _ (input u).width)).trans
          (increasing e u (Nat.zero_le _))
      simp only [initialStack,tryingUnverifiedEquations_aux_time,tryingUnverifiedEquations_aux_fuel,
        Option.toList_none,List.length_nil,tsub_zero,add_zero]
      exact Nat.add_le_add_right (Nat.mul_le_mul_left (cap u)
        (Nat.pow_le_pow_right (by omega) h)) _
    rw [hs]; simp [stackOK,pointOK,tryingUnverifiedEquations_aux_time]
  | succ j ih =>
    obtain ⟨ha,hp,hb⟩ := ih (by omega)
    obtain ⟨ht,hc⟩ := u.spec.2.1 j hj
    have hg := checkOK e u (rawOK he u ha hp ht)
    rw [hc]
    refine ⟨hg.1,hg.2,?_⟩
    generalize u.state j = s at ht hb
    rcases s with _|⟨_|⟨f,fs⟩,p⟩
    · rw [show u.raw j = none from ht]; exact Nat.zero_le _
    · rw [show u.raw j = some ⟨[],p⟩ from ht]
      cases p with
      | none => exact hb
      | some x =>
        rw [checkPoint]; split
        · exact hb
        exact Nat.zero_le _
    obtain ⟨hlt,hne⟩ := tryingUnverifiedEquations_aux_progress ht
    exact (tryingUnverifiedEquations_aux_check _ hne).1.trans (hlt.le.trans hb)

private def tapeWords (u : Case K D) :=
  (input u).words + (atTime u 0).words + (N u * fw u + N u) + vw u + 12

private theorem storage {e : ℕ}
    (he : ∀ p : Push K D, (pushed p).width ≤ ((feed p).words + (feed p).width + 2)^e)
    (u : Case K D) (j : ℕ) (hj : j ≤ N u) :
    (atTime u j).words ≤ tapeWords u ∧ (atTime u j).width ≤ budget e u K := by
  obtain ⟨hs,hp,ht⟩ := invariant he u j hj
  unfold atTime
  generalize u.state j = s at *
  rcases s with _|⟨fs,p⟩
  · simp [tape,Value.words,Value.width,tapeWords]
  obtain ⟨⟨wa,ba⟩,hg⟩ := hs _ rfl
  have len : fs.length ≤ N u := by
    refine le_trans (b := tryingUnverifiedEquations_aux_fuel (cap u) fs) ?_
      ((Nat.le_add_right ..).trans ht)
    clear ht hg hs hp
    induction fs with
    | nil => exact Nat.zero_le _
    | cons f fs ih => rw [List.length_cons,tryingUnverifiedEquations_aux_fuel]; omega
  have wf : (Value.ofList tryingUnverifiedEquations_aux_frame fs).words ≤ N u * fw u + N u + 1 :=
    (Value.list_words (enc := tryingUnverifiedEquations_aux_frame)
      (fun f hf ↦ (frameSize (hg f hf)).1)).trans
        (Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_right _ len) len) _)
  have bf : (Value.ofList tryingUnverifiedEquations_aux_frame fs).width ≤ budget e u K :=
    Value.list_width fun f hf ↦ (frameSize (hg f hf)).2.trans (increasing _ _ (Nat.sub_le ..))
  have wp : (Value.ofList Value.integerVector p.toList).words ≤ vw u + 2 := by
    refine (Value.list_words (enc := Value.integerVector)
      (fun x _ ↦ (vecWords u x).le)).trans ?_
    cases p <;> simp
  have bp : (Value.ofList Value.integerVector p.toList).width ≤ (input u).width :=
    Value.list_width fun x hx ↦ hp _ rfl x (Option.mem_toList.mp hx)
  have h := increasing e u (Nat.zero_le K)
  rw [budget] at h
  simp only [tryingUnverifiedEquations_aux_rows,Value.words,Value.width] at wa ba
  unfold tryingUnverifiedEquations_aux_frame at wf bf
  simp only [tape,tapeWords,Value.words,Value.width]
  omega

open EquationProgram.Bound
private abbrev dim (u : Case K D) := u.I.size + u.j + u.R
private abbrev bits (u : Case K D) := dim u + (input u).width

private theorem dimension : PB (@m K D) dim (fun u ↦ (input u).words) := by
  let dom := fun u : Case K D ↦ (⟨u.I,u.tu⟩ : Displacement.domain)
  have hi : PB (@m K D) dim (fun u ↦ u.I.input.words) :=
    (ofTime (Displacement.words.pull dom)).enlarge fun _ ↦
      (Nat.le_add_right ..).trans (Nat.le_add_right ..)
  have hn : PB (@m K D) dim (fun u ↦ u.I.n) := base.mono fun u ↦ by
    simp only [dim,Center.Data.size]; omega
  have hj : PB (@m K D) dim (fun u ↦ u.j) := base.mono fun u ↦ by unfold dim; omega
  have hr : PB (@m K D) dim (fun u ↦ u.R) := base.mono fun u ↦ Nat.le_add_left ..
  refine ((hi.add (hr.add ((hj.mul ((hn.add hn).add (.const 5))).add hj))).add
    (.const 4)).mono fun u ↦ ?_
  simp only [input,trialInput,OrderedRow.input,Value.words,Value.integerVector,Value.rats_words,
    sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  rw [show u.I.n + u.I.n + 1 + (1 + 1 + 1) + 1 = u.I.n + u.I.n + 5 by omega]
  omega

private theorem initSize :
    PB (@m K D) dim (fun u ↦ (atTime u 0).words) ∧
    PB (@m K D) bits (fun u ↦ (atTime u 0).width) := by
  obtain ⟨_,_,h,ht,hb⟩ := @initPlain K D
  exact ⟨(dimension.comp ht).mono fun u ↦ (Seed.Euclidean.integer_sized (h u)).2.2.2.1,
    ((((dimension.enlarge (fun _ ↦ Nat.le_add_right ..)).add
      (base.mono fun _ ↦ Nat.le_add_left ..))).comp hb).mono fun u ↦
        (Seed.Euclidean.integer_sized (h u)).2.2.2.2⟩

private theorem capBound : PB (@m K D) dim cap :=
  (((base.mul (.const D)).mul base).add (.const 2)).mono fun u ↦ by
    have hn : u.I.n ≤ dim u := by simp only [dim,Center.Data.size]; omega
    exact Nat.add_le_add_right (Nat.mul_le_mul (Nat.mul_le_mul_right _ hn)
      (Nat.le_add_left ..)) _

private theorem countBound : PB (@m K D) dim N :=
  (capBound.mul ((capBound.add (.const 4)).powB K)).add (.const 2)

private theorem vectorBound : PB (@m K D) dim vw :=
  ((base.add base).add (const 1)).mono fun u ↦ by simp only [dim,Center.Data.size,vw]; omega

private theorem frameBound : PB (@m K D) dim fw :=
  (((const K).add capBound).add ((const 3).mul vectorBound)).add (.const 10)

private theorem tapeBound : PB (@m K D) dim tapeWords :=
  (((dimension.add initSize.1).add ((countBound.mul frameBound).add countBound)).add
    vectorBound).add (.const 12)

private theorem widthBound (e j : ℕ) : PB (@m K D) bits (fun u ↦ budget e u j) := by
  have hw : PB (@m K D) dim baseWords :=
    ((dimension.add initSize.1).add frameBound).add (.const 2)
  induction j with
  | zero => exact (base.mono (fun u ↦ Nat.le_add_left ..)).add initSize.2
  | succ j ih =>
    simp only [budget]
    exact ih.add ((((hw.enlarge fun u ↦ Nat.le_add_right ..).add ih).add (.const 2)).powB e)

/-! ### Verification sites and total cost -/

private theorem verifier (K D : ℕ) :
    ∃ (v : ICode) (d e : ℕ) (c : Site K D → Cost),
      (∀ i, IExec v (rawTape i) (c i) (atTime i.1 (i.2.val+1))) ∧
      (∀ i, (c i).time ≤ ((rawTape i).words+2)^d) ∧
      (∀ i, (c i).bits ≤ ((rawTape i).words+(rawTape i).width+2)^e) ∧
      ∀ (q : Program), q.verify = v → ∀ i : Site K D, ∀ d' e', d ≤ d' → e ≤ e' →
        ChecksCandidates q d' e' i.1.I i.1.w (A i.1) (input i.1) (i.1.raw i.2.val) := by
  obtain ⟨v,d,e,hv⟩ := tryingUnverifiedEquations_aux_verifier
  have hz (i : Site K D) (hn : i.1.I.n = 0) :
      checkPoint i.1.I i.1.w (A i.1) (i.1.raw i.2.val) = i.1.raw i.2.val :=
    (zeroStep i.1 hn _ i.2.isLt).2
  have run (i : Site K D) : ∃ c, IExec v (rawTape i) c (atTime i.1 (i.2.val+1)) ∧
      c.time ≤ ((rawTape i).words+2)^d ∧
      c.bits ≤ ((rawTape i).words+(rawTape i).width+2)^e := by
    obtain ⟨c,_,hc,_,ht,hb,rfl⟩ := hv ⟨i.1.I,i.1.j,i.1.R,i.1.w,A i.1,i.1.raw i.2.val,hz i⟩
    rw [one_mul] at ht hb
    rw [atTime,(i.1.spec.2.1 _ i.2.isLt).2]
    exact ⟨c,hc,ht,hb⟩
  choose c hc ht hb using run
  refine ⟨v,d,e,c,hc,ht,hb,?_⟩
  intro q hq i d' e' hd he stack z hr x
  have hx : i.1.I.n = 0 → checkPoint i.1.I i.1.w (A i.1) (some ⟨stack,some x⟩) =
      some ⟨stack,some x⟩ := by
    intro hn
    have ex : z = x := funext fun j ↦ Fin.elim0 (j.cast hn)
    subst x
    rw [← hr]
    exact hz i hn
  obtain ⟨c,y,hc,hn,ht,hb,ho⟩ :=
    hv ⟨i.1.I,i.1.j,i.1.R,i.1.w,A i.1,some ⟨stack,some x⟩,hx⟩
  exact ⟨c,y,hq.symm ▸ hc,hn,ht.trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (by omega) hd)),hb.trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (by omega) he)),ho⟩

private abbrev siteM (i : Site K D) := m i.1
private abbrev siteDim (i : Site K D) := dim i.1
private abbrev siteBits (i : Site K D) := bits i.1

private theorem arguments :
    PB (@siteM K D) siteDim (fun i ↦ (args i).words) ∧
    PB (@siteM K D) siteBits (fun i ↦ (args i).words+(args i).width) := by
  obtain ⟨e,he⟩ := degree K D
  let f := fun i : Site K D ↦ i.1
  have hw : PB (@siteM K D) siteDim (fun i ↦ (args i).words) := by
    refine (((dimension.pull f).add (countBound.pull f)).add
      ((tapeBound.pull f).add (.const 3))).mono fun i ↦ ?_
    have h := (storage he i.1 _ i.2.isLt.le).1
    have hj := i.2.isLt
    simp only [Value.words,f]
    omega
  refine ⟨hw,(hw.enlarge (fun i ↦ Nat.le_add_right ..)).add ?_⟩
  refine (base.maxB ((widthBound e K).pull f)).mono fun i ↦ ?_
  exact max_le_max (Nat.le_add_left ..) (max_le (Nat.zero_le _) (storage he _ _ i.2.isLt.le).2)

private theorem finalSize :
    PB (@m K D) dim (fun u ↦ (atTime u (N u)).words) ∧
    PB (@m K D) bits (fun u ↦ (atTime u (N u)).words+(atTime u (N u)).width) := by
  obtain ⟨e,he⟩ := degree K D
  have hw := tapeBound.mono (x := fun u ↦ (atTime u (N u)).words)
    fun u ↦ (storage he u _ le_rfl).1
  exact ⟨hw,(hw.enlarge (fun _ ↦ Nat.le_add_right ..)).add
    ((widthBound e K).mono fun u ↦ (storage he u _ le_rfl).2)⟩

private theorem many {c : Site K D → Cost}
    (ht : PB siteM siteDim (fun i ↦ (c i).time)) (hb : PB siteM siteBits (fun i ↦ (c i).bits)) :
    PB m dim (fun u ↦ (Cost.many (fun j ↦ c ⟨u,j⟩)).time) ∧
    PB m bits (fun u ↦ (Cost.many (fun j ↦ c ⟨u,j⟩)).bits) := by
  constructor
  · obtain ⟨d,C,hd,h⟩ := ht
    have hw : PB (@m K D) dim (fun u ↦ C (m u) * (dim u + 2)^d (m u)) :=
      ⟨d,C,hd,fun _ ↦ le_rfl⟩
    refine ((countBound.mul hw).mono (x := fun u ↦ ∑ i, (c ⟨u,i⟩).time) (fun u ↦ ?_)).add
      ((countBound.add (.const 1)).powB 2)
    simpa only [siteM,siteDim,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] using
      sum_le_sum (s := univ) fun i : Fin (N u) ↦ fun _ ↦ h ⟨u,i⟩
  obtain ⟨e,C,he,h⟩ := hb
  exact ⟨e,C,he,fun u ↦ Finset.sup_le (s := univ) fun i _ ↦ h ⟨u,i⟩⟩

private theorem program (K : ℕ) (hd : 1 ≤ D) :
    ∃ (q : Program) (d e : ℕ) (t : Case K D → Cost),
      (∀ u, IExec q.code (input u) (t u) (out u)) ∧
      PB m dim (fun u ↦ (t u).time) ∧ PB m bits (fun u ↦ (t u).bits) ∧
      ∀ u : Case K D, ∀ d' e', d ≤ d' → e ≤ e' →
        Execution q d' e' u.I u.w D u.R (input u) u.ans := by
  obtain ⟨p,a,ha,at',ab⟩ := @countPlain K D
  obtain ⟨q,b,hb,bt,bb⟩ := @initPlain K D
  obtain ⟨r,c,hc,ct,cb⟩ := advancePlain (K := K) hd
  obtain ⟨v,d,e,g,hg,gt,gb,checks⟩ := verifier K D
  obtain ⟨s,l,hl,lt,lb⟩ := @finishPlain K D
  let body := fun i ↦ (c i).join (g i)
  have tc := arguments.1.comp ct
  have bc := arguments.2.comp cb
  have w := tc.mono (x := fun i ↦ (rawTape i).words)
    fun i ↦ (Seed.Euclidean.integer_sized (hc i)).2.2.2.1
  have z := bc.mono (x := fun i ↦ (rawTape i).width)
    fun i ↦ (Seed.Euclidean.integer_sized (hc i)).2.2.2.2
  have tg := ((w.add (.const 2)).powB d).mono gt
  have bg := ((((w.enlarge (fun _ ↦ Nat.le_add_right ..)).add z).add (.const 2)).powB e).mono gb
  obtain ⟨tm,bm⟩ := many (c := body) ((tc.add tg).add (.const 1)) (bc.maxB bg)
  let charge := fun u ↦ ((a u).join ((b u).join (Cost.many fun i ↦ body ⟨u,i⟩))).join (l u)
  have width : PB (@m K D) bits (fun u ↦ (input u).words+(input u).width) :=
    (dimension.enlarge (fun _ ↦ Nat.le_add_right ..)).add (base.mono fun _ ↦ Nat.le_add_left ..)
  refine ⟨⟨p,q,r,v,s⟩,d,e,charge,fun u ↦ ?_,
    (((dimension.comp at').add (((dimension.comp bt).add tm).add (.const 1))).add
      (.const 1) |>.add (finalSize.1.comp lt)).add (.const 1),
    ((width.comp ab).maxB ((width.comp bb).maxB bm)).maxB (finalSize.2.comp lb),?_⟩
  · exact .comp (.loop (y := atTime u) (ha u) (hb u) (fun i ↦
      .comp (hc ⟨u,i⟩) (hg ⟨u,i⟩))) (hl u)
  intro u d' e' h₁ h₂
  refine ⟨A u,N u,u.state,u.raw,a u,b u,u.spec,ha u,hb u,?_⟩
  intro i hi
  let j : Site K D := ⟨u,i,hi⟩
  exact ⟨⟨⟨c j,hc j⟩,g j,hg j⟩,checks _ rfl j d' e' h₁ h₂⟩

private theorem absorb {x s a b d : ℕ} (h : x ≤ a * (s+2)^b) (hd : a+b ≤ d) :
    x ≤ 1 * (s+2)^d := by
  rw [one_mul]
  refine h.trans (le_trans ?_ (Nat.pow_le_pow_right (by omega) hd))
  rw [pow_add]
  exact Nat.mul_le_mul_right _ ((Nat.lt_two_pow_self (n := a)).le.trans
    (Nat.pow_le_pow_left (by omega) _))

private theorem uniform (K : ℕ) (hd : 1 ≤ D) :
    ∃ q : Trial.Program, ∀ a : ℕ, ∃ d e : ℕ, ∀ u : Case K D, m u = a →
      Trial.Run q d e u.I u.w D u.R u.ans := by
  obtain ⟨q,d,e,t,ht,⟨l,C,_,hw⟩,⟨r,B,_,hb⟩,exec⟩ := program K hd
  refine ⟨q,fun a ↦ ⟨max d (C a + l a),max e (B a + r a),?_⟩⟩
  intro u hu
  subst a
  exact ⟨t u,out u,ht u,(Seed.Integral.noCalls (ht u)).1,absorb (hw u) (le_max_right ..),
    absorb (hb u) (le_max_right ..),rfl,exec u _ _ (le_max_left ..) (le_max_left ..)⟩

end tryingUnverifiedEquations_aux_machine

/-- Lemma G.1 (Trying unverified equations). Run Section 10 on the supplied coordinate
box with coefficient and step guards. Verify every returned point before reuse and
against the original problem at exit. At every verification site, test arbitrary
candidates with the same verifier. Even without the height promises,
the trial takes polynomial time in the dimensions and R on numbers of polynomial bit
length and returns a feasible point or nothing. With the promises it optimizes if feasible. -/
theorem tryingUnverifiedEquations :
    ∀ k D : ℕ, 1 ≤ D → ∃ q : Trial.Program, ∀ (G : Type) [AddCommGroup G] [Fintype G],
      ∃ d e : ℕ, ∀ (I : Center.Data) (R j : ℕ) (w : Fin j → OrderedRow I.n),
        (I.L.G ≃+ G) → TotallyUnimodular I.sys.T → j ≤ k →
        (∀ a, ∃ l u, I.sys.lower a = some l ∧ I.sys.upper a = some u ∧ u - l ≤ R) →
        ∃ ans, Trial.Run q d e I w D R ans := by
  intro k D hd
  obtain ⟨q,hq⟩ := tryingUnverifiedEquations_aux_machine.uniform k hd
  refine ⟨q,?_⟩
  intro G _ _
  obtain ⟨d,e,he⟩ := hq (Fintype.card G)
  refine ⟨d,e,?_⟩
  intro I R j w iso ht hj hb
  obtain ⟨init,ok⟩ := tryingUnverifiedEquations_aux_reduce.start (I := I) hd ht hb w
  obtain ⟨state,raw,ans,hinit,hs⟩ := tryingUnverifiedEquations_aux_trace.specification hb hj init ok
  let u : tryingUnverifiedEquations_aux_machine.Case k D :=
    ⟨I,R,j,w,ht,hb,hj,state,raw,ans,hinit,hs⟩
  refine ⟨ans,he u ?_⟩
  exact (Fintype.card_fin I.L.m).symm.trans (Fintype.card_congr (I.L.e.trans iso.toEquiv))

end GroupOptimization.GroupConstrainedIP
