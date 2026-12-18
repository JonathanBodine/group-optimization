import GroupOptimization.GroupConstrainedIP.Lemmas.DependentColumnsAndRecognition
import GroupOptimization.GroupConstrainedIP.Lemmas.Dilations

/-!
# Theorem 1.8. Integer programming over dilations

Lemma H.1 removes lineality. On the resulting full column rank system, Lemma 11.2
returns a working vertex v of the undilated polyhedron. If tv is fractional, use
the tight rows at v for Claim 14.A and decode its optimum by Claim 14.B. A ray
saved by either preprocessing step is returned only after finding an integer point.
-/

noncomputable section

namespace GroupOptimization

namespace Dilation

open Polyhedra IP GroupSFM.Machine

/-- The trivial group removes the label constraint in Theorem 1.8. -/
abbrev zeroLabel (n : ℕ) : Vec Unit n := 0

/-- Theorem 1.8 supplies the integral matrix and right-hand side, rational cost and dilation t. -/
structure Data where
  p : ℕ
  n : ℕ
  A : Mat ℤ p n
  b : Vec ℤ p
  c : Fractions n
  t : ℤ

namespace Data

variable (I : Data)

/-- The inequalities of Theorem 1.8 use t times b. -/
def problem := Inequalities.plain I.A (I.t • I.b) I.c.val (zeroLabel I.n) ()

/-- Theorem 1.8 counts only rows and columns. -/
def size := I.p + I.n

/-- Theorem 1.8 supplies t separately in an integer register. -/
def input : Value :=
  .pair (.integerMatrix I.A) (.pair (.integerVector I.b) (.pair (.fractions I.c) (.rat I.t)))

end Data

end Dilation

namespace GroupConstrainedIP

open GroupSFM.Machine Polyhedra IP

open Matrix GroupSFM Certificates CircuitRows
open scoped Classical

/-! ## Composing integer programs with polynomial cost bounds -/

section
variable {Ω : Type*} {E : Env Ω} {x y : Ω → Value} {s : Ω → ℕ}
  {P : Ω → Value → Prop} {C : Ω → Prop} [DecidablePred C]

private def dilation_aux_build (E : Env Ω) (P : Ω → Value → Prop) :=
  ∃ y, Act E y ∧ ∀ i, P i (y i)

/-- Charge a subroutine at its own dimension and input width. -/
private theorem dilation_aux_call {q : ICode} {d e : ℕ} (h : Act E x) (hs : Time E.N s)
    (run : ∀ i, Runs q d e (s i) (x i) (P i)) : dilation_aux_build E P := by
  obtain ⟨_,hx⟩ := h
  choose t z he _ ht hb ok using run
  refine ⟨z,⟨_,hx.comp (q := q) ⟨t,he,?_,?_⟩⟩,ok⟩
  · exact ((hs.add (.const 2)).pow d).mono fun i ↦ by simpa using ht i
  exact (((hs.of_time.add hx.out.2).add (.const 2)).pow e).mono fun i ↦ by simpa using hb i

private theorem dilation_aux_words (h : Act E x) : Time E.N (fun i ↦ (x i).words) := by
  obtain ⟨_,h⟩ := h
  exact h.out.1

private theorem dilation_aux_index (h : Act E (fun i ↦ .idx (s i))) : Time E.N s :=
  (dilation_aux_words h).mono fun _ ↦ Nat.le_succ _

private theorem dilation_aux_congr (h : Act E x) (he : ∀ i, x i = y i) : Act E y :=
  funext he ▸ h

private theorem dilation_aux_on (h : Act E x) (C : Ω → Prop) :
    Act (E.on C) (fun i ↦ x i.val) := by
  obtain ⟨q,t,h,ht,hb⟩ := h
  exact ⟨q,t ∘ Subtype.val,fun i ↦ h i.val,ht.pull Subtype.val,hb.pull Subtype.val⟩

private theorem dilation_aux_branch (h : Act E (fun i ↦ .bit (decide (C i))))
    (yes : dilation_aux_build (E.on C) (fun i ↦ P i.val))
    (no : dilation_aux_build (E.on fun i ↦ ¬ C i) (fun i ↦ P i.val)) :
    dilation_aux_build E P := by
  obtain ⟨_,test⟩ := h
  obtain ⟨a,ha,va⟩ := yes
  obtain ⟨b,hb,vb⟩ := no
  let z := fun i ↦ if t : C i then a ⟨i,t⟩ else b ⟨i,t⟩
  refine ⟨z,Seed.Integral.split (E := E) (C := C) test ?_ ?_,fun i ↦ ?_⟩
  · exact dilation_aux_congr ha fun i ↦ by simp [z,i.2]
  · exact dilation_aux_congr hb fun i ↦ by simp [z,i.2]
  · unfold z
    split
    · exact va ⟨i,‹_›⟩
    · exact vb ⟨i,‹_›⟩

/-- Supply the computed index and register units to an arithmetic program. -/
private theorem dilation_aux_compute (u : Act E (fun _ ↦ Seed.seed true)) (h : Act E x)
    (body : ∀ D : Env Ω, (∀ i, D.oracle i = silent) → SP D x → ISP D y) : Act E y := by
  obtain ⟨_,hx⟩ := h
  let D : Env Ω := ⟨fun _ ↦ silent,E.N,x,E.pre,hx.out.1,hx.out.2⟩
  obtain ⟨_,run⟩ := Seed.Integral.simulated (body D (fun _ ↦ rfl) (Run.arg _))
  obtain ⟨_,hu⟩ := u
  exact ⟨_,(hu.pair hx).comp run⟩

private theorem dilation_aux_map (u : Act E (fun _ ↦ Seed.seed true)) (h : Act E x)
    (body : ∀ D : Env Ω, SP D x → SP D y) : Act E y :=
  dilation_aux_compute u h fun D hs hx ↦ (body D hx).integer hs

end

/-! ## The relaxation on the tight rows -/

section
variable {p n k : ℕ} {X : Cone p n k} {D : Mat ℤ k n}

/-- A tight row exchange has determinant zero or the same magnitude as the basis.
Indeed, two distinct positive magnitudes at most three would make v integral. -/
private theorem dilation_aux_represents (h : X.Standing) : ∃ D, X.Represents D := by
  have hn : ¬ ∃ z, X.v.val = intVec ℚ z := by
    rintro ⟨z,hz⟩
    apply h.2.2.2.2.2.2.2.2.1
    refine ⟨X.t • z,?_⟩
    rw [hz]
    ext i
    simp [intVec]
  have hd (i : Fin k) (j : Fin n) :
      X.B.det ∣ (X.A.submatrix (Function.update X.I j (X.r i)) id).det := by
    let J := Function.update X.I j (X.r i)
    let a := (X.A.submatrix J id).det
    have hj (l) : J l ∈ Set.range X.r := by
      by_cases he : l = j
      · simp [J,he]
      rw [show J l = X.I l from Function.update_of_ne he _ _]
      exact h.2.2.2.2.2.2.2.1 l
    have hv : overQ (X.A.submatrix J id) *ᵥ X.v.val = intVec ℚ (X.b ∘ J) :=
      funext fun l ↦ (h.2.2.2.2.2.2.1 _).mp (hj l)
    obtain ⟨z,hz⟩ := Cone.integral_multiple hv
    obtain ⟨y,hy⟩ := Cone.integral_multiple h.basisValue
    have ha : a.natAbs ≤ 3 := h.minor J
    have hb := h.size
    change a.natAbs • X.v.val = _ at hz
    have eq : a = 0 ∨ a = X.B.det ∨ a = -X.B.det := by
      by_contra! ne
      apply hn
      rcases (show a.natAbs = 1 ∨ a.natAbs = X.B.det.natAbs + 1 ∨
          X.B.det.natAbs = a.natAbs + 1 by omega) with e | e | e
      · exact ⟨z,by rwa [e,one_smul] at hz⟩
      · refine ⟨z-y,?_⟩
        have hs : intVec ℚ (z-y) = intVec ℚ z - intVec ℚ y := by ext; simp [intVec]
        rw [hs,← hz,← hy,e,add_smul,one_smul,add_sub_cancel_left]
      · refine ⟨y-z,?_⟩
        have hs : intVec ℚ (y-z) = intVec ℚ y - intVec ℚ z := by ext; simp [intVec]
        rw [hs,← hz,← hy,e,add_smul,one_smul,add_sub_cancel_left]
    change _ ∣ a
    rcases eq with e | e | e <;> rw [e] <;> simp
  choose q hq using hd
  refine ⟨Matrix.of q,?_⟩
  ext i j
  let x := (overQ X.B)⁻¹ *ᵥ Pi.single j (1 : ℚ)
  have hx : overQ X.B *ᵥ x = Pi.single j (1 : ℚ) := by
    unfold x
    rw [mulVec_mulVec,mul_nonsing_inv _ h.unit,one_mulVec]
  have hf := row_formula X.A X.I x (X.r i)
  change (X.B.det : ℚ) * _ = ∑ l, _ * (overQ X.B *ᵥ x) l at hf
  rw [hx] at hf
  simp only [Pi.single_apply,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true,hq,Int.cast_mul] at hf
  have he := mul_left_cancel₀ (show (X.B.det : ℚ) ≠ 0 by exact_mod_cast h.2.2.1) hf
  unfold x at he
  rw [mulVec_mulVec,mulVec_single_one] at he
  exact he.symm

/-- A point minimizing the working cost, or a certificate of infeasibility. -/
private def dilation_aux_work (A : Mat ℤ p n) (b : Vec ℤ p) (t : ℤ) (c : Vec ℚ n)
    (out : Value) :=
  (out = noResult ∧ ¬ ∃ y, A *ᵥ y ≤ t • b) ∨
  ∃ x, out = withResult (.integerVector x) ∧ A *ᵥ x ≤ t • b ∧
    ∀ y, A *ᵥ y ≤ t • b → evaluate c x ≤ evaluate c y

private def dilation_aux_result (A : Mat ℤ p n) (b : Vec ℤ p) (t : ℤ) (c : Vec ℚ n)
    (out : Value) :=
  ∃ a, out = Value.ipAnswer a ∧
    Outcome (fun y ↦ A *ᵥ y ≤ t • b) (fun d ↦ A *ᵥ d ≤ 0) (evaluate c) a

/-- Each feasible y gives an admissible slack z in (14.1), with y = tv − B⁻¹z. -/
private theorem dilation_aux_equation (h : X.Standing) (hd : X.Represents D)
    {x : Vec ℤ n} (hx : X.A *ᵥ x ≤ X.t • X.b) :
    ∃ z, X.Allowed D z ∧ intVec ℚ x = X.t • X.v.val - (overQ X.B)⁻¹ *ᵥ intVec ℚ z := by
  let z := X.t • (X.b ∘ X.I) - X.B *ᵥ x
  have hz : X.t • (X.b ∘ X.I) - z = X.B *ᵥ x := sub_sub_cancel _ _
  have he : intVec ℚ x = X.t • X.v.val - (overQ X.B)⁻¹ *ᵥ intVec ℚ z := by
    apply Matrix.mulVec_injective_of_det_ne_zero h.unit.ne_zero
    rw [product,← hz,mulVec_sub,mulVec_smul,h.basisValue,mulVec_mulVec,
      mul_nonsing_inv _ h.unit,one_mulVec]
    ext i
    simp [intVec]
  refine ⟨z,⟨fun i ↦ ?_,x,hz⟩,he⟩
  have ht : (overQ X.A *ᵥ X.v.val) (X.r i) = X.b (X.r i) :=
    (h.2.2.2.2.2.2.1 _).mp (Set.mem_range_self _)
  have hm : intVec ℚ (X.A *ᵥ x) = X.t • (overQ X.A *ᵥ X.v.val) -
      overQ X.A *ᵥ ((overQ X.B)⁻¹ *ᵥ intVec ℚ z) := by
    rw [← product,he,mulVec_sub,mulVec_smul]
  have hi := congrFun hm (X.r i)
  simp only [intVec,Pi.sub_apply,Pi.smul_apply,ht,h.tightValue hd] at hi
  rw [zsmul_eq_mul] at hi
  have le : ((X.A *ᵥ x) (X.r i) : ℚ) ≤ (X.t : ℚ) * X.b (X.r i) := by
    exact_mod_cast (show (X.A *ᵥ x) (X.r i) ≤ X.t * X.b (X.r i) from hx _)
  exact_mod_cast (show (0 : ℚ) ≤ (D *ᵥ z) i by linarith)

/-- Subtracting the same cost at tv preserves the ordering of decoded points. -/
private theorem dilation_aux_optimum (h : X.Standing) (hd : X.Represents D)
    {z : Vec ℤ n} (hz : X.ShortOptimum D z) :
    ∃ x, intVec ℚ x = X.t • X.v.val - (overQ X.B)⁻¹ *ᵥ intVec ℚ z ∧
      dilation_aux_work X.A X.b X.t X.c.val (withResult (.integerVector x)) := by
  obtain ⟨x,he,hx⟩ := feasibilityAfterDecoding _ _ _ X D z h hd hz
  refine ⟨x,he,.inr ⟨x,rfl,hx,fun y hy ↦ ?_⟩⟩
  obtain ⟨w,hw,he'⟩ := dilation_aux_equation h hd hy
  have ho := hz.2.1 w hw
  unfold Cone.cost at ho
  rw [evaluate_eq_dot,evaluate_eq_dot]
  change X.c.val ⬝ᵥ intVec ℚ x ≤ X.c.val ⬝ᵥ intVec ℚ y
  rw [he,he',dotProduct_sub,dotProduct_sub]
  linarith

private def dilation_aux_tight (A : Mat ℤ p n) (b : Vec ℤ p) (v : Fractions n) :=
  Finset.univ.filter fun i ↦ (overQ A *ᵥ v.val) i = b i

private def dilation_aux_rows (A : Mat ℤ p n) (b : Vec ℤ p) (v : Fractions n) :
    Fin (dilation_aux_tight A b v).card → Fin p :=
  (dilation_aux_tight A b v).orderEmbOfFin rfl

private theorem dilation_aux_range (A : Mat ℤ p n) (b : Vec ℤ p) (v : Fractions n) (i) :
    i ∈ Set.range (dilation_aux_rows A b v) ↔ (overQ A *ᵥ v.val) i = b i := by
  rw [dilation_aux_rows,Finset.range_orderEmbOfFin]
  simp [dilation_aux_tight]

private theorem dilation_aux_rank {A : Mat ℤ p n} {b : Vec ℤ p} {v : Fractions n}
    (hv : Vertex A (intVec ℚ b) v.val) :
    ((overQ A).submatrix (dilation_aux_rows A b v) id).rank = n := by
  let M := (overQ A).submatrix (dilation_aux_rows A b v) id
  have hk : LinearMap.ker M.mulVecLin = ⊥ := by
    refine eq_bot_iff.mpr fun d hd ↦ hv.2 d fun i hi ↦ ?_
    obtain ⟨j,rfl⟩ := (dilation_aux_range A b v i).mpr hi
    exact congrFun (show M *ᵥ d = 0 from hd) j
  have he := M.mulVecLin.finrank_range_add_finrank_ker
  rw [hk,finrank_bot,add_zero,Module.finrank_pi,Fintype.card_fin] at he
  exact he

private def dilation_aux_basis {A : Mat ℤ p n} {b : Vec ℤ p} {v : Fractions n}
    (hv : Vertex A (intVec ℚ b) v.val) :=
  dilation_aux_rows A b v ∘ Greedy.order _ ∅ (dilation_aux_rank hv)

private theorem dilation_aux_setup {A : Mat ℤ p n} {b : Vec ℤ p} {v c : Fractions n} {t : ℤ}
    (ha : RankMinors A 3) (ht : 2 ≤ t) (hv : Vertex A (intVec ℚ b) v.val)
    (ho : ∀ y, overQ A *ᵥ y ≤ intVec ℚ b → c.val ⬝ᵥ v.val ≤ c.val ⬝ᵥ y)
    (hn : ¬ ∃ z, t • v.val = intVec ℚ z) :
    ∃ h, (Cone.mk A b c v t (dilation_aux_rows A b v) (dilation_aux_basis hv) h).Standing := by
  let I := dilation_aux_basis hv
  let B := A.submatrix I id
  have hi : LinearIndependent ℚ (overQ B).row :=
    (Greedy.order_spec _ ∅ (dilation_aux_rank hv)).2
  have hb : B.det ≠ 0 := by
    have he := ((Matrix.isUnit_iff_isUnit_det _).mp
      (Matrix.linearIndependent_row_iff_isUnit.mp hi)).ne_zero
    rwa [det_cast,ne_eq,Int.cast_eq_zero] at he
  have hm (j) : I j ∈ Set.range (dilation_aux_rows A b v) := ⟨_,rfl⟩
  have he : overQ B *ᵥ v.val = intVec ℚ (b ∘ I) :=
    funext fun i ↦ (dilation_aux_range A b v (I i)).mp (hm i)
  let S := {d : ℕ | 0 < d ∧ ∃ z, d • v.val = intVec ℚ z}
  have hs : S.Nonempty := ⟨_,Int.natAbs_pos.mpr hb,Cone.integral_multiple he⟩
  exact ⟨sInf S,ha,ht,hb,hv,ho,((dilation_aux_tight A b v).orderEmbOfFin rfl).injective,
    dilation_aux_range A b v,hm,hn,Nat.sInf_mem hs,fun _ hh ↦ Nat.sInf_le hh⟩

end

section
variable {Ω : Type*} {E : Env Ω} {p n k : Ω → ℕ}
  {A : ∀ i, Mat ℤ (p i) (n i)} {b : ∀ i, Vec ℤ (p i)} {t : Ω → ℤ}
  {c v : ∀ i, Fractions (n i)} {X : ∀ i, Cone (p i) (n i) (k i)}

/-- Inspect the success bit before accessing a witness of variable shape. -/
private theorem dilation_aux_cases {Y : Ω → Type*} {z : Ω → Value}
    {P : Ω → Value → Prop} {H : Ω → Prop} {G : ∀ i, Y i → Prop}
    (enc : ∀ i, Y i → Value) (h : Act E z)
    (ok : ∀ i, (z i = noResult ∧ H i) ∨ ∃ a, z i = withResult (enc i a) ∧ G i a)
    (fail : ∀ i, H i → P i noResult)
    (success : let C := fun i ↦ z i ≠ noResult
               ∀ a : ∀ i : {i // C i}, Y i.val,
               Act (E.on C) (fun i ↦ enc i.val (a i)) →
               (∀ i, G i.val (a i)) → dilation_aux_build (E.on C) (fun i ↦ P i.val)) :
    dilation_aux_build E P := by
  let C := fun i ↦ z i ≠ noResult
  have shape (i) : ∃ y, z i = .pair (.bit (decide (C i))) y := by
    rcases ok i with ⟨he,_⟩ | ⟨a,he,_⟩
    · exact ⟨.bit false,by simp [C,he,noResult]⟩
    exact ⟨enc i a,by simp [C,he,noResult,withResult]⟩
  choose y hy using shape
  refine dilation_aux_branch (dilation_aux_congr h hy).fst ?_ ?_
  · have yes (i : {i // C i}) := (ok i.val).resolve_left fun h ↦ i.2 h.1
    choose a he ha using yes
    exact success a (dilation_aux_congr (dilation_aux_on h C) he).snd ha
  · refine ⟨_,dilation_aux_on h _,fun i ↦ ?_⟩
    have he : z i.val = noResult := not_not.mp i.2
    rw [he]
    apply fail
    rcases ok i.val with r | ⟨a,e,_⟩
    · exact r.2
    cases he.symm.trans e

private theorem dilation_aux_indices {R : ∀ i, Fin (k i) → Fin (p i)}
    {J : ∀ i, Fin (n i) → Fin (k i)}
    (hr : SP E (fun i ↦ .indices fun l ↦ (R i l).val))
    (hj : SP E (fun i ↦ .indices fun l ↦ (J i l).val)) :
    SP E (fun i ↦ .indices fun l ↦ (R i (J i l)).val) := by
  refine hj.len.vec fun _ l hi ↦ ?_
  exact (hr.pull l).indexAt (s := fun j : Steps n ↦ J j.1 j.2) ((hj.pull l).indexAt hi)

/-- List the tight rows, select an independent basis among them, and translate its
indices back to the original row numbering. The least denominator d is implicit. -/
private theorem dilation_aux_coneInput (u : Act E (fun _ ↦ Seed.seed true))
    (ha : Act E (fun i ↦ .integerMatrix (A i))) (hb : Act E (fun i ↦ .integerVector (b i)))
    (hc : Act E (fun i ↦ .fractions (c i))) (ht : Act E (fun i ↦ .rat (t i)))
    (hv : Act E (fun i ↦ .fractions (v i)))
    (vert : ∀ i, Vertex (A i) (intVec ℚ (b i)) (v i).val) (d : Ω → ℕ) :
    Act E (fun i ↦ (Cone.mk (A i) (b i) (c i) (v i) (t i) (dilation_aux_rows (A i) (b i) (v i))
      (dilation_aux_basis (vert i)) (d i)).input) := by
  refine dilation_aux_map u (ha.pair (hb.pair (hc.pair (ht.pair hv)))) fun F h ↦ ?_
  have ma : SP F (fun i ↦ .mat (overQ (A i))) := h.fst
  have values := ma.mulVec h.snd.snd.snd.snd.fractionValues
  have mask : SP F (fun i ↦ .mask (dilation_aux_tight (A i) (b i) (v i))) := by
    refine ma.len.vec fun _ l hi ↦ ?_
    exact (((values.pull l).entry hi).eqQ ((h.snd.fst.pull l).entry hi)).iff
      fun _ ↦ by simp [dilation_aux_tight]
  have rows := mask.orderedIndices (r := fun i ↦ (dilation_aux_tight (A i) (b i) (v i)).card)
    fun _ ↦ rfl
  have M := ma.pickRows (R := fun i ↦ dilation_aux_rows (A i) (b i) (v i)) rows
  have order := M.greedyOrder (r := n) M.len.empty (fun i ↦ dilation_aux_rank (vert i))
  have basis : SP F (fun i ↦ .indices fun j ↦ (dilation_aux_basis (vert i) j).val) := by
    exact dilation_aux_indices (R := fun i ↦ dilation_aux_rows (A i) (b i) (v i))
      (J := fun i ↦ Greedy.order _ ∅ (dilation_aux_rank (vert i))) rows order
  exact h.snd.snd.snd.fst.both (h.fst.both (h.snd.fst.both (h.snd.snd.fst.both
    (h.snd.snd.snd.snd.both (rows.both basis)))))

private theorem dilation_aux_restore {z x : ∀ i, Vec ℤ (n i)}
    (u : Act E (fun _ ↦ Seed.seed true))
    (h : Act E (fun i ↦ (X i).input)) (hz : Act E (fun i ↦ .integerVector (z i)))
    (hs : ∀ i, (X i).Standing)
    (he : ∀ i, intVec ℚ (x i) = (X i).t • (X i).v.val - (overQ (X i).B)⁻¹ *ᵥ intVec ℚ (z i)) :
    Act E (fun i ↦ .integerVector (x i)) := by
  refine dilation_aux_map u (h.pair hz) fun F a ↦ ?_
  have M : SP F (fun i ↦ .mat (overQ (X i).A)) := a.fst.snd.fst
  have B := M.pickRows (R := fun i ↦ (X i).I) a.fst.snd.snd.snd.snd.snd.snd
  have inv := B.invertQ (fun i ↦ (hs i).unit.ne_zero)
  have disp := inv.mulVec (x := fun i ↦ intVec ℚ (z i)) a.snd
  have vertex := a.fst.snd.snd.snd.snd.fst.fractionValues
  change SP F (fun i ↦ .rats (intVec ℚ (x i)))
  simp_rw [he]
  refine vertex.len.vector fun _ l hj ↦ ?_
  have prod := (a.fst.fst.pull l).mulQ ((vertex.pull l).entry hj)
  exact (prod.subQ ((disp.pull l).entry hj)).congr fun _ ↦ by
    rw [Pi.sub_apply,Pi.smul_apply,zsmul_eq_mul]; rfl

private theorem dilation_aux_cone (u : Act E (fun _ ↦ Seed.seed true))
    (h : Act E (fun i ↦ (X i).input)) (hs : ∀ i, (X i).Standing) :
    dilation_aux_build E fun i ↦ dilation_aux_work (X i).A (X i).b (X i).t (X i).c.val := by
  choose D hd using fun i ↦ dilation_aux_represents (hs i)
  have size := (dilation_aux_index h.snd.fst.len).add
    (dilation_aux_index h.snd.snd.snd.fst.fst.len)
  obtain ⟨q,d,e,solve⟩ := numberOfCircuits
  obtain ⟨z,hz,ok⟩ := dilation_aux_call h size fun i ↦ solve _ _ _ (X i) (D i) (hs i) (hd i)
  refine dilation_aux_cases (fun i (a : Vec ℤ (n i)) ↦ .integerVector a) hz ok ?_ ?_
  · intro i hi
    refine .inl ⟨rfl,?_⟩
    rintro ⟨y,hy⟩
    obtain ⟨w,hw,_⟩ := dilation_aux_equation (hs i) (hd i) hy
    exact hi ⟨w,hw⟩
  intro C a ha va
  choose x he hx using fun i ↦ dilation_aux_optimum (hs i.val) (hd i.val) (va i)
  have ux := dilation_aux_on u C
  have out := dilation_aux_restore (X := fun i ↦ X i.val) ux (dilation_aux_on h C) ha
    (fun i ↦ hs i.val) he
  exact ⟨_,(ha.len.bool true).pair out,hx⟩

end

/-! ## Testing the dilated vertex and solving for the working cost -/

section
variable {p n : ℕ} {A : Mat ℤ p n} {b : Vec ℤ p} {v : Fractions n} {t : ℤ}

private theorem dilation_aux_rescale (ht : 2 ≤ t) {x : Vec ℤ n} (hx : A *ᵥ x ≤ t • b) :
    overQ A *ᵥ ((t : ℚ)⁻¹ • intVec ℚ x) ≤ intVec ℚ b := by
  have hp : (0 : ℚ) < t := by exact_mod_cast (show 0 < t by omega)
  rw [mulVec_smul,product]
  intro i
  change (t : ℚ)⁻¹ * ((A *ᵥ x) i : ℚ) ≤ (b i : ℚ)
  rw [inv_mul_le_iff₀ hp]
  exact_mod_cast (show (A *ᵥ x) i ≤ t * b i from hx i)

private theorem dilation_aux_integral {c : Vec ℚ n} (ht : 2 ≤ t)
    (hv : Vertex A (intVec ℚ b) v.val)
    (ho : ∀ y, overQ A *ᵥ y ≤ intVec ℚ b → c ⬝ᵥ v.val ≤ c ⬝ᵥ y)
    {x : Vec ℤ n} (hx : t • v.val = intVec ℚ x) :
    dilation_aux_work A b t c (withResult (.integerVector x)) := by
  have hp : (0 : ℚ) < t := by exact_mod_cast (show 0 < t by omega)
  refine .inr ⟨x,rfl,?_,fun y hy ↦ ?_⟩
  · have hm : overQ A *ᵥ intVec ℚ x ≤ t • intVec ℚ b := by
      rw [← hx,mulVec_smul,← Int.cast_smul_eq_zsmul ℚ]
      exact smul_le_smul_of_nonneg_left hv.1 hp.le
    rw [product] at hm
    intro i
    have hi := hm i
    simp only [Pi.smul_apply,intVec] at hi
    rw [zsmul_eq_mul] at hi
    exact_mod_cast (show ((A *ᵥ x) i : ℚ) ≤ (t : ℚ) * b i from hi)
  · have h := ho _ (dilation_aux_rescale ht hy)
    rw [evaluate_eq_dot,evaluate_eq_dot]
    change c ⬝ᵥ intVec ℚ x ≤ c ⬝ᵥ intVec ℚ y
    rw [← hx,← Int.cast_smul_eq_zsmul ℚ,dotProduct_smul,smul_eq_mul,
      ← le_inv_mul_iff₀ hp]
    rwa [dotProduct_smul,smul_eq_mul] at h

private theorem dilation_aux_floor (t : ℤ) (v : Fractions n) :
    (∃ z, t • v.val = intVec ℚ z) ↔
      t • v.val = intVec ℚ (fun i ↦ (t • v.num) i / (v.den i : ℤ)) := by
  refine ⟨?_,fun h ↦ ⟨_,h⟩⟩
  rintro ⟨z,hz⟩
  rw [hz]
  apply congrArg (intVec ℚ)
  ext i
  have he := congrFun hz i
  simp only [Pi.smul_apply,Fractions.val,intVec] at he
  rw [zsmul_eq_mul,← mul_div_assoc] at he
  have eq : (t • v.num) i = z i * (v.den i : ℤ) := by
    change t * v.num i = _
    exact_mod_cast (div_eq_iff (show (v.den i : ℚ) ≠ 0 by exact_mod_cast (v.pos i).ne')).mp he
  rw [eq,Int.mul_ediv_cancel _ (by exact_mod_cast (v.pos i).ne')]

end

section
variable {Ω : Type*} {E : Env Ω} {p n : Ω → ℕ}
  {A : ∀ i, Mat ℤ (p i) (n i)} {b : ∀ i, Vec ℤ (p i)} {t : Ω → ℤ}
  {c v : ∀ i, Fractions (n i)}

private theorem dilation_aux_test (u : Act E (fun _ ↦ Seed.seed true))
    (ht : Act E (fun i ↦ .rat (t i))) (hv : Act E (fun i ↦ .fractions (v i))) :
    Act E (fun i ↦ .bit (decide (∃ z, t i • (v i).val = intVec ℚ z))) ∧
    Act E (fun i ↦ .rats (t i • (v i).val)) := by
  have val : Act E (fun i ↦ .rats (t i • (v i).val)) := by
    refine dilation_aux_map u (ht.pair hv) fun F h ↦ ?_
    have w := h.snd.fractionValues
    refine w.len.vector fun _ l hj ↦ ?_
    exact ((h.fst.pull l).mulQ ((w.pull l).entry hj)).congr fun _ ↦ by
      rw [Pi.smul_apply,zsmul_eq_mul]
  refine ⟨?_,val⟩
  refine dilation_aux_compute u (val.pair (ht.pair hv)) fun F hs h ↦ ?_
  have num := h.snd.fst.timesHeights (x := fun i ↦ (v i).num) h.snd.snd.fst
  have den : SP F (fun i ↦ .heights fun j ↦ ((v i).den j : ℤ)) :=
    h.snd.snd.snd.congr fun _ ↦ by simp [Value.heights]
  have div := num.divArrayPass den hs fun i j ↦ by exact_mod_cast (v i).pos j
  refine div.share hs fun _ l q ↦ ?_
  exact (((h.fst.pull l).vectorEq q.fst).iff fun i ↦ (dilation_aux_floor (t i) (v i)).symm).integer
    (l.silent hs)

private theorem dilation_aux_vertex (u : Act E (fun _ ↦ Seed.seed true))
    (ha : Act E (fun i ↦ .integerMatrix (A i))) (hb : Act E (fun i ↦ .integerVector (b i)))
    (hc : Act E (fun i ↦ .fractions (c i))) (ht : Act E (fun i ↦ .rat (t i)))
    (hv : Act E (fun i ↦ .fractions (v i)))
    (hm : ∀ i, RankMinors (A i) 3) (hp : ∀ i, 2 ≤ t i)
    (vert : ∀ i, Vertex (A i) (intVec ℚ (b i)) (v i).val)
    (opt : ∀ i y, overQ (A i) *ᵥ y ≤ intVec ℚ (b i) → (c i).val ⬝ᵥ (v i).val ≤ (c i).val ⬝ᵥ y) :
    dilation_aux_build E fun i ↦ dilation_aux_work (A i) (b i) (t i) (c i).val := by
  obtain ⟨test,val⟩ := dilation_aux_test u ht hv
  let C := fun i ↦ ∃ z, t i • (v i).val = intVec ℚ z
  refine dilation_aux_branch (C := C) test ?_ ?_
  · choose x hx using fun i : {i // C i} ↦ i.2
    have out : Act (E.on C) (fun i ↦ .integerVector (x i)) :=
      dilation_aux_congr (dilation_aux_on val C) fun i ↦ congrArg Value.rats (hx i)
    exact ⟨_,(out.len.bool true).pair out,
      fun i ↦ dilation_aux_integral (hp i.val) (vert i.val) (opt i.val) (hx i)⟩
  let H := fun i ↦ ¬ C i
  choose d hd using fun i : {i // H i} ↦
    dilation_aux_setup (hm i.val) (hp i.val) (vert i.val) (opt i.val) i.2
  have input := dilation_aux_coneInput (dilation_aux_on u H) (dilation_aux_on ha H)
    (dilation_aux_on hb H) (dilation_aux_on hc H) (dilation_aux_on ht H)
    (dilation_aux_on hv H) (fun i ↦ vert i.val) d
  exact dilation_aux_cone (dilation_aux_on u H) input hd

end

/-! ## LP status and recession directions -/

private def dilation_aux_unit (n : ℕ) : Labelling.{0} n :=
  ⟨1,Unit,inferInstance,
    ⟨fun _ ↦ (),fun _ ↦ 0,fun _ ↦ Subsingleton.elim _ _,fun _ ↦ Subsingleton.elim _ _⟩,
    Dilation.zeroLabel n,()⟩

section
variable {p n : ℕ} {A : Mat ℤ p n} {b : Vec ℤ p} {v : Fractions n}
  {c : Vec ℚ n} {t : ℤ}

private theorem dilation_aux_real {y : Vec ℚ n} (h : overQ A *ᵥ y ≤ intVec ℚ b) :
    region A b (LP.toReal y) := by
  have hf := LP.real_feasible (A := A) h
  rw [LP.cast_int] at hf
  exact hf

private theorem dilation_aux_min
    (h : ∀ y, region A b y → LP.toReal c ⬝ᵥ LP.toReal v.val ≤ LP.toReal c ⬝ᵥ y) :
    ∀ y, overQ A *ᵥ y ≤ intVec ℚ b → c ⬝ᵥ v.val ≤ c ⬝ᵥ y := by
  intro y hy
  have hr := h _ (dilation_aux_real hy)
  rwa [LP.cast_dot,LP.cast_dot,Rat.cast_le] at hr

/-- An integral improving ray returned on P also improves on tP. -/
private theorem dilation_aux_ray {x : Vec ℝ n} {d : Vec ℤ n}
    (hx : region A b x)
    (h : LinearReply.Improving (region A b) (LP.toReal c) (intVec ℝ d)) :
    A *ᵥ d ≤ 0 ∧ evaluate c d < 0 := by
  constructor
  · intro i
    let m := (intVec ℝ b) i - (Circuits.realMat A *ᵥ x) i
    have hm : 0 ≤ m := sub_nonneg.mpr (hx i)
    have hi := h.2 x hx (m+1) (by linarith)
    unfold region at hi
    have he : Circuits.realMat A *ᵥ intVec ℝ d = intVec ℝ (A *ᵥ d) :=
      funext fun j ↦ ((Int.castRingHom ℝ).map_mulVec A d j).symm
    rw [mulVec_add,mulVec_smul,he] at hi
    specialize hi i
    change (Circuits.realMat A *ᵥ x) i + (m+1) * ((A *ᵥ d) i : ℝ) ≤ (intVec ℝ b) i at hi
    change (A *ᵥ d) i ≤ 0
    by_contra! hn
    have hd : (1 : ℝ) ≤ (A *ᵥ d) i := by exact_mod_cast (show 1 ≤ (A *ᵥ d) i by omega)
    have hh := mul_le_mul_of_nonneg_left hd (show 0 ≤ m+1 by linarith)
    unfold m at *
    linarith
  · have hi : LP.toReal c ⬝ᵥ LP.toReal (intVec ℚ d) < 0 := by
      rw [LP.cast_int]
      exact h.1
    rw [LP.cast_dot,← Rat.cast_zero,Rat.cast_lt] at hi
    rw [evaluate_eq_dot]
    exact hi

private def dilation_aux_tag : LinearReply n → ℕ
  | .infeasible => 0
  | .optimal _ => 1
  | .unbounded .. => 2

end

section
variable {Ω : Type*} {E : Env Ω} {p n : Ω → ℕ}
  {A : ∀ i, Mat ℤ (p i) (n i)} {b : ∀ i, Vec ℤ (p i)} {t : Ω → ℤ}
  {c v : ∀ i, Fractions (n i)} {a : ∀ i, LinearReply (n i)}

private theorem dilation_aux_labels (u : Act E (fun _ ↦ Seed.seed true))
    (hn : Act E (fun i ↦ .idx (n i))) :
    Act E (fun i ↦ (dilation_aux_unit (n i)).input) := by
  refine dilation_aux_map u hn fun F h ↦ ?_
  have grid : SP F (fun _ ↦ .vec 1 fun _ ↦ .vec 1 fun _ ↦ .idx 0) :=
    (Run.one F).vec fun G _ _ ↦ (Run.one G).vec fun D _ _ ↦ Run.zero D
  have lab : SP F (fun i ↦ .vec (n i) fun _ ↦ .idx 0) := h.vec fun D _ _ ↦ Run.zero D
  exact grid.both (lab.both (Run.zero F))

private theorem dilation_aux_status (h : Act E (fun i ↦ (a i).encode)) :
    Act E (fun i ↦ .idx (dilation_aux_tag (a i))) := by
  have shape {m : ℕ} (r : LinearReply m) :
      ∃ y, r.encode = Value.pair (.idx (dilation_aux_tag r)) y := by
    cases r <;> exact ⟨_,rfl⟩
  choose y e using fun i ↦ shape (a i)
  exact (dilation_aux_congr h e).fst

private theorem dilation_aux_ready (u : Act E (fun _ ↦ Seed.seed true))
    (ha : Act E (fun i ↦ .integerMatrix (A i))) (hb : Act E (fun i ↦ .integerVector (b i)))
    (hc : Act E (fun i ↦ .fractions (c i))) (ht : Act E (fun i ↦ .rat (t i)))
    (hv : Act E (fun i ↦ .fractions (v i))) (reply : Act E (fun i ↦ (a i).encode))
    (hm : ∀ i, RankMinors (A i) 3) (hp : ∀ i, 2 ≤ t i)
    (ok : ∀ i, (a i).Correct (region (A i) (b i)) (c i).val (Dilation.zeroLabel (n i)))
    (hne : ∀ i, dilation_aux_tag (a i) ≠ 0)
    (vert : ∀ i, Vertex (A i) (intVec ℚ (b i)) (v i).val)
    (opt : ∀ i y, overQ (A i) *ᵥ y ≤ intVec ℚ (b i) →
      (a i).workingCost (c i).val ⬝ᵥ (v i).val ≤ (a i).workingCost (c i).val ⬝ᵥ y) :
    dilation_aux_build E fun i ↦ dilation_aux_result (A i) (b i) (t i) (c i).val := by
  let C := fun i ↦ dilation_aux_tag (a i) = 1
  have test : Act E (fun i ↦ .bit (decide (C i))) :=
    dilation_aux_map u (dilation_aux_status reply) fun F h ↦ h.eq (Run.one F)
  refine dilation_aux_branch test ?_ ?_
  · have keep (i : {i // C i}) : (a i.val).workingCost (c i.val).val = (c i.val).val := by
      have e : dilation_aux_tag (a i.val) = 1 := i.2
      revert e
      cases a i.val <;> simp [dilation_aux_tag,LinearReply.workingCost]
    obtain ⟨z,hz,h⟩ := dilation_aux_vertex (dilation_aux_on u C) (dilation_aux_on ha C)
      (dilation_aux_on hb C) (dilation_aux_on hc C) (dilation_aux_on ht C) (dilation_aux_on hv C)
      (fun i ↦ hm i.val) (fun i ↦ hp i.val) (fun i ↦ vert i.val)
      (fun i ↦ by rw [← keep i]; exact opt i.val)
    refine dilation_aux_cases (fun i (x : Vec ℤ (n i.val)) ↦ .integerVector x) hz h
      (fun _ hi ↦ ⟨.infeasible,rfl,fun x hx ↦ hi ⟨x,hx⟩⟩) ?_
    intro _ x hx hx'
    exact ⟨_,(hx.len.bool true).pair ((hx.len.bool false).pair hx),
      fun i ↦ ⟨.optimal (x i),rfl,hx' i⟩⟩
  let H := fun i ↦ ¬ C i
  have unb (i : {i // H i}) : ∃ x r d, a i.val = .unbounded x r d := by
    have e₀ := hne i.val
    have e₁ : dilation_aux_tag (a i.val) ≠ 1 := i.2
    revert e₀ e₁
    cases a i.val with
    | infeasible => exact fun e _ ↦ (e rfl).elim
    | optimal _ => exact fun _ e ↦ (e rfl).elim
    | unbounded x r d => exact fun _ _ ↦ ⟨x,r,d,rfl⟩
  choose x r d eq using unb
  have ray (i) : A i.val *ᵥ d i ≤ 0 ∧ evaluate (c i.val).val (d i) < 0 := by
    have hh := ok i.val
    rw [eq i] at hh
    exact dilation_aux_ray hh.1 hh.2.2.2.1
  have hd : Act (E.on H) (fun i ↦ .integerVector (d i)) := by
    have rep : Act (E.on H) (fun i ↦ (LinearReply.unbounded (x i) (r i) (d i)).encode) :=
      dilation_aux_congr (dilation_aux_on reply H) fun i ↦ by rw [eq i]
    exact rep.snd.snd.snd
  have zero : Act E (fun i ↦ .fractions (whole (0 : Vec ℤ (n i)))) := by
    refine dilation_aux_map u hc.fst.len fun F len ↦ ?_
    refine len.zeroHeights.both (len.vector fun G _ _ ↦ ?_)
    exact (Run.oneQ G).congr fun _ ↦ by simp [whole]
  obtain ⟨z,hz,h⟩ := dilation_aux_vertex (dilation_aux_on u H) (dilation_aux_on ha H)
    (dilation_aux_on hb H) (dilation_aux_on zero H) (dilation_aux_on ht H) (dilation_aux_on hv H)
    (fun i ↦ hm i.val) (fun i ↦ hp i.val) (fun i ↦ vert i.val)
    (fun i y _ ↦ by simp [intVec,dotProduct])
  refine dilation_aux_cases (fun i (y : Vec ℤ (n i.val)) ↦ .integerVector y) hz h
    (fun _ hi ↦ ⟨.infeasible,rfl,fun y hy ↦ hi ⟨y,hy⟩⟩) ?_
  intro K y hy hy'
  have flag := hy.len.bool true
  exact ⟨_,flag.pair (flag.pair (hy.pair (dilation_aux_on hd K))),
    fun i ↦ ⟨.unbounded (y i) (d i.val),rfl,(hy' i).1,ray i.val⟩⟩

end

section
variable {Ω : Type*} {E : Env Ω} {p n : Ω → ℕ}
  {A : ∀ i, Mat ℤ (p i) (n i)} {b : ∀ i, Vec ℤ (p i)} {t : Ω → ℤ}
  {c : ∀ i, Fractions (n i)}

/-- Run Lemma 11.2 with the undilated right side. Only the LP status, the
integral ray on the unbounded branch, and the working vertex are needed. -/
private theorem dilation_aux_full (u : Act E (fun _ ↦ Seed.seed true))
    (ha : Act E (fun i ↦ .integerMatrix (A i))) (hb : Act E (fun i ↦ .integerVector (b i)))
    (hc : Act E (fun i ↦ .fractions (c i))) (ht : Act E (fun i ↦ .rat (t i)))
    (hm : ∀ i, RankMinors (A i) 3) (hp : ∀ i, 2 ≤ t i) (hr : ∀ i, (overQ (A i)).rank = n i) :
    dilation_aux_build E fun i ↦ dilation_aux_result (A i) (b i) (t i) (c i).val := by
  let I := fun i ↦ StrictIP.Data.mk (p i) (n i) (dilation_aux_unit (n i)) (A i) (b i) (c i)
  have input : Act E (fun i ↦ (I i).input) :=
    (dilation_aux_labels u hc.fst.len).pair (ha.pair (hb.pair hc))
  have size : Time E.N (fun i ↦ (I i).size) :=
    ((dilation_aux_index ha.len).add (dilation_aux_index hc.fst.len)).add (.const 1)
  obtain ⟨q,run⟩ := proximityInColumnSpace 3 (by decide)
  obtain ⟨d,e,solve⟩ := run Unit
  obtain ⟨out,hout,ok⟩ := dilation_aux_call input size fun i ↦
    solve (I i) (.refl Unit) (hr i) (hm i)
  choose a va post using ok
  have splitReply (i) : ∃ y, out i = .pair (a i).encode y := by
    rcases post i with ⟨e,_⟩ | ⟨_,e,_⟩ <;> exact ⟨_,e⟩
  choose y he using splitReply
  have reply := (dilation_aux_congr hout he).fst
  let C := fun i ↦ dilation_aux_tag (a i) = 0
  refine dilation_aux_branch (C := C) (dilation_aux_status reply).empty ?_ ?_
  · have no := dilation_aux_on (ha.len.bool false) C
    refine ⟨_,no.pair no,fun i ↦ ⟨.infeasible,rfl,fun x hx ↦ ?_⟩⟩
    have eq : a i.val = .infeasible := by
      have e : dilation_aux_tag (a i.val) = 0 := i.2
      revert e
      cases a i.val <;> simp [dilation_aux_tag]
    have hh := va i.val
    rw [eq] at hh
    exact hh _ (dilation_aux_real (dilation_aux_rescale (hp i.val) hx))
  let H := fun i ↦ ¬ C i
  have found (i : {i // H i}) := (post i.val).resolve_left fun h ↦
    i.2 (show dilation_aux_tag (a i.val) = 0 by rw [h.2]; rfl)
  choose v ev best using found
  have hv := (dilation_aux_congr (dilation_aux_on hout H) ev).snd
  refine dilation_aux_ready (a := fun i ↦ a i.val) (dilation_aux_on u H)
    (dilation_aux_on ha H) (dilation_aux_on hb H) (dilation_aux_on hc H) (dilation_aux_on ht H)
    hv (dilation_aux_on reply H) (fun i ↦ hm i.val) (fun i ↦ hp i.val) ?_
    (fun i ↦ i.2) (fun i ↦ (best i).1) (fun i ↦ dilation_aux_min (best i).2.1)
  intro i
  exact va i.val

end

/-! ## Reduction to full column rank and recovery of the original answer -/

section
variable {p n s : ℕ} {P : Mat ℤ n s} {Q : Mat ℤ s n} {H : Labelling.{0} s}

private theorem dilation_aux_quotient (hq : QuotientLabels (dilation_aux_unit n) H P Q) :
    Subsingleton H.G := by
  obtain ⟨π,hπ,_⟩ := hq
  constructor
  intro a b
  obtain ⟨x,rfl⟩ := hπ a
  obtain ⟨y,rfl⟩ := hπ b
  exact congrArg π (show x = y from @Subsingleton.elim Unit _ _ _)

private theorem dilation_aux_row (L : Labelling.{0} n) (triv : Subsingleton L.G)
    (A : Mat ℤ p n) (b : Vec ℤ p) (c : Fractions n) :
    RowAnswer L c A (fun _ ↦ none) (some ∘ b) =
      Outcome (fun x ↦ A *ᵥ x ≤ b) (fun d ↦ A *ᵥ d ≤ 0) (evaluate c.val) := by
  have hf : (fun x ↦ Within (fun _ ↦ none) (some ∘ b) (A *ᵥ x) ∧ evaluate L.γ x = L.r) =
      (fun x ↦ A *ᵥ x ≤ b) := by
    funext x
    simp [Within,Pi.le_def,triv.elim (evaluate L.γ x) L.r]
  have hd : (fun z ↦ Recedes (fun _ ↦ none) (some ∘ b) (A *ᵥ z) ∧ evaluate L.γ z = 0) =
      (fun z ↦ A *ᵥ z ≤ 0) := by
    funext z
    simp [Recedes,Pi.le_def,triv.elim (evaluate L.γ z) 0]
  rw [RowAnswer,hf,hd]

private theorem dilation_aux_correct (I : Dilation.Data) :
    I.problem.Correct = Outcome (fun x ↦ I.A *ᵥ x ≤ I.t • I.b)
      (fun d ↦ I.A *ᵥ d ≤ 0) (evaluate I.c.val) := by
  have hf : I.problem.Feasible = fun x ↦ I.A *ᵥ x ≤ I.t • I.b := by
    funext x
    simp [Dilation.Data.problem,Inequalities.plain,Inequalities.Feasible,Within]
  have hd : I.problem.Direction = fun d ↦ I.A *ᵥ d ≤ 0 := by
    funext d
    simp [Dilation.Data.problem,Inequalities.plain,Inequalities.Direction,Recedes]
  rw [Inequalities.Correct,hf,hd]
  rfl

end

section
variable {Ω : Type*} {E : Env Ω} {p n s : Ω → ℕ}
  {A : ∀ i, Mat ℤ (p i) (n i)} {b : ∀ i, Vec ℤ (p i)} {t : Ω → ℤ}
  {c : ∀ i, Fractions (n i)} {P : ∀ i, Mat ℤ (n i) (s i)} {Q : ∀ i, Mat ℤ (s i) (n i)}

private theorem dilation_aux_intervals (u : Act E (fun _ ↦ Seed.seed true))
    (ha : Act E (fun i ↦ .integerMatrix (A i))) (hb : Act E (fun i ↦ .integerVector (b i)))
    (hc : Act E (fun i ↦ .fractions (c i))) (ht : Act E (fun i ↦ .rat (t i))) :
    Act E (fun i ↦ rowInput (dilation_aux_unit (n i)) (c i) (A i) (fun _ ↦ none)
      (some ∘ (t i • b i))) := by
  have ends : Act E (fun i ↦ .pair (.ends (fun _ : Fin (p i) ↦ none))
      (.ends (some ∘ (t i • b i)))) := by
    refine dilation_aux_map u (ht.pair hb) fun F h ↦ ?_
    have bound := h.fst.timesHeights (x := b) h.snd
    refine Run.both (h.snd.len.vec fun D _ _ ↦ ?_) (h.snd.len.vec fun D l hj ↦ ?_)
    · exact ((Run.no D).both (Run.zeroQ D)).congr fun _ ↦ by simp [Value.endpoint]
    exact (Run.yes D).both ((bound.pull l).entry hj)
  exact (dilation_aux_labels u hc.fst.len).pair
    (ha.pair (ends.fst.pair (ends.snd.pair hc)))

/-- Use the two maps of Lemma H.1 with upper bounds tb. The reduced matrix
has the same number of rows, so the undilated b is still available for the LP. -/
private theorem dilation_aux_reduce (u : Act E (fun _ ↦ Seed.seed true))
    (ha : Act E (fun i ↦ .integerMatrix (A i))) (hb : Act E (fun i ↦ .integerVector (b i)))
    (hc : Act E (fun i ↦ .fractions (c i))) (ht : Act E (fun i ↦ .rat (t i)))
    (hf : Act E (fun i ↦ factorOutput (P i) (Q i)))
    (hp : ∀ i, 2 ≤ t i) (hr : ∀ i, (overQ (A i)).rank = s i)
    (hqp : ∀ i, Q i * P i = 1) (he : ∀ i, A i = A i * P i * Q i)
    (hm : ∀ i, RankMinors (A i * P i) 3) (hs : ∀ i, (overQ (A i * P i)).rank = s i) :
    dilation_aux_build E fun i ↦ dilation_aux_result (A i) (b i) (t i) (c i).val := by
  let L := fun i ↦ dilation_aux_unit (n i)
  let l := fun i (_ : Fin (p i)) ↦ (none : Option ℤ)
  let r := fun i ↦ some ∘ (t i • b i)
  let src := fun i ↦ factorInput (L i) (c i) (A i) (l i) (r i) (P i) (Q i)
  have input : Act E src := (dilation_aux_intervals u ha hb hc ht).pair hf.snd
  have size := (((dilation_aux_index ha.len).add (dilation_aux_index hc.fst.len)).add
    (dilation_aux_index hf.fst)).add (.const 1)
  obtain ⟨pre,post,program⟩ := removingLineality.2
  obtain ⟨d,e,run⟩ := program Unit
  obtain ⟨out,hout,ok⟩ := dilation_aux_call input size fun i ↦
    run _ _ _ (A i) (P i) (Q i) (L i) (c i) (l i) (r i) (.refl Unit) (hr i) (hqp i) (he i).symm
  unfold LinealityReduction at ok
  choose H w ray saved hq _ _ info using ok
  have reduced := dilation_aux_congr hout fun i ↦ (info i).1
  obtain ⟨reply,hreply,hvalid⟩ := dilation_aux_full (A := fun i ↦ A i * P i) (c := w)
    u reduced.snd.snd.fst hb reduced.snd.snd.snd.snd.snd ht hm hp hs
  choose a heq valid using hvalid
  have ans (i) : RowAnswer (H i) (w i) (A i * P i) (l i) (r i) (a i) := by
    rw [dilation_aux_row (H i) (dilation_aux_quotient (hq i))]
    exact valid i
  have data := input.pair (reduced.fst.pair (dilation_aux_congr hreply heq))
  obtain ⟨z,hz,hz'⟩ := dilation_aux_call data (dilation_aux_words data) fun i ↦
    (info i).2 (a i) (ans i)
  refine ⟨z,hz,fun i ↦ ?_⟩
  obtain ⟨result,eq,hres,_⟩ := hz' i
  refine ⟨result,eq,?_⟩
  rw [dilation_aux_row (L i) (inferInstanceAs (Subsingleton Unit))] at hres
  exact hres

private theorem dilation_aux_program (u : Act E (fun _ ↦ Seed.seed true))
    (ha : Act E (fun i ↦ .integerMatrix (A i))) (hb : Act E (fun i ↦ .integerVector (b i)))
    (hc : Act E (fun i ↦ .fractions (c i))) (ht : Act E (fun i ↦ .rat (t i)))
    (hm : ∀ i, RankMinors (A i) 3) (hp : ∀ i, 2 ≤ t i) :
    dilation_aux_build E fun i ↦ dilation_aux_result (A i) (b i) (t i) (c i).val := by
  have hn := hc.fst.len
  have size := (dilation_aux_index ha.len).add (dilation_aux_index hn)
  obtain ⟨q,d,e,run⟩ := removingLineality.1 3 (by decide)
  obtain ⟨out,hout,ok⟩ := dilation_aux_call (hn.pair ha) size fun i ↦ run _ _ (A i) (hm i)
  choose P Q info using ok
  have hf := dilation_aux_congr hout fun i ↦ (info i).1
  exact dilation_aux_reduce (P := P) (Q := Q) u ha hb hc ht hf hp (fun _ ↦ rfl)
    (fun i ↦ (info i).2.1) (fun i ↦ (info i).2.2.1) (fun i ↦ (info i).2.2.2.1)
    (fun i ↦ (info i).2.2.2.2.1)

end

/-! ## Initialization, including the empty matrix -/

section
variable {Ω : Type*} {E : Env Ω} {I : Ω → Dilation.Data}

/-- A positive array length supplies the index one. The rational one is t/t. -/
private theorem dilation_aux_start {m : Ω → ℕ} {f : ∀ i, Fin (m i) → Value}
    (h : Act E (fun i ↦ (I i).input)) (v : Act E (fun i ↦ .vec (m i) (f i)))
    (pos : ∀ i, 0 < m i) (hm : ∀ i, RankMinors (I i).A 3) (hp : ∀ i, 2 ≤ (I i).t) :
    dilation_aux_build E fun i ↦
      dilation_aux_result (I i).A (I i).b (I i).t (I i).c.val := by
  obtain ⟨_,pad⟩ := h.pair (v.pair h)
  have init := pad.comp (Seed.Integral.start pos pad.out)
  have one : Act E (fun _ ↦ .idx 1) := ⟨_,(init.comp init.out.first).comp init.out.first.out.first⟩
  have ht := h.snd.snd.snd
  have nz (i) : ((I i).t : ℚ) ≠ 0 := by
    exact_mod_cast (show (I i).t ≠ 0 by have := hp i; omega)
  have rat : Act E (fun _ ↦ .rat 1) :=
    (ht.pair ht).reg .divQ .divQ (fun i ↦ by simp [WithLiterals.Prim.eval,nz i])
      (fun i ↦ by simp [Prim.eval,nz i])
  exact dilation_aux_program (one.pair rat) h.fst h.snd.fst h.snd.snd.fst ht hm hp

private theorem dilation_aux_all (h : Act E (fun i ↦ (I i).input))
    (hm : ∀ i, RankMinors (I i).A 3) (hp : ∀ i, 2 ≤ (I i).t) :
    dilation_aux_build E fun i ↦
      dilation_aux_result (I i).A (I i).b (I i).t (I i).c.val := by
  refine dilation_aux_branch h.fst.len.empty ?_ ?_
  · let C := fun i ↦ (I i).p = 0
    have a := dilation_aux_on h C
    refine dilation_aux_branch a.snd.snd.fst.fst.len.empty ?_ ?_
    · let H := fun i : {i // C i} ↦ (I i.val).n = 0
      have x := (dilation_aux_on a H).snd.snd.fst.fst
      refine ⟨_,(x.len.bool true).pair ((x.len.bool false).pair x),fun i ↦
        ⟨.optimal (I i.val.val).c.num,rfl,?_,?_⟩⟩
      · intro j
        have hz : (I i.val.val).p = 0 := i.val.2
        have := j.isLt
        omega
      intro y _
      have eq : (I i.val.val).c.num = y := by
        ext j
        have hz : (I i.val.val).n = 0 := i.2
        have := j.isLt
        omega
      rw [eq]
    let H := fun i : {i // C i} ↦ (I i.val).n ≠ 0
    have g := dilation_aux_on a H
    exact dilation_aux_start (I := fun i ↦ I i.val.val) g g.snd.snd.fst.fst
      (fun i ↦ Nat.pos_of_ne_zero i.2) (fun i ↦ hm i.val.val) (fun i ↦ hp i.val.val)
  have g := dilation_aux_on h fun i ↦ (I i).p ≠ 0
  exact dilation_aux_start (I := fun i ↦ I i.val) g g.fst (fun i ↦ Nat.pos_of_ne_zero i.2)
    (fun i ↦ hm i.val) (fun i ↦ hp i.val)

private theorem dilation_aux_inputSize :
    Time Dilation.Data.size (fun I ↦ I.input.words) := by
  have hp : Time Dilation.Data.size Dilation.Data.p := Small.base.mono fun _ ↦ Nat.le_add_right ..
  have hn : Time Dilation.Data.size Dilation.Data.n := Small.base.mono fun _ ↦ Nat.le_add_left ..
  have row := (hn.add hn).add (.const 1)
  have mat := ((hp.mul row).add hp).add (.const 1)
  have rhs := (hp.add hp).add (.const 1)
  have cost := (row.add row).add (.const 1)
  simp only [Dilation.Data.input,Value.integerMatrix,Value.words,Value.integerVector,
    Value.rats_words,Value.fractions,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
  exact (mat.add ((rhs.add ((cost.add (.const 1)).add (.const 1))).add (.const 1))).add (.const 1)

end

/-- Theorem 1.8 (Integer programming over dilations).
Minimize a rational cost over integral x with Ax ≤ tb in deterministic strongly polynomial time
when rank-order minors have magnitude at most three and the input integer t is at least two. -/
theorem dilation :
  ∃ (p : ICode) (d e : ℕ), ∀ I : Dilation.Data, RankMinors I.A 3 → 2 ≤ I.t →
    Solves p d e I.size I.input I.problem.Correct := by
  let Ω := {I : Dilation.Data // RankMinors I.A 3 ∧ 2 ≤ I.t}
  let N := fun i : Ω ↦ i.val.size
  let src := fun i : Ω ↦ i.val.input
  have words : Time N (fun i ↦ (src i).words) :=
    dilation_aux_inputSize.pull (fun i : Ω ↦ i.val)
  let E := make N src words
  have arg : Act E src := Act.arg _ rfl
  obtain ⟨out,hout,ok⟩ := dilation_aux_all (I := fun i : Ω ↦ i.val) arg
    (fun i ↦ i.2.1) (fun i ↦ i.2.2)
  obtain ⟨q,d,e,run⟩ := Act.finish (N := N) (src := src) (h := words) hout ok
  refine ⟨q,d,e,fun I hm ht ↦ ?_⟩
  rw [dilation_aux_correct]
  exact run ⟨I,hm,ht⟩

end GroupConstrainedIP

end GroupOptimization
