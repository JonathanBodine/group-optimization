import GroupOptimization.DeltaModularIP.BoxProblemsAtBoundedRatio

/-!
# Theorem 1.1. Δ-modular integer programming

Section 4.3 passes to the row values after removing lineality by Lemma H.1.
Lemma 11.1 combines the integrality and label tests on an independent set of
rows. Theorem 1.2 then optimizes over the column space. Its point and direction
are decoded on the selected rows before the recovery step of Lemma H.1.

Lemma H.1 uses minimization, so the original objective is cleared
and negated on input and the reduced objective is negated for the box call.
The empty row basis has determinant one. In rank zero the only row value is
zero and the two feasibility tests reduce to the target and the upper bounds.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP

open GroupSFM.Machine GroupConstrainedIP.Certificates

/-- Drop the label fields to obtain the arbitrary-rank rational input with integral bounds. -/
def unlabelled (I : IPData) : TrimodularIP.Instance :=
  ⟨I.p, I.n, I.A, I.b, I.c⟩

/-- With at most one group element the label and the homogeneous label are automatic. -/
theorem trivialGroupCorrect (I : IPData) (h : I.L.m ≤ 1) (a : IP.Answer I.n) :
    IPCorrect I a ↔ (unlabelled I).Correct a := by
  have unique (x y : I.L.G) : x = y := by
    apply I.L.e.symm.injective
    apply Fin.ext
    have hx := (I.L.e.symm x).isLt
    have hy := (I.L.e.symm y).isLt
    omega
  have target (x) : label I.L x = I.L.r := unique _ _
  have zero : I.L.r = 0 := unique _ _
  cases a <;> simp only [IPCorrect, IPFeasible, unlabelled, TrimodularIP.Instance.Correct,
    target, zero, and_true] <;> exact Iff.rfl

/-- Theorem 1.1 for g = 1. Keep the full input including the addition table.
Dropping it and the two units is charged before calling the arbitrary-rank solver. -/
theorem trivialGroupIntegerProgramming (Δ : ℕ) (hΔ : 1 ≤ Δ) :
    ∃ (q : Program) (d e : ℕ), ∀ I : IPData, DeltaModular I.A Δ → I.L.m ≤ 1 →
      StrongRun q d e (I.p + I.n) I.input (Returns (IPCorrect I)) := by
  let Ω := {I : IPData // DeltaModular I.A Δ ∧ I.L.m ≤ 1}
  let data : Ω → IPData := Subtype.val
  let N := fun i ↦ (data i).p + (data i).n
  let src := fun i ↦ start (data i).input
  have words : Time N (fun i ↦ (src i).words) := by
    have size : Time N (fun i ↦ (data i).size) :=
      Small.base.add ((Small.const 1).mono fun i ↦ i.property.2)
    obtain ⟨b, hb⟩ := Rows.words.bound
    have raw := ((size.add (.const 2)).pow b).mono (fun i ↦ hb (data i))
    exact ((Small.const 4).add raw).add (.const 1)
  let E := make N src words
  have arg : Act E src := Act.arg _ rfl
  have req : Act E (fun i ↦ (unlabelled (data i)).input) := arg.snd.snd
  obtain ⟨q, d, e, run⟩ :=
    Shared.SolvableAt.rational (Shared.solvableForAllBounds Δ hΔ) hΔ
  have dim : Time E.N N := Small.base
  obtain ⟨out, hout, ok⟩ := TrimodularIP.Program.subroutine req dim fun i ↦
    run (unlabelled (data i)) i.property.1
  have valid (i : Ω) : Returns (IPCorrect (data i)) (out i) := by
    obtain ⟨a, heq, ha⟩ := ok i
    exact ⟨a, heq, (trivialGroupCorrect _ i.property.2 a).mpr ha⟩
  obtain ⟨p, d', e', hp⟩ := Act.finish (N := N) (src := src) (h := words)
    (accept := fun i ↦ Returns (IPCorrect (data i))) hout valid
  exact ⟨.code p, d', e', fun I hm hg ↦ strongRun_code.mpr (hp ⟨I, hm, hg⟩)⟩

open Matrix Polyhedra IP GroupSFM GroupConstrainedIP TrimodularIP.Program
open scoped Classical

/-! ### Composition with the box program -/

section

variable {Ω : Type*} {E : Env Ω} {x : Ω → Value} {P : Ω → Value → Prop}

local notation "ComputesP" => ProgramBounds.ComputesProgram

private theorem deltaModularIntegerProgramming_aux_recover {Q : Ω → Value → Prop}
    (h : Act E x) (k : ComputesP E Q)
    (body : ∀ (z : Ω → Value), (∀ i, Q i (z i)) →
      ∀ D : Env Ω, Act D x → Act D z → Computes D P) : ComputesP E P := by
  refine ProgramBounds.recover h k fun z ok D _ _ hx hz ↦ ?_
  obtain ⟨v,⟨r,c,hr,ct,cw⟩,hv⟩ := body z ok D hx hz
  exact ⟨.code r,c,v,fun i ↦ .code (hr i),fun i ↦ (Seed.Integral.noCalls (hr i)).1,ct,cw,hv⟩

end
local notation "ComputesP" => ProgramBounds.ComputesProgram

/-! ### Passing to row values -/

private structure deltaModularIntegerProgramming_aux_Full where
  I : IPData
  full : (overQ I.A).rank = I.n

local notation "FullData" => deltaModularIntegerProgramming_aux_Full

private def deltaModularIntegerProgramming_aux_rows (u : FullData) :=
  Greedy.order (overQ u.I.A) ∅ u.full

local notation "rowsOf" => deltaModularIntegerProgramming_aux_rows

private def deltaModularIntegerProgramming_aux_block (u : FullData) :=
  u.I.A.submatrix (rowsOf u) id

local notation "blockOf" => deltaModularIntegerProgramming_aux_block

private theorem deltaModularIntegerProgramming_aux_nonsingular (u : FullData) :
    (blockOf u).det ≠ 0 := by
  have hl : LinearIndependent ℚ (overQ (blockOf u)).row :=
    (Greedy.order_spec (overQ u.I.A) ∅ u.full).2
  have hd := isUnit_iff_ne_zero.mp
    ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_row_iff_isUnit.mp hl))
  rwa [← Lattice.Inverse.detCast, ne_eq, Int.cast_eq_zero] at hd

private def deltaModularIntegerProgramming_aux_inverse (u : FullData) :=
  Lattice.Inverse.ofDet (deltaModularIntegerProgramming_aux_nonsingular u)

local notation "invOf" => deltaModularIntegerProgramming_aux_inverse

private theorem deltaModularIntegerProgramming_aux_basis (u : FullData) :
    IntegralBasis u.I.A (columnSpace u.I.A) := by
  refine ⟨?_,rfl⟩
  rw [linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin, Set.finrank, ← range_mulVecLin]
  exact u.full.symm

private theorem deltaModularIntegerProgramming_aux_ratio {Δ : ℕ} (u : FullData)
    (hm : RankMinors u.I.A Δ) : μ (columnSpace u.I.A) ≤ Δ := by
  apply μ_le_iff.mpr
  refine ⟨_,u.I.Aᵀ,deltaModularIntegerProgramming_aux_basis u,fun J ↦ ?_⟩
  rw [Shared.Cap.normalized, Shared.Cap.magnitude, ← transpose_submatrix,
    det_transpose]
  exact (Nat.div_le_self ..).trans (hm _ u.full.symm J id)

/-- Extend coefficients or labels by zero on the unselected rows. -/
private def deltaModularIntegerProgramming_aux_spread {p n : ℕ} {G : Type} [Zero G]
    (R : Fin n → Fin p) (f : Fin n → G) (i : Fin p) : G :=
  if h : ∃ j, R j = i then f (pick h) else 0

local notation "spreadBy" => deltaModularIntegerProgramming_aux_spread

private theorem deltaModularIntegerProgramming_aux_sum {G T : Type} [Zero G] [AddCommMonoid T]
    (u : FullData) (f : Fin u.I.n → G) (a : Fin u.I.p → G → T) (hz : ∀ i, a i 0 = 0) :
    ∑ i, a i (spreadBy (rowsOf u) f i) = ∑ j, a (rowsOf u j) (f j) := by
  have hinj : Function.Injective (rowsOf u) :=
    Function.Injective.of_comp (Greedy.order_spec (overQ u.I.A) ∅ u.full).2.injective
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (rowsOf u))) ?_,
    Finset.sum_image hinj.injOn]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h : ∃ k, rowsOf u k = rowsOf u j := ⟨j,rfl⟩
    rw [deltaModularIntegerProgramming_aux_spread, dite_eq_left h, hinj (pick_spec h)]
  intro i _ hi
  have hn : ¬∃ j, rowsOf u j = i := by simpa using hi
  rw [deltaModularIntegerProgramming_aux_spread, dite_eq_right hn,hz]

private def deltaModularIntegerProgramming_aux_labels (u : FullData) (H : Labelling.{0} u.I.n) :
    Labelling.{0} u.I.p :=
  ⟨H.m,H.G,H.add,H.e,spreadBy (rowsOf u) H.γ,H.r⟩

/-- The reduced problem uses minimization. Negate its cost before maximizing. -/
private def deltaModularIntegerProgramming_aux_box (u : FullData) (H : Labelling.{0} u.I.n) :
    Box u.I.p where
  y₀ := ⟨0,fun _ ↦ 1,fun _ ↦ Nat.one_pos⟩
  lower := fun _ ↦ none
  upper := some ∘ u.I.b
  profit := spreadBy (rowsOf u) ((-clearVec u.I.c) ᵥ* (invOf u).num)
  labels := deltaModularIntegerProgramming_aux_labels u H

local notation "boxOf" => deltaModularIntegerProgramming_aux_box

private theorem deltaModularIntegerProgramming_aux_label (u : FullData) (H : Labelling.{0} u.I.n)
    (y : Vec ℤ u.I.p) :
    label (boxOf u H).labels y = evaluate H.γ (y ∘ rowsOf u) :=
  deltaModularIntegerProgramming_aux_sum u H.γ (fun i b ↦ y i • b) (fun _ ↦ smul_zero _)

/-- The scale is positive on both points and directions. -/
private theorem deltaModularIntegerProgramming_aux_profit (u : FullData)
    (H : Labelling.{0} u.I.n) (x : Vec ℤ u.I.n) :
    (boxOf u H).profit ⬝ᵥ (u.I.A *ᵥ x) =
      -((invOf u).den : ℤ) * (clearVec u.I.c ⬝ᵥ x) := by
  let c := -clearVec u.I.c
  have he : (boxOf u H).profit ⬝ᵥ (u.I.A *ᵥ x) =
      (c ᵥ* (invOf u).num) ⬝ᵥ (blockOf u *ᵥ x) :=
    deltaModularIntegerProgramming_aux_sum u (c ᵥ* (invOf u).num)
      (fun i b ↦ b * (u.I.A *ᵥ x) i) (fun _ ↦ zero_mul _)
  rw [he, ← dotProduct_mulVec, mulVec_mulVec, (invOf u).num_eq, Lattice.numerator_mul,
    ← (invOf u).den_eq, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
  simp [c, neg_dotProduct]

private theorem deltaModularIntegerProgramming_aux_mem (u : FullData) (x : Vec ℤ u.I.n) :
    intVec ℚ (u.I.A *ᵥ x) ∈ columnSpace u.I.A := by
  rw [← (deltaModularIntegerProgramming_aux_basis u).2, ← range_mulVecLin]
  exact ⟨intVec ℚ x, (cast_mulVec _ _).symm⟩

/-- A point of the column space is determined by the selected coordinates. -/
private theorem deltaModularIntegerProgramming_aux_unique (u : FullData) (y : Vec ℤ u.I.p)
    (hy : intVec ℚ y ∈ columnSpace u.I.A) (x : Vec ℤ u.I.n)
    (hx : blockOf u *ᵥ x = y ∘ rowsOf u) : u.I.A *ᵥ x = y := by
  rw [← (deltaModularIntegerProgramming_aux_basis u).2, ← range_mulVecLin] at hy
  obtain ⟨v,hv⟩ := hy
  change overQ u.I.A *ᵥ v = intVec ℚ y at hv
  have he : intVec ℚ x = v := by
    apply Matrix.mulVec_injective_of_det_ne_zero (invOf u).rational_ne
    rw [← castVec, hx]
    exact (congrArg (fun z ↦ z ∘ rowsOf u) hv).symm
  have eq : intVec ℚ (u.I.A *ᵥ x) = intVec ℚ y := by rw [castVec,he,hv]
  exact funext fun i ↦ Int.cast_injective (α := ℚ) (congrFun eq i)

private def deltaModularIntegerProgramming_aux_min (I : IPData) :=
  RowAnswer I.L I.c I.A (fun _ ↦ none) (some ∘ I.b)

local notation "minAnswer" => deltaModularIntegerProgramming_aux_min

private def deltaModularIntegerProgramming_aux_decode (u : FullData) :
    Answer u.I.p → Answer u.I.n
  | .infeasible => .infeasible
  | .optimal y => .optimal ((invOf u).solve (y ∘ rowsOf u))
  | .unbounded y z =>
    .unbounded ((invOf u).solve (y ∘ rowsOf u)) ((invOf u).solve (z ∘ rowsOf u))

local notation "decodeBy" => deltaModularIntegerProgramming_aux_decode

private theorem deltaModularIntegerProgramming_aux_correct (u : FullData) (H : Labelling.{0} u.I.n)
    (hH : QuotientLabelling u.I.L (blockOf u) H) (a : Answer u.I.p)
    (ha : (boxOf u H).Correct (columnSpace u.I.A) a) : minAnswer u.I (decodeBy u a) := by
  let B := boxOf u H
  let L := columnSpace u.I.A
  have feas (y) : B.Feasible L y ↔ intVec ℚ y ∈ L ∧
      Within (fun _ ↦ none) (some ∘ u.I.b) y ∧ evaluate H.γ (y ∘ rowsOf u) = H.r := by
    rw [Box.Feasible, deltaModularIntegerProgramming_aux_label]
    simp only [B, deltaModularIntegerProgramming_aux_box, Fractions.val, Pi.zero_apply,
      Int.cast_zero, zero_div, sub_zero]
    rfl
  have lift (x) (hx : Within (fun _ ↦ none) (some ∘ u.I.b) (u.I.A *ᵥ x) ∧
      evaluate u.I.L.γ x = u.I.L.r) : B.Feasible L (u.I.A *ᵥ x) :=
    (feas _).mpr ⟨deltaModularIntegerProgramming_aux_mem _ _,hx.1,
      (hH.2.2.2 _).mpr ⟨x,rfl,hx.2⟩⟩
  have down (y) (hy : B.Feasible L y) :
      ∃ x, u.I.A *ᵥ x = y ∧ Within (fun _ ↦ none) (some ∘ u.I.b) (u.I.A *ᵥ x) ∧
        evaluate u.I.L.γ x = u.I.L.r := by
    obtain ⟨hm,hw,hl⟩ := (feas y).mp hy
    obtain ⟨x,he,hx⟩ := (hH.2.2.2 _).mp hl
    have eq := deltaModularIntegerProgramming_aux_unique u y hm x he
    exact ⟨x,eq,eq.symm ▸ hw,hx⟩
  have back (x) : (invOf u).solve ((u.I.A *ᵥ x) ∘ rowsOf u) = x :=
    (invOf u).solve_mul x
  have hp : 0 < ((invOf u).den : ℤ) := by exact_mod_cast (invOf u).pos
  cases a with
  | infeasible => exact fun x hx ↦ ha _ (lift x hx)
  | optimal y =>
    obtain ⟨x,rfl,hx⟩ := down y ha.1
    rw [deltaModularIntegerProgramming_aux_decode, back]
    refine ⟨hx,fun z hz ↦ ?_⟩
    have h := ha.2 _ (lift z hz)
    rw [deltaModularIntegerProgramming_aux_profit, deltaModularIntegerProgramming_aux_profit,
      neg_mul, neg_mul, neg_le_neg_iff, mul_le_mul_iff_right₀ hp, ← Int.cast_le (R := ℚ),
      Shared.Program.cleared_value, Shared.Program.cleared_value,
      mul_le_mul_iff_right₀ (posQ _)] at h
    exact h
  | unbounded y w =>
    obtain ⟨x,rfl,hx⟩ := down y ha.1
    obtain ⟨hm,hpft,hl,steps⟩ := ha.2
    rw [deltaModularIntegerProgramming_aux_label] at hl
    obtain ⟨z,he,hz⟩ := (hH.2.2.1 _).mp hl
    have eq := deltaModularIntegerProgramming_aux_unique u w hm z he
    subst w
    rw [deltaModularIntegerProgramming_aux_decode, back, back]
    refine ⟨hx,⟨?_,hz⟩,?_⟩
    · refine ⟨by simp,fun i b hb ↦ ?_⟩
      let t := (b - (u.I.A *ᵥ x) i).toNat + 1
      have h := ((feas _).mp (steps t)).2.1.2 i b hb
      rw [Pi.add_apply, Pi.smul_apply, nsmul_eq_mul] at h
      by_contra! hn
      have hmul := mul_le_mul_of_nonneg_left (show 1 ≤ (u.I.A *ᵥ z) i by omega)
        (Int.natCast_nonneg t)
      unfold t at *
      omega
    · rw [deltaModularIntegerProgramming_aux_profit, neg_mul, neg_pos,
        ← not_le, mul_nonneg_iff_of_pos_left hp, not_le, ← Int.cast_lt (R := ℚ), Int.cast_zero,
        Shared.Program.cleared_value, ← not_le, mul_nonneg_iff_of_pos_left (posQ _), not_le] at hpft
      exact hpft

/-! ### Building and decoding the box input -/

section

variable {Ω : Type*} {E : Env Ω} {U : Ω → FullData}

private theorem deltaModularIntegerProgramming_aux_order
    (h : SP E (fun i ↦ (U i).I.input)) :
    SP E (fun i ↦ .indices fun j ↦ (rowsOf (U i) j).val) := by
  have a : SP E (fun i ↦ .mat (overQ (U i).I.A)) := h.snd.fst
  exact a.greedyOrder a.len.empty (fun i ↦ (U i).full)

private theorem deltaModularIntegerProgramming_aux_selected
    (h : SP E (fun i ↦ (U i).I.input)) :
    SP E (fun i ↦ .mat (overQ (blockOf (U i)))) := by
  have a : SP E (fun i ↦ .mat (overQ (U i).I.A)) := h.snd.fst
  exact a.pickRows (R := fun i ↦ rowsOf (U i)) (deltaModularIntegerProgramming_aux_order h)

/-- Use the same index lookup for integral profits and numbered group elements. -/
private theorem deltaModularIntegerProgramming_aux_spreadProgram
    {n p : Ω → ℕ} {G : Ω → Type} [∀ i, Zero (G i)]
    (enc : ∀ i, G i → Value) (f : ∀ i, Fin (n i) → G i) (R : ∀ i, Fin (n i) → Fin (p i))
    (hp : SP E (fun i ↦ .idx (p i))) (hr : SP E (fun i ↦ .indices fun j ↦ (R i j).val))
    (hf : SP E (fun i ↦ .vec (n i) fun j ↦ enc i (f i j)))
    (hz : SP E (fun i ↦ enc i 0)) :
    SP E (fun i ↦ .vec (p i) fun j ↦ enc i (spreadBy (R i) (f i) j)) := by
  refine hp.vec fun D l hi ↦ ?_
  let test := fun (i : Steps p) (j : Fin (n i.1)) ↦ R i.1 j = i.2
  have h := (hr.len.pull l).any (R := test) fun _ r hj ↦
    (((hr.pull (r.trans l)).indexAt hj).eq (hi.pull r)).iff fun _ ↦ Fin.ext_iff.symm
  refine h.branchOn ?_ ?_
  · intro F k
    have sel := (hr.len.pull (k.trans l)).selectIndex (R := fun i ↦ test i.1)
      (fun i ↦ i.2) fun _ r hj ↦
        (((hr.pull (r.trans (k.trans l))).indexAt hj).eq (hi.pull (r.trans k))).iff
          fun _ ↦ Fin.ext_iff.symm
    exact ((hf.pull (k.trans l)).get (i := fun i ↦ pick i.2) sel).congr fun i ↦ by
      rw [deltaModularIntegerProgramming_aux_spread, dite_eq_left i.2]
  intro F k
  exact (hz.pull (k.trans l)).congr fun i ↦ by
    rw [deltaModularIntegerProgramming_aux_spread, dite_eq_right i.2]

private theorem deltaModularIntegerProgramming_aux_setup {H : ∀ i, Labelling.{0} (U i).I.n}
    (h : SP E (fun i ↦ (U i).I.input)) (hl : SP E (fun i ↦ (H i).input)) :
    SP E (fun i ↦ (boxOf (U i) (H i)).problemInput (.basis (U i).I.A)) := by
  let p := fun i ↦ (U i).I.p
  let R := fun i ↦ rowsOf (U i)
  have order := deltaModularIntegerProgramming_aux_order (U := U) h
  have b := deltaModularIntegerProgramming_aux_selected (U := U) h
  have inv := b.integerInverse (fun i ↦ invOf (U i))
  have hb : SP E (fun i ↦ .integerVector (U i).I.b) := h.snd.snd.fst
  have m : SP E (fun i ↦ .idx (p i)) := hb.len
  let c := fun i ↦ -clearVec (U i).I.c
  have hc : SP E (fun i ↦ .integerVector (c i)) :=
    negProgram (clearProgram (v := fun i ↦ (U i).I.c) h.snd.snd.snd)
  have coeff : SP E (fun i ↦ .integerVector (c i ᵥ* (invOf (U i)).num)) := by
    refine b.len.vector fun _ l hj ↦ ?_
    exact ((hc.pull l).dot ((inv.snd.pull l).matrixColumn hj)).congr fun j ↦
      congrArg Value.rat ((Int.castRingHom ℚ).map_vecMul (invOf (U j.1)).num
        (c j.1) j.2).symm
  have profit : SP E (fun i ↦ .integerVector (boxOf (U i) (H i)).profit) :=
    deltaModularIntegerProgramming_aux_spreadProgram (G := fun _ ↦ ℤ) (fun _ z ↦ .rat z)
      (fun i ↦ c i ᵥ* (invOf (U i)).num) R m order coeff
      ((Run.zeroQ E).congr fun _ ↦ by simp)
  have labels : SP E (fun i ↦ (boxOf (U i) (H i)).labels.input) := by
    have hx := deltaModularIntegerProgramming_aux_spreadProgram (G := fun i ↦ (H i).G)
      (fun i ↦ Value.groupIndex (H i).e) (fun i ↦ (H i).γ) R m order hl.snd.fst
      (Run.labellingGroup (L := H) hl).fst
    exact hl.fst.both (hx.both hl.snd.snd)
  have origin : SP E (fun i ↦ .fractions (boxOf (U i) (H i)).y₀) :=
    (zeroProgram m).both (m.vector fun D _ _ ↦
      (Run.oneQ D).congr fun _ ↦ by simp [deltaModularIntegerProgramming_aux_box])
  have lower : SP E (fun i ↦ .vec (p i) fun _ ↦ .bit false) :=
    m.vec fun D _ _ ↦ Run.no D
  have upper : SP E (fun i ↦ .vec (p i) fun j ↦ .pair (.bit true) (.rat ((U i).I.b j))) :=
    m.vec fun D l hj ↦ (Run.yes D).both ((hb.pull l).entry hj)
  have mask : SP E (fun i ↦ (boxOf (U i) (H i)).boundMask) :=
    m.vec fun D _ _ ↦ (Run.no D).both (Run.yes D)
  exact ((Run.yes E).both (b.len.both h.snd.fst)).both
    (mask.both (origin.both (lower.both (upper.both (profit.both labels)))))

private theorem deltaModularIntegerProgramming_aux_read {n p : Ω → ℕ}
    {R : ∀ i, Fin (n i) → Fin (p i)} {y : ∀ i, Vec ℤ (p i)}
    (hr : SP E (fun i ↦ .indices fun j ↦ (R i j).val))
    (hy : SP E (fun i ↦ .integerVector (y i))) :
    SP E (fun i ↦ .integerVector (y i ∘ R i)) :=
  hr.len.vector fun _ l hj ↦ (hy.pull l).entry ((hr.pull l).indexAt hj)

end

private theorem deltaModularIntegerProgramming_aux_decodeOne
    {Ω : Type*} {E : Env Ω} {U : Ω → FullData}
    (y : ∀ i, Vec ℤ (U i).I.p) (hs : ∀ i, E.oracle i = silent)
    (hr : SP E (fun i ↦ .indices fun j ↦ (rowsOf (U i) j).val))
    (hd : SP E (fun i ↦ .inverseZ (invOf (U i))))
    (hy : SP E (fun i ↦ .integerVector (y i))) :
    ISP E (fun i ↦ .integerVector ((invOf (U i)).solve (y i ∘ rowsOf (U i)))) :=
  hd.latticeSolve (x := fun i ↦ y i ∘ rowsOf (U i))
    (deltaModularIntegerProgramming_aux_read (R := fun i ↦ rowsOf (U i)) (y := y) hr hy) hs

/-- Read the two answer tags before applying the inverse to each supplied vector. -/
private theorem deltaModularIntegerProgramming_aux_restore {Ω : Type*} {E : Env Ω}
    {U : Ω → FullData} {a : ∀ i, Answer (U i).I.p} (hs : ∀ i, E.oracle i = silent)
    (hi : SP E (fun i ↦ (U i).I.input)) (ha : SP E (fun i ↦ .ipAnswer (a i))) :
    ISP E (fun i ↦ .ipAnswer (decodeBy (U i) (a i))) := by
  have order := deltaModularIntegerProgramming_aux_order (U := U) hi
  have bmat := deltaModularIntegerProgramming_aux_selected (U := U) hi
  have hd := bmat.integerInverse (fun i ↦ invOf (U i))
  have shape (i) : ∃ (b c : Bool) (y z : Vec ℤ (U i).I.p),
      a i = if b then (if c then .unbounded y z else .optimal y) else .infeasible := by
    cases a i with
    | infeasible => exact ⟨false,false,0,0,rfl⟩
    | optimal y => exact ⟨true,false,y,0,rfl⟩
    | unbounded y z => exact ⟨true,true,y,z,rfl⟩
  choose b c y z e using shape
  let payload := fun i ↦ if c i then (Value.integerVector (y i)).pair (.integerVector (z i))
    else Value.integerVector (y i)
  have reply : SP E (fun i ↦ .pair (.bit (b i))
      (if b i then .pair (.bit (c i)) (payload i) else .bit false)) :=
    ha.congr fun i ↦ by rw [e]; unfold payload; cases b i <;> cases c i <;> rfl
  apply (reply.fst.holds.integer hs).branch
  · let l := E.on_lift (fun i ↦ b i = true)
    let F := E.on (fun i ↦ b i = true)
    have ok : SP F (fun i ↦ .pair (.bit (c i.val)) (payload i.val)) :=
      (reply.snd.pull l).congr fun i ↦ ite_eq_left i.2
    apply (ok.fst.holds.integer (l.silent hs)).branch
    · let k := F.on_lift (fun i ↦ c i.1 = true)
      let D := F.on (fun i ↦ c i.1 = true)
      have pair : SP D (fun i ↦ .pair (.integerVector (y i.val.val)) (.integerVector (z i.val.val))) :=
        (ok.snd.pull k).congr fun i ↦ ite_eq_left i.2
      have sh := (k.trans l).silent hs
      have d := hd.pull (k.trans l)
      have r := order.pull (k.trans l)
      have x := deltaModularIntegerProgramming_aux_decodeOne (E := D) (U := fun i ↦ U i.1.1)
        (fun i ↦ y i.1.1) sh r d pair.fst
      have v := deltaModularIntegerProgramming_aux_decodeOne (E := D) (U := fun i ↦ U i.1.1)
        (fun i ↦ z i.1.1) sh r d pair.snd
      have yes := (Run.yes D).integer sh
      exact (yes.pair (yes.pair (x.pair v))).congr fun i ↦ by
        rw [e, ite_eq_left i.1.2, ite_eq_left i.2]; rfl
    · let k := F.on_lift (fun i ↦ ¬ c i.1 = true)
      let D := F.on (fun i ↦ ¬ c i.1 = true)
      have point : SP D (fun i ↦ .integerVector (y i.val.val)) :=
        (ok.snd.pull k).congr fun i ↦ ite_eq_right i.2
      have sh := (k.trans l).silent hs
      have x := deltaModularIntegerProgramming_aux_decodeOne (E := D) (U := fun i ↦ U i.1.1)
        (fun i ↦ y i.1.1) sh (order.pull (k.trans l)) (hd.pull (k.trans l)) point
      exact (((Run.yes D).integer sh).pair (((Run.no D).integer sh).pair x)).congr fun i ↦ by
        rw [e, ite_eq_left i.1.2, ite_eq_right i.2]; rfl
  · let D := E.on (fun i ↦ ¬ b i = true)
    exact (((Run.no D).both (Run.no D)).integer (fun i ↦ hs i.1)).congr fun i ↦ by
      rw [e, ite_eq_right i.2]; rfl

section

variable {Ω : Type*} {E : Env Ω} {Δ g : ℕ} {U : Ω → FullData}

/-- The projected labels use the quotient on the selected rows and zero elsewhere.
The empty set of columns is allowed, with determinant one. -/
private theorem deltaModularIntegerProgramming_aux_accepted
    (hΔ : 1 ≤ Δ) (hg : 1 ≤ g) (u : Act E (fun _ ↦ Seed.seed true))
    (h : Act E (fun i ↦ (U i).I.input))
    (hm : ∀ i, RankMinors (U i).I.A Δ) (hl : ∀ i, (U i).I.L.m ≤ g)
    (H : ∀ i, Labelling.{0} (U i).I.n) (lab : Act E (fun i ↦ (H i).input))
    (hq : ∀ i, QuotientLabelling (U i).I.L (blockOf (U i)) (H i)) :
    ComputesP E (fun i ↦ Returns (minAnswer (U i).I)) := by
  let B := fun i ↦ boxOf (U i) (H i)
  let A := fun i ↦ Presentation.basis (U i).I.A
  let L := fun i ↦ columnSpace (U i).I.A
  have size (i) : (B i).labels.m ≤ Δ * g := by
    change (H i).m ≤ _
    rw [(hq i).1]
    refine Nat.mul_le_mul (hm i _ (U i).full.symm (rowsOf (U i)) id) ?_
    refine (Set.ncard_le_card _).trans ?_
    simpa only [Nat.card_congr (U i).I.L.e.symm, Nat.card_fin] using hl i
  have req : Act E (fun i ↦ (B i).problemInput (A i)) :=
    mapAct u (h.pair lab) fun D t ↦
      deltaModularIntegerProgramming_aux_setup (U := U) (H := H) t.fst t.snd
  have input : Act E (fun i ↦ start ((B i).problemInput (A i))) := u.pair req
  have dim := (indexBound h.snd.fst.len).add (indexBound h.snd.snd.snd.fst.len)
  obtain ⟨q,d,e,run⟩ := boxProblemsAtBoundedRatio Δ (Δ * g) hΔ (Nat.mul_pos hΔ hg)
  have call := ProgramBounds.call input dim fun i ↦
    run (L i) (A i) (B i) (deltaModularIntegerProgramming_aux_basis (U i))
      (deltaModularIntegerProgramming_aux_ratio (U i) (hm i)) (size i)
  refine deltaModularIntegerProgramming_aux_recover (u.pair h) call ?_
  intro z hz D orig reply
  unfold Returns at hz
  choose a ha ok using hz
  have back : Act D (fun i ↦ .ipAnswer (decodeBy (U i) (a i))) :=
    computeAct orig.fst (orig.snd.pair (actCongr reply ha)) fun _ hs t ↦
      deltaModularIntegerProgramming_aux_restore (U := U) (a := a) hs t.fst t.snd
  exact ⟨_, back, fun i ↦ ⟨_, rfl,
    deltaModularIntegerProgramming_aux_correct (U i) (H i) (hq i) (a i) (ok i)⟩⟩

/-- Take a common bound over all addition tables of order at most g. -/
private theorem deltaModularIntegerProgramming_aux_uniform {n : Ω → ℕ}
    (L : ∀ i, Labelling.{0} (n i)) (hl : ∀ i, (L i).m ≤ g)
    (R : Ω → ℕ → Prop) (mono : ∀ i a b, a ≤ b → R i a → R i b)
    (h : ∀ (G : Type) [AddCommGroup G] [Fintype G], ∃ b, ∀ i, ((L i).G ≃+ G) → R i b) :
    ∃ b, ∀ i, R i b := by
  obtain ⟨f,hf⟩ := EquationProgram.Fast.uniform L R mono h
  exact ⟨(Finset.range (g+1)).sup f,fun i ↦ mono i _ _
    (Finset.le_sup (f := f) (Finset.mem_range.mpr (Nat.lt_succ_of_le (hl i)))) (hf i)⟩

private theorem deltaModularIntegerProgramming_aux_boundedCall
    {q : ICode} {x : Ω → Value} {s d e c : Ω → ℕ} {P : Ω → Value → Prop} {b : ℕ}
    (h : Act E x) (hs : Time E.N s)
    (bound : ∀ i, d i ≤ b ∧ e i ≤ b ∧ c i ≤ b)
    (run : ∀ i, Runs q (d i) (e i) (s i) (x i) (P i) (c i)) : Computes E P := by
  obtain ⟨_,hx⟩ := h
  choose t z he _ ht hb ok using run
  refine ⟨z,⟨_,hx.comp (q := q) ⟨t,he,?_,?_⟩⟩,ok⟩
  · refine ((Small.const b).mul ((hs.add (.const 2)).pow b)).mono fun i ↦ ?_
    exact (ht i).trans (Nat.mul_le_mul (bound i).2.2
      (Nat.pow_le_pow_right (by omega) (bound i).1))
  refine ((Small.const b).mul (((hs.of_time.add hx.out.2).add (.const 2)).pow b)).mono
    fun i ↦ ?_
  exact (hb i).trans (Nat.mul_le_mul (bound i).2.2
    (Nat.pow_le_pow_right (by omega) (bound i).2.1))

/-- Lemma 11.1 rejects an unattainable target before any call to Theorem 1.2. -/
private theorem deltaModularIntegerProgramming_aux_full
    (hΔ : 1 ≤ Δ) (hg : 1 ≤ g) (u : Act E (fun _ ↦ Seed.seed true))
    (h : Act E (fun i ↦ (U i).I.input))
    (hm : ∀ i, RankMinors (U i).I.A Δ) (hl : ∀ i, (U i).I.L.m ≤ g) :
    ComputesP E (fun i ↦ Returns (minAnswer (U i).I)) := by
  let L := fun i ↦ (U i).I.L
  let m := fun i ↦ (L i).m
  let s := fun i ↦ (U i).I.n + m i
  let B := fun i ↦ blockOf (U i)
  let x := fun i ↦ Value.pair (L i).input (.integerMatrix (B i))
  have req : Act E x := mapAct u h fun _ t ↦
    t.fst.both (deltaModularIntegerProgramming_aux_selected (U := U) t)
  have dim : Time E.N s := (indexBound h.snd.snd.snd.fst.len).add (indexBound h.fst.fst.len)
  obtain ⟨q,d,e,_,_,quotient⟩ := integralityAndLabel.2.1 Δ
  let R := fun i C ↦ Runs q (d (m i)) (e (m i)) (s i) (x i) (QuotientReply (L i) (B i)) C
  have uniform : ∃ C, ∀ i, R i C := by
    refine deltaModularIntegerProgramming_aux_uniform L hl R ?_ ?_
    · rintro i a b hab ⟨t,y,ht,hc,hw,hb,ok⟩
      exact ⟨t,y,ht,hc,hw.trans (Nat.mul_le_mul_right _ hab),
        hb.trans (Nat.mul_le_mul_right _ hab),ok⟩
    intro G _ _
    obtain ⟨C,hC⟩ := quotient G
    exact ⟨C,fun i iso ↦ hC _ (L i) (B i) iso
      (deltaModularIntegerProgramming_aux_nonsingular (U i))
      (hm i _ (U i).full.symm (rowsOf (U i)) id)⟩
  obtain ⟨C,hC⟩ := uniform
  let b := (Finset.range (g+1)).sup fun j ↦ d j + e j + C
  have bound (i) : d (m i) ≤ b ∧ e (m i) ≤ b ∧ C ≤ b := by
    have ht : d (m i) + e (m i) + C ≤ b := Finset.le_sup (f := fun j ↦ d j + e j + C)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le (hl i)))
    omega
  obtain ⟨out,hout,reply⟩ := deltaModularIntegerProgramming_aux_boundedCall
    (d := d ∘ m) (e := e ∘ m) (c := fun _ ↦ C) req dim bound hC
  let good := fun i ↦ out i ≠ noResult
  have flag : Act E (fun i ↦ .bit (decide (good i))) := by
    have rep (i) : ∃ z, out i = .pair (.bit (decide (good i))) z := by
      rcases reply i with ⟨eq,_⟩ | ⟨H,eq,_⟩
      · exact ⟨.bit false,by simp [good,eq,noResult]⟩
      · exact ⟨H.input,by simp [good,eq,noResult,withResult]⟩
    choose z hz using rep
    exact (actCongr hout hz).fst
  refine ProgramBounds.branch flag ?_ ?_
  · have success (i : {i // good i}) :
        ∃ H, out i.val = withResult H.input ∧ QuotientLabelling (L i.val) (B i.val) H :=
      (reply i.val).resolve_left (fun e ↦ i.2 e.1)
    choose H he hH using success
    have lab := (actCongr (actOn hout good) he).snd
    exact deltaModularIntegerProgramming_aux_accepted (U := fun i ↦ U i.val)
      hΔ hg (actOn u good) (actOn h good) (fun i ↦ hm i.val) (fun i ↦ hl i.val) H lab hH
  · obtain ⟨q,t,run,free,tm,bits⟩ := ProgramBounds.Fast.act (actOn hout (fun i ↦ ¬good i))
    refine ⟨q,t,fun i ↦ out i.val,run,free,tm,bits,fun i ↦ ?_⟩
    have eq : out i.val = noResult := not_not.mp i.2
    refine ⟨.infeasible,eq,fun x hx ↦ ?_⟩
    rcases reply i.val with h | ⟨H,he,_⟩
    · exact h.2 ⟨x,hx.2⟩
    simp [eq,noResult,withResult] at he

end

/-! ### Dependent columns and the rational objective -/

private theorem deltaModularIntegerProgramming_aux_quotientSize {n s : ℕ}
    {L : Labelling.{0} n} {H : Labelling.{0} s}
    {P : Mat ℤ n s} {Q : Mat ℤ s n} (h : QuotientLabels L H P Q) : H.m ≤ L.m := by
  obtain ⟨π,hπ,_⟩ := h
  have le := Fintype.card_le_of_surjective π hπ
  simpa only [← Fintype.card_congr H.e, ← Fintype.card_congr L.e, Fintype.card_fin] using le

private theorem deltaModularIntegerProgramming_aux_intervals
    {Ω : Type*} {E : Env Ω} {m : Ω → ℕ} {b : ∀ i, Vec ℤ (m i)}
    (u : Act E (fun _ ↦ Seed.seed true)) (hb : Act E (fun i ↦ .integerVector (b i))) :
    Act E (fun i ↦ .pair (.ends (fun _ : Fin (m i) ↦ none)) (.ends (some ∘ b i))) := by
  refine mapAct u hb fun _ h ↦ ?_
  refine Run.both (h.len.vec fun D _ _ ↦ ?_) (h.len.vec fun D l hj ↦ ?_)
  · exact ((Run.no D).both (Run.zeroQ D)).congr fun _ ↦ by simp [Value.endpoint]
  exact (Run.yes D).both ((h.pull l).entry hj)

/-- Use both algorithms in Lemma H.1. Its recovery procedure also handles a
profitable direction in the kernel when the reduced objective is zero. -/
private theorem deltaModularIntegerProgramming_aux_reduce
    {Ω : Type*} {E : Env Ω} {I : Ω → IPData} {Δ g : ℕ}
    (hΔ : 1 ≤ Δ) (hg : 1 ≤ g) (u : Act E (fun _ ↦ Seed.seed true))
    (h : Act E (fun i ↦ (I i).input))
    (hm : ∀ i, RankMinors (I i).A Δ) (hl : ∀ i, (I i).L.m ≤ g) :
    ComputesP E (fun i ↦ Returns (minAnswer (I i))) := by
  let A := fun i ↦ (I i).A
  let b := fun i ↦ (I i).b
  let s := fun i ↦ (overQ (A i)).rank
  let L := fun i ↦ (I i).L
  let c := fun i ↦ (I i).c
  let l := fun i (_ : Fin (I i).p) ↦ (none : Option ℤ)
  let r := fun i ↦ some ∘ b i
  have n := h.snd.snd.snd.fst.len
  have dim := (indexBound h.snd.fst.len).add (indexBound n)
  obtain ⟨q,d,e,run⟩ := removingLineality.1 Δ hΔ
  obtain ⟨out,hout,ok⟩ := subroutine (n.pair h.snd.fst) dim fun i ↦ run _ _ (A i) (hm i)
  choose P Q info using ok
  have hf := actCongr hout fun i ↦ (info i).1
  have ends := deltaModularIntegerProgramming_aux_intervals (b := b) u h.snd.snd.fst
  let src := fun i ↦ factorInput (L i) (c i) (A i) (l i) (r i) (P i) (Q i)
  have input : Act E src :=
    (h.fst.pair (h.snd.fst.pair (ends.fst.pair (ends.snd.pair h.snd.snd.snd)))).pair hf.snd
  let size := fun i ↦ (I i).p + (I i).n + s i + (L i).m
  have time : Time E.N size :=
    (dim.add (indexBound hf.fst)).add (indexBound h.fst.fst.len)
  obtain ⟨pre,post,program⟩ := removingLineality.2
  let accept := fun i ↦ LinealityReduction (L i) (c i) (A i) (l i) (r i) (P i) (Q i) post
  let R := fun i k ↦ ∃ d ≤ k, ∃ e ≤ k, Runs pre d e (size i) (src i) (accept i d e)
  have uniform : ∃ k, ∀ i, R i k := by
    refine deltaModularIntegerProgramming_aux_uniform L hl R ?_ ?_
    · rintro i a b hab ⟨d,hd,e,he,ok⟩
      exact ⟨d,hd.trans hab,e,he.trans hab,ok⟩
    intro G _ _
    obtain ⟨d,e,step⟩ := program G
    exact ⟨d+e, fun i iso ↦ ⟨d,Nat.le_add_right ..,e,Nat.le_add_left ..,
      step _ _ _ (A i) (P i) (Q i) (L i) (c i) (l i) (r i) iso rfl
        (info i).2.1 (info i).2.2.1.symm⟩⟩
  obtain ⟨k,hk⟩ := uniform
  choose d hd e he hpre using hk
  have bound (i) : d i ≤ k+1 ∧ e i ≤ k+1 ∧ 1 ≤ k+1 :=
    ⟨(hd i).trans (Nat.le_succ _), (he i).trans (Nat.le_succ _), Nat.succ_pos _⟩
  obtain ⟨out,hout,ok⟩ := deltaModularIntegerProgramming_aux_boundedCall
    (d := d) (e := e) (c := fun _ ↦ 1) (P := fun i ↦ accept i (d i) (e i))
    input time bound hpre
  unfold accept LinealityReduction at ok
  choose H w ray saved hq _ _ lift using ok
  have red := actCongr hout fun i ↦ (lift i).1
  let U : Ω → FullData := fun i ↦
    ⟨⟨(I i).p,s i,H i,A i * P i,b i,w i⟩,(info i).2.2.2.2.1⟩
  have req : Act E (fun i ↦ (U i).I.input) :=
    red.snd.fst.pair (red.snd.snd.fst.pair (h.snd.snd.fst.pair red.snd.snd.snd.snd.snd))
  have call := deltaModularIntegerProgramming_aux_full (U := U) hΔ hg u req
    (fun i ↦ (info i).2.2.2.1)
    (fun i ↦ (deltaModularIntegerProgramming_aux_quotientSize (hq i)).trans (hl i))
  refine deltaModularIntegerProgramming_aux_recover (input.pair red.fst) call ?_
  intro z hz D orig reply
  unfold Returns at hz
  choose a ha correct using hz
  have recovery := orig.fst.pair (orig.snd.pair (actCongr reply ha))
  obtain ⟨y,hy,ok⟩ := deltaModularIntegerProgramming_aux_boundedCall
    (d := d) (e := e) (c := fun _ ↦ 1) recovery (wordBound recovery) bound fun i ↦
      (lift i).2 (a i) (correct i)
  refine ⟨y,hy,fun i ↦ ?_⟩
  obtain ⟨result,eq,hres,_⟩ := ok i
  exact ⟨result,eq,hres⟩

private def deltaModularIntegerProgramming_aux_signed (I : IPData) : IPData :=
  { I with c := TrimodularIP.Short.integers (-clearVec I.c) }

local notation "signedIP" => deltaModularIntegerProgramming_aux_signed

private theorem deltaModularIntegerProgramming_aux_original (I : IPData) (a : Answer I.n)
    (h : minAnswer (signedIP I) a) : IPCorrect I a := by
  have cost (x : Vec ℤ I.n) :
      evaluate (signedIP I).c.val x = -((factor I.c : ℚ) * evaluate I.c.val x) := by
    change evaluate (TrimodularIP.Short.integers (-clearVec I.c)).val x = _
    rw [TrimodularIP.Short.neg_val,
      TrimodularIP.Short.eval_neg, Shared.Program.cleared_value]
  have feasible (x) : (Within (fun _ ↦ none) (some ∘ I.b) (I.A *ᵥ x) ∧
      evaluate I.L.γ x = I.L.r) ↔ IPFeasible I x := by
    simp [IPFeasible, label, Within, Pi.le_def]
  cases a with
  | infeasible => exact fun x hx ↦ h x ((feasible x).mpr hx)
  | optimal x =>
    refine ⟨(feasible _).mp h.1,fun y hy ↦ ?_⟩
    have le := h.2 y ((feasible y).mpr hy)
    rw [cost x,cost y,neg_le_neg_iff,mul_le_mul_iff_right₀ (posQ _)] at le
    exact le
  | unbounded x w =>
    have neg := h.2.2
    rw [cost w,neg_neg_iff_pos,mul_pos_iff_of_pos_left (posQ _)] at neg
    exact ⟨(feasible _).mp h.1,fun i ↦ h.2.1.1.2 i _ rfl,neg,h.2.1.2⟩

/-- Theorem 1.1. For fixed positive Δ and g, one deterministic strongly polynomial
program maximizes a rational objective under integral inequalities and a label
constraint. It reports infeasibility, an optimum, or a point and an improving ray. -/
theorem deltaModularIntegerProgramming (Δ g : ℕ) (hΔ : 1 ≤ Δ) (hg : 1 ≤ g) :
    ∃ (q : Program) (d e : ℕ), ∀ I : IPData, DeltaModular I.A Δ → I.L.m ≤ g →
      StrongRun q d e (I.p + I.n) I.input (Returns (IPCorrect I)) := by
  by_cases h : g = 1
  · subst g
    exact trivialGroupIntegerProgramming Δ hΔ
  · let Ω := {I : IPData // DeltaModular I.A Δ ∧ I.L.m ≤ g}
    let data : Ω → IPData := Subtype.val
    let N := fun i ↦ (data i).p + (data i).n
    let src := fun i ↦ start (data i).input
    have words : Time N (fun i ↦ (src i).words) := by
      have size : Time N (fun i ↦ (data i).size) :=
        Small.base.add ((Small.const g).mono fun i ↦ i.property.2)
      obtain ⟨b, hb⟩ := Rows.words.bound
      have raw := ((size.add (.const 2)).pow b).mono (fun i ↦ hb (data i))
      exact ((Small.const 4).add raw).add (.const 1)
    let E := make N src words
    have arg : Act E src := Act.arg _ rfl
    have u : Act E (fun _ ↦ Seed.seed true) := arg.fst
    have signed : Act E (fun i ↦ (signedIP (data i)).input) := by
      have cost : Act E (fun i ↦ .fractions (signedIP (data i)).c) := by
        refine mapAct u arg.snd.snd.snd.snd fun D t ↦ ?_
        have neg := negProgram (clearProgram (v := fun i ↦ (data i).c) t)
        exact neg.both (neg.len.vector fun F _ _ ↦
          (Run.oneQ F).congr fun _ ↦ by simp [deltaModularIntegerProgramming_aux_signed,
            TrimodularIP.Short.integers])
      exact arg.snd.fst.pair (arg.snd.snd.fst.pair (arg.snd.snd.snd.fst.pair cost))
    obtain ⟨q,t,y,he,hc,ht,⟨e,hb⟩,ok⟩ := deltaModularIntegerProgramming_aux_reduce
      (I := fun i ↦ signedIP (data i)) hΔ hg u signed
      (fun i ↦ i.property.1) (fun i ↦ i.property.2)
    obtain ⟨d,hd⟩ := ht.bound
    refine ⟨q,d,e,fun I hm hl ↦ ?_⟩
    let i : Ω := ⟨I,hm,hl⟩
    obtain ⟨a,eq,ha⟩ := ok i
    exact ⟨t i,y i,he i,hc i,hd i,hb i (src i).width le_rfl,
      a,eq,deltaModularIntegerProgramming_aux_original I a ha⟩

end GroupOptimization.DeltaModularIP
