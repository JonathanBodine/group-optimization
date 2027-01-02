import GroupOptimization.DeltaModularIP.Shared.IntegerProgramming.AllGains
import GroupOptimization.DeltaModularIP.Shared.Splitting.Sum
import GroupOptimization.DeltaModularIP.Shared.Window.Working

/-!
# Small lifts for any presentation of a TU kernel

Only the equation space must have cap one. After dividing by a
factorial and taking an integral preimage, pass to the TU basis for
rounding. The resulting word solves the original equations.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Finset Matrix Module Cap
open scoped Classical

variable {N h r a d : ℕ} {T : Matrix (Fin h) (Fin N) ℤ} {W : Matrix (Fin r) (Fin N) ℤ}

theorem eq_rank_le (T : Matrix (Fin h) (Fin N) ℤ) (W : Matrix (Fin r) (Fin N) ℤ) :
    finrank ℚ ↥(rowSpace T ⊔ rowSpace W) - finrank ℚ ↥(rowSpace T) ≤ r := by
  have hw : finrank ℚ ↥(rowSpace W) ≤ r := by
    rw [rowSpace, ← rank_eq_finrank_span_row]
    exact (rank_le_card_height _).trans (Fintype.card_fin _).le
  have := Submodule.finrank_sup_add_finrank_inf_eq (rowSpace T) (rowSpace W)
  omega

theorem regularLift :
    ∀ a d : ℕ, 0 < d → ClassLift TUFamily a d := by
  intro a d hd
  obtain ⟨ε,L,hε,hL,solve⟩ := generalLift a _ (roundCap_pos a hd)
  refine ⟨ε,L*d.factorial,hε,Nat.mul_pos hL (Nat.factorial_pos d),?_⟩
  intro N h r T W rank s fits x p box ht hw
  obtain ⟨t,U,_,hu,tu,_⟩ := Saturation.exists_tu_presentation_of_atMost_one
    (L := rowSpace T) (rho_le_iff.mp fits)
  obtain ⟨z,_,zt,zw⟩ := s.divide hL (F := univ) (by simp [On]) ht hw
  have uz := int_combined_kernel_mono (hu.2.le.trans
    (show rowSpace T ≤ rowSpace T ⊔ rowSpace T from le_sup_left)) zt zt
  have eq : realMatrix W *ᵥ x = (L : ℝ) • realGain (W *ᵥ z) := by
    rw [hw,zw,Nat.cast_mul,mul_smul]
    ext
    simp [realGain]
  obtain ⟨y,hy,yt,yw⟩ := Rounds.transfer (d := d) (a := a) solve tu
    (by rw [hu.2]; exact s.joint_cap) ((eq_rank_le U W).trans rank) x z box
    (real_kernel_mono hu.2.le ht) uz eq
  have ty := int_combined_kernel_mono (hu.2.ge.trans
    (show rowSpace U ≤ rowSpace U ⊔ rowSpace U from le_sup_left)) yt yt
  exact ⟨y,hy,ty,by rw [yw,zw,Nat.cast_mul,mul_smul]⟩

end GroupOptimization.DeltaModularIP.Shared.Gain

end

/-! # Splitting after bounded pinning of supports of maximum partitions -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Finset Matrix Module Cap
open scoped Classical
open LocalStep SignedCopies

theorem pinnedReduction :
    ∀ (P : Family) (a d : ℕ), CopyClosed P →
      (∀ c : ℕ, ∃ Q : Family, Pinned P Q c ∧ ClassLift Q a d) → ClassSplitting P a d := by
  intro P a d closed choose
  apply classReduction P a d closed
  intro c
  obtain ⟨Q, ⟨k, pin⟩, solver⟩ := choose c
  obtain ⟨ε,L,hε,hL,round⟩ := pinReduction Q a d k solver
  refine ⟨ε,L,hε,hL,?_⟩
  intro N h r T W hr stack fits z hz _ m f part s b p hs hc hb he
  let F := unionSupport f (active s)
  let x := weighted f s b
  let σ := fun j ↦ direction (SignedUnion f s j)
  have units : ∀ j, |σ j| = 1 := fun _ ↦ SignedCopies.unit _
  have coord := fun {j} (hj : j ∈ F) ↦ coordinate part.toPartition hz hs hb hj
  have off : On F x := supported f s b
  have supp : On F (fun j ↦ |x j|) := fun j hj ↦ abs_eq_zero.mpr (off j hj)
  have box (j) : 0 ≤ |x j| ∧ |x j| ≤ ε := by
    refine ⟨abs_nonneg _,?_⟩
    by_cases hj : j ∈ F
    · exact (coord hj).2.1
    rw [off j hj,abs_zero]
    exact hε.le
  have restore : (fun j ↦ (σ j : ℝ) * |x j|) = x := by
    funext j
    by_cases hj : j ∈ F
    · exact (coord hj).2.2
    rw [off j hj,abs_zero,mul_zero]
  obtain ⟨S,size,reg⟩ := pin T fits z hz f part (active s) hc
  have frame : Frame (orient T σ) (orient W σ) d := stack.reorient units
  obtain ⟨y,hy,word,yt,yw⟩ := round _ _ frame F S size ((gainRank_le ..).trans hr) (reg σ units)
    (fun j ↦ |x j|) p supp box
    (by rw [real_orient_mul,restore]; exact weighted_kernel part.toPartition s b)
    (by rw [real_orient_mul,restore]; exact (weighted_reading W f s b).trans he)
  rw [orient_mul] at yt yw
  refine ⟨_,yt,yw,fun j ↦ conform ?_⟩
  rw [Int.natCast_natAbs]
  by_cases hj : j ∈ F
  · rw [(coord hj).1]
    have := word j
    omega
  rw [hy j (fun h ↦ hj (mem_sdiff.mp h).1)]
  exact ⟨le_rfl,abs_nonneg _⟩

end GroupOptimization.DeltaModularIP.Shared.Gain

end

/-!
# Detecting a row with a zero-residue binary word

First remove the content of the row. Modulo two a coefficient of the
primitive row is nonzero. A small lift detecting that row can be
scaled by both the lifting modulus and the required residue modulus.
-/


/-!
# Transferring vanishing through an integral change of gain coordinates

The modulus is kept fixed in this argument. The direction in the
compressed gain coordinates may be zero, even for a nonzero input.
-/


/-!
# Descending to the collective support after pinning

Annihilation of zero-residue words descends by zero padding. The
explicit pins from both stages suffice on the original cone.
-/


/-!
# Pinning the TU block in the signed width argument

Perform an induction on gain rank. If the compressed direction is
nonzero, a detection threshold for the entire compressed rank bounds
the width. Two one-sided residuals give pins on which the gain rank
strictly decreases, after taking the collective support.
-/


/-! # The regular core under wiring contraction

Keeping the core columns in the restricted coordinates yields the
same image as retaining the surviving columns in the original core.
Thus regularity is inherited by ordinary column restriction.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Gain.Wiring

open Finset Matrix

variable {V U : Type} {N h : ℕ} {T : Matrix (Fin h) (Fin N) ℤ}
    {F B : Finset (Fin N)}

theorem mem_keep {i : Fin F.card} : i ∈ keep F B ↔ F.orderEmbOfFin rfl i ∈ B := by
  simp [keep]

theorem image_keep (F B : Finset (Fin N)) :
    (keep F B).image (F.orderEmbOfFin rfl) = F ∩ B := by
  ext i
  constructor
  · intro hi
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hi
    exact mem_inter.mpr ⟨F.orderEmbOfFin_mem rfl j, mem_keep.mp hj⟩
  intro hi
  obtain ⟨hf, hb⟩ := mem_inter.mp hi
  obtain ⟨j, rfl⟩ : i ∈ Set.range (F.orderEmbOfFin rfl) := by rw [range_orderEmbOfFin]; exact hf
  exact mem_image_of_mem _ (mem_keep.mpr hb)

end GroupOptimization.DeltaModularIP.Shared.Gain.Wiring

/-! # Kernel representation after contraction

On the original core every potential difference vanishes. Thus if
a kernel vector is supported on the retained coordinates, so are
both summands of its decomposition. The potential then descends to
the quotient. Conversely, a quotient potential pulls back to an odd
potential with zero differences at all omitted coordinates.
-/


/-! # Transferring the zero-residue test to the two parts of a sheet model

Pad a word of the regular core by zeros. For a sheet test, add the
literal terms and use the model's word property. The sum of their
labels vanishes precisely when the resulting gains are divisible.
-/


/-! # Pins for the full sheet model

Pull the regular pins back to the original columns and adjoin all
anchors of pinned literals. A nonnegative vector avoiding this union
has a core component avoiding the regular pins. Every literal with a
positive coefficient then has zero value by the sheet transversal.
-/


/-! # Zero pins preserve grounding and cannot increase the packing number -/


/-! # From a regular block and padded literal sheets to small lifts -/


/-!
# Restricting twice in a family of equation spaces

The increasing enumeration of a subfamily of retained columns
composes with the first enumeration. Matching the enumerations
exactly avoids any relabeling assumption on the family.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Finset Matrix

variable {P : Family} {N h : ℕ} {T : Matrix (Fin h) (Fin N) ℤ}

private theorem fits_enumeration (F : Finset (Fin N)) {k : ℕ} (hk : F.card = k) :
    Fits P (T.submatrix id (F.orderEmbOfFin hk)) ↔ Fits P (restrictCols F T) := by
  subst k
  rfl

theorem fits_nested (F : Finset (Fin N)) (Y : Finset (Fin F.card)) :
    Fits P (restrictCols Y (restrictCols F T)) ↔
      Fits P (restrictCols (Y.image (F.orderEmbOfFin rfl)) T) := by
  have card := card_image_of_injective Y (F.orderEmbOfFin rfl).injective
  have order : (Y.orderEmbOfFin rfl).trans (F.orderEmbOfFin rfl) =
      (Y.image (F.orderEmbOfFin rfl)).orderEmbOfFin card :=
    orderEmbOfFin_unique' card fun i ↦ mem_image_of_mem _ (Y.orderEmbOfFin_mem rfl i)
  rw [← fits_enumeration _ card, ← order]
  rfl

theorem fits_sdiff (F : Finset (Fin N)) (S : Finset (Fin F.card)) :
    Fits P (restrictCols (univ \ S) (restrictCols F T)) ↔
      Fits P (restrictCols (F \ S.image (F.orderEmbOfFin rfl)) T) := by
  rw [fits_nested, image_sdiff _ _ (F.orderEmbOfFin rfl).injective,
    image_orderEmbOfFin_univ]

end GroupOptimization.DeltaModularIP.Shared.Gain

/-!
# Interior faces of the bounded-distance potential family

Contract the zero coordinates first. A short negative walk in the
resulting graph permits a bounded reduction of the packing parameter.
If no such walk exists, use the padded balanced sheets.
-/


/-!
# Joint induction on negative packing

At packing zero, regularity supplies both conclusions. Otherwise
the preceding lifting theorem on bounded-distance potentials gives
splitting on all potentials. Applying the sheet argument to these
splittings supplies the next lifting theorem.
-/


/-!
# Conformal splitting and small lifts with signed potentials

Pin outside the selected parts before signing. The all-ones word on
the union bounds the distance to ground. If the remaining graph has
a negative walk, it has a short one and pinning that walk drops the
packing bound. Otherwise no additional pin is needed.
-/


/-! # Calling a base solver from the binary equation interface

The two finite endpoints of each pin become a box. The solver needs
only the cost numerators and a constant bit in the display slot.
-/

noncomputable section
namespace GroupOptimization.DeltaModularIP.Shared.Gain

open GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates TrimodularIP.Program

namespace CenterPrice

variable {D g a : ℕ}

abbrev Request (D g a : ℕ) := {J : Center.Data // Pricing.Eligible D g a J}

variable (R : Request D g a)

def base : Base :=
  ⟨R.val.n, R.val.p, R.val.sys.T, R.val.sys.b, R.val.L, .bit false⟩

theorem ready : (base R).Ready (closeDisplay a) D g :=
  ⟨R.property.full, Cap.rho_le_iff.mpr R.property.cap, R.property.order, R.property.near⟩

def box : Box R.val.n where
  lower j := (R.val.sys.lower j).getD 0
  upper j := (R.val.sys.upper j).getD 0
  bounds j := by
    rcases R.property.pins j with ⟨l,u⟩ | ⟨l,u⟩ | ⟨l,u⟩ <;> simp [l,u]

def query := (base R).input (box R) R.val.c.num

def valid (out : Value) := ∃ z, out = Value.ipAnswer z ∧ R.val.problem.Correct z

theorem feasible (x : Fin R.val.n → ℤ) :
    (base R).feasible (box R) x ↔ R.val.problem.Feasible x := by
  have finite (j : Fin R.val.n) :
      R.val.sys.lower j = some ((box R).lower j) ∧
      R.val.sys.upper j = some ((box R).upper j) := by
    rcases R.property.pins j with ⟨l,u⟩ | ⟨l,u⟩ | ⟨l,u⟩ <;> simp [box,l,u]
  constructor
  · rintro ⟨hx,he,ht⟩
    refine ⟨⟨he,?_,?_⟩,ht⟩
    · exact fun j _ eq ↦ (Option.some.inj ((finite j).1.symm.trans eq)) ▸ (hx j).1
    exact fun j _ eq ↦ (Option.some.inj ((finite j).2.symm.trans eq)) ▸ (hx j).2
  rintro ⟨⟨he,hl,hu⟩,ht⟩
  exact ⟨fun j ↦ ⟨hl j _ (finite j).1,hu j _ (finite j).2⟩,he,ht⟩

/-- Base pricing already reports infeasibility in the required format.
On success insert the flag for a minimizer. -/
theorem decode {out : Value} (h : (base R).optimal (box R) R.val.c.num out) :
    ∃ (t : Bool) (v : Value), out = .pair (.bit t) v ∧
      valid R (.pair (.bit t) (if t then .pair (.bit false) v else v)) := by
  rcases h with ⟨he,hn⟩ | ⟨x,he,hx,hm⟩
  · exact ⟨false,.bit false,he,.infeasible,rfl,fun y hy ↦ hn ⟨y,(feasible R y).mpr hy⟩⟩
  refine ⟨true,.integerVector x,he,.optimal x,rfl,(feasible R x).mp hx,?_⟩
  intro y hy
  have le := hm y ((feasible R y).mpr hy)
  exact (Pricing.evaluate_integral _ R.property.integral x).trans_le
    ((Int.cast_le.mpr le).trans_eq (Pricing.evaluate_integral _ R.property.integral y).symm)

private theorem box_width : (box R).input.width ≤ 3 := by
  refine max_le (Value.rats_width fun j ↦ ?_) (Value.rats_width fun j ↦ ?_)
  · rcases R.property.pins j with ⟨l,_⟩ | ⟨l,_⟩ | ⟨l,_⟩ <;>
      simp only [box,l,Option.getD_some] <;> decide
  rcases R.property.pins j with ⟨_,u⟩ | ⟨_,u⟩ | ⟨_,u⟩ <;>
    simp only [box,u,Option.getD_some] <;> decide

theorem query_width : (query R).width ≤ R.val.input.width + 3 := by
  have small : 3 ≤ R.val.input.width + 3 := Nat.le_add_left ..
  have orig : R.val.input.width ≤ R.val.input.width + 3 := Nat.le_add_right ..
  generalize R.val.input.width + 3 = b at *
  simp only [Center.Data.input,Value.fractions,Value.width,max_le_iff] at orig
  obtain ⟨hl,hm,hb,_,_,hc,_⟩ := orig
  have unit : (Seed.seed true).width ≤ 3 := by decide
  have tag : (Value.bit false).width ≤ 3 := by decide
  exact max_le (unit.trans small) (max_le (max_le hm hb)
    (max_le (tag.trans small) (max_le hl (max_le ((box_width R).trans small) hc))))

private theorem empty_cap (hn : R.val.n = 0) : Cap.AtMost (Cap.rowSpace R.val.sys.T) 1 := by
  have hz : Cap.rowSpace R.val.sys.T = ⊥ := by
    refine eq_bot_iff.mpr fun x _ ↦ ?_
    change x = 0
    funext j
    have := j.isLt
    omega
  rw [hz, Cap.atMost_bot_iff]

variable {Ω : Type*} {E : Env Ω} {F : Ω → Request D g a}

private theorem endpoints {n : Ω → ℕ} {v : ∀ i, Fin (n i) → Option ℤ}
    (h : SP E (fun i ↦ .ends (v i))) :
    SP E (fun i ↦ .integerVector (fun j ↦ (v i j).getD 0)) := by
  refine h.len.vector fun _ r hj ↦ ?_
  exact ((h.pull r).get (i := fun j ↦ j.2) hj).snd

theorem encode (seed : Act E (fun _ ↦ Seed.seed true))
    (arg : Act E (fun i ↦ (F i).val.input)) : Act E (fun i ↦ query (F i)) := by
  have eq := arg.snd
  have ends := eq.snd.snd
  have lo := mapAct seed ends.fst fun _ h ↦ endpoints h
  have hi := mapAct seed ends.snd.fst fun _ h ↦ endpoints h
  exact seed.pair ((eq.fst.pair eq.snd.fst).pair
    ((Act.bool seed.fst false).pair (arg.fst.pair ((lo.pair hi).pair ends.snd.snd.fst))))

private theorem positive (solve : BasePricingAt (closeDisplay a) D g)
    (arg : Act E (fun i ↦ (F i).val.input))
    (width : Time E.N (fun i ↦ (F i).val.input.width))
    (hn : ∀ i, 0 < (F i).val.n) : Computes E (fun i ↦ valid (F i)) := by
  have seed := seedOfFractions (w := fun i ↦ (F i).val.c) arg.snd.snd.snd.snd.snd hn
  have data := encode (F := F) seed arg
  have bound := (width.add (.const 3)).mono fun i ↦ query_width (F i)
  have time : Time E.N (fun i ↦ cost (query (F i))) := (wordBound data).add bound
  obtain ⟨q,d,e,run⟩ := solve
  obtain ⟨out,code,ok⟩ := subroutine data time fun i ↦
    run (base (F i)) (ready (F i)) (box (F i)) (F i).val.c.num
  choose t v he hv using fun i ↦ decode (F i) (ok i)
  refine ⟨_,?_,hv⟩
  exact mapAct seed (actCongr code he) fun H h ↦
    h.fst.both (h.fst.holds.ite ((Run.no H).both h.snd) h.snd)

/-- Without a cost denominator the row space has cap one, so the uniform
equation algorithm can run directly on the original input. -/
theorem execute (solve : BasePricingAt (closeDisplay a) D g)
    (arg : Act E (fun i ↦ (F i).val.input))
    (size : Time E.N (fun i ↦ (F i).val.size + (F i).val.input.width)) :
    Computes E (fun i ↦ valid (F i)) := by
  let C := fun i ↦ (F i).val.n = 0
  refine branchAct (C := C) arg.snd.snd.snd.snd.snd.fst.len.empty ?_ ?_
  · obtain ⟨q,d,e,run⟩ := Pricing.uniformEquations g
    have dim : Time E.N (fun i ↦ (F i).val.size) := size.mono fun _ ↦ Nat.le_add_right ..
    exact subroutine (actOn arg C) (dim.pull Subtype.val) fun i ↦
      run (F i.val).val (F i.val).property.full (empty_cap (F i.val) i.property)
        (F i.val).property.order
  have width : Time E.N (fun i ↦ (F i).val.input.width) := size.mono fun _ ↦ Nat.le_add_left ..
  exact positive (F := fun i : {i // ¬ C i} ↦ F i.val) solve
    (actOn arg (fun i ↦ ¬ C i)) (width.pull Subtype.val) (fun i ↦ Nat.pos_of_ne_zero i.property)

end CenterPrice

open CenterPrice

/-- A base solver for this promise handles the original equation input,
including binary pins, without any extra data. -/
theorem centerPrice :
    ∀ D g a, BasePricingAt (closeDisplay a) D g → Pricing.BinarySolverAt D g a := by
  intro D g a solve
  let N := fun R : Request D g a ↦ R.val.size + R.val.input.width
  let src := fun R : Request D g a ↦ R.val.input
  have words : Time N (fun R ↦ (src R).words) := by
    have dim : Time N (fun R ↦ R.val.size) := Small.base.mono fun _ ↦ Nat.le_add_right ..
    obtain ⟨b,hb⟩ := Time.bound centerInputWords
    exact ((dim.add (.const 2)).pow b).mono fun R ↦ hb R.val
  let E := make N src words
  have arg : Act E src := Act.arg _ rfl
  obtain ⟨_,code,ok⟩ := execute (F := id) (E := E) solve arg Small.base
  obtain ⟨q,d,e,run⟩ := Act.finish (N := N) (src := src) (h := words)
    (accept := valid) code ok
  exact ⟨q,d,e,fun J h ↦ run ⟨J,h⟩⟩

end GroupOptimization.DeltaModularIP.Shared.Gain

end

/-! # Detecting a loss of rank after reduction

Extend a section word by zero and evaluate the functionals modulo two.
The integral section has zero image, while the section taken after
reduction maps onto all target words. The distance between the two
images therefore gives a lower bound on the section discrepancy.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Binary Saturation Splitting Cap Matrix Module

variable {N p : ℕ}

private def detectPad (S : Set (Fin N)) : (S → ZMod 2) →ₗ[ZMod 2] (Fin N → ZMod 2) where
  toFun := pad S
  map_add' := by
    intro x y
    funext i
    by_cases hi : i ∈ S <;> simp [pad,hi]
  map_smul' := by
    intro a x
    funext i
    by_cases hi : i ∈ S <;> simp [pad,hi]

private def detectMap (S : Set (Fin N)) (F : Matrix (Fin p) (Fin N) ℤ) :=
  (F.map (Int.castRingHom (ZMod 2))).mulVecLin.comp (detectPad S)

private theorem detect_eval (S : Set (Fin N)) (F : Matrix (Fin p) (Fin N) ℤ)
    (x : S → ZMod 2) (z : Fin N → ℤ) (eq : pad S x = fun i ↦ (z i : ZMod 2)) :
    detectMap S F x = fun j ↦ ((F *ᵥ z) j : ZMod 2) := by
  change F.map (Int.castRingHom (ZMod 2)) *ᵥ pad S x = _
  rw [eq]
  exact (funext ((Int.castRingHom (ZMod 2)).map_mulVec F z)).symm

/-- Integer functionals vanish on one section but realize all residues
on points with even entries outside the section. -/
theorem detect :
    open Finset GroupSFM GroupSFM.Machine GroupConstrainedIP in
    open scoped Classical in
    ∀ {N p : ℕ} (L : Submodule ℚ (Fin N → ℚ)) (S : Set (Fin N))
      (F : Matrix (Fin p) (Fin N) ℤ),
      (∀ z ∈ Saturation.integralPoints L, (∀ i ∉ S, z i = 0) → F *ᵥ z = 0) →
      (∀ b : Fin p → ℤ, ∃ z ∈ Saturation.integralPoints L,
        (∀ i ∉ S, Even (z i)) ∧ F *ᵥ z = b) → 2 ^ p ≤ rho L := by
  classical
  intro N p L S F vanish realize
  let U := modTwo (sectionSpace L S)
  let V := sectionSpace (modTwo L) S
  let f := detectMap S F
  have zero : U.map f = ⊥ := by
    apply eq_bot_iff.mpr
    rintro _ ⟨_, ⟨x,hx,rfl⟩, rfl⟩
    have kill := vanish (pad S x) ((pad_integral_iff x).mpr hx) (fun _ hi ↦ pad_off x hi)
    apply (Submodule.mem_bot _).mpr
    rw [show f = detectMap S F from rfl, detect_eval S F _ (pad S x), kill]
    · funext j
      simp
    funext i
    by_cases hi : i ∈ S <;> simp [pad,hi]
  have onto : V.map f = ⊤ := by
    apply eq_top_iff.mpr
    intro y _
    choose b hb using fun i ↦ ZMod.intCast_surjective (y i)
    obtain ⟨z,hz,even,hit⟩ := realize b
    let u := fun i ↦ (z i : ZMod 2)
    have off (i) (hi : i ∉ S) : u i = 0 := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr
      simpa using even_iff_two_dvd.mp (even i hi)
    refine ⟨fun i ↦ u i, (pad_mem_iff _).mp ?_, ?_⟩
    · rw [pad_restrict u off]
      exact ⟨z,hz,rfl⟩
    exact (detect_eval S F _ z (pad_restrict u off)).trans (by rw [hit]; exact funext hb)
  have gain : p ≤ distance U V := by
    have h := distance_map_le U V f
    rw [zero, onto, distance_of_le bot_le, finrank_bot, finrank_top, finrank_pi,
      Fintype.card_fin, Nat.sub_zero] at h
    exact h
  exact (Nat.pow_le_pow_right (by decide : 0 < 2) gain).trans
    ((Nat.le_mul_of_pos_right _ (rho_pos _)).trans (sectionSpace_distance_mul_cap L S))

end GroupOptimization.DeltaModularIP.Shared.Gain

end

/-! # A coordinate forced to vanish by the internal readings

On a smallest unbalanced set, the zero set of an annihilating vector
cannot be proper. A balancing of the zero set would extend to its
complement using the signs of the nonzero coordinates.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Gain.Reading

open Finset Matrix
open Stable.Box (act atLit)
open Stable.Clause (Literal Balanced)
open scoped Classical

variable {N m : ℕ} {A : Matrix (Fin N) (Fin m) ℤ} {B S : Finset (Fin m)}
    {x : Fin m → ℤ}

private theorem cancel (null : ∀ e, internal A B e → (A *ᵥ x) e = 0)
    (i j : Literal (Fin m)) (hi : i.1 ∈ B) (hj : j.1 ∈ B)
    (ban : (physical A).ban i j) : atLit x i + atLit x j = 0 := by
  obtain ⟨ne, ⟨e,s⟩, eq⟩ := ban
  have h := null e ⟨s, i, j, hi, hj, ne, eq⟩
  rw [← unit_dot, ← unit_dot, ← add_dotProduct, ← eq]
  cases s
  · change -(A e) ⬝ᵥ x = 0
    rw [neg_dotProduct, show A e ⬝ᵥ x = 0 from h, neg_zero]
  exact h

private theorem zero_iff (i : Literal (Fin m)) : atLit x i = 0 ↔ x i.1 = 0 := by
  cases h : i.2 <;> simp [atLit, act, h]

private theorem pos_iff (i : Literal (Fin m)) (ne : x i.1 ≠ 0) :
    (decide (0 < x i.1) == i.2) = true ↔ 0 < atLit x i := by
  cases h : i.2 <;> simp [atLit, act, h]
  omega

private theorem extendAnchor (sub : S ⊆ B)
    (null : ∀ e, internal A B e → (A *ᵥ x) e = 0)
    (balanced : Balanced (physical A) (S.filter fun i ↦ x i = 0)) :
    Balanced (physical A) S := by
  obtain ⟨c, ok⟩ := balanced
  refine ⟨fun i ↦ if x i = 0 then c i else decide (0 < x i), ?_⟩
  intro i j hi hj ban
  have eq := cancel null i j (sub hi) (sub hj) ban
  have same : x i.1 = 0 ↔ x j.1 = 0 := by
    rw [← zero_iff i, ← zero_iff j]
    omega
  by_cases z : x i.1 = 0
  · have zj := same.mp z
    simp only [z, zj, ↓reduceIte]
    exact ok i j (mem_filter.mpr ⟨hi,z⟩) (mem_filter.mpr ⟨hj,zj⟩) ban
  have zj := mt same.mpr z
  simp only [z, zj, ↓reduceIte]
  intro colors
  have iff := pos_iff i z
  rw [colors, pos_iff j zj] at iff
  have ne := mt (zero_iff i).mp z
  omega

theorem anchor :
    open Module GroupSFM GroupSFM.Machine GroupConstrainedIP Cap in
    open Stable.Clause (Literal) in
    ∀ {N m : ℕ} (A : Matrix (Fin N) (Fin m) ℤ) (B : Finset (Fin m)),
      ¬ Stable.Clause.Balanced (physical A) B →
      ∃ i ∈ B, ∀ x : Fin m → ℤ, (∀ e, internal A B e → (A *ᵥ x) e = 0) → x i = 0 := by
  intro N m A B odd
  let bad := B.powerset.filter fun S ↦ ¬ Balanced (physical A) S
  have mem : B ∈ bad := mem_filter.mpr ⟨mem_powerset.mpr le_rfl, odd⟩
  obtain ⟨S, hS, small⟩ := exists_min_image bad card ⟨B, mem⟩
  have sub := mem_powerset.mp (mem_filter.mp hS).1
  have fail := (mem_filter.mp hS).2
  have ne : S.Nonempty := by
    by_contra h
    apply fail
    exact ⟨fun _ ↦ false, fun _ _ hi ↦ (h ⟨_,hi⟩).elim⟩
  obtain ⟨i, hi⟩ := ne
  refine ⟨i, sub hi, fun x null ↦ ?_⟩
  let Z := S.filter fun j ↦ x j = 0
  have inside : Z ⊆ S := filter_subset _ _
  have hz : Z ∈ bad := mem_filter.mpr
    ⟨mem_powerset.mpr (inside.trans sub), mt (extendAnchor sub null) fail⟩
  have eq := eq_of_subset_of_card_le inside (small Z hz)
  exact (mem_filter.mp (show i ∈ Z from eq.symm ▸ hi)).2

end GroupOptimization.DeltaModularIP.Shared.Gain.Reading

/-! # One lost binary rank per unbalanced block

Inside every unbalanced set choose a vertex forced to zero by the internal
readings. On the complementary section its potential therefore vanishes.
Arbitrary constant potentials on the blocks instead give even internal
readings, and realize every possible vector of anchor values.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Gain.Reading

open Finset Matrix Module Cap
open scoped Classical

theorem packBound :
    open GroupSFM GroupSFM.Machine GroupConstrainedIP in
    open Stable.Clause (Literal) in
    ∀ {N p : ℕ} (C : Chart N), C.R * C.A = 1 →
      ∀ B : Fin p → Finset (Fin C.m), Pairwise (fun i j ↦ Disjoint (B i) (B j)) →
      (∀ i, ¬ Stable.Clause.Balanced (physical C.A) (B i)) →
        2 ^ p ≤ rho (rowSpace C.proj) := by
  intro N p C left B dis bad
  choose i mem zero using fun j ↦ anchor C.A (B j) (bad j)
  let F := Matrix.of fun j k ↦ C.R (i j) k
  have eval (z : Fin N → ℤ) (j) : (F *ᵥ z) j = (C.R *ᵥ z) (i j) := rfl
  let S := {e : Fin N | ¬ ∃ j, internal C.A (B j) e}
  rw [← rho_dual]
  refine detect _ S F ?_ ?_
  · intro z hz off
    have eq := (integral_iff C _).mp hz
    rw [Chart.proj, sub_mulVec, one_mulVec, ← mulVec_mulVec, sub_eq_zero] at eq
    funext j
    rw [eval]
    refine zero j _ fun e he ↦ ?_
    rw [← eq]
    exact off e (fun h ↦ h ⟨j,he⟩)
  intro b
  obtain ⟨x,hx,even⟩ := evenRead _ _ dis b
  refine ⟨C.A *ᵥ x,(integral_iff C _).mpr ?_,?_,?_⟩
  · rw [Chart.proj, sub_mulVec, one_mulVec, ← mulVec_mulVec, mulVec_mulVec x,
      left, one_mulVec, sub_self]
  · intro e he
    obtain ⟨j,h⟩ := not_not.mp he
    exact even j e h
  funext j
  rw [eval, mulVec_mulVec, left, one_mulVec]
  exact hx j _ (mem j)

end GroupOptimization.DeltaModularIP.Shared.Gain.Reading

end

/-! # Two presentations of the equations on the readings -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Gain.Reading

open Finset Matrix Module Cap
open scoped Classical

theorem readSpace :
    open GroupSFM GroupSFM.Machine GroupConstrainedIP in
    ∀ {N : ℕ} (B : Chart N), B.R * B.A = 1 → space B.A = rowSpace B.proj := by
  intro N B h
  have eq : overQ B.R * overQ B.A = 1 := by
    unfold overQ
    rw [← Matrix.map_mul, h, Matrix.map_one _ (map_zero _) (map_one _)]
  have map : overQ B.proj = 1 - overQ B.A * overQ B.R := by
    unfold Chart.proj overQ
    rw [Matrix.map_sub, Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)]
    exact map_sub _
  have goal : rowSpace B.Aᵀ = Binary.dual (rowSpace B.proj) := by
    rw [rowSpace_eq_range, transpose_map, transpose_transpose, dual_rowSpace]
    ext z
    change (∃ x, overQ B.A *ᵥ x = z) ↔ overQ B.proj *ᵥ z = 0
    rw [map,sub_mulVec,one_mulVec,← mulVec_mulVec,sub_eq_zero]
    constructor
    · rintro ⟨x,rfl⟩
      rw [mulVec_mulVec x,eq,one_mulVec]
    exact fun e ↦ ⟨_,e.symm⟩
  rw [space,goal,Binary.dual_dual]

end GroupOptimization.DeltaModularIP.Shared.Gain.Reading

end

/-! # Compiling supplementary input for any pricing routine -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Finset Matrix Module Cap
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP TrimodularIP.Margin

namespace Base

def replace (J : Base) (z : Value) := { J with extra := z }

theorem compile {E : Encoding} {D g : ℕ}
    (h : ∀ {Ω : Type} (J : Ω → Base), (∀ i, (J i).Ready E D g) →
      ∀ (I : ∀ i, Box (J i).n) (c : ∀ i, Fin (J i).n → ℤ),
      Procedure (fun i ↦ (J i).input (I i) (c i)) (fun i ↦ (J i).optimal (I i) (c i))) :
    BasePricingAt E D g := by
  by_contra bad
  let A := ICode × ℕ × ℕ
  have failure (a : A) : ∃ J : Base, J.Ready E D g ∧
      ∃ (I : Box J.n) (c : Fin J.n → ℤ),
        ¬ Runs a.1 a.2.1 a.2.2 (cost (J.input I c)) (J.input I c) (J.optimal I c) := by
    by_contra h
    exact bad ⟨a.1,a.2.1,a.2.2,fun J hj I c ↦ not_not.mp fun hf ↦ h ⟨J,hj,I,c,hf⟩⟩
  choose J ok I c hn using failure
  obtain ⟨p,d,e,run⟩ := h J ok I c
  exact hn (p,d,e) (run (p,d,e))

end Base

end GroupOptimization.DeltaModularIP.Shared.Gain

end

/-! # Computing a new display from the equation matrix -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Finset Matrix Module Cap
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates TrimodularIP.Margin

namespace Base

variable {Ω : Type} {src : Ω → Value} {J : Ω → Base} {I : ∀ i, Box (J i).n}
  {c : ∀ i, Fin (J i).n → ℤ}

theorem request (arg : Binary src (fun i ↦ (J i).input (I i) (c i))) :
    Binary src (fun i ↦ matrixRequest (J i).T (J i).extra) :=
  arg.fst.pair ((Act.len arg.snd.snd.snd.snd.snd).pair
    (arg.snd.fst.fst.pair arg.snd.snd.fst))

theorem priceFrom {P Q : Encoding} {D g : ℕ}
    (h : ∀ i, (J i).Ready P D g) (compute : ConvertAt P Q D)
    (solve : BasePricingAt Q D g) (arg : Binary src (fun i ↦ (J i).input (I i) (c i))) :
    Procedure src (fun i ↦ (J i).optimal (I i) (c i)) := by
  obtain ⟨p,s,t,run⟩ := compute
  have found : Procedure src (fun i ↦ Q (J i).n (rowSpace (J i).T)) :=
    Procedure.pre ⟨p,s,t,fun i ↦ run _ _ (h i).full (h i).cap (h i).display⟩ (request arg)
  obtain ⟨z,code,valid⟩ := Procedure.iff_binary.mp found
  have ready : Binary src (fun i ↦ ((J i).replace (z i)).input (I i) (c i)) :=
    arg.fst.pair (arg.snd.fst.pair (code.pair arg.snd.snd.snd))
  obtain ⟨q,d,e,call⟩ := solve
  exact Procedure.pre ⟨q,d,e,fun i ↦ call ((J i).replace (z i))
    ⟨(h i).full,(h i).cap,(h i).order,valid i⟩ (I i) (c i)⟩ ready

end Base

theorem convertPricing :
    ∀ (P Q : Encoding) D g, ConvertAt P Q D → BasePricingAt Q D g → BasePricingAt P D g := by
  intro P Q D g compute solve
  exact Base.compile fun J h I c ↦
    Base.priceFrom (J := J) (I := I) (c := c) h compute solve (Binary.arg _ _)

end GroupOptimization.DeltaModularIP.Shared.Gain

end

/-! # From a nearby display to the original binary optimization problem -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Finset Matrix Module Cap
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP TrimodularIP.Margin

namespace Base

def usingBlock (J : Base) (B : Block J.n) : Comparison :=
  ⟨J.n,J.h,B.h,J.L,J.T,J.f,B.T⟩

theorem blockCode {Ω : Type} {src : Ω → Value} {J : Ω → Base}
    {B : ∀ i, Block (J i).n} {I : ∀ i, Box (J i).n} {c : ∀ i, Fin (J i).n → ℤ}
    (he : ∀ i, (J i).extra = (B i).input)
    (arg : Binary src (fun i ↦ (J i).input (I i) (c i))) :
    Binary src (fun i ↦ ((J i).usingBlock (B i)).encoded (B i).extra (I i) (c i)) := by
  have block : Binary src (fun i ↦ (B i).input) := arg.snd.snd.fst.congr he
  exact (arg.fst.pair (arg.snd.fst.pair (block.fst.pair arg.snd.snd.snd))).pair block.snd

theorem useBlock {E : Encoding} {D C g k : ℕ} {above : Bool} (le : D ≤ C)
    (run : ∃ (q : ICode) (d e : ℕ), ∀ (F : Comparison) (z : Value), F.Close E C g k z →
      (above = true → rowSpace F.H ≤ rowSpace F.T) →
      ∀ (I : Box F.n) (c : Fin F.n → ℤ),
        let x := F.encoded z I c
        Runs q d e (cost x) x (F.optimal I c)) :
    BasePricingAt (nearby above E C k) D g := by
  obtain ⟨q,d,e,run⟩ := run
  apply compile
  intro Ω J h I c
  choose B eq ready close inc using fun i ↦ (h i).display
  have arg := blockCode (J := J) (I := I) (c := c) eq (Binary.arg _ _)
  refine Procedure.pre ⟨q,d,e,fun i ↦ run ((J i).usingBlock (B i)) (B i).extra ?_
    (inc i) (I i) (c i)⟩ arg
  exact ⟨(h i).full,(h i).cap.trans le,(h i).order,(ready i).full,(ready i).cap,close i,
    (ready i).display⟩

end Base

theorem useNearby :
    ∀ (E : Encoding) D C g k, D ≤ C → DisplayPricingAt E C g k →
      BasePricingAt (nearby false E C k) D g := by
  rintro E D C g k le ⟨q,d,e,run⟩
  exact Base.useBlock le ⟨q,d,e,fun F z h _ ↦ run F z h⟩

end GroupOptimization.DeltaModularIP.Shared.Gain

end

/-! # Calling a base solver with a supplied display -/


/-! # Carrying a supplied display through the binary query

The pricing program receives the original display together with the
coordinate map for the copied columns. Its indices add no rational width.
-/


/-! # Compiling the inequality solver for a short supplied display -/


/-! # Pricing with a displayed equation space and a gain congruence

Pass the equation matrix, right-hand side and auxiliary display through
unchanged. Extending the group by the gain residues makes the feasible
set of the base instance exactly the relaxed fiber. The same code
therefore handles every box and objective in the query family.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open GroupSFM GroupSFM.Machine GroupConstrainedIP TrimodularIP.Margin

namespace DisplayFactor

variable {Ω : Type} {E : Encoding} {D R U g : ℕ}

def base (J : Task) (L : Labelling.{0} J.n) : Base :=
  ⟨J.n, J.h, J.T, J.f, L, J.extra⟩

theorem ready {J : Task} {L : Labelling.{0} J.n} (ext : J.Extends L)
    (hr : J.r ≤ R) (hs : J.S ≤ U) (good : Displayed E D g J) :
    (base J L).Ready E D (g * (max 1 U)^R) := by
  refine ⟨good.full, good.cap, ?_, good.display⟩
  change L.m ≤ _
  rw [ext.1]
  exact Nat.mul_le_mul good.order ((Nat.pow_le_pow_left (hs.trans (le_max_right 1 U)) J.r).trans
    (Nat.pow_le_pow_right (le_max_left 1 U) hr))

theorem optimal {J : Task} {L : Labelling.{0} J.n} (ext : J.Extends L)
    (I : Box J.n) (c : Fin J.n → ℤ) (out : Value) :
    (base J L).optimal I c out ↔ J.relaxed I c out := by
  have feasible (x : Fin J.n → ℤ) :
      (base J L).feasible I x ↔ J.fiber.Relaxed I J.S x :=
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ ext.2 x
  simp only [Base.optimal, Task.relaxed, ← feasible]
  exact Iff.rfl

theorem encode {src : Ω → Value} {J : Ω → Task} {I : ∀ i, Box (J i).n}
    {c : ∀ i, Fin (J i).n → ℤ} {L : ∀ i, Labelling.{0} (J i).n}
    (arg : Binary src (fun i ↦ (J i).query (I i) (c i)))
    (table : Binary src (fun i ↦ (L i).input)) :
    Binary src (fun i ↦ (base (J i) (L i)).input (I i) (c i)) := by
  have sys := arg.fst.snd.snd.snd.snd
  exact arg.fst.fst.pair ((sys.fst.pair sys.snd.fst).pair (sys.snd.snd.pair (table.pair arg.snd)))

theorem call (price : BasePricing E D) (J : Ω → Task)
    (I : ∀ i, Box (J i).n) (c : ∀ i, Fin (J i).n → ℤ)
    (good : ∀ i, (J i).r ≤ R ∧ 0 < (J i).S ∧ (J i).S ≤ U ∧ Displayed E D g (J i)) :
    Procedure (fun i ↦ (J i).query (I i) (c i)) (fun i ↦ (J i).relaxed (I i) (c i)) := by
  let src := fun i ↦ (J i).query (I i) (c i)
  have arg : Binary src src := Binary.arg (fun i ↦ (J i).data)
    (fun i ↦ .pair (I i).input (.integerVector (c i)))
  let L := fun i ↦ FactorTable.extend (J i) (good i).2.1
  have ext : ∀ i, (J i).Extends (L i) := fun i ↦ FactorTable.correct _ _
  have table : Binary src (fun i ↦ (L i).input) :=
    FactorTable.program (J := J) R U (fun i ↦ (good i).1) (fun i ↦ (good i).2.1)
      (fun i ↦ (good i).2.2.1) arg.fst
  let A := fun i ↦ base (J i) (L i)
  obtain ⟨q, d, e, run⟩ := price (g * (max 1 U)^R)
  have solve : Procedure (fun i ↦ (A i).input (I i) (c i))
      (fun i ↦ (A i).optimal (I i) (c i)) :=
    ⟨q, d, e, fun i ↦ run (A i) (ready (ext i) (good i).1 (good i).2.2.1 (good i).2.2.2)
      (I i) (c i)⟩
  exact (solve.pre (encode (J := J) (I := I) (c := c) (L := L) arg table)).mono
    fun i out ↦ (optimal (ext i) (I i) (c i) out).mp

end DisplayFactor

/-- Pricing the encoded space with arbitrary group bounds permits
residue constraints of any fixed rank and bounded period. -/
theorem displayFactor :
    open Finset Matrix Module Cap in
    open scoped Classical in
    ∀ (E : Encoding) (D : ℕ), BasePricing E D →
      ∀ {Ω : Type} (J : Ω → Task) (R U g : ℕ),
        (∀ i, (J i).r ≤ R ∧ 0 < (J i).S ∧ (J i).S ≤ U ∧ Displayed E D g (J i)) →
          FactorCode J := by
  intro E D price Ω J R U g good
  let Ξ := Σ i, Box (J i).n × (Fin (J i).n → ℤ)
  obtain ⟨q, d, e, solve⟩ := DisplayFactor.call price (fun i : Ξ ↦ J i.1)
    (fun i ↦ i.2.1) (fun i ↦ i.2.2) (fun i ↦ good i.1)
  exact ⟨q, d, e, fun i I c ↦ solve ⟨i, I, c⟩⟩

end GroupOptimization.DeltaModularIP.Shared.Gain

end

/-! # Displayed pricing with a fixed number of exact gain rows -/

namespace GroupOptimization.DeltaModularIP.Shared.Gain

theorem displayExact :
    open Finset Matrix Module GroupSFM GroupSFM.Machine GroupConstrainedIP Cap in
    open scoped Classical in
    ∀ (E : Encoding) (D : ℕ), BasePricing E D →
      ∀ R M g B d : ℕ, 0 < B → 0 < d → UniformExact (SplitData E D R M g B d) := displayExactOfFactor displayFactor

end GroupOptimization.DeltaModularIP.Shared.Gain

/-! # An algorithm given an encoded, nearby comparison

The parameters, program and polynomial degrees are chosen before
the dimensions, equation matrices and comparison display.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Finset Matrix Module Cap
open scoped Classical

open GroupSFM.Machine GroupConstrainedIP TrimodularIP.Margin Comparison

theorem displayTransfer :
    open GroupSFM in
    ∀ (E : Encoding) (F : Family) (D : ℕ), 0 < D → Represents E F →
      (∀ k d, 0 < d → ClassSplitting F k d) → BasePricing E D →
        ∀ g k, DisplayPricingAt E D g k := by
  intro E F D pos rep split base g k
  obtain ⟨B,hB,ok⟩ := certified pos rep split k
  have hd := pos.trans_le (show D ≤ capStack D k from le_max_left _ _)
  have solve := displayExact E D base k (maxEntry (capJoint D k)) g B (capStack D k) hB hd
  obtain ⟨q,d,e,run⟩ := panelTransfer _ k (maxEntry D) (maxEntry (capJoint D k)) solve
  by_contra bad
  let A := ICode × ℕ × ℕ
  have failure (u : A) : ∃ (J : Comparison) (z : Value), J.Close E D g k z ∧
      ∃ (I : Box J.n) (c : Fin J.n → ℤ),
        ¬ Runs u.1 u.2.1 u.2.2 (cost (J.encoded z I c)) (J.encoded z I c) (J.optimal I c) := by
    by_contra h
    exact bad ⟨u.1,u.2.1,u.2.2,fun J z hj I c ↦ not_not.mp fun hv ↦ h ⟨J,z,hj,I,c,hv⟩⟩
  choose J z h I c hn using failure
  let src := fun i ↦ (J i).encoded (z i) (I i) (c i)
  have arg : Binary src src := Binary.arg _ _
  obtain ⟨j,r,P,W,code,valid⟩ := buildDisplay (I := I) (c := c) ok h arg
  have call : Procedure (fun i ↦ ((J i).package (z i) (P i) (W i)).input (I i) (c i))
      (fun i ↦ (J i).optimal (I i) (c i)) :=
    ⟨q,d,e,fun i ↦ run _ (valid i) (I i) (c i)⟩
  obtain ⟨p,s,t,answer⟩ := call.pre code
  exact hn (p,s,t) (answer (p,s,t))

end GroupOptimization.DeltaModularIP.Shared.Gain

end

/-! # Regular base pricing without supplementary input

The regular factor solver also handles a task with no gain coordinates.
In that case the original labelling already represents the extension,
and the extra residue condition is vacuous.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open GroupSFM GroupSFM.Machine TrimodularIP.Margin

private def plainTask (J : Base) : Task :=
  ⟨J.n,J.h,0,J.L,J.T,0,J.f,0,1,J.extra⟩

private theorem plainExtends (J : Base) : (plainTask J).Extends J.L := by
  refine ⟨by simp [plainTask],fun x ↦ ?_⟩
  rw [augmentedLabel_iff]
  exact ⟨fun h ↦ ⟨h,0,funext fun i ↦ Fin.elim0 i⟩,fun h ↦ h.1⟩

private theorem plainQuery {Ω : Type} {src : Ω → Value} {J : Ω → Base}
    {I : ∀ i, Box (J i).n} {c : ∀ i, Fin (J i).n → ℤ}
    (arg : Binary src (fun i ↦ (J i).input (I i) (c i))) :
    Binary src (fun i ↦ (plainTask (J i)).query (I i) (c i)) := by
  have empty : Binary src (fun i ↦ Value.pair (.integerMatrix (plainTask (J i)).W)
      (.integerVector (plainTask (J i)).t)) := by
    refine Binary.map arg.fst arg.fst fun E _ ↦ ?_
    refine Run.both (P := fun _ _ ↦ True) (Q := fun _ _ ↦ True) ?_ ?_
    · exact (Run.zero E).vec fun D _ _ ↦ (Run.zeroQ D).congr fun i ↦ Fin.elim0 i.2
    exact (Run.zero E).vector fun D _ _ ↦ (Run.zeroQ D).congr fun i ↦ Fin.elim0 i.2
  have sys := arg.snd.fst
  have lab := arg.snd.snd.snd.fst
  have rows := sys.fst.pair (sys.snd.pair arg.snd.snd.fst)
  exact (arg.fst.pair (empty.pair (arg.fst.fst.pair (lab.pair rows)))).pair arg.snd.snd.snd.snd

theorem regularBase :
    ∀ D, BasePricing regularDisplay D := by
  intro D g
  apply Base.compile
  intro Ω J ready I c
  let src := fun i ↦ (J i).input (I i) (c i)
  have arg : Binary src src := Binary.arg _ _
  have query := plainQuery (J := J) (I := I) (c := c) arg
  have solve := RegularFactor.call (J := fun i ↦ plainTask (J i)) (I := I) (b := c)
    (L := fun i ↦ (J i).L) query arg.snd.snd.snd.fst (fun i ↦ plainExtends (J i))
    (fun i ↦ (ready i).order) (fun i ↦ (ready i).full)
    (fun i ↦ Cap.rho_le_iff.mp (ready i).display)
  exact solve.mono fun i out ↦ (DisplayFactor.optimal (plainExtends (J i)) (I i) (c i) out).mpr

end GroupOptimization.DeltaModularIP.Shared.Gain

end

/-! # Testing which rows can determine another coordinate -/

namespace GroupOptimization.DeltaModularIP.Shared.Gain.Reading.BuildCode

open Finset Matrix GroupSFM.Machine
open scoped Classical

variable {Ω : Type} {E : Env Ω} {N m : Ω → ℕ}
    {A : ∀ i, Matrix (Fin (N i)) (Fin (m i)) ℤ}
    {S : ∀ i, Finset (Fin (m i))} {j : ∀ i, Fin (m i)} {e : ∀ i, Fin (N i)}

private theorem nonzero {x : ∀ i, Fin (m i) → ℤ}
    (vec : SP E (fun i ↦ .integerVector (x i))) (index : SP E (fun i ↦ .idx (j i).val)) :
    SP E (fun i ↦ .bit (decide (x i (j i) ≠ 0))) :=
  ((vec.entry index).eqQ (Run.zeroQ E)).neg.iff fun _ ↦ by simp

theorem usableCode (matrix : SP E (fun i ↦ .integerMatrix (A i)))
    (mask : SP E (fun i ↦ .mask (S i))) (col : SP E (fun i ↦ .idx (j i).val))
    (row : SP E (fun i ↦ .idx (e i).val)) :
    SP E (fun i ↦ .bit (decide (usable (A i) (S i) (j i) (e i)))) := by
  have vec := matrix.get (i := e) row
  have others := mask.len.all (R := fun i k ↦ k ≠ j i → A i (e i) k ≠ 0 → k ∈ S i) ?_
  · exact (((mask.mem col).neg).conj ((nonzero vec col).conj others)).iff fun _ ↦ Iff.rfl
  intro _ l k
  exact (k.eqFin (col.pull l)).neg.imp ((nonzero (vec.pull l) k).imp ((mask.pull l).mem k))

theorem firstCode (matrix : SP E (fun i ↦ .integerMatrix (A i)))
    (mask : SP E (fun i ↦ .mask (S i))) (col : SP E (fun i ↦ .idx (j i).val))
    (row : SP E (fun i ↦ .idx (e i).val)) :
    SP E (fun i ↦ .bit (decide (first (A i) (S i) (j i) (e i)))) := by
  have before := matrix.len.all (R := fun i f ↦ usable (A i) (S i) (j i) f → e i ≤ f) ?_
  · exact ((usableCode matrix mask col row).conj before).iff fun _ ↦ Iff.rfl
  intro _ l f
  exact (usableCode (matrix.pull l) (mask.pull l) (col.pull l) f).imp
    (((row.pull l).le f).iff fun _ ↦ Iff.rfl)

theorem reachedCode (matrix : SP E (fun i ↦ .integerMatrix (A i)))
    (mask : SP E (fun i ↦ .mask (S i))) :
    SP E (fun i ↦ .mask (reached (A i) (S i))) := by
  refine mask.len.mask fun _ l col ↦ ?_
  have new := (matrix.len.pull l).any (R := fun i e ↦ usable (A i.1) (S i.1) i.2 e) ?_
  · exact (((mask.pull l).mem col).disj new).iff fun _ ↦ by simp [reached]
  exact fun _ r row ↦ usableCode (matrix.pull (r.trans l)) (mask.pull (r.trans l)) (col.pull r) row

end GroupOptimization.DeltaModularIP.Shared.Gain.Reading.BuildCode

/-! # Updating the left inverse from the first usable reading -/

namespace GroupOptimization.DeltaModularIP.Shared.Gain.Reading.BuildCode

open Matrix GroupSFM.Machine GroupConstrainedIP
open scoped Classical

variable {Ω : Type} {E : Env Ω} {N m : Ω → ℕ}
    {A : ∀ i, Matrix (Fin (N i)) (Fin (m i)) ℤ}
    {a : ∀ i, State (m i) (N i)}
    {j : ∀ i, Fin (m i)} {e k : ∀ i, Fin (N i)}

private theorem product (matrix : SP E (fun i ↦ .integerMatrix (A i)))
    (inv : SP E (fun i ↦ .integerMatrix (a i).R)) :
    SP E (fun i ↦ .integerMatrix (A i * (a i).R)) := by
  have left : SP E (fun i ↦ .mat (overQ (A i))) := matrix
  have right : SP E (fun i ↦ .mat (overQ (a i).R)) := inv
  change SP E (fun i ↦ .mat (overQ (A i * (a i).R)))
  exact (left.matrixMul right matrix.len).congr fun i ↦ congrArg Value.mat Matrix.map_mul.symm

private theorem updateCode (matrix : SP E (fun i ↦ .integerMatrix (A i)))
    (ar : SP E (fun i ↦ .integerMatrix (A i * (a i).R)))
    (col : SP E (fun i ↦ .idx (j i).val))
    (row : SP E (fun i ↦ .idx (e i).val)) (key : SP E (fun i ↦ .idx (k i).val)) :
    SP E (fun i ↦ .rat (update (A i) (a i) (j i) (e i) (k i))) := by
  have coeff := (matrix.get (i := e) row).entry col
  have val := (ar.get (i := e) row).entry key
  have delta : SP E (fun i ↦ .rat (if e i = k i then 1 else 0)) :=
    ((row.eqFin key).ite (Run.oneQ E) (Run.zeroQ E)).congr fun i ↦ by split <;> rfl
  exact (coeff.mulQ (delta.subQ val)).congr fun i ↦ by simp [update]

private theorem entryCode (matrix : SP E (fun i ↦ .integerMatrix (A i)))
    (state : SP E (fun i ↦ (a i).input))
    (ar : SP E (fun i ↦ .integerMatrix (A i * (a i).R)))
    (col : SP E (fun i ↦ .idx (j i).val)) (key : SP E (fun i ↦ .idx (k i).val)) :
    SP E (fun i ↦ .rat ((extend (A i) (a i)).R (j i) (k i))) := by
  have old := (state.snd.get (i := j) col).entry key
  simp only [extend, Matrix.of_apply, Int.cast_add, Int.cast_sum]
  refine old.addQ (matrix.len.sumQ fun D l row ↦ ?_)
  have use := firstCode (matrix.pull l) (state.fst.pull l) (col.pull l) row
  have value := updateCode (matrix.pull l) (ar.pull l) (col.pull l) row (key.pull l)
  refine (use.ite value (Run.zeroQ D)).congr fun i ↦ ?_
  split <;> simp only [Int.cast_zero]

theorem extendCode (matrix : SP E (fun i ↦ .integerMatrix (A i)))
    (state : SP E (fun i ↦ (a i).input)) :
    SP E (fun i ↦ (extend (A i) (a i)).input) := by
  have ar := product (a := a) matrix state.snd
  refine (reachedCode matrix state.fst).both (Q := fun _ _ ↦ True) ?_
  refine state.fst.len.vec fun _ l col ↦ (matrix.len.pull l).vector fun F r key ↦ ?_
  have pull := r.trans l
  exact entryCode (E := F) (a := fun i ↦ a i.1.1)
    (matrix.pull pull) (state.pull pull) (ar.pull pull) (col.pull r) key

end GroupOptimization.DeltaModularIP.Shared.Gain.Reading.BuildCode

/-! # Iterating the construction with bounded integer registers

The state has a fixed shape throughout the loop. The mask uses
no rational registers, and each entry of the partial left inverse
is zero or a signed unit.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Gain.Reading

open Matrix Finset GroupSFM.Machine

private theorem state_width {N m : ℕ} (a : State m N)
    (small : ∀ j k, |a.R j k| ≤ 1) : a.input.width ≤ 3 := by
  refine max_le ?_ (Finset.sup_le fun j _ ↦ Value.rats_width fun k ↦ ?_)
  · exact Finset.sup_le fun _ _ ↦ Nat.zero_le _
  have h := abs_le.mp (small j k)
  have values : a.R j k = -1 ∨ a.R j k = 0 ∨ a.R j k = 1 := by omega
  rcases values with eq | eq | eq <;> rw [eq] <;> decide

theorem buildCode {Ω : Type} {E : Env Ω} {N m : Ω → ℕ}
    {A : ∀ i, Matrix (Fin (N i)) (Fin (m i)) ℤ}
    (size : SP E (fun i ↦ .idx (m i)))
    (matrix : SP E (fun i ↦ .integerMatrix (A i)))
    (small : ∀ i r j k, |(build (A i) r).R j k| ≤ 1) :
    SP E (fun i ↦ .integerMatrix (build (A i) (m i)).R) := by
  let value := fun i r ↦ (build (A i) r).input
  have init : SP E (fun i ↦ value i 0) := by
    refine size.empty.both (Q := fun _ _ ↦ True) ?_
    refine size.vec fun _ l _ ↦ (matrix.len.pull l).vector fun F _ _ ↦ ?_
    exact (Run.zeroQ F).congr fun _ ↦ by simp [build]
  have store : Storage E m value (fun _ _ _ ↦ True) := by
    constructor
    · refine (init.words.pull Sigma.fst).mono fun i ↦ ?_
      simp [value, State.input, Value.mask, Value.integerMatrix, Value.integerVector,
        Value.rats, Value.words]
    exact (GroupSFM.Machine.Small.const 3).mono fun i ↦ state_width _ (small i.1 _)
  have code := size.fold init store ?_
  · exact code.snd
  intro D l _ current
  exact BuildCode.extendCode (E := D) (a := fun i ↦ build (A i.1) i.2.val)
    (matrix.pull l) current

end GroupOptimization.DeltaModularIP.Shared.Gain.Reading

/-! # Propagation from grounded literals

If no row is usable, a row with one endpoint reached also has its other
endpoint reached. This property is insensitive to reversal of literals
and hence propagates along every rooted path.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Gain.Reading

open Matrix Finset
open Stable.Clause (Literal)
open Stable.Box (act)

variable {N m : ℕ}

private theorem simple_negate {v : Fin m → ℤ} (h : Simple v) : Simple (-v) := by
  have neg (i : Literal (Fin m)) : -unit i = unit (flip i) := by
    funext j
    by_cases eq : j = i.1 <;> cases b : i.2 <;> simp [unit, flip, act, b, eq]
  rcases h with rfl | ⟨i,rfl⟩ | ⟨i,j,ne,rfl⟩
  · exact .inl neg_zero
  · exact .inr (.inl ⟨flip i, neg i⟩)
  exact .inr (.inr ⟨flip i, flip j, ne, by rw [neg_add, neg, neg]⟩)

theorem simple_signs (A : Matrix (Fin N) (Fin m) ℤ) (h : ∀ e, Simple (A e)) :
    ∀ e, Simple (row A e) := by
  rintro ⟨e, _ | _⟩
  · exact simple_negate (h e)
  exact h e

end GroupOptimization.DeltaModularIP.Shared.Gain.Reading

/-! # Bounding total negative packing in a grounded display -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Gain.Reading

open Finset Matrix Module Cap
open scoped Classical

theorem prepared :
    open GroupSFM GroupSFM.Machine GroupConstrainedIP in
    ∀ {N m D : ℕ} (A : Matrix (Fin N) (Fin m) ℤ), (∀ e, Simple (A e)) → grounded A →
      rho (space A) ≤ D →
        space A = rowSpace (prepare A).proj ∧ (prepare A).Ready (Nat.log 2 D) := by
  intro N m D A simple root cap
  obtain ⟨left,small⟩ := inverse A simple root
  have eq := readSpace (prepare A) left
  refine ⟨eq, simple_signs A simple,left,small,?_⟩
  intro p B dis bad
  exact Nat.le_log_of_pow_le (by decide)
    ((packBound (prepare A) left B dis bad).trans (eq ▸ cap))

end GroupOptimization.DeltaModularIP.Shared.Gain.Reading

end

/-! # Decomposition at a cut of bounded order -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Finset Matrix Module GroupSFM GroupSFM.Machine GroupConstrainedIP Cap
open scoped Classical

namespace Cut

variable {N : ℕ}

def mask (s : Fin N → Bool) := Value.vec N fun i ↦ .bit (s i)

def shore (s : Fin N → Bool) (d : Bool) := {i | s i = d}

def separate (X : Submodule ℚ (Fin N → ℚ)) (s : Fin N → Bool) :=
  let S := shore s false
  Binary.cutSum S (Binary.project X S) (Binary.project X Sᶜ)

end Cut

end GroupOptimization.DeltaModularIP.Shared.Gain

end

/-! # Compiling uniform comparison finders -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Gain.Cut

open Finset Matrix Module Cap
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP TrimodularIP.Margin

/-- A matrix input has no implicit information about the group. -/
structure Source (P : Encoding) (D : ℕ) where
  n : ℕ
  p : ℕ
  H : Matrix (Fin p) (Fin n) ℤ
  z : Value
  full : LinearIndependent ℚ (overQ H).row
  cap : rho (rowSpace H) ≤ D
  valid : P n (rowSpace H) z

variable {P Q : Encoding} {D : ℕ}

def Source.input (J : Source P D) := matrixRequest J.H J.z

theorem compile (h : Procedure (Source.input (P := P) (D := D))
    (fun J ↦ Q J.n (rowSpace J.H))) : ConvertAt P Q D := by
  obtain ⟨q,d,e,run⟩ := h
  exact ⟨q,d,e,fun H z full cap ok ↦ run ⟨_,_,H,z,full,cap,ok⟩⟩

theorem weaken {E F : Encoding} {C D g : ℕ}
    (h : ∀ n X z, rho X ≤ D → E n X z → rho X ≤ C ∧ F n X z)
    (price : BasePricingAt F C g) : BasePricingAt E D g := by
  obtain ⟨q,d,e,run⟩ := price
  refine ⟨q,d,e,fun J hj ↦ run J ?_⟩
  obtain ⟨cap,hf⟩ := h _ _ _ hj.cap hj.display
  exact ⟨hj.full,cap,hj.order,hf⟩

end GroupOptimization.DeltaModularIP.Shared.Gain.Cut

end

/-! # Compiling a nearby signed reading into a comparison

Compute the left inverse and select independent rows of the projection.
The comparison keeps the original raw reading as its auxiliary data.
-/


/-! # Building a new signed comparison after copying columns -/


/-! # Computing an independent presentation on one shore

Zero the other columns before selecting rows. Starting the greedy scan
with an empty block gives a basis even when all masked rows vanish.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Gain.Cut

open GroupSFM GroupSFM.Machine TrimodularIP.Margin Cap

section

variable {n p : ℕ} (H : Matrix (Fin p) (Fin n) ℤ) (s : Fin n → Bool) (d : Bool)

private def masked : Matrix (Fin p) (Fin n) ℤ :=
  Matrix.of fun r j ↦ if s j = d then H r j else 0

private def retain : (Fin n → ℚ) →ₗ[ℚ] (Fin n → ℚ) where
  toFun x j := if s j = d then x j else 0
  map_add' x y := by funext j; by_cases h : s j = d <;> simp [h]
  map_smul' a x := by funext j; by_cases h : s j = d <;> simp [h]

private theorem masked_space : rowSpace (masked H s d) =
    Binary.padded (shore s d) (Binary.project (rowSpace H) (shore s d)) := by
  have rows : rowSpace (masked H s d) = (rowSpace H).map (retain s d) := by
    rw [rowSpace, rowSpace, Submodule.map_span, ← Set.range_comp]
    congr 2
    funext r j
    by_cases h : s j = d <;> simp [retain, masked, h]
  rw [rows]
  ext x
  rw [Binary.padded, Binary.mem_cutSum, Submodule.mem_bot]
  constructor
  · rintro ⟨y,hy,rfl⟩
    refine ⟨Binary.mem_project.mpr ⟨y,hy,?_⟩,?_⟩
    · funext j
      simp [retain,show s j.val = d from j.property]
    funext j
    simp [retain,show s j.val ≠ d from j.property]
  rintro ⟨⟨y,hy,he⟩,hz⟩
  refine ⟨y,hy,?_⟩
  funext j
  by_cases h : s j = d
  · simpa [retain,h] using (show y j = x j from congrFun he ⟨j,h⟩)
  simpa [retain,h] using (show x j = 0 from congrFun hz ⟨j,h⟩).symm

private theorem supported {U : Submodule ℚ (shore s d → ℚ)}
    (h : rowSpace H = Binary.padded (shore s d) U) :
    ∀ r j, s j ≠ d → H r j = 0 := by
  intro r j hj
  have hr : (fun i ↦ (H r i : ℚ)) ∈ rowSpace H := Submodule.subset_span ⟨r,rfl⟩
  rw [h] at hr
  have hz := (Binary.mem_cutSum.mp hr).2
  rw [Submodule.mem_bot] at hz
  exact Int.cast_eq_zero.mp (show (H r j : ℚ) = 0 from congrFun hz ⟨j,hj⟩)

end

variable {Ω : Type} {src : Ω → Value} {n p : Ω → ℕ}
  {H : ∀ i, Matrix (Fin (p i)) (Fin (n i)) ℤ} {s : ∀ i, Fin (n i) → Bool}

private theorem maskedCode {E : Env Ω} (d : Bool)
    (data : SP E (fun i ↦ .integerMatrix (H i))) (bits : SP E (fun i ↦ mask (s i))) :
    SP E (fun i ↦ .integerMatrix (masked (H i) (s i) d)) := by
  refine data.len.vec fun _ l r ↦ ?_
  have row := (data.pull l).get (i := fun i ↦ i.2) r
  refine row.len.vector fun F k j ↦ ?_
  have test := (bits.pull (k.trans l)).get (i := fun i ↦ i.2) j
  have entry := (row.pull k).entry j
  cases d with
  | false =>
    exact (test.falsity.ite entry (Run.zeroQ F)).congr fun i ↦ by
      cases h : s i.1.1 i.2 <;> simp [masked, h]
  | true =>
    exact (test.holds.ite entry (Run.zeroQ F)).congr fun i ↦ by
      cases h : s i.1.1 i.2 <;> simp [masked, h]

theorem shoreCode (d : Bool) (seed : Binary src (fun _ ↦ Seed.seed true))
    (data : Binary src (fun i ↦ .integerMatrix (H i)))
    (bits : Binary src (fun i ↦ mask (s i))) :
    ∃ B : ∀ i, Block (n i), Binary src (fun i ↦ (B i).input) ∧
      ∀ i, LinearIndependent ℚ (overQ (B i).T).row ∧
        rowSpace (B i).T =
          Binary.padded (shore (s i) d) (Binary.project (rowSpace (H i)) (shore (s i) d)) ∧
        ∀ r j, s i j ≠ d → (B i).T r j = 0 := by
  let Z := fun i ↦ (0 : Matrix (Fin 0) (Fin (n i)) ℤ)
  have empty : Binary src (fun i ↦ .integerMatrix (Z i)) := by
    refine Binary.map seed bits fun E h ↦ (Run.zero E).vec fun _ l _ ↦ ?_
    exact (h.len.pull l).vector fun F _ _ ↦ (Run.zero F).castQ
  have zero (i) : rowSpace (Z i) = ⊥ := by simp [rowSpace]
  have indep (i) : LinearIndependent ℚ (overQ (Z i)).row := by
    rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank]
    change Fintype.card (Fin 0) = Module.finrank ℚ (rowSpace (Z i))
    rw [zero]
    simp
  have code := Binary.map seed (data.pair bits) fun _ a ↦
    maskedCode (H := H) (s := s) d a.fst a.snd
  obtain ⟨r,P,pc,hp⟩ := complementCode seed empty code indep
  refine ⟨fun i ↦ ⟨0 + r i,stack (Z i) (P i),Seed.seed true⟩,
    (stackCode seed empty pc).pair seed,fun i ↦ ?_⟩
  have span := (hp i).span
  rw [zero, sup_eq_right.mpr bot_le, masked_space] at span
  exact ⟨(hp i).full, span, supported _ (s i) d span⟩

end GroupOptimization.DeltaModularIP.Shared.Gain.Cut

/-! # A replaceable recursive pricing interface -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Finset Matrix Module GroupSFM GroupSFM.Machine GroupConstrainedIP Cap
open scoped Classical

namespace Cut

/-- A leading bit says which type of data follows it. -/
def choice (P Q : Encoding) : Encoding := fun n X y ↦
  (∃ z, y = .pair (.bit false) z ∧ P n X z) ∨
  (∃ z, y = .pair (.bit true) z ∧ Q n X z)

end Cut

end GroupOptimization.DeltaModularIP.Shared.Gain

end

/-! # Reading the leading bit of a decomposition -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Gain.Cut

open Finset Matrix Module Cap
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP TrimodularIP.Margin

variable {Ω : Type} {J : Ω → Base} {P Q : Encoding} {D g : ℕ}

theorem withExtra (I : ∀ i, Box (J i).n) (c : ∀ i, Fin (J i).n → ℤ)
    (h : ∀ i, (J i).Ready P D g) (run : BasePricingAt Q D g)
    {Ξ : Type} (π : Ξ → Ω)
    (a : ∀ i, {z // Q (J (π i)).n (rowSpace (J (π i)).T) z})
    (extra : Binary (fun i ↦ (J (π i)).input (I (π i)) (c (π i))) (fun i ↦ (a i).val)) :
    Procedure (fun i ↦ (J (π i)).input (I (π i)) (c (π i)))
      (fun i ↦ (J (π i)).optimal (I (π i)) (c (π i))) := by
  obtain ⟨q,d,e,solve⟩ := run
  let s := fun i ↦ (J (π i)).input (I (π i)) (c (π i))
  have arg : Binary s s := Binary.arg _ _
  have call : Binary s (fun i ↦ ((J (π i)).replace (a i).val).input (I (π i)) (c (π i))) :=
    arg.fst.pair (arg.snd.fst.pair (extra.pair arg.snd.snd.snd))
  exact Procedure.pre ⟨q,d,e,fun i ↦ solve ((J (π i)).replace (a i).val)
    ⟨(h (π i)).full,(h (π i)).cap,(h (π i)).order,(a i).property⟩ (I (π i)) (c (π i))⟩ call

theorem choicePrice :
    ∀ (P Q : Encoding) D g, BasePricingAt P D g → BasePricingAt Q D g →
      BasePricingAt (choice P Q) D g := by
  intro P Q D g left right
  apply Base.compile
  intro Ω J h I c
  let src := fun i ↦ (J i).input (I i) (c i)
  have arg : Binary src src := Binary.arg _ _
  refine tagged (A := fun i ↦ {z // P (J i).n (rowSpace (J i).T) z})
    (B := fun i ↦ {z // Q (J i).n (rowSpace (J i).T) z}) (fun _ ↦ Subtype.val)
    (fun _ ↦ Subtype.val) arg.snd.snd.fst ?_ (withExtra I c h left) (withExtra I c h right)
  intro i
  rcases (h i).display with ⟨z,eq,hz⟩ | ⟨z,eq,hz⟩
  · exact .inl ⟨⟨z,hz⟩,eq⟩
  exact .inr ⟨⟨z,hz⟩,eq⟩

end GroupOptimization.DeltaModularIP.Shared.Gain.Cut

end

/-! # Filtering exceptional rows and orienting their complement -/

namespace GroupOptimization.DeltaModularIP.Shared.Gain.Reading.Core

open GroupSFM.Machine
open scoped Classical

variable {Ω : Type} {E : Env Ω} {m n : Ω → ℕ}
    {A : ∀ i, Matrix (Fin (m i)) (Fin (n i)) ℤ}

private theorem cleanCode (size : SP E (fun i ↦ .idx (n i)))
    (data : SP E (fun i ↦ .integerMatrix (A i))) :
    SP E (fun i ↦ .integerMatrix (clean (A i))) := by
  refine data.len.vec fun _ l e ↦ ?_
  have a := (data.pull l).get (i := fun i ↦ i.2) e
  have keep := simpleCode a
  refine (size.pull l).vector fun D r j ↦ ?_
  refine ((keep.pull r).ite ((a.pull r).entry j) (Run.zeroQ D)).congr fun i ↦ ?_
  simp only [clean,Matrix.of_apply]
  split <;> simp

private theorem orientCode (size : SP E (fun i ↦ .idx (n i)))
    (data : SP E (fun i ↦ .integerMatrix (A i))) :
    SP E (fun i ↦ .integerMatrix (orient (A i))) := by
  refine data.len.vec fun _ l e ↦ ?_
  have a := (data.pull l).get (i := fun i ↦ i.2) e
  refine (size.pull l).vector fun D r j ↦ ?_
  have v := a.pull r
  have first := v.len.all (R := fun i k ↦ A i.1.1 i.1.2 k ≠ 0 → i.2 ≤ k) ?_
  · have zero := ((v.entry j).eqQ (Run.zeroQ D)).iff fun _ ↦ Int.cast_eq_zero
    have sign := first.ite (Run.oneQ D) (Run.oneQ D).negQ
    refine (zero.ite (Run.zeroQ D) sign).congr fun i ↦ ?_
    simp only [orient,Matrix.of_apply]
    split_ifs <;> simp
  intro F p k
  have nz := (((v.pull p).entry k).eqQ (Run.zeroQ F)).neg
  exact (nz.imp ((j.pull p).le k)).iff fun _ ↦ by simp

/-- Keep the cleaned coefficients and the orientation on the same row labels. -/
theorem screenCode (size : SP E (fun i ↦ .idx (n i)))
    (data : SP E (fun i ↦ .integerMatrix (A i))) :
    SP E (fun i ↦ .integerMatrix (clean (A i))) ∧
      SP E (fun i ↦ .integerMatrix (orient (clean (A i)))) := by
  have filtered := cleanCode size data
  exact ⟨filtered, orientCode size filtered⟩

end GroupOptimization.DeltaModularIP.Shared.Gain.Reading.Core
