import GroupOptimization.DeltaModularIP.Shared.Lattice.Box
import GroupOptimization.DeltaModularIP.Shared.Normal.NormalizeCode
import GroupOptimization.Minimization.Selection

/-! # Addressing the consecutive blocks of the binary query

Both encoding and decoding use the explicit order of `Bits.enumerate`.
An offset is a sum of unary indices. The inverse lookup selects the
unique original coordinate whose half-open block contains the flat index.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Pricing

open GroupSFM GroupSFM.Machine Lattice.Bits

/-- Widths as small indices, as supplied by the proximity-window program. -/
abbrev widths {m : ℕ} (w : Fin m → ℕ) : Value := .vec m fun j ↦ .idx (w j)

section

variable {m : ℕ} (w : Fin m → ℕ)

def offset (j : Fin m) : ℕ := ∑ k : Fin j.val, max 1 (w (Fin.castLE j.isLt.le k))

theorem address (j : Fin m) (k : Fin (max 1 (w j))) :
    ((enumerate w).symm ⟨j, k⟩).val = offset w j + k.val := by
  change (finSigmaFinEquiv (n := fun i ↦ max 1 (w i)) ⟨j, k⟩).val = _
  rw [finSigmaFinEquiv_apply]
  rfl

theorem label_iff (t : Fin (total w)) (j : Fin m) :
    offset w j ≤ t.val ∧ t.val < offset w j + max 1 (w j) ↔ j = label w t := by
  constructor
  · rintro ⟨hl, hu⟩
    let k : Fin (max 1 (w j)) := ⟨t.val - offset w j, by omega⟩
    have e : (enumerate w).symm ⟨j, k⟩ = t := Fin.ext ((address w j k).trans
      (Nat.add_sub_of_le hl))
    rw [← e]
    simp [label]
  · rintro rfl
    have e := address w (enumerate w t).1 (enumerate w t).2
    rw [Sigma.eta, Equiv.symm_apply_apply] at e
    have h := (enumerate w t).2.isLt
    change offset w (enumerate w t).1 ≤ t.val ∧
      t.val < offset w (enumerate w t).1 + max 1 (w (enumerate w t).1)
    omega

end

variable {Ω : Type*} {E : Env Ω} {m : Ω → ℕ} {w : ∀ i, Fin (m i) → ℕ}

theorem blockCode {j : ∀ i, Fin (m i)}
    (hw : SP E (fun i ↦ widths (w i))) (hj : SP E (fun i ↦ .idx (j i).val)) :
    SP E (fun i ↦ .idx (max 1 (w i (j i)))) := by
  have b := hw.get (i := j) hj
  exact (((Run.one E).le b).iteIdx b (.one E)).congr fun _ ↦ by rw [max_def]

theorem totalCode (hw : SP E (fun i ↦ widths (w i))) :
    SP E (fun i ↦ .idx (total (w i))) :=
  hw.len.sumIdx fun _ l hj ↦ blockCode (hw.pull l) hj

theorem offsetCode {j : ∀ i, Fin (m i)}
    (hw : SP E (fun i ↦ widths (w i))) (hj : SP E (fun i ↦ .idx (j i).val)) :
    SP E (fun i ↦ .idx (offset (w i) (j i))) :=
  hj.sumIdx fun _ l hk ↦ blockCode (hw.pull l)
    (j := fun k : Steps (fun i ↦ (j i).val) ↦ Fin.castLE (j k.1).isLt.le k.2) hk

theorem addressCode {j : ∀ i, Fin (m i)} {k : ∀ i, Fin (max 1 (w i (j i)))}
    (hw : SP E (fun i ↦ widths (w i))) (hj : SP E (fun i ↦ .idx (j i).val))
    (hk : SP E (fun i ↦ .idx (k i).val)) :
    SP E (fun i ↦ .idx ((enumerate (w i)).symm ⟨j i, k i⟩).val) :=
  ((offsetCode hw hj).add hk).congr fun _ ↦ by rw [address]

theorem labelCode {t : ∀ i, Fin (total (w i))}
    (hw : SP E (fun i ↦ widths (w i))) (ht : SP E (fun i ↦ .idx (t i).val)) :
    SP E (fun i ↦ .idx (label (w i) (t i)).val) := by
  have ex (i) : ∃ j, j = label (w i) (t i) := ⟨_, rfl⟩
  have sel := hw.len.selectIndex (R := fun i j ↦ j = label (w i) (t i)) ex fun _ l hj ↦ by
    have b := offsetCode (hw.pull l) hj
    exact ((b.le (ht.pull l)).conj ((ht.pull l).lt (b.add (blockCode (hw.pull l) hj)))).iff
      fun i ↦ label_iff _ (t i.1) i.2
  exact sel.congr fun i ↦ by rw [pick_spec (ex i)]

end GroupOptimization.DeltaModularIP.Shared.Pricing

/-! # Writing a replicated equation-and-group query

The same address calculation applies to group indices, costs and matrix
entries. The bounds of the new variables depend only on the widths. No
coefficient is interpreted as an array length.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Pricing

open GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates TrimodularIP.Program
open Lattice.Bits

variable {Ω : Type*} {E : Env Ω}

section

variable {m : Ω → ℕ} {w : ∀ i, Fin (m i) → ℕ}

/-- Repeat a row of any machine values according to the consecutive blocks. -/
theorem repeatCode {f : ∀ i, Fin (m i) → Value}
    (hw : SP E (fun i ↦ widths (w i))) (h : SP E (fun i ↦ .vec (m i) (f i))) :
    SP E (fun i ↦ .vec (total (w i)) (f i ∘ label (w i))) :=
  (totalCode hw).vec fun _ l ht ↦ (h.pull l).get
    (i := fun t ↦ label (w t.1) t.2) (labelCode (hw.pull l) ht)

theorem pinCode (hw : SP E (fun i ↦ widths (w i))) :
    SP E (fun i ↦ .pair (.ends fun _ : Fin (total (w i)) ↦ some 0)
      (.ends fun j ↦ some (upper (w i) (label (w i) j)))) := by
  have hlo : SP E (fun i ↦ .ends fun _ : Fin (total (w i)) ↦ some 0) := by
    refine (totalCode hw).vec fun D _ _ ↦ ?_
    exact ((Run.yes D).both (.zeroQ D)).congr fun _ ↦ by simp [Value.endpoint]
  have hhi : SP E (fun i ↦ .ends fun j ↦ some (upper (w i) j)) := by
    refine hw.len.vec fun D l hj ↦ ?_
    have z := ((hw.pull l).get (i := fun j ↦ j.2) hj).eq (.zero D)
    exact ((Run.yes D).both (z.iteQ (.zeroQ D) (.oneQ D))).congr fun j ↦ by
      by_cases h : w j.1 j.2 = 0 <;> simp [Value.endpoint, upper, h]
  exact hlo.both (repeatCode hw hhi)

theorem totalAct (seed : Act E (fun _ ↦ Seed.seed true))
    (hw : Act E (fun i ↦ widths (w i))) :
    Act E (fun i ↦ .idx (total (w i))) :=
  mapAct seed hw fun _ h ↦ totalCode h

end

variable {J : Ω → Center.Data} {w : ∀ i, Fin (J i).n → ℕ}

theorem replicateCode (hw : SP E (fun i ↦ widths (w i))) (arg : SP E (fun i ↦ (J i).input)) :
    SP E (fun i ↦ (replicate (J i) (w i)).input) := by
  have lab := arg.fst.fst.both ((repeatCode hw arg.fst.snd.fst).both arg.fst.snd.snd)
  have mat : SP E (fun i ↦ .integerMatrix (replicate (J i) (w i)).sys.T) := by
    refine arg.snd.fst.len.vec fun _ l hj ↦ ?_
    exact repeatCode (hw.pull l) ((arg.snd.fst.pull l).get (i := fun j ↦ j.2) hj)
  have pin := pinCode hw
  have c := arg.snd.snd.snd.snd.snd
  have cost := (repeatCode hw c.fst).both (repeatCode hw c.snd)
  exact lab.both (mat.both (arg.snd.snd.fst.both (pin.fst.both (pin.snd.both cost))))

/-- Includes group-table copying, pins and both original cost arrays. -/
theorem replicateAct (seed : Act E (fun _ ↦ Seed.seed true))
    (hw : Act E (fun i ↦ widths (w i))) (arg : Act E (fun i ↦ (J i).input)) :
    Act E (fun i ↦ (replicate (J i) (w i)).input) :=
  mapAct seed (hw.pair arg) fun _ h ↦ replicateCode (J := J) h.fst h.snd

end GroupOptimization.DeltaModularIP.Shared.Pricing

/-! # Decoding binary answers by consecutive sums

The addresses agree with the query program. The answer dispatch follows
Paper II's `AnswerProjection.restore`, replacing the initial segment by
block sums. A correct answer never uses the unbounded branch, but the
program realizes the full function `Bits.recover`.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Pricing

open IP GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates TrimodularIP.Program
open Lattice.Bits

variable {Ω : Type*} {E : Env Ω} {m : Ω → ℕ} {w : ∀ i, Fin (m i) → ℕ}
    {y : ∀ i, Fin (total (w i)) → ℤ} {a : ∀ i, Answer (total (w i))}

/-- Tabulate each sum from its own block length and starting offset. -/
theorem collectCode (hw : SP E (fun i ↦ widths (w i)))
    (hy : SP E (fun i ↦ .integerVector (y i))) :
    SP E (fun i ↦ .integerVector (collect (w i) (y i))) := by
  refine hw.len.vec fun D l hj ↦ ?_
  simp only [collect, count, Function.comp_apply, Int.cast_sum]
  refine (blockCode (hw.pull l) hj).sumQ fun _ r hk ↦ ?_
  have pos := addressCode (hw.pull (r.trans l)) (hj.pull r) hk
  exact (hy.pull (r.trans l)).get (i := fun k ↦
    (enumerate (w k.1.1)).symm ⟨k.1.2, k.2⟩) pos

theorem collectAct (seed : Act E (fun _ ↦ Seed.seed true))
    (hw : Act E (fun i ↦ widths (w i))) (hy : Act E (fun i ↦ .integerVector (y i))) :
    Act E (fun i ↦ .integerVector (collect (w i) (y i))) :=
  mapAct seed (hw.pair hy) fun _ h ↦ collectCode h.fst h.snd

end GroupOptimization.DeltaModularIP.Shared.Pricing

/-! # Binary pricing budgets before and after weight compression

The group is encoded by indices. Its order contributes to the dimension
sum, while the matrix, demand and pins supply all numerical registers of
the nonobjective input.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Pricing

open GroupSFM GroupSFM.Machine RationalTape Matrix
open Lattice.Bits

variable {K : Center.Data} {Δ r W g : ℕ} {w : Fin K.n → ℕ}

theorem labelling_width {n : ℕ} (L : Labelling.{0} n) : L.input.width = 0 := by
  simp [Labelling.input, Value.fixedTable, Value.labels, Value.groupIndex, Value.width]

private theorem register_size {z : ℤ} {b : ℕ} (h : |z| ≤ (b : ℤ)) :
    ratSize (z : ℚ) ≤ b.size + 2 := by
  rw [← Int.natCast_natAbs, Int.ofNat_le] at h
  have := Nat.size_le_size h
  simp only [ratSize, Rat.num_intCast, Rat.den_intCast, Nat.size_one]
  omega

theorem BinaryBounds.box_width (h : BinaryBounds K) :
    (Value.pair (.ends K.sys.lower) (.ends K.sys.upper)).width ≤ 3 := by
  have he (j : Fin K.n) : (Value.endpoint (K.sys.lower j)).width ≤ 3 ∧
      (Value.endpoint (K.sys.upper j)).width ≤ 3 := by
    rcases h j with ⟨l, u⟩ | ⟨l, u⟩ | ⟨l, u⟩ <;> rw [l, u] <;> decide
  exact max_le (Finset.sup_le fun j _ ↦ (he j).1) (Finset.sup_le fun j _ ↦ (he j).2)

/-- All displayed matrix entries and demands are collected in one bound.
An empty equation system or empty vector needs no exceptional case. -/
theorem nonobjective_width (h : BinaryBounds K)
    (hT : ∀ i j, |K.sys.T i j| ≤ (Δ : ℤ)) (hb : ∀ i, |K.sys.b i| ≤ (r : ℤ)) :
    (nonobjective K).width ≤ max 1 (max Δ.size r.size) + 2 := by
  have ht : (Value.integerMatrix K.sys.T).width ≤ Δ.size + 2 :=
    Finset.sup_le fun i _ ↦ Value.rats_width fun j ↦ register_size (hT i j)
  have hd : (Value.integerVector K.sys.b).width ≤ r.size + 2 :=
    Value.rats_width fun i ↦ register_size (hb i)
  exact max_le ((labelling_width K.L).le.trans (Nat.zero_le _))
    (max_le (ht.trans (by omega)) (max_le (hd.trans (by omega)) (h.box_width.trans (by omega))))

theorem replicate_pins (K : Center.Data) (w : Fin K.n → ℕ) : BinaryBounds (replicate K w) := by
  intro j
  by_cases h : w (label w j) = 0
  · exact Or.inr (Or.inl ⟨rfl, by simp [replicate, upper, h]⟩)
  exact Or.inl ⟨rfl, by simp [replicate, upper, h]⟩

theorem replicate_width (w : Fin K.n → ℕ)
    (hT : ∀ i j, |K.sys.T i j| ≤ (Δ : ℤ)) (hb : ∀ i, |K.sys.b i| ≤ (r : ℤ)) :
    (nonobjective (replicate K w)).width ≤ max 1 (max Δ.size r.size) + 2 :=
  nonobjective_width (replicate_pins K w) (fun i j ↦ hT i (label w j)) hb

theorem replicate_size (hg : K.L.m ≤ g) (hw : ∀ j, w j ≤ W) :
    (replicate K w).size ≤ K.p + K.n * max 1 W + g :=
  Nat.add_le_add (Nat.add_le_add le_rfl (total_le hw)) hg

/-- For the shifted box the demand can be bounded by the distance to a
rational point in the kernel. In particular this works before knowing if
the box contains an integral solution. -/
theorem shifted_demand {p n : ℕ} {H : Matrix (Fin p) (Fin n) ℤ}
    {y : Fin n → ℚ} {ℓ : Fin n → ℤ}
    (hH : ∀ i j, |H i j| ≤ (Δ : ℤ)) (hy : overQ H *ᵥ y = 0)
    (hℓ : ∀ j, |y j - ℓ j| ≤ (r : ℚ)) (i : Fin p) :
    |(-(H *ᵥ ℓ)) i| ≤ ((n * Δ * r : ℕ) : ℤ) := by
  let z := fun j ↦ (ℓ j : ℚ)
  have he : overQ H *ᵥ (y - z) = fun j ↦ ((-(H *ᵥ ℓ)) j : ℚ) := by
    rw [mulVec_sub, hy, zero_sub]
    ext j
    rw [Pi.neg_apply, Pi.neg_apply, Int.cast_neg]
    exact congrArg Neg.neg ((Int.castRingHom ℚ).map_mulVec H ℓ j).symm
  have h : |(overQ H *ᵥ (y - z)) i| ≤ ((n * Δ * r : ℕ) : ℚ) := by
    rw [Matrix.mulVec, dotProduct]
    calc
      _ ≤ ∑ j, |overQ H i j * (y - z) j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin n, (Δ : ℚ) * r := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [abs_mul]
        have t : |overQ H i j| ≤ (Δ : ℚ) := by
          change |(H i j : ℚ)| ≤ _
          exact_mod_cast hH i j
        exact mul_le_mul t (hℓ j) (abs_nonneg _) (Nat.cast_nonneg _)
      _ = _ := by simp [mul_assoc]
  rw [he] at h
  dsimp only at h
  exact_mod_cast h

/-- Width budgets for the original equation data can be in bits. Only
the numbers of rows, labels, copies per label and group elements are
charged by their values. -/
theorem replicateTime {Ω : Type*} {J : Ω → Center.Data} {N W g Δ r : Ω → ℕ}
    {w : ∀ i, Fin (J i).n → ℕ}
    (hp : Time N (fun i ↦ (J i).p)) (hn : Time N (fun i ↦ (J i).n))
    (hW : Time N W) (hg : Time N g)
    (hΔ : Time N (fun i ↦ (Δ i).size)) (hr : Time N (fun i ↦ (r i).size))
    (hw : ∀ i j, w i j ≤ W i) (ho : ∀ i, (J i).L.m ≤ g i)
    (hT : ∀ i j k, |(J i).sys.T j k| ≤ (Δ i : ℤ)) (hb : ∀ i j, |(J i).sys.b j| ≤ (r i : ℤ)) :
    Time N (fun i ↦ (replicate (J i) (w i)).size + (nonobjective (replicate (J i) (w i))).width) :=
  (((hp.add (hn.mul ((Small.const 1).max hW))).add hg).add
    (((Small.const 1).max (hΔ.max hr)).add (.const 2))).mono fun i ↦
      Nat.add_le_add (replicate_size (ho i) (hw i)) (replicate_width (w i) (hT i) (hb i))

end GroupOptimization.DeltaModularIP.Shared.Pricing

/-! # Charging the single short pricing query

The dispatch follows the argument in `TrimodularIP.SingleCall.Once.byMeasured`.
The bound on both dimensions and register width of an active question is
needed before applying the binary-time solver. All computations here run on
Paper II's integer machine.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Pricing

open GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates TrimodularIP.Program
open scoped Classical

variable {D g a Δ : ℕ}

/-- Execute the inner solver only on the active branch. The other branch
passes the no-result marker through unchanged. -/
theorem BinarySolverAt.answer {Ω : Type} {E : Env Ω} {b : Ω → ℕ}
    {Q : Ω → Option Center.Data} (solve : BinarySolverAt D g a)
    (hq : Act E (fun i ↦ message (Q i))) (hb : Time E.N b)
    (hfit : ∀ i, fits D g a (b i) (Q i)) :
    Computes E (fun i ↦ reply (Q i)) := by
  let C := fun i ↦ ∃ J, Q i = some J
  let payload := fun i ↦ match Q i with
    | none => Value.bit false
    | some J => J.input
  have data : Act E (fun i ↦ .pair (.bit (decide (C i))) (payload i)) := by
    refine actCongr hq fun i ↦ ?_
    cases he : Q i <;> simp [C,payload,he,message,noResult,withResult]
  refine branchAct (C := C) data.fst ?_ ?_
  · choose J hJ using fun i : {i // C i} ↦ show ∃ J, Q i.val = some J from i.property
    have valid (i : {i // C i}) : fits D g a (b i.val) (some (J i)) :=
      hJ i ▸ hfit i.val
    have input : Act (E.on C) (fun i ↦ (J i).input) := by
      refine actCongr (actOn data.snd C) fun i ↦ ?_
      simp [payload,hJ i]
    have dim : Time (E.on C).N (fun i ↦ (J i).size + (J i).input.width) :=
      (hb.pull Subtype.val).mono fun i ↦ (valid i).2
    obtain ⟨p,d,e,run⟩ := solve
    obtain ⟨v,hv,ok⟩ := subroutine input dim fun i ↦ run (J i) (valid i).1
    refine ⟨v,hv,fun i ↦ ?_⟩
    change reply (Q i.val) (v i)
    rw [hJ i]
    exact ok i
  · refine ⟨_,actOn hq (fun i ↦ ¬ C i),fun i ↦ ?_⟩
    change reply (Q i.val) (message (Q i.val))
    cases he : Q i.val with
    | none => rfl
    | some J => exact (i.property ⟨J,he⟩).elim

/-- The outer running time does not depend on the width of the original
input. In particular the continuation cannot inspect a free oracle reply. -/
theorem ShortReductionAt.compose (reduction : ShortReductionAt Δ a)
    (solve : BinarySolverAt Δ Δ a) : DistanceSolverAt Δ a := by
  obtain ⟨pre,post,d,e,d',e',k,run⟩ := reduction
  apply Program.finish
  intro Ω E I arg valid
  choose Q fitsQ before after using fun i ↦ run (I i) (valid i).1 (valid i).2
  have dim := (indexBound arg.fst.len).add (indexBound arg.snd.snd.len)
  obtain ⟨u,hu,he⟩ := subroutine arg dim before
  have data := actCongr hu he
  obtain ⟨v,hv,hv'⟩ := solve.answer (Q := Q) data ((dim.add (.const 2)).pow k) fitsQ
  exact subroutine (arg.pair hv) dim fun i ↦ after i _ (hv' i)

/-- Only the diagonal choice D = g = Δ of the two upper bounds is used. -/
theorem distanceSolver_of_binary (reduction : (
    open Polyhedra IP in
    ∀ Δ : ℕ, 1 ≤ Δ → ∀ a : ℕ, ShortReductionAt Δ a))
    (solve : BinarySolver) : DistanceSolver :=
  fun D hD a ↦ (reduction D hD a).compose (solve D D hD hD a)

end GroupOptimization.DeltaModularIP.Shared.Pricing

/-!
# The small-input solver and its budget

A call made on a bounded matrix and demand can use the width of all
its registers after compression. Its entire time is bounded by a
polynomial in the outer dimension parameter.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Pricing

open GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates TrimodularIP.Program

variable {D g a : ℕ} {Ω : Type*} {E : Env Ω} {J : Ω → Center.Data}

theorem BinarySolverAt.narrow (solve : BinarySolverAt D g a) : NarrowAt D g a := by
  obtain ⟨q,d,e,run⟩ := solve
  exact fun _ ↦ ⟨q,d,e,fun K h _ ↦ run K h⟩

theorem StrongAt.binary (solve : StrongAt D g a) : BinarySolverAt D g a := by
  obtain ⟨q,d,e,run⟩ := solve
  refine ⟨q,d,e,fun K h ↦ ?_⟩
  obtain ⟨t,x,exec,calls,time,bits,ok⟩ := run K h
  refine ⟨t,x,exec,calls,time.trans (Nat.mul_le_mul_left 1 ?_),
    bits.trans (Nat.mul_le_mul_left 1 ?_),ok⟩
  · exact Nat.pow_le_pow_left (by omega) _
  exact Nat.pow_le_pow_left (by omega) _

theorem shortBudget {N : Ω → ℕ} (size : Time N (fun i ↦ (J i).size))
    (ok : ∀ i, Eligible D g a (J i))
    (entries : ∀ i r j, |(J i).sys.T r j| ≤ ((D.factorial * D : ℕ) : ℤ))
    (demands : ∀ i r, |(J i).sys.b r| ≤ (((J i).n * (D.factorial * D) : ℕ) : ℤ)) :
    Time N (fun i ↦ (compress (J i)).size + (compress (J i)).input.width) := by
  have hn : Time N (fun i ↦ (J i).n) :=
    size.mono fun i ↦ by unfold Center.Data.size; omega
  have hw := (hn.mul (.const (D.factorial * D))).mono fun _ ↦ Nat.size_le_self _
  refine compressTime (J := J) ((size.add (((Small.const 1).max
    ((Small.const (D.factorial * D).size).max hw)).add (.const 2))).mono fun i ↦ ?_)
  exact Nat.add_le_add_left (nonobjective_width (ok i).pins (entries i) (demands i)) _

theorem NarrowAt.call (solve : NarrowAt D g a)
    (arg : Act E (fun i ↦ (J i).input)) (size : Time E.N (fun i ↦ (J i).size))
    (ok : ∀ i, Eligible D g a (J i))
    (entries : ∀ i r j, |(J i).sys.T r j| ≤ ((D.factorial * D : ℕ) : ℤ))
    (demands : ∀ i r, |(J i).sys.b r| ≤ (((J i).n * (D.factorial * D) : ℕ) : ℤ)) :
    Computes E fun i out ↦ ∃ z, out = .ipAnswer z ∧ (J i).problem.Correct z := by
  obtain ⟨k, price⟩ := compressedCostBound
  obtain ⟨q,d,e,run⟩ := solve k
  have time := shortBudget size ok entries demands
  obtain ⟨v,hv,reply⟩ := subroutine (compressAct (J := J) arg) time
    fun i ↦ run (compress (J i)) (ok i).compress ⟨entries i, demands i, price (J i)⟩
  refine ⟨v,hv,fun i ↦ ?_⟩
  obtain ⟨z,eq,hz⟩ := reply i
  exact ⟨z,eq,(correct_compress (ok i) z).mp hz⟩

end GroupOptimization.DeltaModularIP.Shared.Pricing

/-!
# A strongly polynomial algorithm from pricing short inputs

The demand test is made before calling the solver. On its positive
branch both the equations and the prices can be shortened independently.
On its negative branch there is no query.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Pricing

open GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates TrimodularIP.Program
open scoped Classical

variable {D g a : ℕ}

theorem NarrowAt.execute (solve : NarrowAt D g a) {Ω : Type*} {E : Env Ω}
    {J : Ω → Center.Data} (arg : Act E (fun i ↦ (J i).input))
    (size : Time E.N (fun i ↦ (J i).size)) (ok : ∀ i, Eligible D g a (J i)) :
    Computes E fun i out ↦ ∃ z, out = .ipAnswer z ∧ (J i).problem.Correct z := by
  have prep := Normal.prepareAct (J := J) arg ok
  let C := fun i ↦ Normal.Ready (ok i)
  refine branchAct (C := C) prep.fst ?_ ?_
  · let T := fun i : {i // C i} ↦ Normal.data (ok i.val)
    obtain ⟨v,hv,res⟩ := solve.call (J := T) (actOn prep.snd C) (size.pull Subtype.val)
      (fun i ↦ Normal.eligible (ok i.val)) (fun i ↦ Normal.bound (ok i.val))
      (fun i r ↦ (i.property r).2)
    refine ⟨v,hv,fun i ↦ ?_⟩
    obtain ⟨z,eq,hz⟩ := res i
    exact ⟨z,eq,(Normal.correct (ok i.val) i.property z).mp hz⟩
  have no := (actOn arg.snd.fst.len (fun i ↦ ¬ C i)).bool false
  exact ⟨_,no.pair no,fun i ↦ ⟨.infeasible,rfl,Normal.infeasible (ok i.val) i.property⟩⟩

theorem NarrowAt.strong (solve : NarrowAt D g a) : StrongAt D g a := by
  let Ω := {J : Center.Data // Eligible D g a J}
  let J : Ω → Center.Data := Subtype.val
  let N := fun i ↦ (J i).size
  let src := fun i ↦ (J i).input
  have words : Time N (fun i ↦ (src i).words) := centerInputWords.pull J
  let E := make N src words
  have arg : Act E src := Act.arg _ rfl
  obtain ⟨_,out,ok⟩ := NarrowAt.execute (Ω := Ω) (E := E) (J := J) solve arg
    (show Time N N from Small.base) (fun i : Ω ↦ i.property)
  obtain ⟨q,d,e,run⟩ := Act.finish (N := N) (src := src) (h := words)
    (accept := fun i out ↦ ∃ z, out = .ipAnswer z ∧ (J i).problem.Correct z) out ok
  exact ⟨q,d,e,fun K h ↦ run ⟨K,h⟩⟩

theorem pricingEquivalence :
    ∀ D g a, (BinarySolverAt D g a ↔ NarrowAt D g a) ∧ (NarrowAt D g a ↔ StrongAt D g a) :=
  fun _ _ _ ↦ ⟨⟨BinarySolverAt.narrow, fun h ↦ h.strong.binary⟩,
    ⟨NarrowAt.strong, fun h ↦ h.binary.narrow⟩⟩

end GroupOptimization.DeltaModularIP.Shared.Pricing

/-! # The equation interface of Paper II with an explicit comparison

Only the comparison matrix is appended to the usual input. There is
no additional seed. The price is given by the usual fraction arrays
with unit denominators. No bound is imposed on its numerators.
-/


/-! # Translating binary equation instances to comparison requests

The binary bounds make both endpoints finite. The comparison problem
uses their integer values and the original cost numerators. The integral
price hypothesis allows us to restore the original optimality condition.
-/


/-! # Charging the comparison to the original equation instance

Row independence limits the number of extra rows. Total unimodularity
bounds each extra register by three bits. The other large registers
appear verbatim in the original input.
-/


/-! # Executing guided pricing without a supplied seed

On the nonempty branch the first cost denominator provides the unit.
For an empty objective we call the cap-one program on the original
equation instance, without evaluating any endpoint or price.
-/


/-! # Replicating the comparison and calling the guided solver

The guide and equation matrices share the block address calculation.
The caller supplies the bound on the replicated equation instance and
receives its ordinary pricing reply.
-/

