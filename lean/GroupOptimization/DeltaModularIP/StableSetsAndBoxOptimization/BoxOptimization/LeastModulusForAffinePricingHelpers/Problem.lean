import GroupOptimization.DeltaModularIP.StableSetsAndBoxOptimization.BoxOptimization.RefinedProfitRadix

noncomputable section

namespace GroupOptimization.DeltaModularIP.StableBox

open Matrix Module GroupSFM.Machine ResiduePatterns
open Polyhedra (intVec ratVec)
open Circuits (realMat)
open scoped Classical Pointwise

variable {n m t k g ν : ℕ} {E G : Type}

open Shared.splittingFromLongestPartitions_aux_Proof
open private largeWidthForcesMarkedPacking_aux_Proof.largeWidthForcesMarkedPacking_aux_max
  splittingFromLongestPartitions_aux_bound splittingAndRounding_aux_kernel
  from GroupOptimization.DeltaModularIP.StableSetsAndBoxOptimization.Common

open ProgramBounds (Fast Solves)

/-- Proposition 18.5 and Appendix A. Bound the words of each value held during the search.
The relation `visit` contains the initial invocation and is closed under every subprogram
invoked for any legal replies. Check both arguments and results, even those later discarded.
Expanding composite code exposes its internal values. A counted loop reaches its next body
input after any legal prefix of iterations. An index i uses i + 1 words even inside a vector. -/
def PricingWordBound (call : Value → Cost → Value → Prop) (program : Program) (input : Value)
    (limit : ℕ) : Prop :=
  let run := fun p x y ↦ ∃ ops, PricingOperations call p x ops y
  ∃ visit : Program → Value → Prop, visit program input ∧
    ∀ p x, visit p x → x.words ≤ limit ∧ (∀ y, run p x y → y.words ≤ limit) ∧
      match p with
      | .code c => ∀ q, pricingControl c = some q → visit q x
      | .pair a b => visit a x ∧ visit b x
      | .comp a b => visit a x ∧ ∀ y, run a x y → visit b y
      | .branch test a b =>
          visit test x ∧ ∀ d : Bool, run test x (.bit d) → visit (if d then a else b) x
      | .tab count body =>
          visit count x ∧ ∀ n, run count x (.idx n) → ∀ i < n, visit body (.pair x (.idx i))
      | .loop count init body =>
          visit count x ∧ visit init x ∧ ∀ n, run count x (.idx n) →
            ∀ i < n, ∀ y : ℕ → Value, run init x (y 0) →
              (∀ j < i, run body (.pair x (.pair (.idx j) (y j))) (y (j + 1))) →
              visit body (.pair x (.pair (.idx i) (y i)))
      | .whileLoop test body =>
          visit test x ∧ (run test x (.bit true) →
            visit body x ∧ ∀ y, run body x y → visit (.whileLoop test body) y)

namespace leastModulusForAffinePricing_aux_work

private def straight : Program → Prop
  | .code _ => True
  | .pair p q | .comp p q | .tab p q => straight p ∧ straight q
  | .branch p q r | .loop p q r => straight p ∧ straight q ∧ straight r
  | .whileLoop _ _ => False

private theorem expand {p q x a y} (h : IExec p x a y) (e : pricingControl p = some q) :
    straight q ∧ q.Exec x a y := by
  cases h with
  | rational h =>
    cases h with
    | prim | ask => cases e
    | pair l r => cases e; exact ⟨⟨trivial,trivial⟩,.pair (.code (.rational l)) (.code (.rational r))⟩
    | comp l r => cases e; exact ⟨⟨trivial,trivial⟩,.comp (.code (.rational l)) (.code (.rational r))⟩
    | branchT l r => cases e; exact ⟨⟨trivial,trivial,trivial⟩,.branchT (.code (.rational l)) (.code (.rational r))⟩
    | branchF l r => cases e; exact ⟨⟨trivial,trivial,trivial⟩,.branchF (.code (.rational l)) (.code (.rational r))⟩
    | tab l r => cases e; exact ⟨⟨trivial,trivial⟩,.tab (.code (.rational l)) (fun i ↦ .code (.rational (r i)))⟩
    | loop l r s => cases e; exact ⟨⟨trivial,trivial,trivial⟩,
        .loop (.code (.rational l)) (.code (.rational r)) (fun i ↦ .code (.rational (s i)))⟩
  | divide => cases e
  | pair l r => cases e; exact ⟨⟨trivial,trivial⟩,.pair (.code l) (.code r)⟩
  | comp l r => cases e; exact ⟨⟨trivial,trivial⟩,.comp (.code l) (.code r)⟩
  | branchT l r => cases e; exact ⟨⟨trivial,trivial,trivial⟩,.branchT (.code l) (.code r)⟩
  | branchF l r => cases e; exact ⟨⟨trivial,trivial,trivial⟩,.branchF (.code l) (.code r)⟩
  | tab l r => cases e; exact ⟨⟨trivial,trivial⟩,.tab (.code l) (fun i ↦ .code (r i))⟩
  | loop l r s => cases e; exact ⟨⟨trivial,trivial,trivial⟩,.loop (.code l) (.code r)
      (fun i ↦ .code (s i))⟩

private theorem instruction {p x a y t z} (run : Interface.Operations (.code p) x a y)
    (he : IExec p x t z) : a ≤ t.time ∧ y = z := by
  cases run with
  | prim r =>
    obtain ⟨rfl,rfl⟩ := (IExec.rational (.prim r)).deterministic he
    exact ⟨by simp only [Cost.step]; exact Nat.one_le_pow _ _ (Nat.succ_pos _),rfl⟩
  | divide r =>
    obtain ⟨rfl,rfl⟩ := r.deterministic he
    cases r
    exact ⟨by simp only [Cost.step]; exact Nat.one_le_pow _ _ (Nat.succ_pos _),rfl⟩

variable {call : Value → Cost → Value → Prop}

/-- In a deterministic block every arithmetic instruction is covered by
the ordinary word charge, even after expanding nested integer code. -/
private theorem compare {mode p x a y} (ops : OperationCount mode p x a y) :
    ∀ {t z}, straight p → p.Exec x t z → a ≤ t.time ∧ y = z := by
  induction ops with
  | prim run =>
    intro t z _ he
    cases he with | code h => exact instruction (.prim run) h
  | divide run =>
    intro t z _ he
    cases he with | code h => exact instruction (.divide run) h
  | instruction _ ih => exact ih
  | ask =>
    intro t z _ he
    cases he with | code h =>
      cases h with | rational r =>
        cases r with | ask bad _ => exact False.elim bad
  | control e _ ih =>
    intro t z _ he
    cases he with | code h =>
      exact ih (expand h e).1 (expand h e).2
  | pair _ _ ih jh =>
    intro t z hp he
    cases he with | pair l r =>
      obtain ⟨a,rfl⟩ := ih hp.1 l
      obtain ⟨b,rfl⟩ := jh hp.2 r
      exact ⟨by simp only [Cost.pair,Cost.join]; omega,rfl⟩
  | comp _ _ ih jh =>
    intro t z hp he
    cases he with | comp l r =>
      obtain ⟨a,rfl⟩ := ih hp.1 l
      obtain ⟨b,rfl⟩ := jh hp.2 r
      exact ⟨by simp only [Cost.join]; omega,rfl⟩
  | branch _ _ ih jh =>
    intro t z hp he
    cases he with
    | branchT l r =>
      obtain ⟨a,eq⟩ := ih hp.1 l
      cases eq
      obtain ⟨b,rfl⟩ := jh hp.2.1 r
      exact ⟨by simp only [Cost.join]; omega,rfl⟩
    | branchF l r =>
      obtain ⟨a,eq⟩ := ih hp.1 l
      cases eq
      obtain ⟨b,rfl⟩ := jh hp.2.2 r
      exact ⟨by simp only [Cost.join]; omega,rfl⟩
  | tab _ _ ih jh =>
    intro t z hp he
    cases he with | tab l r =>
      obtain ⟨a,eq⟩ := ih hp.1 l
      cases eq
      cases funext fun i ↦ (jh i hp.2 (r i)).2
      have b := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ (jh i hp.2 (r i)).1
      exact ⟨by simp only [Cost.join,Cost.many]; omega,rfl⟩
  | @loop _ p q r x n a b y c _ _ _ ih jh kh =>
    intro t z hp he
    cases he with | @loop _ _ _ _ _ _ m d w l u v =>
      obtain ⟨a',eq⟩ := ih hp.1 l
      cases eq
      obtain ⟨b',e⟩ := jh hp.2.1 u
      have rows : ∀ i ≤ n, y i = w i := by
        intro i hi
        induction i with
        | zero => exact e
        | succ i h =>
          have hv := v ⟨i,hi⟩
          simp only [← h (by omega)] at hv
          exact (kh ⟨i,hi⟩ hp.2.2 hv).2
      have hc : ∑ i, c i ≤ ∑ i, (d i).time := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hv := v i
        rw [← rows i i.isLt.le] at hv
        exact (kh i hp.2.2 hv).1
      exact ⟨by simp only [Cost.join,Cost.many]; omega,rows n le_rfl⟩
  | stop | step => exact fun h ↦ False.elim h

theorem code {p x t z a y} (h : IExec p x t z)
    (ops : PricingOperations call (.code p) x a y) : a ≤ t.time ∧ y = z :=
  compare ops trivial (.code h)

def realized (call : Value → Cost → Value → Prop) (p : Program) (x y : Value) :=
  ∃ a, PricingOperations call p x a y

/-- A bound on the size of each argument and result, even across all the
possible prefixes of a computation with nondeterministic replies. -/
inductive Visit (call : Value → Cost → Value → Prop) (L : ℕ) : Program → Value → Prop
  | pure {p x t z} (hp : straight p) (run : p.Exec x t z) (le : t.time ≤ L) : Visit call L p x
  | request {x : Value} (small : x.words ≤ L) (out : ∀ t y, call x t y → y.words ≤ L) :
      Visit call L (.code (.rational .ask)) x
  | seq {p q x} (first : Visit call L p x)
      (next : ∀ y, realized call p x y → Visit call L q y) : Visit call L (.comp p q) x
  | fork {p q x} (left : Visit call L p x) (right : Visit call L q x)
      (out : ∀ y z, realized call p x y → realized call q x z → (Value.pair y z).words ≤ L) :
      Visit call L (.pair p q) x
  | cond {p q r x} (test : Visit call L p x)
      (body : ∀ d : Bool, realized call p x (.bit d) → Visit call L (if d then q else r) x) :
      Visit call L (.branch p q r) x
  | again {p q x} (test : Visit call L p x)
      (body : realized call p x (.bit true) → Visit call L q x)
      (rest : realized call p x (.bit true) → ∀ y, realized call q x y →
        Visit call L (.whileLoop p q) y) : Visit call L (.whileLoop p q) x

variable {L : ℕ}

theorem Visit.det {p x a y} (h : IExec p x a y) (le : a.time ≤ L) :
    Visit call L (.code p) x := .pure trivial (.code h) le

private theorem Visit.bounds {p x} (h : Visit call L p x) :
    x.words ≤ L ∧ ∀ y, realized call p x y → y.words ≤ L := by
  induction h with
  | pure hp exec le =>
    have sz := ProgramBounds.execSize exec
    refine ⟨sz.1.trans le,?_⟩
    rintro y ⟨a,op⟩
    rw [(compare op hp exec).2]
    exact sz.2.2.1.trans le
  | request small out =>
    refine ⟨small,?_⟩
    rintro y ⟨a,op⟩
    cases op with
    | instruction h => cases h
    | control e _ => cases e
    | ask r => exact out _ _ r
  | seq _ _ ih jh =>
    refine ⟨ih.1,?_⟩
    rintro y ⟨a,op⟩
    cases op with | comp l r => exact (jh _ ⟨_,l⟩).2 _ ⟨_,r⟩
  | fork _ _ out ih _ =>
    refine ⟨ih.1,?_⟩
    rintro y ⟨a,op⟩
    cases op with | pair l r => exact out _ _ ⟨_,l⟩ ⟨_,r⟩
  | cond _ _ ih jh =>
    refine ⟨ih.1,?_⟩
    rintro y ⟨a,op⟩
    cases op with | branch l r => exact (jh _ ⟨_,l⟩).2 _ ⟨_,r⟩
  | again _ _ _ ih _ kh =>
    refine ⟨ih.1,?_⟩
    rintro y ⟨a,op⟩
    cases op with
    | stop _ => exact ih.1
    | step l r rem => exact (kh ⟨_,l⟩ _ ⟨_,r⟩).2 _ ⟨_,rem⟩

theorem Visit.sound {p x} (h : Visit call L p x) :
    PricingWordBound call p x L := by
  refine ⟨Visit call L,h,fun q y v ↦ ⟨v.bounds.1,v.bounds.2,?_⟩⟩
  cases v with
  | request => intro _ e; cases e
  | fork l r _ => exact ⟨l,r⟩
  | seq a b => exact ⟨a,b⟩
  | cond a b => exact ⟨a,b⟩
  | again a b c => exact ⟨a,fun h ↦ ⟨b h,c h⟩⟩
  | pure hp exec le =>
    cases exec with
    | code h =>
      intro q e
      exact .pure (expand h e).1 (expand h e).2 le
    | pair l r =>
      simp only [Cost.pair,Cost.join] at le
      exact ⟨.pure hp.1 l (by omega),.pure hp.2 r (by omega)⟩
    | comp l r =>
      simp only [Cost.join] at le
      refine ⟨.pure hp.1 l (by omega),?_⟩
      rintro z ⟨_,op⟩
      rw [(compare op hp.1 l).2]
      exact .pure hp.2 r (by omega)
    | branchT l r =>
      simp only [Cost.join] at le
      refine ⟨.pure hp.1 l (by omega),?_⟩
      rintro d ⟨_,op⟩
      cases (compare op hp.1 l).2
      exact .pure hp.2.1 r (by omega)
    | branchF l r =>
      simp only [Cost.join] at le
      refine ⟨.pure hp.1 l (by omega),?_⟩
      rintro d ⟨_,op⟩
      cases (compare op hp.1 l).2
      exact .pure hp.2.2 r (by omega)
    | @tab _ _ _ _ _ b _ l r =>
      simp only [Cost.join] at le
      refine ⟨.pure hp.1 l (by omega),?_⟩
      rintro n ⟨_,op⟩ i hi
      cases (compare op hp.1 l).2
      exact .pure hp.2 (r ⟨i,hi⟩) ((Cost.many_le (a := b) ⟨i,hi⟩).1.trans (by omega))
    | @loop _ _ _ _ _ _ _ b w l r t =>
      simp only [Cost.join] at le
      refine ⟨.pure hp.1 l (by omega),.pure hp.2.1 r (by omega),?_⟩
      rintro n ⟨_,op⟩ i hi z ⟨_,init⟩ steps
      cases (compare op hp.1 l).2
      have same : ∀ j ≤ i, z j = w j := by
        intro j hj
        induction j with
        | zero => exact (compare init hp.2.1 r).2
        | succ j ih =>
          obtain ⟨_,a⟩ := steps j hj
          rw [ih (by omega)] at a
          exact (compare a hp.2.2 (t ⟨j,by omega⟩)).2
      rw [same i le_rfl]
      exact .pure hp.2.2 (t ⟨i,hi⟩) ((Cost.many_le (a := b) ⟨i,hi⟩).1.trans (by omega))
    | whileLoop => exact False.elim hp

end leastModulusForAffinePricing_aux_work

namespace leastModulusForAffinePricing_aux_data

open Finset GroupConstrainedIP Shared

/-- A separating multiplier fails to exist only if a normalized nonnegative
combination of the inequalities has negative right side and zero left side. -/
private theorem leastModulusForAffinePricing_aux_separate (A : Matrix (Fin m) (Fin k) ℤ)
    (b : Fin m → ℤ) (mix : ∀ w : Fin m → ℝ, 0 ≤ w → ∑ i, w i = 1 →
      (∀ j, ∑ i, w i * (A i j : ℝ) = 0) → 0 ≤ ∑ i, w i * (b i : ℝ)) :
    ∃ q : Fin k → ℚ, overQ A *ᵥ q ≤ intVec ℚ b := by
  let B := univ.sup fun i ↦ univ.sup fun j ↦ (A i j).natAbs.size
  have bd (i j) : (A i j).natAbs.size ≤ B :=
    (Finset.le_sup (f := fun j ↦ (A i j).natAbs.size) (mem_univ j)).trans
      (Finset.le_sup (f := fun i ↦ univ.sup fun j ↦ (A i j).natAbs.size) (mem_univ i))
  obtain ⟨_,_,_,lp⟩ := linearProgramming
  obtain ⟨_,_,_,_,_,_,ans⟩ := lp m k B A (Gain.PriceLP.rhs b) (Gain.PriceLP.rhs 0) bd
  rw [Gain.PriceLP.rhs_val, Gain.PriceLP.rhs_val] at ans
  rcases ans with ⟨v,_,pos,vanish,neg⟩|⟨x,_,_,pr,_⟩|⟨x,_,_,pr,_⟩
  · let y := fun i ↦ (v.val i : ℝ)
    have nn (i) : 0 ≤ y i := by
      unfold y
      exact_mod_cast (show 0 ≤ v.val i from pos i)
    have hn : ∑ i, y i * (b i : ℝ) < 0 := by
      have h : ((intVec ℚ b ⬝ᵥ v.val : ℚ) : ℝ) < 0 := by exact_mod_cast neg
      simpa [dotProduct,intVec,y,mul_comm] using h
    let s := ∑ i, y i
    have hs : 0 < s := by
      by_contra! h
      have zero (i) : y i = 0 :=
        le_antisymm ((single_le_sum (fun j _ ↦ nn j) (mem_univ i)).trans h) (nn i)
      simp [zero] at hn
    have wt (j) : ∑ i, y i * (A i j : ℝ) = 0 := by
      have h := congrArg (fun t : ℚ ↦ (t : ℝ)) (congrFun vanish j)
      simpa [overQ,mulVec,dotProduct,y,mul_comm] using h
    have bad := mix (fun i ↦ y i / s) (fun i ↦ div_nonneg (nn i) hs.le)
      (by rw [← Finset.sum_div]; exact div_self hs.ne') (fun j ↦ by
        simp only [div_mul_eq_mul_div,← Finset.sum_div,wt,zero_div])
    simp only [div_mul_eq_mul_div,← Finset.sum_div] at bad
    exact (not_lt_of_ge bad (div_neg_of_neg_of_pos hn hs)).elim
  · exact ⟨x.val,pr⟩
  · exact ⟨x.val,pr⟩

private theorem leastModulusForAffinePricing_aux_exists
    {X : Set (Fin n → ℤ)} (finite : X.Finite)
    {F : Matrix (Fin k) (Fin n) ℤ} {t : Fin k → ℤ} {M : ℕ} {a : (Fin n → ℤ) → ℤ}
    (mix : ExactMixtures X F t a M) :
    ∃ z q, ExactPriceCertificate X F t a M z q := by
  have fx : (exactSlice X F t).Finite := finite.subset fun _ h ↦ h.1
  obtain ⟨z,hz⟩ := ((fx.image a).insert 0).exists_maximalFor id _
    ⟨0,Set.mem_insert ..⟩
  have upper {b} (hb : b ∈ insert 0 (a '' exactSlice X F t)) : b ≤ z :=
    le_of_not_gt (fun h ↦ (not_le_of_gt h) (hz.2 hb h.le))
  have fm : (atModulus X F t M).Finite := finite.subset fun _ h ↦ h.1
  let := fm.fintype
  let e := (Fintype.equivFin (atModulus X F t M)).symm
  let x := fun i ↦ (e i).val
  let A := Matrix.of (fun i j ↦ t j - (F *ᵥ x i) j)
  let b := fun i ↦ z - a (x i)
  have dual (w : Fin (Fintype.card (atModulus X F t M)) → ℝ) (pos : 0 ≤ w)
      (total : ∑ i, w i = 1) (zero : ∀ j, ∑ i, w i * (A i j : ℝ) = 0) :
      0 ≤ ∑ i, w i * (b i : ℝ) := by
    have level : ∑ i, w i • intVec ℝ (F *ᵥ x i) = intVec ℝ t := by
      ext j
      have eq := zero j
      simp only [A, of_apply, Int.cast_sub,mul_sub,sum_sub_distrib,
        ← Finset.sum_mul,total,one_mul,sub_eq_zero] at eq
      simpa [Finset.sum_apply,intVec] using eq.symm
    obtain ⟨y,hy,le⟩ := mix x w ⟨fun i ↦ ⟨(e i).property,pos i⟩,total,level⟩
    have h : a y ≤ z := upper (Set.mem_insert_of_mem _ ⟨_,hy,rfl⟩)
    simp only [b,Int.cast_sub,mul_sub,sum_sub_distrib,← Finset.sum_mul,total,one_mul]
    exact sub_nonneg.mpr (le.trans (by exact_mod_cast h))
  obtain ⟨q,hq⟩ := leastModulusForAffinePricing_aux_separate A b dual
  refine ⟨(z : ℚ),q,by exact_mod_cast (show 0 ≤ z from upper (Set.mem_insert ..)),?_,?_⟩
  · intro y hy
    obtain ⟨i,hi⟩ := e.surjective ⟨y,hy⟩
    have eq : x i = y := congrArg Subtype.val hi
    have price : (overQ A *ᵥ q) i = -(q ⬝ᵥ intVec ℚ (F *ᵥ y - t)) := by
      simp only [overQ,mulVec,dotProduct,map_apply,Int.coe_castRingHom,A,of_apply,
        intVec,Pi.sub_apply,Int.cast_sub,eq,← sum_neg_distrib]
      exact sum_congr rfl fun j _ ↦ by ring
    have h := hq i
    rw [price] at h
    simp only [b,intVec,eq,Int.cast_sub] at h
    linarith
  · rcases hz.1 with e'|⟨y,hy,hy'⟩
    · exact Or.inl (by rw [e']; simp)
    exact Or.inr ⟨y,hy,by rw [hy']⟩

open private simultaneousStableSets_aux_digits simultaneousStableSets_aux_range
  simultaneousStableSets_aux_decode
  from GroupOptimization.DeltaModularIP.StableSetsAndBoxOptimization.Common

theorem leastModulusForAffinePricing_aux_radix (p ℓ u x : Fin n → ℤ) (hx : x ∈ Set.Icc ℓ u) :
    let Q := 2 + ∑ i, (u i - ℓ i)
    let low := ∑ i, min (p i * ℓ i) (p i * u i)
    let a := refinedProfit p ℓ u x
    0 < a ∧ (∀ i : Fin n, ℓ i + (a - 1) / Q^i.val % Q = x i) ∧
      Q^n * (p ⬝ᵥ x - low) < a ∧ a ≤ Q^n * (p ⬝ᵥ x - low + 1) := by
  intro Q low a
  have nn (i) : 0 ≤ u i - ℓ i := sub_nonneg.mpr ((hx.1 i).trans (hx.2 i))
  have hq : 0 < Q := add_pos_of_pos_of_nonneg (by decide) (sum_nonneg fun i _ ↦ nn i)
  have h (i) : 0 ≤ (x - ℓ) i ∧ (x - ℓ) i < Q := by
    have ht := single_le_sum (f := fun j ↦ u j - ℓ j) (fun j _ ↦ nn j) (mem_univ i)
    have : x i ≤ u i := hx.2 i
    refine ⟨sub_nonneg.mpr (hx.1 i),?_⟩
    simp only [Pi.sub_apply,Q]
    omega
  have order : ℓ ≤ u := hx.1.trans hx.2
  have minimum := boxProfitMinimum p ℓ u order
  have profit : low ≤ p ⬝ᵥ x := minimum.2 ⟨x,hx,rfl⟩
  have hn := mul_nonneg (pow_nonneg hq.le n) (sub_nonneg.mpr profit)
  have eq : a = 1 + Q^n * (p ⬝ᵥ x - low) + simultaneousStableSets_aux_digits Q (x - ℓ) :=
    refinedProfitRadix p ℓ u x order low minimum
  have rng := simultaneousStableSets_aux_range hq h
  refine ⟨by omega,?_,by omega,?_⟩
  · intro i
    rw [show a - 1 = simultaneousStableSets_aux_digits Q (x - ℓ) +
          Q^n * (p ⬝ᵥ x - low) by omega, simultaneousStableSets_aux_decode hq h]
    simp [Pi.sub_apply]
  · rw [mul_add,mul_one]
    omega

def leastModulusForAffinePricing_aux_answer (ℓ u : Fin n → ℤ) (z : ℚ) : Value :=
  let Q := 2 + ∑ i, (u i - ℓ i)
  if z = 0 then .pair (.bit false) (.bit false) else
    .pair (.bit true) (.integerVector (fun i : Fin n ↦ ℓ i + (z.num - 1) / Q^i.val % Q))

theorem leastModulusForAffinePricing_aux_reply {p ℓ u : Fin n → ℤ}
    {X : Set (Fin n → ℤ)} {F : Matrix (Fin k) (Fin n) ℤ} {t : Fin k → ℤ}
    {z : ℚ} {q : Fin k → ℚ} {m : ℕ} (hX : X ⊆ Set.Icc ℓ u)
    (hm : 1 ≤ m) (cert : ExactPriceCertificate X F t (refinedProfit p ℓ u) m z q)
    (least : ∀ j : ℕ, 1 ≤ j → ∀ b μ', ExactPriceCertificate X F t (refinedProfit p ℓ u) j b μ' → m ≤ j) :
    PriceReply X F t p ℓ u m (.pair (.idx m) (.pair (.rat z) (.rats q))) ∧
      MaxReply (exactSlice X F t) p (leastModulusForAffinePricing_aux_answer ℓ u z) := by
  have upper (x) (hx : x ∈ exactSlice X F t) : (refinedProfit p ℓ u x : ℚ) ≤ z := by
    have adm : x ∈ atModulus X F t m := ⟨hx.1,0,by simp [hx.2]⟩
    simpa [hx.2, intVec,dotProduct] using cert.2.1 x adm
  have empty (hz : z = 0) : exactSlice X F t = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro x hx
    have h := upper x hx
    rw [hz] at h
    exact (not_le_of_gt (leastModulusForAffinePricing_aux_radix p ℓ u x (hX hx.1)).1)
      (by exact_mod_cast h)
  have best (x) (hx : x ∈ exactSlice X F t) (tight : z = refinedProfit p ℓ u x)
      (y) (hy : y ∈ exactSlice X F t) : p ⬝ᵥ y ≤ p ⬝ᵥ x := by
    have le : refinedProfit p ℓ u y ≤ refinedProfit p ℓ u x := by
      exact_mod_cast (upper y hy).trans_eq tight
    have h := (leastModulusForAffinePricing_aux_radix p ℓ u y (hX hy.1)).2.2.1.trans_le
      (le.trans (leastModulusForAffinePricing_aux_radix p ℓ u x (hX hx.1)).2.2.2)
    have hn : 0 ≤ 2 + ∑ i, (u i - ℓ i) :=
      add_nonneg (by decide) (sum_nonneg fun i _ ↦
        sub_nonneg.mpr (((hX hx.1).1 i).trans ((hX hx.1).2 i)))
    have := lt_of_mul_lt_mul_left h (pow_nonneg hn n)
    omega
  refine ⟨⟨z,q,rfl,hm,cert,least,empty,best⟩,?_⟩
  by_cases hz : z = 0
  · exact Or.inl ⟨empty hz,by simp [leastModulusForAffinePricing_aux_answer,hz]⟩
  obtain ⟨x,hx,tight⟩ := cert.2.2.resolve_left hz
  refine Or.inr ⟨x,hx,?_,best x hx tight⟩
  simp only [leastModulusForAffinePricing_aux_answer, hz, ↓reduceIte]
  rw [tight, Rat.num_intCast]
  rw [funext (leastModulusForAffinePricing_aux_radix p ℓ u x (hX hx.1)).2.1]

theorem leastModulusForAffinePricing_aux_least {X : Set (Fin n → ℤ)}
    {F : Matrix (Fin k) (Fin n) ℤ} {t : Fin k → ℤ} {a : (Fin n → ℤ) → ℤ}
    {M : ℕ} (fin : X.Finite) (hm : 1 ≤ M) (mix : ExactMixtures X F t a M) :
    ∃ m : ℕ, m ≤ M ∧ 1 ≤ m ∧ (∃ z q, ExactPriceCertificate X F t a m z q) ∧
      ∀ j : ℕ, 1 ≤ j → ∀ b μ', ExactPriceCertificate X F t a j b μ' → m ≤ j := by
  have h : ∃ j : ℕ, 1 ≤ j ∧ ∃ z q, ExactPriceCertificate X F t a j z q :=
    ⟨M,hm,leastModulusForAffinePricing_aux_exists fin mix⟩
  exact ⟨Nat.find h, Nat.find_min' h ⟨hm,leastModulusForAffinePricing_aux_exists fin mix⟩,
    (Nat.find_spec h).1, (Nat.find_spec h).2,
    fun _ hj b q cert ↦ Nat.find_min' h ⟨hj,b,q,cert⟩⟩

/-- A recorded maximizer excludes a second violation at its level, even at
another modulus. A failed tightness test advances the modulus. -/
inductive leastModulusForAffinePricing_aux_trials
    (X : Set (Fin n → ℤ)) (F : Matrix (Fin k) (Fin n) ℤ) (t : Fin k → ℤ)
    (a : (Fin n → ℤ) → ℤ) (count : Bool) : Set (Fin n → ℤ) → ℕ → ℕ → Prop
  | start : leastModulusForAffinePricing_aux_trials X F t a count ∅ 1 0
  | record {L j b} (z : ℚ) (q : Fin k → ℚ) (x : Fin n → ℤ)
      (prev : leastModulusForAffinePricing_aux_trials X F t a count L j b)
      (fit : ∀ y ∈ atModulus L F t j, (a y : ℚ) ≤ z + q ⬝ᵥ intVec ℚ (F *ᵥ y - t))
      (eligible : x ∈ atModulus X F t j)
      (opt : ∀ y ∈ atModulus X F t j,
        (a y : ℚ) - q ⬝ᵥ intVec ℚ (F *ᵥ y - t) ≤ (a x : ℚ) - q ⬝ᵥ intVec ℚ (F *ᵥ x - t))
      (viol : z + q ⬝ᵥ intVec ℚ (F *ᵥ x - t) < (a x : ℚ)) :
      leastModulusForAffinePricing_aux_trials X F t a count (insert x L) j
        (b + if count then 1 else 0)
  | next {L j b} (z : ℚ) (q : Fin k → ℚ)
      (prev : leastModulusForAffinePricing_aux_trials X F t a count L j b)
      (valid : ∀ y ∈ atModulus X F t j, (a y : ℚ) ≤ z + q ⬝ᵥ intVec ℚ (F *ᵥ y - t))
      (min : ∀ z' : ℚ, 0 ≤ z' → ∀ q' : Fin k → ℚ,
        (∀ y ∈ atModulus L F t j, (a y : ℚ) ≤ z' + q' ⬝ᵥ intVec ℚ (F *ᵥ y - t)) → z ≤ z')
      (pos : 0 < z) (failed : ∀ y ∈ exactSlice X F t, z ≠ a y) :
      leastModulusForAffinePricing_aux_trials X F t a count L (j+1) (b+1)

theorem leastModulusForAffinePricing_aux_budget {X L : Set (Fin n → ℤ)}
    {F : Matrix (Fin k) (Fin n) ℤ} {t : Fin k → ℤ} {a : (Fin n → ℤ) → ℤ}
    {count : Bool} {j b : ℕ} (fin : X.Finite)
    (steps : leastModulusForAffinePricing_aux_trials X F t a count L j b) :
    L ⊆ X ∧ (∀ x ∈ L, ∀ y ∈ X, F *ᵥ x = F *ᵥ y → a y ≤ a x) ∧
    (∀ m : ℕ, 1 ≤ m → ∀ z q, ExactPriceCertificate X F t a m z q → j ≤ m) ∧
    b + 1 ≤ (if count then (F.mulVec '' L).ncard + j else j) := by
  induction steps with
  | start =>
    refine ⟨Set.empty_subset _,by simp,fun _ hm _ _ _ ↦ hm,?_⟩
    simp
  | @record L j b z q x _ fit eligible opt viol ih =>
    obtain ⟨incl,best,low,calls⟩ := ih
    have fresh : F *ᵥ x ∉ F.mulVec '' L := by
      rintro ⟨y,hy,eq⟩
      have le := fit y ⟨hy,by rw [eq]; exact eligible.2⟩
      rw [eq] at le
      exact viol.not_ge ((Int.cast_le.mpr (best y hy x eligible.1 eq)).trans le)
    refine ⟨Set.insert_subset eligible.1 incl,?_,low,?_⟩
    · rintro u (rfl|hu) y hy same
      · have le := opt y ⟨hy,by rw [← same]; exact eligible.2⟩
        rw [same,sub_le_sub_iff_right] at le
        exact Int.cast_le.mp le
      exact best u hu y hy same
    · rw [Set.image_insert_eq,Set.ncard_insert_of_notMem fresh ((fin.subset incl).image _)]
      cases count <;> simp at calls ⊢ <;> omega
  | @next L j b z q _ valid min pos failed ih =>
    obtain ⟨incl,best,low,calls⟩ := ih
    refine ⟨incl,best,?_,by cases count <;> simp at calls ⊢ <;> omega⟩
    intro m hm u v cert
    rcases (low m hm u v cert).eq_or_lt with rfl|lt
    · have zu := min u cert.1 v fun y hy ↦ cert.2.1 y ⟨incl hy.1,hy.2⟩
      obtain ⟨y,hy,tight⟩ := cert.2.2.resolve_left (pos.trans_le zu).ne'
      have le := valid y ⟨hy.1,0,by simp [hy.2]⟩
      have yz : (a y : ℚ) ≤ z := by simpa [hy.2,intVec,dotProduct] using le
      exact (failed y hy (le_antisymm (zu.trans_eq tight) yz)).elim
    exact lt

abbrev leastModulusForAffinePricing_aux_row (d : ℕ) := (Fin d → ℤ) × ℤ

local notation "Row" => leastModulusForAffinePricing_aux_row

def leastModulusForAffinePricing_aux_eval (r : Row k) (x : Fin k → ℚ) :=
  intVec ℚ r.1 ⬝ᵥ x

local notation "ev" => leastModulusForAffinePricing_aux_eval

def leastModulusForAffinePricing_aux_pin (i : Fin k) : Row k := (Pi.single i 1, 0)

local notation "pin" => leastModulusForAffinePricing_aux_pin

theorem leastModulusForAffinePricing_aux_pin_eval (i : Fin k) (x : Fin k → ℚ) :
    ev (pin i) x = x i := by
  have e : intVec ℚ (pin i).1 = Pi.single i 1 := by
    ext j
    by_cases h : j = i <;> simp [leastModulusForAffinePricing_aux_pin, intVec, h]
  rw [leastModulusForAffinePricing_aux_eval,e,single_dotProduct,one_mul]

def leastModulusForAffinePricing_aux_valid (R : Set (Row k)) (x : Fin k → ℚ) :=
  ∀ r ∈ R, (r.2 : ℚ) ≤ ev r x

local notation "ValidAt" => leastModulusForAffinePricing_aux_valid

/-- Move along a direction annihilating the active equations to the first
new equality. Coordinate hyperplanes serve as possible extra equations. -/
private theorem leastModulusForAffinePricing_aux_move {R : Set (Row (k+1))}
    (fin : R.Finite) (base : pin 0 ∈ R) (x d : Fin (k+1) → ℚ) (feas : ValidAt R x)
    (desc : d 0 ≤ 0) (active : ∀ r ∈ R ∪ Set.range pin, ev r x = r.2 → ev r d = 0)
    (toward : d 0 < 0 ∨ ∃ i, x i * d i < 0) :
    ∃ y, ValidAt R y ∧ y 0 ≤ x 0 ∧
      {r ∈ R ∪ Set.range pin | ev r x = (r.2 : ℚ)} ⊂
        {r ∈ R ∪ Set.range pin | ev r y = (r.2 : ℚ)} := by
  let U := R ∪ Set.range pin
  let step := fun r : Row (k+1) ↦ ((r.2 : ℚ) - ev r x) / ev r d
  let T := {r ∈ U | 0 < step r}
  have positive (i : Fin (k+1)) (neg : x i * d i < 0) : pin i ∈ T := by
    refine ⟨Or.inr ⟨i,rfl⟩,?_⟩
    unfold step
    rw [leastModulusForAffinePricing_aux_pin_eval,leastModulusForAffinePricing_aux_pin_eval,
      show (pin i).2 = 0 from rfl,Int.cast_zero,zero_sub]
    rcases mul_neg_iff.mp neg with ⟨a,b⟩ | ⟨a,b⟩
    · exact div_pos_of_neg_of_neg (neg_neg_of_pos a) b
    · exact div_pos (neg_pos.mpr a) b
  have ne : T.Nonempty := by
    rcases toward with hd | ⟨i,hi⟩
    · have hx : 0 ≤ x 0 := by
        simpa [leastModulusForAffinePricing_aux_pin_eval] using
          (show ((0 : ℤ) : ℚ) ≤ ev (pin 0) x from feas _ base)
      have hx' : 0 < x 0 := hx.lt_of_ne fun h ↦ hd.ne (by
        rw [← leastModulusForAffinePricing_aux_pin_eval 0 d]
        apply active _ (.inl base)
        rw [leastModulusForAffinePricing_aux_pin_eval,← h]
        exact Int.cast_zero.symm)
      exact ⟨_,positive 0 (mul_neg_of_pos_of_neg hx' hd)⟩
    exact ⟨_,positive i hi⟩
  have ft : T.Finite := (fin.union (Set.finite_range pin)).subset fun _ h ↦ h.1
  obtain ⟨r,hr,hm⟩ := ft.exists_minimalFor step _ ne
  have hmin (a) (h : a ∈ T) : step r ≤ step a := le_of_not_gt fun lt ↦
    lt.not_ge (hm h lt.le)
  let y := x + step r • d
  have atY (a) : ev a y = ev a x + step r * ev a d := by
    simp [y,leastModulusForAffinePricing_aux_eval,dotProduct_add,dotProduct_smul]
  have hp : 0 < step r := hr.2
  refine ⟨y,?_,by simpa [y] using mul_nonpos_of_nonneg_of_nonpos hp.le desc,?_,?_⟩
  · intro a ha
    rw [atY]
    have h := feas a ha
    rcases lt_or_ge (ev a d) 0 with hd|hd
    · have lt : (a.2 : ℚ) < ev a x := h.lt_of_ne fun eq ↦ hd.ne (active a (.inl ha) eq.symm)
      have hle := hmin a ⟨.inl ha,div_pos_of_neg_of_neg (sub_neg.mpr lt) hd⟩
      exact (sub_le_iff_le_add'.mp ((le_div_iff_of_neg hd).mp hle))
    exact h.trans (le_add_of_nonneg_right (mul_nonneg hp.le hd))
  · rintro a ⟨ha,eq⟩
    exact ⟨ha,by rw [atY,active _ ha eq,mul_zero,add_zero,eq]⟩
  · intro sub
    have hn : ev r d ≠ 0 := fun h ↦ by simp [step,h] at hp
    have eq : ev r y = r.2 := by
      rw [atY,show step r = ((r.2 : ℚ) - ev r x) / ev r d from rfl,div_mul_cancel₀ _ hn,
        add_sub_cancel]
    exact hn (active r hr.1 (sub ⟨hr.1,eq⟩).2)

/-- Any feasible vector can be replaced by one with no greater intercept
determined by a square system of active rows and zero coordinates. -/
private theorem leastModulusForAffinePricing_aux_vertex {R : Set (Row (k+1))}
    (fin : R.Finite) (base : pin 0 ∈ R) (x : Fin (k+1) → ℚ) (feas : ValidAt R x) :
    ∃ (f : Fin (k+1) → Row (k+1)) (y : Fin (k+1) → ℚ),
      (∀ i, f i ∈ R ∪ Set.range pin) ∧
      (of fun i ↦ intVec ℚ (f i).1).det ≠ 0 ∧ (∀ i, ev (f i) y = (f i).2) ∧
      ValidAt R y ∧ y 0 ≤ x 0 := by
  let U := R ∪ Set.range pin
  let tight := fun y ↦ {r ∈ U | ev r y = (r.2 : ℚ)}
  let good := {y | ValidAt R y ∧ y 0 ≤ x 0}
  have fu : U.Finite := fin.union (Set.finite_range pin)
  have finite : (tight '' good).Finite := fu.powerset.subset (by
    rintro _ ⟨z,_,rfl⟩; exact fun _ h ↦ h.1)
  obtain ⟨_,⟨⟨y,hy,rfl⟩,maximal⟩⟩ :=
    finite.exists_maximalFor id _ ⟨_,x,⟨feas,le_rfl⟩,rfl⟩
  let A := of fun i : tight y ↦ intVec ℚ i.val.1
  have ft : (tight y).Finite := fu.subset fun _ h ↦ h.1
  let := ft.fintype
  have inj : Function.Injective A.mulVec := by
    intro a b eq
    by_contra ne
    let d := a - b
    have vanish (r) (hr : r ∈ U) (he : ev r y = r.2) : ev r d = 0 := by
      exact congrFun (show A *ᵥ d = 0 by rw [show d = a - b from rfl,mulVec_sub,eq,sub_self])
        ⟨r,hr,he⟩
    have orient : ∃ v : Fin (k+1) → ℚ, (v = d ∨ v = -d) ∧ v 0 ≤ 0 ∧
        (v 0 < 0 ∨ ∃ i, y i * v i < 0) := by
      rcases lt_trichotomy (d 0) 0 with h|h|h
      · exact ⟨d,.inl rfl,h.le,.inl h⟩
      · obtain ⟨i,hi⟩ := Function.ne_iff.mp (show d ≠ 0 from sub_ne_zero.mpr ne)
        change d i ≠ 0 at hi
        have yi : y i ≠ 0 := by
          intro hyi
          apply hi
          rw [← leastModulusForAffinePricing_aux_pin_eval i d]
          apply vanish _ (.inr ⟨i,rfl⟩)
          rw [leastModulusForAffinePricing_aux_pin_eval,hyi]
          exact Int.cast_zero.symm
        rcases (mul_ne_zero yi hi).lt_or_gt with lt|lt
        · exact ⟨d,.inl rfl,h.le,.inr ⟨i,lt⟩⟩
        · exact ⟨-d,.inr rfl,by simp [h],.inr ⟨i,by simp [lt]⟩⟩
      exact ⟨-d,.inr rfl,by simp [h.le],.inl (by simp [h])⟩
    obtain ⟨v,hv,d0,neg⟩ := orient
    obtain ⟨z,hz,le,sub⟩ := leastModulusForAffinePricing_aux_move fin base y v hy.1 d0 (by
      intro r hr he
      rcases hv with rfl|rfl
      · exact vanish _ hr he
      change intVec ℚ r.1 ⬝ᵥ (-d) = 0
      rw [dotProduct_neg, show intVec ℚ r.1 ⬝ᵥ d = 0 from vanish r hr he,neg_zero]) neg
    exact sub.2 (maximal (j := tight z) ⟨z,⟨hz,le.trans hy.2⟩,rfl⟩ sub.1)
  obtain ⟨g,hg⟩ := (MinorBounds.independent_iff_square A).mp (mulVec_injective_iff.mp inj)
  exact ⟨fun i ↦ (g i).val, y, fun i ↦ (g i).property.1, hg,
    fun i ↦ (g i).property.2, hy⟩

/-- Use the signed adjugate so that the slope has a positive common
denominator. A singular trial contributes the zero vector, which still
has to pass every inequality. -/
def leastModulusForAffinePricing_aux_square (f : Fin k → Row k) : Row k :=
  let A := of fun i ↦ (f i).1
  if A.det = 0 then (0,1) else
    (IP.Lattice.numerator A *ᵥ (fun i ↦ (f i).2), A.det.natAbs)

local notation "square" => leastModulusForAffinePricing_aux_square

def leastModulusForAffinePricing_aux_point (v : Row k) : Fin k → ℚ :=
  fun i ↦ v.1 i / (v.2 : ℚ)

local notation "pt" => leastModulusForAffinePricing_aux_point

theorem leastModulusForAffinePricing_aux_positive (f : Fin k → Row k) :
    0 < (square f).2 := by
  unfold leastModulusForAffinePricing_aux_square
  dsimp only
  split
  · exact Int.zero_lt_one
  · simp [*]

private theorem leastModulusForAffinePricing_aux_exact (f : Fin k → Row k)
    (y : Fin k → ℚ) (det : (of fun i ↦ intVec ℚ (f i).1).det ≠ 0)
    (eq : ∀ i, ev (f i) y = (f i).2) : pt (square f) = y := by
  let A := of fun i ↦ (f i).1
  have ne : A.det ≠ 0 := by
    rw [← Int.cast_ne_zero (α := ℚ),IP.Lattice.Inverse.detCast]
    exact det
  let D := IP.Lattice.Inverse.ofDet ne
  let b := fun i ↦ (f i).2
  have rhs : overQ A *ᵥ y = intVec ℚ b := funext eq
  have h : intVec ℚ (D.num *ᵥ b) = (D.den : ℚ) • y := by
    rw [show intVec ℚ (D.num *ᵥ b) = overQ D.num *ᵥ intVec ℚ b from
      funext ((Int.castRingHom ℚ).map_mulVec D.num b),D.num_cast,← rhs,
      smul_mulVec,mulVec_mulVec,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr D.rational_ne),one_mulVec]
  have repr : square f = (D.num *ᵥ b, (D.den : ℤ)) := ite_eq_right ne
  rw [repr]
  ext i
  change ((D.num *ᵥ b) i : ℚ) / ((D.den : ℤ) : ℚ) = y i
  rw [Int.cast_natCast,div_eq_iff (by exact_mod_cast D.pos.ne'),mul_comm]
  exact congrFun h i

def leastModulusForAffinePricing_aux_encode (r : Row k) :=
  Value.pair (.integerVector r.1) (.rat r.2)

local notation "enc" => leastModulusForAffinePricing_aux_encode

section

variable {Ω : Type} {E : Env Ω} {d : Ω → ℕ}

theorem leastModulusForAffinePricing_aux_squareCode {f : ∀ u, Fin (d u) → Row (d u)}
    (h : SP E (fun u ↦ .vec (d u) fun i ↦ enc (f u i))) :
    SP E (fun u ↦ enc (square (f u))) := by
  let A := fun u ↦ of fun i ↦ (f u i).1
  let b := fun u i ↦ (f u i).2
  have M : SP E (fun u ↦ .mat (overQ (A u))) :=
    h.len.vec fun _ l i ↦ ((h.pull l).get (i := fun j ↦ j.2) i).fst
  have B : SP E (fun u ↦ .integerVector (b u)) :=
    h.len.vec fun _ l i ↦ ((h.pull l).get (i := fun j ↦ j.2) i).snd
  have test := (M.determinant.eqQ (Run.zeroQ E)).iff (B := fun u ↦ (A u).det = 0)
    fun u ↦ by rw [← IP.Lattice.Inverse.detCast,Int.cast_eq_zero]
  refine test.branchOn ?_ ?_
  · intro D l
    refine ((h.len.pull l).zeroHeights.both (Run.oneQ D)).congr fun u ↦ ?_
    rw [leastModulusForAffinePricing_aux_square,ite_eq_left u.2]
    simp [leastModulusForAffinePricing_aux_encode]
    rfl
  intro D l
  let inv := fun u : {u // ¬ (A u).det = 0} ↦ IP.Lattice.Inverse.ofDet u.2
  have hi := (M.pull l).integerInverse inv
  refine ((hi.snd.matrixVecZ (A := fun u ↦ (inv u).num) (B.pull l)).both hi.fst).congr fun u ↦ ?_
  rw [leastModulusForAffinePricing_aux_square,ite_eq_right u.2,leastModulusForAffinePricing_aux_encode]
  simp only [Int.cast_natCast]
  rfl

end

/-- A recorded point contributes one row, or the intercept inequality if
it fails the current congruence. The same list is reused at all moduli. -/
def leastModulusForAffinePricing_aux_entry (F : Matrix (Fin k) (Fin n) ℤ)
    (t : Fin k → ℤ) (p l u x : Fin n → ℤ) : Row (k+1) :=
  (Fin.cons 1 (F *ᵥ x - t), refinedProfit p l u x)

local notation "entry" => leastModulusForAffinePricing_aux_entry

theorem leastModulusForAffinePricing_aux_eval_entry (F : Matrix (Fin k) (Fin n) ℤ)
    (t : Fin k → ℤ) (p l u x : Fin n → ℤ) (y : Fin (k+1) → ℚ) :
    ev (entry F t p l u x) y = y 0 + (fun i ↦ y i.succ) ⬝ᵥ intVec ℚ (F *ᵥ x - t) := by
  rw [dotProduct_comm (fun i : Fin k ↦ y i.succ)]
  simp [leastModulusForAffinePricing_aux_eval,leastModulusForAffinePricing_aux_entry,
    dotProduct,Fin.sum_univ_succ,intVec]

def leastModulusForAffinePricing_aux_objective (F : Matrix (Fin k) (Fin n) ℤ)
    (p l u : Fin n → ℤ) (v : Row (k+1)) : Fin n → ℤ :=
  let Q := 2 + ∑ i, (u i - l i)
  fun i ↦ v.2 * (Q^n * p i + Q^i.val) - (Fᵀ *ᵥ (fun j ↦ v.1 j.succ)) i

local notation "obj" => leastModulusForAffinePricing_aux_objective

theorem leastModulusForAffinePricing_aux_order (F : Matrix (Fin k) (Fin n) ℤ)
    (t : Fin k → ℤ) (p l u x y : Fin n → ℤ) (v : Row (k+1)) (pos : 0 < v.2) :
    obj F p l u v ⬝ᵥ y ≤ obj F p l u v ⬝ᵥ x ↔
      (refinedProfit p l u y : ℚ) - (fun i ↦ pt v i.succ) ⬝ᵥ intVec ℚ (F *ᵥ y - t) ≤
      (refinedProfit p l u x : ℚ) - (fun i ↦ pt v i.succ) ⬝ᵥ intVec ℚ (F *ᵥ x - t) := by
  let Q := 2 + ∑ i, (u i - l i)
  let c := fun i : Fin n ↦ Q^n * p i + Q^i.val
  let b := fun i : Fin k ↦ v.1 i.succ
  have mul (z : Fin n → ℤ) : (v.2 : ℚ) * ((refinedProfit p l u z : ℚ) -
      (fun i ↦ pt v i.succ) ⬝ᵥ intVec ℚ (F *ᵥ z - t)) =
      ((obj F p l u v ⬝ᵥ z : ℤ) : ℚ) + (v.2 : ℚ) * refinedProfit p l u 0 + (b ⬝ᵥ t : ℤ) := by
    have shift : refinedProfit p l u z = c ⬝ᵥ z + refinedProfit p l u 0 := by
      simp only [refinedProfit,c,Q,dotProduct,add_mul,mul_sub,Pi.zero_apply,mul_zero,
        Finset.sum_add_distrib,Finset.sum_sub_distrib,mul_assoc,← Finset.mul_sum,
        Finset.sum_const_zero]
      ring
    have h : (v.2 : ℚ) * ((fun i ↦ pt v i.succ) ⬝ᵥ intVec ℚ (F *ᵥ z - t)) =
        (↑(b ⬝ᵥ (F *ᵥ z - t)) : ℚ) := by
      have hp : (v.2 : ℚ) ≠ 0 := by exact_mod_cast pos.ne'
      simp [dotProduct,Finset.mul_sum,intVec,b,leastModulusForAffinePricing_aux_point,← mul_assoc,
        mul_div_cancel₀ _ hp]
    have objEq : obj F p l u v = v.2 • c - Fᵀ *ᵥ b := rfl
    rw [mul_sub,h,objEq,sub_dotProduct,smul_dotProduct,smul_eq_mul,mulVec_transpose,
      ← dotProduct_mulVec,shift,dotProduct_sub]
    push_cast
    ring
  rw [← mul_le_mul_iff_right₀ (show (0 : ℚ) < v.2 by exact_mod_cast pos),
    mul,mul,add_le_add_iff_right,add_le_add_iff_right,Int.cast_le]

/-! The list length enters the operation budget but need not enter the
register budget. In particular, a vector of recorded rows is read one row
at a time by the arithmetic subroutines. -/

def leastModulusForAffinePricing_aux_fits {Ω : Type} (N W : Ω → ℕ)
    (x : Ω → Value) : Prop :=
  Time N (fun i ↦ (x i).words) ∧ Time W (fun i ↦ (x i).width)

def leastModulusForAffinePricing_aux_Run {Ω : Type} (N W : Ω → ℕ)
    (s x : Ω → Value) : Prop :=
  ∃ (p : ICode) (a : Ω → Cost), (∀ i, IExec p (s i) (a i) (x i)) ∧
    Time N (fun i ↦ (a i).time) ∧ Time W (fun i ↦ (a i).bits)

local notation "Fits" => leastModulusForAffinePricing_aux_fits
local notation "C" => leastModulusForAffinePricing_aux_Run

namespace leastModulusForAffinePricing_aux_Run

variable {Ω Δ : Type} {N W n m : Ω → ℕ} {s x y z : Ω → Value}

theorem fit (h : C N W s x) : Fits N W x := by
  obtain ⟨_,_,f,a,b⟩ := h
  exact ⟨a.mono fun i ↦ (Seed.Euclidean.integer_sized (f i)).2.2.2.1,
    b.mono fun i ↦ (Seed.Euclidean.integer_sized (f i)).2.2.2.2⟩

theorem congr (h : C N W s x) (eq : ∀ i, x i = y i) : C N W s y :=
  funext eq ▸ h

theorem pull (h : C N W s x) (f : Δ → Ω) :
    C (N ∘ f) (W ∘ f) (s ∘ f) (x ∘ f) := by
  obtain ⟨p,a,r,t,b⟩ := h
  exact ⟨p,a ∘ f,fun i ↦ r (f i),t.pull f,b.pull f⟩

theorem comp (h : C N W s x) (g : C N W x y) : C N W s y := by
  obtain ⟨p,a,r,t,b⟩ := h
  obtain ⟨q,d,u,v,w⟩ := g
  exact ⟨.comp p q,_,fun i ↦ .comp (r i) (u i),(t.add v).add (.const 1),b.max w⟩

theorem pair (h : C N W s x) (g : C N W s y) :
    C N W s fun i ↦ .pair (x i) (y i) := by
  have a := h.fit
  have b := g.fit
  obtain ⟨p,_,r,t,l⟩ := h
  obtain ⟨q,_,u,v,w⟩ := g
  have words := (a.1.add b.1).add (.const 1)
  have op := ((((Small.const 1).add a.1).add b.1).add words).pow 2
  exact ⟨.pair p q,_,fun i ↦ .pair (r i) (u i),((t.add v).add (.const 1)).add op,
    (l.max w).max (a.2.max b.2)⟩

theorem prim (h : Fits N W x) (p : Prim) (q : WithLiterals.Prim)
    (f : ∀ i, p.eval (x i) = some (y i)) (g : ∀ i, q.eval (x i) = some (y i)) :
    C N W x y := by
  have a := ((h.1.add (.const 2)).pow 2).mono fun i ↦ (WithLiterals.Prim.bound (g i)).1
  have b := ((Small.const 4).mul (h.2.add (.const 1))).mono fun i ↦
    (WithLiterals.Prim.bound (g i)).2
  exact ⟨.rational (.prim p),_,fun i ↦ .rational (.prim (f i)),
    ((h.1.add a).add (.const 1)).pow 2,h.2.max b⟩

theorem arg (h : Fits N W (fun i ↦ .pair (x i) (y i))) :
    C N W (fun i ↦ .pair (x i) (y i)) (fun i ↦ .pair (x i) (y i)) :=
  pair (prim h .fst .fst (fun _ ↦ rfl) (fun _ ↦ rfl))
    (prim h .snd .snd (fun _ ↦ rfl) (fun _ ↦ rfl))

theorem fst (h : C N W s (fun i ↦ .pair (x i) (y i))) : C N W s x :=
  h.comp (prim h.fit .fst .fst (fun _ ↦ rfl) (fun _ ↦ rfl))

theorem snd (h : C N W s (fun i ↦ .pair (x i) (y i))) : C N W s y :=
  h.comp (prim h.fit .snd .snd (fun _ ↦ rfl) (fun _ ↦ rfl))

private theorem idx (h : C N W s (fun i ↦ .idx (n i))) : Time N n :=
  h.fit.1.mono fun _ ↦ Nat.le_succ _

theorem len {v : ∀ i, Fin (n i) → Value} (h : C N W s (fun i ↦ .vec (n i) (v i))) :
    C N W s (fun i ↦ .idx (n i)) :=
  h.comp (prim h.fit .len .len (fun _ ↦ rfl) (fun _ ↦ rfl))

theorem get {v : ∀ i, Fin (n i) → Value} (h : C N W s (fun i ↦ .vec (n i) (v i)))
    {j : ∀ i, Fin (n i)} (a : C N W s (fun i ↦ .idx (j i).val)) : C N W s (fun i ↦ v i (j i)) :=
  (h.pair a).comp (prim (h.pair a).fit .get .get (fun i ↦ by simp [Prim.eval])
    (fun i ↦ by simp [WithLiterals.Prim.eval]))

theorem add (h : C N W s (fun i ↦ .idx (n i))) (g : C N W s (fun i ↦ .idx (m i))) :
    C N W s (fun i ↦ .idx (n i + m i)) :=
  (h.pair g).comp (prim (h.pair g).fit .add .add (fun _ ↦ rfl) (fun _ ↦ rfl))

private theorem test (h : C N W s (fun i ↦ .idx (n i))) (g : C N W s (fun i ↦ .idx (m i))) :
    C N W s (fun i ↦ .bit (decide (n i < m i))) :=
  (h.pair g).comp (prim (h.pair g).fit .lt .lt (fun _ ↦ rfl) (fun _ ↦ rfl))

theorem and {P Q : Ω → Prop} [DecidablePred P] [DecidablePred Q]
    (h : C N W s (fun i ↦ .bit (decide (P i)))) (g : C N W s (fun i ↦ .bit (decide (Q i)))) :
    C N W s (fun i ↦ .bit (decide (P i ∧ Q i))) :=
  (h.pair g).comp (prim (h.pair g).fit .and .and (fun _ ↦ by simp [Prim.eval])
    (fun _ ↦ by simp [WithLiterals.Prim.eval]))

theorem localRun (unit : C N W s (fun _ ↦ Seed.seed true)) (h : C N W s x)
    (small : Time W (fun i ↦ (x i).words))
    (body : ∀ D : Env Ω, (∀ i, D.oracle i = silent) → SP D x → ISP D y) :
    C N W s y := by
  let E := Certificates.make (fun i ↦ (x i).words) x Small.base
  obtain ⟨q,a,r,t,b⟩ := Seed.Integral.simulated (body E (fun _ ↦ rfl) (Run.arg E))
  obtain ⟨d,ht⟩ := t.bound
  obtain ⟨e,hb⟩ := b
  exact (unit.pair h).comp ⟨q,a,r,((h.fit.1.add (.const 2)).pow d).mono ht,
    (((small.add h.fit.2).add (.const 2)).pow e).mono fun i ↦ hb i _ le_rfl⟩

theorem localSP (unit : C N W s (fun _ ↦ Seed.seed true)) (h : C N W s x)
    (small : Time W (fun i ↦ (x i).words))
    (body : ∀ D : Env Ω, SP D x → SP D y) : C N W s y :=
  unit.localRun h small fun D hs a ↦ (body D a).integer hs

theorem inp (h : C N W s x) : Fits N W s := by
  obtain ⟨_,_,f,a,b⟩ := h
  exact ⟨a.mono fun i ↦ (Seed.Euclidean.integer_sized (f i)).2.1,
    b.mono fun i ↦ (Seed.Euclidean.integer_sized (f i)).2.2.1⟩

theorem lift {r : Δ → Value} {f : Δ → Ω} (h : C N W s x)
    (l : C (N ∘ f) (W ∘ f) r (s ∘ f)) : C (N ∘ f) (W ∘ f) r (fun i ↦ x (f i)) :=
  l.comp (h.pull f)

theorem vec {v : ∀ i, Fin (n i) → Value}
    (h : C N W s (fun i ↦ .idx (n i)))
    (body : ∀ r : Steps n → Value, C (N ∘ Sigma.fst) (W ∘ Sigma.fst) r (s ∘ Sigma.fst) →
      C (N ∘ Sigma.fst) (W ∘ Sigma.fst) r (fun i ↦ .idx i.2.val) →
      C (N ∘ Sigma.fst) (W ∘ Sigma.fst) r (fun i ↦ v i.1 i.2)) :
    C N W s (fun i ↦ .vec (n i) (v i)) := by
  have hn := h.idx
  let r := fun i : Steps n ↦ Value.pair (s i.1) (.idx i.2.val)
  have a : C (N ∘ Sigma.fst) (W ∘ Sigma.fst) r r := arg
    ⟨((h.inp.1.pull Sigma.fst).add ((hn.pull Sigma.fst).mono fun i ↦ i.2.isLt)).add (.const 1),
      (h.inp.2.pull Sigma.fst).max (.const 0)⟩
  obtain ⟨p,t,f,T,B⟩ := h
  obtain ⟨q,b,g,H,J⟩ := body r a.fst a.snd
  have sum := Small.sum (f := fun i j ↦ (b ⟨i,j⟩).time) H hn
  have sup : Time W (fun i ↦ (Cost.many fun j ↦ b ⟨i,j⟩).bits) :=
    Small.sup (f := fun i j ↦ (b ⟨i,j⟩).bits) J
  exact ⟨.tab p q,fun i ↦ (t i).join (.many fun j ↦ b ⟨i,j⟩),
    fun i ↦ .tab (f i) (fun j ↦ g ⟨i,j⟩),
    (T.add (sum.add ((hn.add (.const 1)).pow 2))).add (.const 1),B.max sup⟩

private theorem fold {v : Ω → ℕ → Value} (h : C N W s (fun i ↦ .idx (n i)))
    (init : C N W s (fun i ↦ v i 0))
    (store : Fits (N ∘ Sigma.fst) (W ∘ Sigma.fst) (fun i : Steps n ↦ v i.1 i.2.val))
    (body : ∀ r : Steps n → Value, C (N ∘ Sigma.fst) (W ∘ Sigma.fst) r (s ∘ Sigma.fst) →
      C (N ∘ Sigma.fst) (W ∘ Sigma.fst) r (fun i ↦ .idx i.2.val) →
      C (N ∘ Sigma.fst) (W ∘ Sigma.fst) r (fun i ↦ v i.1 i.2.val) →
      C (N ∘ Sigma.fst) (W ∘ Sigma.fst) r (fun i ↦ v i.1 (i.2.val+1))) :
    C N W s (fun i ↦ v i (n i)) := by
  have hn := h.idx
  let r := fun i : Steps n ↦ Value.pair (s i.1) (.pair (.idx i.2.val) (v i.1 i.2.val))
  have a : C (N ∘ Sigma.fst) (W ∘ Sigma.fst) r r := arg
    ⟨((h.inp.1.pull Sigma.fst).add ((((hn.pull Sigma.fst).mono
        fun i ↦ i.2.isLt).add store.1).add (.const 1))).add (.const 1),
      (h.inp.2.pull Sigma.fst).max ((Small.const 0).max store.2)⟩
  obtain ⟨p,t,f,T,B⟩ := h
  obtain ⟨q,b,g,H,J⟩ := body r a.fst a.snd.fst a.snd.snd
  obtain ⟨u,c,k,U,V⟩ := init
  have sum := Small.sum (f := fun i j ↦ (b ⟨i,j⟩).time) H hn
  have sup : Time W (fun i ↦ (Cost.many fun j ↦ b ⟨i,j⟩).bits) :=
    Small.sup (f := fun i j ↦ (b ⟨i,j⟩).bits) J
  exact ⟨.loop p u q,fun i ↦ (t i).join ((c i).join (.many fun j ↦ b ⟨i,j⟩)),
    fun i ↦ .loop (y := v i) (f i) (k i) (fun j ↦ g ⟨i,j⟩),
    (T.add ((U.add (sum.add ((hn.add (.const 1)).pow 2))).add (.const 1))).add (.const 1),
    B.max (V.max sup)⟩

theorem on (h : C N W s x) (P : Ω → Prop) :
    C (N ∘ (@Subtype.val _ P)) (W ∘ Subtype.val) (s ∘ Subtype.val) (fun i ↦ x i.val) :=
  h.pull Subtype.val

private theorem sides {P : Ω → Prop} [DecidablePred P] {a : Subtype P → ℕ}
    {b : {i // ¬ P i} → ℕ} (ha : Time (N ∘ Subtype.val) a)
    (hb : Time (N ∘ Subtype.val) b) : Time N fun i ↦ if h : P i then a ⟨i,h⟩ else b ⟨i,h⟩ := by
  obtain ⟨d,h⟩ := ha.bound
  obtain ⟨e,k⟩ := hb.bound
  refine ((Small.base.add (.const 2)).pow d |>.max
    ((Small.base.add (.const 2)).pow e)).mono fun i ↦ ?_
  split
  · exact (h ⟨i,by assumption⟩).trans (le_max_left _ _)
  · exact (k ⟨i,by assumption⟩).trans (le_max_right _ _)

theorem branch {P : Ω → Prop} [DecidablePred P] (h : C N W s (fun i ↦ .bit (decide (P i))))
    (yes : C (N ∘ (@Subtype.val _ P)) (W ∘ Subtype.val) (s ∘ Subtype.val) (x ∘ Subtype.val))
    (no : C (N ∘ (@Subtype.val _ fun i ↦ ¬ P i)) (W ∘ Subtype.val) (s ∘ Subtype.val)
      (x ∘ Subtype.val)) : C N W s x := by
  obtain ⟨p,a,r,t,d⟩ := h
  obtain ⟨q,b,g,u,e⟩ := yes
  obtain ⟨v,c,f,w,j⟩ := no
  let z := fun i ↦ if h : P i then b ⟨i,h⟩ else c ⟨i,h⟩
  have tz : Time N (fun i ↦ (z i).time) := (sides u w).mono fun i ↦ by unfold z; split <;> exact le_rfl
  have bz : Time W (fun i ↦ (z i).bits) := (sides e j).mono fun i ↦ by unfold z; split <;> exact le_rfl
  refine ⟨.branch p q v,fun i ↦ (a i).join (z i),?_,(t.add tz).add (.const 1),d.max bz⟩
  intro i
  have run := r i
  dsimp only [z] at run ⊢
  split
  · rename_i h
    rw [decide_eq_true h] at run
    exact .branchT run (g ⟨i,h⟩)
  · rename_i h
    rw [decide_eq_false h] at run
    exact .branchF run (f ⟨i,h⟩)

theorem ite {P : Ω → Prop} [DecidablePred P] (h : C N W s (fun i ↦ .bit (decide (P i))))
    (yes : C N W s x) (no : C N W s y) :
    C N W s (fun i ↦ if P i then x i else y i) :=
  h.branch ((yes.on P).congr fun i ↦ (ite_eq_left i.2).symm)
    ((no.on _).congr fun i ↦ (ite_eq_right i.2).symm)

private theorem mul (h : C N W s (fun i ↦ .idx (n i))) (g : C N W s (fun i ↦ .idx (m i))) :
    C N W s (fun i ↦ .idx (n i * m i)) :=
  (h.pair g).comp (prim (h.pair g).fit .mul .mul (fun _ ↦ rfl) (fun _ ↦ rfl))

theorem sub (h : C N W s (fun i ↦ .idx (n i))) (g : C N W s (fun i ↦ .idx (m i))) :
    C N W s (fun i ↦ .idx (n i - m i)) :=
  (h.pair g).comp (prim (h.pair g).fit .sub .sub (fun _ ↦ rfl) (fun _ ↦ rfl))

private theorem div (h : C N W s (fun i ↦ .idx (n i))) (g : C N W s (fun i ↦ .idx (m i)))
    (one : C N W s (fun _ ↦ .idx 1)) (pos : ∀ i, 0 < m i) :
    C N W s (fun i ↦ .idx (n i / m i)) := by
  let v := fun i j ↦ Value.idx (min j (n i / m i))
  have a : C N W s (fun i ↦ v i (n i)) := by
    refine h.fold (v := v) ((h.sub h).congr fun _ ↦ by simp [v])
      ⟨(h.idx.pull Sigma.fst).mono fun i ↦ Nat.succ_le_of_lt
        ((min_le_left _ _).trans_lt i.2.isLt),.const 0⟩ ?_
    intro r l j prev
    have k := j.add (one.lift l)
    refine (((h.lift l).test (k.mul (g.lift l))).ite prev k).congr fun i ↦ ?_
    dsimp only [v]
    split
    · rename_i gt
      have hlt := (Nat.div_lt_iff_lt_mul (pos i.1)).mpr gt
      congr 1; omega
    · rename_i le
      have hle := (Nat.le_div_iff_mul_le (pos i.1)).mpr (not_lt.mp le)
      congr 1; omega
  exact a.congr fun i ↦ by simp [v,min_eq_right (Nat.div_le_self ..)]

private theorem mod (h : C N W s (fun i ↦ .idx (n i))) (g : C N W s (fun i ↦ .idx (m i)))
    (one : C N W s (fun _ ↦ .idx 1)) (pos : ∀ i, 0 < m i) :
    C N W s (fun i ↦ .idx (n i % m i)) :=
  (h.sub (g.mul (h.div g one pos))).congr fun _ ↦ by rw [← Nat.mod_eq_sub_mul_div]

theorem bool (h : C N W s (fun i ↦ .idx (n i))) (b : Bool) : C N W s fun _ ↦ .bit b := by
  cases b
  · exact (h.test h).congr fun i ↦ by simp
  · exact (h.pair h).comp (prim (h.pair h).fit .eq .eq (fun _ ↦ by simp [Prim.eval])
      (fun _ ↦ by simp [WithLiterals.Prim.eval]))

theorem imp {P Q : Ω → Prop} [DecidablePred P] [DecidablePred Q]
    (h : C N W s (fun i ↦ .bit (decide (P i)))) (g : C N W s (fun i ↦ .bit (decide (Q i)))) :
    C N W s (fun i ↦ .bit (decide (P i → Q i))) := by
  have neg : C N W s (fun i ↦ .bit (!decide (P i))) :=
    h.comp (prim h.fit .not .not (fun _ ↦ rfl) (fun _ ↦ rfl))
  exact (neg.pair g).comp (prim (neg.pair g).fit .or .or
    (fun i ↦ by by_cases p : P i <;> simp [Prim.eval,p])
    (fun i ↦ by by_cases p : P i <;> simp [WithLiterals.Prim.eval,p]))

private theorem all {P : ∀ i, Fin (n i) → Prop} [∀ i, DecidablePred (P i)]
    (h : C N W s (fun i ↦ .idx (n i)))
    (body : ∀ r : Steps n → Value, C (N ∘ Sigma.fst) (W ∘ Sigma.fst) r (s ∘ Sigma.fst) →
      C (N ∘ Sigma.fst) (W ∘ Sigma.fst) r (fun i ↦ .idx i.2.val) →
      C (N ∘ Sigma.fst) (W ∘ Sigma.fst) r (fun i ↦ .bit (decide (P i.1 i.2)))) :
    C N W s (fun i ↦ .bit (decide (∀ j, P i j))) := by
  let v := fun i k ↦ Value.bit (decide (∀ j : Fin (n i), j.val < k → P i j))
  have aux : C N W s (fun i ↦ v i (n i)) := by
    refine h.fold (v := v) ((h.bool true).congr fun _ ↦ by simp [v]) ⟨.const 1,.const 0⟩ ?_
    intro r l j prev
    refine (prev.and (body r l j)).congr fun i ↦ ?_
    simp only [v,Value.bit.injEq,decide_eq_decide]
    exact ⟨fun ⟨a,b⟩ k hk ↦ if e : k = i.2 then e.symm ▸ b else a k
      (lt_of_le_of_ne (Nat.le_of_lt_succ hk) (fun c ↦ e (Fin.ext c))),
      fun a ↦ ⟨fun k hk ↦ a k (Nat.lt_succ_of_lt hk),a i.2 (Nat.lt_succ_self _)⟩⟩
  exact aux.congr fun i ↦ by simp [v]

theorem append {a : ∀ i, Fin (n i) → Value} {b : ∀ i, Fin (m i) → Value}
    (h : C N W s (fun i ↦ .vec (n i) (a i))) (g : C N W s (fun i ↦ .vec (m i) (b i))) :
    C N W s (fun i ↦ .vec (n i + m i) (Fin.append (a i) (b i))) := by
  refine (h.len.add g.len).vec ?_
  intro r l j
  refine (j.test (h.len.lift l)).branch ?_ ?_
  · let P := fun i : Steps (fun i ↦ n i + m i) ↦ i.2.val < n i.1
    let f := fun i : Subtype P ↦ (⟨i.1.2.val,i.2⟩ : Fin (n i.1.1))
    refine (((h.lift l).on P).get (j := f) (j.on P)).congr fun i ↦ ?_
    exact (Fin.append_left _ _ (f i)).symm
  · let P := fun i : Steps (fun i ↦ n i + m i) ↦ ¬i.2.val < n i.1
    let f := fun i : Subtype P ↦ (⟨i.1.2.val - n i.1.1,by
      have : n i.1.1 ≤ i.1.2.val := not_lt.mp i.2
      have : i.1.2.val < n i.1.1 + m i.1.1 := i.1.2.isLt
      omega⟩ : Fin (m i.1.1))
    refine (((g.lift l).on P).get (j := f) ((j.sub (h.len.lift l)).on P)).congr fun i ↦ ?_
    have eq : Fin.natAdd (n i.1.1) (f i) = i.1.2 := Fin.ext (Nat.add_sub_of_le (not_lt.mp i.2))
    exact (Fin.append_right _ _ (f i)).symm.trans (congrArg _ eq)

theorem rowWords {a : ∀ i, Row (n i)} (small : Time W n) :
    Time W (fun i ↦ (enc (a i)).words) := by
  refine ((((small.add small).add (.const 1)).add (.const 1)).add (.const 1)).mono fun i ↦ ?_
  simp [leastModulusForAffinePricing_aux_encode,Value.integerVector,Value.rats,Value.words]

theorem vectorWords {a : ∀ i, Fin (n i) → Value} (small : Time W n)
    (each : Time (W ∘ Sigma.fst) (fun i : Steps n ↦ (a i.1 i.2).words)) :
    Time W (fun i ↦ (Value.vec (n i) (a i)).words) :=
  ((Small.sum (f := fun i j ↦ (a i j).words) each small).add small).add (.const 1)

theorem point {a : ∀ i, Row (n i)} (unit : C N W s (fun _ ↦ Seed.seed true))
    (small : Time W n) (h : C N W s (fun i ↦ enc (a i))) (pos : ∀ i, 0 < (a i).2) :
    C N W s (fun i ↦ .rats (pt (a i))) := by
  refine unit.localSP h (rowWords small) fun D r ↦ ?_
  refine r.fst.len.vector fun _ l j ↦ ?_
  exact ((r.fst.pull l).entry j).divQ (r.snd.pull l) fun i ↦ by exact_mod_cast (pos i.1).ne'

theorem first {v : ∀ i, Fin (n i+1) → ℚ} (unit : C N W s (fun _ ↦ Seed.seed true))
    (h : C N W s (fun i ↦ .rats (v i))) : C N W s (fun i ↦ .rat (v i 0)) :=
  h.get (j := fun _ ↦ 0) (unit.fst.sub unit.fst)

theorem le {u v : Ω → ℚ}
    (h : C N W s (fun i ↦ .rat (u i))) (g : C N W s (fun i ↦ .rat (v i))) :
    C N W s (fun i ↦ .bit (decide (u i ≤ v i))) :=
  (h.pair g).comp (prim (h.pair g).fit .leQ .leQ (fun _ ↦ rfl) (fun _ ↦ rfl))

theorem valid {f : ∀ i, Fin (m i) → Row (n i)} {a : ∀ i, Row (n i)}
    (unit : C N W s (fun _ ↦ Seed.seed true)) (small : Time W n)
    (h : C N W s (fun i ↦ .vec (m i) fun j ↦ enc (f i j)))
    (g : C N W s (fun i ↦ enc (a i))) (pos : ∀ i, 0 < (a i).2) :
    C N W s (fun i ↦ .bit (decide (ValidAt (Set.range (f i)) (pt (a i))))) := by
  refine (h.len.all (P := fun i j ↦ ((f i j).2 : ℚ) ≤ ev (f i j) (pt (a i))) ?_).congr
    fun i ↦ by simp [leastModulusForAffinePricing_aux_valid]
  intro r l j
  have z := (h.lift l).get (j := fun i ↦ i.2) j
  have v := (unit.point small g pos).lift l
  refine z.snd.le ((unit.lift l).localSP (z.fst.pair v) ?_ fun D q ↦ q.fst.dot q.snd)
  have w := small.pull (Sigma.fst (β := fun i ↦ Fin (m i)))
  have a := (w.add w).add (.const 1)
  refine ((a.add a).add (.const 1)).mono fun i ↦ ?_
  simp [Value.integerVector,Value.words,Value.rats]

end leastModulusForAffinePricing_aux_Run

def leastModulusForAffinePricing_aux_grid (f : Fin n → Row k)
    (j : Fin ((n + k)^k)) : Row k :=
  square (Fin.append f pin ∘ finFunctionFinEquiv.symm j)

local notation "grid" => leastModulusForAffinePricing_aux_grid

theorem leastModulusForAffinePricing_aux_cover (f : Fin n → Row (k+1))
    (base : pin 0 ∈ Set.range f) (x : Fin (k+1) → ℚ) (feas : ValidAt (Set.range f) x) :
    ∃ j, ValidAt (Set.range f) (pt (grid f j)) ∧ pt (grid f j) 0 ≤ x 0 := by
  obtain ⟨a,y,sub,det,eq,ok,le⟩ := leastModulusForAffinePricing_aux_vertex
    (Set.finite_range f) base x feas
  have inc (i) : ∃ j, Fin.append f pin j = a i := by
    rcases sub i with ⟨u,h⟩|⟨u,h⟩
    · exact ⟨Fin.castAdd _ u,(Fin.append_left _ _ u).trans h⟩
    exact ⟨Fin.natAdd _ u,(Fin.append_right _ _ u).trans h⟩
  choose u hu using inc
  refine ⟨finFunctionFinEquiv u,?_⟩
  rw [leastModulusForAffinePricing_aux_grid,Equiv.symm_apply_apply,
    show Fin.append f pin ∘ u = a from funext hu, leastModulusForAffinePricing_aux_exact a y det eq]
  exact ⟨ok,le⟩

namespace leastModulusForAffinePricing_aux_counter

def digit (m a i : ℕ) := (a / m^i) % m

def carry (m a i : ℕ) := ∀ j < i, digit m a j + 1 = m

private theorem step {m a : ℕ} (pos : 0 < m) :
    (a+1) / m = a / m + if a % m + 1 = m then 1 else 0 := by
  have dec := Nat.mod_add_div a m
  have lt := Nat.mod_lt a pos
  split
  · have e : a+1 = m * (a/m+1) := by rw [Nat.mul_add,mul_one]; omega
    rw [e,Nat.mul_div_cancel_left _ pos]
  · have e : a+1 = (a%m+1) + m * (a/m) := by omega
    rw [e,Nat.add_mul_div_left _ _ pos,Nat.div_eq_of_lt (by omega)]
    simp

private theorem quotient {m : ℕ} (pos : 0 < m) (a i : ℕ) :
    (a+1) / m^i = a / m^i + if carry m a i then 1 else 0 := by
  induction i with
  | zero => simp [carry]
  | succ i ih =>
    have h : carry m a (i+1) ↔ carry m a i ∧ digit m a i + 1 = m := by
      simp only [carry,Nat.forall_lt_succ_right]
    rw [pow_succ,← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul,ih]
    by_cases g : carry m a i
    · rw [ite_eq_left g,step pos]
      simp [h,g,digit]
    simp [h,g]

theorem last {a m k : ℕ} (pos : 0 < m) (h : a < m^k) :
    carry m a k ↔ a+1 = m^k := by
  have t := quotient pos a k
  rw [Nat.div_eq_of_lt h,zero_add] at t
  by_cases eq : a+1 = m^k
  · rw [eq,Nat.div_self (pow_pos pos k)] at t
    split at t <;> simp_all
  rw [Nat.div_eq_of_lt (by omega : a+1 < m^k)] at t
  split at t <;> simp_all

private theorem next {m : ℕ} (pos : 0 < m) (a i : ℕ) :
    digit m (a+1) i =
      if carry m a i then (digit m a i + 1) % m else digit m a i := by
  unfold digit
  rw [quotient pos]
  split
  · exact (Nat.mod_add_mod ..).symm
  simp

variable {Ω : Type} {N W m k a : Ω → ℕ} {x : Ω → Value}

def digits (m a k : ℕ) :=
  Value.vec k fun i ↦ .idx (digit m a i.val)

theorem init (count : C N W x (fun i ↦ .idx (k i))) :
    C N W x (fun i ↦ digits (m i) 0 (k i)) := by
  exact count.vec fun _ _ j ↦ (j.sub j).congr fun _ ↦ by simp [digit]

theorem propagate (one : C N W x (fun _ ↦ .idx 1))
    (base : C N W x (fun i ↦ .idx (m i))) (d : C N W x (fun i ↦ digits (m i) (a i) (k i)))
    {j : Ω → ℕ} (h : C N W x (fun i ↦ .idx (j i))) (le : ∀ i, j i ≤ k i)
    (pos : ∀ i, 0 < m i) : C N W x (fun i ↦ .bit (decide (carry (m i) (a i) (j i)))) := by
  refine (h.all (P := fun i l ↦ digit (m i) (a i) l.val + 1 = m i) ?_).congr fun i ↦ ?_
  · intro r s l
    have z := (d.lift s).get (j := fun i ↦ ⟨i.2.val,i.2.isLt.trans_le (le i.1)⟩) l
    have u := (z.add (one.lift s)).test (base.lift s)
    refine (u.imp (Q := fun _ ↦ False) (l.bool false)).congr fun i ↦ ?_
    have := Nat.mod_lt (a i.1 / m i.1 ^ i.2.val) (pos i.1)
    rw [Value.bit.injEq,decide_eq_decide]
    simp only [digit,imp_false]
    omega
  rw [Value.bit.injEq,decide_eq_decide]
  simp only [carry,Fin.forall_iff]

theorem update (one : C N W x (fun _ ↦ .idx 1))
    (base : C N W x (fun i ↦ .idx (m i))) (d : C N W x (fun i ↦ digits (m i) (a i) (k i)))
    (pos : ∀ i, 0 < m i) : C N W x (fun i ↦ digits (m i) (a i + 1) (k i)) := by
  refine d.len.vec fun _ r l ↦ ?_
  have u := one.lift r
  have b := base.lift r
  have c := propagate u b (d.lift r) l (fun i ↦ i.2.isLt.le) fun i ↦ pos i.1
  have z := (d.lift r).get (j := fun i ↦ i.2) l
  refine (c.ite ((z.add u).mod b u (fun i ↦ pos i.1)) z).congr fun i ↦ ?_
  rw [next (pos i.1)]
  split <;> rfl

end leastModulusForAffinePricing_aux_counter

namespace leastModulusForAffinePricing_aux_Run

variable {Ω : Type} {N W d m : Ω → ℕ} {s : Ω → Value}

theorem table (unit : C N W s (fun _ ↦ Seed.seed true))
    (dim : C N W s (fun i ↦ .idx (d i))) (small : Time W d) :
    C N W s (fun i ↦ .vec (d i) fun j ↦ enc (pin j)) := by
  refine unit.localSP dim (small.add (.const 1)) fun E h ↦ ?_
  refine h.vec fun D l j ↦ Run.both (P := fun _ _ ↦ True) ?_ ((Run.zeroQ D).congr fun _ ↦ by
    simp [leastModulusForAffinePricing_aux_pin])
  refine (h.pull l).vector fun F r k ↦ ?_
  refine ((k.eqFin (j.pull r)).iteQ (Run.oneQ F) (Run.zeroQ F)).congr fun i ↦ ?_
  by_cases eq : i.2 = i.1.2 <;> simp [leastModulusForAffinePricing_aux_pin,eq]

end leastModulusForAffinePricing_aux_Run

def leastModulusForAffinePricing_aux_Q (l u : Fin n → ℤ) : ℤ :=
  2 + ∑ i, (u i - l i)

local notation "rad" => leastModulusForAffinePricing_aux_Q

private theorem leastModulusForAffinePricing_aux_Qpos {l u : Fin n → ℤ} (h : l ≤ u) :
    0 < rad l u :=
  add_pos_of_pos_of_nonneg (by decide) (sum_nonneg fun i _ ↦ sub_nonneg.mpr (h i))

def leastModulusForAffinePricing_aux_decode (l u : Fin n → ℤ) (v : Row (k+1)) :=
  fun i : Fin n ↦ l i + (v.1 0 / v.2 - 1) / (rad l u)^i.val % (rad l u)

local notation "decode" => leastModulusForAffinePricing_aux_decode

section

variable {Ω : Type} {E : Env Ω} {d m : Ω → ℕ} {F : ∀ i, Matrix (Fin (d i)) (Fin (m i)) ℤ}
  {t : ∀ i, Fin (d i) → ℤ} {p l u x : ∀ i, Fin (m i) → ℤ}
  {v : ∀ i, Row (d i+1)}

private theorem leastModulusForAffinePricing_aux_QCode
    (lo : SP E (fun i ↦ .integerVector (l i))) (hi : SP E (fun i ↦ .integerVector (u i))) :
    SP E (fun i ↦ .rat (rad (l i) (u i))) := by
  have h := lo.len.sumQ (x := fun i j ↦ (u i j : ℚ) - l i j) fun _ r j ↦
    ((hi.pull r).entry j).subQ ((lo.pull r).entry j)
  refine (((Run.oneQ E).addQ (Run.oneQ E)).addQ h).congr fun _ ↦ ?_
  simp [leastModulusForAffinePricing_aux_Q,one_add_one_eq_two]

private theorem leastModulusForAffinePricing_aux_powerCode {j : Ω → ℕ} {a : Ω → ℤ}
    (h : SP E (fun i ↦ .rat (a i))) (b : SP E (fun i ↦ .idx (j i))) :
    SP E (fun i ↦ .rat (a i ^ j i : ℤ)) :=
  (b.prodQ (x := fun i _ ↦ (a i : ℚ)) (fun _ r _ ↦ h.pull r)).congr fun _ ↦ by simp

theorem leastModulusForAffinePricing_aux_profitCode
    (pr : SP E (fun i ↦ .integerVector (p i)))
    (lo : SP E (fun i ↦ .integerVector (l i))) (hi : SP E (fun i ↦ .integerVector (u i)))
    (hx : SP E (fun i ↦ .integerVector (x i))) :
    SP E (fun i ↦ .rat (refinedProfit (p i) (l i) (u i) (x i))) := by
  have hq := leastModulusForAffinePricing_aux_QCode lo hi
  have a := leastModulusForAffinePricing_aux_powerCode hq pr.len
  have b := pr.len.sumQ (x := fun i j ↦ min ((p i j : ℚ) * l i j) ((p i j : ℚ) * u i j))
    fun _ r j ↦ (((pr.pull r).entry j).mulQ ((lo.pull r).entry j)).minQ
      (((pr.pull r).entry j).mulQ ((hi.pull r).entry j))
  have c := pr.len.sumQ (x := fun i j ↦ ((rad (l i) (u i)^j.val : ℤ) : ℚ) *
      ((x i j : ℚ) - l i j)) fun _ r j ↦
    (leastModulusForAffinePricing_aux_powerCode (hq.pull r) j).mulQ
      (((hx.pull r).entry j).subQ ((lo.pull r).entry j))
  refine (((Run.oneQ E).addQ (a.mulQ ((pr.dot hx).subQ b))).addQ c).congr fun _ ↦ ?_
  simp [refinedProfit,leastModulusForAffinePricing_aux_Q,dotProduct]

theorem leastModulusForAffinePricing_aux_entryCode
    (data : SP E (fun i ↦ sliceInput (F i) (t i) (p i) (l i) (u i)))
    (hx : SP E (fun i ↦ .integerVector (x i))) :
    SP E (fun i ↦ enc (entry (F i) (t i) (p i) (l i) (u i) (x i))) := by
  have b := data.snd.snd
  have h := leastModulusForAffinePricing_aux_profitCode b.fst b.snd.fst b.snd.snd hx
  have z := (data.fst.matrixVecZ hx).subHeights data.snd.fst
  refine (((Run.oneQ E).consQ z).both h).congr fun i ↦ congrArg₂ Value.pair ?_ rfl
  apply congrArg Value.rats
  ext j
  cases j using Fin.cases <;> simp [leastModulusForAffinePricing_aux_entry]

theorem leastModulusForAffinePricing_aux_objectiveCode
    (data : SP E (fun i ↦ sliceInput (F i) (t i) (p i) (l i) (u i)))
    (hv : SP E (fun i ↦ enc (v i))) :
    SP E (fun i ↦ .integerVector (obj (F i) (p i) (l i) (u i) (v i))) := by
  have b := data.snd.snd
  have hq := leastModulusForAffinePricing_aux_QCode b.snd.fst b.snd.snd
  have a := leastModulusForAffinePricing_aux_powerCode hq b.fst.len
  refine b.fst.len.vector fun D r j ↦ ?_
  have c := ((a.pull r).mulQ ((b.fst.pull r).entry j)).addQ
    (leastModulusForAffinePricing_aux_powerCode (hq.pull r) j)
  have h := (data.fst.len.pull r).sumQ
    (x := fun i k ↦ ((F i.1 k i.2 : ℚ) * (v i.1).1 k.succ)) fun G g k ↦
      ((((data.fst.pull r).pull g).get (i := fun i ↦ i.2) k).entry (j.pull g)).mulQ
        (((hv.fst.pull r).pull g).entry (j := fun i ↦ i.2.succ) (k.add (Run.one G)))
  refine (((hv.snd.pull r).mulQ c).subQ h).congr fun _ ↦ ?_
  simp [leastModulusForAffinePricing_aux_objective,leastModulusForAffinePricing_aux_Q,
    mulVec,dotProduct]

theorem leastModulusForAffinePricing_aux_decodeCode
    (hs : ∀ i, E.oracle i = silent) (lo : SP E (fun i ↦ .integerVector (l i)))
    (hi : SP E (fun i ↦ .integerVector (u i))) (hv : SP E (fun i ↦ enc (v i)))
    (order : ∀ i, l i ≤ u i) (pos : ∀ i, 0 < (v i).2) :
    ISP E (fun i ↦ .integerVector (decode (l i) (u i) (v i))) := by
  have hq := leastModulusForAffinePricing_aux_QCode lo hi
  have hp := fun i ↦ leastModulusForAffinePricing_aux_Qpos (order i)
  have z := hv.fst.entry (j := fun _ ↦ 0) (Run.zero E)
  refine (((z.both hv.snd).integer hs).divMod pos).share hs fun D r a ↦ ?_
  have first := (a.fst.subQ (Run.oneQ D)).congr
    (y := fun i ↦ .rat ((v i).1 0 / (v i).2 - 1 : ℤ)) fun _ ↦ by simp
  refine ((lo.len.pull r).integer (r.silent hs)).vec fun G g j ↦ ?_
  have quiet := g.silent (r.silent hs)
  have q := (hq.pull r).pull g
  have pow := leastModulusForAffinePricing_aux_powerCode q j
  refine ((((first.pull g).both pow).integer quiet).divMod
    (fun i ↦ pow_pos (hp i.1) i.2.val)).share quiet fun H h b ↦ ?_
  have quiet' := h.silent quiet
  refine (((b.fst.both (q.pull h)).integer quiet').divMod
    (fun i ↦ hp i.1)).share quiet' fun K k c ↦ ?_
  exact ((((((lo.pull r).pull g).entry j).pull h).pull k).addQ c.snd).congr
    (fun i ↦ by simp [leastModulusForAffinePricing_aux_decode]) |>.integer (k.silent quiet')

end

namespace leastModulusForAffinePricing_aux_Run

theorem cons {Ω : Type} {N W m : Ω → ℕ} {s x : Ω → Value}
    {v : ∀ i, Fin (m i) → Value} (unit : C N W s (fun _ ↦ Seed.seed true))
    (a : C N W s x) (b : C N W s (fun i ↦ .vec (m i) (v i))) :
    C N W s (fun i ↦ .vec (m i+1) (Fin.cons (x i) (v i))) := by
  refine (b.len.add unit.fst).vec ?_
  intro r l j
  let P := fun i : Steps (fun a ↦ m a + 1) ↦ i.2.val < 1
  have one := unit.fst.lift l
  refine (j.test one).branch ?_ ?_
  · refine ((a.lift l).on P).congr fun i ↦ ?_
    have e : i.1.2 = 0 := Fin.ext (Nat.lt_one_iff.mp i.2)
    simp [e]
  · let k := fun i : {i // ¬ P i} ↦ (⟨i.1.2.val-1,by
      have : i.1.2.val < m i.1.1 + 1 := i.1.2.isLt
      have : ¬ i.1.2.val < 1 := i.2
      omega⟩ : Fin (m i.1.1))
    refine (((b.lift l).on _).get (j := k) ((j.sub one).on _)).congr fun i ↦ ?_
    have e : (k i).succ = i.1.2 := Fin.ext (Nat.sub_add_cancel (not_lt.mp i.2))
    dsimp only [Function.comp_apply]
    rw [← e,Fin.cons_succ]

end leastModulusForAffinePricing_aux_Run

/-- Data common to every iteration. The last fields are only used to
justify the running time and the stopping rule. -/
structure leastModulusForAffinePricing_aux_Problem where
  n : ℕ
  k : ℕ
  F : Matrix (Fin k) (Fin n) ℤ
  t : Fin k → ℤ
  p : Fin n → ℤ
  l : Fin n → ℤ
  u : Fin n → ℤ
  X : Set (Fin n → ℤ)
  M : ℕ
  m : ℕ
  count : Bool
  order : l ≤ u
  box : X ⊆ Set.Icc l u
  le : m ≤ M
  pos : 1 ≤ m
  cert : ∃ z q, ExactPriceCertificate X F t (refinedProfit p l u) m z q
  least : ∀ j : ℕ, 1 ≤ j → ∀ z q, ExactPriceCertificate X F t (refinedProfit p l u) j z q → m ≤ j

local notation "Problem" => leastModulusForAffinePricing_aux_Problem

namespace leastModulusForAffinePricing_aux_Problem

variable (I : Problem)

def src := start (sliceInput I.F I.t I.p I.l I.u)

def a := refinedProfit I.p I.l I.u

def levels := (I.F.mulVec '' I.X).ncard

def N := I.n + I.levels + I.m + I.k + 2

def big := I.N^(I.k+1)

def W := I.n + I.k + I.src.width + I.m.size

def call (q : Value) (c : Cost) (v : Value) :=
  pricingOracle I.X I.F I.t I.count q c v ∧
    ∀ (j : ℕ) (x : Value), q = .pair (.bit true) (.pair (.idx j) x) → j ≤ I.M

theorem finite : I.X.Finite := (Set.finite_Icc I.l I.u).subset I.box

theorem work : I.n + I.levels + I.m + I.k + 2 ≤ I.N := le_rfl

theorem width (x : Fin I.n → ℤ) (hx : x ∈ I.X) :
    (Value.integerVector x).width ≤ I.src.width := by
  have l : (Value.integerVector I.l).width ≤ I.src.width := by
    simp only [src,start,sliceInput,Value.width]
    omega
  have u : (Value.integerVector I.u).width ≤ I.src.width := by
    simp only [src,start,sliceInput,Value.width]
    omega
  apply Finset.sup_le
  intro i _
  have h : I.l i ≤ x i := (I.box hx).1 i
  have g : x i ≤ I.u i := (I.box hx).2 i
  change RationalTape.ratSize (x i) ≤ _
  rcases le_total (x i) 0 with neg|pos
  · refine le_trans ?_ ((Value.rats_entry (fun j ↦ (I.l j : ℚ)) i).trans l)
    simp only [RationalTape.ratSize,Rat.num_intCast,Rat.den_intCast]
    exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.size_le_size (by omega)) _) _
  · refine le_trans ?_ ((Value.rats_entry (fun j ↦ (I.u j : ℚ)) i).trans u)
    simp only [RationalTape.ratSize,Rat.num_intCast,Rat.den_intCast]
    exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.size_le_size (by omega)) _) _

def cut (j : ℕ) (x : Fin I.n → ℤ) : Row (I.k+1) :=
  if I.F *ᵥ x ∈ residue I.t j then entry I.F I.t I.p I.l I.u x else pin 0

theorem cutCode {Ω : Type} {E : Env Ω} {U : Ω → Problem} {j : Ω → ℕ}
    {x : ∀ i, Fin (U i).n → ℤ} (hs : ∀ i, E.oracle i = silent)
    (arg : SP E (fun i ↦ (U i).src)) (hj : SP E (fun i ↦ .rat (j i)))
    (hx : SP E (fun i ↦ .integerVector (x i))) (pos : ∀ i, 1 ≤ j i) :
    ISP E (fun i ↦ enc ((U i).cut (j i) (x i))) := by
  have residual := (arg.snd.fst.matrixVecZ hx).subHeights arg.snd.snd.fst
  have eligible := ISP.commonDivisor hs residual hj
  refine eligible.share hs fun D r ok ↦ ?_
  have test := ok.iff (B := fun i ↦ (U i).F *ᵥ x i ∈ residue (U i).t (j i)) (by
    intro i
    constructor
    · rintro ⟨_,h⟩
      choose w hw using h
      exact ⟨w,sub_eq_iff_eq_add'.mp (funext fun a ↦ by rw [hw,Pi.smul_apply,nsmul_eq_mul])⟩
    rintro ⟨w,e⟩
    exact ⟨pos i,fun a ↦ ⟨w a,by rw [e,add_sub_cancel_left,Pi.smul_apply,nsmul_eq_mul]⟩⟩)
  have pin0 : SP D (fun i ↦ enc (pin (0 : Fin ((U i).k + 1)))) := by
    have zeros := (arg.snd.fst.len.pull r).zeroHeights
    refine (((Run.oneQ D).consQ zeros).both (Run.zeroQ D)).congr fun i ↦ ?_
    refine congrArg₂ Value.pair (congrArg Value.rats (funext fun a ↦ ?_)) ?_
    · cases a using Fin.cases <;> simp [leastModulusForAffinePricing_aux_pin]
    simp [leastModulusForAffinePricing_aux_pin]
  refine ((test.ite (leastModulusForAffinePricing_aux_entryCode (arg.snd.pull r) (hx.pull r))
    pin0).congr ?_).integer (r.silent hs)
  intro i
  unfold cut
  split <;> rfl

end leastModulusForAffinePricing_aux_Problem
end leastModulusForAffinePricing_aux_data
end GroupOptimization.DeltaModularIP.StableBox
end
