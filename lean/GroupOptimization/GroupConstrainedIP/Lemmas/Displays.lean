import GroupOptimization.GroupConstrainedIP.Lemmas.Median
import GroupOptimization.GroupConstrainedIP.Lemmas.InverseDerivatives
import GroupOptimization.GroupConstrainedIP.Lemmas.CyclePackingsAndMissingGains
import GroupOptimization.GroupConstrainedIP.Lemmas.FewMinorValues

/-!
# Numbered identities and inequalities within proofs
-/

noncomputable section

namespace GroupOptimization.GroupConstrainedIP

open Polyhedra Matrix IP GroupSFM GainGraphs ResiduePatterns
open scoped Classical

section Dual
variable {G : Type} [AddCommGroup G] {n e k : ℕ}

private theorem averageMinimum {ι : Type} (s : Finset ι) (f w : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hs : ∑ i ∈ s, w i = 1) :
    (∀ i ∈ s, (∑ j ∈ s, w j * f j) ≤ f i) ↔
      ∀ i ∈ s, 0 < w i → ∀ j ∈ s, f i ≤ f j := by
  let b := ∑ j ∈ s, w j * f j
  constructor
  · intro h i hi hp j hj
    have hsum : ∑ l ∈ s, w l * (f l - b) = 0 := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hs, one_mul]
      exact sub_self _
    have hn : ∀ l ∈ s, 0 ≤ w l * (f l - b) :=
      fun l hl ↦ mul_nonneg (hw l hl) (sub_nonneg.mpr (h l hl))
    have he := (Finset.sum_eq_zero_iff_of_nonneg hn).mp hsum i hi
    exact (sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hp.ne')).le.trans (h j hj)
  · intro h i hi
    calc
      _ ≤ ∑ j ∈ s, w j * f i := by
        apply Finset.sum_le_sum
        intro j hj
        rcases (hw j hj).eq_or_lt with he|hp
        · simp [← he]
        exact mul_le_mul_of_nonneg_left (h j hj hp i hi) hp.le
      _ = f i := by rw [← Finset.sum_mul, hs, one_mul]

private theorem lowerOnHull (p : Vec ℝ 3) (b : ℝ)
    (S : Set (Vec ℝ 3 × ℝ)) (h : ∀ z ∈ S, b ≤ z.2 - p ⬝ᵥ z.1) :
    ∀ z ∈ convexHull ℝ S, b ≤ z.2 - p ⬝ᵥ z.1 := by
  let H := {z : Vec ℝ 3 × ℝ | b ≤ z.2 - p ⬝ᵥ z.1}
  have hc : Convex ℝ H := by
    rintro x hx y hy a c ha hc he
    change b ≤ _ - _ at hx hy ⊢
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      dotProduct_add, dotProduct_smul, smul_eq_mul]
    nlinarith [mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left hy hc,
      congrArg (fun t ↦ t*b) he]
  exact fun _ hz ↦ convexHull_min (t := H) (fun z hz ↦ h z hz) hc hz

/-- Equation (4.3). A linked feasible point is optimal exactly when the ordinary
component minimizes the tilted cost on the interval polytope and each distribution
is supported on tilted trace minimizers. Fixing the table components in the first
comparison cancels all terms independent of the ordinary component. -/
theorem tiltedMinimizers :
  ∀ (P : TableGraph G n e k) mode B J z π, GraphProblem P mode → PrimalDual P mode B J z π →
    ∀ w, ProductDomain P mode B J w → (∀ σ, tilted P mode σ w = tilted P mode 0 w) →
    let Ω := fun j ↦ (P.table j).domain.filter fun q ↦ (J j).holds (intVec ℝ q)
    let f := fun j q ↦ (traceCost (P.table j) q : ℝ)
    let price := fun j i ↦ match mode with
      | .inl _ => π.1 (P.terminals j i)
      | .inr _ => π.2 j i
    ∀ ρ : Fin k → Triple → ℝ, (∀ j, (∀ q ∈ Ω j, 0 ≤ ρ j q) ∧
      (∑ q ∈ Ω j, ρ j q) = 1 ∧ (∑ q ∈ Ω j, ρ j q • intVec ℝ q) = w.q j ∧
      (∑ q ∈ Ω j, ρ j q * f j q) = w.price j) →
    (tilted P mode 0 w = tilted P mode 0 z ↔
      (∀ v, ProductDomain P mode B J v →
        tilted P mode π w ≤ tilted P mode π { w with x := v.x, φ := v.φ }) ∧
      ∀ j, ∀ q ∈ Ω j, 0 < ρ j q → ∀ r ∈ Ω j,
        f j q - price j ⬝ᵥ intVec ℝ q ≤ f j r - price j ⬝ᵥ intVec ℝ r) := by
  intro P mode B J z π _ hz w hw hlink Ω f price ρ hρ
  let term (j : Fin k) (q : Vec ℝ 3) (c : ℝ) := c - price j ⬝ᵥ q
  let value (j : Fin k) (q : Triple) := term j (intVec ℝ q) (f j q)
  let table (v : RelaxationPoint n e k) j := term j (v.q j) (v.price j)
  let base (v : RelaxationPoint n e k) := tilted P mode π {v with q := 0, price := 0}
  have splitCost (v : RelaxationPoint n e k) :
      tilted P mode π v = base v + ∑ j, table v j := by
    cases mode <;> simp [base, table, term, price, tilted, dotProduct, mul_sub,
      Finset.sum_sub_distrib] <;> ring
  have he (j) : (∑ q ∈ Ω j, ρ j q * value j q) = table w j := by
    obtain ⟨_,_,hq,hf⟩ := hρ j
    unfold table value term
    rw [← hq, ← hf, dotProduct_sum]
    simp only [mul_sub, Finset.sum_sub_distrib, dotProduct_smul, smul_eq_mul]
  have hmin (j) := averageMinimum (Ω j) (value j) (ρ j) (hρ j).1 (hρ j).2.1
  simp_rw [he] at hmin
  constructor
  · intro h
    have hv (v) (hv : ProductDomain P mode B J v) : tilted P mode π w ≤ tilted P mode π v :=
      (hlink π).le.trans (h.le.trans (hz.2.2 v hv))
    constructor
    · intro v hv'
      apply hv
      exact ⟨hv'.1,hv'.2.1,hv'.2.2.1,hw.2.2.2⟩
    intro j
    apply (hmin j).mp
    intro r hr
    let v := {w with q := Function.update w.q j (intVec ℝ r),
                     price := Function.update w.price j (f j r)}
    have hv' : ProductDomain P mode B J v := by
      refine ⟨hw.1,hw.2.1,hw.2.2.1,?_⟩
      intro l
      by_cases hlj : l = j
      · subst l
        simp only [v, Function.update_self]
        exact subset_convexHull ℝ _ ⟨r,Finset.mem_filter.mp hr,rfl⟩
      · simpa [v, hlj] using hw.2.2.2 l
    have hl := hv v hv'
    rw [splitCost, splitCost, show base v = base w from rfl, add_le_add_iff_left] at hl
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
      ← Finset.add_sum_erase _ (table v) (Finset.mem_univ j)] at hl
    have hsame : ∑ i ∈ Finset.univ.erase j, table v i =
        ∑ i ∈ Finset.univ.erase j, table w i := by
      apply Finset.sum_congr rfl
      intro i hi
      simp [table,v,(Finset.mem_erase.mp hi).1]
    rw [hsame,add_le_add_iff_right] at hl
    simpa [table,value,v] using hl
  · rintro ⟨hbase,ht⟩
    have hle : base w ≤ base z := by
      have hv := hbase z hz.1
      rw [splitCost, splitCost] at hv
      exact le_of_add_le_add_right hv
    have ht' (j) : table w j ≤ table z j := by
      have hpoint := (hmin j).mpr (ht j)
      apply lowerOnHull (price j) (table w j) _ _ _ (hz.1.2.2.2 j)
      rintro _ ⟨r,hr,rfl⟩
      exact hpoint r (Finset.mem_filter.mpr hr)
    rw [← hlink π, ← hz.2.1 π]
    apply le_antisymm
    · rw [splitCost,splitCost]
      exact add_le_add hle (Finset.sum_le_sum fun j _ ↦ ht' j)
    · rw [hz.2.1 π]
      exact hz.2.2 w hw

end Dual

section Walk
variable {V E G : Type} [Fintype V] [Fintype E] [AddCommGroup G] [Fintype G]

/-- Equation (7.2). Differentiate in the variable of the arc from u to v. -/
theorem arcIdentity :
  ∀ (D : GainMultidigraph V E G) (A B : Finset V) (χ : AddChar G ℂ),
    let Z := linkageMatrix D A B 1 - linkageMatrix D A B χ
    χ ≠ 1 → Z.rank ≤ Fintype.card G - 2 → ∀ a b, a ᵥ* Z = 0 → Z *ᵥ b = 0 →
    ∀ e, nullProduct D A B 1 a b (D.tail e) (D.head e) =
      algebraMap ℂ (FunctionFieldOfGraph V E) (χ (D.gain e)) *
        nullProduct D A B χ a b (D.tail e) (D.head e) := by
  intro D A B χ _ _ _ a b ha hb
  exact Borders.arc D A B χ a b ha hb

/-- Equation (7.3). Differentiate in the vertex variable at v. -/
theorem vertexIdentity :
  ∀ (D : GainMultidigraph V E G) (A B : Finset V) (χ : AddChar G ℂ),
    let Z := linkageMatrix D A B 1 - linkageMatrix D A B χ
    χ ≠ 1 → Z.rank ≤ Fintype.card G - 2 → ∀ a b, a ᵥ* Z = 0 → Z *ᵥ b = 0 →
    ∀ v, nullProduct D A B 1 a b v v = nullProduct D A B χ a b v v := by
  intro D A B χ _ _ _ a b ha hb
  exact Borders.vertex D A B χ a b ha hb

end Walk

section Switching

variable {G : Type} [AddCommGroup G] [Fintype G] {n e k m κ : ℕ} {P : TableGraph G n e k}

private theorem survivorPrices (T : Survivor P m κ) (i : Fin T.f) :
    0 ≤ T.D.price.val i := by
  obtain ⟨⟨R,hr,⟨_,hp,_⟩,_,ht⟩,_,_,_,hg⟩ := T.test
  obtain ⟨_,_,_,_,_,_,_,hpos,htab,_⟩ := hr
  have hi : testArc T.D i ∈ Finset.univ.val.map (testArc T.D) :=
    Multiset.mem_map.mpr ⟨i,Finset.mem_univ i,rfl⟩
  rw [hg] at hi
  change 0 ≤ (testArc T.D i).cost
  rcases Multiset.mem_add.mp hi with h | h
  · obtain ⟨a,_,he⟩ := Multiset.mem_map.mp h
    rw [← he]
    change 0 ≤ P.price.val a
    rw [hp]
    exact (hpos a).le
  · obtain ⟨j,_,hj⟩ := Multiset.mem_bind.mp h
    obtain ⟨a,_,ha⟩ := Multiset.mem_bind.mp hj
    obtain ⟨t,_,he⟩ := Multiset.mem_map.mp ha
    rw [← he]
    let w := (P.table j).row a
    change 0 ≤ w.c
    obtain ⟨⟨b,hb⟩,_⟩ := (ht j w.q w.h w.c).mp ⟨a,rfl⟩
    have h := (htab j).2 b
    rw [hb] at h
    exact h

private theorem survivorScale (T : Survivor P m κ) : 0 < T.scale := by
  obtain ⟨c,hc,_,i,_,he⟩ := T.test.2.2.1
  unfold Survivor.scale
  rw [he]
  unfold α
  positivity

private theorem switchAlong (T : Survivor P m κ) (u v : Fin n)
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
  have hscale := survivorScale T
  have hle (a : Fin T.f) : T.y.val (D.head a) ≤ T.dist a :=
    le_add_of_nonneg_left (div_nonneg (survivorPrices T a) hscale.le)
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

end Switching

/-- Equation (9.4). In Case 2 of Claim 9.D switch by the gains of shortest paths from u. -/
theorem shortReturnSwitch :
  ∀ {G : Type} [AddCommGroup G] [Fintype G] {n e k m κ : ℕ} {P : TableGraph G n e k}
    (T : Survivor P m κ) B S, CellBranch T B → Cell T B S → ∀ p ∈ B.pairs, CoversCell T p S →
    NearBy T.D.D T.dist p.v p.u (5*δ) →
    ∀ φ : Fin n → G, (∀ w ∈ S, ∃ Q : ArcPath T.D.D, Q.start = p.u ∧ Q.finish = w ∧
      Q.toWalk.gain = φ w ∧ ∀ W : Walk T.D.D, W.start = p.u → W.finish = w →
        (Q.arcs.map T.dist).sum ≤ (W.arcs.map T.dist).sum) → SwitchesInto T S φ := by
  intro G _ _ n e k m κ P T B S hB _ p hp hcover hret φ hφ i hi hj hne hc
  obtain ⟨W,hw,hw',hwc⟩ := hret
  refine switchAlong T p.u p.v i hne hc W hw hw' hwc φ ?_
  intro x hx
  have hm : x ∈ S := by rcases hx with rfl|rfl <;> assumption
  have hplus := ((hB.2.1.2 p hp).2 true).2.1
  have hminus := ((hB.2.1.2 p hp).2 false).2.1
  have hf : NearBy T.D.D T.dist p.u x p.plus := hcover true hm
  have hb : NearBy T.D.D T.dist x p.v p.minus := hcover false hm
  obtain ⟨R,hr,hr',br⟩ := hb
  obtain ⟨Q,hq,hq',bq⟩ := hf
  obtain ⟨L,hl,hl',hg,hmin⟩ := hφ x hm
  exact ⟨⟨L.toWalk,hl,hl',hg,(hmin Q hq hq').trans (bq.trans hplus)⟩, R,hr,hr',br.trans hminus⟩

/-- Equation (C.3). A lower median is the least value at which at least half the inputs
have been counted. This definition includes multiplicities. -/
def LowerMedian {V : Type} (I : Finset V) (d : V → ℤ) (μ : ℤ) :=
  I.card ≤ 2 * (I.filter fun x ↦ d x ≤ μ).card ∧ 2 * (I.filter fun x ↦ d x < μ).card < I.card

/-- Equation (C.3). Exclude two clusters at each end of the run between consecutive samples. -/
theorem medianBracket :
  ∀ {V E : Type} [Fintype V] [Fintype E] {D : GainMultidigraph V E Unit} {a : ClosingSizes}
    (C : Closing D a),
    let run := (a.r+1)*(a.u+4)+4
    let gap := (2*a.r+1)*run
    ∀ (i : ℕ) (s t : Fin a.p) (μ ν : ℤ) (b : ℕ), s.val = i*(gap+1) →
      t.val = s.val + gap + 1 → s.val < b → b + run ≤ t.val →
      LowerMedian (C.P.cluster s).I C.d μ → LowerMedian (C.P.cluster t).I C.d ν →
      (∀ j : Fin a.p, b ≤ j.val → j.val < b + run →
        ∀ x ∈ (C.P.cluster j).part.nodes, x ∉ C.X μ ∪ C.X (ν-1)) →
      ∀ j : Fin a.p, b+2 ≤ j.val → j.val+2 < b + run →
        ∀ x ∈ (C.P.cluster j).part.nodes, ν ≤ C.d x ∧ C.d x ≤ μ := by
  intro V E _ _ D a C run gap _ s t μ ν b _ _ hs ht hm hn h j hj hj' x hx
  let l : Fin a.p := ⟨j.val-1,by omega⟩
  let r : Fin a.p := ⟨j.val+1,by omega⟩
  let r' : Fin a.p := ⟨j.val+2,by omega⟩
  have clean (i : Fin a.p) (hi : b ≤ i.val) (hi' : i.val < b+run) :
      C.clean μ i ∧ C.clean (ν-1) i :=
    ⟨fun y hy hy' ↦ h i hi hi' y hy (Finset.mem_union_left _ hy'),
     fun y hy hy' ↦ h i hi hi' y hy (Finset.mem_union_right _ hy')⟩
  have hc := clean j (by omega) (by omega)
  have hl := clean l (by unfold l; simp; omega) (by unfold l; simp; omega)
  have hr := clean r (by unfold r; simp; omega) (by unfold r; simp; omega)
  constructor
  · have h₁ : 2*(C.low (ν-1) (C.P.cluster t).I).card < a.W := by
      exact (show 2*(C.low (ν-1) (C.P.cluster t).I).card <
        (C.P.cluster t).I.card by simpa [Closing.low,Int.le_sub_one_iff] using hn.2).trans_eq
          (C.P.cluster t).size.1
    exact Int.sub_one_lt_iff.mp (C.lower (ν-1) j r r' t rfl rfl
      (show r'.val ≤ t.val by simp [r']; omega) h₁ hc.2 hr.2 x hx)
  · exact C.upper μ s l j (show s.val ≤ l.val by simp [l]; omega)
      (by simp [l]; omega) ((C.P.cluster s).size.1.symm.trans_le hm.1) hl.1 hc.1 x hx

/-- Equation (I.2). Use the ternary pair T,U constructed entrywise from (I.1).
Take the coefficients of any square subdeterminant in T + λU. -/
theorem twoUnitBounds :
  ∀ {p n : ℕ} (A : Mat ℤ p n) r a ν, ChosenBasis A r a ν →
    let ζ := a+1
    let d := ν*ζ-1
    let M := overQ A * (overQ (A.submatrix r id))⁻¹
    ∀ T U : Mat ℤ p n, (∀ i j,
      (d : ℚ) * M i j = (↑(d * T i j + ζ * U i j) : ℚ) ∧
      ((T i j = 0 ∧ U i j = 0) ∨ ∃ l, ∃ s : ℤ, |s| = 1 ∧
        T i j = s * (magnitudePairs ν l).1 ∧ U i j = s * (magnitudePairs ν l).2)) →
      ∀ k (I : Fin k → Fin p) (J : Fin k → Fin n) (σ ξ : ℤ),
        (∀ t : ℤ, ((T + t • U).submatrix I J).det = σ + t * ξ) →
          |σ| ≤ 1 ∧ |ξ + (ν-1)*σ| ≤ 1 := by
  intro p n A r a ν h ζ d M T U hp k I J σ ξ hdet
  obtain ⟨hr,hy,hn,_⟩ := h.scaled
  let Y := Affine.numerator A r
  have he : Y = d • T + ζ • U := by
    have hb : |(A.submatrix r id).det| = d := h.2.2.2.2.2.1
    have hh : overQ Y = (d : ℚ) • M := Affine.numerator_cast hr.ne hb
    ext i j
    have h' : (Y i j : ℚ) = (d : ℚ) * M i j := congrFun (congrFun hh i) j
    exact (Int.cast_inj (α := ℚ)).mp (h'.trans (hp i j).1)
  have he' (i j) : Y i j = d * T i j + ζ * U i j := congrFun (congrFun he i) j
  have hu (i j) : |T i j| ≤ 1 ∧ |U i j| ≤ 1 := by
    rcases (hp i j).2 with ⟨h₁,h₂⟩ | ⟨l,s,hs,h₁,h₂⟩
    · simp [h₁,h₂]
    have hh : |Y i j| ≠ 1 := hn i j
    rw [he' i j,h₁,h₂] at hh
    rw [h₁,h₂,abs_mul,abs_mul,hs,one_mul,one_mul]
    have hν : ν = 1 ∨ ν = 2 := hr.branch
    fin_cases l
    · exfalso
      apply hh
      simp [magnitudePairs,d,ζ]
      convert hs using 2
      ring
    all_goals rcases hν with rfl|rfl <;> norm_num [magnitudePairs]
  have hc := hy.cross hr he (fun i j ↦ (hu i j).2)
  obtain ⟨ht,hs⟩ := hy.controlWith Affine.tuFromObstruction hr he (fun i j ↦ (hu i j).1) hc
  have hσ : (T.submatrix I J).det = σ := by simpa using hdet 0
  have hξ : Affine.slope (T.submatrix I J) (U.submatrix I J) = ξ := by
    have h₁ := hdet (-1)
    rw [neg_one_smul, ← sub_eq_add_neg, submatrix_sub] at h₁
    change (T.submatrix I J - U.submatrix I J).det = σ + -1 * ξ at h₁
    rw [Affine.slope,hσ,h₁]
    ring
  have hb := hs k I J
  change |(1-ν)*_ - Affine.slope (T.submatrix I J) (U.submatrix I J)| ≤ 1 at hb
  rw [hσ,hξ,show (1-ν)*σ - ξ = -(ξ+(ν-1)*σ) by ring,abs_neg] at hb
  exact ⟨hσ ▸ Affine.tu_minor ht I J,hb⟩

end GroupOptimization.GroupConstrainedIP
