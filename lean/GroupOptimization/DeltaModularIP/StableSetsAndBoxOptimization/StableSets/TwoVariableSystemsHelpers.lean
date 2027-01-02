import GroupOptimization.DeltaModularIP.CutTheoremForSignedGraphs.UnbalancedClosedWalksHelpers
import GroupOptimization.DeltaModularIP.StableSetsAndBoxOptimization.StableSets.SimultaneousStableSetsHelpers
import GroupOptimization.DeltaModularIP.Shared.Stable.BoxBranch
import GroupOptimization.DeltaModularIP.Shared.Terrain.FarmExceptions

noncomputable section

namespace GroupOptimization.DeltaModularIP.StableBox

open Matrix Module GroupSFM.Machine ResiduePatterns
open Polyhedra (intVec ratVec)
open Circuits (realMat)
open scoped Classical Pointwise

variable {n m t k g ν : ℕ} {E G : Type}

variable {H : SimpleGraph (Fin n)} {K : Type} [Ring K]

open oddCyclePackingLP_aux_Proof
open stableSetsWithPackingCertificate_aux_data
open simultaneousStableSets_aux_data

namespace twoVariableSystems_aux_data

open StableBoxApp Finset

variable {q : ℕ} [AddCommGroup G] [Fintype G] {R : Readings n m} {c : Fin n → ℤ}
  {ψ : (Fin n → ℤ) → G} {r : G} {s : Fin n → ℝ} {x : Fin n → ℤ}

private theorem twoVariableSystems_aux_cost (h : CommonBox q g ν R c ψ r s x)
    (J : Finset ℕ) (sub : J ⊆ levels (intVec ℝ x - s))
    (quiet : ∀ j ∈ J, ∀ i, (R.lower i).isSome →
      R.A i ⬝ᵥ signedThreshold (intVec ℝ x - s) j = 0) :
    c ⬝ᵥ (∑ j ∈ J, signedThreshold (intVec ℝ x - s) j) ≤ 0 := by
  let a := intVec ℝ x - s
  let v := ∑ j ∈ J, signedThreshold a j
  let y := realMat R.A *ᵥ s
  let d := realMat R.A *ᵥ intVec ℝ v
  have star : s ∈ R.Q := h.vertex.1
  have cast (i) : d i = ((R.A i ⬝ᵥ v : ℤ) : ℝ) := by
    change intVec ℝ (R.A i) ⬝ᵥ intVec ℝ v = _
    simp [intVec,dotProduct]
  have slack (i) (pos : 0 < d i) : y i < (R.upper i : ℝ) := by
    by_contra! hi
    have neg : intVec ℝ (R.A i) ⬝ᵥ a ≤ 0 := by
      unfold a
      rw [dotProduct_sub]
      exact sub_nonpos.mpr ((h.feasible i).1.trans hi)
    exact pos.not_ge (by
      rw [cast, Int.cast_nonpos]
      unfold v
      rw [dotProduct_sum]
      exact sum_nonpos fun j hj ↦
        ((signedThresholdReadings R c ψ r s x h (R.A i) (R.isReading i)).1 j (sub hj)).2 neg)
  let bound := fun i ↦ if 0 < d i then ((R.upper i : ℝ) - y i) / d i else 1
  let B := insert (1 : ℝ) (univ.image bound)
  obtain ⟨ε,hε,small⟩ := B.exists_min_image id ⟨1,mem_insert_self ..⟩
  have pos : 0 < ε := by
    rcases mem_insert.mp hε with rfl|hε
    · exact one_pos
    obtain ⟨i,_,rfl⟩ := mem_image.mp hε
    dsimp [bound]
    split
    · exact div_pos (sub_pos.mpr (slack i ‹_›)) ‹_›
    exact one_pos
  have move : s + ε • intVec ℝ v ∈ R.Q := by
    intro i
    rw [mulVec_add,mulVec_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    change y i + ε * d i ≤ (R.upper i : ℝ) ∧ ∀ b, R.lower i = some b → (b : ℝ) ≤ y i + ε * d i
    constructor
    · by_cases hd : 0 < d i
      · have le : ε ≤ bound i := small _ (mem_insert_of_mem (mem_image_of_mem _ (mem_univ i)))
        simp only [bound,hd,↓reduceIte,le_div_iff₀ hd] at le
        linarith only [le]
      exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos pos.le
        (le_of_not_gt hd))).trans (star i).1
    · intro b hb
      have zero : d i = 0 := by
        rw [cast]
        unfold v
        rw [dotProduct_sum,sum_eq_zero fun j hj ↦ quiet j hj i (by simp [hb]),Int.cast_zero]
      rw [zero,mul_zero,add_zero]
      exact (star i).2 b hb
  have opt := h.maximum move
  change intVec ℝ c ⬝ᵥ (s + ε • intVec ℝ v) ≤ intVec ℝ c ⬝ᵥ s at opt
  rw [dotProduct_add,dotProduct_smul,smul_eq_mul,add_le_iff_nonpos_right] at opt
  have le := nonpos_of_mul_nonpos_right opt pos
  rw [show intVec ℝ c ⬝ᵥ intVec ℝ v = ((c ⬝ᵥ v : ℤ) : ℝ) by simp [intVec,dotProduct]] at le
  exact Int.cast_nonpos.mp le

private theorem twoVariableSystems_aux_changed (h : CommonBox q g ν R c ψ r s x) :
    let a := intVec ℝ x - s
    ∃ B : Finset ℕ, B.card ≤ R.Ξ ∧ ∀ j ∈ levels a, j ∉ B →
      ∀ i, (R.lower i).isSome → R.A i ⬝ᵥ signedThreshold a j = 0 := by
  intro a
  let bad := fun i ↦ (levels a).filter fun j ↦
    (R.lower i).isSome ∧ R.A i ⬝ᵥ signedThreshold a j ≠ 0
  refine ⟨univ.biUnion bad,card_biUnion_le.trans (sum_le_sum fun i _ ↦ ?_),?_⟩
  · cases hl : R.lower i with
    | none => simp [bad,hl]
    | some b =>
      have star := (show s ∈ R.Q from h.vertex.1) i
      have diff : |intVec ℝ (R.A i) ⬝ᵥ a| ≤ (R.upper i : ℝ) - b := by
        change |intVec ℝ (R.A i) ⬝ᵥ (intVec ℝ x - s)| ≤ _
        rw [dotProduct_sub]
        change |(realMat R.A *ᵥ intVec ℝ x) i - (realMat R.A *ᵥ s) i| ≤ _
        exact abs_sub_le_iff.mpr ⟨sub_le_sub (h.feasible i).1 (star.2 b hl),
          sub_le_sub star.1 ((h.feasible i).2 b hl)⟩
      have total := (signedThresholdReadings R c ψ r s x h (R.A i) (R.isReading i)).2
      have count : ((bad i).card : ℤ) ≤ R.upper i - b := calc
        _ = ∑ _j ∈ bad i, (1 : ℤ) := by simp
        _ ≤ ∑ j ∈ bad i, |R.A i ⬝ᵥ signedThreshold a j| := sum_le_sum fun j hj ↦
          Int.add_one_le_of_lt (abs_pos.mpr (mem_filter.mp hj).2.2)
        _ ≤ ∑ j ∈ levels a, |R.A i ⬝ᵥ signedThreshold a j| :=
          sum_le_sum_of_subset_of_nonneg (filter_subset ..) fun _ _ _ ↦ abs_nonneg _
        _ ≤ _ := total.trans (Int.ceil_le.mpr (by rw [Int.cast_sub]; exact diff))
      simp only [Option.getD_some]
      omega
  · intro j hj miss i lo
    by_contra hv
    exact miss (mem_biUnion.mpr ⟨i,mem_univ i,mem_filter.mpr ⟨hj,lo,hv⟩⟩)

private theorem twoVariableSystems_aux_closer (a : Fin n → ℝ) (J : Finset ℕ)
    (pos : ∀ j ∈ J, 1 ≤ j) (i : Fin n) :
    |a i - ((∑ j ∈ J, signedThreshold a j i : ℤ) : ℝ)| =
      |a i| - ((J.filter (fun j : ℕ ↦ (j : ℝ) ≤ |a i|)).card : ℝ) := by
  let L := J.filter fun j : ℕ ↦ (j : ℝ) ≤ |a i|
  have sub : L ⊆ Icc 1 ⌊|a i|⌋₊ := fun j hj ↦ mem_Icc.mpr
    ⟨pos j (mem_filter.mp hj).1, (Nat.le_floor_iff (abs_nonneg _)).mpr (mem_filter.mp hj).2⟩
  have bound : (L.card : ℝ) ≤ |a i| := by
    have le := card_le_card sub
    rw [Nat.card_Icc,Nat.add_sub_cancel] at le
    exact (Nat.le_floor_iff (abs_nonneg _)).mp le
  unfold signedThreshold
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  change |a i - (((L.card : ℤ) * (SignType.sign (a i) : ℤ) : ℤ) : ℝ)| =
    |a i| - (L.card : ℝ)
  rcases lt_trichotomy (a i) 0 with h|h|h
  · rw [abs_of_neg h] at bound ⊢
    simp [sign_neg h]
    rw [abs_of_nonpos (by linarith)]
    ring
  · rw [h,abs_zero] at bound
    have : L.card = 0 := by exact_mod_cast (le_antisymm bound (by positivity))
    simp [this]
  rw [abs_of_pos h] at bound ⊢
  simp [sign_pos h,abs_of_nonneg (sub_nonneg.mpr bound)]

private theorem twoVariableSystems_aux_box (h : CommonBox q g ν R c ψ r s x) (i : Fin n) :
    |(x i : ℝ) - s i| < (R.Ξ : ℝ) + g := by
  let a := intVec ℝ x - s
  obtain ⟨B,small,quiet⟩ := twoVariableSystems_aux_changed h
  by_contra! far
  have cnt : R.Ξ + g ≤ ⌊|a i|⌋₊ := (Nat.le_floor_iff (abs_nonneg _)).mpr (by
    rw [Nat.cast_add]; exact far)
  let S := Icc 1 ⌊|a i|⌋₊
  have large : Fintype.card G ≤ (S \ B).card := by
    have le := le_card_sdiff B S
    have eq : S.card = ⌊|a i|⌋₊ := by simp [S]
    have := h.order
    omega
  obtain ⟨γ,l,f,defn,support⟩ := h.query
  obtain ⟨J,sub,ne,_,zero⟩ := Positive.Local.short_zero_sum
    (fun j ↦ IP.evaluate γ (signedThreshold a j)) large
  have low (j) (hj : j ∈ J) : j ∈ S := (mem_sdiff.mp (sub hj)).1
  have inL : J ⊆ levels a := fun j hj ↦
    mem_Icc.mpr ⟨(mem_Icc.mp (low j hj)).1, (mem_Icc.mp (low j hj)).2.trans
      (Finset.le_sup (f := fun k ↦ ⌊|a k|⌋₊) (mem_univ i))⟩
  have still (j) (hj : j ∈ J) := quiet j (inL hj) (mem_sdiff.mp (sub hj)).2
  let v := ∑ j ∈ J, signedThreshold a j
  have same (k : {k // (R.lower k).isSome}) :
      (R.A *ᵥ (x - v)) k = (R.A *ᵥ x) k := by
    change R.A k ⬝ᵥ (x - v) = R.A k ⬝ᵥ x
    unfold v
    rw [dotProduct_sub, dotProduct_sum, sum_eq_zero fun j hj ↦ still j hj k k.property, sub_zero]
  have lab : ψ (x - v) = r := by
    have eq : (ψ - IP.evaluate γ) (x - v) = (ψ - IP.evaluate γ) x := by
      rw [defn,defn]
      apply sum_congr rfl
      intro j _
      obtain ⟨U,_,ok⟩ := support j
      exact ok _ _ fun k _ ↦ same k
    have eval : IP.evaluate γ (x - v) = IP.evaluate γ x := by
      have nil : IP.evaluate γ v = 0 := by
        unfold v IP.evaluate
        simp only [Finset.sum_apply, Finset.sum_smul]
        rw [sum_comm]
        exact zero
      rw [show IP.evaluate γ (x - v) = IP.evaluate γ x - IP.evaluate γ v by
        simp [IP.evaluate,sub_smul,sum_sub_distrib],nil,sub_zero]
    rw [Pi.sub_apply,Pi.sub_apply,eval] at eq
    exact (sub_left_injective eq).trans h.target
  have feasible := subtractSignedThresholds R c ψ r s x h J inL
  have profit : c ⬝ᵥ (x - v) = c ⬝ᵥ x := le_antisymm (h.optimal _ feasible lab) (by
    rw [dotProduct_sub]
    exact (le_sub_self_iff _).mpr (twoVariableSystems_aux_cost h J inL still))
  have dist := h.nearest _ feasible lab profit
  apply (not_lt_of_ge dist)
  have decr (k : Fin n) :
      |((x - v) k : ℝ) - s k| = |(x k : ℝ) - s k| -
        ((J.filter (fun j : ℕ ↦ (j : ℝ) ≤ |a k|)).card : ℝ) := by
    rw [Pi.sub_apply,Int.cast_sub,sub_right_comm]
    unfold v
    rw [Finset.sum_apply]
    exact twoVariableSystems_aux_closer a J (fun j hj ↦ (mem_Icc.mp (low j hj)).1) k
  apply sum_lt_sum (fun k _ ↦ (decr k).trans_le (sub_le_self _ (by positivity)))
  refine ⟨i,mem_univ _,?_⟩
  have active : J.filter (fun j : ℕ ↦ (j : ℝ) ≤ |a i|) = J := filter_true_of_mem fun j hj ↦
    (Nat.le_floor_iff (abs_nonneg _)).mp (mem_Icc.mp (low j hj)).2
  rw [decr,active]
  exact sub_lt_self _ (Nat.cast_pos.mpr (card_pos.mpr ne))

private theorem twoVariableSystems_aux_nearest
    (hg : 1 ≤ g) (hν : 1 ≤ ν) (hb : Bornology.IsBounded R.Q)
    (hq : ComponentPacking (linkGraph R.A Fin.elim0) q)
    (bound : Fintype.card G ≤ g) (label : R.labels ν ψ)
    (vertex : s ∈ R.Q.extremePoints ℝ) (opt : IsMaxOn (fun y ↦ intVec ℝ c ⬝ᵥ y) R.Q s)
    (attain : ∃ z, intVec ℝ z ∈ R.Q ∧ ψ z = r) :
    ∃ y, CommonBox q g ν R c ψ r s y := by
  obtain ⟨C,le⟩ := isBounded_iff_forall_norm_le.mp hb
  let X := {z : Fin n → ℤ | intVec ℝ z ∈ R.Q ∧ ψ z = r}
  have fin : X.Finite := by
    apply (Set.finite_Icc (fun _ : Fin n ↦ ⌈-C⌉) (fun _ ↦ ⌊C⌋)).subset
    have box (z) (hz : z ∈ X) (i : Fin n) : -(C : ℝ) ≤ (z i : ℝ) ∧ (z i : ℝ) ≤ C := by
      have b := le _ hz.1
      have h := (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans b)).mp b i
      exact abs_le.mp (by simpa [intVec,Real.norm_eq_abs] using h)
    exact fun z hz ↦ ⟨fun i ↦ Int.ceil_le.mpr (box z hz i).1,
      fun i ↦ Int.le_floor.mpr (box z hz i).2⟩
  let S := fin.toFinset
  have mem (z) : z ∈ S ↔ intVec ℝ z ∈ R.Q ∧ ψ z = r := fin.mem_toFinset
  obtain ⟨z,hz⟩ := attain
  obtain ⟨w,hw,best⟩ := S.exists_max_image (c ⬝ᵥ ·) ⟨z,(mem z).mpr hz⟩
  let T := S.filter fun y ↦ c ⬝ᵥ y = c ⬝ᵥ w
  obtain ⟨y,hy,near⟩ := T.exists_min_image (fun y ↦ ∑ i, |(y i : ℝ) - s i|)
    ⟨w,mem_filter.mpr ⟨hw,rfl⟩⟩
  obtain ⟨hy,eq⟩ := mem_filter.mp hy
  obtain ⟨feas,target⟩ := (mem y).mp hy
  refine ⟨y,hg,hν,hb,hq,bound,label,vertex,opt,feas,target,?_,?_⟩
  · intro t ht he
    exact (best t ((mem t).mpr ⟨ht,he⟩)).trans_eq eq.symm
  · intro t ht he hc
    exact near t (mem_filter.mpr ⟨(mem t).mpr ⟨ht,he⟩,hc.trans eq⟩)

theorem twoVariableSystems_aux_restore
    (hg : 1 ≤ g) (hν : 1 ≤ ν) (hb : Bornology.IsBounded R.Q)
    (hq : ComponentPacking (linkGraph R.A Fin.elim0) q)
    (bound : Fintype.card G ≤ g) (label : R.labels ν ψ)
    (hs : R.Q.Nonempty → s ∈ R.Q.extremePoints ℝ ∧ IsMaxOn (fun y ↦ intVec ℝ c ⬝ᵥ y) R.Q s)
    {xs : List (Fin n → ℤ)}
    (clipped : ListsMaxima xs (fun z ↦ intVec ℝ z ∈ R.Q ∧
      ∀ i, |(z i : ℝ) - s i| ≤ (R.Ξ : ℝ) + g) (c ⬝ᵥ ·) ψ) :
    ListsMaxima xs (fun z ↦ intVec ℝ z ∈ R.Q) (c ⬝ᵥ ·) ψ := by
  intro t attain
  obtain ⟨z,hz,htz⟩ := attain
  obtain ⟨vertex,opt⟩ := hs ⟨_,hz⟩
  obtain ⟨y,h⟩ := twoVariableSystems_aux_nearest hg hν hb hq bound label vertex opt
    (r := t) ⟨z,hz,htz⟩
  have hy : intVec ℝ y ∈ R.Q ∧ ∀ i, |(y i : ℝ) - s i| ≤ (R.Ξ : ℝ) + g :=
    ⟨h.feasible,fun i ↦ (twoVariableSystems_aux_box h i).le⟩
  obtain ⟨w,hw,he,le⟩ := clipped t ⟨y,hy,h.target⟩
  exact ⟨w,hw,he,fun u hu ht ↦ (h.optimal u hu ht).trans (le y hy h.target)⟩

open Shared Shared.Stable

omit [Fintype G] in
/-- Every switch changes each coordinate using just one of the switch bits.
A two-sided reading therefore uses at most two bits. -/
theorem twoVariableSystems_aux_switch {I : Type} (hν : 1 ≤ ν) (lab : R.labels ν ψ)
    (X : Finset I → Fin n → ℤ) (f : Fin n → I)
    (locality : ∀ i S T, (f i ∈ S) = (f i ∈ T) → X S i = X T i) :
    AritySum (2*ν) (fun i S ↦ i ∈ S) (fun S ↦ ψ (X S)) := by
  obtain ⟨γ,l,F,eq,small⟩ := lab
  let A : Fin l ⊕ Fin n → Finset I → G :=
    Sum.elim (fun j S ↦ F j (X S)) (fun i S ↦ X S i • γ i)
  let e : Fin (l+n) ≃ Fin l ⊕ Fin n := finSumFinEquiv.symm
  refine ⟨_,fun j ↦ A (e j),fun S ↦ ?_,fun j ↦ ?_⟩
  · rw [Equiv.sum_comp e (fun j ↦ A j S),Fintype.sum_sum_type]
    exact sub_eq_iff_eq_add.mp (eq (X S))
  dsimp only
  cases e j with
  | inr i =>
    refine ⟨{f i},by simp; omega,fun S T h ↦ ?_⟩
    exact congrArg (fun z : ℤ ↦ z • γ i) (locality i _ _ (h _ (mem_singleton_self _)))
  | inl k =>
    obtain ⟨J,hJ,depends⟩ := small k
    let D := fun i : {i // (R.lower i).isSome} ↦ (Function.support (R.A i.val)).toFinset
    refine ⟨(J.biUnion D).image f,card_image_le.trans ?_,fun S T same ↦ ?_⟩
    · calc
        _ ≤ ∑ i ∈ J, (D i).card := card_biUnion_le
        _ ≤ ∑ _ ∈ J, 2 := sum_le_sum fun i _ ↦ by
          simpa only [D,Set.ncard_eq_toFinset_card'] using (R.arity i.val).2
        _ ≤ _ := by simp; omega
    refine depends _ _ fun i hi ↦ ?_
    simp only [mulVec,dotProduct]
    refine sum_congr rfl fun a _ ↦ ?_
    by_cases hz : R.A i.val a = 0
    · simp [hz]
    have ha : a ∈ D i := by simp [D,Function.mem_support,hz]
    rw [locality a S T (same _ (mem_image_of_mem f (mem_biUnion.mpr ⟨i,hi,ha⟩)))]

def twoVariableSystems_aux_local (ν : ℕ) (φ : (Fin n → ℤ) → G) :=
  ∀ {I : Type} (X : Finset I → Fin n → ℤ) (f : Fin n → I),
    (∀ i S T, (f i ∈ S) = (f i ∈ T) → X S i = X T i) →
    AritySum ν (fun i S ↦ i ∈ S) (fun S ↦ φ (X S))

section

open Motion

private theorem twoVariableSystems_aux_control {V : Type} [Fintype V] {b : ℕ} (hb : BlockingBound g ν b)
    (order : Fintype.card G ≤ g) (R : Rules V) (a : V → ℤ)
    (label : Finset V → G) (lab : AritySum ν (fun i S ↦ i ∈ S) label)
    (nonneg : ∀ N, backward R N → 0 ≤ ∑ i ∈ N, a i)
    (zero : ∀ S, safe R S → label S = label ∅ → ∑ i ∈ S, a i ≤ 0) :
    ∃ T : Finset V, T ⊆ R.changed ∧ T.card ≤ b ∧
      ∀ P N, Motion.pair R P N → Disjoint P T → ∑ i ∈ P, a i ≤ ∑ i ∈ N, a i := by
  obtain ⟨Q,M,p,sep,opt⟩ := maximum_pair R a
  let L := {S | S ⊆ Q ∧ forward R S}
  let F := fun S : Finset V ↦ ((∑ i ∈ S, a i : ℤ) : ℝ)
  have ring : SupermodularOn L F := by
    refine ⟨?_, ?_, ?_, by simp [F]⟩
    · rw [Positive.RingFamily, Set.coe_toFinset]
      refine ⟨?_, ?_⟩
      · rintro S ⟨hs, fs⟩ U ⟨hu, fu⟩
        exact ⟨union_subset hs hu, fs.union fu⟩
      · rintro S ⟨hs, fs⟩ U ⟨_, fu⟩
        exact ⟨inter_subset_left.trans hs, fs.inter fu⟩
    · rw [← Finset.mem_coe, Set.coe_toFinset]
      simp [L, forward]
    · intro S U _ _
      simp only [Pi.neg_apply, ← neg_add, neg_le_neg_iff, F, ← Int.cast_add]
      rw [add_comm (∑ i ∈ S ∩ U, a i), sum_union_inter]
  have change : ∀ S ∈ L, 0 < F S → label S ≠ label ∅ := by
    rintro S ⟨sub,fs⟩ pos he
    have ok : safe R S := ⟨fs,fun i j e hi hj ↦
      disjoint_left.mp sep (sub hj) (p.2.2 i j e (sub hi))⟩
    exact pos.not_ge (Int.cast_nonpos.mpr (zero S ok he))
  obtain ⟨J,card,hit⟩ := hb.2 order label lab L F ring change
  simp only [Positive.Meets, Set.mem_toFinset] at hit
  refine ⟨J ∩ Q,inter_subset_right.trans p.1.1,(card_le_card inter_subset_left).trans card,?_⟩
  intro P N q dis
  have meet : ∑ i ∈ P ∩ Q, a i ≤ 0 := by
    by_contra! pos
    obtain ⟨i,hi⟩ := hit (P ∩ Q) ⟨inter_subset_right,q.1.inter p.1⟩ (Int.cast_pos.mpr pos)
    obtain ⟨hpq,hj⟩ := mem_inter.mp hi
    exact disjoint_left.mp dis (mem_inter.mp hpq).1 (mem_inter.mpr ⟨hj,(mem_inter.mp hpq).2⟩)
  have cost := nonneg _ (q.2.1.inter p.2.1)
  have join := opt _ _ (q.union p)
  have modsum (U W : Finset V) :
      (∑ i ∈ U ∪ W, a i) + (∑ i ∈ U ∩ W, a i) = (∑ i ∈ U, a i) + ∑ i ∈ W, a i :=
    sum_union_inter
  have pos := modsum P Q
  have neg := modsum N M
  omega

end

section

open Shared.Stable.Box
open Clause (Literal)

private theorem twoVariableSystems_aux_pinCard {V : Type} (s : Step V) (T : Finset V) :
    (s.pins T).card ≤ T.card := card_image_le

private theorem twoVariableSystems_aux_retain {b : ℕ} (hb : BlockingBound g ν b)
    (order : Fintype.card G ≤ g) (lab : twoVariableSystems_aux_local ν ψ)
    (C : Stable.Box.System (Fin n)) (w x t : Fin n → ℤ)
    (ok : holds C x) (win : ∀ y, holds C y → ψ y = ψ x → w ⬝ᵥ y ≤ w ⬝ᵥ x)
    (opt : best C (allLimits x) w (grid t)) :
    ∃ P : Finset (Literal (Fin n)), P.card ≤ b ∧ best C (limits C x P) w (grid t) := by
  obtain ⟨s,close⟩ := find_step opt.1
  let R := s.rules C (grid t)
  let X := fun S ↦ x + s.offset S
  have small := lab X id (fun i S T h ↦ by
    change (i ∈ S) = (i ∈ T) at h
    simp only [X,Pi.add_apply,Step.offset,h]
    split <;> rfl)
  have neg (N) (h : Motion.backward R N) : 0 ≤ ∑ i ∈ N, s.orient w i := by
    have le := nonpositive _ _ _ _ _ opt (backStep _ _ _ _ ok close opt.1 N h)
    rw [s.back_profit, neg_nonpos] at le
    exact_mod_cast le
  have zero (S) (h : Motion.safe R S) (same : ψ (X S) = ψ (X ∅)) :
      ∑ i ∈ S, s.orient w i ≤ 0 := by
    have empty : X ∅ = x := by ext; simp [X,Step.offset]
    rw [empty] at same
    have le := win _ (safeStep _ _ _ _ ok close opt.1 S h) same
    rw [dotProduct_add, s.profit_move] at le
    omega
  obtain ⟨T,sub,card,hit⟩ := twoVariableSystems_aux_control hb order R _ _ small neg zero
  refine ⟨s.pins T, (twoVariableSystems_aux_pinCard s T).trans card, sufficient _ _ _ _ (relax opt.1 _) ?_⟩
  intro v hv
  obtain ⟨fix,mov,bd⟩ := splitStep _ _ _ _ ok close opt.1 T sub v hv
  rw [s.split_profit]
  exact add_nonpos (nonpositive _ _ _ _ _ opt fix) (Motion.thresholds R _ _ hit _ mov bd)

theorem twoVariableSystems_aux_capture {b : ℕ} (hb : BlockingBound g ν b)
    (order : Fintype.card G ≤ g) (lab : twoVariableSystems_aux_local ν ψ)
    (C : Stable.Box.System (Fin n)) (w x : Fin n → ℤ)
    (ok : holds C x) (win : ∀ y, holds C y → ψ y = ψ x → w ⬝ᵥ y ≤ w ⬝ᵥ x)
    (sep : separates C.k w) :
    ∃ P : Finset (Literal (Fin n)), P.card ≤ b ∧
      ∀ u, best C (limits C x P) w (grid u) → ∀ i, |u i - 2 * x i| ≤ 1 := by
  obtain ⟨z,opt⟩ := bestExists C (allLimits x) w ⟨_,lifted_region ok⟩
  obtain ⟨t,_,rfl⟩ := halfGrid _ _ _ _ sep opt
  obtain ⟨P,bound,new⟩ := twoVariableSystems_aux_retain hb order lab _ _ _ _ ok win opt
  refine ⟨P,bound,?_⟩
  intro u hu i
  exact near_grid (C := C) (x := x) (t := u)
    ((unique _ _ _ _ _ sep new hu) ▸ opt.1) i

end

section

private def twoVariableSystems_aux_induced (A : Finset (Fin n)) (G : Graph (Fin n))
    (loop : ∀ x, ¬ G.adj x x) : SimpleGraph (Fin n) where
  Adj i j := i ∈ A ∧ j ∈ A ∧ G.adj i j
  symm := ⟨fun _ _ h ↦ ⟨h.2.1,h.1,G.sym h.2.2⟩⟩
  loopless := ⟨fun i h ↦ loop i h.2.2⟩

private theorem twoVariableSystems_aux_pack {A : Finset (Fin n)} {D : Graph (Fin n)}
    (loop : ∀ x, ¬ D.adj x x) (pack : Pack D A q) : OddPackingAtMost (twoVariableSystems_aux_induced A D loop) q := by
  rintro ⟨C,odd,dis⟩
  let B := fun i ↦ univ.map (C i).vertex
  have mem (i) (j) : j ∈ B i ↔ j ∈ Set.range (C i).vertex := by simp [B,Set.mem_range]
  refine Nat.not_succ_le_self q (pack B ?_ ?_ ?_)
  · intro i j hj
    obtain ⟨a,rfl⟩ := (mem i j).mp hj
    exact ((C i).edges a).1
  · intro i j h
    exact disjoint_left.mpr fun x hi hj ↦ Set.disjoint_left.mp (dis h)
      ((mem i x).mp hi) ((mem j x).mp hj)
  intro i
  by_contra no
  obtain ⟨b,hb⟩ := bipartition D (B i) no
  have pos := (odd i).pos
  let v := fun j ↦ (C i).vertex ⟨j % (C i).length,Nat.mod_lt j pos⟩
  have hv (j : ℕ) : v j ∈ B i := mem_map_of_mem _ (mem_univ _)
  have color (j : ℕ) (hj : j ≤ (C i).length) : b (v j) = (decide (Odd j) ^^ b (v 0)) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hj' : j < (C i).length := hj
      have adj : D.adj (v j) (v (j+1)) := by
        have hvj : v j = (C i).vertex ⟨j,hj'⟩ :=
          congrArg (C i).vertex (Fin.ext (Nat.mod_eq_of_lt hj'))
        rw [hvj]
        exact ((C i).edges ⟨j,hj'⟩).2.2
      have ne := hb (hv j) (hv (j+1)) adj
      rw [ih hj'.le] at ne
      have toggle : decide (Odd (j+1)) = !decide (Odd j) := by
        apply Bool.eq_iff_iff.mpr
        simp only [Bool.not_eq_true',decide_eq_true_eq,decide_eq_false_iff_not,Nat.odd_iff]
        omega
      rw [toggle]
      revert ne
      cases b (v (j+1)) <;> cases decide (Odd j) <;> cases b (v 0) <;> decide
  have last : v (C i).length = v 0 := by simp [v]
  have h := color (C i).length le_rfl
  rw [last,decide_eq_true (odd i)] at h
  cases e : b (v 0) <;> simp [e] at h

end

section

open Stable.Clause
open private lift_set from GroupOptimization.DeltaModularIP.Shared.Stable.LabelRec

private theorem twoVariableSystems_aux_noLoop (C : Clause.System (Fin n)) :
    ∀ i, ¬ (numbered C).adj i i := by
  suffices no : ∀ u, ¬ adjacent C u u from fun _ ↦ no _
  have proj (x y : Literal (Fin n)) : (literal (Clause.ref x y)).1 = x.1 := by
    unfold Clause.ref
    split <;> rfl
  rintro u (h|⟨x,y,h,e,f⟩)
  · cases u <;> exact h
  have := congrArg (fun u ↦ (literal u).1) (e.symm.trans f)
  exact C.diff h (by simpa only [proj] using this)

private def twoVariableSystems_aux_graph (C : Clause.System (Fin n)) :=
  twoVariableSystems_aux_induced (domain C) (numbered C) (twoVariableSystems_aux_noLoop C)

private def twoVariableSystems_aux_profit (C : Clause.System (Fin n)) (w : Fin n → ℤ)
    (i : Fin (points n).n) := if i ∈ domain C then prices w i else 0

private def twoVariableSystems_aux_active (C : Clause.System (Fin n)) (S : Finset (Fin (points n).n)) :=
  pushSet (points n) (S ∩ domain C)

private theorem twoVariableSystems_aux_weight (C : Clause.System (Fin n)) (w : Fin n → ℤ)
    (S : Finset (Fin (points n).n)) :
    weight (twoVariableSystems_aux_profit C w) S = ∑ x ∈ twoVariableSystems_aux_active C S, reward w x := by
  rw [weight,twoVariableSystems_aux_active,pushSum]
  unfold twoVariableSystems_aux_profit
  rw [← sum_filter,filter_mem_eq_inter]
  rfl

private theorem twoVariableSystems_aux_good (C : Clause.System (Fin n)) (S : Finset (Fin (points n).n))
    (h : (twoVariableSystems_aux_graph C).IsIndepSet ↑S) :
    twoVariableSystems_aux_active C S ⊆ active C ∧ Independent (Clause.graph C) (twoVariableSystems_aux_active C S) := by
  refine ⟨?_,pushIndependent.mpr ?_⟩
  · intro x hx
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hx
    exact mem_indexSet.mp (mem_inter.mp hj).2
  intro i hi j hj adj
  obtain ⟨si,di⟩ := mem_inter.mp hi
  obtain ⟨sj,dj⟩ := mem_inter.mp hj
  have ne : i ≠ j := by rintro rfl; exact twoVariableSystems_aux_noLoop C i adj
  exact h si sj ne ⟨di,dj,adj⟩

private theorem twoVariableSystems_aux_lift (C : Clause.System (Fin n)) (b : Fin n → Bool)
    (fit : Fits C b) :
    ∃ S : Finset (Fin (points n).n), (twoVariableSystems_aux_graph C).IsIndepSet ↑S ∧ twoVariableSystems_aux_active C S = select b := by
  obtain ⟨sub,ind⟩ := (equivalence C b).mp fit
  let S := indexSet (points n) (select b)
  have inc : S ⊆ domain C := fun _ h ↦ mem_indexSet.mpr (sub (mem_indexSet.mp h))
  refine ⟨S,fun _ hi _ hj _ e ↦ ind (mem_indexSet.mp hi) (mem_indexSet.mp hj) e.2.2,?_⟩
  rw [twoVariableSystems_aux_active,inter_eq_left.mpr inc]
  exact lift_set _ _

private def twoVariableSystems_aux_assignment (C : Stable.Box.System (Fin n)) (t : Fin n → ℤ)
    (S : Finset (Fin (points n).n)) := Stable.Box.choose t (Clause.read (twoVariableSystems_aux_active (Stable.Box.rounding C t) S))

omit [Fintype G] in
private theorem twoVariableSystems_aux_assignmentLocal (C : Stable.Box.System (Fin n)) (t : Fin n → ℤ)
    (h : twoVariableSystems_aux_local ν ψ) :
    AritySum ν (fun i S ↦ i ∈ S) (fun S ↦ ψ (twoVariableSystems_aux_assignment C t S)) := by
  refine h _ (fun i ↦ (points n).e.symm (.inl i)) ?_
  intro i S T he
  have mem (U : Finset (Fin (points n).n)) :
      Sum.inl i ∈ twoVariableSystems_aux_active (Stable.Box.rounding C t) U ↔
      (points n).e.symm (.inl i) ∈ U ∩ domain (Stable.Box.rounding C t) := by
    unfold twoVariableSystems_aux_active
    simpa only [Equiv.apply_symm_apply] using in_pushSet (L := points n)
      (x := (points n).e.symm (.inl i)) (S := U ∩ domain (Stable.Box.rounding C t))
  have eq : Clause.read (twoVariableSystems_aux_active (Stable.Box.rounding C t) S) i =
      Clause.read (twoVariableSystems_aux_active (Stable.Box.rounding C t) T) i :=
    decide_eq_decide.mpr (by rw [mem,mem,mem_inter,mem_inter,he])
  simp only [twoVariableSystems_aux_assignment,Stable.Box.choose,eq]

end

section

open Stable.Clause
open Shared.Stable.Box

private def twoVariableSystems_aux_list (g ν : ℕ) (H : SimpleGraph (Fin n)) (w : Fin n → ℤ)
    (xs : List (Finset (Fin n))) :=
  (∀ X ∈ xs, H.IsIndepSet ↑X) ∧
    ∀ {G : Type} [AddCommGroup G] [Fintype G], Fintype.card G ≤ g →
      ∀ ψ : Finset (Fin n) → G, AritySum ν (fun i X ↦ i ∈ X) ψ →
        ListsMaxima xs (fun X ↦ H.IsIndepSet ↑X) (weight w) ψ

private def twoVariableSystems_aux_trial (C : Stable.Box.System (Fin n)) (t : Fin n → ℤ)
    (xs : List (Finset (Fin (points n).n))) : List (Fin n → ℤ) :=
  stableSetsWithPackingCertificate_aux_join fun j : Fin xs.length ↦
    if Complete (twoVariableSystems_aux_active (rounding C t) (xs.get j)) then [twoVariableSystems_aux_assignment C t (xs.get j)] else []

private theorem twoVariableSystems_aux_trialMem {C : Stable.Box.System (Fin n)} {t : Fin n → ℤ}
    {xs : List (Finset (Fin (points n).n))} :
    x ∈ twoVariableSystems_aux_trial C t xs ↔ ∃ S ∈ xs, Complete (twoVariableSystems_aux_active (rounding C t) S) ∧
      x = twoVariableSystems_aux_assignment C t S := by
  rw [twoVariableSystems_aux_trial,stableSetsWithPackingCertificate_aux_mem]
  constructor
  · rintro ⟨j,hj⟩
    split at hj
    next h => exact ⟨_,xs.get_mem j,h,List.mem_singleton.mp hj⟩
    contradiction
  rintro ⟨S,hS,ok,eq⟩
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hS
  exact ⟨j,by rw [ite_eq_left ok]; exact List.mem_singleton.mpr eq⟩

private def twoVariableSystems_aux_close (g ν : ℕ) (C : Stable.Box.System (Fin n)) (w t : Fin n → ℤ)
    (xs : List (Fin n → ℤ)) :=
  (∀ x ∈ xs, holds C x) ∧
    ∀ {G : Type} [AddCommGroup G] [Fintype G], Fintype.card G ≤ g →
      ∀ ψ : (Fin n → ℤ) → G, twoVariableSystems_aux_local ν ψ →
      ∀ x, holds C x → (∀ i, |t i - 2 * x i| ≤ 1) →
        ∃ y ∈ xs, ψ y = ψ x ∧ w ⬝ᵥ x ≤ w ⬝ᵥ y

private theorem twoVariableSystems_aux_trialOk {C : Stable.Box.System (Fin n)} {t w : Fin n → ℤ}
    {xs : List (Finset (Fin (points n).n))}
    (ok : twoVariableSystems_aux_list g ν (twoVariableSystems_aux_graph (rounding C t)) (twoVariableSystems_aux_profit (rounding C t) w) xs) :
    twoVariableSystems_aux_close g ν C w t (twoVariableSystems_aux_trial C t xs) := by
  let A := rounding C t
  constructor
  · intro y hy
    obtain ⟨S,hS,full,rfl⟩ := twoVariableSystems_aux_trialMem.mp hy
    obtain ⟨sub,ind⟩ := twoVariableSystems_aux_good A _ (ok.1 S hS)
    apply ((roundingExact C t _).mp ?_).1
    apply (equivalence A _).mpr
    rw [← (bonus A w w _ ind).2.1 full]
    exact ⟨sub,ind⟩
  intro G _ _ order ψ lab x hx nearx
  obtain ⟨b,rfl,parity⟩ := near x t nearx
  obtain ⟨S,hS,eq⟩ := twoVariableSystems_aux_lift A b ((roundingExact _ _ _).mpr ⟨hx,parity⟩)
  have decode : twoVariableSystems_aux_assignment C t S = Stable.Box.choose t b := by
    unfold twoVariableSystems_aux_assignment
    rw [eq,read_select]
  let φ := fun S ↦ ψ (twoVariableSystems_aux_assignment C t S)
  have label : φ S = ψ (Stable.Box.choose t b) := congrArg ψ decode
  obtain ⟨T,hT,hit,best⟩ := ok.2 order φ (twoVariableSystems_aux_assignmentLocal C t lab) _ ⟨S,hS,label⟩
  have bound := best S hS label
  rw [twoVariableSystems_aux_weight,twoVariableSystems_aux_weight,eq] at bound
  have ind := (twoVariableSystems_aux_good A _ (ok.1 T hT)).2
  obtain ⟨full,le⟩ := (bonus A w w _ ind).2.2 b bound
  refine ⟨_,twoVariableSystems_aux_trialMem.mpr ⟨T,hT,full,rfl⟩,hit,?_⟩
  rw [twoVariableSystems_aux_assignment,profit_choose,profit_choose]
  exact add_le_add_right le _

def twoVariableSystems_aux_covers (g ν : ℕ) (C : Stable.Box.System (Fin n)) (w : Fin n → ℤ)
    (xs : List (Fin n → ℤ)) :=
  (∀ x ∈ xs, holds C x) ∧
    ∀ {G : Type} [AddCommGroup G] [Fintype G], Fintype.card G ≤ g →
      ∀ ψ : (Fin n → ℤ) → G, twoVariableSystems_aux_local ν ψ →
        ListsMaxima xs (holds C) (w ⬝ᵥ ·) ψ

private theorem twoVariableSystems_aux_joinTrials {b : ℕ} (hb : BlockingBound g ν b)
    (C : Stable.Box.System (Fin n)) (w : Fin n → ℤ)
    (d : Fin m → Clause.Literal (Fin n) → ℤ) (t : Fin m → Fin n → ℤ)
    (xs : Fin m → List (Fin n → ℤ))
    (enum : ∀ x, holds C x → ∀ P : Finset (Literal (Fin n)), P.card ≤ b →
      ∃ j, d j = limits C x P)
    (lp : ∀ j, (∃ z, region C (d j) z) → best C (d j) (tilt C.k w) (grid (t j)))
    (good : ∀ j, twoVariableSystems_aux_close g ν C (tilt C.k w) (t j) (xs j)) :
    twoVariableSystems_aux_covers g ν C w (stableSetsWithPackingCertificate_aux_join xs) := by
  constructor
  · intro x hx
    obtain ⟨j,hj⟩ := (stableSetsWithPackingCertificate_aux_mem _ _).mp hx
    exact (good j).1 x hj
  rintro G _ _ order ψ lab r ⟨x,ok,eq⟩
  have finite : {z | holds C z ∧ ψ z = r}.Finite :=
    (Set.Finite.pi (fun _ : Fin n ↦ Set.finite_Icc (-(C.k : ℤ)) (C.k : ℤ))).subset
      (fun _ h i _ ↦ bounds h.1 i)
  have mem (z) : z ∈ finite.toFinset ↔ holds C z ∧ ψ z = r := Set.Finite.mem_toFinset _
  obtain ⟨y,hy,opt⟩ := exists_max_image finite.toFinset (fun z ↦ tilt C.k w ⬝ᵥ z)
    ⟨x,(mem x).mpr ⟨ok,eq⟩⟩
  obtain ⟨fy,ry⟩ := (mem y).mp hy
  have win := fun z hz he ↦ opt z ((mem z).mpr ⟨hz,Eq.trans he ry⟩)
  obtain ⟨P,small,get⟩ := twoVariableSystems_aux_capture hb order lab C (tilt C.k w) y fy win (gridDigits _ _).1
  obtain ⟨j,hj⟩ := enum y fy P small
  have hit : best C (limits C y P) (tilt C.k w) (grid (t j)) := by
    rw [← hj]
    exact lp j ⟨_,hj.symm ▸ relax (lifted_region fy) P⟩
  obtain ⟨z,hz,rz,le⟩ := (good j).2 order ψ lab y fy (get _ hit)
  have small' (u) (hu : holds C u) : restricts C.k u := by
    intro i
    have h := bounds hu i
    rw [abs_le]
    omega
  refine ⟨z,(stableSetsWithPackingCertificate_aux_mem _ _).mpr ⟨j,hz⟩,rz.trans ry,?_⟩
  intro u hu ru
  exact le_of_not_gt fun gt ↦ ((opt u ((mem u).mpr ⟨hu,ru⟩)).trans le).not_gt
    ((gridDigits C.k w).2 _ _ (small' _ ((good j).1 z hz)) (small' _ hu) gt)

end
open GroupConstrainedIP Certificates TrimodularIP.Program TrimodularIP.Margin GroupSFM
local notation "BinRun" => TrimodularIP.Margin.Binary

section

open Stable.Clause

variable {Ω : Type} {D : Env Ω} {N : Ω → ℕ}
    {C : ∀ i, Clause.System (Fin (N i))} {w t : ∀ i, Fin (N i) → ℤ}

private theorem twoVariableSystems_aux_graphCode
    (size : SP D (fun i ↦ .idx (N i)))
    (allowed : SP D (fun i ↦ (Stable.Numbering.fin (N i)).node.bits (Clause.allowed (C i))))
    (rel : SP D (fun i ↦ (Stable.Numbering.fin (N i)).node.graph (C i).relation))
    (p : SP D (fun i ↦ .integerVector (w i))) :
    SP D (fun i ↦ .pair (graphInput (twoVariableSystems_aux_graph (C i)) (twoVariableSystems_aux_profit (C i) (w i))) (.mask (domain (C i)))) := by
  have A : SP D (fun i ↦ .mask (domain (C i))) := by
    simp_rw [← bits_mask,domain,indexBits]
    exact activeCode (C := C) size allowed
  have adj := graphCode (C := C) size rel
  have price := pricesCode (w := w) p
  refine Run.both (Run.both (A.len.vec ?_) (A.len.vec ?_)) A
  · intro E l a
    refine (A.len.pull l).vec fun F r b ↦ ?_
    have x := (A.pull l).mem (i := fun i ↦ i.2) a
    have y := (A.pull (r.trans l)).mem (i := fun i ↦ i.2) b
    have e := (((adj.pull l).get (i := fun i ↦ i.2) a).pull r).get (i := fun i ↦ i.2) b
    exact ((x.pull r).conj (y.conj e)).iff fun _ ↦ Iff.rfl
  intro E l a
  refine (((A.pull l).mem (i := fun i ↦ i.2) a).ite ((price.pull l).entry a) (Run.zeroQ E)).congr ?_
  intro i
  by_cases h : i.2 ∈ domain (C i.1) <;> simp [twoVariableSystems_aux_profit,h]

private theorem twoVariableSystems_aux_assignCode {A : ∀ i, Stable.Box.System (Fin (N i))}
    {S : ∀ i, Finset (Fin (points (N i)).n)}
    (floor : SP D fun i ↦ .integerVector (Stable.Box.floor (t i)))
    (active : SP D fun i ↦ .mask (domain (Stable.Box.rounding (A i) (t i))))
    (X : SP D fun i ↦ .mask (S i)) :
    SP D fun i ↦ .list .integerVector
      (if Complete (twoVariableSystems_aux_active (Stable.Box.rounding (A i) (t i)) (S i)) then
        [twoVariableSystems_aux_assignment (A i) (t i) (S i)] else []) := by
  let M := fun i ↦ twoVariableSystems_aux_active (Stable.Box.rounding (A i) (t i)) (S i)
  have bits : SP D (fun i ↦ (points (N i)).bits (M i)) := by
    simp_rw [M,twoVariableSystems_aux_active,pushBits,bits_mask]
    exact X.inter active
  have b := readCode floor.len bits
  simp_rw [bits_mask] at b
  have y : SP D fun i ↦ .integerVector (twoVariableSystems_aux_assignment (A i) (t i) (S i)) := by
    refine floor.len.vec fun E l j ↦ ?_
    have f := (floor.pull l).entry j
    have on := (b.pull l).mem (i := fun i ↦ i.2) j
    refine (on.ite (f.addQ (Run.oneQ E)) f).congr fun i ↦ ?_
    cases h : Clause.read (twoVariableSystems_aux_active (Stable.Box.rounding (A i.1) (t i.1)) (S i.1)) i.2 <;>
      simp [twoVariableSystems_aux_assignment,Stable.Box.choose,Stable.Box.option,M,h]
  refine ((completeCode floor.len bits).ite
    (Run.singleton (e := fun _ ↦ Value.integerVector) y)
    (Run.nil D (fun i ↦ @Value.integerVector (N i)))).congr fun i ↦ ?_
  dsimp only [M]
  split <;> rfl

end

section

open Stable.Clause
open Shared.Stable.Box

variable {Ω : Type} {src : Ω → Value} {N : Ω → ℕ}
    {C : ∀ i, Stable.Box.System (Fin (N i))} {w t : ∀ i, Fin (N i) → ℤ}

private theorem twoVariableSystems_aux_stable {H : ∀ i, SimpleGraph (Fin (N i))}
    (hg : 1 ≤ g) (hν : 1 ≤ ν) (seed : BinRun src (fun _ ↦ Seed.seed true))
    (arg : BinRun src (fun i ↦ graphInput (H i) (w i)))
    (pack : ∀ i, OddPackingAtMost (H i) q) :
    ∃ xs : ∀ i, List (Finset (Fin (N i))),
      (∀ i, twoVariableSystems_aux_list g ν (H i) (w i) (xs i)) ∧ BinRun src (fun i ↦ .list .mask (xs i)) := by
  -- Use the list program of Theorem 15.3 before wrapping it as Program.code.
  obtain ⟨list,_,d,e,run⟩ := simultaneousStableSets_aux_programs q g ν hg hν
  obtain ⟨_,data,ans⟩ := subroutine (q := list) (d := d) (e := e) (seed.pair arg)
    (indexBound arg.snd.len) fun i ↦ strongRun_code.mp (run (H i) (w i) (pack i)).1
  choose xs eq size ok using ans
  exact ⟨xs,ok,actCongr data eq⟩

set_option maxHeartbeats 800000 in
private theorem twoVariableSystems_aux_roundCode (hg : 1 ≤ g) (hν : 1 ≤ ν)
    (seed : BinRun src (fun _ ↦ Seed.seed true))
    (arg : BinRun src (fun i ↦ data (C i)))
    (p : BinRun src (fun i ↦ .integerVector (w i)))
    (z : BinRun src (fun i ↦ .integerVector (t i)))
    (pack : ∀ i, Clause.Packing (Stable.Box.signs (C i)) q) :
    ∃ ys : ∀ i, List (Fin (N i) → ℤ), (∀ i, twoVariableSystems_aux_close g ν (C i) (w i) (t i) (ys i)) ∧
      BinRun src (fun i ↦ .list .integerVector (ys i)) := by
  let A := fun i ↦ rounding (C i) (t i)
  have clauses := roundingCode (C := C) (t := t) seed arg z
  have input := Binary.map seed (p.pair clauses) fun _ h ↦
    twoVariableSystems_aux_graphCode (C := A) (w := w) h.fst.len h.snd.fst h.snd.snd h.fst
  have valid := fun i ↦ twoVariableSystems_aux_pack (twoVariableSystems_aux_noLoop (A i)) (indexPack (points (N i))
    (preserve _ q (retainPacking _ _ _ (pack i) : Clause.Packing (A i) q)))
  obtain ⟨xs,ok,code⟩ := twoVariableSystems_aux_stable (H := fun i ↦ twoVariableSystems_aux_graph (A i))
    (w := fun i ↦ twoVariableSystems_aux_profit (A i) (w i)) hg hν seed input.fst valid
  refine ⟨fun i ↦ twoVariableSystems_aux_trial (C i) (t i) (xs i),fun i ↦ twoVariableSystems_aux_trialOk (ok i),?_⟩
  refine Binary.map seed ((floorCode seed z).pair (input.snd.pair code)) fun E h ↦ ?_
  unfold twoVariableSystems_aux_trial
  refine stableSetsWithPackingCertificate_aux_joinCode h.snd.snd.len fun D l j ↦ ?_
  exact twoVariableSystems_aux_assignCode (D := D) (A := fun i ↦ C i.1) (t := fun i ↦ t i.1)
    (S := fun i ↦ (xs i.1).get i.2) (floor := h.fst.pull l)
    (h.snd.fst.pull l) ((h.snd.snd.pull l).listGet (i := fun i ↦ i.2) j)

set_option maxHeartbeats 800000 in
/-- Solve every guessed system, then concatenate the lists for its legal roundings. -/
private theorem twoVariableSystems_aux_boxCode {b : ℕ} (hg : 1 ≤ g) (hν : 1 ≤ ν)
    (hb : BlockingBound g ν b) (seed : BinRun src (fun _ ↦ Seed.seed true))
    (arg : BinRun src (fun i ↦ data (C i))) (p : BinRun src (fun i ↦ .integerVector (w i)))
    (pack : ∀ i, Clause.Packing (Stable.Box.signs (C i)) q) :
    ∃ xs : ∀ i, List (Fin (N i) → ℤ), (∀ i, twoVariableSystems_aux_covers g ν (C i) (w i) (xs i)) ∧
      BinRun src (fun i ↦ .list .integerVector (xs i)) := by
  have price := Binary.map seed (arg.pair p) fun _ h ↦
    tiltCode (k := fun i ↦ (C i).k) (w := w) h.fst.fst h.snd
  have dim : BinRun src (fun i ↦ .idx (N i)) := Binary.map seed p fun _ h ↦ h.len
  obtain ⟨m,d,enum,table⟩ := guessCode (C := C) b seed dim arg
  have count : BinRun src (fun i ↦ .idx (m i)) := Binary.map seed table fun _ h ↦ h.len
  let key := Binary.arg (fun i : Steps m ↦ src i.1) (fun i ↦ .idx i.2.val)
  have unit := key.fst.seq (seed.pull Sigma.fst)
  have base := key.fst.seq (arg.pull Sigma.fst)
  have cost := key.fst.seq (price.pull Sigma.fst)
  have items := key.fst.seq (table.pull Sigma.fst)
  have lim := Binary.map unit (items.pair key.snd)
    (z := fun i ↦ (Stable.Numbering.fin (N i.1)).node.weights (d i.1 i.2))
    fun _ h ↦ h.fst.get (i := fun i ↦ i.2) h.snd
  obtain ⟨z,opt,sol⟩ := gridCode (C := fun i : Steps m ↦ C i.1) (d := fun i ↦ d i.1 i.2)
    (w := fun i ↦ tilt (C i.1).k (w i.1)) unit base lim cost (fun i ↦ (gridDigits _ _).1)
  obtain ⟨ys,ok,code⟩ := twoVariableSystems_aux_roundCode (C := fun i : Steps m ↦ C i.1)
    (w := fun i ↦ tilt (C i.1).k (w i.1)) (t := z) hg hν unit base cost sol (fun i ↦ pack i.1)
  let X := fun i (j : Fin (m i)) ↦ ys ⟨i,j⟩
  have lists : BinRun src (fun i ↦ .list (.list .integerVector) (List.ofFn (X i))) :=
    (Binary.tab count code).congr fun i ↦ stableSetsWithPackingCertificate_aux_rows _ _
  exact ⟨fun i ↦ stableSetsWithPackingCertificate_aux_join (X i),
    fun i ↦ twoVariableSystems_aux_joinTrials hb (C i) (w i) (d i) (fun j ↦ z ⟨i,j⟩) (X i)
      (enum i) (fun j ↦ opt ⟨i,j⟩) (fun j ↦ ok ⟨i,j⟩),
    Binary.map seed lists fun _ h ↦ stableSetsWithPackingCertificate_aux_flatten h⟩

end

section

open Stable.Clause
open Stable.Box (act)

private def twoVariableSystems_aux_endSign (b : Bool) : ℤˣ := if b then 1 else -1

private theorem twoVariableSystems_aux_sign {a : ℤ} (ha : |a| ≤ 1) (ne : a ≠ 0) :
    ∃ s : ℤˣ, a = s := by
  have := abs_le.mp ha
  rcases (show a = 1 ∨ a = -1 by omega) with h|h
  · exact ⟨1,h⟩
  exact ⟨-1,h⟩

private theorem twoVariableSystems_aux_link {r : Fin m} {i j : Fin n} {a b : ℤˣ} (ne : i ≠ j)
    (h : R.A r i = a) (k : R.A r j = b) :
    let H := linkGraph R.A Fin.elim0
    ∃ e, H.Joins e i j ∧ H.σ e = -(a*b) := by
  rcases lt_or_gt_of_ne ne with l|l
  · exact ⟨⟨⟨.inl r,i,j,a,b⟩,l,h,k⟩,.inl ⟨rfl,rfl⟩,rfl⟩
  refine ⟨⟨⟨.inl r,j,i,b,a⟩,l,k,h⟩,.inr ⟨rfl,rfl⟩,?_⟩
  change -(b*a) = -(a*b)
  rw [mul_comm]

private def twoVariableSystems_aux_edges (R : Readings n m) : Finset (Fin n × Fin n) :=
  univ.filter fun e ↦ e.1 ≠ e.2 ∧ ∃ r, R.A r e.1 ≠ 0 ∧ R.A r e.2 ≠ 0

private def twoVariableSystems_aux_component (R : Readings n m) (v : Fin n) : Finset (Fin n) :=
  univ.filter (CanReach (twoVariableSystems_aux_edges R) v)

private theorem twoVariableSystems_aux_reach {v u : Fin n} :
    u ∈ twoVariableSystems_aux_component R v ↔ CanReach (twoVariableSystems_aux_edges R) v u := by
  simp [twoVariableSystems_aux_component]

private theorem twoVariableSystems_aux_self (R : Readings n m) (v : Fin n) : v ∈ twoVariableSystems_aux_component R v :=
  twoVariableSystems_aux_reach.mpr .refl

private theorem twoVariableSystems_aux_reverse {u v : Fin n} (h : CanReach (twoVariableSystems_aux_edges R) v u) :
    CanReach (twoVariableSystems_aux_edges R) u v := by
  induction h with
  | refl => exact .refl
  | tail _ e ih =>
    obtain ⟨ne,r,a,b⟩ := (mem_filter.mp e).2
    exact Relation.ReflTransGen.head (mem_filter.mpr ⟨mem_univ _,ne.symm,r,b,a⟩) ih

private theorem twoVariableSystems_aux_class {u v : Fin n} (h : u ∈ twoVariableSystems_aux_component R v) :
    twoVariableSystems_aux_component R u = twoVariableSystems_aux_component R v := by
  ext x
  rw [twoVariableSystems_aux_reach,twoVariableSystems_aux_reach]
  exact ⟨fun t ↦ (twoVariableSystems_aux_reach.mp h).trans t,fun t ↦ (twoVariableSystems_aux_reverse (twoVariableSystems_aux_reach.mp h)).trans t⟩

private theorem twoVariableSystems_aux_signedReach {u v : Fin n} (h : u ∈ twoVariableSystems_aux_component R v) :
    Relation.ReflTransGen (fun i j ↦ ∃ e, (linkGraph R.A Fin.elim0).Joins e i j) v u := by
  have hr := twoVariableSystems_aux_reach.mp h
  clear h
  induction hr with
  | refl => exact .refl
  | tail _ e ih =>
    obtain ⟨ne,r,a,b⟩ := (mem_filter.mp e).2
    obtain ⟨s,hs⟩ := twoVariableSystems_aux_sign (R.entries _ _) a
    obtain ⟨t,ht⟩ := twoVariableSystems_aux_sign (R.entries _ _) b
    obtain ⟨k,hk,_⟩ := twoVariableSystems_aux_link (R := R) ne hs ht
    exact ih.tail ⟨k,hk⟩

private theorem twoVariableSystems_aux_endpoints {i j : Literal (Fin n)}
    (h : (Gain.Reading.physical R.A).ban i j) :
    let H := linkGraph R.A Fin.elim0
    ∃ e, H.Joins e i.1 j.1 ∧ H.σ e = -(twoVariableSystems_aux_endSign i.2 * twoVariableSystems_aux_endSign j.2) := by
  obtain ⟨ne,⟨r,d⟩,eq⟩ := h
  have a := congrFun eq i.1
  have b := congrFun eq j.1
  simp [Gain.Reading.unit,Gain.Reading.row,ne,ne.symm] at a b
  cases d
  · have h := twoVariableSystems_aux_link (R := R) (r := r) (a := -twoVariableSystems_aux_endSign i.2) (b := -twoVariableSystems_aux_endSign j.2)
      ne (by cases e : i.2 <;> simp [act,twoVariableSystems_aux_endSign,e] at a ⊢ <;> omega)
      (by cases e : j.2 <;> simp [act,twoVariableSystems_aux_endSign,e] at b ⊢ <;> omega)
    simpa only [neg_mul_neg] using h
  exact twoVariableSystems_aux_link (R := R) (r := r) (a := twoVariableSystems_aux_endSign i.2) (b := twoVariableSystems_aux_endSign j.2)
    ne (by cases e : i.2 <;> simp [act,twoVariableSystems_aux_endSign,e] at a ⊢ <;> omega)
    (by cases e : j.2 <;> simp [act,twoVariableSystems_aux_endSign,e] at b ⊢ <;> omega)

private theorem twoVariableSystems_aux_color (a b : ℤˣ) (s t : Bool)
    (h : -(twoVariableSystems_aux_endSign s * twoVariableSystems_aux_endSign t) = a*b) :
    (decide (a = 1) == s) ≠ (decide (b = 1) == t) := by
  rcases Int.units_eq_one_or a with rfl|rfl <;>
    rcases Int.units_eq_one_or b with rfl|rfl <;> cases s <;> cases t <;>
      revert h <;> decide

/-- Apply the vertex signing in Lemma I.2 to the subgraph on the chosen vertices. -/
private theorem twoVariableSystems_aux_unbalanced (R : Readings n m) (X : Finset (Fin n))
    (h : ¬ Clause.Balanced (Gain.Reading.physical R.A) X) :
    ∃ C : (linkGraph R.A Fin.elim0).Cycle, C.Unbalanced ∧ Set.range C.vertex ⊆ (X : Set (Fin n)) := by
  let H := linkGraph R.A Fin.elim0
  let P : Cut.PortGraph (Fin n) {e // IsLink R.A (t := 0) Fin.elim0 e} Empty Unit :=
    ⟨H,fun e ↦ e.property.1.ne,Empty.elim,Empty.elim,∅,fun _ ↦ (),fun _ ↦ ()⟩
  by_contra no
  obtain ⟨f,hf⟩ := Cut.unbalancedClosedWalks_aux_signs P (X : Set (Fin n)) no
  apply h
  refine ⟨fun i ↦ if h : i ∈ X then decide (f ⟨i,h⟩ = 1) else false,?_⟩
  intro i j hi hj ban
  obtain ⟨e,he,hs⟩ := twoVariableSystems_aux_endpoints (R := R) ban
  dsimp only
  rw [dite_eq_left hi,dite_eq_left hj]
  exact twoVariableSystems_aux_color _ _ _ _ (hs.symm.trans (hf e ⟨_,hi⟩ ⟨_,hj⟩ he))

end

section

open Stable.Clause (Literal)
open Stable.Box (atLit act holds)
open Gain.Reading (Simple row unit unit_dot)

private theorem twoVariableSystems_aux_simple (R : Readings n m) (e : Literal (Fin m)) : Simple (Gain.Reading.row R.A e) := by
  refine Gain.Reading.simple_signs R.A (fun r ↦ ?_) e
  let S := (Function.support (R.A r)).toFinset
  have card : S.card ∈ Set.Icc 1 2 := by
    simpa only [S,Set.ncard_eq_toFinset_card'] using R.arity r
  have mem (i) : i ∈ S ↔ R.A r i ≠ 0 := by simp [S,Function.mem_support]
  let L := fun i ↦ (i,decide (0 < R.A r i))
  have coeff {i} (hi : i ∈ S) : R.A r i = act (L i).2 (1 : ℤ) := by
    have := abs_le.mp (R.entries r i)
    have ne := (mem i).mp hi
    simp [act,L]
    split <;> omega
  rw [Set.mem_Icc] at card
  rcases (show S.card = 1 ∨ S.card = 2 by omega) with a|a
  · obtain ⟨i,h⟩ := card_eq_one.mp a
    refine .inr (.inl ⟨L i,funext fun j ↦ ?_⟩)
    by_cases eq : j = i
    · subst j
      simpa only [unit,ite_eq_left (show i = (L i).1 from rfl)] using coeff (i := i) (by simp [h])
    have hz := not_ne_iff.mp ((mem j).not.mp (by simp [h,eq]))
    simp [hz,unit,L,eq]
  obtain ⟨i,j,ne,h⟩ := card_eq_two.mp a
  refine .inr (.inr ⟨L i,L j,ne,funext fun u ↦ ?_⟩)
  by_cases a : u = i
  · subst u
    simpa [unit,L,ne] using coeff (i := i) (by simp [h])
  by_cases b : u = j
  · subst u
    simpa [unit,L,ne.symm] using coeff (i := j) (by simp [h])
  have hz := not_ne_iff.mp ((mem u).not.mp (by simp [h,a,b]))
  simp [hz,unit,L,a,b]

private theorem twoVariableSystems_aux_range (R : Readings n m) (e : Literal (Fin m))
    {x : Fin n → ℤ} (hx : ∀ i, |x i| ≤ (k : ℤ)) :
    |Gain.Reading.row R.A e ⬝ᵥ x| ≤ 2 * (k : ℤ) := by
  have h (i : Literal (Fin n)) : |atLit x i| ≤ (k : ℤ) := by
    rcases i with ⟨i,b⟩
    cases b <;> simpa [atLit,act] using hx i
  rcases twoVariableSystems_aux_simple R e with h0|⟨i,he⟩|⟨i,j,_,he⟩
  · simp [h0]
  · rw [he,unit_dot]; linarith [h i]
  rw [he,add_dotProduct,unit_dot,unit_dot,two_mul]
  exact (abs_add_le ..).trans (add_le_add (h i) (h j))

private def twoVariableSystems_aux_rhs (R : Readings n m) (z : Fin n → ℤ) (k : ℕ) (e : Literal (Fin m)) : ℤ :=
  if e.2 then R.upper e.1 - (R.A *ᵥ z) e.1
  else if (R.lower e.1).isSome then (R.A *ᵥ z) e.1 - (R.lower e.1).getD 0 else 2 * (k : ℤ)

private def twoVariableSystems_aux_fee (R : Readings n m) (z : Fin n → ℤ) (k : ℕ) (e : Literal (Fin m)) : ℤ :=
  max (-(2 * (k : ℤ)) - 1) (twoVariableSystems_aux_rhs R z k e)

private theorem twoVariableSystems_aux_rows (R : Readings n m) (z x : Fin n → ℤ)
    (hx : ∀ i, |x i| ≤ (k : ℤ)) :
    intVec ℝ (z+x) ∈ R.Q ↔ ∀ e, Gain.Reading.row R.A e ⬝ᵥ x ≤ twoVariableSystems_aux_fee R z k e := by
  have eq (r) : (realMat R.A *ᵥ intVec ℝ (z+x)) r =
      (((R.A *ᵥ z) r + (R.A *ᵥ x) r : ℤ) : ℝ) := by
    rw [← Pi.add_apply,← mulVec_add]
    simp [mulVec,dotProduct,realMat,intVec]
  have pos (i) : Gain.Reading.row R.A (i,true) ⬝ᵥ x = (R.A *ᵥ x) i := rfl
  have neg (i) : Gain.Reading.row R.A (i,false) ⬝ᵥ x = -(R.A *ᵥ x) i := neg_dotProduct _ _
  have le (e) : Gain.Reading.row R.A e ⬝ᵥ x ≤ twoVariableSystems_aux_fee R z k e ↔ Gain.Reading.row R.A e ⬝ᵥ x ≤ twoVariableSystems_aux_rhs R z k e := by
    have := abs_le.mp (twoVariableSystems_aux_range R e hx)
    unfold twoVariableSystems_aux_fee
    omega
  simp only [Readings.Q,Set.mem_ofPred_eq,eq,Int.cast_le,le]
  constructor
  · rintro h ⟨i,b⟩
    have u := h i
    have lo := twoVariableSystems_aux_range R (i,false) hx
    rw [neg,abs_neg,abs_le] at lo
    cases b <;> cases hl : R.lower i <;> simp [pos,neg,twoVariableSystems_aux_rhs,hl] at u ⊢ <;> omega
  intro h i
  have up := h (i,true)
  have lo := h (i,false)
  cases hl : R.lower i <;> simp [pos,neg,twoVariableSystems_aux_rhs,hl] at up lo ⊢ <;> omega

def twoVariableSystems_aux_min (R : Readings n m) (z : Fin n → ℤ) (k : ℕ)
    (d : ℤ) (v : Fin n → ℤ) : ℤ :=
  (insert d ((univ.filter fun e ↦ Gain.Reading.row R.A e = v).image (twoVariableSystems_aux_fee R z k))).min' (insert_nonempty ..)

private theorem twoVariableSystems_aux_minLe {z : Fin n → ℤ} {e : Literal (Fin m)} {v} (d : ℤ)
    (h : Gain.Reading.row R.A e = v) : twoVariableSystems_aux_min R z k d v ≤ twoVariableSystems_aux_fee R z k e :=
  min'_le _ _ (mem_insert_of_mem (mem_image.mpr ⟨e,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩))

private theorem twoVariableSystems_aux_cases (R : Readings n m) (z : Fin n → ℤ) (k : ℕ) (d : ℤ) (v) :
    twoVariableSystems_aux_min R z k d v = d ∨ ∃ e, Gain.Reading.row R.A e = v ∧ twoVariableSystems_aux_min R z k d v = twoVariableSystems_aux_fee R z k e := by
  have h : twoVariableSystems_aux_min R z k d v ∈ insert d ((univ.filter fun e ↦ Gain.Reading.row R.A e = v).image (twoVariableSystems_aux_fee R z k)) :=
    min'_mem _ (insert_nonempty ..)
  rcases mem_insert.mp h with a|a
  · exact .inl a
  obtain ⟨e,h,e'⟩ := mem_image.mp a
  exact .inr ⟨e,(mem_filter.mp h).2,e'.symm⟩

def twoVariableSystems_aux_system (R : Readings n m) (z : Fin n → ℤ) (k : ℕ) : Stable.Box.System (Fin n) where
  k := k
  upper i := twoVariableSystems_aux_min R z k k (unit i)
  bound i j := twoVariableSystems_aux_min R z k (2*k) (unit i + unit j)
  box := fun i ↦ min'_le _ _ (mem_insert_self ..)
  symm := fun _ _ ↦ by rw [add_comm]

theorem twoVariableSystems_aux_holds (R : Readings n m) (z x : Fin n → ℤ) (k : ℕ) :
    holds (twoVariableSystems_aux_system R z k) x ↔ intVec ℝ (z+x) ∈ R.Q ∧ ∀ i, |x i| ≤ (k : ℤ) := by
  let C := twoVariableSystems_aux_system R z k
  constructor
  · intro h
    have cap (i) : atLit x i ≤ (k : ℤ) := (h.1 i).trans (C.box i)
    have hx (i) : |x i| ≤ (k : ℤ) := abs_le.mpr ⟨neg_le.mp (cap (i,false)),cap (i,true)⟩
    refine ⟨(twoVariableSystems_aux_rows R z x hx).mpr fun e ↦ ?_,hx⟩
    rcases twoVariableSystems_aux_simple R e with h0|⟨i,he⟩|⟨i,j,ne,he⟩
    · obtain ⟨i,hi⟩ := (Set.ncard_pos (Set.toFinite _)).mp
        (show 0 < (Function.support (R.A e.1)).ncard from (R.arity e.1).1)
      have hv := congrFun h0 i
      change R.A e.1 i ≠ 0 at hi
      cases hd : e.2 <;> simp [Gain.Reading.row,act,hd,hi] at hv
    · rw [he,unit_dot]
      exact (h.1 i).trans (twoVariableSystems_aux_minLe _ he)
    rw [he,add_dotProduct,unit_dot,unit_dot]
    refine le_trans ?_ (twoVariableSystems_aux_minLe (2*k) he)
    by_cases edge : C.bound i j < 2 * (k : ℤ)
    · exact h.2 i j ⟨ne,edge⟩
    exact (add_le_add (cap i) (cap j)).trans (by rw [← two_mul]; exact le_of_not_gt edge)
  rintro ⟨h,hx⟩
  have cap (i : Literal (Fin n)) : atLit x i ≤ (k : ℤ) := by
    have a := abs_le.mp (hx i.1)
    unfold atLit act
    split <;> omega
  have rows := (twoVariableSystems_aux_rows R z x hx).mp h
  have le (v : Fin n → ℤ) (d) (hd : v ⬝ᵥ x ≤ d) : v ⬝ᵥ x ≤ twoVariableSystems_aux_min R z k d v := by
    rcases twoVariableSystems_aux_cases R z k d v with eq|⟨e,rfl,eq⟩
    · exact hd.trans_eq eq.symm
    exact (rows e).trans_eq eq.symm
  constructor
  · intro i
    rw [← unit_dot]
    exact le _ _ (by rw [unit_dot]; exact cap i)
  intro i j _
  rw [← unit_dot,← unit_dot,← add_dotProduct]
  exact le _ _ (by rw [add_dotProduct,unit_dot,unit_dot,two_mul]; exact add_le_add (cap i) (cap j))

end

section

open Stable.Clause (Literal)
open Stable.Box (atLit act holds)

variable {C : Stable.Box.System (Fin n)} {A : Finset (Fin n)}

private def twoVariableSystems_aux_part (C : Stable.Box.System (Fin n)) (A : Finset (Fin n)) :
    Stable.Box.System (Fin n) where
  k := C.k
  upper i := if i.1 ∈ A then C.upper i else 0
  bound i j := if i.1 ∈ A ∧ j.1 ∈ A then C.bound i j else 2 * (C.k : ℤ)
  box i := by
    split
    · exact C.box i
    exact Int.natCast_nonneg _
  symm i j := by simp only [C.symm i j,and_comm]

private theorem twoVariableSystems_aux_partEdge (i j : Literal (Fin n)) :
    Stable.Box.edge (twoVariableSystems_aux_part C A) i j ↔ i.1 ∈ A ∧ j.1 ∈ A ∧ Stable.Box.edge C i j := by
  simp only [Stable.Box.edge,twoVariableSystems_aux_part]
  split <;> simp_all

private def twoVariableSystems_aux_sub (A : Finset (Fin n)) (x : Fin n → ℤ) (i : Fin n) :=
  if i ∈ A then x i else 0

private def twoVariableSystems_aux_patch (A : Finset (Fin n)) (x y : Fin n → ℤ) (i : Fin n) :=
  if i ∈ A then y i else x i

private theorem twoVariableSystems_aux_subHolds (A : Finset (Fin n)) (h : holds C x) :
    holds (twoVariableSystems_aux_part C A) (twoVariableSystems_aux_sub A x) := by
  constructor
  · intro i
    by_cases hi : i.1 ∈ A
    · simpa [twoVariableSystems_aux_part,atLit,twoVariableSystems_aux_sub,hi] using h.1 i
    simp [twoVariableSystems_aux_part,atLit,twoVariableSystems_aux_sub,hi,act]
  intro i j edge
  obtain ⟨hi,hj,e⟩ := twoVariableSystems_aux_partEdge i j |>.mp edge
  simpa [twoVariableSystems_aux_part,atLit,twoVariableSystems_aux_sub,hi,hj] using h.2 i j e

private theorem twoVariableSystems_aux_fixed {y : Fin n → ℤ} (h : holds (twoVariableSystems_aux_part C A) y) :
    twoVariableSystems_aux_sub A y = y := by
  ext i
  by_cases hi : i ∈ A
  · simp [twoVariableSystems_aux_sub,hi]
  have u := h.1 (i,true)
  have d := h.1 (i,false)
  simp [twoVariableSystems_aux_part,atLit,act,hi,twoVariableSystems_aux_sub] at u d ⊢
  omega

private def twoVariableSystems_aux_respects (C : Stable.Box.System (Fin n)) (R : Readings n m) :=
  ∀ i j, Stable.Box.edge C i j → (Gain.Reading.physical R.A).ban i j

private theorem twoVariableSystems_aux_respectsSystem (R : Readings n m) (z : Fin n → ℤ) (k : ℕ) :
    twoVariableSystems_aux_respects (twoVariableSystems_aux_system R z k) R := by
  intro i j h
  refine ⟨h.1,?_⟩
  rcases twoVariableSystems_aux_cases R z k (2*k) (Gain.Reading.unit i + Gain.Reading.unit j) with eq|⟨e,he,_⟩
  · exact (ne_of_lt h.2 eq).elim
  exact ⟨e,he⟩

private theorem twoVariableSystems_aux_same (h : twoVariableSystems_aux_respects C R) {i j} (e : Stable.Box.edge C i j) :
    twoVariableSystems_aux_component R i.1 = twoVariableSystems_aux_component R j.1 := by
  obtain ⟨ne,⟨r,d⟩,eq⟩ := h _ _ e
  have a := congrFun eq i.1
  have b := congrFun eq j.1
  simp [Gain.Reading.unit,Gain.Reading.row,ne,ne.symm] at a b
  refine twoVariableSystems_aux_class (twoVariableSystems_aux_reach.mpr (.single (mem_filter.mpr ⟨mem_univ _,ne.symm,r,?_,?_⟩)))
  · intro zero
    cases d <;> cases hj : j.2 <;> simp [zero,act,hj] at b
  intro zero
  cases d <;> cases hi : i.2 <;> simp [zero,act,hi] at a

private theorem twoVariableSystems_aux_partPack (h : twoVariableSystems_aux_respects C R) (pack : ComponentPacking
    (linkGraph R.A Fin.elim0) q) (v : Fin n) :
    Clause.Packing (Stable.Box.signs (twoVariableSystems_aux_part C (twoVariableSystems_aux_component R v))) q := by
  let A := twoVariableSystems_aux_component R v
  intro l X dis bad
  by_contra! lt
  have cyc (i : Fin l) := twoVariableSystems_aux_unbalanced R (X i ∩ A)
  have no (i : Fin l) : ¬ Clause.Balanced (Gain.Reading.physical R.A) (X i ∩ A) := by
    rintro ⟨s,ok⟩
    apply bad i
    refine ⟨s,fun a b ha hb e ↦ ?_⟩
    obtain ⟨u,w,f⟩ := (twoVariableSystems_aux_partEdge a b).mp e
    exact ok a b (mem_inter.mpr ⟨ha,u⟩) (mem_inter.mpr ⟨hb,w⟩) (h a b f)
  choose D neg sub using fun i ↦ cyc i (no i)
  let e := Fin.castLEEmb (show q+1 ≤ l from lt)
  refine pack v ⟨fun i ↦ D (e i),fun i ↦ ⟨neg _,fun j ↦ twoVariableSystems_aux_signedReach ?_⟩,?_⟩
  · exact (mem_inter.mp (sub (e i) (Set.mem_range_self j))).2
  intro i j ne
  exact Set.disjoint_left.mpr fun x hi hj ↦ disjoint_left.mp (dis (e.injective.ne ne))
    (mem_inter.mp (sub _ hi)).1 (mem_inter.mp (sub _ hj)).1

private theorem twoVariableSystems_aux_patchHolds (h : twoVariableSystems_aux_respects C R) {v : Fin n} {y : Fin n → ℤ}
    (hx : holds C x) (hy : holds (twoVariableSystems_aux_part C (twoVariableSystems_aux_component R v)) y) :
    holds C (twoVariableSystems_aux_patch (twoVariableSystems_aux_component R v) x y) := by
  constructor
  · intro i
    by_cases hi : i.1 ∈ twoVariableSystems_aux_component R v
    · simpa [twoVariableSystems_aux_part,twoVariableSystems_aux_patch,atLit,hi] using hy.1 i
    simpa [twoVariableSystems_aux_patch,atLit,hi] using hx.1 i
  intro i j e
  have eq := twoVariableSystems_aux_same h e
  by_cases hi : i.1 ∈ twoVariableSystems_aux_component R v
  · have hj : j.1 ∈ twoVariableSystems_aux_component R v := by rw [← twoVariableSystems_aux_class hi,eq]; exact twoVariableSystems_aux_self _ _
    have edge := (twoVariableSystems_aux_partEdge i j).mpr ⟨hi,hj,e⟩
    simpa [twoVariableSystems_aux_patch,twoVariableSystems_aux_part,atLit,hi,hj] using hy.2 i j edge
  have hj : j.1 ∉ twoVariableSystems_aux_component R v := fun hj ↦
    hi (by rw [← twoVariableSystems_aux_class hj,← eq]; exact twoVariableSystems_aux_self _ _)
  simpa [twoVariableSystems_aux_patch,atLit,hi,hj] using hx.2 i j e

end

section

open Stable.Box (holds bounds separates restricts tilt gridDigits)

variable {C : Stable.Box.System (Fin n)} {w : Fin n → ℤ}
  {xs : Fin n → List (Fin n → ℤ)}

private def twoVariableSystems_aux_parts (g ν : ℕ) (C : Stable.Box.System (Fin n)) (R : Readings n m)
    (w : Fin n → ℤ) (xs : Fin n → List (Fin n → ℤ)) :=
  ∀ i, twoVariableSystems_aux_covers g ν (twoVariableSystems_aux_part C (twoVariableSystems_aux_component R i)) w (xs i)

theorem twoVariableSystems_aux_small (h : holds C x) : restricts C.k x := by
  intro i
  have := bounds h i
  rw [abs_le]
  omega

private theorem twoVariableSystems_aux_patchSum (A : Finset (Fin n)) (x y : Fin n → ℤ) :
    w ⬝ᵥ twoVariableSystems_aux_patch A x y + w ⬝ᵥ twoVariableSystems_aux_sub A x = w ⬝ᵥ x + w ⬝ᵥ twoVariableSystems_aux_sub A y := by
  rw [← dotProduct_add,← dotProduct_add]
  congr 1
  ext i
  simp only [Pi.add_apply,twoVariableSystems_aux_patch,twoVariableSystems_aux_sub]
  split <;> simp [add_comm]

private theorem twoVariableSystems_aux_project (h : twoVariableSystems_aux_respects C R) (sep : separates C.k w)
    (lists : twoVariableSystems_aux_parts g ν C R w xs)
    (order : Fintype.card G ≤ g) (lab : twoVariableSystems_aux_local ν ψ)
    (ok : holds C x) (win : ∀ z, holds C z → ψ z = ψ x → w ⬝ᵥ z ≤ w ⬝ᵥ x)
    (i : Fin n) :
    twoVariableSystems_aux_sub (twoVariableSystems_aux_component R i) x ∈ xs i := by
  let A := twoVariableSystems_aux_component R i
  let φ := fun y ↦ ψ (twoVariableSystems_aux_patch A x y)
  have tag : twoVariableSystems_aux_local ν φ := by
    intro I X f localX
    refine lab (fun S ↦ twoVariableSystems_aux_patch A x (X S)) f ?_
    intro j S T eq
    simp only [twoVariableSystems_aux_patch,localX j S T eq]
  have eq : φ (twoVariableSystems_aux_sub A x) = ψ x := by
    apply congrArg ψ
    ext j
    by_cases hj : j ∈ A <;> simp [twoVariableSystems_aux_patch,twoVariableSystems_aux_sub,hj]
  obtain ⟨y,hy,he,best⟩ := (lists i).2 order φ tag _
    ⟨_,twoVariableSystems_aux_subHolds A ok,eq⟩
  have fy := (lists i).1 y hy
  have good := twoVariableSystems_aux_patchHolds h ok fy
  have le := win _ good he
  have val := twoVariableSystems_aux_patchSum (w := w) A x y
  rw [twoVariableSystems_aux_fixed fy] at val
  have ge := best _ (twoVariableSystems_aux_subHolds A ok) eq
  have same := sep _ _ (twoVariableSystems_aux_small good) (twoVariableSystems_aux_small ok)
    (le_antisymm le (by change w ⬝ᵥ twoVariableSystems_aux_sub A x ≤ w ⬝ᵥ y at ge; linarith))
  have e : twoVariableSystems_aux_sub A x = y := by
    conv_lhs => rw [← same]
    exact Eq.trans (show twoVariableSystems_aux_sub A (twoVariableSystems_aux_patch A x y) = twoVariableSystems_aux_sub A y by
      ext j; by_cases hj : j ∈ A <;> simp [twoVariableSystems_aux_sub,twoVariableSystems_aux_patch,hj]) (twoVariableSystems_aux_fixed fy)
  exact e.symm ▸ hy

private def twoVariableSystems_aux_entries (L : List (Fin n → ℤ)) (i : Fin L.length) : Stable.Box.Result n :=
  ⟨True,L.get i⟩

private def twoVariableSystems_aux_head (a : Fin n → Stable.Box.Result n) : Fin n → ℤ := fun i ↦ (a i).x i

private def twoVariableSystems_aux_start (a : Fin n → Stable.Box.Result n) :=
  if ∀ i, (a i).ok then [twoVariableSystems_aux_head a] else []

theorem twoVariableSystems_aux_bestExists (C : Stable.Box.System (Fin n)) (w : Fin n → ℤ)
    (P : (Fin n → ℤ) → Prop) (feas : ∃ x, holds C x ∧ P x) :
    ∃ y, holds C y ∧ P y ∧ ∀ z, holds C z → P z → w ⬝ᵥ z ≤ w ⬝ᵥ y := by
  have finite : {z | holds C z ∧ P z}.Finite :=
    (Set.Finite.pi (fun _ : Fin n ↦ Set.finite_Icc (-(C.k : ℤ)) (C.k : ℤ))).subset
      (fun _ h i _ ↦ bounds h.1 i)
  have mem (z) : z ∈ finite.toFinset ↔ holds C z ∧ P z := Set.Finite.mem_toFinset _
  obtain ⟨x,hx⟩ := feas
  obtain ⟨y,hy,opt⟩ := exists_max_image finite.toFinset (fun z ↦ w ⬝ᵥ z) ⟨x,(mem x).mpr hx⟩
  exact ⟨y,((mem y).mp hy).1,((mem y).mp hy).2,fun z h p ↦ opt z ((mem z).mpr ⟨h,p⟩)⟩

private theorem twoVariableSystems_aux_initial (hg : 1 ≤ g) (h : twoVariableSystems_aux_respects C R)
    (sep : separates C.k w) (lists : twoVariableSystems_aux_parts g ν C R w xs)
    {a : Fin n → Stable.Box.Result n}
    (top : ∀ i, Stable.Box.first w (twoVariableSystems_aux_entries (xs i)) (a i)) :
    (∀ y ∈ twoVariableSystems_aux_start a, holds C y) ∧
    (∀ x, holds C x → ∃ y ∈ twoVariableSystems_aux_start a, holds C y ∧ ∀ z, holds C z → w ⬝ᵥ z ≤ w ⬝ᵥ y) := by
  have entry (i) (ok : (a i).ok) : holds (twoVariableSystems_aux_part C (twoVariableSystems_aux_component R i)) (a i).x := by
    obtain ⟨j,e⟩ := (top i).1 ok
    rw [← e]
    exact (lists i).1 _ (List.get_mem _ j)
  have existsPoint (ok : ∀ i, (a i).ok) : ∃ y, holds C y := by
    let rep := fun i ↦ (twoVariableSystems_aux_component R i).min' ⟨i,twoVariableSystems_aux_self R i⟩
    have mem (i) : rep i ∈ twoVariableSystems_aux_component R i := min'_mem _ _
    have active (i) : holds (twoVariableSystems_aux_part C (twoVariableSystems_aux_component R i)) (a (rep i)).x := by
      have f := entry (rep i) (ok _)
      rw [twoVariableSystems_aux_class (mem i)] at f
      exact f
    refine ⟨fun i ↦ (a (rep i)).x i,fun i ↦ ?_,fun i j e ↦ ?_⟩
    · have f := (active i.1).1 i
      simpa [twoVariableSystems_aux_part,twoVariableSystems_aux_self,Stable.Box.atLit] using f
    have same := twoVariableSystems_aux_same h e
    have other : j.1 ∈ twoVariableSystems_aux_component R i.1 := by rw [same]; exact twoVariableSystems_aux_self R _
    have eq : rep i.1 = rep j.1 := by unfold rep; congr 1
    have f := (active i.1).2 i j ((twoVariableSystems_aux_partEdge i j).mpr ⟨twoVariableSystems_aux_self _ _,other,e⟩)
    simpa [twoVariableSystems_aux_part,twoVariableSystems_aux_self,Stable.Box.atLit,other,eq] using f
  have found (x) (hx : holds C x) :
      (∀ i, (a i).ok) ∧ holds C (twoVariableSystems_aux_head a) ∧ ∀ z, holds C z → w ⬝ᵥ z ≤ w ⬝ᵥ twoVariableSystems_aux_head a := by
    obtain ⟨y,hy,_,best⟩ := twoVariableSystems_aux_bestExists C w (fun _ ↦ True) ⟨x,hx,trivial⟩
    have localY : twoVariableSystems_aux_local ν (fun _ : Fin n → ℤ ↦ (0 : ZMod 1)) := by
      intro I X f _
      exact ⟨0,Fin.elim0,fun _ ↦ by simp,fun j ↦ Fin.elim0 j⟩
    have matchY (i) : (a i).ok ∧ (a i).x = twoVariableSystems_aux_sub (twoVariableSystems_aux_component R i) y := by
      have cover := twoVariableSystems_aux_project (ψ := fun _ ↦ (0 : ZMod 1)) h sep lists (by simpa using hg : Fintype.card (ZMod 1) ≤ g)
        localY hy (fun z hz _ ↦ best z hz trivial) i
      obtain ⟨j,hj⟩ := List.mem_iff_get.mp cover
      obtain ⟨ok,le⟩ := (top i).2 j trivial
      change w ⬝ᵥ (xs i).get j ≤ _ at le
      rw [hj] at le
      have f := entry i ok
      have b := best _ (twoVariableSystems_aux_patchHolds h hy f) trivial
      have t := twoVariableSystems_aux_patchSum (w := w) (twoVariableSystems_aux_component R i) y (a i).x
      rw [twoVariableSystems_aux_fixed f] at t
      exact ⟨ok,sep _ _ (twoVariableSystems_aux_small (C := twoVariableSystems_aux_part C (twoVariableSystems_aux_component R i)) f) (twoVariableSystems_aux_small (C := twoVariableSystems_aux_part C (twoVariableSystems_aux_component R i)) (twoVariableSystems_aux_subHolds _ hy))
        (le_antisymm (by linarith) le)⟩
    have eq : twoVariableSystems_aux_head a = y := by ext i; simp [twoVariableSystems_aux_head,(matchY i).2,twoVariableSystems_aux_sub,twoVariableSystems_aux_self]
    rw [eq]
    exact ⟨fun i ↦ (matchY i).1,hy,fun z hz ↦ best z hz trivial⟩
  constructor
  · intro y hy
    unfold twoVariableSystems_aux_start at hy
    split at hy
    next ok =>
      obtain ⟨z,hz⟩ := existsPoint ok
      exact (List.mem_singleton.mp hy).symm ▸ (found z hz).2.1
    contradiction
  intro x hx
  obtain ⟨ok,f,b⟩ := found x hx
  exact ⟨twoVariableSystems_aux_head a,by simp [twoVariableSystems_aux_start,ok],f,b⟩

end

section

open Stable.Box (holds bounds separates restricts tilt gridDigits)

variable {C : Stable.Box.System (Fin n)} {w : Fin n → ℤ}
  {xs : Fin n → List (Fin n → ℤ)}

private def twoVariableSystems_aux_diff (R : Readings n m) (x y : Fin n → ℤ) :=
  (univ.filter fun i ↦ x i ≠ y i).image (twoVariableSystems_aux_component R)

private def twoVariableSystems_aux_mix (R : Readings n m) (x y : Fin n → ℤ)
    (S : Finset (Finset (Fin n))) (i : Fin n) :=
  if twoVariableSystems_aux_component R i ∈ S then y i else x i

private theorem twoVariableSystems_aux_mixFeasible (h : twoVariableSystems_aux_respects C R) {y : Fin n → ℤ}
    (hx : holds C x) (hy : holds C y) (S : Finset (Finset (Fin n))) :
    holds C (twoVariableSystems_aux_mix R x y S) := by
  constructor
  · intro i
    by_cases hi : twoVariableSystems_aux_component R i.1 ∈ S
    · simpa [twoVariableSystems_aux_mix,Stable.Box.atLit,hi] using hy.1 i
    simpa [twoVariableSystems_aux_mix,Stable.Box.atLit,hi] using hx.1 i
  intro i j e
  have eq := twoVariableSystems_aux_same h e
  by_cases hj : twoVariableSystems_aux_component R j.1 ∈ S
  · simpa [twoVariableSystems_aux_mix,Stable.Box.atLit,eq,hj] using hy.2 i j e
  simpa [twoVariableSystems_aux_mix,Stable.Box.atLit,eq,hj] using hx.2 i j e

private theorem twoVariableSystems_aux_count {E : Type} [Fintype E] {b : ℕ} (hb : BlockingBound g ν b)
    (order : Fintype.card G ≤ g) (φ : Finset E → G)
    (lab : AritySum ν (fun i S ↦ i ∈ S) φ) (D : Finset E)
    (change : ∀ S ⊆ D, 0 < S.card → φ S ≠ φ ∅) : D.card ≤ b := by
  let L : Set (Finset E) := {S | S ⊆ D}
  let F := fun S : Finset E ↦ (S.card : ℝ)
  have good : SupermodularOn L F := by
    refine ⟨?_, ?_, ?_, by simp [F]⟩
    · rw [Positive.RingFamily, Set.coe_toFinset]
      exact ⟨fun _ hX _ hY ↦ union_subset hX hY, fun _ hX _ _ ↦ inter_subset_left.trans hX⟩
    · rw [← Finset.mem_coe, Set.coe_toFinset]
      exact empty_subset _
    · intro X Y _ _
      simp only [Pi.neg_apply, ← neg_add, neg_le_neg_iff, F]
      exact_mod_cast (card_inter_add_card_union X Y).symm.le
  obtain ⟨J,size,hit⟩ := hb.2 order φ lab L F good
    (fun S hs pos ↦ change S hs (Nat.cast_pos.mp pos))
  apply le_trans _ size
  refine card_le_card fun A ha ↦ ?_
  simp only [Positive.Meets, Set.mem_toFinset] at hit
  obtain ⟨u,hu⟩ := hit {A} (singleton_subset_iff.mpr ha) (by simp [F])
  obtain ⟨eq,hu⟩ := mem_inter.mp hu
  exact (mem_singleton.mp eq) ▸ hu

private theorem twoVariableSystems_aux_few {b : ℕ} (hb : BlockingBound g ν b)
    (h : twoVariableSystems_aux_respects C R) (sep : separates C.k w)
    (order : Fintype.card G ≤ g) (lab : twoVariableSystems_aux_local ν ψ)
    (hx : holds C x) (opt : ∀ z, holds C z → ψ z = ψ x → w ⬝ᵥ z ≤ w ⬝ᵥ x)
    {y : Fin n → ℤ} (hy : holds C y) (top : ∀ z, holds C z → w ⬝ᵥ z ≤ w ⬝ᵥ y) :
    (twoVariableSystems_aux_diff R x y).card ≤ b := by
  let D := twoVariableSystems_aux_diff R x y
  have small := lab (twoVariableSystems_aux_mix R x y) (twoVariableSystems_aux_component R) (fun i S T he ↦ by
    unfold twoVariableSystems_aux_mix
    by_cases z : twoVariableSystems_aux_component R i ∈ S <;> simp [← eq_iff_iff.mp he,z])
  have change (S) (hs : S ⊆ D) (pos : 0 < S.card) :
      ψ (twoVariableSystems_aux_mix R x y S) ≠ ψ (twoVariableSystems_aux_mix R x y ∅) := by
    intro eq
    have empty : twoVariableSystems_aux_mix R x y ∅ = x := by ext; simp [twoVariableSystems_aux_mix]
    rw [empty] at eq
    have f := twoVariableSystems_aux_mixFeasible h hx hy S
    have l := opt _ f eq
    have u := top _ (twoVariableSystems_aux_mixFeasible h hy hx S)
    have sum : w ⬝ᵥ twoVariableSystems_aux_mix R x y S + w ⬝ᵥ twoVariableSystems_aux_mix R y x S = w ⬝ᵥ x + w ⬝ᵥ y := by
      rw [← dotProduct_add,← dotProduct_add]
      congr 1
      ext i
      simp only [Pi.add_apply,twoVariableSystems_aux_mix]
      split <;> simp [add_comm]
    have e := sep _ _ (twoVariableSystems_aux_small f) (twoVariableSystems_aux_small hx) (le_antisymm l (by linarith))
    obtain ⟨A,hA⟩ := card_pos.mp pos
    obtain ⟨i,hi,rfl⟩ := mem_image.mp (show A ∈ D from hs hA)
    exact (mem_filter.mp hi).2 (by simpa [twoVariableSystems_aux_mix,hA] using (congrFun e i).symm)
  exact twoVariableSystems_aux_count hb order _ small D change

private def twoVariableSystems_aux_expand (A : Fin n → Finset (Fin n))
    (xs : Fin n → List (Fin n → ℤ)) (ys : List (Fin n → ℤ)) :=
  ys ++ stableSetsWithPackingCertificate_aux_join fun i ↦
    stableSetsWithPackingCertificate_aux_join fun j : Fin (xs i).length ↦
      ys.map (fun y ↦ twoVariableSystems_aux_patch (A i) y ((xs i).get j))

private def twoVariableSystems_aux_extend (A : Fin n → Finset (Fin n)) (xs : Fin n → List (Fin n → ℤ))
    (ys : List (Fin n → ℤ)) : ℕ → List (Fin n → ℤ)
  | 0 => ys
  | b+1 => twoVariableSystems_aux_expand A xs (twoVariableSystems_aux_extend A xs ys b)

private theorem twoVariableSystems_aux_valid (h : twoVariableSystems_aux_respects C R) (lists : twoVariableSystems_aux_parts g ν C R w xs)
    {ys : List (Fin n → ℤ)} (init : ∀ y ∈ ys, holds C y) (b : ℕ) :
    ∀ z ∈ twoVariableSystems_aux_extend (twoVariableSystems_aux_component R) xs ys b, holds C z := by
  induction b with
  | zero => exact init
  | succ b ih =>
    intro z hz
    rcases List.mem_append.mp hz with a|a
    · exact ih z a
    obtain ⟨i,hi⟩ := (stableSetsWithPackingCertificate_aux_mem _ _).mp a
    obtain ⟨j,hj⟩ := (stableSetsWithPackingCertificate_aux_mem _ _).mp hi
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hj
    exact twoVariableSystems_aux_patchHolds h (ih y hy) ((lists i).1 _ ((xs i).get_mem j))

private theorem twoVariableSystems_aux_extendMem {ys : List (Fin n → ℤ)} {y : Fin n → ℤ}
    (init : y ∈ ys) (cover : ∀ i, twoVariableSystems_aux_sub (twoVariableSystems_aux_component R i) x ∈ xs i)
    (b : ℕ) (small : (twoVariableSystems_aux_diff R x y).card ≤ b) :
    x ∈ twoVariableSystems_aux_extend (twoVariableSystems_aux_component R) xs ys b := by
  have reach (S : Finset (Finset (Fin n))) (sub : S ⊆ twoVariableSystems_aux_diff R x y) (le : S.card ≤ b) :
      twoVariableSystems_aux_mix R y x S ∈ twoVariableSystems_aux_extend (twoVariableSystems_aux_component R) xs ys b := by
    clear small
    induction b generalizing S with
    | zero =>
      have eq := card_eq_zero.mp (Nat.eq_zero_of_le_zero le)
      rw [eq,show twoVariableSystems_aux_mix R y x ∅ = y by ext; simp [twoVariableSystems_aux_mix]]
      exact init
    | succ b ih =>
      by_cases short : S.card ≤ b
      · exact List.mem_append_left _ (ih S sub short)
      obtain ⟨A,ha⟩ := card_pos.mp (show 0 < S.card by omega)
      obtain ⟨i,_,rfl⟩ := mem_image.mp (sub ha)
      obtain ⟨j,eq⟩ := List.mem_iff_get.mp (cover i)
      have rem := ih (S.erase (twoVariableSystems_aux_component R i)) ((erase_subset ..).trans sub)
        (by rw [card_erase_of_mem ha]; omega)
      refine List.mem_append_right _ ((stableSetsWithPackingCertificate_aux_mem _ _).mpr ⟨i,
        (stableSetsWithPackingCertificate_aux_mem _ _).mpr ⟨j,List.mem_map.mpr ⟨_,rem,?_⟩⟩⟩)
      ext u
      rw [eq]
      by_cases mem : u ∈ twoVariableSystems_aux_component R i
      · simp [twoVariableSystems_aux_patch,twoVariableSystems_aux_sub,twoVariableSystems_aux_mix,mem,twoVariableSystems_aux_class mem,ha]
      have ne : twoVariableSystems_aux_component R u ≠ twoVariableSystems_aux_component R i :=
        fun e ↦ mem (by rw [← e]; exact twoVariableSystems_aux_self _ _)
      simp [twoVariableSystems_aux_patch,twoVariableSystems_aux_mix,mem,ne]
  have eq : twoVariableSystems_aux_mix R y x (twoVariableSystems_aux_diff R x y) = x := by
    ext i
    by_cases he : x i = y i
    · simp [twoVariableSystems_aux_mix,he]
    have mem : twoVariableSystems_aux_component R i ∈ twoVariableSystems_aux_diff R x y :=
      mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,he⟩)
    simp [twoVariableSystems_aux_mix,mem]
  exact eq ▸ reach _ (subset_refl _) small

end
open Stable.Box (holds tilt gridDigits) in
private theorem twoVariableSystems_aux_combined {b : ℕ} (hg : 1 ≤ g) (hb : BlockingBound g ν b)
    {C : Stable.Box.System (Fin n)} {w : Fin n → ℤ} {xs : Fin n → List (Fin n → ℤ)}
    {a : Fin n → Stable.Box.Result n}
    (h : twoVariableSystems_aux_respects C R) (lists : twoVariableSystems_aux_parts g ν C R (tilt C.k w) xs)
    (top : ∀ i, Stable.Box.first (tilt C.k w) (twoVariableSystems_aux_entries (xs i)) (a i)) :
    twoVariableSystems_aux_covers g ν C w (twoVariableSystems_aux_extend (twoVariableSystems_aux_component R) xs (twoVariableSystems_aux_start a) b) := by
  obtain ⟨sep,lt⟩ := gridDigits C.k w
  obtain ⟨f,init⟩ := twoVariableSystems_aux_initial hg h sep lists top
  refine ⟨twoVariableSystems_aux_valid h lists f _,?_⟩
  intro G _ _ order ψ lab r attain
  obtain ⟨x,hx,rx,best⟩ := twoVariableSystems_aux_bestExists C (tilt C.k w) (fun z ↦ ψ z = r) attain
  have win : ∀ z, holds C z → ψ z = ψ x → tilt C.k w ⬝ᵥ z ≤ tilt C.k w ⬝ᵥ x :=
    fun z hz e ↦ best z hz (e.trans rx)
  obtain ⟨y,hy,fy,by'⟩ := init x hx
  have small := twoVariableSystems_aux_few (ψ := ψ) hb h sep order lab hx win fy by'
  have cover := twoVariableSystems_aux_project (ψ := ψ) h sep lists order lab hx win
  refine ⟨x,twoVariableSystems_aux_extendMem hy cover b small,rx,?_⟩
  intro z hz rz
  exact le_of_not_gt fun gt ↦ (best z hz rz).not_gt (lt _ _ (twoVariableSystems_aux_small hx) (twoVariableSystems_aux_small hz) gt)

section

open Stable.Box Stable.WalkLP

variable {Ω : Type} {D : Env Ω} {N M : Ω → ℕ} {T : ∀ i, Readings (N i) (M i)}
  {C : ∀ i, Stable.Box.System (Fin (N i))}
  {A : ∀ i, Finset (Fin (N i))}

private theorem twoVariableSystems_aux_componentCode (hn : SP D (fun i ↦ .idx (N i)))
    (mat : SP D (fun i ↦ .integerMatrix (T i).A)) :
    SP D (fun i ↦ .vec (N i) fun j ↦ .mask (twoVariableSystems_aux_component (T i) j)) := by
  have edges : SP D (fun i ↦ (Stable.Numbering.fin (N i)).edges (twoVariableSystems_aux_edges (T i))) := by
    refine hn.vec fun E l a ↦ (hn.pull l).vec fun F r b ↦ ?_
    have test := (mat.len.pull (r.trans l)).any (R := fun i t ↦
      (T i.1.1).A t i.1.2 ≠ 0 ∧ (T i.1.1).A t i.2 ≠ 0) ?_
    · exact (((a.pull r).eqFin b).neg.conj test).congr fun i ↦ by
        apply congrArg Value.bit
        apply decide_eq_decide.mpr
        simp [twoVariableSystems_aux_edges,Stable.Numbering.fin]
        rfl
    intro H p t
    have row := (mat.pull (p.trans (r.trans l))).get (i := fun i ↦ i.2) t
    exact ((((row.entry (a.pull (p.trans r))).eqQ (Run.zeroQ H)).neg).conj
      ((row.entry (b.pull p)).eqQ (Run.zeroQ H)).neg).iff fun _ ↦ by simp
  refine hn.vec fun E l a ↦ (hn.pull l).mask fun F r b ↦ ?_
  exact (Stable.Numbering.canReachCode (L := fun i ↦ Stable.Numbering.fin (N i.1.1))
    (D := fun i ↦ twoVariableSystems_aux_edges (T i.1.1)) (s := fun i ↦ i.1.2) (t := fun i ↦ i.2)
    (edges.pull (r.trans l)) (a.pull r) b).iff fun _ ↦ twoVariableSystems_aux_reach.symm

private theorem twoVariableSystems_aux_nodeMem {j : ∀ i, Fin (states (N i)).n}
    (mask : SP D (fun i ↦ .mask (A i))) (a : SP D (fun i ↦ .idx (j i).val)) :
    SP D (fun i ↦ .bit (decide (((states (N i)).e (j i)).1 ∈ A i))) :=
  mask.mem (i := fun i ↦ ((states (N i)).e (j i)).1)
    (nodeParts mask.len (atKey (fun i ↦ states (N i)) (j := j) a)).1

private theorem twoVariableSystems_aux_partCode (arg : SP D (fun i ↦ data (C i)))
    (mask : SP D (fun i ↦ .mask (A i))) :
    SP D (fun i ↦ data (twoVariableSystems_aux_part (C i) (A i))) := by
  have count := statesCount mask.len
  refine arg.fst.both (Run.both (count.vec ?_) (count.vec ?_))
  · intro E l a
    have test := twoVariableSystems_aux_nodeMem (j := fun i ↦ i.2) (mask.pull l) a
    refine (test.ite ((arg.snd.fst.pull l).get (i := fun i ↦ i.2) a) (Run.zeroQ E)).congr ?_
    intro i
    by_cases h : (((Stable.Numbering.fin (N i.1)).node.e i.2).1 ∈ A i.1) <;>
      simp [twoVariableSystems_aux_part,h] <;> intro bad <;> contradiction
  intro E l a
  have test := twoVariableSystems_aux_nodeMem (j := fun i ↦ i.2) (mask.pull l) a
  have row := (arg.snd.snd.pull l).get (i := fun i ↦ i.2) a
  refine (count.pull l).vec fun F r b ↦ ?_
  have both := (test.pull r).conj (twoVariableSystems_aux_nodeMem (j := fun i ↦ i.2) (mask.pull (r.trans l)) b)
  have k := arg.fst.castQ.pull (r.trans l)
  refine (both.ite ((row.pull r).get (i := fun i ↦ i.2) b) (k.addQ k)).congr ?_
  intro i
  let L := (Stable.Numbering.fin (N i.1.1)).node
  change _ = Value.rat ((twoVariableSystems_aux_part (C i.1.1) (A i.1.1)).bound (L.e i.1.2) (L.e i.2))
  by_cases h : (L.e i.1.2).1 ∈ A i.1.1 ∧ (L.e i.2).1 ∈ A i.1.1
  · simp only [twoVariableSystems_aux_part,ite_eq_left h]
    split
    · rfl
    contradiction
  simp only [twoVariableSystems_aux_part,ite_eq_right h,two_mul]
  split
  · contradiction
  simp

private theorem twoVariableSystems_aux_startCode {a : ∀ i, Fin (N i) → Stable.Box.Result (N i)}
    (tab : SP D (fun i ↦ results (a i))) :
    SP D (fun i ↦ .list .integerVector (twoVariableSystems_aux_start (a i))) := by
  have test := tab.len.all (R := fun i j ↦ (a i j).ok)
    fun E l j ↦ ((tab.pull l).get (i := fun i ↦ i.2) j).fst
  have point : SP D (fun i ↦ .integerVector (twoVariableSystems_aux_head (a i))) :=
    tab.len.vec fun _ l j ↦ ((tab.pull l).get (i := fun i ↦ i.2) j).snd.get (i := fun i ↦ i.2) j
  refine (test.ite (point.singleton (e := fun _ ↦ Value.integerVector) (a := fun i ↦ twoVariableSystems_aux_head (a i)))
    (Run.nil D (fun i ↦ @Value.integerVector (N i)))).congr fun i ↦ ?_
  by_cases h : ∀ j, (a i j).ok <;> simp [twoVariableSystems_aux_start,h]

private theorem twoVariableSystems_aux_extendCode {U : ∀ i, Fin (N i) → Finset (Fin (N i))}
    {xs : ∀ i, Fin (N i) → List (Fin (N i) → ℤ)} {ys : ∀ i, List (Fin (N i) → ℤ)}
    (sets : SP D (fun i ↦ .vec (N i) fun j ↦ .mask (U i j)))
    (lists : SP D (fun i ↦ .vec (N i) fun j ↦ .list .integerVector (xs i j)))
    (init : SP D (fun i ↦ .list .integerVector (ys i))) (b : ℕ) :
    SP D (fun i ↦ .list .integerVector (twoVariableSystems_aux_extend (U i) (xs i) (ys i) b)) := by
  induction b with
  | zero => exact init
  | succ b ih =>
    simp only [twoVariableSystems_aux_extend,twoVariableSystems_aux_expand]
    refine ih.append (stableSetsWithPackingCertificate_aux_joinCode sets.len fun E l j ↦ ?_)
    have part := (sets.pull l).get (i := fun i ↦ i.2) j
    have list := (lists.pull l).get (i := fun i ↦ i.2) j
    refine stableSetsWithPackingCertificate_aux_joinCode list.len fun F r k ↦ ?_
    have x := (list.pull r).listGet (i := fun i ↦ i.2) k
    refine (ih.pull (r.trans l)).listMap (d := fun _ ↦ Value.integerVector)
      (f := fun i y ↦ twoVariableSystems_aux_patch (U i.1.1 i.1.2) y ((xs i.1.1 i.1.2).get i.2)) fun H p y ↦ ?_
    refine y.len.vec fun G d u ↦ ?_
    have test := (part.pull (d.trans (p.trans r))).mem (i := fun i ↦ i.2) u
    refine (test.ite ((x.pull (d.trans p)).entry u) ((y.pull d).entry u)).congr fun i ↦ ?_
    by_cases h : i.2 ∈ U i.1.1.1.1 i.1.1.1.2 <;> simp [twoVariableSystems_aux_patch,h]

end

section

open Stable.Box

variable {Ω : Type} {src : Ω → Value} {N M : Ω → ℕ} {T : ∀ i, Readings (N i) (M i)}
  {C : ∀ i, Stable.Box.System (Fin (N i))} {w : ∀ i, Fin (N i) → ℤ}

set_option maxHeartbeats 1200000 in
private theorem twoVariableSystems_aux_componentsCode {b : ℕ} (hg : 1 ≤ g) (hν : 1 ≤ ν)
    (hb : BlockingBound g ν b) (seed : BinRun src (fun _ ↦ Seed.seed true))
    (arg : BinRun src (fun i ↦ data (C i))) (p : BinRun src (fun i ↦ .integerVector (w i)))
    (sets : BinRun src (fun i ↦ .vec (N i) fun j ↦ .mask (twoVariableSystems_aux_component (T i) j)))
    (resp : ∀ i, twoVariableSystems_aux_respects (C i) (T i))
    (pack : ∀ i, ComponentPacking (linkGraph (T i).A Fin.elim0) q) :
    ∃ xs : ∀ i, List (Fin (N i) → ℤ), (∀ i, twoVariableSystems_aux_covers g ν (C i) (w i) (xs i)) ∧
      BinRun src (fun i ↦ .list .integerVector (xs i)) := by
  have price := Binary.map seed (arg.pair p) fun _ h ↦
    tiltCode (k := fun i ↦ (C i).k) (w := w) h.fst.fst h.snd
  have dim : BinRun src (fun i ↦ .idx (N i)) := Binary.map seed p fun _ h ↦ h.len
  let key := Binary.arg (fun i : Steps N ↦ src i.1) (fun i ↦ .idx i.2.val)
  have unit := key.fst.seq (seed.pull Sigma.fst)
  have base := key.fst.seq (arg.pull Sigma.fst)
  have cost := key.fst.seq (price.pull Sigma.fst)
  have masks := key.fst.seq (sets.pull Sigma.fst)
  let U := fun i : Steps N ↦ twoVariableSystems_aux_component (T i.1) i.2
  let P := fun i : Steps N ↦ twoVariableSystems_aux_part (C i.1) (U i)
  have part := Binary.map unit (base.pair (masks.pair key.snd))
    (z := fun i ↦ data (P i)) fun _ h ↦ twoVariableSystems_aux_partCode (C := fun i : Steps N ↦ C i.1) (A := U) h.fst
      (h.snd.fst.get (i := fun i ↦ i.2) h.snd.snd)
  obtain ⟨xs,ok,code⟩ := twoVariableSystems_aux_boxCode (C := P) (w := fun i ↦ tilt (C i.1).k (w i.1))
    hg hν hb unit part cost (fun i ↦ twoVariableSystems_aux_partPack (resp i.1) (pack i.1) i.2)
  have table := Binary.map unit code (z := fun i ↦ results (twoVariableSystems_aux_entries (xs i))) fun E h ↦
    h.len.vec fun F l j ↦ ((Run.yes F).congr fun _ ↦ by simp [twoVariableSystems_aux_entries]; exact @decide_eq_true True (Classical.propDecidable _) trivial).both
      ((h.pull l).listGet (i := fun i ↦ i.2) j)
  obtain ⟨a,top,out⟩ := firstCode (v := fun i ↦ twoVariableSystems_aux_entries (xs i))
    (w := fun i ↦ tilt (C i.1).k (w i.1)) unit cost table
  let X := fun i (j : Fin (N i)) ↦ xs ⟨i,j⟩
  let A := fun i (j : Fin (N i)) ↦ a ⟨i,j⟩
  refine ⟨fun i ↦ twoVariableSystems_aux_extend (twoVariableSystems_aux_component (T i)) (X i) (twoVariableSystems_aux_start (A i)) b,fun i ↦
    twoVariableSystems_aux_combined hg hb (resp i) (fun j ↦ ok ⟨i,j⟩) (fun j ↦ top ⟨i,j⟩),?_⟩
  exact Binary.map seed (sets.pair ((Binary.tab dim code).pair (Binary.tab dim out))) fun _ h ↦
    twoVariableSystems_aux_extendCode (U := fun i ↦ twoVariableSystems_aux_component (T i)) (xs := X)
      h.fst h.snd.fst (twoVariableSystems_aux_startCode (a := A) h.snd.snd) b

end

section

open Stable.WalkLP (states statesCount atKey nodeParts)
open Stable.Clause (Literal)
open Gain.Reading.BoundsCode
open private flag from GroupOptimization.DeltaModularIP.Shared.Gain.Subdivide
open private leastCode from GroupOptimization.DeltaModularIP.Shared.Gain.Subdivide
open private Reading.sumCode from GroupOptimization.DeltaModularIP.Shared.Gain.Subdivide

variable {Ω : Type} {D : Env Ω} {N M K : Ω → ℕ} {T : ∀ i, Readings (N i) (M i)}
    {z : ∀ i, Fin (N i) → ℤ}

private theorem twoVariableSystems_aux_feeCode {e : ∀ i, Literal (Fin (M i))}
    (arg : SP D (fun i ↦ (T i).input)) (offset : SP D (fun i ↦ .integerVector (z i)))
    (twice : SP D (fun i ↦ .rat (2 * (K i : ℤ) : ℤ)))
    (key : SP D (fun i ↦ (states (M i)).key (e i))) :
    SP D (fun i ↦ .rat (twoVariableSystems_aux_fee (T i) (z i) (K i) (e i))) := by
  obtain ⟨j,b⟩ := nodeParts arg.fst.len key
  have val := (arg.fst.get (i := fun i ↦ (e i).1) j).dot offset
  have low := arg.snd.snd.get (i := fun i ↦ (e i).1) j
  have hi := (arg.snd.fst.entry j).subQ val
  have active : SP D (fun i ↦ .bit (decide ((T i).lower (e i).1).isSome)) :=
    low.fst.congr fun i ↦ by simp
  have lo := active.ite (val.subQ low.snd) twice
  have rhs : SP D (fun i ↦ .rat (twoVariableSystems_aux_rhs (T i) (z i) (K i) (e i))) := by
    refine ((flag b).ite hi lo).congr fun i ↦ ?_
    cases h : (e i).2 <;> cases hl : (T i).lower (e i).1 <;>
      simp [twoVariableSystems_aux_rhs,h,hl,mulVec,dotProduct]
  exact ((twice.negQ.subQ (Run.oneQ D)).maxQ rhs).congr fun i ↦ by simp [twoVariableSystems_aux_fee]

private def twoVariableSystems_aux_candidate (R : Readings n m) (z : Fin n → ℤ) (k : ℕ)
    (d : ℤ) (v : Fin n → ℤ) : Unit ⊕ Literal (Fin m) → ℤ
  | .inl _ => d
  | .inr e => if Gain.Reading.row R.A e = v then twoVariableSystems_aux_fee R z k e else d

private theorem twoVariableSystems_aux_minCode {d : Ω → ℤ} {v : ∀ i, Fin (N i) → ℤ}
    (arg : SP D (fun i ↦ (T i).input)) (offset : SP D (fun i ↦ .integerVector (z i)))
    (twice : SP D (fun i ↦ .rat (2 * (K i : ℤ) : ℤ))) (cap : SP D (fun i ↦ .rat (d i)))
    (target : SP D (fun i ↦ .integerVector (v i))) :
    SP D (fun i ↦ .rat (twoVariableSystems_aux_min (T i) (z i) (K i) (d i) (v i))) := by
  let U : Stable.Numbering Unit := ⟨1,finOneEquiv⟩
  let L := fun i ↦ states (M i)
  let f := fun i ↦ twoVariableSystems_aux_candidate (T i) (z i) (K i) (d i) (v i)
  refine leastCode (fun i ↦ U.sum (L i)) f _ ?_ ?_ ?_
  · intro i a
    have deflt : twoVariableSystems_aux_min (T i) (z i) (K i) (d i) (v i) ≤ d i :=
      min'_le _ _ (mem_insert_self ..)
    cases a with
    | inl => exact deflt
    | inr e =>
      simp only [f,twoVariableSystems_aux_candidate]
      split
      · next eq => exact twoVariableSystems_aux_minLe _ eq
      exact deflt
  · intro i
    rcases twoVariableSystems_aux_cases (T i) (z i) (K i) (d i) (v i) with eq|⟨e,h,eq⟩
    · exact ⟨.inl (),eq.symm⟩
    exact ⟨.inr e,by simp only [f,twoVariableSystems_aux_candidate,ite_eq_left h,eq]⟩
  refine Stable.NumberLP.sumTable (fun _ ↦ U) L (fun i a ↦ .rat (f i a)) ?_ ?_
  · exact (Run.one D).vec fun _ l _ ↦ cap.pull l
  refine (statesCount arg.fst.len).vec fun E l j ↦ ?_
  have p := atKey (E := E) (fun i ↦ L i.1) j
  have same := matchesCode (offset.len.pull l) (arg.fst.pull l) p (target.pull l)
  have value := twoVariableSystems_aux_feeCode (D := E) (T := fun i ↦ T i.1) (arg.pull l) (offset.pull l) (twice.pull l) p
  refine (same.ite value (cap.pull l)).congr fun i ↦ ?_
  simp only [f,twoVariableSystems_aux_candidate]
  split <;> rfl

def twoVariableSystems_aux_payload (C : Stable.Box.System (Fin n)) :=
  Value.pair ((states n).weights C.upper) ((states n).loads C.bound)

set_option maxHeartbeats 800000 in
theorem twoVariableSystems_aux_payloadCode (arg : SP D (fun i ↦ (T i).input))
    (offset : SP D (fun i ↦ .integerVector (z i))) (cap : SP D (fun i ↦ .rat (K i : ℤ))) :
    SP D (fun i ↦ twoVariableSystems_aux_payload (twoVariableSystems_aux_system (T i) (z i) (K i))) := by
  have twice : SP D (fun i ↦ .rat (2 * (K i : ℤ) : ℤ)) :=
    (cap.addQ cap).congr fun _ ↦ by simp [two_mul]
  have len := statesCount offset.len
  have upper : SP D (fun i ↦ (states (N i)).weights (twoVariableSystems_aux_system (T i) (z i) (K i)).upper) := by
    refine len.vec fun E l j ↦ ?_
    have key := atKey (E := E) (fun i ↦ states (N i.1)) j
    exact twoVariableSystems_aux_minCode (D := E) (T := fun i ↦ T i.1) (arg.pull l) (offset.pull l) (twice.pull l)
      (cap.pull l) (unitCode (offset.len.pull l) key)
  have pairs : SP D (fun i ↦ (states (N i)).loads (twoVariableSystems_aux_system (T i) (z i) (K i)).bound) := by
    refine len.vec fun E l j ↦ (len.pull l).vec fun F r k ↦ ?_
    have left := unitCode (offset.len.pull l) (atKey (E := E) (fun i ↦ states (N i.1)) j)
    have right := unitCode (offset.len.pull (r.trans l))
      (atKey (E := F) (fun i ↦ states (N i.1.1)) k)
    have pull := r.trans l
    exact twoVariableSystems_aux_minCode (D := F) (T := fun i ↦ T i.1.1) (arg.pull pull) (offset.pull pull) (twice.pull pull)
      (twice.pull pull) (Reading.sumCode (left.pull r) right)
  exact upper.both pairs

private theorem twoVariableSystems_aux_systemCode (arg : SP D (fun i ↦ (T i).input))
    (offset : SP D (fun i ↦ .integerVector (z i))) (radius : SP D (fun i ↦ .idx (K i))) :
    SP D (fun i ↦ Stable.Box.data (twoVariableSystems_aux_system (T i) (z i) (K i))) :=
  radius.both (twoVariableSystems_aux_payloadCode (T := T) (K := K) arg offset (radius.castQ.congr fun _ ↦ by simp))

end

section

open TrimodularIP.PriceReduction RationalTape
open OAI.Optimization.LinearProgramming.Lattice
open Stable.Box (holds)

def twoVariableSystems_aux_price (w : Fin n → ℤ) (k : ℕ) :=
  if n = 0 then w else rounded w (n * (2*k) + 1)

private theorem twoVariableSystems_aux_priceSpec (w : Fin n → ℤ) (k : ℕ) :
    (∀ j, ((twoVariableSystems_aux_price w k) j).natAbs.size ≤ radixWidth n (n * (2*k) + 1) * n) ∧
      TrimodularIP.Short.Preserves w (twoVariableSystems_aux_price w k) (n * (2*k) + 1) := by
  cases n with
  | zero => exact ⟨fun j ↦ Fin.elim0 j, fun _ _ ↦ Iff.rfl⟩
  | succ n =>
    rw [twoVariableSystems_aux_price,ite_eq_right (Nat.succ_ne_zero _)]
    have h := rounded_spec w (Nat.succ_pos n) (Nat.succ_pos ((n+1)*(2*k)))
    exact ⟨fun j ↦ Nat.size_le.mpr (h.1 j),h.2⟩

theorem twoVariableSystems_aux_compare (w : Fin n → ℤ) (k : ℕ) (x y : Fin n → ℤ)
    (hx : ∀ i, |x i| ≤ (k : ℤ)) (hy : ∀ i, |y i| ≤ (k : ℤ)) :
    twoVariableSystems_aux_price w k ⬝ᵥ x ≤ twoVariableSystems_aux_price w k ⬝ᵥ y ↔ w ⬝ᵥ x ≤ w ⬝ᵥ y := by
  have d : (∑ j, |(y - x) j|) < ((n * (2*k) + 1 : ℕ) : ℤ) := by
    calc
      _ ≤ ∑ _ : Fin n, 2 * (k : ℤ) := by
        refine sum_le_sum fun j _ ↦ ?_
        have := abs_le.mp (hx j)
        have := abs_le.mp (hy j)
        rw [Pi.sub_apply,abs_le]
        omega
      _ < _ := by simp
  have h := (twoVariableSystems_aux_priceSpec w k).2 _ d
  rwa [dotProduct_sub,dotProduct_sub,sub_nonneg,sub_nonneg] at h

private theorem twoVariableSystems_aux_minWidth (R : Readings n m) (z : Fin n → ℤ) (k : ℕ) (v)
    (d : ℤ) (lo : 0 ≤ d) (hi : d ≤ 2 * (k : ℤ)) :
    ratSize (twoVariableSystems_aux_min R z k d v : ℚ) ≤ 2*k+4 := by
  have upper : twoVariableSystems_aux_min R z k d v ≤ d := min'_le _ _ (mem_insert_self ..)
  have lower : -(2 * (k : ℤ)) - 1 ≤ twoVariableSystems_aux_min R z k d v := by
    rcases twoVariableSystems_aux_cases R z k d v with eq|⟨e,_,eq⟩
    · omega
    rw [eq]
    exact le_max_left _ _
  have t := Nat.size_le_self (twoVariableSystems_aux_min R z k d v).natAbs
  simp only [ratSize,Rat.num_intCast,Rat.den_intCast,show Nat.size 1 = 1 by decide]
  omega

private def twoVariableSystems_aux_ready (R : Readings n m) (z w : Fin n → ℤ) (k : ℕ) :=
  Value.pair (Seed.seed true) (.pair (Stable.Box.data (twoVariableSystems_aux_system R z k))
    (.pair (.vec n fun j ↦ .mask (twoVariableSystems_aux_component R j)) (.integerVector (twoVariableSystems_aux_price w k))))

private theorem twoVariableSystems_aux_width (R : Readings n m) (z w : Fin n → ℤ) (k : ℕ) :
    (twoVariableSystems_aux_ready R z w k).width ≤ 2*k+4 + (radixWidth n (n * (2*k) + 1) * n + 3) := by
  have hw : (Value.integerVector (twoVariableSystems_aux_price w k)).width ≤ radixWidth n (n * (2*k) + 1) * n + 3 := by
    refine Value.rats_width fun j ↦ ?_
    have := (twoVariableSystems_aux_priceSpec w k).1 j
    simp only [ratSize,Rat.num_intCast,Rat.den_intCast,show Nat.size 1 = 1 by decide]
    omega
  simp only [twoVariableSystems_aux_ready,Stable.Box.data,Value.width,zero_max]
  refine max_le ?_ (max_le (max_le ?_ ?_) (max_le ?_ (hw.trans (Nat.le_add_left ..))))
  · change ratSize 1 ≤ _
    rw [show ratSize 1 = 3 by decide]
    omega
  · refine Value.rats_width fun j ↦ ?_
    exact (twoVariableSystems_aux_minWidth R z k _ k (Int.natCast_nonneg _) (by omega)).trans (Nat.le_add_right ..)
  · refine Finset.sup_le fun j _ ↦ Value.rats_width fun a ↦ ?_
    exact (twoVariableSystems_aux_minWidth R z k _ (2*k) (by positivity) le_rfl).trans (Nat.le_add_right ..)
  exact Finset.sup_le fun _ _ ↦ by rw [Value.mask_width]; omega

variable {Ω : Type} {D : Env Ω} {N M K : Ω → ℕ} {T : ∀ i, Readings (N i) (M i)}
    {z w : ∀ i, Fin (N i) → ℤ}

private theorem twoVariableSystems_aux_priceCode (seed : Act D (fun _ ↦ Seed.seed true))
    (weight : Act D (fun i ↦ .integerVector (w i))) (radius : Act D (fun i ↦ .idx (K i))) :
    Act D (fun i ↦ .integerVector (twoVariableSystems_aux_price (w i) (K i))) := by
  refine weight.len.byZero ?_ ?_
  · exact actCongr (actOn weight (fun i ↦ N i = 0)) fun i ↦ by simp only [twoVariableSystems_aux_price,i.property,ite_true]
  refine mapAct (actOn seed (fun i ↦ N i ≠ 0))
    (actOn (weight.pair radius) (fun i ↦ N i ≠ 0)) fun E h ↦ ?_
  have cutoff := (h.fst.len.mul ((Run.const E 2).mul h.snd)).add (Run.one E)
  exact (roundCode h.fst cutoff (fun i ↦ Nat.pos_of_ne_zero i.property)
    (fun _ ↦ Nat.succ_pos _)).congr fun i ↦ by simp only [twoVariableSystems_aux_price,ite_eq_right i.property]

theorem twoVariableSystems_aux_clippedCode {b : ℕ} (hg : 1 ≤ g) (hν : 1 ≤ ν)
    (hb : BlockingBound g ν b) (seed : Act D (fun _ ↦ Seed.seed true))
    (arg : Act D (fun i ↦ (T i).input)) (weight : Act D (fun i ↦ .integerVector (w i)))
    (offset : Act D (fun i ↦ .integerVector (z i))) (radius : Act D (fun i ↦ .idx (K i)))
    (pack : ∀ i, ComponentPacking (linkGraph (T i).A Fin.elim0) q) :
    ∃ xs : ∀ i, List (Fin (N i) → ℤ),
      (∀ i, twoVariableSystems_aux_covers g ν (twoVariableSystems_aux_system (T i) (z i) (K i)) (twoVariableSystems_aux_price (w i) (K i)) (xs i)) ∧
      Act D (fun i ↦ .list .integerVector (xs i)) := by
  let input := fun i ↦ twoVariableSystems_aux_ready (T i) (z i) (w i) (K i)
  have data := mapAct seed (arg.pair (offset.pair radius)) fun _ h ↦
    twoVariableSystems_aux_systemCode (T := T) h.fst h.snd.fst h.snd.snd
  have parts := mapAct seed (weight.len.pair arg.fst) fun _ h ↦ twoVariableSystems_aux_componentCode (T := T) h.fst h.snd
  have ready : Act D input := seed.pair (data.pair (parts.pair (twoVariableSystems_aux_priceCode seed weight radius)))
  have hn := indexBound weight.len
  have hk := indexBound radius
  have twice := (Small.const 2).mul hk
  have hw := radixTime hn ((hn.mul twice).add (.const 1))
  have size : Time D.N (fun i ↦ TrimodularIP.Margin.size (input i)) :=
    (wordBound ready).add (((twice.add (.const 4)).add (hw.add (.const 3))).mono fun i ↦
      twoVariableSystems_aux_width (T i) (z i) (w i) (K i))
  have key : BinRun input input := Binary.arg _ _
  obtain ⟨xs,ok,code⟩ := twoVariableSystems_aux_componentsCode (T := T) (C := fun i ↦ twoVariableSystems_aux_system (T i) (z i) (K i))
    (w := fun i ↦ twoVariableSystems_aux_price (w i) (K i)) hg hν hb key.fst key.snd.fst key.snd.snd.snd
    key.snd.snd.fst (fun i ↦ twoVariableSystems_aux_respectsSystem (T i) (z i) (K i)) pack
  exact ⟨xs,ok,stableSetsWithPackingCertificate_aux_rescale ready size code⟩

end

section

open IP

variable {A : Matrix (Fin m) (Fin n) ℤ} {b : Fin m → ℤ}
  {S : Set (Fin n → ℝ)} {v : Fin n → ℚ}

private theorem twoVariableSystems_aux_cast (A : Matrix (Fin m) (Fin n) ℤ) (v : Fin n → ℚ) (i : Fin m) :
    (realMat A *ᵥ ratVec ℝ v) i = ((overQ A *ᵥ v) i : ℝ) := by
  simp [mulVec,dotProduct,ratVec,realMat,overQ]

private theorem twoVariableSystems_aux_primal (spec : ∀ x, x ∈ S ↔ realMat A *ᵥ x ≤ intVec ℝ b)
    (h : overQ A *ᵥ v ≤ intVec ℚ b) : ratVec ℝ v ∈ S := by
  refine (spec _).mpr fun i ↦ ?_
  rw [twoVariableSystems_aux_cast]
  simpa [intVec] using (Rat.cast_le (K := ℝ)).mpr (h i)

private theorem twoVariableSystems_aux_noRay (spec : ∀ x, x ∈ S ↔ realMat A *ᵥ x ≤ intVec ℝ b)
    (bounded : Bornology.IsBounded S) (ne : S.Nonempty) (d : Fin n → ℚ)
    (h : overQ A *ᵥ d ≤ 0) : d = 0 := by
  obtain ⟨x,hx⟩ := ne
  obtain ⟨C,hC⟩ := isBounded_iff_forall_norm_le.mp bounded
  have hl (t : ℝ) (ht : 0 ≤ t) : ‖t • ratVec ℝ d‖ ≤ C + ‖x‖ := by
    have f : x + t • ratVec ℝ d ∈ S := by
      rw [spec,mulVec_add,mulVec_smul]
      refine le_trans (add_le_of_nonpos_right ?_) ((spec x).mp hx)
      intro i
      rw [Pi.smul_apply,smul_eq_mul,twoVariableSystems_aux_cast]
      exact mul_nonpos_of_nonneg_of_nonpos ht (Rat.cast_nonpos.mpr (h i))
    simpa only [add_sub_cancel_left] using (norm_sub_le (x + t • ratVec ℝ d) x).trans
      (add_le_add_left (hC _ f) _)
  by_contra hn
  have nz : ratVec ℝ d ≠ 0 := by
    intro eq
    exact hn (funext fun i ↦ by simpa [ratVec] using congrFun eq i)
  have pos := norm_pos_iff.mpr nz
  have hc := (norm_nonneg _).trans (hC _ hx)
  have ht : 0 ≤ (C + ‖x‖ + 1) / ‖ratVec ℝ d‖ := by positivity
  have bad := hl _ ht
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht,div_mul_cancel₀ _ pos.ne'] at bad
  linarith

private theorem twoVariableSystems_aux_rank (spec : ∀ x, x ∈ S ↔ realMat A *ᵥ x ≤ intVec ℝ b)
    (bounded : Bornology.IsBounded S) (ne : S.Nonempty) : (overQ A).rank = n := by
  have inj : Function.Injective (overQ A).mulVecLin := by
    intro u v eq
    change overQ A *ᵥ u = overQ A *ᵥ v at eq
    exact sub_eq_zero.mp (twoVariableSystems_aux_noRay spec bounded ne (u-v) (by rw [mulVec_sub,eq,sub_self]))
  rw [Matrix.rank,LinearMap.finrank_range_of_inj inj,Module.finrank_pi,Fintype.card_fin]

/-- Separate a nonzero displacement by a rational functional, so the
tight-row condition from the rational LP applies also over the reals. -/
private theorem twoVariableSystems_aux_vertex (spec : ∀ x, x ∈ S ↔ realMat A *ᵥ x ≤ intVec ℝ b)
    (vert : Vertex A (intVec ℚ b) v) : ratVec ℝ v ∈ S.extremePoints ℝ := by
  refine ⟨twoVariableSystems_aux_primal spec vert.1,?_⟩
  rintro x hx y hy ⟨a,d,ha,hd,had,mix⟩
  have tight (i) (hi : (overQ A *ᵥ v) i = intVec ℚ b i) :
      (realMat A *ᵥ (x - ratVec ℝ v)) i = 0 := by
    have rhs : (realMat A *ᵥ ratVec ℝ v) i = intVec ℝ b i := by
      rw [twoVariableSystems_aux_cast,hi]; simp [intVec]
    have eq := congrArg (fun z ↦ (realMat A *ᵥ z) i) mix
    simp only [mulVec_add,mulVec_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,rhs] at eq
    rw [mulVec_sub,Pi.sub_apply,rhs,sub_eq_zero]
    refine le_antisymm ((spec _).mp hx i) ?_
    by_contra! lt
    nlinarith [mul_lt_mul_of_pos_left lt ha,mul_le_mul_of_nonneg_left ((spec _).mp hy i) hd.le,
      congrArg (fun t ↦ t * intVec ℝ b i) had]
  ext j
  by_contra ne
  have nz : (x - ratVec ℝ v) j ≠ 0 := sub_ne_zero.mpr ne
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_ne_zero ℚ nz
  apply hf
  have zero := vert.2 (fun i ↦ f ((x - ratVec ℝ v) i)) (fun i hi ↦ by
    have eq := congrArg f (tight i hi)
    simp only [mulVec,dotProduct,realMat,Matrix.map_apply,Int.coe_castRingHom,
      ← zsmul_eq_mul,map_sum,map_zsmul,map_zero] at eq
    simpa only [mulVec,dotProduct,overQ,Matrix.map_apply,Int.coe_castRingHom,zsmul_eq_mul] using eq)
  exact congrFun zero j

private theorem twoVariableSystems_aux_dual {y : Fin m → ℚ} (nn : 0 ≤ y)
    (du : (overQ A)ᵀ *ᵥ y = intVec ℚ c) {x : Fin n → ℝ}
    (hx : realMat A *ᵥ x ≤ intVec ℝ b) :
    intVec ℝ c ⬝ᵥ x ≤ ((intVec ℚ b ⬝ᵥ y : ℚ) : ℝ) := by
  have eq : (realMat A)ᵀ *ᵥ ratVec ℝ y = intVec ℝ c := by
    ext j
    have t := twoVariableSystems_aux_cast Aᵀ y j
    change ((realMat A)ᵀ *ᵥ ratVec ℝ y) j = (((overQ A)ᵀ *ᵥ y) j : ℝ) at t
    rw [du] at t
    simpa [intVec] using t
  rw [← eq,dotProduct_comm,dotProduct_transpose_mulVec,dotProduct_comm (intVec ℚ b)]
  simp only [dotProduct,Rat.cast_sum,Rat.cast_mul]
  refine sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (Rat.cast_nonneg.mpr (nn i))
  simpa [intVec] using hx i

def twoVariableSystems_aux_center (S : Set (Fin n → ℝ)) (c : Fin n → ℤ) (x : Fractions n) :=
  S.Nonempty → ratVec ℝ x.val ∈ S.extremePoints ℝ ∧
    IsMaxOn (fun z ↦ intVec ℝ c ⬝ᵥ z) S (ratVec ℝ x.val)

private theorem twoVariableSystems_aux_reply {out : Value}
    (spec : ∀ x, x ∈ S ↔ realMat A *ᵥ x ≤ intVec ℝ b)
    (bounded : Bornology.IsBounded S) (ans : LPReply A (intVec ℚ b) (intVec ℚ c) out) :
    ∃ (x : Fractions n) (ok : Bool) (a : Value), twoVariableSystems_aux_center S c x ∧
      out = .pair (.pair (.bit ok) (.bit ok)) a ∧
      (ok = true → ∃ t, a = .pair (.fractions x) t) ∧
      (ok = false → x = Gain.PriceLP.rhs c) := by
  rcases ans with ⟨y,eq,nn,du,neg⟩ | ⟨x,d,_,f,ray,pos⟩ | ⟨x,y,eq,f,nn,du,tight,vert⟩
  · refine ⟨_,false,_,?_,eq,by simp,fun _ ↦ rfl⟩
    rintro ⟨z,hz⟩
    have zero : (overQ A)ᵀ *ᵥ y.val = intVec ℚ (0 : Fin n → ℤ) := by
      rw [du]; ext; simp [intVec]
    have le := twoVariableSystems_aux_dual nn zero ((spec _).mp hz)
    have lt : ((intVec ℚ b ⬝ᵥ y.val : ℚ) : ℝ) < 0 := by exact_mod_cast neg
    rw [show intVec ℝ (0 : Fin n → ℤ) = 0 by ext; simp [intVec],zero_dotProduct] at le
    exact (lt.not_ge le).elim
  · have e := twoVariableSystems_aux_noRay spec bounded ⟨_,twoVariableSystems_aux_primal spec f⟩ d.val ray
    rw [e,dotProduct_zero] at pos
    exact (lt_irrefl _ pos).elim
  refine ⟨x,true,_,?_,eq,fun _ ↦ ⟨_,rfl⟩,by simp⟩
  intro ne
  refine ⟨twoVariableSystems_aux_vertex spec (vert (twoVariableSystems_aux_rank spec bounded ne)),?_⟩
  intro z hz
  apply (twoVariableSystems_aux_dual nn du ((spec _).mp hz)).trans_eq
  rw [← tight]
  simp [ratVec,intVec,dotProduct]

end

section

open IP
open Stable.WalkLP (states statesCount atKey nodeParts)
open private flag from GroupOptimization.DeltaModularIP.Shared.Gain.Subdivide
open Stable.Clause (Literal)

/-- A missing lower endpoint is replaced by a duplicate of the upper row. -/
private def twoVariableSystems_aux_upper (R : Readings n m) (e : Literal (Fin m)) :=
  e.2 = true ∨ ¬ (R.lower e.1).isSome

private def twoVariableSystems_aux_matrix (R : Readings n m) : Matrix (Fin (states m).n) (Fin n) ℤ :=
  Matrix.of fun i ↦
    let e := (states m).e i
    if twoVariableSystems_aux_upper R e then R.A e.1 else -R.A e.1

private def twoVariableSystems_aux_bound (R : Readings n m) (i : Fin (states m).n) :=
  let e := (states m).e i
  if twoVariableSystems_aux_upper R e then R.upper e.1 else -(R.lower e.1).getD 0

private theorem twoVariableSystems_aux_bit (R : Readings n m) (i j) : ((twoVariableSystems_aux_matrix R) i j).natAbs.size ≤ 1 := by
  have t := R.entries ((states m).e i).1 j
  refine (Nat.size_le_self _).trans ?_
  rw [abs_le] at t
  change ((if twoVariableSystems_aux_upper R ((states m).e i) then R.A ((states m).e i).1 else
    -R.A ((states m).e i).1) j).natAbs ≤ 1
  split
  · omega
  rw [Pi.neg_apply,Int.natAbs_neg]
  omega

private theorem twoVariableSystems_aux_spec (R : Readings n m) (x : Fin n → ℝ) :
    x ∈ R.Q ↔ realMat (twoVariableSystems_aux_matrix R) *ᵥ x ≤ intVec ℝ (twoVariableSystems_aux_bound R) := by
  have row (e : Literal (Fin m)) :
      (realMat (twoVariableSystems_aux_matrix R) *ᵥ x) ((states m).e.symm e) ≤ intVec ℝ (twoVariableSystems_aux_bound R) ((states m).e.symm e) ↔
      (if twoVariableSystems_aux_upper R e then (realMat R.A *ᵥ x) e.1 ≤ R.upper e.1
        else ((R.lower e.1).getD 0 : ℤ) ≤ (realMat R.A *ᵥ x) e.1) := by
    simp only [twoVariableSystems_aux_matrix,twoVariableSystems_aux_bound,intVec,realMat,mulVec,dotProduct,Matrix.map_apply,
      Matrix.of_apply,Equiv.apply_symm_apply]
    split <;> simp [sum_neg_distrib]
  constructor
  · intro h i
    obtain ⟨e,rfl⟩ := (states m).e.symm.surjective i
    rw [row]
    split
    · exact (h e.1).1
    next hn =>
      cases eq : R.lower e.1 with
      | none => simp [twoVariableSystems_aux_upper,eq] at hn
      | some a => exact (h e.1).2 a eq
  intro h i
  have u := (row (i,true)).mp (h _)
  have l := (row (i,false)).mp (h _)
  refine ⟨by simpa [twoVariableSystems_aux_upper] using u,fun a ha ↦ ?_⟩
  simpa [twoVariableSystems_aux_upper,ha] using l

variable {Ω : Type} {D : Env Ω} {N M : Ω → ℕ} {T : ∀ i, Readings (N i) (M i)}
   {w : ∀ i, Fin (N i) → ℤ}

private theorem twoVariableSystems_aux_index {e : ∀ i, Literal (Fin (M i))}
    (arg : SP D (fun i ↦ (T i).input))
    (key : SP D (fun i ↦ (states (M i)).key (e i))) :
    SP D (fun i ↦ .idx (e i).1.val) ∧ SP D (fun i ↦ .bit (decide (twoVariableSystems_aux_upper (T i) (e i)))) := by
  obtain ⟨j,s⟩ := nodeParts arg.fst.len key
  have lo := arg.snd.snd.get (i := fun i ↦ (e i).1) j
  have active : SP D (fun i ↦ .bit (decide ((T i).lower (e i).1).isSome)) :=
    lo.fst.congr fun _ ↦ by simp
  exact ⟨j,((flag s).disj active.neg).congr fun i ↦ by
    apply congrArg Value.bit; exact decide_eq_decide.mpr Iff.rfl⟩

private theorem twoVariableSystems_aux_inputCode (arg : SP D (fun i ↦ (T i).input)) :
    SP D (fun i ↦ .pair (.integerMatrix (twoVariableSystems_aux_matrix (T i))) (.integerVector (twoVariableSystems_aux_bound (T i)))) := by
  have dim := statesCount arg.fst.len
  refine Run.both (dim.vec ?_) (dim.vec ?_)
  · intro E l j
    have key := atKey (E := E) (fun i ↦ states (M i.1)) j
    obtain ⟨idx,test⟩ := twoVariableSystems_aux_index (D := E) (T := fun i ↦ T i.1) (arg.pull l) key
    have row := (arg.fst.pull l).get (i := fun i ↦ ((states (M i.1)).e i.2).1) idx
    refine row.len.vec fun F r k ↦ ?_
    have val := (row.pull r).entry k
    refine ((test.pull r).ite val val.negQ).congr fun i ↦ ?_
    change _ = Value.rat ((if twoVariableSystems_aux_upper (T i.1.1) ((states (M i.1.1)).e i.1.2)
      then (T i.1.1).A ((states (M i.1.1)).e i.1.2).1
      else -(T i.1.1).A ((states (M i.1.1)).e i.1.2).1) i.2)
    split <;> simp
  intro E l j
  have key := atKey (E := E) (fun i ↦ states (M i.1)) j
  obtain ⟨idx,test⟩ := twoVariableSystems_aux_index (D := E) (T := fun i ↦ T i.1) (arg.pull l) key
  have lo := (arg.snd.snd.pull l).get (i := fun i ↦ ((states (M i.1)).e i.2).1) idx
  refine (test.ite ((arg.snd.fst.pull l).entry idx) lo.snd.negQ).congr fun i ↦ ?_
  simp only [twoVariableSystems_aux_bound]
  split <;> simp

def twoVariableSystems_aux_floor (x : Fractions n) (i : Fin n) := x.num i / (x.den i : ℤ)

theorem twoVariableSystems_aux_near (x : Fractions n) (i : Fin n) :
    |ratVec ℝ x.val i - (twoVariableSystems_aux_floor x i : ℝ)| ≤ 1 := by
  have eq : twoVariableSystems_aux_floor x i = ⌊ratVec ℝ x.val i⌋ := by
    rw [ratVec,Rat.floor_cast]
    exact (Rat.floor_intCast_div_natCast _ _).symm
  rw [eq,abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))]
  exact (sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _)).le

private theorem twoVariableSystems_aux_floorCode {x : ∀ i, Fractions (N i)}
    (seed : Act D (fun _ ↦ Seed.seed true)) (data : Act D (fun i ↦ .fractions (x i))) :
    Act D (fun i ↦ .integerVector (twoVariableSystems_aux_floor (x i))) := by
  refine computeAct seed data fun E silent' h ↦ ?_
  have den : SP E (fun i ↦ .heights (fun j ↦ ((x i).den j : ℤ))) :=
    h.snd.congr fun i ↦ by simp [Value.heights]
  have num : SP E (fun i ↦ .heights (x i).num) := h.fst
  have both := num.divArrayPass den silent' fun i j ↦ by exact_mod_cast (x i).pos j
  exact both.share silent' fun _ l a ↦ a.fst.integer (l.silent silent')

theorem twoVariableSystems_aux_centerCode (seed : Act D (fun _ ↦ Seed.seed true))
    (arg : Act D (fun i ↦ (T i).input)) (weight : Act D (fun i ↦ .integerVector (w i)))
    (bounded : ∀ i, Bornology.IsBounded (T i).Q) :
    ∃ x : ∀ i, Fractions (N i), (∀ i, twoVariableSystems_aux_center (T i).Q (w i) (x i)) ∧
      Act D (fun i ↦ .integerVector (twoVariableSystems_aux_floor (x i))) := by
  have h := mapAct seed arg fun _ h ↦ twoVariableSystems_aux_inputCode (T := T) h
  have c := Gain.PriceLP.rhsAct seed weight
  have input := seed.fst.pair (h.fst.pair ((Gain.PriceLP.rhsAct seed h.snd).pair c))
  have size := ((indexBound h.snd.len).add (indexBound weight.len)).add (.const 1)
  obtain ⟨q,d,e,run⟩ := linearProgramming
  obtain ⟨out,data,ans⟩ := subroutine (q := q) (d := d) (e := e) input size fun i ↦
    run _ _ 1 (twoVariableSystems_aux_matrix (T i)) (Gain.PriceLP.rhs (twoVariableSystems_aux_bound (T i))) (Gain.PriceLP.rhs (w i))
      (twoVariableSystems_aux_bit _)
  simp_rw [Gain.PriceLP.rhs_val] at ans
  choose x ok a center eq yes no using fun i ↦ twoVariableSystems_aux_reply (twoVariableSystems_aux_spec _) (bounded i) (ans i)
  have reply := actCongr data eq
  refine ⟨x,center,twoVariableSystems_aux_floorCode seed ?_⟩
  let C := fun i ↦ ok i = true
  have test : Act D (fun i ↦ .bit (decide (C i))) := actCongr reply.fst.fst fun _ ↦ by simp [C]
  obtain ⟨_,test⟩ := test
  refine Seed.Integral.split (E := D) (C := C) test ?_ ?_
  · choose t ht using fun i : Subtype C ↦ yes i.val i.property
    exact (actCongr (actOn reply.snd C) ht).fst
  exact actCongr (actOn c (fun i ↦ ¬C i)) fun i ↦ by rw [no i.val (by simpa [C] using i.property)]

end

section

open IP

def twoVariableSystems_aux_answer (g ν : ℕ) (R : Readings n m) (c : Fin n → ℤ)
    (xs : List (Fin n → ℤ)) :=
  ∃ s : Fin n → ℝ,
    (R.Q.Nonempty → s ∈ R.Q.extremePoints ℝ ∧ IsMaxOn (fun y ↦ intVec ℝ c ⬝ᵥ y) R.Q s) ∧
    (∀ x ∈ xs, intVec ℝ x ∈ R.Q) ∧
    ∀ {G : Type} [AddCommGroup G] [Fintype G], Fintype.card G ≤ g →
      ∀ ψ : (Fin n → ℤ) → G, R.labels ν ψ →
        ListsMaxima xs (fun z ↦ intVec ℝ z ∈ R.Q ∧
          ∀ i, |(z i : ℝ) - s i| ≤ (R.Ξ : ℝ) + g) (c ⬝ᵥ ·) ψ

end

section

variable {Ω : Type} {D : Env Ω} {N M : Ω → ℕ} {T : ∀ i, Readings (N i) (M i)}

theorem twoVariableSystems_aux_xi (arg : SP D (fun i ↦ (T i).input)) :
    SP D (fun i ↦ .rat (T i).Ξ) := by
  simp only [Readings.Ξ,Nat.cast_sum]
  refine arg.fst.len.sumQ fun E l j ↦ ?_
  have lo := (arg.snd.snd.pull l).get (i := fun i ↦ i.2) j
  have u := (arg.snd.fst.pull l).entry j
  have active : SP E (fun i ↦ .bit (decide ((T i.1).lower i.2).isSome)) :=
    lo.fst.congr fun _ ↦ by simp
  refine ((u.subQ (active.iteQ lo.snd u)).maxQ (Run.zeroQ E)).congr fun i ↦ ?_
  have h (a b : ℤ) : max ((a : ℚ) - b) 0 = ((a - b).toNat : ℚ) := by
    rw [← Int.cast_sub]
    by_cases le : 0 ≤ a - b
    · rw [max_eq_left (Int.cast_nonneg le),← Int.cast_natCast,Int.toNat_of_nonneg le]
    rw [max_eq_right (Int.cast_nonpos.mpr (le_of_not_ge le)),Int.toNat_of_nonpos (le_of_not_ge le)]
    simp
  cases (T i.1).lower i.2 <;> simp [h]

/-- The loop counter for the sum of widths is constructed from the bounds.
Its value contributes to the number of operations, while the original
register widths enter only the bit bound. -/
abbrev twoVariableSystems_aux_run (N W : Ω → ℕ) := ProgramBounds.Runs N W


end

structure twoVariableSystems_aux_instance (q : ℕ) where
  n : ℕ
  m : ℕ
  R : Readings n m
  c : Fin n → ℤ
  bounded : Bornology.IsBounded R.Q
  pack : ComponentPacking (linkGraph R.A Fin.elim0) q

def twoVariableSystems_aux_src (i : twoVariableSystems_aux_instance q) := start (.pair i.R.input (.integerVector i.c))

def twoVariableSystems_aux_dim (i : twoVariableSystems_aux_instance q) := i.n + i.m + i.R.Ξ

end twoVariableSystems_aux_data

/-- Theorem 15.4 (Two-variable systems). A bit marks each finite lower bound.
The second component is a register only in the finite case. -/
def Readings.systemInput (R : Readings n m) : Value :=
  .pair (.integerMatrix R.A) (.pair (.integerVector R.upper)
    (.vec m fun i ↦ match R.lower i with
      | none => .pair (.bit false) (.bit false)
      | some z => .pair (.bit true) (.rat z)))

end GroupOptimization.DeltaModularIP.StableBox
end
