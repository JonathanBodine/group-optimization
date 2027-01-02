import Challenges.DeltaModularIP.Shared.Blocks
import GroupOptimization.DeltaModularIP.Shared.ProgramBounds
import GroupOptimization.DeltaModularIP.StableSetsAndBoxOptimization.Common
import GroupOptimization.DeltaModularIP.Shared.Terrain.FarmRound

/-!
# Section 18. Box optimization and the proof of Theorem C, including Corollary 1.4
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.splittingInTheoremC_aux_Proof

open Gain Matrix Finset

/-- Part 1. The exceptional set may be arbitrarily large, subject only to
its total fractional load. The rank and minor assumptions are on the stack. -/
def splittingInTheoremC_aux_SectionRounding : Prop :=
  ∀ r d : ℕ, 0 < r → 0 < d → ∃ (ε : ℝ) (L : ℕ), 0 < ε ∧ ε ≤ 1 ∧ 0 < L ∧
    ∀ {N h : ℕ} (T : Matrix (Fin h) (Fin N) ℤ) (W : Matrix (Fin r) (Fin N) ℤ),
    MaxMinors (fromRows T W) d → ∀ H P : Finset (Fin N), P ⊆ H →
    Cap.rho (Cap.rowSpace (restrictCols (H \ P) T)) ≤ 1 →
    ∀ (x : Fin N → ℝ) (p : Fin r → ℤ), On H x →
    (∀ i, 0 ≤ x i ∧ x i ≤ ε) → (∑ i ∈ P, x i) ≤ ε →
    realMatrix T *ᵥ x = 0 → realMatrix W *ᵥ x = (L : ℝ) • realGain p →
    ∃ z : Fin N → ℤ, On (H \ P) z ∧ (∀ i, z i = 0 ∨ z i = 1) ∧
      T *ᵥ z = 0 ∧ W *ᵥ z = (L : ℤ) • p

open Matrix Cap Replication Finset Gain
open private project_cap from GroupOptimization.DeltaModularIP.Shared.Gain.SiteConvexity

variable {N h r d : ℕ} {T : Matrix (Fin h) (Fin N) ℤ} {W : Matrix (Fin r) (Fin N) ℤ}

private theorem splittingInTheoremC_aux_stack_minors (s : MaxMinors (fromRows T W) d) : MaxMinors (stack T W) d := by
  constructor
  · obtain ⟨I, hi⟩ := s.pivot
    refine ⟨I ∘ finSumFinEquiv.symm, ?_⟩
    rw [← StackedBound.pivot_det]
    simpa [Function.comp_def] using hi
  intro J
  rw [← StackedBound.pivot_det]
  exact s.bound _

private theorem splittingInTheoremC_aux_joint_cap (s : MaxMinors (fromRows T W) d) : rho (rowSpace T ⊔ rowSpace W) ≤ d := by
  rw [← Complement.stack_space]
  exact (splittingInTheoremC_aux_stack_minors s).cap

private theorem splittingInTheoremC_aux_restricted_cap (s : MaxMinors (fromRows T W) d) (F : Finset (Fin N)) :
    rho (rowSpace (restrictCols F T) ⊔ rowSpace (restrictCols F W)) ≤ d := by
  have eq : rowSpace (restrictCols F T) ⊔ rowSpace (restrictCols F W) =
      copies (rowSpace T ⊔ rowSpace W) (F.orderEmbOfFin rfl) := by
    rw [copies, Submodule.map_sup]
    exact congrArg₂ (· ⊔ ·) (span_read T _) (span_read W _)
  exact (congrArg rho eq).trans_le ((project_cap _ F).trans (splittingInTheoremC_aux_joint_cap s))

private theorem splittingInTheoremC_aux_divide {N h r d L : ℕ} {T : Matrix (Fin h) (Fin N) ℤ}
    {W : Matrix (Fin r) (Fin N) ℤ} {F : Finset (Fin N)} {x : Fin N → ℝ} {p : Fin r → ℤ}
    (s : MaxMinors (fromRows T W) d) (hL : 0 < L) (hx : On F x)
    (hT : realMatrix T *ᵥ x = 0)
    (hW : realMatrix W *ᵥ x = ((L * d.factorial : ℕ) : ℝ) • realGain p) :
    ∃ z : Fin N → ℤ, On F z ∧ T *ᵥ z = 0 ∧ W *ᵥ z = (d.factorial : ℤ) • p := by
  let k := L * d.factorial
  have hk : (k : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.mul_pos hL (Nat.factorial_pos d)).ne'
  let y := (k : ℝ)⁻¹ • x
  have hy : On F y := fun i hi ↦ by simp [y, hx i hi]
  have ht : realMatrix T *ᵥ y = 0 := by simp [y, mulVec_smul, hT]
  have hw : realMatrix W *ᵥ y = realGain p := by
    unfold y
    rw [mulVec_smul, hW, inv_smul_smul₀ hk]
  have eq : realMatrix (fromRows T W) *ᵥ y =
      (fun j ↦ ((Sum.elim (0 : Fin h → ℤ) p j : ℤ) : ℝ)) := by
    simpa using stacked_reading (L := 1) (p := p) ht (by simpa using hw)
  obtain ⟨z, hz, he⟩ := basicLift _ s F y (Sum.elim 0 p) hy eq
  rw [fromRows_mulVec] at he
  refine ⟨z, hz, funext fun i ↦ ?_, funext fun i ↦ ?_⟩
  · simpa using congrFun he (.inl i)
  exact congrFun he (.inr i)

private theorem splittingInTheoremC_aux_round_support {N h r a d L : ℕ} {ε : ℝ}
    {T : Matrix (Fin h) (Fin N) ℤ} {W : Matrix (Fin r) (Fin N) ℤ} {F : Finset (Fin N)}
    (solve : ClassRounds TUFamily a d ε L) (hL : 0 < L) (s : MaxMinors (fromRows T W) d)
    (hd : 0 < d) (rank : gainRank T W F ≤ a) (fits : Fits TUFamily (restrictCols F T))
    (x : Fin N → ℝ) (p : Fin r → ℤ) (hx : On F x)
    (box : ∀ i, 0 ≤ x i ∧ x i ≤ ε) (ht : realMatrix T *ᵥ x = 0)
    (hw : realMatrix W *ᵥ x = ((L * d.factorial : ℕ) : ℝ) • realGain p) :
    ∃ y : Fin N → ℤ, On F y ∧ (∀ i, y i = 0 ∨ y i = 1) ∧ T *ᵥ y = 0 ∧
      W *ᵥ y = ((L * d.factorial : ℕ) : ℤ) • p := by
  obtain ⟨z, hz, zt, zw⟩ := splittingInTheoremC_aux_divide s hL hx ht hw
  let π := F.orderEmbOfFin rfl
  have eq : realMatrix W *ᵥ x = (L : ℝ) • realGain (W *ᵥ z) := by
    rw [hw, zw, Nat.cast_mul, mul_smul]
    ext
    simp [realGain]
  obtain ⟨y, hy, yt, yw⟩ := solve.transfer ((show rho _ ≤ 1 from fits).trans hd) (splittingInTheoremC_aux_restricted_cap s F)
    rank fits (x ∘ π) (z ∘ π) (fun i ↦ box (π i)) ((restrict_real T hx).trans ht)
    ((restrict_int T hz).trans zt)
    (by rw [restrict_real W hx, restrict_int W hz]; exact eq)
  obtain ⟨v, hv, bv, ev⟩ := pad_word F y hy
  refine ⟨v, hv, bv, ?_, ?_⟩
  · rw [← restrict_int T hv, ev]
    exact yt
  rw [← restrict_int W hv, ev, yw, restrict_int W hz, zw, Nat.cast_mul, mul_smul]

/-- Dilation controls total exceptional mass, so this
variant of small deletion is independent of the number of exceptions. -/
theorem splittingInTheoremC_aux_sectionRounding : splittingInTheoremC_aux_SectionRounding := by
  intro r d _ hd
  obtain ⟨ε, L, hε, hL, solve⟩ := regularLift r d hd
  obtain ⟨m, large⟩ := exists_nat_gt (1 / ε)
  have hm := (one_div_pos.mpr hε).trans large
  have small : 1 / (m : ℝ) ≤ ε :=
    (div_le_iff₀ hm).mpr (by rw [mul_comm]; exact ((div_lt_iff₀ hε).mp large).le)
  have hd' : (1 : ℝ) ≤ d.factorial := by exact_mod_cast Nat.factorial_pos d
  let δ := 1 / (2 * (d.factorial : ℝ))
  have pos : 0 < δ := by unfold δ; positivity
  have lt : δ < 1 / (d.factorial : ℝ) :=
    one_div_lt_one_div_of_lt (by linarith) (by linarith)
  have le : δ ≤ 1 := lt.le.trans ((div_le_one (by positivity : 0 < (d.factorial : ℝ))).mpr hd')
  have one : (1 : ℝ) ≤ m := by
    exact_mod_cast (show 1 ≤ m by exact_mod_cast (show 0 < m by exact_mod_cast hm))
  refine ⟨δ / m,L*d.factorial,div_pos pos hm,(div_le_one hm).mpr (le.trans one),
    Nat.mul_pos hL (Nat.factorial_pos d), ?_⟩
  intro N h T W st H P _ cap x p hx box load ht hw
  have upper (i) : (m : ℝ) * x i ≤ 1 := by
    rw [mul_comm]
    exact ((le_div_iff₀ hm).mp (box i).2).trans le
  obtain ⟨y,hy,hc,ha,hu,gap⟩ := Gain.BasicBox.scaled basicBox st H P x _ m hx
    (fun i => ⟨(box i).1,upper i⟩) (stacked_reading ht hw)
  rw [← mul_sum, mul_comm] at hu
  have total := (hu.trans ((le_div_iff₀ hm).mp load)).trans_lt lt
  have deleted (i) (hi : i ∈ P) : y i = 0 := by
    by_contra hn
    exact total.not_ge ((gap i hn).trans (single_le_sum (fun j _ => (hc j).1) hi))
  let z := (1 / (m : ℝ)) • y
  have hz : On (H \ P) z := by
    intro i hi
    have zero : y i = 0 := by
      by_cases hF : i ∈ H
      · exact deleted i (by_contra fun hs => hi (mem_sdiff.mpr ⟨hF,hs⟩))
      exact hy i hF
    simp [z,zero]
  have bounds (i) : 0 ≤ z i ∧ z i ≤ ε := by
    have hpos := one_div_pos.mpr hm
    exact ⟨mul_nonneg hpos.le (hc i).1,(mul_le_of_le_one_right hpos.le (hc i).2).trans small⟩
  have eq : realMatrix (fromRows T W) *ᵥ z = realMatrix (fromRows T W) *ᵥ x := by
    unfold z
    rw [mulVec_smul,ha,one_div,inv_smul_smul₀ hm.ne',stacked_reading ht hw]
  obtain ⟨zt,zw⟩ := split_reading (eq.trans (stacked_reading ht hw))
  exact splittingInTheoremC_aux_round_support (a := r) solve hL st hd (eq_rank_le _ _) cap z p hz bounds zt zw

end GroupOptimization.DeltaModularIP.Shared.splittingInTheoremC_aux_Proof

namespace GroupOptimization.DeltaModularIP.Shared.tuSectionForRowSpaces_aux_Proof.Sheet

open Terrain

variable {H H₀ d r c q a base : ℕ} {η : ℝ}

theorem tuSectionForRowSpaces_aux_radius_bound (le : H ≤ sectionHeight c) :
    reach H (1 / (4*(d : ℝ))) ≤ sectionRadius d c := by
  have eq : (H : ℝ)/(1/(4*(d : ℝ))) = ((4*d*H : ℕ) : ℝ) := by
    rw [div_div_eq_mul_div]
    push_cast
    ring
  rw [reach,eq,Nat.floor_natCast,sectionRadius]
  exact Nat.add_le_add (by omega) (Nat.mul_le_mul_left _ le)

theorem tuSectionForRowSpaces_aux_room_bound (le : H+1 ≤ H₀) : room H + 1 ≤ 2*(H₀ : ℝ) := by
  have larger : (H : ℝ) + 1 ≤ H₀ := by exact_mod_cast le
  unfold room
  linarith

theorem tuSectionForRowSpaces_aux_trial_bound (hd : 0 < d) (ha : 0 < a) (le : H+1 ≤ H₀) :
    (r : ℝ)*(1 + (a : ℝ)*room H) <
      ((1+8*d*H₀*r*a : ℕ) : ℝ) * (1/(4*(d : ℝ))) := by
  have low : 1 ≤ (a : ℝ) := by exact_mod_cast ha
  have bound : 1 + (a : ℝ)*room H ≤ (a : ℝ)*(2*(H₀ : ℝ)) := by
    have h := mul_le_mul_of_nonneg_left (tuSectionForRowSpaces_aux_room_bound le) (Nat.cast_nonneg (α := ℝ) a)
    linarith
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg (α := ℝ) r)) ?_
  rw [← mul_div_assoc,mul_one,lt_div_iff₀ (by positivity : 0 < 4*(d : ℝ))]
  push_cast
  linarith

theorem tuSectionForRowSpaces_aux_multiple (hH : 0 < H₀) (hb : 0 < base) (pos : 0 < η)
    (small : η ≤ 1 / ((8*H₀*base^q : ℕ) : ℝ)) :
    ∃ m : ℕ, 0 < m ∧ ((m*base^q : ℕ) : ℝ)*η ≤ 1 ∧
      2*(H₀ : ℝ) ≤ ((8*H₀*base^q : ℕ) : ℝ)*η*((m : ℝ)/2) := by
  let x := (base : ℝ)^q*η
  have hx : 0 < x := by unfold x; positivity
  have room : 8*(H₀ : ℝ)*x ≤ 1 := by
    have h := (le_div_iff₀ (by positivity : 0 < ((8*H₀*base^q : ℕ) : ℝ))).mp small
    push_cast at h
    unfold x
    linarith
  have h₀ : 1 ≤ (H₀ : ℝ) := by exact_mod_cast hH
  have hx1 : x ≤ 1 := by
    apply le_trans _ room
    exact le_mul_of_one_le_left hx.le (by linarith)
  let m := ⌊1/x⌋₊
  have one : 1 ≤ m := Nat.le_floor (by rw [Nat.cast_one]; exact (one_le_div hx).mpr hx1)
  have hm : 1 ≤ (m : ℝ) := by exact_mod_cast one
  have up : (m : ℝ)*x ≤ 1 :=
    (le_div_iff₀ hx).mp (Nat.floor_le (by positivity))
  have down : 1/2 ≤ (m : ℝ)*x := by
    have h : 1 < ((m : ℝ) + 1)*x := (div_lt_iff₀ hx).mp (Nat.lt_floor_add_one _)
    linarith [mul_le_mul_of_nonneg_right hm hx.le]
  refine ⟨m,one,?_,?_⟩
  · push_cast
    rwa [mul_assoc]
  have lower := mul_le_mul_of_nonneg_left down (Nat.cast_nonneg (α := ℝ) H₀)
  unfold x at lower
  push_cast
  linarith

end GroupOptimization.DeltaModularIP.Shared.tuSectionForRowSpaces_aux_Proof.Sheet

namespace GroupOptimization.DeltaModularIP.Shared.tuSectionForRowSpaces_aux_Proof.Sheet

open Gain Terrain Finset Matrix
open scoped Classical
open private walkSet emptyLive from GroupOptimization.DeltaModularIP.Shared.Terrain.HeightDisplay

private theorem tuSectionForRowSpaces_aux_orient {V : Type} {G : Mirror V} {F : Finset V} {K : ℕ}
    (short : G.Short F K) : ∃ A B : Finset V, A.card ≤ K ∧ G.Stable B ∧ G.Bad B ∧
      A ⊆ B ∧ ∀ v ∈ B, v ∈ A ∨ G.rev v ∈ A := by
  obtain ⟨v,ne,m,le,walk⟩ := short
  obtain ⟨S,size,path⟩ := walkSet walk
  let A := S.erase (G.rev v)
  let B := A ∪ A.image G.rev
  have sub : S ⊆ B := by
    intro w hw
    by_cases e : w = G.rev v
    · exact mem_union_right _ (mem_image.mpr ⟨v,mem_erase.mpr ⟨ne.symm,path.left⟩,e.symm⟩)
    exact mem_union_left _ (mem_erase.mpr ⟨e,hw⟩)
  have either (w) (hw : w ∈ B) : w ∈ A ∨ G.rev w ∈ A := by
    rcases mem_union.mp hw with h | h
    · exact .inl h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    exact .inr (by simpa using hx)
  refine ⟨A,B,?_,?_,⟨m,v,ne,m,le_rfl,path.mono sub⟩,subset_union_left,either⟩
  · unfold A
    rw [card_erase_of_mem path.right]
    omega
  intro w hw
  rcases either w hw with h | h
  · exact mem_union_right _ (mem_image_of_mem _ h)
  exact mem_union_left _ h

theorem tuSectionForRowSpaces_aux_drop {n k q K H : ℕ} (D : Atlas n) (U : Matrix (Fin k) (Fin n) ℤ)
    (F : Finset (Fin n)) (ok : D.Valid) (clean : D.Clean F) (pres : D.Presents U F)
    (bound : D.Bounded F H) (pack : D.G.Pack univ (q+1)) (short : D.G.Short univ K) :
    ∃ (Z : Finset (Fin n)) (E : Atlas n), Z.card ≤ K*(2*H) ∧
      E.Valid ∧ E.Presents U (F \ Z) ∧ E.Bounded (F \ Z) H ∧ E.G.Pack univ q := by
  obtain ⟨A,B,size,stable,bad,incl,either⟩ := tuSectionForRowSpaces_aux_orient short
  choose Z _ cost cert using fun v : ↥A ↦ anchor D F ok clean bound B stable v (incl v.property)
  let S := univ.biUnion Z
  have main (v) (hv : v ∈ A) : D.Forced (F \ S) v := by
    have sub : Z ⟨v,hv⟩ ⊆ S := fun _ hi ↦ mem_biUnion.mpr ⟨⟨v,hv⟩,mem_univ _,hi⟩
    intro p odd tests
    exact cert ⟨v,hv⟩ p odd fun j h ↦ tests j (emptyLive (sdiff_subset_sdiff Subset.rfl sub) h)
  have forced (v) (hv : v ∈ B) : D.Forced (F \ S) v := by
    rcases either v hv with h | h
    · exact main v h
    intro p odd tests
    have eq := main _ h p odd tests
    rwa [odd,neg_eq_zero] at eq
  have supp (x : Fin n → ℝ) (h : On (F \ S) x) : On F x :=
    fun i hi ↦ h i fun mem ↦ hi (sdiff_subset mem)
  obtain ⟨E,π,valid,_,presents,tuSectionForRowSpaces_aux_bounded,contr,fixed⟩ := contract D U (F \ S) ok
    (fun x h ↦ pres x (supp x h)) (fun x p h ↦ bound x p (supp x h))
  refine ⟨S,E,?_,valid,presents,tuSectionForRowSpaces_aux_bounded,packingContraction D.G E.G π contr q ?_⟩
  · refine (card_biUnion_le_card_mul univ Z (2*H) (fun v _ ↦ cost v)).trans
      (Nat.mul_le_mul_right _ ?_)
    simpa using size
  apply (pack.sdiff (subset_univ B) stable bad).mono
  intro v hv
  exact mem_sdiff.mpr ⟨mem_univ _,fun mem ↦ (mem_filter.mp hv).2 (fixed v (forced v mem))⟩

end GroupOptimization.DeltaModularIP.Shared.tuSectionForRowSpaces_aux_Proof.Sheet

namespace GroupOptimization.DeltaModularIP.Shared.tuSectionForRowSpaces_aux_Proof.Patches

open Gain Gain.Mirror Finset
open scoped Classical
open private orient ball_subset from GroupOptimization.DeltaModularIP.Shared.Gain.WireQuotient

variable {V : Type} {G : Mirror V} {S : Finset V} {q t : ℕ}

def Covered (G : Mirror V) (S : Finset V) (t q : ℕ) :=
  ∃ A : Finset (Finset V), A.card ≤ 8*q+1 ∧
    (∀ X ∈ A, G.Coherent X) ∧
    ∀ v ∈ S, ∃ X ∈ A, G.ball S t v ⊆ X ∨ G.ball S t (G.rev v) ⊆ X

private theorem tuSectionForRowSpaces_aux_remainder (hs : G.Stable S) (ok : ¬ G.Bad S) : Covered G S t q := by
  obtain ⟨X,_,good,cover,closed⟩ := orient hs ok
  refine ⟨{X},by simp,by simpa using good,fun v hv ↦ ⟨X,mem_singleton_self _,?_⟩⟩
  exact (cover v hv).imp (ball_subset t closed) (ball_subset t closed)

private theorem tuSectionForRowSpaces_aux_remove (hs : G.Stable S) (bad : G.Bad S) (long : ¬ G.Short S (8*t+10)) :
    ∃ (b : ℕ) (D C : Finset V), D ⊆ S ∧ G.Stable D ∧ G.Bad D ∧ C.card ≤ 7 ∧
      (∀ w ∈ D, ∃ c ∈ C, G.Near S b c w ∨ G.Near S b c (G.rev w)) ∧
      ¬ G.Short S (2*(b+2*t)+1) := by
  unfold Bad at bad
  let n := Nat.find bad
  have short : G.Short S n := Nat.find_spec bad
  have large : 8*t+10 < n := lt_of_not_ge fun le ↦ long (short.mono Subset.rfl le)
  let b := n / 4
  have enough : n ≤ 6*b := by unfold b; omega
  have small : 2*(b+2*t)+1 < n := by unfold b; omega
  obtain ⟨v,ne,k,le,walk⟩ := short
  obtain ⟨X,C,sub,_,path,size,cover⟩ := traceCover walk 6 b (le.trans enough)
  have witness : G.Bad X := ⟨k,v,ne,k,le_rfl,path⟩
  refine ⟨b,X ∪ X.image G.rev,C,union_subset sub ?_,?_,witness.mono subset_union_left,
    size,?_,Nat.find_min bad small⟩
  · intro w hw
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hw
    exact hs v (sub hv)
  · intro w hw
    rcases mem_union.mp hw with orig | rev
    · exact mem_union_right _ (mem_image_of_mem _ orig)
    obtain ⟨v,hv,rfl⟩ := mem_image.mp rev
    rw [G.rev_rev]
    exact mem_union_left _ hv
  intro w hw
  rcases mem_union.mp hw with orig | rev
  · obtain ⟨c,hc,near⟩ := cover w orig
    exact ⟨c,hc,.inl near⟩
  obtain ⟨v,hv,rfl⟩ := mem_image.mp rev
  obtain ⟨c,hc,near⟩ := cover v hv
  exact ⟨c,hc,.inr (by simpa)⟩

theorem tuSectionForRowSpaces_aux_padded (hs : G.Stable S) (pack : G.Pack S q) (long : ¬ G.Short S (8*t+10)) :
    Covered G S t q := by
  induction q generalizing S with
  | zero => exact tuSectionForRowSpaces_aux_remainder hs (pack.zero hs)
  | succ q ih =>
    by_cases bad : G.Bad S
    · obtain ⟨b,D,C,sub,stable,witness,size,cover,short⟩ := tuSectionForRowSpaces_aux_remove hs bad long
      obtain ⟨A,bound,good,hit⟩ := ih (hs.sdiff stable) (pack.sdiff sub stable witness)
        (fun h ↦ long (h.mono sdiff_subset le_rfl))
      refine ⟨A ∪ C.image (G.ball S (b+2*t)),?_,?_,?_⟩
      · exact (card_union_le _ _).trans
          ((Nat.add_le_add bound (card_image_le.trans size)).trans (by omega))
      · intro X hx
        rcases mem_union.mp hx with old | fresh
        · exact good X old
        obtain ⟨c,_,rfl⟩ := mem_image.mp fresh
        exact coherent_ball hs short c
      intro v hv
      by_cases far : Disjoint (G.ball S t v) D
      · have mem : v ∈ G.ball S t v := mem_ball.mpr ⟨0,Nat.zero_le _,.here hv⟩
        obtain ⟨X,hx,h⟩ := hit v (mem_sdiff.mpr ⟨hv,disjoint_left.mp far mem⟩)
        have other : Disjoint (G.ball S t (G.rev v)) D := by
          apply disjoint_left.mpr
          intro w hw hw'
          apply disjoint_left.mp far _ (stable w hw')
          exact mem_ball.mpr (by simpa using (mem_ball.mp hw).flip hs)
        exact ⟨X,mem_union_left _ hx,h.imp (ball_avoid far).trans (ball_avoid other).trans⟩
      obtain ⟨w,touch,hw⟩ := not_disjoint_iff.mp far
      obtain ⟨c,hc,near⟩ := cover w hw
      have rev : G.rev w ∈ G.ball S t (G.rev v) := mem_ball.mpr ((mem_ball.mp touch).flip hs)
      exact ⟨_,mem_union_right _ (mem_image_of_mem _ hc),near.imp (enlarge touch) (enlarge rev)⟩
    exact tuSectionForRowSpaces_aux_remainder hs bad

end GroupOptimization.DeltaModularIP.Shared.tuSectionForRowSpaces_aux_Proof.Patches

namespace GroupOptimization.DeltaModularIP.Shared.tuSectionForRowSpaces_aux_Proof.Patches

open Gain Terrain Finset
open scoped Classical
open private Layers.layer along from GroupOptimization.DeltaModularIP.Shared.Terrain.SortedScore

variable {V : Type} [Fintype V] {G : Mirror V} {A : Finset (Finset V)}
    {X : Finset V} {u v w : V} {i j k R t q : ℕ}

private theorem tuSectionForRowSpaces_aux_balanced (good : ∀ X ∈ A, G.Coherent X)
    (cover : ∀ v ∈ univ, ∃ X ∈ A, G.ball univ t v ⊆ X ∨ G.ball univ t (G.rev v) ⊆ X)
    (le : i ≤ t) : ¬ G.Bad (univ \ Layers.cut G A i) := by
  rintro ⟨_,v,ne,k,_,p⟩
  obtain ⟨X,hX,sub⟩ := cover v (mem_univ _)
  have self (w : V) : w ∈ G.ball univ i w :=
    Mirror.mem_ball.mpr ⟨0,Nat.zero_le _,.here (mem_univ _)⟩
  have start (u) (h : G.ball univ t u ⊆ X) : G.ball univ i u ⊆ X :=
    fun _ hz ↦ h (Mirror.mem_ball.mpr ((Mirror.mem_ball.mp hz).mono Subset.rfl le))
  apply (good X hX).1 v _ ne
  · rcases sub with h | h
    · exact along hX p (start _ h) (self _)
    exact start _ h (self _)
  rcases sub with h | h
  · exact start _ h (self _)
  exact along hX p.symm (start _ h) (self _)

private def traces (G : Mirror V) (t R : ℕ) (v : V) (X : Finset V) :=
  univ.filter fun i : Fin t ↦ ∃ w, G.Near univ R v w ∧
    (Layers.layer G X i.val w ∨ Layers.layer G X i.val (G.rev w))

private theorem tuSectionForRowSpaces_aux_gap (good : G.Coherent X) (a : Layers.layer G X i u) (b : Layers.layer G X j w)
    (dist : G.Near univ (R+R) w u ∨ G.Near univ (R+R) w (G.rev u)) : j ≤ i+2*R := by
  by_contra! large
  have close : G.Near univ (R+R) w u := by
    rcases dist with h | h
    · exact h
    by_cases fixed : G.rev u = u
    · rwa [fixed] at h
    have self : u ∈ G.ball univ i u :=
      Mirror.mem_ball.mpr ⟨0,Nat.zero_le _,.here (mem_univ _)⟩
    exact (good.1 u (a.1 self) fixed
      (b.1 (Mirror.mem_ball.mpr (h.mono Subset.rfl (by omega))))).elim
  apply a.2
  intro z hz
  have path := close.trans (Mirror.mem_ball.mp hz)
  exact b.1 (Mirror.mem_ball.mpr (path.mono Subset.rfl (by omega)))

private theorem tuSectionForRowSpaces_aux_few (good : G.Coherent X) : (traces G t R v X).card ≤ 2*R+1 := by
  let H := traces G t R v X
  by_cases live : H.Nonempty
  · let a := H.min' live
    have ha : a ∈ H := min'_mem _ live
    obtain ⟨u,near,la⟩ := (mem_filter.mp ha).2
    have tuSectionForRowSpaces_aux_gap (b : Fin t) (hb : b ∈ H) : b.val ≤ a.val + 2*R := by
      obtain ⟨w,hw,lb⟩ := (mem_filter.mp hb).2
      have path := hw.symm.trans near
      have rev := path.flip (Mirror.Stable.univ G)
      rcases la with la | la <;> rcases lb with lb | lb
      · exact tuSectionForRowSpaces_aux_gap good la lb (.inl path)
      · exact tuSectionForRowSpaces_aux_gap good la lb (.inr rev)
      · exact tuSectionForRowSpaces_aux_gap good la lb (.inr (by simpa using path))
      exact tuSectionForRowSpaces_aux_gap good la lb (.inl rev)
    refine (card_le_card_of_injOn (s := H) (t := range (2*R+1))
      (fun b ↦ b.val - a.val) ?_ ?_).trans (card_range _).le
    · intro b hb
      apply mem_range.mpr
      change b.val - a.val < 2*R+1
      have := tuSectionForRowSpaces_aux_gap b hb
      omega
    intro b hb c hc eq
    have lb : a ≤ b := min'_le H b hb
    have lc : a ≤ c := min'_le H c hc
    change b.val - a.val = c.val - a.val at eq
    omega
  rw [show traces G t R v X = ∅ from not_nonempty_iff_eq_empty.mp live,card_empty]
  exact Nat.zero_le _

private theorem tuSectionForRowSpaces_aux_overlap (G : Mirror V) (A : Finset (Finset V)) (t R : ℕ) (v : V)
    (good : ∀ X ∈ A, G.Coherent X) :
    (univ.filter fun i : Fin t ↦ ∃ w ∈ Layers.cut G A i.val, G.Near univ R v w).card ≤
      A.card * (2*R+1) := by
  refine (card_le_card ?_).trans
    (card_biUnion_le_card_mul A (traces G t R v) _ (fun X hX ↦ tuSectionForRowSpaces_aux_few (good X hX)))
  intro i hi
  obtain ⟨w,hw,path⟩ := (mem_filter.mp hi).2
  obtain ⟨X,hX,h⟩ := (mem_filter.mp hw).2
  exact mem_biUnion.mpr ⟨X,hX,mem_filter.mpr ⟨mem_univ _,w,path,h⟩⟩

theorem tuSectionForRowSpaces_aux_cuts (R : ℕ) (ht : 0 < t) (pack : G.Pack univ q) (long : ¬ G.Short univ (32*t)) :
    ∃ D : Fin t → Finset V, (∀ i, G.Stable (D i) ∧ ¬ G.Bad (univ \ D i)) ∧
      ∀ v, (univ.filter fun i ↦ ∃ w ∈ D i, G.Near univ R v w).card ≤ (8*q+1)*(2*R+1) := by
  have bound : ¬ G.Short univ (8*t+10) := fun h ↦ long (h.mono Subset.rfl (by omega))
  obtain ⟨A,size,good,deep⟩ := tuSectionForRowSpaces_aux_padded (Mirror.Stable.univ G) pack bound
  refine ⟨fun i ↦ Layers.cut G A i.val,fun i ↦ ⟨Layers.stable,?_⟩,fun v ↦ ?_⟩
  · exact tuSectionForRowSpaces_aux_balanced good deep i.isLt.le
  exact (tuSectionForRowSpaces_aux_overlap G A t R v good).trans (Nat.mul_le_mul_right _ size)

end GroupOptimization.DeltaModularIP.Shared.tuSectionForRowSpaces_aux_Proof.Patches

namespace GroupOptimization.DeltaModularIP.Shared.tuSectionForRowSpaces_aux_Proof.Sheet

open Gain Terrain Finset Matrix
open scoped Classical
open private clear from GroupOptimization.DeltaModularIP.Shared.Terrain.FarmRound
open private recluster from GroupOptimization.DeltaModularIP.Shared.Terrain.FarmRound

variable {H t q R n k b c : ℕ} {δ : ℝ}

private theorem tuSectionForRowSpaces_aux_long (ht : 0 < t) (pos : 0 < δ)
    (radius : reach H δ ≤ R) (limit : (8*q+1)*(2*R+3) ≤ b)
    (D : Atlas n) (U : Matrix (Fin k) (Fin n) ℤ) (F : Finset (Fin n))
    (ok : D.Valid) (clean : D.Clean F) (rep : D.Presents U F) (height : D.Bounded F H)
    (pack : D.G.Pack univ q) (large : ¬ D.G.Short univ (32*t)) :
    Options U F t b δ (room H) := by
  obtain ⟨B,good,overlap⟩ := Patches.tuSectionForRowSpaces_aux_cuts (reach H δ + 1) ht pack large
  refine ⟨fun i ↦ F \ D.zone (B i) (2*H),fun i ↦ D.zone (B i) (reach H δ),
    zoneOverlap _ _ _ ok.toLocal (fun i ↦ (good i).1) ?_,
    fun i ↦ localChange _ _ _ _ _ ok clean rep height (good i).1 pos,
    fun i ↦ balanced _ _ _ _ _ ok rep sdiff_subset (good i).1 (good i).2
      (clear ok clean height _ (good i).1)⟩
  exact fun v ↦ (overlap v).trans ((Nat.mul_le_mul_left _ (by omega)).trans limit)

theorem tuSectionForRowSpaces_aux_choices (ht : 0 < t) (pos : 0 < δ) (radius : reach H δ ≤ R)
    (limit : (8*q+1)*(2*R+3) ≤ b) (enough : 32*t*(2*H) ≤ c)
    {U : Matrix (Fin k) (Fin n) ℤ} {F : Finset (Fin n)} (D : Atlas n)
    (ok : D.Valid) (rep : D.Presents U F) (height : D.Bounded F H) (pack : D.G.Pack univ q) :
    Scheme U t b c δ (room H) q F := by
  let K := 32*t
  have opts := tuSectionForRowSpaces_aux_long (n := n) (k := k) ht pos radius limit
  have build (p : ℕ) (le : p ≤ q) (E : Atlas n) (F : Finset (Fin n)) (valid : E.Valid)
      (pres : E.Presents U F) (height : E.Bounded F H) (bound : E.G.Pack univ p) :
      Scheme U t b c δ (room H) p F := by
    induction p generalizing E F with
    | zero =>
      rw [Scheme]
      intro S sub
      obtain ⟨J,hj,cj,pj,bj,hp⟩ := recluster sub valid pres height bound
      exact opts J U S hj cj pj bj (fun A hA dis ↦ (hp A hA dis).trans le)
        (fun bad ↦ hp.zero (Mirror.Stable.univ _) ⟨K,bad⟩)
    | succ p ih =>
      rw [Scheme]
      intro S sub
      obtain ⟨J,hj,cj,pj,bj,hp⟩ := recluster sub valid pres height bound
      by_cases short : J.G.Short univ K
      · obtain ⟨Z,L,size,good,after,small,less⟩ := tuSectionForRowSpaces_aux_drop J U S hj cj pj bj hp short
        exact Or.inr ⟨Z,size.trans enough,ih (by omega) L _ good after small less⟩
      exact Or.inl (opts J U S hj cj pj bj (fun A hA dis ↦ (hp A hA dis).trans le) short)
  exact build q le_rfl D F ok rep height pack

end GroupOptimization.DeltaModularIP.Shared.tuSectionForRowSpaces_aux_Proof.Sheet

namespace GroupOptimization.DeltaModularIP.Shared.tuSectionForRowSpaces_aux_Proof.Sheet

open Gain Terrain Terrain.HeightsFrame Terminals Circuits Matrix Function Finset
open scoped Classical
open private unbalanced from GroupOptimization.DeltaModularIP.Shared.Terrain.HeightDisplay
open private HeightsFrame.endpoint atSite active from GroupOptimization.DeltaModularIP.Shared.Terrain.HeightDisplay
open private pull_none from GroupOptimization.DeltaModularIP.Shared.Terrain.SortedScore

section

variable {n q : ℕ} (F : Terminals.Frame n)

theorem tuSectionForRowSpaces_aux_sheetPack (h : Coherent F q) : (mirror F).Pack univ q := by
  intro A good apart
  let e := A.equivFin.symm
  apply h.bound (fun j ↦ project F (e j))
  · intro i j ne
    have dis := apart _ (e i).property _ (e j).property (fun eq ↦ ne
      (e.injective (Subtype.ext eq)))
    exact disjoint_left.mpr fun v hi hj ↦ disjoint_left.mp dis
      (mem_filter.mp hi).2 (mem_filter.mp hj).2
  intro i
  exact unbalanced F (good _ (e i).property).2.1 (good _ (e i).property).2.2

variable {F}

theorem tuSectionForRowSpaces_aux_sheetFull (h : Coherent F q) : LinearIndependent ℚ (overQ (stack F.P F.M)).row := by
  have swap : (overQ (stack F.P F.M)).row ∘ finSumFinEquiv =
      ((overQ F.P).fromRows (overQ F.M)).row := by
    funext i j
    change ((stack F.P F.M).submatrix finSumFinEquiv id |>.map (Int.castRingHom ℚ)) i j = _
    rw [StackedBound.reindex]
    cases i <;> rfl
  rw [← linearIndependent_equiv finSumFinEquiv,swap]
  exact h.independent

private theorem tuSectionForRowSpaces_aux_localBlock (h : Coherent F q) {z} (circ : Circuits.Circuit (Circuits.null F.M) z) :
    ∃ i, ∀ j ∉ F.S i, z j = 0 := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp (realVec_eq_zero.not.mp circ.elementary.ne)
  obtain ⟨i,hi,_⟩ := h.partition j
  let w := fun k ↦ if k ∈ F.S i then z k else 0
  have nz : w ≠ 0 := fun e ↦ hj (by simpa [w,hi] using congrFun e j)
  have ker : F.M *ᵥ w = 0 := by
    funext r
    obtain ⟨d,hd⟩ := h.privateRows r
    by_cases e : d = i
    · subst d
      refine Eq.trans ?_ (congrFun (mem_null.mp circ.elementary.mem) r)
      change ∑ k, F.M r k * w k = ∑ k, F.M r k * z k
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases s : k ∈ F.S i
      · simp [w,s]
      simp [hd k s]
    change ∑ k, F.M r k * w k = 0
    apply Finset.sum_eq_zero
    intro k _
    by_cases s : k ∈ F.S i
    · have miss : k ∉ F.S d := fun t ↦ e ((h.partition k).unique t s)
      simp [hd k miss]
    simp [w,s]
  have sub : support (realVec w) ⊆ support (realVec z) := by
    rw [support_realVec,support_realVec]
    intro k hk e
    exact hk (by simp [w,e])
  have same := circ.elementary.minimal _ (mem_null.mpr ker) (realVec_eq_zero.not.mpr nz) sub
  rw [support_realVec,support_realVec] at same
  refine ⟨i,fun k hk ↦ ?_⟩
  by_contra ne
  exact (show w k ≠ 0 from same.symm.subset ne) (ite_eq_right hk)

theorem tuSectionForRowSpaces_aux_sheetHasTest (h : Coherent F q) {z} (circ : Circuits.Circuit (Circuits.null F.M) z) :
    ∃ j : Test F, j.z = z := by
  obtain ⟨i,sub⟩ := tuSectionForRowSpaces_aux_localBlock h circ
  obtain ⟨x,hx,y,hy,eq⟩ := h.exports i z circ sub
  obtain ⟨a,ha,va⟩ := HeightsFrame.endpoint hx
  obtain ⟨b,hb,vb⟩ := HeightsFrame.endpoint hy
  refine ⟨⟨z,circ,i,sub,a,b,ha,hb,fun p odd ↦ ?_⟩,rfl⟩
  have expand : realGain (x - y) = realGain x - realGain y := by
    ext j
    simp [realGain]
  rw [eq,expand,sub_dotProduct,va p odd,vb p odd]

def sheetAtlas (h : Coherent F q) : Atlas n where
  I := Fin n
  J := Test F
  V := Vertex F
  G := mirror F
  owner i := (h.partition i).choose
  block := Test.block
  left := Test.a
  right := Test.b
  z := Test.z
  sites := sites F

theorem tuSectionForRowSpaces_aux_sheetLocalTests (h : Coherent F q) : (sheetAtlas h).Local where
  unit j := (TrimodularIP.Sites.UnitSpace.of_null h.tu).unit j.z j.circ
  support j i ne := (h.partition i).unique (h.partition i).choose_spec.1
    (by_contra fun e ↦ ne (j.supp i e))
  ends j := ⟨atSite j.left,atSite j.right⟩
  link j a b := by
    obtain ⟨v,hv,left⟩ := active j.left a
    obtain ⟨w,hw,right⟩ := active j.right b
    change j.a = j.b ∨ adj F j.a j.b
    rw [left,right]
    exact .inr ⟨j.block,hv,hw,iff_of_true rfl rfl⟩
  clique := clique F

end

section

variable {n q : ℕ} {F : Terminals.Frame n} (h : Coherent F q)

theorem tuSectionForRowSpaces_aux_sheetValue (p : Vertex F → ℝ) (odd : (sheetAtlas h).Odd p) (j : Test F) :
    (sheetAtlas h).value j p = realGain j.z ⬝ᵥ shift F p := by
  change p j.a - p j.b = realGain j.z ⬝ᵥ (realMatrix F.P)ᵀ *ᵥ coord F p
  rw [dotProduct_mulVec,vecMul_transpose,real_image]
  exact (j.read p odd).symm

theorem tuSectionForRowSpaces_aux_sheetPasses {l u : Fin n → ℝ} {p : Vertex F → ℝ}
    (box : ∀ i, l i ≤ u i) (odd : (sheetAtlas h).Odd p) (pass : (sheetAtlas h).Passes l u p) :
    ∃ v, Inside l u (shift F p + (realMatrix F.M)ᵀ *ᵥ v) := by
  apply circuitIntervals F.M _ l u box
  intro z hz
  obtain ⟨j,rfl⟩ := tuSectionForRowSpaces_aux_sheetHasTest h hz
  obtain ⟨x,hx,eq⟩ := pass j
  exact ⟨x,hx,eq.trans (tuSectionForRowSpaces_aux_sheetValue h p odd j)⟩

theorem tuSectionForRowSpaces_aux_sheetRealizes {p : Vertex F → ℝ} (odd : (sheetAtlas h).Odd p) (v : Fin F.f → ℝ) :
    (sheetAtlas h).Realizes (shift F p + (realMatrix F.M)ᵀ *ᵥ v) p := by
  refine ⟨odd,fun j ↦ ?_⟩
  have eq : realMatrix F.M *ᵥ realGain j.z = 0 := j.circ.elementary.mem
  change realGain j.z ⬝ᵥ (shift F p + (realMatrix F.M)ᵀ *ᵥ v) = _
  rw [tuSectionForRowSpaces_aux_sheetValue h p odd j,dotProduct_add,dotProduct_mulVec,vecMul_transpose,eq,zero_dotProduct,add_zero]

theorem tuSectionForRowSpaces_aux_sheetVector {x : Fin n → ℝ} {p : Vertex F → ℝ} (hx : (sheetAtlas h).Realizes x p) :
    ∃ v : Fin F.f → ℝ, (realMatrix (stack F.P F.M))ᵀ *ᵥ (Fin.append (coord F p) v) = x := by
  have pass : (sheetAtlas h).Passes x x p := fun j ↦ ⟨x,fun _ ↦ ⟨le_rfl,le_rfl⟩,hx.2 j⟩
  obtain ⟨v,hv⟩ := tuSectionForRowSpaces_aux_sheetPasses h (fun _ ↦ le_rfl) hx.1 pass
  refine ⟨v, ?_⟩
  rw [join]
  exact funext fun i ↦ le_antisymm (hv i).2 (hv i).1

theorem tuSectionForRowSpaces_aux_sheetUnique {x : Fin n → ℝ} {p p' : Vertex F → ℝ}
    (hp : (sheetAtlas h).Realizes x p) (hp' : (sheetAtlas h).Realizes x p') : p = p' := by
  obtain ⟨v,hv⟩ := tuSectionForRowSpaces_aux_sheetVector h hp
  obtain ⟨w,hw⟩ := tuSectionForRowSpaces_aux_sheetVector h hp'
  have inj : Function.Injective (realMatrix (stack F.P F.M))ᵀ.mulVec :=
    mulVec_injective_iff.mpr (realFull (tuSectionForRowSpaces_aux_sheetFull h))
  have eq := inj (hv.trans hw.symm)
  have same (i) : p (some (i,false)) = p' (some (i,false)) :=
    (Fin.append_left _ v i).symm.trans ((congrFun eq (i.castAdd _)).trans (Fin.append_left _ w i))
  funext j
  rcases j with _ | ⟨i,_ | _⟩
  · exact (zero (F := F) hp.1).trans (zero (F := F) hp'.1).symm
  · exact same i
  exact (hp.1 (some (i,false))).trans ((congrArg Neg.neg (same i)).trans
    (hp'.1 (some (i,false))).symm)

theorem tuSectionForRowSpaces_aux_sheetLattice (l u : Fin n → ℤ) (p : Vertex F → ℝ) (box : ∀ i, l i ≤ u i)
    (odd : (sheetAtlas h).Odd p) (int : (sheetAtlas h).Integral p)
    (pass : (sheetAtlas h).Passes (realGain l) (realGain u) p) :
    ∃ x : Fin n → ℤ, (∀ i, l i ≤ x i ∧ x i ≤ u i) ∧ (sheetAtlas h).Realizes (realGain x) p := by
  obtain ⟨v,hv⟩ := tuSectionForRowSpaces_aux_sheetPasses h (fun i ↦ Int.cast_le.mpr (box i)) odd pass
  choose a ha using fun i ↦ int (some (i,false))
  let b := F.Pᵀ *ᵥ a
  have hb : shift F p = realGain b := by
    have ec : coord F p = realGain a := funext ha
    rw [shift,ec]
    exact real_image F.Pᵀ a
  have bx : Inside (realGain (l - b)) (realGain (u - b)) ((realMatrix F.M)ᵀ *ᵥ v) := by
    rw [hb] at hv
    intro i
    have bd := hv i
    simp only [realGain, Pi.sub_apply,Int.cast_sub,Pi.add_apply] at bd ⊢
    constructor <;> linarith
  have rank : LinearIndependent ℚ (overQ F.M).row :=
    h.independent.comp Sum.inr Sum.inr_injective
  obtain ⟨y,hy,w,hw⟩ := roundImage rank h.tu v _ _ bx
  refine ⟨b + y,fun i ↦ ?_,?_⟩
  · have bd := hy i
    simp only [Pi.sub_apply,Pi.add_apply] at bd ⊢
    omega
  have res := tuSectionForRowSpaces_aux_sheetRealizes h odd w
  rw [hb,hw] at res
  rwa [show realGain (b+y) = realGain b + realGain y by ext; simp [realGain]]

theorem tuSectionForRowSpaces_aux_sheetValid : (sheetAtlas h).Valid where
  toLocal := tuSectionForRowSpaces_aux_sheetLocalTests h
  unique _ _ _ hp hq := tuSectionForRowSpaces_aux_sheetUnique h hp hq
  lift _ _ _ box odd pass := by
    obtain ⟨v,hv⟩ := tuSectionForRowSpaces_aux_sheetPasses h box odd pass
    exact ⟨_,hv,tuSectionForRowSpaces_aux_sheetRealizes h odd v⟩
  lattice := tuSectionForRowSpaces_aux_sheetLattice h

theorem tuSectionForRowSpaces_aux_sheetExistsRealized (x : Fin n → ℝ) :
    (∃ v, (realMatrix (stack F.P F.M))ᵀ *ᵥ v = x) ↔ ∃ p, (sheetAtlas h).Realizes x p := by
  constructor
  · rintro ⟨v,rfl⟩
    let a := v ∘ Fin.castAdd F.f
    let p : Vertex F → ℝ := fun u ↦ match u with
      | none => 0
      | some (i,b) => if b then -a i else a i
    have odd : (sheetAtlas h).Odd p := by
      rintro (_ | ⟨i,_ | _⟩) <;> simp [p,sheetAtlas,mirror,rev]
    rw [split]
    exact ⟨p,tuSectionForRowSpaces_aux_sheetRealizes h odd (v ∘ Fin.natAdd F.t)⟩
  rintro ⟨p,hp⟩
  obtain ⟨v,hv⟩ := tuSectionForRowSpaces_aux_sheetVector h hp
  exact ⟨_,hv⟩

end

theorem tuSectionForRowSpaces_aux_display {n q : ℕ} {F : Terminals.Frame n} (h : Coherent F q) :
    views q none n (Binary.dual F.space) := by
  obtain ⟨k,U,eq,ker⟩ := dualMatrix (tuSectionForRowSpaces_aux_sheetFull h)
  refine ⟨k,U,sheetAtlas h,?_,tuSectionForRowSpaces_aux_sheetValid h,fun x _ ↦ (ker x).trans (tuSectionForRowSpaces_aux_sheetExistsRealized h x),tuSectionForRowSpaces_aux_sheetPack F h,
    fun _ he ↦ by cases he⟩
  rw [eq,Complement.stack_space,sup_comm]
  rfl

theorem tuSectionForRowSpaces_aux_copied_view {n q m k : ℕ} {F : Terminals.Frame m} (h : Coherent F q)
    {T : Matrix (Fin k) (Fin m) ℤ} (ht : Cap.rowSpace T = Binary.dual F.space)
    {π : Fin n → Fin m} {τ : Fin n → ℤ} (unit : ∀ i, |τ i| = 1) :
    Fits (views q none) (copied T π τ) :=
  pull_none (U := T) (by rw [Fits,ht]; exact tuSectionForRowSpaces_aux_display h) π τ unit

end GroupOptimization.DeltaModularIP.Shared.tuSectionForRowSpaces_aux_Proof.Sheet

namespace GroupOptimization.DeltaModularIP.Shared.tuSectionForRowSpaces_aux_Proof.Sheet

open Gain Terrain Matrix Finset
open private castKernel truncError from GroupOptimization.DeltaModularIP.Shared.Terrain.FarmRound
open private pull valid realizes presents from GroupOptimization.DeltaModularIP.Shared.Terrain.SortedScore

variable {n k c q : ℕ} {U : Matrix (Fin k) (Fin n) ℤ} {D : Atlas n} {J : Finset (Fin n)}

private theorem tuSectionForRowSpaces_aux_truncate_test (z b : Fin n → ℤ) (hb : ∀ i, 0 ≤ b i)
    {x : Fin n → ℝ} (box : Inside 0 (realGain b) x) {a d : ℝ}
    (value : realGain z ⬝ᵥ x = a-d) :
    Achieves z (realGain 0) (realGain b) ((truncate a : ℝ) - truncate d) := by
  obtain ⟨L,V,range⟩ := reading_interval z 0 b hb
  have zero : (L : ℝ) ≤ 0 ∧ 0 ≤ (V : ℝ) := by
    refine (range 0).mp ⟨0,?_,by simp⟩
    intro i
    simp [realGain,hb i]
  have orig : Achieves z (realGain 0) (realGain b) (a-d) := by
    refine ⟨x,fun i => ?_,value⟩
    simpa [realGain] using box i
  obtain ⟨lo,hi⟩ := (range _).mp orig
  refine (range _).mpr ⟨?_,truncate_diff zero.2 hi⟩
  have low := truncate_diff (k := -L) (by push_cast; linarith [zero.1])
    (show d - a ≤ ((-L : ℤ) : ℝ) by push_cast; linarith)
  rw [Int.cast_neg] at low
  linarith

private theorem tuSectionForRowSpaces_aux_positive (ok : D.Valid) (rep : D.Presents U univ)
    (lim : PackLimit U J c) {x : Fin n → ℝ} {p : D.V → ℝ}
    (supp : On J x) (box : Inside 0 1 x) (hx : D.Realizes x p) (v : D.V) :
    |p v| ≤ (c : ℝ) + 1 := by
  let b := fun i => if i ∈ J then (1:ℤ) else 0
  have hb (i) : 0 ≤ b i := by unfold b; split <;> simp
  have bx : Inside 0 (realGain b) x := by
    intro i
    by_cases hi : i ∈ J
    · simpa [realGain,b,hi] using box i
    · simp [realGain,b,hi,supp i hi]
  let t := fun v => (truncate (p v) : ℝ)
  have odd : D.Odd t := by
    intro v
    simp [t,hx.1 v,truncate_neg]
  have tests : D.Passes (realGain 0) (realGain b) t :=
    fun j => tuSectionForRowSpaces_aux_truncate_test (D.z j) b hb bx (a := p (D.left j)) (d := p (D.right j)) (hx.2 j)
  obtain ⟨y,inside,hy⟩ := ok.lattice 0 b t hb odd (fun _ => ⟨_,rfl⟩) tests
  have bits (i) : y i = 0 ∨ y i = 1 := by
    have h : 0 ≤ y i ∧ y i ≤ b i := inside i
    have he : b i ≤ 1 := by unfold b; split <;> simp
    omega
  obtain ⟨f,words,load⟩ := Terrain.layers D ok y t bits hy (fun j => ⟨_,rfl⟩)
    v (truncate (p v)).natAbs (by simp [t])
  have size : (truncate (p v)).natAbs ≤ c := by
    apply lim _ f
    · intro j
      obtain ⟨bin,nz,reads⟩ := words j
      have on : On univ (realGain (f j)) := fun i hi => (hi (mem_univ _)).elim
      refine ⟨?_,bin,(castKernel U _).mp ((rep _ on).mpr reads),nz⟩
      intro i hi
      have zero : y i ≤ 0 := by simpa [b,hi] using (inside i).2
      have le := single_le_sum (f := fun j => f j i) (fun j _ =>
        show 0 ≤ f j i by have := (words j).1 i; omega) (mem_univ j)
      exact le_antisymm (le.trans ((load i).trans zero)) (by have := bin i; omega)
    intro i
    apply (load i).trans
    rcases bits i with e|e <;> simp [e]
  have le : |(truncate (p v) : ℝ)| ≤ (c : ℝ) := by
    simpa using (show ((truncate (p v)).natAbs : ℝ) ≤ (c : ℝ) from Nat.cast_le.mpr size)
  exact (truncError _).trans (add_le_add_left le _)

private theorem tuSectionForRowSpaces_aux_bound (ok : D.Valid) (rep : D.Presents U univ)
    (one : U *ᵥ (fun i => if i ∈ J then 1 else 0) = 0) (lim : PackLimit U J c) :
    D.Bounded J (2*c+2) := by
  intro x p supp box hx v
  let b := fun i => if i ∈ J then (1:ℤ) else 0
  have ker : realMatrix U *ᵥ realGain b = 0 := (castKernel U _).mpr one
  obtain ⟨q,hq⟩ := (rep _ (fun i hi => (hi (mem_univ _)).elim)).mp ker
  have both (s : ℝ) (hs : |s| = 1) : |(q v + s * p v)/2| ≤ (c : ℝ)+1 := by
    let y := (1/2 : ℝ) • (realGain b + s • x)
    let t := (1/2 : ℝ) • (q + s • p)
    have by' : Inside 0 1 y := by
      intro i
      by_cases hi : i ∈ J
      · have h := abs_le.mp (show |s * x i| ≤ 1 by rw [abs_mul,hs,one_mul]; exact box i)
        simp [y,realGain,b,hi]
        constructor <;> linarith
      · simp [y,realGain,b,hi,supp i hi]
    have ht : D.Realizes y t := by
      constructor
      · intro w
        simp only [t,Pi.smul_apply,Pi.add_apply,hq.1 w,hx.1 w,smul_eq_mul]
        ring
      intro j
      unfold y
      rw [Atlas.reads,dotProduct_smul,dotProduct_add,dotProduct_smul,
        ← Atlas.reads,← Atlas.reads,hq.2 j,hx.2 j]
      simp only [t,Atlas.value,Pi.smul_apply,Pi.add_apply,smul_eq_mul]
      ring
    have sy : On J y := fun i hi => by simp [y,realGain,b,hi,supp i hi]
    have bd := tuSectionForRowSpaces_aux_positive ok rep lim sy by' ht v
    change |1/2 * (q v + s * p v)| ≤ _ at bd
    rwa [one_div,inv_mul_eq_div] at bd
  have pos := abs_le.mp (both 1 (by simp))
  have neg := abs_le.mp (both (-1) (by simp))
  rw [abs_le]
  push_cast
  constructor <;> linarith

theorem tuSectionForRowSpaces_aux_bounded {σ : Fin n → ℤ} (unit : ∀ i, |σ i| = 1)
    (fit : Fits (views q none) U) (one : U *ᵥ (fun i => if i ∈ J then 1 else 0) = 0)
    (lim : PackLimit U J c) :
    ∃ D : Atlas n, D.Valid ∧ D.Presents (signedCols U σ) J ∧ D.G.Pack univ q ∧
      D.Bounded J (2*c+2) := by
  obtain ⟨D,ok,pres,pack,_⟩ := view_of_fit fit
  refine ⟨pull D id σ,valid D id σ unit ok,
    fun x _ => presents D id σ pres x (by simp [On]),pack,?_⟩
  intro x p on box real
  apply tuSectionForRowSpaces_aux_bound ok pres one lim _ p _ _ ((realizes D id σ x p).mp real)
  · intro i hi
    simp [totals,on i hi]
  · intro i
    have hs : |(σ i : ℝ)| = 1 := by exact_mod_cast unit i
    simpa [totals,abs_mul,hs] using box i

end GroupOptimization.DeltaModularIP.Shared.tuSectionForRowSpaces_aux_Proof.Sheet

namespace GroupOptimization.DeltaModularIP.Shared.tuSectionForRowSpaces_aux_Proof.Sheet

open Gain Terrain Matrix Finset
open scoped Classical
open private off_support from GroupOptimization.DeltaModularIP.Shared.Gain.SiteConvexity

variable {J : Type} [Fintype J] [DecidableEq J] {N d : ℕ}
    {A : Matrix J (Fin N) ℤ}

private theorem tuSectionForRowSpaces_aux_denominator (h : MaxMinors A d) (F : Finset (Fin N))
    (x : Fin N → ℝ) (b : J → ℤ)
    (hx : On F x) (he : realMatrix A *ᵥ x = (fun j ↦ (b j : ℝ)))
    (ind : ∀ w : Fin N → ℝ, On F w → realMatrix A *ᵥ w = 0 → w = 0) :
    ∃ l : ℤ, l ≠ 0 ∧ l.natAbs ≤ d ∧ ∀ i, ∃ t : ℤ, (l : ℝ)*x i = t := by
  obtain ⟨I,hI,outside⟩ := BasicLift.pivot h F
  let D := A.submatrix id I
  let v := D.adjugate *ᵥ b
  have hv : D *ᵥ v = D.det • b := by
    unfold v
    rw [mulVec_mulVec,mul_adjugate,smul_mulVec,one_mulVec]
  have ex : ∃ y : Fin N → ℤ, On F y ∧ A *ᵥ y = D.det • b := by
    refine ⟨∑ i, Pi.single (I i) (v i),?_,?_⟩
    · intro j hj
      rw [Finset.sum_apply]
      apply sum_eq_zero
      intro i _
      by_cases hji : j = I i
      · subst j
        have hz : (D.adjugate *ᵥ b) i = 0 := off_support hx he (outside i hj)
        simp [v,hz]
      · exact Pi.single_eq_of_ne hji _
    · rw [← hv,mulVec_sum]
      simp_rw [mulVec_single]
      funext j
      rw [Finset.sum_apply]
      rfl
  obtain ⟨y,hy,eq⟩ := ex
  let z : Fin N → ℝ := fun i ↦ y i
  have hz : realMatrix A *ᵥ z = (D.det : ℝ) • (fun j ↦ (b j : ℝ)) := by
    funext j
    refine ((Int.castRingHom ℝ).map_mulVec A y j).symm.trans ?_
    simp [eq]
  have unique : (D.det : ℝ) • x - z = 0 := by
    refine ind _ ?_ ?_
    · intro i hi
      simp [z,hx i hi,hy i hi]
    · rw [mulVec_sub,mulVec_smul,he,hz,sub_self]
  exact ⟨D.det,hI,h.bound I,fun i ↦ ⟨y i,congrFun (sub_eq_zero.mp unique) i⟩⟩

private theorem tuSectionForRowSpaces_aux_margin (h : MaxMinors A d) (hd : 0 < d) (y : Fin N → ℝ) (b : J → ℤ)
    (box : Load y 1) (he : realMatrix A *ᵥ y = (fun j ↦ (b j : ℝ)))
    (ind : ∀ w : Fin N → ℝ, On (free y) w → realMatrix A *ᵥ w = 0 → w = 0) :
    ∀ i, y i ≠ 0 → 1/(d : ℝ) ≤ y i := by
  classical
  let z : Fin N → ℤ := fun i ↦ if y i = 1 then 1 else 0
  let u : Fin N → ℝ := fun i ↦ z i
  have hs : On (free y) (y - u) := by
    intro i hi
    by_cases e : y i = 1
    · simp [u, z, e]
    have hz : y i = 0 := by
      by_contra hn
      exact hi (mem_free.mpr ⟨lt_of_le_of_ne (box i).1 (Ne.symm hn),
        lt_of_le_of_ne (box i).2 e⟩)
    simp [u, z, hz]
  have hu : realMatrix A *ᵥ u = (fun j ↦ ((A *ᵥ z) j : ℝ)) :=
    funext fun j ↦ ((Int.castRingHom ℝ).map_mulVec A z j).symm
  have hr : realMatrix A *ᵥ (y - u) = (fun j ↦ ((b - A *ᵥ z) j : ℝ)) := by
    rw [mulVec_sub, he, hu]
    ext j
    simp
  obtain ⟨l,nz,le,clear⟩ := tuSectionForRowSpaces_aux_denominator h _ _ _ hs hr ind
  intro i hi
  obtain ⟨t,ht⟩ := clear i
  have val : (l : ℝ) * y i = ((t + l * z i : ℤ) : ℝ) := by
    rw [Int.cast_add,Int.cast_mul,← ht,Pi.sub_apply,mul_sub,sub_add_cancel]
  have nonzero : t + l*z i ≠ 0 := by
    intro eq
    rw [eq,Int.cast_zero] at val
    exact (mul_ne_zero (Int.cast_ne_zero.mpr nz) hi) val
  have low : (1:ℝ) ≤ |(l : ℝ) * y i| := by
    rw [val,← Int.cast_abs]
    exact_mod_cast (show (1:ℤ) ≤ |t+l*z i| from Int.add_one_le_of_lt (abs_pos.mpr nonzero))
  rw [abs_mul,abs_of_nonneg (box i).1] at low
  have bound : |(l : ℝ)| ≤ (d : ℝ) := by
    simpa using (Nat.cast_le.mpr le : (l.natAbs : ℝ) ≤ d)
  apply (div_le_iff₀ (by positivity : 0 < (d : ℝ))).mpr
  rw [mul_comm]
  exact low.trans (mul_le_mul_of_nonneg_right bound (box i).1)

theorem tuSectionForRowSpaces_aux_move {h r m : ℕ} (hd : 0 < d) {T : Matrix (Fin h) (Fin N) ℤ}
    {W : Matrix (Fin r) (Fin N) ℤ} (bound : MaxMinors (fromRows T W) d)
    (F S : Finset (Fin N)) (x : Fin N → ℝ) (p : Fin r → ℤ)
    (hx : On F x) (box : Load x 1)
    (ker : realMatrix T *ᵥ x = 0) (gain : realMatrix W *ᵥ x = (m : ℝ) • realGain p)
    (small : ∑ i ∈ S, x i < 1/(d : ℝ)) :
    ∃ y, On (F \ S) y ∧ Load y 1 ∧ realMatrix T *ᵥ y = 0 ∧
      realMatrix W *ᵥ y = (m : ℝ) • realGain p ∧ ∀ i, y i ≠ 0 → 1/(d : ℝ) ≤ y i := by
  obtain ⟨y,hy,hybox,eq,le,ind⟩ := vertex (fromRows T W) F S x hx box
  have read := eq.trans (stacked_reading ker gain)
  have gap := tuSectionForRowSpaces_aux_margin bound hd y _ hybox read ind
  obtain ⟨yt,yw⟩ := split_reading read
  refine ⟨y,?_,hybox,yt,yw,gap⟩
  intro i hi
  by_cases live : i ∈ F
  · have hit : i ∈ S := Classical.byContradiction fun miss ↦ hi (mem_sdiff.mpr ⟨live,miss⟩)
    by_contra nz
    exact small.not_ge ((gap i nz).trans
      ((single_le_sum (f := y) (fun j _ ↦ (hybox j).1) hit).trans le))
  exact hy i live

end GroupOptimization.DeltaModularIP.Shared.tuSectionForRowSpaces_aux_Proof.Sheet

namespace GroupOptimization.DeltaModularIP.Shared.tuSectionForRowSpaces_aux_Proof.Sheet

open Gain Terrain Finset Matrix Module
open scoped Classical

variable {t r : ℕ}

private theorem tuSectionForRowSpaces_aux_diagonal (f : Fin t → (Fin r → ℝ) →ₗ[ℝ] ℝ) (e : Fin t → Fin r → ℝ)
    {B : ℝ} (hb : 0 ≤ B) (row : ∀ i, ∑ j, |f i (e j)| ≤ B) :
    ∑ i, |f i (e i)| ≤ (r : ℝ)*B := by
  obtain ⟨ι,k,inj,span,ind⟩ := exists_linearIndependent' ℝ f
  let _ : Finite ι := Finite.of_injective k inj
  let _ := Fintype.ofFinite ι
  have rank : Fintype.card ι ≤ r := by
    simpa [finrank_linearMap_self,finrank_pi] using ind.fintype_card_le_finrank
  let L : (ι → ℝ) →ₗ[ℝ] ((Fin r → ℝ) →ₗ[ℝ] ℝ) :=
    { toFun := fun h ↦ ∑ j, h j • f (k j)
      map_add' := by intros; simp [add_smul,sum_add_distrib]
      map_smul' := by intros; simp [smul_sum,mul_smul] }
  have coord (i) : ∃ h, L h = f i := by
    have mem : f i ∈ Submodule.span ℝ (Set.range (f ∘ k)) := by
      rw [span]
      exact Submodule.subset_span ⟨_,rfl⟩
    exact (Submodule.mem_span_range_iff_exists_fun _).mp mem
  choose h repr using coord
  let M (g : ι → Fin t) : Matrix ι ι ℝ := of (h ∘ g)
  have iden : M k = 1 := by
    ext i j
    have zero : L (h (k i) - (1 : Matrix ι ι ℝ) i) = 0 := by
      rw [map_sub,repr]
      simp [L,Matrix.one_apply]
    exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp ind _ zero j)
  obtain ⟨g,_,best⟩ := exists_max_image univ (fun g ↦ |(M g).det|) ⟨k,mem_univ _⟩
  have pos : 0 < |(M g).det| := by
    apply lt_of_lt_of_le _ (best k (mem_univ _))
    simp [iden]
  have basis := linearIndependent_rows_of_det_ne_zero (abs_pos.mp pos)
  have gen : Submodule.span ℝ (Set.range (M g).row) = ⊤ :=
    basis.span_eq_top_of_card_eq_finrank' (by simp)
  have major (i) : |f i (e i)| ≤ ∑ j, |f (g j) (e i)| := by
    have mem : h i ∈ Submodule.span ℝ (Set.range (M g).row) := by rw [gen]; trivial
    obtain ⟨c,eq⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp mem
    change ∑ j, c j • h (g j) = h i at eq
    have co (j) : |c j| ≤ 1 := by
      have changed : M (Function.update g j i) = (M g).updateRow j (h i) := by
        ext a b
        by_cases same : a = j
        · subst a
          simp [M]
        simp [M,same,Function.update_of_ne,updateRow_ne]
      have det := (M g).det_updateRow_sum j c
      change ((M g).updateRow j (∑ l, c l • h (g l))).det = c j • (M g).det at det
      rw [eq,← changed,smul_eq_mul] at det
      have mx := best (Function.update g j i) (mem_univ _)
      rw [det,abs_mul] at mx
      exact (mul_le_mul_iff_left₀ pos).mp (by rwa [one_mul])
    have val := congrArg L eq
    rw [map_sum,repr] at val
    simp only [map_smul,repr] at val
    rw [← val,LinearMap.sum_apply]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ ↦ ?_)
    rw [LinearMap.smul_apply,smul_eq_mul,abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (co j)
  apply (sum_le_sum (fun i _ ↦ major i)).trans
  rw [sum_comm]
  apply (sum_le_sum (fun j _ ↦ row (g j))).trans
  simpa using mul_le_mul_of_nonneg_right (Nat.cast_le.mpr rank : (Fintype.card ι : ℝ) ≤ r) hb

theorem tuSectionForRowSpaces_aux_retain {N h b : ℕ} {δ H : ℝ} (pos : 0 < δ) (small : δ ≤ 1/2)
    (large : 1 ≤ H) (enough : (r : ℝ)*(1 + (b : ℝ)*H) < (t : ℝ)*δ)
    (T : Matrix (Fin h) (Fin N) ℤ) (W : Matrix (Fin r) (Fin N) ℤ)
    (F : Finset (Fin N)) (S A : Fin t → Finset (Fin N))
    (overlap : Overlap A b) (fix : ∀ i, Modify T F (S i) (A i) δ H)
    (z : Fin N → ℝ) (supp : On F z) (box : ∀ i ∈ F, 2*δ ≤ z i ∧ z i ≤ 1/2)
    (ker : realMatrix T *ᵥ z = 0) :
    ∃ i y, On (S i) y ∧ Load y H ∧ realMatrix T *ᵥ y = 0 ∧
      realMatrix W *ᵥ y = realMatrix W *ᵥ z := by
  have hH : 0 ≤ H := zero_le_one.trans large
  by_contra fail
  choose f e err bound strict using fun i ↦
    forceOne T W pos small large (fix i) supp box ker (fun v ↦ fail ⟨i,v⟩)
  have rows (i) : ∑ j, |f i (realMatrix W *ᵥ e j)| ≤ 1 + (b : ℝ)*H :=
    smallError T F A H hH overlap e err ((f i).comp (realMatrix W).mulVecLin) (bound i)
  have le := tuSectionForRowSpaces_aux_diagonal f (fun j ↦ realMatrix W *ᵥ e j) (by positivity) rows
  have lo : ∑ _i : Fin t, δ ≤ ∑ i, |f i (realMatrix W *ᵥ e i)| :=
    sum_le_sum fun i _ ↦ (strict i).le.trans (le_abs_self _)
  exact enough.not_ge (by simpa using lo.trans le)

end GroupOptimization.DeltaModularIP.Shared.tuSectionForRowSpaces_aux_Proof.Sheet

namespace GroupOptimization.DeltaModularIP.Shared.tuSectionForRowSpaces_aux_Proof.Sheet

open Gain Terrain Matrix Finset
open scoped Classical
open private query rescaled from GroupOptimization.DeltaModularIP.Shared.Terrain.SortedScore

variable {N h k n r t d a c q base m : ℕ} {H ε δ : ℝ}
    {U : Matrix (Fin k) (Fin n) ℤ} {T : Matrix (Fin h) (Fin N) ℤ}
    {W : Matrix (Fin r) (Fin N) ℤ} {e : Fin n → Fin N}

private theorem tuSectionForRowSpaces_aux_pin_cost (hd : 0 < d) (big : d*c < base) (S : Finset (Fin N)) (size : S.card ≤ c)
    (x : Fin N → ℝ) (box : Load x 1) :
    ∑ i ∈ S, ((base : ℝ)⁻¹ • x) i < 1/(d : ℝ) := by
  have hb : 0 < (base : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd' : 0 < (d : ℝ) := by positivity
  have small : (S.card : ℝ)*(d : ℝ) < base := by
    exact_mod_cast (Nat.mul_le_mul_right d size).trans_lt (by rwa [Nat.mul_comm])
  refine lt_of_le_of_lt (sum_le_sum (s := S) (g := fun _ ↦ (base : ℝ)⁻¹) fun i _ ↦
    mul_le_of_le_one_right (inv_nonneg.mpr hb.le) (box i).2) ?_
  rw [sum_const,nsmul_eq_mul,← div_eq_mul_inv,div_lt_div_iff₀ hb hd',one_mul]
  exact small

theorem tuSectionForRowSpaces_aux_solve (hd : 0 < d) (big : d*c < base) (hm : 0 < m) (hε : 0 ≤ ε)
    (budget : H ≤ ε*((m : ℝ)/2)) (large : 1 ≤ H)
    (pos : 0 < δ) (small : δ ≤ 1/2) (margin : 2*δ ≤ (1/(d : ℝ))/2)
    (enough : (r : ℝ)*(1+(a : ℝ)*H) < (t : ℝ)*δ)
    (comp : Component T U e) (bound : MaxMinors (fromRows T W) d)
    (p : Fin r → ℤ) {J : Finset (Fin n)} (scheme : Scheme U t a c δ H q J)
    {x : Fin N → ℝ} (old : On J (x ∘ e)) (box : Load x 1) (ker : realMatrix T *ᵥ x = 0)
    (gain : realMatrix W *ᵥ x = ((m*base^q : ℕ) : ℝ) • realGain p)
    (gap : ∀ i, x i ≠ 0 → 1/(d : ℝ) ≤ x i) :
    ∃ y, Leveled T W p ε y ∧ Within y x ∧ Roundable U (y ∘ e) := by
  have hb : 0 < base := by omega
  have hb' : 0 < (base : ℝ) := by positivity
  induction q using Nat.strong_induction_on generalizing J x with
  | ind j ih =>
    let F := univ.filter fun v ↦ x v ≠ 0
    have supp : On F x := fun v hv ↦ by simpa [F] using hv
    have allowed : positions e F ⊆ J := by
      intro i hi
      by_contra miss
      exact (mem_filter.mp (mem_filter.mp hi).2).2 (old i miss)
    rcases query scheme allowed with options | ⟨l,Z,eq,size,next⟩
    · obtain ⟨S,A,overlap,mods,round⟩ := globalOptions T U e F _ _ comp pos large options
      let z := (1/2 : ℝ) • x
      have inside (v) (hv : v ∈ F) : 2*δ ≤ z v ∧ z v ≤ 1/2 := by
        change 2*δ ≤ 1/2*x v ∧ 1/2*x v ≤ 1/2
        have low := gap v (mem_filter.mp hv).2
        constructor <;> linarith [(box v).2]
      have onF : On F z := fun i hi ↦ by simp [z,supp i hi]
      have zero : realMatrix T *ᵥ z = 0 := by simp [z,mulVec_smul,ker]
      obtain ⟨i,y,onS,load,yt,yw⟩ := tuSectionForRowSpaces_aux_retain pos small large enough T W F S A
        overlap mods z onF inside zero
      let M := ((m*base^j : ℕ) : ℝ)/2
      have positive : 0 < M := by unfold M; positivity
      have cost : H ≤ ε*M := by
        apply budget.trans
        apply mul_le_mul_of_nonneg_left _ hε
        exact div_le_div_of_nonneg_right (Nat.cast_le.mpr
          (Nat.le_mul_of_pos_right _ (pow_pos hb j))) (by norm_num)
      have value : realMatrix W *ᵥ y = M • realGain p := by
        rw [yw]
        unfold z M
        rw [mulVec_smul,gain,smul_smul,one_div,inv_mul_eq_div]
      refine ⟨_,rescaled positive cost load yt value,?_,round i _ ?_⟩
      · intro v hv
        have off : v ∉ F := fun mem ↦ (mem_filter.mp mem).2 hv
        simp [onS v (fun mem ↦ off ((mods i).1 mem))]
      intro v hv
      simp [onS v hv]
    let z := (base : ℝ)⁻¹ • x
    have onF : On F z := fun i hi ↦ by simp [z,supp i hi]
    have unit : Load z 1 := by
      intro v
      rw [show z v = (base : ℝ)⁻¹*x v from rfl,inv_mul_eq_div]
      refine ⟨div_nonneg (box v).1 hb'.le,(div_le_iff₀ hb').mpr ?_⟩
      rw [one_mul]
      exact (box v).2.trans (by exact_mod_cast hb)
    have zero : realMatrix T *ᵥ z = 0 := by simp [z,mulVec_smul,ker]
    have value : realMatrix W *ᵥ z = ((m*base^l : ℕ) : ℝ) • realGain p := by
      unfold z
      rw [mulVec_smul,gain,eq,pow_succ,← mul_assoc,Nat.cast_mul,mul_comm _ (base : ℝ),
        mul_smul,inv_smul_smul₀ hb'.ne']
    obtain ⟨y,hy,low,yt,yw,margin'⟩ := tuSectionForRowSpaces_aux_move hd bound F (Z.image e) z p onF unit zero value
      (tuSectionForRowSpaces_aux_pin_cost hd big _ (card_image_le.trans size) x box)
    have localY : On (positions e F \ Z) (y ∘ e) := by
      intro i hi
      apply hy
      intro mem
      obtain ⟨live,free⟩ := mem_sdiff.mp mem
      exact hi (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,live⟩,
        fun hit ↦ free (mem_image_of_mem e hit)⟩)
    obtain ⟨w,final,within,round⟩ := ih l (by omega) next localY low yt yw margin'
    refine ⟨w,final,fun v hv ↦ within v (hy v ?_),round⟩
    exact fun mem ↦ (mem_filter.mp (mem_sdiff.mp mem).1).2 hv

end GroupOptimization.DeltaModularIP.Shared.tuSectionForRowSpaces_aux_Proof.Sheet

namespace GroupOptimization.DeltaModularIP.Shared.tuSectionForRowSpaces_aux_Proof

open Gain Terrain Matrix Finset
open scoped Classical
open private regularSupport from GroupOptimization.DeltaModularIP.Shared.Terrain.HeightDisplay

namespace Sheet

variable {N h k n r c d q : ℕ} {U : Matrix (Fin k) (Fin n) ℤ}
    {T : Matrix (Fin h) (Fin N) ℤ} {W : Matrix (Fin r) (Fin N) ℤ} {e : Fin n → Fin N}

private theorem tuSectionForRowSpaces_aux_selected (hd : 0 < d) (hc : 0 < c)
    {J : Finset (Fin n)} (D : Atlas n) (ok : D.Valid) (rep : D.Presents U J)
    (pack : D.G.Pack univ q) (height : D.Bounded J (2*c+2))
    (comp : Component T U e) (bound : MaxMinors (fromRows T W) d)
    {η : ℝ} (x : Fin N → ℝ) (p : Fin r → ℤ) (pos : 0 < η)
    (small : η ≤ 1 / (sectionFactor r d c q : ℝ)) (old : On J (x ∘ e))
    (lev : Leveled T W p η x) :
    ∃ y, Leveled T W p (sectionFactor r d c q * η) y ∧ Within y x ∧ Roundable U (y ∘ e) := by
  let H := 2*c+2
  let H₀ := sectionHeight c
  let R := sectionRadius d c
  let a := (8*q+1)*(2*R+3)
  let t := sectionTrials r d c q
  let P := 64*H₀*t
  let b := 1 + 64*d*H₀*t
  let δ := 1 / (4*(d : ℝ))
  have ht : 0 < t := by unfold t sectionTrials; omega
  have ha : 0 < a := by unfold a; positivity
  have gap : H+1 ≤ H₀ := by unfold H H₀ sectionHeight; omega
  have hH : 0 < H₀ := by omega
  have hb : 0 < b := by unfold b; omega
  have big : d*P < b := by
    unfold P b
    rw [show d*(64*H₀*t) = 64*d*H₀*t by ring]
    omega
  have pin : 32*t*(2*H) ≤ P := by
    unfold P
    rw [show 32*t*(2*H) = 64*H*t by ring]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
  have hδ : 0 < δ := by unfold δ; positivity
  have lo : δ ≤ 1/2 := by
    have hd' : 1 ≤ (d : ℝ) := by exact_mod_cast hd
    exact one_div_le_one_div_of_le (by norm_num) (show (2:ℝ) ≤ 4*d by linarith)
  have matchMargin : 2*δ ≤ (1/(d : ℝ))/2 := by
    unfold δ
    field_simp
    norm_num
  have enough : (r : ℝ)*(1+(a : ℝ)*room H) < (t : ℝ)*δ := by
    have eq : t = 1+8*d*H₀*r*a := by
      unfold t sectionTrials a R H₀
      ring
    rw [eq]
    exact tuSectionForRowSpaces_aux_trial_bound hd ha gap
  have scheme : Scheme U t a P δ (room H) q J :=
    tuSectionForRowSpaces_aux_choices ht hδ (tuSectionForRowSpaces_aux_radius_bound (show H ≤ sectionHeight c by change H ≤ H₀; omega))
      le_rfl pin D ok rep height pack
  obtain ⟨m,hm,scale,budget⟩ := tuSectionForRowSpaces_aux_multiple (q := q) hH hb pos small
  have cost : room H ≤ sectionFactor r d c q * η * ((m : ℝ)/2) :=
    (le_trans (by linarith : room H ≤ room H + 1) (tuSectionForRowSpaces_aux_room_bound gap)).trans budget
  let L := m*b^q
  let F := univ.filter fun v ↦ x v ≠ 0
  let z := (L : ℝ) • x
  have onF : On F z := by
    intro v hv
    have zero : x v = 0 := by simpa [F] using hv
    simp [z,zero]
  obtain ⟨box,ker,gain⟩ := lev
  have unit : Load z 1 := by
    intro i
    exact ⟨mul_nonneg (Nat.cast_nonneg _) (box i).1,
      (mul_le_mul_of_nonneg_left (box i).2 (Nat.cast_nonneg _)).trans scale⟩
  have eq : realMatrix T *ᵥ z = 0 := by simp [z,mulVec_smul,ker]
  have val : realMatrix W *ᵥ z = (L : ℝ) • realGain p := by simp [z,mulVec_smul,gain]
  obtain ⟨v,onV,load,vt,vw,margin⟩ := tuSectionForRowSpaces_aux_move hd bound F ∅ z p onF unit eq val (by simp; positivity)
  have inside : Within v x := by
    intro i hi
    apply onV
    exact fun mem ↦ (mem_filter.mp (mem_sdiff.mp mem).1).2 hi
  have supp : On J (v ∘ e) := fun i hi ↦ inside _ (old i hi)
  obtain ⟨y,final,within,regular⟩ := tuSectionForRowSpaces_aux_solve hd big hm (by positivity) cost
    (by unfold room; simp) hδ lo matchMargin enough comp bound p scheme supp load vt vw margin
  exact ⟨y,final,fun i hi ↦ within i (inside i hi),regular⟩

theorem tuSectionForRowSpaces_aux_selection (hd : 0 < d) (hc : 0 < c)
    {J : Finset (Fin n)} (D : Atlas n) (ok : D.Valid) (rep : D.Presents U J)
    (pack : D.G.Pack univ q) (height : D.Bounded J (2*c+2))
    (comp : Component T U e) (bound : MaxMinors (fromRows T W) d)
    {η : ℝ} (x : Fin N → ℝ) (p : Fin r → ℤ) (pos : 0 ≤ η)
    (small : η ≤ 1 / (sectionFactor r d c q : ℝ)) (old : On J (x ∘ e))
    (lev : Leveled T W p η x) :
    ∃ y, Within y x ∧ Leveled T W p (sectionFactor r d c q * η) y ∧
      HasTUBasis (Binary.dual (Cap.rowSpace (restrictCols
        (positions e (univ.filter (fun j => y j ≠ 0))) U))) := by
  have ex : ∃ y, Leveled T W p (sectionFactor r d c q * η) y ∧ Within y x ∧
      Roundable U (y ∘ e) := by
    rcases pos.eq_or_lt with zero | strict
    · subst η
      refine ⟨x,by simpa using lev,fun _ eq ↦ eq,?_⟩
      intro z inside _
      have hz : z = 0 := funext fun i ↦ inside i (le_antisymm (lev.1 _).2 (lev.1 _).1)
      exact ⟨0,mulVec_zero _,by simp [hz]⟩
    exact tuSectionForRowSpaces_aux_selected hd hc D ok rep pack height comp bound x p strict small old lev
  obtain ⟨y,final,within,regular⟩ := ex
  refine ⟨y,within,final,hasTUBasis_of_rho_eq_one ?_⟩
  rw [Cap.rho_dual]
  apply le_antisymm _ (Cap.rho_pos _)
  exact regularSupport regular _ (fun i hi ↦ (mem_filter.mp (mem_filter.mp hi).2).2)

end Sheet

theorem tuSectionForRowSpaces_aux_sectionSelection : SectionSelection := by
  intro r d c q hd hc m n N h k A ha T ht π τ unit V J one lim σ signs U B W e
    comp bound η x p pos small old lev
  obtain ⟨D,ok,rep,pack,height⟩ :=
    Sheet.tuSectionForRowSpaces_aux_bounded signs (Sheet.tuSectionForRowSpaces_aux_copied_view ha ht (π := π) unit) one lim
  exact Sheet.tuSectionForRowSpaces_aux_selection hd hc D ok rep pack height comp bound x p pos small old lev

end GroupOptimization.DeltaModularIP.Shared.tuSectionForRowSpaces_aux_Proof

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

namespace minorBoundOfSystem_aux_Proof

open Shared Shared.Gain Finset

variable {S : TUBlocks n} {r : ℕ}

theorem minorBoundOfSystem_aux_private (hS : SignedCycles.System S) : TU S.M := by
  choose a ha using hS.1.2.2
  have aux (B : Finset (Fin S.t)) (J : Type) (f : J → Fin n)
      (hf : ∀ j, ∃ i ∈ B, f j ∈ S.part i) : TU (S.M.submatrix id f) := by
    induction B using Finset.induction_on generalizing J with
    | empty =>
      have : IsEmpty J := ⟨fun j ↦ by simpa using hf j⟩
      exact Matrix.emptyCols_isTotallyUnimodular _
    | @insert i B hi ih =>
      let K := {j // f j ∉ S.part i}
      have hk : TU (S.M.submatrix id (fun j : K ↦ f j.val)) := by
        apply ih
        intro j
        obtain ⟨l, hl, hj⟩ := hf j.val
        exact ⟨l, (mem_insert.mp hl).resolve_left (by rintro rfl; exact j.property hj), hj⟩
      let rows := fun l ↦ if a l = i then Sum.inl l else Sum.inr l
      let cols : J → ↥(S.part i) ⊕ K := fun j ↦
        if hj : f j ∈ S.part i then Sum.inl ⟨f j, hj⟩ else Sum.inr ⟨j, hj⟩
      have eq : S.M.submatrix id f =
          (fromBlocks (S.block i) 0 0 (S.M.submatrix id (fun j : K ↦ f j.val))).submatrix rows cols := by
        ext l j
        simp only [rows, cols, submatrix_apply, id_eq]
        split <;> split
        · rfl
        · rename_i h h'
          exact ha l _ (by rwa [h])
        · rename_i h h'
          exact ha l _ (fun hl ↦ Finset.disjoint_left.mp (hS.1.2.1 h) hl h')
        · rfl
      rw [eq]
      exact (Polyhedra.tu_block_diagonal (hS.1.1 i).2 hk).submatrix rows cols
  simpa using aux univ (Fin n) id (fun j ↦ by
    obtain ⟨i, hi⟩ := hS.2.1 j
    exact ⟨i, mem_univ _, hi⟩)

def minorBoundOfSystem_aux_pad {R : Type} [Zero R] (B : Finset (Fin n)) (x : B → R) :
    Fin n → R := fun j ↦ if h : j ∈ B then x ⟨j, h⟩ else 0

theorem minorBoundOfSystem_aux_restrict {R : Type} [CommRing R]
    (A : Matrix (Fin r) (Fin n) R) (B : Finset (Fin n)) (x : B → R) :
    A *ᵥ minorBoundOfSystem_aux_pad B x = A.submatrix id Subtype.val *ᵥ x := by
  funext i
  simp only [mulVec, dotProduct, submatrix_apply, id_eq, minorBoundOfSystem_aux_pad,
    univ_eq_attach, sum_attach_eq_sum_dite]
  apply sum_congr rfl
  intro j _
  split <;> simp

theorem minorBoundOfSystem_aux_local (hS : SignedCycles.System S) {z : Fin n → ℤ}
    (cz : Circuits.Circuit (Circuits.null S.M) z) :
    ∃ (i : Fin S.t) (y : S.part i → ℤ), Circuit (kernel (S.block i)) y ∧
      S.P *ᵥ z = S.coupling i *ᵥ y ∧ z = minorBoundOfSystem_aux_pad (S.part i) y := by
  have nz : z ≠ 0 := mt Circuits.realVec_eq_zero.mpr cz.elementary.ne
  obtain ⟨j, hj⟩ := Function.ne_iff.mp nz
  obtain ⟨i, hi⟩ := hS.2.1 j
  let B := S.part i
  let y := fun j : B ↦ z j.val
  let w := minorBoundOfSystem_aux_pad B y
  have agree (l) (hl : l ∈ B) : w l = z l := by simp [w, minorBoundOfSystem_aux_pad, hl, y]
  have vanish (l) (hl : l ∉ B) : w l = 0 := by simp [w, minorBoundOfSystem_aux_pad, hl]
  have ker : S.M *ᵥ z = 0 := Circuits.mem_null.mp cz.elementary.mem
  have kw : S.M *ᵥ w = 0 := by
    funext l
    obtain ⟨t, ht⟩ := hS.1.2.2 l
    by_cases eq : t = i
    · subst t
      rw [← ker]
      simp only [mulVec, dotProduct]
      apply sum_congr rfl
      intro u _
      by_cases hu : u ∈ B
      · rw [agree u hu]
      · simp [ht u hu]
    simp only [mulVec, dotProduct, Pi.zero_apply]
    apply sum_eq_zero
    intro u _
    by_cases hu : u ∈ B
    · simp [ht u (fun he ↦ disjoint_left.mp (hS.1.2.1 eq) he hu)]
    · simp [vanish u hu]
  have nn : w ≠ 0 := fun hw ↦ hj ((agree j hi).symm.trans (congrFun hw j))
  have support : Function.support w = Function.support z := by
    have ne := mt Circuits.realVec_eq_zero.mp nn
    have sub : Function.support w ⊆ Function.support z := by
      intro l hl he
      by_cases h : l ∈ B
      · exact hl ((agree l h).trans he)
      exact hl (vanish l h)
    simpa only [Circuits.support_realVec] using cz.elementary.minimal _
      (Circuits.mem_null.mpr kw) ne (by simpa only [Circuits.support_realVec] using sub)
  have out (l) (hl : l ∉ B) : z l = 0 := by
    by_contra ne
    exact (show l ∈ Function.support w by rw [support]; exact ne) (vanish l hl)
  have wz : w = z := funext fun l ↦ by
    by_cases hl : l ∈ B
    · exact agree l hl
    exact (vanish l hl).trans (out l hl).symm
  have ny : y ≠ 0 := fun h ↦ hj (congrFun h ⟨j, hi⟩)
  refine ⟨i, y, ⟨ny, ?_, ?_, ?_⟩, (congrArg (S.P *ᵥ ·) wz.symm).trans
    (minorBoundOfSystem_aux_restrict S.P B y), wz.symm⟩
  · have e : S.block i *ᵥ y = 0 := (minorBoundOfSystem_aux_restrict S.M B y).symm.trans kw
    change overQ (S.block i) *ᵥ (fun l ↦ (y l : ℚ)) = 0
    have eq : (fun l ↦ ((S.block i *ᵥ y) l : ℚ)) = overQ (S.block i) *ᵥ (fun l ↦ (y l : ℚ)) :=
      funext ((Int.castRingHom ℚ).map_mulVec _ _)
    rw [← eq, e]
    ext; simp
  · apply Nat.eq_one_of_dvd_one
    rw [← cz.primitive]
    apply Finset.dvd_gcd
    intro l _
    by_cases hl : l ∈ B
    · exact Finset.gcd_dvd (f := fun j : B ↦ (y j).natAbs) (mem_univ (⟨l, hl⟩ : B))
    simp [out l hl]
  · intro v nv hv sv
    let u := minorBoundOfSystem_aux_pad B v
    let t := fun l ↦ (u l : ℝ)
    have val (l : B) : u l.val = v l := by simp [u, minorBoundOfSystem_aux_pad]
    have nu : u ≠ 0 := fun h ↦ nv (funext fun l ↦ (val l).symm.trans (congrFun h l.val))
    have nt : t ≠ 0 := by simpa [t, funext_iff] using nu
    have kt : t ∈ Circuits.null S.M := by
      have ku : overQ S.M *ᵥ u = 0 := (minorBoundOfSystem_aux_restrict _ B v).trans hv
      change realMat S.M *ᵥ t = 0
      funext l
      have h := congrArg (fun a : ℚ ↦ (a : ℝ)) (congrFun ku l)
      simpa [t, overQ, realMat, mulVec, dotProduct] using h
    have st : Function.support t = Function.support u := by ext; simp [t]
    have su : Function.support u ⊆ Function.support z := by
      intro l hl
      by_cases hm : l ∈ B
      · exact sv (show (⟨l, hm⟩ : B) ∈ Function.support v from
          fun he ↦ hl ((val ⟨l, hm⟩).trans he))
      exact absurd (by simp [u, minorBoundOfSystem_aux_pad, hm] : u l = 0) hl
    have he := cz.elementary.minimal _ kt nt (by rwa [st, Circuits.support_realVec])
    rw [st, Circuits.support_realVec] at he
    apply Set.Subset.antisymm sv
    intro l hl h
    exact (show l.val ∈ Function.support u by rw [he]; exact hl) ((val l).trans h)

theorem minorBoundOfSystem_aux_pair {l : Fin S.t} {u w : Fin S.v} {a b : ℤˣ}
    (hu : (S.Λ l).sign u = some a) (hw : (S.Λ l).sign w = some b) (ne : u ≠ w) :
    ∃ e, S.linkGraph.Joins e u w ∧ S.linkGraph.σ e = -(a * -b) := by
  rcases lt_or_gt_of_ne ne with h|h
  · let e : S.Link := ⟨.inl l, u, w, a, -b⟩
    have he : S.IsLink e := ⟨h, hu, by simpa [e] using hw⟩
    exact ⟨⟨e, he⟩, Or.inl ⟨rfl, rfl⟩, rfl⟩
  · let e' : S.Link := ⟨.inl l, w, u, b, -a⟩
    have he : S.IsLink e' := ⟨h, hw, by simpa [e'] using hu⟩
    refine ⟨⟨e', he⟩, Or.inr ⟨rfl, rfl⟩, ?_⟩
    change -(b * -a) = _
    simp [mul_comm]

end minorBoundOfSystem_aux_Proof

theorem minorBoundOfSystem_aux_dual (S : TUBlocks n) : dual (row (S.M.fromRows S.P)) = kernel (S.M.fromRows S.P) := by
    ext x
    change (∀ y ∈ row (S.M.fromRows S.P), y ⬝ᵥ x = 0) ↔ overQ (S.M.fromRows S.P) *ᵥ x = 0
    constructor
    · intro h
      exact funext fun i ↦ h _ (Submodule.subset_span ⟨i, rfl⟩)
    · intro h y hy
      unfold row at hy
      induction hy using Submodule.span_induction with
      | mem z hz => obtain ⟨i, rfl⟩ := hz; exact congrFun h i
      | zero => exact zero_dotProduct _
      | add _ _ _ _ ha hb => rw [add_dotProduct, ha, hb, add_zero]
      | smul _ _ _ ha => rw [smul_dotProduct, ha, smul_zero]

end GroupOptimization.DeltaModularIP.StableBox
end
