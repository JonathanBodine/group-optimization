import GroupOptimization.DeltaModularIP.Shared.Actual.Convert
import GroupOptimization.DeltaModularIP.Shared.Gain.CoreFind

/-! # Counting the nonzero terms of a signed incidence determinant

Fix one supported permutation. For any other supported permutation the
rows where the two differ form a binary dependency. Since each row has
at most two choices, this dependency determines the new permutation.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Actual

open Matrix Module Finset Equiv Gain.Reading
open Stable.Box (act)
open scoped Classical

variable {m : ℕ} {v : Fin m → ℤ} {x y z : Fin m}

private theorem entry (h : Simple v) (hx : v x ≠ 0) : v x = 1 ∨ v x = -1 := by
  rcases h with rfl | ⟨u,rfl⟩ | ⟨u,w,ne,rfl⟩
  · exact (hx rfl).elim
  · by_cases hu : x = u.1
    · cases e : u.2 <;> simp [unit,act,hu,e]
    exact (hx (by simp [unit,hu])).elim
  by_cases hu : x = u.1
  · cases e : u.2 <;> simp [unit,act,hu,ne,e]
  by_cases hw : x = w.1
  · cases e : w.2 <;> simp [unit,act,hw,ne.symm,e]
  exact (hx (by simp [unit,hu,hw])).elim

private theorem choices (h : Simple v) (hx : v x ≠ 0) (hy : v y ≠ 0)
    (ne : x ≠ y) (hz : v z ≠ 0) : z = x ∨ z = y := by
  rcases h with rfl | ⟨u,rfl⟩ | ⟨u,w,_,rfl⟩
  · exact (hx rfl).elim
  · have a : x = u.1 := by by_contra hd; exact hx (by simp [unit,hd])
    have b : y = u.1 := by by_contra hd; exact hy (by simp [unit,hd])
    exact (ne (a.trans b.symm)).elim
  have hit (i) (hi : (unit u + unit w) i ≠ 0) : i = u.1 ∨ i = w.1 := by
    by_contra! no
    exact hi (by simp [unit,no.1,no.2])
  rcases hit x hx with rfl|rfl <;> rcases hit y hy with rfl|rfl
  · exact (ne rfl).elim
  · exact hit z hz
  · exact (hit z hz).symm
  exact (ne rfl).elim

private theorem changed (h : Simple v) (hx : v x ≠ 0) (hy : v y ≠ 0) (j : Fin m) :
    (v j : ZMod 2) * (if x = y then 0 else 1) =
      (if x = j then 1 else 0) + (if y = j then 1 else 0) := by
  by_cases ne : x = y
  · rw [ne,ite_eq_left rfl,mul_zero,CharTwo.add_self_eq_zero]
  have cast (i) (hi : v i ≠ 0) : (v i : ZMod 2) = 1 := by
    rcases entry h hi with e|e <;> simp [e,CharTwo.neg_eq]
  by_cases hj : v j ≠ 0
  · rcases choices h hx hy ne hj with rfl|rfl
    · simp [ne,Ne.symm ne,cast _ hj]
    simp [ne,cast _ hj]
  have nx : x ≠ j := fun e ↦ hj (e ▸ hx)
  have ny : y ≠ j := fun e ↦ hj (e ▸ hy)
  simp [nx,ny,not_not.mp hj]

private theorem det_le_count (A : Matrix (Fin m) (Fin m) ℤ) (h : ∀ i, Simple (A i)) :
    A.det.natAbs ≤ #{σ : Perm (Fin m) | ∀ i, A i (σ i) ≠ 0} := by
  rw [← Int.ofNat_le,Int.natCast_natAbs,← det_transpose,det_apply]
  let S := univ.filter (fun σ : Perm (Fin m) ↦ ∀ i, A i (σ i) ≠ 0)
  refine (abs_sum_le_sum_abs _ _).trans ?_
  trans ∑ σ ∈ S, (1 : ℤ)
  · unfold S
    rw [sum_filter]
    apply sum_le_sum
    intro σ _
    split
    next hs =>
      have prod : |∏ i, A i (σ i)| = 1 := by
        rw [Finset.abs_prod]
        apply prod_eq_one
        intro i _
        rcases entry (h i) (hs i) with hi|hi <;> simp [hi]
      rcases Int.units_eq_one_or (Perm.sign σ) with he|he <;> simp [he,prod]
    next hs =>
      push Not at hs
      obtain ⟨i,hi⟩ := hs
      rw [prod_eq_zero (mem_univ i) (by exact hi),smul_zero,abs_zero]
  simp [S]

/-- A nonsingular signed incidence subsystem. The loss in binary rank
counts the factors of two without extracting a cycle decomposition. -/
theorem squareBound :
    open Binary Function Cap Saturation in
    ∀ {m : ℕ} (A : Matrix (Fin m) (Fin m) ℤ), (∀ e, Simple (A e)) →
      A.det.natAbs ≤ 2 ^ (m - (A.map (Int.castRingHom (ZMod 2))).rank) := by
  intro m A simple
  refine (det_le_count A simple).trans ?_
  let S := univ.filter (fun σ : Perm (Fin m) ↦ ∀ i, A i (σ i) ≠ 0)
  change S.card ≤ _
  by_cases empty : S = ∅
  · simp [empty]
  obtain ⟨τ,ht⟩ := nonempty_iff_ne_empty.mpr empty
  have good (σ : ↥S) (i) : A i (σ.val i) ≠ 0 := (mem_filter.mp σ.property).2 i
  let B := A.map (Int.castRingHom (ZMod 2))
  let K := LinearMap.ker Bᵀ.mulVecLin
  let code (σ : ↥S) (i : Fin m) : ZMod 2 := if σ.val i = τ i then 0 else 1
  have mem (σ : ↥S) : code σ ∈ K := by
    apply LinearMap.mem_ker.mpr
    funext j
    change ∑ i, (A i j : ZMod 2) * code σ i = 0
    let f (k : Fin m) : ZMod 2 := if k = j then 1 else 0
    calc
      _ = ∑ i, (f (σ.val i) + f (τ i)) := sum_congr rfl fun i _ ↦
        changed (simple i) (good σ i) ((mem_filter.mp ht).2 i) j
      _ = 0 := by rw [sum_add_distrib,Equiv.sum_comp σ.val f,Equiv.sum_comp τ f,
        CharTwo.add_self_eq_zero]
  let enc : ↥S → ↥K := fun σ ↦ ⟨code σ,mem σ⟩
  have inj : Function.Injective enc := by
    intro σ π eq
    apply Subtype.ext
    apply Equiv.ext
    intro i
    have bit : code σ i = code π i := congrFun (congrArg Subtype.val eq) i
    by_contra ne
    rcases choices (simple i) (good σ i) (good π i) ne ((mem_filter.mp ht).2 i) with hs|hp
    · simp [code,hs,Ne.symm ne] at bit
    simp [code,hp,ne] at bit
  have bound := Fintype.card_le_of_injective enc inj
  rw [Fintype.card_coe,Module.card_eq_pow_finrank (K := ZMod 2),ZMod.card] at bound
  have rank := Bᵀ.mulVecLin.finrank_range_add_finrank_ker
  rw [range_mulVecLin,col_transpose,← rank_eq_finrank_span_row,finrank_pi,Fintype.card_fin] at rank
  have dim : finrank (ZMod 2) K = m - B.rank := by unfold K; omega
  rw [dim] at bound
  exact bound

end GroupOptimization.DeltaModularIP.Shared.Actual

/-! # Bounding the cap by the largest binary rank loss on a set of rows -/

namespace GroupOptimization.DeltaModularIP.Shared.Actual

open Matrix Module Gain.Reading

private theorem selected_rank {N m : ℕ} (K : Type) [Field K]
    (A : Matrix (Fin N) (Fin m) ℤ) (I : Fin m → Fin N) :
    finrank K (Binary.project (readings K A) (Set.range I)) =
      ((A.submatrix I id).map (Int.castRingHom K)).rank := by
  rw [Trace.finrank_project_range,Replication.copies,readings,Submodule.map_span,
    ← Set.range_comp,rank_eq_finrank_span_cols]
  rfl

theorem signedCap :
    open Finset Binary Function Cap Saturation in
    open scoped Classical in
    ∀ {N m k : ℕ} (A : Matrix (Fin N) (Fin m) ℤ), (∀ e, Simple (A e)) →
      grounded A → Defect A k → rho (readings ℚ A) ≤ 2 ^ k := by
  intro N m k A simple root defect
  have eq : readings ℚ A = Cap.rowSpace Aᵀ := by
    rw [Cap.rowSpace,transpose_map,row_transpose,readings]
  rw [eq,Cap.rho_le_iff]
  apply Cap.atMost_transpose A (readingRank (inverse A simple root).1 ℚ)
  intro I
  by_cases zero : (A.submatrix I id).det = 0
  · simp [zero]
  have nz : ((A.submatrix I id).map (Int.castRingHom ℚ)).det ≠ 0 := by
    have nz' := (Int.cast_ne_zero (α := ℚ)).mpr zero
    rw [Int.cast_det] at nz'
    exact nz'
  have loss := defect (Set.range I)
  rw [selected_rank,selected_rank,rank_eq_finrank_span_cols,
    finrank_span_eq_card (linearIndependent_cols_of_det_ne_zero nz),Fintype.card_fin] at loss
  refine (squareBound (A.submatrix I id) (fun i ↦ simple (I i))).trans ?_
  exact Nat.pow_le_pow_right (by decide) (by omega)

end GroupOptimization.DeltaModularIP.Shared.Actual

/-! # Preserving every relation in a grounded display -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Actual

open Finset Matrix Module Binary Function Cap Saturation
open Gain.Reading
open scoped Classical

variable {N m p k t d : ℕ} {A : Matrix (Fin N) (Fin m) ℤ} {L : Submodule ℚ (Fin N → ℚ)}

theorem selected_relations {s : Fin p → Fin m} {R : Set (Fin N → ℚ)}
    (hs : ∀ i, s i ∈ keep A R) (r) (hr : r ∈ R) :
    r ∈ dual (readings ℚ (A.submatrix id s)) := by
  apply mem_dual.mpr
  have sub : readings ℚ (A.submatrix id s) ≤ LinearMap.ker (dotProductBilin ℚ ℚ r) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    apply LinearMap.mem_ker.mpr
    exact (dotProduct_comm r _).trans ((mem_filter.mp (hs i)).2 r hr)
  intro y hy
  exact (dotProduct_comm _ _).trans (LinearMap.mem_ker.mp (sub hy))

theorem space_readings (A : Matrix (Fin N) (Fin m) ℤ) : space A = dual (readings ℚ A) := by
  rw [space,Cap.rowSpace,transpose_map,row_transpose]
  rfl

theorem packing {q : ℕ} (simple : ∀ e, Simple (A e)) (root : grounded A)
    (bound : rho (readings ℚ A) ≤ 2 ^ q) : Stable.Clause.Packing (physical A) q := by
  have ok : rho (space A) ≤ 2 ^ q := by rwa [space_readings,rho_dual]
  have ready := (prepared A simple root ok).2
  rw [Nat.log_pow (by decide : 1 < 2)] at ready
  intro u B dis bad
  exact ready.packing B dis bad

theorem build (retain : (
    ∀ {N m p k : ℕ} (A : Matrix (Fin N) (Fin m) ℤ) (S : Finset (Fin m)) (s : Fin p → Fin m),
      (∀ e, Simple (A e)) → Retains A S s → Defect A k →
        Defect (A.submatrix id s) (k + (m - S.card)) ∧
        distance (readings ℚ A) (readings ℚ (A.submatrix id s)) ≤ k + (m - S.card))) (bound : (
    ∀ {N m k : ℕ} (A : Matrix (Fin N) (Fin m) ℤ), (∀ e, Simple (A e)) →
      grounded A → Defect A k → rho (readings ℚ A) ≤ 2 ^ k)) :
    ∀ {N m t d k : ℕ} (A : Matrix (Fin N) (Fin m) ℤ) (L : Submodule ℚ (Fin N → ℚ))
      (R : Set (Fin N → ℚ)), (∀ e, Simple (A e)) →
      distance L (readings ℚ A) ≤ t → Defect A k →
      (∀ r ∈ R, r ∈ dual L ∧ thin A r d) →
      ∃ (p : ℕ) (s : Fin p → Fin m), Injective s ∧
        Solution L R (A.submatrix id s) (t + (k + d*t)) (k + d*t) := by
  intro N m t d k A L R simple near gap thinR
  have small := violations A L R near thinR
  obtain ⟨p,s,sel⟩ := select A simple (keep A R)
  have inj := sel.1
  have root := sel.2.2.1
  have ok := Core.simple_select simple inj
  obtain ⟨defect,loss⟩ := retain A _ s simple sel gap
  have cap := bound _ ok root (k := k + d*t) fun E ↦ by
    have := defect E
    omega
  refine ⟨p,s,inj,ok,root,selected_relations sel.2.1,?_,cap,packing ok root cap⟩
  exact (distance_triangle L (readings ℚ A) _).trans (Nat.add_le_add near (loss.trans (by omega)))

end GroupOptimization.DeltaModularIP.Shared.Actual

end

/-! # Repair on actual vertices with a bound independent of the relation count -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Actual

open Finset Matrix Module Binary Function Cap Saturation
open Gain.Reading
open scoped Classical

theorem repair :
    ∀ {N m t d k : ℕ} (A : Matrix (Fin N) (Fin m) ℤ) (L : Submodule ℚ (Fin N → ℚ))
      (R : Set (Fin N → ℚ)), (∀ e, Simple (A e)) →
      distance L (readings ℚ A) ≤ t → Defect A k →
      (∀ r ∈ R, r ∈ dual L ∧ thin A r d) →
      ∃ (p : ℕ) (s : Fin p → Fin m), Injective s ∧
        Solution L R (A.submatrix id s) (t + (k + d*t)) (k + d*t) := build preserve signedCap

end GroupOptimization.DeltaModularIP.Shared.Actual

end

/-! # Soundness of the computed grounded selection -/

namespace GroupOptimization.DeltaModularIP.Shared.Actual

open Matrix Module Binary Gain.Reading

private theorem rank_covered {I : Type} [Fintype I]
    (U W D : Submodule (ZMod 2) (I → ZMod 2)) (covered : U ≤ W ⊔ D) :
    finrank (ZMod 2) U ≤ finrank (ZMod 2) W + finrank (ZMod 2) D := by
  exact (Submodule.finrank_mono covered).trans ((Nat.le_add_right _ _).trans_eq
    (Submodule.finrank_sup_add_finrank_inf_eq W D))

theorem chosenKeeps :
    open Finset Function Cap Saturation in
    open scoped Classical in
    open GroupSFM GroupSFM.Machine GroupConstrainedIP in
    ∀ {N m p : ℕ} (A : Matrix (Fin N) (Fin m) ℤ) (S : Finset (Fin m))
      (s : Fin p → Fin S.card), (∀ e, Simple (A e)) → Core.Chosen (restrictTo A S) s →
      Retains A S (slots S ∘ s) := by
  classical
  intro N m p A S s simple chosen
  have inj : Function.Injective (slots S) := (S.orderEmbOfFin rfl).injective
  have base : ∀ i, Simple (restrictTo A S i) := Core.simple_select simple inj
  obtain ⟨root,full⟩ := Core.selected _ base s chosen
  let W := readings (ZMod 2) (A.submatrix id (slots S ∘ s))
  have dim : finrank (ZMod 2) W = p := by
    change finrank (ZMod 2) (readings (ZMod 2) ((restrictTo A S).submatrix id s)) = p
    rw [readings,← Matrix.rank_eq_finrank_span_cols]
    exact readingRank (inverse _ (Core.simple_select base chosen.inj) root).1 (ZMod 2)
  have span : W = readings (ZMod 2) (restrictTo A S) := by
    apply Submodule.eq_of_le_of_finrank_eq
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact Submodule.subset_span ⟨s i,rfl⟩
    rw [dim,readings,← Matrix.rank_eq_finrank_span_cols]
    exact full
  let col := (A.map (Int.castRingHom (ZMod 2))).col
  let D := Submodule.span (ZMod 2) (col '' (↑S : Set (Fin m))ᶜ)
  have small : finrank (ZMod 2) D ≤ m - S.card := by
    refine (finrank_span_le_ncard _ (Set.toFinite _)).trans
      (le_trans Set.ncard_image_le ?_)
    rw [Set.ncard_compl,Nat.card_fin,Set.ncard_coe_finset]
  have ran : Set.range (slots S) = (S : Set (Fin m)) := S.range_orderEmbOfFin rfl
  have covered : readings (ZMod 2) A ≤ W ⊔ D := by
    rw [span]
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    by_cases hj : j ∈ S
    · obtain ⟨i,rfl⟩ := ran.ge hj
      exact Submodule.mem_sup_left (Submodule.subset_span ⟨i,rfl⟩)
    exact Submodule.mem_sup_right (Submodule.subset_span ⟨j,hj,rfl⟩)
  refine ⟨inj.comp chosen.inj,fun i ↦ S.orderEmbOfFin_mem rfl (s i),root,?_,?_⟩
  · exact (rank_covered _ _ _ covered).trans (Nat.add_le_add dim.le small)
  intro E
  have inc := Submodule.map_mono (f := restrictCoords (ZMod 2) E) covered
  rw [Submodule.map_sup] at inc
  exact (rank_covered _ _ _ inc).trans
    (Nat.add_le_add_left ((Submodule.finrank_map_le _ _).trans small) _)

theorem selectionSound :
    open Finset Function Cap Saturation in
    open scoped Classical in
    open GroupSFM GroupSFM.Machine GroupConstrainedIP in
    ∀ {N m t d k p : ℕ} (A : Matrix (Fin N) (Fin m) ℤ) (L : Submodule ℚ (Fin N → ℚ))
      (R : Set (Fin N → ℚ)), (∀ e, Simple (A e)) →
      distance L (readings ℚ A) ≤ t → Defect A k →
      (∀ r ∈ R, r ∈ dual L ∧ thin A r d) →
      ∀ s : Fin p → Fin m, Retains A (keep A R) s →
        Solution L R (A.submatrix id s) (t + (k + d*t)) (k + d*t) := by
  intro N m t d k p A L R simple near gap thinR s sel
  have small := violations A L R near thinR
  have inj := sel.1
  have root := sel.2.2.1
  have ok := Core.simple_select simple inj
  obtain ⟨defect,loss⟩ := preserve A _ s simple sel gap
  have cap := signedCap _ ok root (k := k + d*t) fun E ↦ by
    have := defect E
    omega
  refine ⟨ok,root,selected_relations sel.2.1,?_,cap,packing ok root cap⟩
  exact (distance_triangle L (readings ℚ A) _).trans (Nat.add_le_add near (loss.trans (by omega)))

end GroupOptimization.DeltaModularIP.Shared.Actual

/-! # The empty row presentation gives an empty list of signed columns -/

namespace GroupOptimization.DeltaModularIP.Shared.Actual

open Matrix Binary Cap Gain.Reading GroupSFM GroupSFM.Machine

private theorem empty_solution {N b q : ℕ} (R : Set (Fin N → ℚ))
    (Y : Matrix (Fin N) (Fin 0) ℤ) : Solution ⊥ R Y b q := by
  have simple : ∀ e, Simple (Y e) := fun e ↦ Or.inl (funext fun j ↦ Fin.elim0 j)
  have root : grounded Y := by
    intro S ne
    exact (ne (Finset.ext fun j ↦ Fin.elim0 j)).elim
  have empty : readings ℚ Y = ⊥ := by
    rw [readings,Set.range_eq_empty,Submodule.span_empty]
  have bound : rho (readings ℚ Y) ≤ 2 ^ q := by
    rw [empty,rho_bot]
    exact Nat.one_le_pow _ _ (by decide)
  refine ⟨simple,root,?_,?_,bound,packing simple root bound⟩
  · intro r _
    rw [empty]
    apply mem_dual.mpr
    intro x hx
    rw [show x = 0 from hx,zero_dotProduct]
  rw [empty,distance_self]
  exact Nat.zero_le _

theorem emptyLift {N m r b D k d : ℕ} (H : Matrix (Fin r) (Fin N) ℤ) (a z : Fin N → Fin m)
    (B : Fin b → IP.Fractions N) (zero : r = 0) :
    correct D k d H a z B (.pair (.integerMatrix H) (.integerMatrix H)) := by
  subst r
  let Y : Matrix (Fin N) (Fin 0) ℤ := 0
  let s : Fin 0 → Fin m := Fin.elim0
  refine ⟨0,s,Y,?_,fun i ↦ Fin.elim0 i,fun _ i ↦ Fin.elim0 i,?_⟩
  · have left : Value.integerMatrix H = Path.labels s :=
      congrArg (Value.vec 0) (funext fun i ↦ Fin.elim0 i)
    have right : H = Yᵀ := Matrix.ext fun i ↦ Fin.elim0 i
    exact congrArg₂ Value.pair left (congrArg Value.integerMatrix right)
  rw [Cap.rowSpace,Set.range_eq_empty,Submodule.span_empty]
  exact empty_solution _ _

end GroupOptimization.DeltaModularIP.Shared.Actual

/-! # Sufficiency of the computed preliminary signs and vertex set -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Actual

open Finset Matrix Module Binary Function Cap Saturation
open Gain.Reading
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP IP StarRepair Subdivision

variable {N m p r b D k d : ℕ}
    {H : Matrix (Fin r) (Fin N) ℤ} {a z : Fin N → Fin m}
    {A : Matrix (Fin N) (Fin m) ℤ} {B : Fin b → Fractions N}

theorem finishList :
    ∀ {N m p r b D k d : ℕ} (H : Matrix (Fin r) (Fin N) ℤ)
      (a z : Fin N → Fin m) (B : Fin b → Fractions N) (A : Matrix (Fin N) (Fin m) ℤ),
      allowed d H a z B → Preliminary D k (Cap.rowSpace H) a z A →
      ∀ s : Fin p → Fin m, Retains A (keep A (listed B)) s →
      correct D k d H a z B (result s (A.submatrix id s)) := by
  intro N m p r b D k d H a z B A good pre s sel
  obtain ⟨S,hit⟩ := pre.shape
  obtain ⟨thinStar,support⟩ := Actual.restrict (p := p) a z S A hit
  have sparse : ∀ w ∈ listed B, w ∈ dual (Cap.rowSpace H) ∧ thin A w d :=
    fun w hw ↦ ⟨(good w hw).1,(thinStar w).trans (good w hw).2⟩
  have ok := selectionSound A _ (listed B) pre.simple pre.near pre.gap sparse s sel
  exact ⟨p,s,_,rfl,sel.1,support s ok.simple ok.root,ok⟩

end GroupOptimization.DeltaModularIP.Shared.Actual

end

/-! # Scanning the retained columns and returning their original indices -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Actual

open Matrix IP.Greedy GroupSFM GroupSFM.Machine Gain.Reading
open scoped Classical

private def basisMask {N m : ℕ} (A : Matrix (Fin N) (Fin m) ℤ) :=
  scan (overQ (Core.orient A)ᵀ) (List.finRange m) ∅

private theorem chosen {N m : ℕ} (A : Matrix (Fin N) (Fin m) ℤ) :
    Core.Chosen A (slots (basisMask A)) := by
  let M := overQ (Core.orient A)ᵀ
  let s := (basisMask A).orderEmbOfFin rfl
  obtain ⟨_,_,indep,spans⟩ := scan_spec M (List.finRange m) (S := ∅)
    (by rw [Finset.coe_empty]; exact linearIndepOn_empty ℚ M)
  have range : Set.range s = (basisMask A : Set (Fin m)) :=
    (basisMask A).range_orderEmbOfFin rfl
  refine ⟨s.injective,?_,?_⟩
  · change LinearIndependent ℚ (M.row ∘ s)
    rw [← linearIndepOn_range_iff s.injective,range]
    exact indep
  change Submodule.span ℚ (Set.range (M.row ∘ s)) = Submodule.span ℚ (Set.range M.row)
  rw [Set.range_comp,range]
  apply le_antisymm (Submodule.span_mono (Set.image_subset_range _ _))
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact spans i (List.mem_finRange i)

theorem selectCode {Ω : Type} {E : Env Ω} {N m : Ω → ℕ}
    {A : ∀ i, Matrix (Fin (N i)) (Fin (m i)) ℤ} {S : ∀ i, Finset (Fin (m i))}
    (size : SP E (fun i ↦ .idx (m i)))
    (data : SP E (fun i ↦ .integerMatrix (A i)))
    (mask : SP E (fun i ↦ .mask (S i)))
    (simple : ∀ i e, Simple (A i e)) :
    ∃ (p : Ω → ℕ) (s : ∀ i, Fin (p i) → Fin (S i).card),
      (∀ i, Core.Chosen (restrictTo (A i) (S i)) (s i)) ∧
        SP E (fun i ↦ answer (slots (S i) ∘ s i)
          ((A i).submatrix id (slots (S i) ∘ s i))) := by
  -- The mask already encodes the input width, even for a matrix with no rows.
  have _ := size
  let B := fun i ↦ restrictTo (A i) (S i)
  have source : SP E (fun i ↦ .mat (overQ (A i))) := data
  have original := mask.orderedIndices (r := fun i ↦ (S i).card) fun _ ↦ rfl
  have kept : SP E (fun i ↦ .integerMatrix (B i)) := source.pickColumns original
  have unchanged (i) : Core.clean (B i) = B i := by
    have ok : ∀ e, Simple (B i e) :=
      Core.simple_select (simple i) ((S i).orderEmbOfFin rfl).injective
    exact Matrix.ext fun e j ↦ ite_eq_left (ok e)
  have oriented : SP E (fun i ↦ .mat (overQ (Core.orient (B i)))) :=
    (Core.screenCode original.len kept).2.congr fun i ↦ by rw [unchanged]; rfl
  have scanMask : SP E (fun i ↦ .mask (basisMask (B i))) :=
    (oriented.transposed original.len).greedyScan original.len.finRange original.len.empty
  let p := fun i ↦ (basisMask (B i)).card
  let s := fun i ↦ slots (basisMask (B i))
  have order := scanMask.orderedIndices (r := p) fun _ ↦ rfl
  have ids : SP E (fun i ↦ .indices fun j ↦ (slots (S i) (s i j)).val) := by
    refine order.len.vec fun _ l j ↦ ?_
    exact (original.pull l).get (i := fun i ↦ s i.1 i.2)
      ((order.pull l).get (i := fun i ↦ i.2) j)
  exact ⟨p,s,fun i ↦ chosen (B i),ids.both (order.len.both (source.pickColumns ids))⟩

end GroupOptimization.DeltaModularIP.Shared.Actual

end

/-! # A uniform size measure for relation repair -/


/-! # One deterministic program that tests all relations and selects a basis -/


/-! # Selecting and transposing the columns that satisfy rational relations -/

namespace GroupOptimization.DeltaModularIP.Shared.Actual

open Matrix GroupSFM GroupSFM.Machine GroupConstrainedIP IP Gain.Reading
open scoped Classical

private theorem listedMask {Ω : Type} {E : Env Ω} {N m b : Ω → ℕ}
    {A : ∀ i, Matrix (Fin (N i)) (Fin (m i)) ℤ}
    {B : ∀ i, Fin (b i) → Fractions (N i)}
    (data : SP E (fun i ↦ raw (A i))) (rels : SP E (fun i ↦ listData (B i))) :
    SP E (fun i ↦ .mask (keep (A i) (listed (B i)))) := by
  have matrix : SP E (fun i ↦ .mat (overQ (A i))) := data.snd
  refine data.fst.mask fun _ l v ↦ ?_
  have col := (matrix.pull l).matrixColumn v
  refine ((rels.len.pull l).all (R := fun i j ↦
    (overQ (A i.1)).col i.2 ⬝ᵥ (B i.1 j).val = 0) ?_).iff ?_
  · intro D r j
    have row : SP D (fun i ↦ .fractions (B i.1.1 i.2)) :=
      (rels.pull (r.trans l)).get (i := fun i ↦ i.2) j
    exact ((col.pull r).dot row.fractionValues).eqQ (Run.zeroQ D)
  intro i
  simp [keep,listed,overQ]

theorem filterList :
    open Finset Module Binary Function Cap Saturation in
    open StarRepair Subdivision in
    ∀ {Ω : Type} {E : Env Ω} {N m b : Ω → ℕ}
      {A : ∀ i, Matrix (Fin (N i)) (Fin (m i)) ℤ}
      {B : ∀ i, Fin (b i) → Fractions (N i)},
      SP E (fun i ↦ raw (A i)) → SP E (fun i ↦ listData (B i)) →
      (∀ i e, Simple (A i e)) →
      ∃ (p : Ω → ℕ) (s : ∀ i, Fin (p i) → Fin (m i)),
        (∀ i, Retains (A i) (keep (A i) (listed (B i))) (s i)) ∧
        SP E (fun i ↦ result (s i) ((A i).submatrix id (s i))) := by
  intro Ω E N m b A B data rels simple
  let S := fun i ↦ keep (A i) (listed (B i))
  obtain ⟨p,s,chosen,code⟩ := selectCode data.fst data.snd (listedMask data rels) simple
  let index := fun i ↦ slots (S i) ∘ s i
  refine ⟨p,index,fun i ↦ chosenKeeps (A i) (S i) (s i) (simple i) (chosen i),?_⟩
  have picked : SP E (fun i ↦ .mat (overQ ((A i).submatrix id (index i)))) := code.snd.snd
  exact code.fst.both (picked.transposed code.snd.fst)

end GroupOptimization.DeltaModularIP.Shared.Actual
