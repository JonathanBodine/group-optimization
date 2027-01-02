import GroupOptimization.DeltaModularIP.BinarySignedFlowsAndVertexLengths.TernaryExtendedFormulationHelpers

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Matrix GroupSFM.Machine GainGraphs
open scoped Classical

variable {n m : ℕ}

open SignedFlows
open Filter Topology Finset
open Shared.Flow

section

variable (H : SignedGraph (Fin n) (Fin m))

private def ternaryExtendedFormulation_aux_index (m : ℕ) :
    CommodityArc m ≃ Σ e : Fin m, {i // i ≠ e} × Bool where
  toFun i := ⟨i.e,i.f,i.forward⟩
  invFun i := ⟨i.1,i.2.1,i.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def ternaryExtendedFormulation_aux_net (z : Fin m → ℝ) (a : CommodityArc m → ℝ)
    (e i : Fin m) : ℝ :=
  if h : i = e then -z e else a ⟨e,⟨i,h⟩,true⟩ - a ⟨e,⟨i,h⟩,false⟩

private theorem ternaryExtendedFormulation_aux_iff (z : Fin m → ℝ) (a : CommodityArc m → ℝ)
    (e : Fin m) :
    ternaryExtendedFormulation_aux_div H (ternaryExtendedFormulation_aux_net z a e) = 0 ↔
    ∀ v, netOutflow H a e v =
      (if v = H.left e then z e else 0) - (if v = H.right e then z e else 0) := by
  rw [funext_iff]
  refine forall_congr' fun v ↦ ?_
  let d := ternaryExtendedFormulation_aux_dir H
  let t := ternaryExtendedFormulation_aux_net z a e
  have net : netOutflow H a e v = ∑ i : {i // i ≠ e}, t i * d i v := by
    rw [netOutflow,sum_filter,← Equiv.sum_comp (ternaryExtendedFormulation_aux_index m).symm,
      Fintype.sum_sigma]
    rw [sum_eq_single e]
    · simp only [ternaryExtendedFormulation_aux_index,Equiv.coe_fn_symm_mk,
        Fintype.sum_prod_type,Fintype.sum_bool,↓reduceIte]
      refine sum_congr rfl fun i _ ↦ ?_
      simp only [t,ternaryExtendedFormulation_aux_net,dite_eq_right i.property,d,
        ternaryExtendedFormulation_aux_dir,Bool.false_eq_true,ite_false]
      split_ifs <;> ring
    · intro i _ hi
      simp [ternaryExtendedFormulation_aux_index,hi]
    · simp
  change (∑ i, t i • d i) v = 0 ↔ _
  rw [Finset.sum_apply,net,← add_sum_erase _ _ (mem_univ e)]
  simp only [Pi.smul_apply,smul_eq_mul]
  rw [sum_subtype (F := inferInstanceAs (Fintype {i : Fin m // i ≠ e})) _ (p := fun i ↦ i ≠ e) (by simp)]
  have he : t e = -z e := by simp [t,ternaryExtendedFormulation_aux_net]
  rw [he,neg_mul,neg_add_eq_zero,eq_comm]
  simp only [d,ternaryExtendedFormulation_aux_dir,mul_sub,mul_ite,mul_one,mul_zero]

private theorem ternaryExtendedFormulation_aux_bound (z t : Fin m → ℝ) (e : Fin m)
    (ht : ∀ i, |t i| ≤ z i) (he : t e = -z e)
    (hd : ternaryExtendedFormulation_aux_div H t = 0)
    (X : Finset (Fin n)) (hx : e ∈ cut H X) : 2 * z e ≤ ∑ i ∈ cut H X, z i := by
  let p := fun v ↦ if v ∈ X then (1 : ℝ) else 0
  let r := fun i ↦ p (H.left i) - p (H.right i)
  have hr (i) : |r i| = if i ∈ cut H X then 1 else 0 := by
    by_cases l : H.left i ∈ X <;> by_cases u : H.right i ∈ X <;>
      simp [r,p,show i ∈ cut H X ↔ ¬ (H.left i ∈ X ↔ H.right i ∈ X) from by rw [cut,mem_filter]; simp [SignedCycles.crosses],l,u]
  have h0 : (∑ i, t i * r i) = 0 := by
    have q : p ⬝ᵥ (∑ i, t i • ternaryExtendedFormulation_aux_dir H i) = 0 := by
      change p ⬝ᵥ ternaryExtendedFormulation_aux_div H t = 0
      rw [hd,dotProduct_zero]
    simp only [dotProduct_sum,dotProduct_smul,smul_eq_mul] at q
    simpa only [dotProduct,ternaryExtendedFormulation_aux_cut] using q
  rw [← add_sum_erase _ _ (mem_univ e),add_eq_zero_iff_eq_neg,he] at h0
  have h := abs_sum_le_sum_abs (fun i ↦ t i * r i) (univ.erase e)
  rw [← abs_neg,← h0,abs_mul,abs_neg,hr,ite_eq_left hx,mul_one] at h
  have le := h.trans (sum_le_sum (s := univ.erase e) (g := fun i ↦ if i ∈ cut H X then z i else 0)
    fun i _ ↦ by rw [abs_mul,hr]; split <;> simp [ht i])
  rw [sum_erase_eq_sub (mem_univ e),ite_eq_left hx,← sum_filter,
    show (univ.filter fun i ↦ i ∈ cut H X) = cut H X by ext; simp] at le
  linarith [le_abs_self (z e)]

private theorem ternaryExtendedFormulation_aux_project (y : Fin m → ℤ) :
    Prod.fst '' extendedCone H y = K H y := by
  ext z
  constructor
  · rintro ⟨⟨z,a⟩,⟨hz,hy,ha,hb,hf⟩,rfl⟩
    refine ⟨hz,hy,fun X e he ↦ sub_nonneg.mpr ?_⟩
    apply ternaryExtendedFormulation_aux_bound H z (ternaryExtendedFormulation_aux_net z a e) e
      _ _ ((ternaryExtendedFormulation_aux_iff H z a e).mpr (hf e)) X he
    · intro i
      unfold ternaryExtendedFormulation_aux_net
      split
      · subst i; rw [abs_neg,abs_of_nonneg (hz e)]
      · rename_i ne
        have hp : 0 ≤ a ⟨e,⟨i,ne⟩,true⟩ := ha _
        have hn : 0 ≤ a ⟨e,⟨i,ne⟩,false⟩ := ha _
        have h1 : a ⟨e,⟨i,ne⟩,true⟩ ≤ z i := hb _
        have h2 : a ⟨e,⟨i,ne⟩,false⟩ ≤ z i := hb _
        exact abs_le.mpr ⟨by linarith,by linarith⟩
    · simp [ternaryExtendedFormulation_aux_net]
  · rintro ⟨hz,hy,hc⟩
    choose t ht he hd using fun e ↦ ternaryExtendedFormulation_aux_flow H z hz e
      (fun X h ↦ sub_nonneg.mp (hc X e h))
    let a : CommodityArc m → ℝ := fun i ↦
      max (if i.forward then t i.e i.f else -t i.e i.f) 0
    refine ⟨(z,a),⟨hz,hy,fun i ↦ le_max_right _ _,fun i ↦ max_le ?_ (hz _),fun e ↦ ?_⟩,rfl⟩
    · split
      · exact (le_abs_self _).trans (ht _ _)
      · exact (neg_le_abs _).trans (ht _ _)
    · apply (ternaryExtendedFormulation_aux_iff H z a e).mp
      have eq : ternaryExtendedFormulation_aux_net z a e = t e := by
        funext i
        unfold ternaryExtendedFormulation_aux_net
        split
        · subst i; exact (he e).symm
        · simp only [a,Bool.false_eq_true,ite_false,ite_true]
          rcases le_total 0 (t e i) with h|h
          · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h),sub_zero]
          · rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h),zero_sub,neg_neg]
      rw [eq,hd]

private abbrev ternaryExtendedFormulation_aux_rows (n m : ℕ) :=
  Fin n ⊕ CommodityArc m ⊕ Fin m × Fin n

private def ternaryExtendedFormulation_aux_entry (y : Fin m → ℤ) :
    ternaryExtendedFormulation_aux_rows n m → Columns m → ℤ
  | .inl v, .inl j => changedIncidence H y v j
  | .inl _, _ => 0
  | .inr (.inl i), .inl j => if i.f.val = j then -1 else 0
  | .inr (.inl i), .inr (.inl j) => if i = j then 1 else 0
  | .inr (.inl i), .inr (.inr j) => if i = j then 1 else 0
  | .inr (.inr (e,v)), .inl j => if e = j then
      (if v = H.right e then 1 else 0) - (if v = H.left e then 1 else 0) else 0
  | .inr (.inr (e,v)), .inr (.inl i) =>
      if i.e = e then
        (if v = (if i.forward then H.left i.f else H.right i.f) then 1 else 0) -
        (if v = (if i.forward then H.right i.f else H.left i.f) then 1 else 0)
      else 0
  | .inr (.inr _), .inr (.inr _) => 0

private theorem ternaryExtendedFormulation_aux_small (hH : Loopless H) (y : Fin m → ℤ)
    (i : ternaryExtendedFormulation_aux_rows n m) (j : Columns m) :
    ternaryExtendedFormulation_aux_entry H y i j ∈ ({0, 1, -1} : Set ℤ) := by
  rcases i with v|i|⟨e,v⟩ <;> rcases j with j|j|j <;>
    simp only [ternaryExtendedFormulation_aux_entry]
  · have ne := hH j
    rcases Int.units_eq_one_or (H.ε j) with h|h <;>
      rcases Int.units_eq_one_or (H.ε' j) with h'|h' <;>
      simp only [changedIncidence,SignedGraph.incidence,of_apply,h,h'] <;>
      split_ifs <;> norm_num
    all_goals grind
  all_goals (try split_ifs) <;> norm_num

private theorem ternaryExtendedFormulation_aux_eq (y : Fin m → ℤ) (z : Fin m → ℝ)
    (a s : CommodityArc m → ℝ) :
    let x := Sum.elim z (Sum.elim a s)
    (0 ≤ x ∧ ∀ i, ∑ j, (ternaryExtendedFormulation_aux_entry H y i j : ℝ) * x j = 0) ↔
      (z,a) ∈ extendedCone H y ∧ ∀ i, s i = z i.f - a i := by
  intro x
  have eq (i : ternaryExtendedFormulation_aux_rows n m) :
      (∑ j, (ternaryExtendedFormulation_aux_entry H y i j : ℝ) * x j) =
      Sum.elim ((changedIncidence H y).map (Int.castRingHom ℝ) *ᵥ z)
        (Sum.elim (fun i ↦ -z i.f + (a i + s i))
          (fun p : Fin m × Fin n ↦
            ((if p.2 = H.right p.1 then z p.1 else 0) - (if p.2 = H.left p.1 then z p.1 else 0)) +
              netOutflow H a p.1 p.2)) i := by
    rcases i with v|i|⟨e,v⟩ <;>
      simp [Fintype.sum_sum_type,ternaryExtendedFormulation_aux_entry,x,ite_mul,
        sub_mul,netOutflow,sum_filter,mulVec,dotProduct]
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    split <;> simp
  simp only [eq,Sum.forall,Sum.elim_inl,Sum.elim_inr,Prod.forall]
  constructor
  · rintro ⟨hn,h1,h2,h3⟩
    refine ⟨⟨fun i ↦ hn (.inl i),funext h1,fun i ↦ hn (.inr (.inl i)),fun i ↦ ?_,
      fun e v ↦ ?_⟩,fun i ↦ ?_⟩
    · have : 0 ≤ s i := hn (.inr (.inr i))
      linarith [h2 i]
    · linarith [h3 e v]
    · linarith [h2 i]
  · rintro ⟨⟨hz,hy,ha,hb,hf⟩,hs⟩
    refine ⟨?_,fun v ↦ congrFun hy v,fun i ↦ ?_,fun e v ↦ ?_⟩
    · rintro (i|i|i)
      · exact hz i
      · exact ha i
      · change 0 ≤ s i
        rw [hs]; exact sub_nonneg.mpr (hb i)
    · rw [hs]; ring
    · rw [hf]; ring

private theorem ternaryExtendedFormulation_aux_form (hH : Loopless H) (y : Fin m → ℤ) :
    EqualityForm H y 5 := by
  have arcs : Fintype.card (CommodityArc m) ≤ 2 * m^2 := by
    rw [Fintype.card_congr (ternaryExtendedFormulation_aux_index m), Fintype.card_sigma]
    calc
      _ ≤ ∑ _ : Fin m, m * 2 := by
        apply sum_le_sum
        intro i _
        rw [Fintype.card_prod,Fintype.card_bool]
        exact Nat.mul_le_mul_right _ (by simp)
      _ = _ := by simp; ring
  have cols : Fintype.card (Columns m) ≤ 5 * m^2 := by
    simp only [Columns,Fintype.card_sum,Fintype.card_fin]
    nlinarith [Nat.le_self_pow (by decide : 2 ≠ 0) m]
  by_cases h : m = 0
  · subst m
    have : IsEmpty (CommodityArc 0) := ⟨fun i ↦ Fin.elim0 i.e⟩
    refine ⟨0,0,Nat.zero_le _,cols,fun i ↦ Fin.elim0 i,fun z a s ↦ ?_⟩
    simp [extendedCone]
  let R := ternaryExtendedFormulation_aux_rows n m
  let f := (Fintype.equivFin R).symm
  refine ⟨Fintype.card R,Matrix.of (fun i ↦ ternaryExtendedFormulation_aux_entry H y (f i)),
    ?_,cols,fun i j ↦ ternaryExtendedFormulation_aux_small H hH y (f i) j,fun z a s ↦ ?_⟩
  · simp only [R,ternaryExtendedFormulation_aux_rows,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
    nlinarith [Nat.le_mul_of_pos_left n (Nat.pos_of_ne_zero h)]
  · refine Iff.trans ?_ (ternaryExtendedFormulation_aux_eq H y z a s)
    simp only [funext_iff,Pi.zero_apply,mulVec,dotProduct,map_apply,Int.coe_castRingHom,of_apply]
    refine and_congr_right fun _ ↦ ⟨fun h i ↦ ?_, fun h i ↦ h (f i)⟩
    obtain ⟨j,rfl⟩ := f.surjective i
    exact h j

end

/-- Lemma M.2 (A ternary extended formulation). Projecting K̂ onto z gives K.
With slacks, a homogeneous ternary equality system suffices, with O(m² + mn) rows
and O(m²) columns, where n is the number of vertices of H. -/
theorem ternaryExtendedFormulation :
    ∃ C : ℕ, ∀ {n m : ℕ} (H : SignedGraph (Fin n) (Fin m)), Loopless H →
      ∀ (b : Fin n → ℤ) (y : Fin m → ℤ), Feasible H b y →
        Prod.fst '' extendedCone H y = K H y ∧ EqualityForm H y C := by
  exact ⟨5, fun H hH _ y _ ↦ ⟨ternaryExtendedFormulation_aux_project H y,
    ternaryExtendedFormulation_aux_form H hH y⟩⟩

end GroupOptimization.DeltaModularIP
end
