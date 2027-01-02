import GroupOptimization.DeltaModularIP.ApproximationByTUBlocks.Approximation.ChartInput

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Matrix Module GroupSFM GroupSFM.Machine GroupConstrainedIP
open GroupConstrainedIP.Certificates TrimodularIP.Program Approx
open scoped Classical
open Shared

section

open private independent sameRows from GroupOptimization.DeltaModularIP.Shared.DisplayTree.DisplayOrder

variable {Ω : Type} {E : Env Ω} {n m s : Ω → ℕ}
    {B : ∀ i, Matrix (Fin (m i)) (Fin (n i)) ℤ}
    {g : ∀ i, Fin (s i) → Fin (n i)}

private theorem approximationByTUBlocks_aux_standard
    (data : SP E (fun i ↦ OddPivot.input (B i)))
    (mask : SP E (fun i ↦ .mask (Finset.univ.image (g i))))
    (tu : ∀ i, TU (B i)) (full : ∀ i, (row₂ (B i)).map (read _ (g i)) = ⊤) :
    ∃ (r : Ω → ℕ) (I : ∀ i, Fin (r i) → Fin (n i))
      (C : ∀ i, Matrix (Fin (r i)) (Fin (n i)) ℤ),
      SP E (fun i ↦ .pair (.indices fun j ↦ (I i j).val) (.integerMatrix (C i))) ∧
      ∀ i, TUChart (C i) (I i) ∧ row₂ (C i) = row₂ (B i) ∧ Set.range (g i) ⊆ Set.range (I i) := by
  let r := fun i ↦ (overQ (B i)).rank
  let A := fun i ↦ independent (B i)
  let S := fun i ↦ Finset.univ.image (g i)
  have good (i) : TU (A i) := (tu i).submatrix _ _
  have same (i) : row₂ (A i) = row₂ (B i) := by
    have eq : row (A i) = row (B i) := (sameRows (B i)).2
    rw [← (show bin (row (A i)) = row₂ (A i) from (Binary.tu_lift (good i)).2),eq]
    exact (Binary.tu_lift (tu i)).2
  have hr (i) : (overQ (A i))ᵀ.rank = r i := by
    have ind : LinearIndependent ℚ (overQ (A i)).row := (sameRows (B i)).1
    rw [rank_transpose,rank_eq_finrank_span_row,finrank_span_eq_card ind,Fintype.card_fin]
  let I := fun i ↦ IP.Greedy.order (overQ (A i))ᵀ (S i) (hr i)
  have facts := fun i ↦ approximationByTUBlocks_aux_normal (good i) (hr i) (S i)
  choose C chart red eq using fun i ↦ (facts i).2
  have mat : SP E (fun i ↦ .mat (overQ (B i))) := data.snd
  have src : SP E (fun i ↦ .mat (overQ (A i))) :=
    mat.pickRows (mat.greedyOrder mat.len.empty (fun _ ↦ rfl))
  have keys := (src.transposed data.fst).greedyOrder mask hr
  have norm := OddPivot.chartCode (H := A) (I := I) keys data.fst src (fun i ↦ (facts i).1)
  refine ⟨r,I,C,keys.both (norm.congr fun i ↦ congrArg Value.mat (eq i)),fun i ↦
    ⟨chart i,(red i).trans (same i),approximationByTUBlocks_aux_pivots (good i) (g i) ?_ (hr i)⟩⟩
  rw [same i,full i]

end

section

variable {Y : Type} {r b : ℕ}

def approximationByTUBlocks_aux_axis (j : Fin r) : Fin (portCount r) :=
  ⟨j.val,by have := j.isLt; unfold portCount; split <;> omega⟩

private theorem approximationByTUBlocks_aux_allowedAxis (hr : r ≤ 2) :
    (allowed (portCount r)).map (read _ (@approximationByTUBlocks_aux_axis r)) = ⊤ := by
  refine eq_top_iff.mpr fun y _ ↦ ?_
  by_cases eq : r = 2
  · subst r
    let x : Fin 3 → ZMod 2 := ![y 0,y 1,-(y 0 + y 1)]
    refine ⟨x,(approximationByTUBlocks_aux_even x).mpr ?_,funext fun j ↦ ?_⟩
    · rw [Fin.sum_univ_three]
      exact add_neg_cancel (y 0 + y 1)
    · fin_cases j <;> rfl
  · have e : portCount r = r := ite_eq_right eq
    let x : Fin (portCount r) → ZMod 2 := fun i ↦ y (Fin.cast e i)
    refine ⟨x,?_,funext fun j ↦ congrArg y (Fin.ext rfl)⟩
    rw [allowed,ite_eq_right (by omega)]
    trivial

private theorem approximationByTUBlocks_aux_keepAxis {V : BinarySpace (Y ⊕ Fin (portCount r))}
    (hr : r ≤ 2) (h : V.map (read _ Sum.inr) = allowed (portCount r)) :
    V.map (read _ (fun j : Fin r ↦ Sum.inr (approximationByTUBlocks_aux_axis j))) = ⊤ := by
  have onto := approximationByTUBlocks_aux_allowedAxis hr
  rw [← h,← Submodule.map_comp] at onto
  exact onto

private def approximationByTUBlocks_aux_eps
    (C : Matrix (Fin b ⊕ Fin r) (Y ⊕ Fin (portCount r)) ℤ) (a : Fin r) : ℤˣ :=
  if h : 2 < portCount r then
    if C (.inr a) (.inr ⟨2,h⟩) = -1 then -1 else 1
  else 1

private theorem approximationByTUBlocks_aux_triangle
    {C : Matrix (Fin b ⊕ Fin 2) (Y ⊕ Fin (portCount 2)) ℤ} (I : Fin b → Y)
    (tu : TU C)
    (pivot : C.submatrix id (Sum.map I approximationByTUBlocks_aux_axis) = 1)
    (ports : (row₂ C).map (read _ Sum.inr) = allowed (portCount 2)) :
    (∀ i, C (.inl i) (.inr ⟨2,by decide⟩) = 0) ∧
    (∀ i, C (.inr i) (.inr ⟨2,by decide⟩) = (approximationByTUBlocks_aux_eps C i : ℤ)) := by
  have atAxis (i : Fin b ⊕ Fin 2) (a : Fin 2) :
      C i (.inr (approximationByTUBlocks_aux_axis a)) =
        if i = .inr a then 1 else 0 := by
    exact (congrFun (congrFun pivot i) (.inr a)).trans (Matrix.one_apply)
  let t : Fin (portCount 2) := ⟨2,by decide⟩
  have even (i : Fin b ⊕ Fin 2) :
      (((if i = .inr 0 then 1 else 0) + (if i = .inr 1 then 1 else 0) + C i (.inr t) : ℤ)
        : ZMod 2) = 0 := by
    have h : (fun j ↦ (C i (.inr j) : ZMod 2)) ∈ allowed (portCount 2) := by
      rw [← ports]
      exact ⟨_,Submodule.subset_span ⟨i,rfl⟩,rfl⟩
    have he := (approximationByTUBlocks_aux_even _).mp h
    rw [Fin.sum_univ_three] at he
    rw [← atAxis i 0,← atAxis i 1,Int.cast_add,Int.cast_add]
    exact he
  constructor
  · intro i
    have h := even (.inl i)
    obtain ⟨s,e⟩ := tu.apply (.inl i) (.inr t)
    change C (.inl i) (.inr t) = 0
    rw [← e] at h ⊢
    cases s <;> first | decide | norm_num at h
  · intro i
    have h := even (.inr i)
    obtain ⟨s,e⟩ := tu.apply (.inr i) (.inr t)
    have eq : C (.inr i) (.inr t) = -1 ∨ C (.inr i) (.inr t) = 1 := by
      rw [← e] at h ⊢
      fin_cases i <;> cases s <;> first | decide | norm_num at h
    change C (.inr i) (.inr t) = _
    rw [approximationByTUBlocks_aux_eps,dite_eq_left t.isLt]
    rcases eq with w | w <;> change C _ (.inr t) = ((if C _ (.inr t) = -1 then -1 else 1 : ℤˣ) : ℤ) <;> simp [w]

end

section

variable {Y : Type} {b r : ℕ}

private abbrev approximationByTUBlocks_aux_raw (I : Fin b → Y)
    (C : Matrix (Fin b ⊕ Fin r) (Y ⊕ Fin (portCount r)) ℤ) : Block Y :=
  ⟨b,r,I,C.submatrix Sum.inl Sum.inl,approximationByTUBlocks_aux_rowSigns
    (C.submatrix Sum.inr Sum.inl) (approximationByTUBlocks_aux_eps C)⟩

private theorem approximationByTUBlocks_aux_flip {X U : Type}
    (C : Matrix X U ℤ) (ξ : U → ℤˣ) (η : X → ℤˣ) :
    row₂ (approximationByTUBlocks_aux_rowSigns (signColumns C ξ) η) = row₂ C := by
  have unit (s : ℤˣ) : ((s : ℤ) : ZMod 2) = 1 := by
    rcases Int.units_eq_one_or s with rfl | rfl <;> decide
  unfold row₂
  have eq : (approximationByTUBlocks_aux_rowSigns (signColumns C ξ) η).map
      (Int.castRingHom (ZMod 2)) = C.map (Int.castRingHom (ZMod 2)) := by
    ext i j
    simp [approximationByTUBlocks_aux_rowSigns,signColumns,unit]
  rw [eq]

private theorem approximationByTUBlocks_aux_rawChart
    {C : Matrix (Fin b ⊕ Fin r) (Y ⊕ Fin (portCount r)) ℤ}
    (I : Fin b → Y) (hr : r ≤ 2) (tu : TU C)
    (pivot : C.submatrix id (Sum.map I approximationByTUBlocks_aux_axis) = 1)
    (ports : (row₂ C).map (read _ Sum.inr) = allowed (portCount r)) :
    let B := approximationByTUBlocks_aux_raw I C
    row₂ B.withPorts = row₂ C ∧ TUChart B.T B.I ∧ B.r ≤ 2 ∧
      (∀ a j, B.A a (B.I j) = 0) ∧ TU B.withPorts := by
  let B := approximationByTUBlocks_aux_raw I C
  let ε := approximationByTUBlocks_aux_eps C
  let ξ : Fin (portCount r) → ℤˣ := fun t ↦ if h : t.val < r then ε ⟨t.val,h⟩ else 1
  let col : Y ⊕ Fin (portCount r) → ℤˣ := Sum.elim (fun _ ↦ 1) ξ
  let row : Fin b ⊕ Fin r → ℤˣ := Sum.elim (fun _ ↦ 1) ε
  have piv (i j) : C i (Sum.map I approximationByTUBlocks_aux_axis j) =
      if i = j then 1 else 0 := by
    exact (congrFun (congrFun pivot i) j).trans (Matrix.one_apply)
  have chart (i j) : C (.inl i) (.inl (I j)) = if i = j then 1 else 0 := by
    simpa using piv (.inl i) (.inl j)
  have outside (i j) : C (.inr i) (.inl (I j)) = 0 := by
    simpa using piv (.inr i) (.inl j)
  have axis (i : Fin b ⊕ Fin r) (a : Fin r) :
      C i (.inr (approximationByTUBlocks_aux_axis a)) =
        if i = .inr a then 1 else 0 := piv i (.inr a)
  have eq : B.withPorts = approximationByTUBlocks_aux_rowSigns (signColumns C col) row := by
    ext (i : Fin b ⊕ Fin r) (y : Y ⊕ Fin (portCount r))
    cases y with
    | inl y =>
      cases i with
      | inl i =>
        change C (.inl i) (.inl y) = (1 : ℤ) * (C (.inl i) (.inl y) * 1)
        simp
      | inr i =>
        change (ε i : ℤ) * C (.inr i) (.inl y) = (ε i : ℤ) * (C (.inr i) (.inl y) * 1)
        rw [mul_one]
    | inr t =>
      have vals : (∀ j, C (.inl j) (.inr t) = 0) ∧ (∀ j, Approx.J r j t =
          (ε j : ℤ) * (C (.inr j) (.inr t) * (ξ t : ℤ))) := by
        by_cases h : t.val < r
        · let a : Fin r := ⟨t.val,h⟩
          have ht : t = approximationByTUBlocks_aux_axis a := Fin.ext rfl
          have ne : a.val ≠ 2 := by omega
          have same : ξ t = ε a := dite_eq_left h
          constructor
          · intro j
            rw [ht,axis,ite_eq_right (by simp)]
          · intro j
            rw [same,ht,axis]
            change (if a.val = j.val ∨ a.val = 2 then (1 : ℤ) else 0) = _
            by_cases q : j = a
            · subst j
              simp [Int.units_coe_mul_self]
            · simp [ne,q,mt Fin.ext (Ne.symm q)]
        · have two : r = 2 := by
            have := t.isLt
            unfold portCount at this
            split at this <;> omega
          subst r
          have ht : t = ⟨2,by decide⟩ := by
            have lt : t.val < 3 := t.isLt
            exact Fin.ext (show t.val = 2 by omega)
          have one : ξ t = 1 := dite_eq_right h
          obtain ⟨zero,sign⟩ := approximationByTUBlocks_aux_triangle I tu pivot ports
          constructor
          · rwa [ht]
          · intro j
            rw [one,ht,sign]
            simp [Approx.J,ε,Int.units_coe_mul_self]
      cases i with
      | inl i =>
        change (0 : ℤ) = 1 * (C (.inl i) (.inr t) * (ξ t : ℤ))
        simp [vals.1]
      | inr i => exact vals.2 i
  change row₂ B.withPorts = _ ∧ TUChart B.T B.I ∧ B.r ≤ 2 ∧
    (∀ a j, B.A a (B.I j) = 0) ∧ TU B.withPorts
  rw [eq,approximationByTUBlocks_aux_flip]
  refine ⟨rfl,⟨tu.submatrix _ _,?_⟩,hr,?_,approximationByTUBlocks_aux_tuRows
    (approximationByTUBlocks_aux_tuCols tu col) row⟩
  · ext i j
    exact (chart i j).trans (Matrix.one_apply).symm
  · intro a j
    simp [B,approximationByTUBlocks_aux_rowSigns,outside]

end

section

variable {d b r : ℕ} {Y : Type} {C : Matrix (Fin d) (Y ⊕ Fin (portCount r)) ℤ}
    {I : Fin d → Y ⊕ Fin (portCount r)}

private theorem approximationByTUBlocks_aux_pivotOnly (hr : r ≤ 2) (chart : TUChart C I)
    (ports : (row₂ C).map (read _ Sum.inr) = allowed (portCount r))
    (axes : ∀ j : Fin r, Sum.inr (approximationByTUBlocks_aux_axis j) ∈ Set.range I)
    {t : Fin (portCount r)} (h : Sum.inr t ∈ Set.range I) : t.val < r := by
  by_contra hn
  have two : r = 2 := by
    have := t.isLt
    unfold portCount at this
    split at this <;> omega
  subst r
  have ht : t = ⟨2,by decide⟩ := by
    have lt : t.val < 3 := t.isLt
    exact Fin.ext (show t.val = 2 by omega)
  subst t
  obtain ⟨i,hi⟩ := h
  have mem : (fun j ↦ (C i (.inr j) : ZMod 2)) ∈ allowed (portCount 2) := by
    rw [← ports]
    exact ⟨_,Submodule.subset_span ⟨i,rfl⟩,rfl⟩
  have val (j) : C i (I j) = if i = j then 1 else 0 :=
    (congrFun (congrFun chart.2 i) j).trans (Matrix.one_apply)
  have ne (j : Fin 2) : C i (.inr (approximationByTUBlocks_aux_axis j)) = 0 := by
    obtain ⟨k,hk⟩ := axes j
    have neq : i ≠ k := by
      rintro rfl
      have eq := congrArg Fin.val (Sum.inr.inj (hi.symm.trans hk))
      change 2 = j.val at eq
      omega
    rw [← hk,val,ite_eq_right neq]
  have eq := (approximationByTUBlocks_aux_even _).mp mem
  rw [Fin.sum_univ_three] at eq
  change (C i (.inr (approximationByTUBlocks_aux_axis (0 : Fin 2))) : ZMod 2) +
      (C i (.inr (approximationByTUBlocks_aux_axis (1 : Fin 2))) : ZMod 2) +
      (C i (.inr ⟨2,by decide⟩) : ZMod 2) = 0 at eq
  rw [ne,ne,← hi,val,ite_eq_left rfl] at eq
  norm_num at eq

private theorem approximationByTUBlocks_aux_injPivot {U : Type} {A : Matrix (Fin d) U ℤ}
    {J : Fin d → U} (chart : TUChart A J) : Function.Injective J := by
  intro i j eq
  have val (a) : A i (J a) = if i = a then 1 else 0 :=
    (congrFun (congrFun chart.2 i) a).trans (Matrix.one_apply)
  by_contra ne
  have h := val i
  rw [eq,val,ite_eq_right ne,ite_eq_left rfl] at h
  exact zero_ne_one h

private theorem approximationByTUBlocks_aux_arrange (hr : r ≤ 2) (chart : TUChart C I)
    (ports : (row₂ C).map (read _ Sum.inr) = allowed (portCount r))
    (J : Fin b ↪ Y)
    (phys : ∀ x, x ∈ Set.range J ↔ Sum.inl x ∈ Set.range I) (u : Fin b → Fin d)
    (v : Fin r → Fin d) (hu : ∀ a, I (u a) = .inl (J a))
    (hv : ∀ j, I (v j) = .inr (approximationByTUBlocks_aux_axis j)) :
    let B := approximationByTUBlocks_aux_raw J (C.submatrix (Sum.elim u v) id)
    row₂ B.withPorts = row₂ C ∧ TUChart B.T B.I ∧ B.r ≤ 2 ∧
      (∀ a j, B.A a (B.I j) = 0) ∧ TU B.withPorts := by
  let f := Sum.elim u v
  have eq (a) : I (f a) = Sum.map J approximationByTUBlocks_aux_axis a := by
    cases a with
    | inl i => exact hu i
    | inr i => exact hv i
  have inj : Function.Injective f := by
    intro a b h
    have q := (eq a).symm.trans ((congrArg I h).trans (eq b))
    rcases a with i|i <;> rcases b with j|j <;> simp only [Sum.map_inl,Sum.map_inr] at q
    · exact congrArg Sum.inl (J.injective (Sum.inl.inj q))
    · cases q
    · cases q
    · have eqv := congrArg Fin.val (Sum.inr.inj q)
      exact congrArg Sum.inr (Fin.ext eqv)
  have surj : Function.Surjective f := by
    intro i
    cases h : I i with
    | inl x =>
      obtain ⟨j,rfl⟩ := (phys x).mpr ⟨i,h⟩
      exact ⟨.inl j,approximationByTUBlocks_aux_injPivot chart ((hu j).trans h.symm)⟩
    | inr t =>
      have ht := approximationByTUBlocks_aux_pivotOnly hr chart ports
        (fun j ↦ ⟨v j,hv j⟩) ⟨i,h⟩
      exact ⟨.inr ⟨t.val,ht⟩,approximationByTUBlocks_aux_injPivot chart
        ((hv ⟨t.val,ht⟩).trans h.symm)⟩
  have pivot : (C.submatrix f id).submatrix id (Sum.map J approximationByTUBlocks_aux_axis) = 1 := by
    ext a b
    change C (f a) (Sum.map J approximationByTUBlocks_aux_axis b) = _
    rw [← eq b]
    have h : C (f a) (I (f b)) = (1 : Matrix (Fin d) (Fin d) ℤ) (f a) (f b) :=
      congrFun (congrFun chart.2 (f a)) (f b)
    simp only [h,Matrix.one_apply,inj.eq_iff]
  have same : row₂ (C.submatrix f id) = row₂ C := by
    change Submodule.span (ZMod 2) (Set.range ((C.map (Int.castRingHom (ZMod 2))).row ∘ f)) = _
    rw [surj.range_comp]
    rfl
  have h := approximationByTUBlocks_aux_rawChart J hr (chart.1.submatrix f id) pivot
    (by rw [same]; exact ports)
  exact ⟨h.1.trans same,h.2⟩

end

section

variable {Ω : Type} {E : Env Ω} {n d r : Ω → ℕ}
    {I : ∀ i, Fin (d i) → Fin (n i) ⊕ Fin (portCount (r i))}
    {C : ∀ i, Matrix (Fin (d i)) (Fin (n i) ⊕ Fin (portCount (r i))) ℤ}

private theorem approximationByTUBlocks_aux_findRow
    {x : ∀ i, Fin (n i) ⊕ Fin (portCount (r i))}
    (keys : SP E (fun i ↦ .indices fun j ↦ (finSumFinEquiv (I i j)).val))
    (pos : SP E (fun i ↦ .idx (finSumFinEquiv (x i)).val))
    (ex : ∀ i, ∃ j, I i j = x i) :
    SP E (fun i ↦ .idx (pick (ex i)).val) := by
  refine keys.len.selectIndex ex fun _ f a ↦ ?_
  have key := (keys.pull f).get (i := fun i ↦ i.2) a
  exact (key.eqFin (pos.pull f)).iff fun _ ↦ finSumFinEquiv.injective.eq_iff

private theorem approximationByTUBlocks_aux_thirdSign
    {a : ∀ i, Fin (d i)}
    (cols : SP E (fun i ↦ .idx (n i))) (ports : SP E (fun i ↦ .idx (portCount (r i))))
    (row : SP E (fun i ↦ .integerVector fun j ↦ C i (a i) (finSumFinEquiv.symm j))) :
    SP E (fun i ↦ .bit (decide ((if h : 2 < portCount (r i) then
      if C i (a i) (.inr ⟨2,h⟩) = -1 then (-1 : ℤˣ) else 1
      else 1) = -1))) := by
  refine (ports.any (R := fun i j ↦ j.val = 2 ∧ C i (a i) (.inr j) = -1)
    fun F f j ↦ ?_).iff fun i ↦ ?_
  · have cell := (row.pull f).entry
      (j := fun i ↦ i.2.natAdd (n i.1)) ((cols.pull f).add j)
    refine ((j.eq (Run.const F 2)).conj (Q := fun _ _ ↦ True)
      (cell.eqQ (Run.oneQ F).negQ)).iff fun i ↦ ?_
    simp [finSumFinEquiv_symm_apply_natAdd]
    intro _
    exact_mod_cast (Iff.rfl : (C i.1 (a i.1) (.inr i.2) = -1) ↔ _)
  · have one_ne_neg_one : (1 : ℤˣ) ≠ -1 := by decide
    split
    next h =>
      have iff : (∃ j : Fin (portCount (r i)), j.val = 2 ∧ C i (a i) (.inr j) = -1) ↔
          C i (a i) (.inr ⟨2,h⟩) = -1 := by
        refine ⟨?_,fun t ↦ ⟨_,rfl,t⟩⟩
        rintro ⟨j,e,t⟩
        rwa [← show j = ⟨2,h⟩ from Fin.ext e]
      rw [iff]
      split <;> simp_all
    next h =>
      simp only [one_ne_neg_one,iff_false]
      rintro ⟨j,e,_⟩
      omega

private def approximationByTUBlocks_aux_chartSpec {Y : Type} (B : Block Y) :=
  TUChart B.T B.I ∧ B.r ≤ 2 ∧ (∀ a j, B.A a (B.I j) = 0) ∧ TU B.withPorts

private theorem approximationByTUBlocks_aux_arrangeCode
    (cols : SP E (fun i ↦ .idx (n i))) (ports : SP E (fun i ↦ .idx (portCount (r i))))
    (axes : SP E (fun i ↦ .idx (r i)))
    (keys : SP E (fun i ↦ .indices fun j ↦ (finSumFinEquiv (I i j)).val))
    (mat : SP E (fun i ↦ .integerMatrix ((C i).submatrix id finSumFinEquiv.symm)))
    (hr : ∀ i, r i ≤ 2) (chart : ∀ i, TUChart (C i) (I i))
    (onto : ∀ i, (row₂ (C i)).map (read _ Sum.inr) = allowed (portCount (r i)))
    (inc : ∀ i j, Sum.inr (approximationByTUBlocks_aux_axis j) ∈ Set.range (I i)) :
    ∃ B : ∀ i, Block (Fin (n i)), SP E (fun i ↦ approximationByTUBlocks_aux_blockData (B i)) ∧
      ∀ i, (B i).r = r i ∧ HEq (row₂ (B i).withPorts) (row₂ (C i)) ∧
        approximationByTUBlocks_aux_chartSpec (B i) := by
  let S := fun i ↦ Finset.univ.filter (fun x ↦ Sum.inl x ∈ Set.range (I i))
  let b := fun i ↦ (S i).card
  let J := fun i ↦ ((S i).orderEmbOfFin rfl).toEmbedding
  have phys (i x) : x ∈ Set.range (J i) ↔ Sum.inl x ∈ Set.range (I i) := by
    change x ∈ Set.range ((S i).orderEmbOfFin rfl) ↔ _
    rw [Finset.range_orderEmbOfFin]
    simp [S]
  have ex (i) (j : Fin (b i)) : ∃ a, I i a = Sum.inl (J i j) :=
    (phys i _).mp ⟨j,rfl⟩
  let u := fun i j ↦ pick (ex i j)
  let v := fun i j ↦ pick (inc i j)
  let B := fun i ↦ approximationByTUBlocks_aux_raw (J i)
    ((C i).submatrix (Sum.elim (u i) (v i)) id)
  refine ⟨B,?_,fun i ↦ ?_⟩
  · have bits : SP E (fun i ↦ .mask (S i)) := by
      refine cols.vec fun F f x ↦ ?_
      refine ((keys.len.pull f).any (R := fun i j ↦ I i.1 j = .inl i.2) fun G g j ↦ ?_).iff
        fun i ↦ by simp [S,Set.mem_range]
      have p := (keys.pull (g.trans f)).get (i := fun i ↦ i.2) j
      have q : SP G (fun i ↦ .idx (finSumFinEquiv
          (Sum.inl i.1.2 : Fin (n i.1.1) ⊕ Fin (portCount (r i.1.1)))).val) := x.pull g
      exact (p.eqFin q).iff fun _ ↦ finSumFinEquiv.injective.eq_iff
    have ids := bits.orderedIndices (r := b) fun _ ↦ rfl
    refine ids.both (Q := fun _ _ ↦ True) (Run.both (P := fun _ _ ↦ True)
      (Q := fun _ _ ↦ True) ?_ ?_)
    · refine ids.len.vec fun F f j ↦ ?_
      have x := (ids.pull f).get (i := fun i ↦ i.2) j
      have rid := approximationByTUBlocks_aux_findRow (I := fun i : Steps b ↦ I i.1)
        (x := fun i ↦ .inl (J i.1 i.2)) (keys.pull f) x fun i ↦ ex i.1 i.2
      have row := (mat.pull f).get (i := fun i ↦ u i.1 i.2) rid
      refine (cols.pull f).vec fun _ g a ↦ ?_
      refine ((row.pull g).entry (j := fun i ↦ i.2.castAdd (portCount (r i.1.1))) a).congr
        fun i ↦ ?_
      simp only [submatrix_apply,finSumFinEquiv_symm_apply_castAdd]
      rfl
    · refine axes.vec fun F f j ↦ ?_
      have rid := approximationByTUBlocks_aux_findRow (I := fun i : Steps r ↦ I i.1)
        (x := fun i ↦ .inr (approximationByTUBlocks_aux_axis i.2))
        (keys.pull f) ((cols.pull f).add j) fun i ↦ inc i.1 i.2
      have row := (mat.pull f).get (i := fun i ↦ v i.1 i.2) rid
      have sign := approximationByTUBlocks_aux_thirdSign
        (C := fun i : Steps r ↦ C i.1) (a := fun i ↦ v i.1 i.2) (cols.pull f) (ports.pull f) row
      refine (cols.pull f).vec fun _ g a ↦ ?_
      have cell := (row.pull g).entry (j := fun i ↦ i.2.castAdd (portCount (r i.1.1))) a
      refine (approximationByTUBlocks_aux_signEntry
        cell (sign.pull g)).congr fun i ↦ ?_
      simp only [submatrix_apply,finSumFinEquiv_symm_apply_castAdd]
      exact congrArg Value.rat (congrArg (Int.cast : ℤ → ℚ) (mul_comm _ _))
  · have h := approximationByTUBlocks_aux_arrange (hr i) (chart i) (onto i) (J i)
      (phys i) (u i) (v i) (fun j ↦ pick_spec (ex i j)) (fun j ↦ pick_spec (inc i j))
    exact ⟨rfl,heq_of_eq h.1,h.2⟩

end

section

variable {Ω : Type} {E : Env Ω} {n m r : Ω → ℕ}
    {M : ∀ i, Matrix (Fin (m i)) (Fin (n i) ⊕ Fin (portCount (r i))) ℤ}

private theorem approximationByTUBlocks_aux_sumChart
    (cols : SP E (fun i ↦ .idx (n i))) (ports : SP E (fun i ↦ .idx (portCount (r i))))
    (axes : SP E (fun i ↦ .idx (r i)))
    (mat : SP E (fun i ↦ .integerMatrix ((M i).submatrix id finSumFinEquiv.symm)))
    (hr : ∀ i, r i ≤ 2) (tu : ∀ i, TU (M i))
    (onto : ∀ i, (row₂ (M i)).map (read _ Sum.inr) = allowed (portCount (r i))) :
    ∃ B : ∀ i, Block (Fin (n i)), SP E (fun i ↦ approximationByTUBlocks_aux_blockData (B i)) ∧
      ∀ i, portCount (B i).r = portCount (r i) ∧ HEq (row₂ (B i).withPorts) (row₂ (M i)) ∧
        approximationByTUBlocks_aux_chartSpec (B i) := by
  let e := fun i ↦ (finSumFinEquiv (m := n i) (n := portCount (r i)))
  let g := fun i (j : Fin (r i)) ↦ e i (.inr (approximationByTUBlocks_aux_axis j))
  let A := fun i ↦ (M i).submatrix id (e i).symm
  have mask : SP E (fun i ↦ .mask (Finset.univ.image (g i))) := by
    refine (cols.add ports).vec fun F f x ↦ ?_
    refine ((axes.pull f).any (R := fun i j ↦ g i.1 j = i.2)
      fun _ h a ↦ ?_).iff fun i ↦ by simp
    exact (((cols.pull (h.trans f)).add a).eq (x.pull h)).iff fun i ↦
      (Fin.ext_iff (a := g i.1.1 i.2) (b := i.1.2)).symm
  have full (i) : (row₂ (A i)).map (read _ (g i)) = ⊤ := by
    rw [← show row₂ ((A i).submatrix id (g i)) =
      (row₂ (A i)).map (read _ (g i)) from Replication.span_read (K := ZMod 2) _ _]
    have eq : (A i).submatrix id (g i) = (M i).submatrix id
        (fun j : Fin (r i) ↦ Sum.inr (approximationByTUBlocks_aux_axis j)) := by
      ext a j
      simp [A,g]
    rw [eq]
    exact (Replication.span_read (K := ZMod 2) _ _).trans
      (approximationByTUBlocks_aux_keepAxis (hr i) (onto i))
  obtain ⟨d,I,C,run,facts⟩ := approximationByTUBlocks_aux_standard (B := A) (g := g)
    ((cols.add ports).both mat) mask (fun i ↦ (tu i).submatrix _ _) full
  let J := fun i j ↦ (e i).symm (I i j)
  let T := fun i ↦ (C i).submatrix id (e i)
  have norm (i) : (T i).submatrix id (e i).symm = C i := by
    ext a j
    simp [T]
  have same (i) : row₂ (T i) = row₂ (M i) := by
    have eq : (A i).submatrix id (e i) = M i := by ext a j; simp [A]
    have h := congrArg (fun V ↦ Replication.copies V (e i)) (facts i).2.1
    exact (Replication.span_read (K := ZMod 2) (C i) (e i)).trans
      (h.trans ((Replication.span_read (K := ZMod 2) (A i) (e i)).symm.trans (congrArg row₂ eq)))
  have chart (i) : TUChart (T i) (J i) := by
    refine ⟨(facts i).1.1.submatrix _ _,?_⟩
    rw [← (facts i).1.2]
    ext a j
    simp [T,J]
  have inc (i) (j : Fin (r i)) :
      Sum.inr (approximationByTUBlocks_aux_axis j) ∈ Set.range (J i) := by
    obtain ⟨a,ha⟩ := (facts i).2.2 (show g i j ∈ Set.range (g i) from ⟨_,rfl⟩)
    exact ⟨a,by simp [J,ha,g]⟩
  obtain ⟨B,out,h⟩ := approximationByTUBlocks_aux_arrangeCode (I := J) (C := T)
    cols ports axes (run.fst.congr fun i ↦ by simp [J,e]) (run.snd.congr fun i ↦
      congrArg Value.integerMatrix (norm i).symm) hr chart (fun i ↦ by rw [same i,onto i]) inc
  exact ⟨B,out,fun i ↦ ⟨congrArg portCount (h i).1,
    (h i).2.1.trans (heq_of_eq (same i)),(h i).2.2⟩⟩

end

section

open private index_small block from GroupOptimization.Minimization.Loops

private theorem approximationByTUBlocks_aux_vecEx {Ω : Type} {E : Env Ω} {n : Ω → ℕ}
    {α : Steps n → Type} {P : ∀ i, α i → Prop} {v : ∀ i, α i → Value}
    (count : SP E (fun u ↦ .idx (n u)))
    (body : ∀ D : Env (Steps n), Lift D E Sigma.fst →
      SP D (fun i ↦ .idx i.2.val) → ∃ x : ∀ i, α i, SP D (fun i ↦ v i (x i)) ∧ ∀ i, P i (x i)) :
    ∃ x : ∀ i, α i, SP E (fun u ↦ .vec (n u) fun j ↦ v ⟨u,j⟩ (x ⟨u,j⟩)) ∧ ∀ i, P i (x i) := by
  have hn := count.idx_time
  let D : Env (Steps n) :=
    ⟨fun i ↦ E.oracle i.1, fun i ↦ E.N i.1, fun i ↦ .pair (E.src i.1) (.idx i.2.val),
      fun i ↦ E.pre i.1, ((E.words.pull Sigma.fst).add (index_small hn)).add (.const 1),
      (E.width.pull Sigma.fst).max (.const 0)⟩
  have hi : SP D (fun i ↦ .pair (E.src i.1) (.idx i.2.val)) := Run.arg D
  have hl : Lift D E Sigma.fst := ⟨fun _ ↦ rfl,rfl,fun _ _ t ↦ t,hi.fst⟩
  obtain ⟨x,run,h⟩ := body D hl hi.snd
  obtain ⟨p,a,he,ha,_⟩ := count
  obtain ⟨q,b,hf,hb,_⟩ := run
  exact ⟨x,⟨.tab p q,_,fun u ↦ .tab (he u) fun i ↦ hf ⟨u,i⟩,
    block hn ha hb rfl (fun _ _ t _ ↦ t.1),fun _ _ _ ↦ trivial⟩,h⟩

end

abbrev approximationByTUBlocks_aux_rename {X Y : Type} (B : Block X) (e : Y ≃ X) :
    Block Y := ⟨B.b,B.r,e.symm ∘ B.I,B.T.submatrix id e,B.A.submatrix id e⟩

private theorem approximationByTUBlocks_aux_renamePorts {X Y : Type} (B : Block X) (e : Y ≃ X) :
    (approximationByTUBlocks_aux_rename B e).withPorts =
      B.withPorts.submatrix id (Sum.map e id) := by
  ext i j
  cases i <;> cases j <;> rfl

private theorem approximationByTUBlocks_aux_renameSpec {X Y : Type} (B : Block X) (e : Y ≃ X)
    (h : approximationByTUBlocks_aux_chartSpec B) :
    approximationByTUBlocks_aux_chartSpec (approximationByTUBlocks_aux_rename B e) := by
  refine ⟨⟨h.1.1.submatrix _ _,?_⟩,h.2.1,?_,?_⟩
  · rw [← h.1.2]
    ext i j
    simp [approximationByTUBlocks_aux_rename]
  · intro i j
    change B.A i (e (e.symm (B.I j))) = 0
    rw [Equiv.apply_symm_apply,h.2.2.1]
  · rw [approximationByTUBlocks_aux_renamePorts]
    exact h.2.2.2.submatrix _ _

def approximationByTUBlocks_aux_chartData {n : ℕ} {X : Set (Fin n)} (B : Block X) :=
  approximationByTUBlocks_aux_blockData (approximationByTUBlocks_aux_rename B
    (approximationByTUBlocks_aux_labelsOf X))

private theorem approximationByTUBlocks_aux_renameBack {n : ℕ} {X : Set (Fin n)}
    (B : Block (Fin X.toFinset.card)) :
    approximationByTUBlocks_aux_chartData (approximationByTUBlocks_aux_rename B
      (approximationByTUBlocks_aux_labelsOf X).symm) = approximationByTUBlocks_aux_blockData B := by
  let e := approximationByTUBlocks_aux_labelsOf X
  have h : approximationByTUBlocks_aux_rename (approximationByTUBlocks_aux_rename B e.symm) e = B := by
    cases B
    simp [approximationByTUBlocks_aux_rename,Function.comp_def,submatrix_submatrix]
    exact ⟨submatrix_id_id _,submatrix_id_id _⟩
  exact congrArg approximationByTUBlocks_aux_blockData h

private theorem approximationByTUBlocks_aux_backRows {n m p : ℕ} {X : Set (Fin n)}
    {M : Matrix (Fin m) (↥X ⊕ Fin p) ℤ} {B : Block (Fin X.toFinset.card)}
    (hp : portCount B.r = p)
    (h : HEq (row₂ B.withPorts) (row₂ (M.submatrix id
      (Sum.map (approximationByTUBlocks_aux_labelsOf X) id)))) :
    HEq (row₂ (approximationByTUBlocks_aux_rename B
      (approximationByTUBlocks_aux_labelsOf X).symm).withPorts) (row₂ M) := by
  subst p
  let e := approximationByTUBlocks_aux_labelsOf X
  let f := Sum.map e.symm (id : Fin (portCount B.r) → _)
  have hmap {R A D : Type} (N : Matrix R A ℤ) (g : D → A) :
      row₂ (N.submatrix id g) = (row₂ N).map (read _ g) := by
    unfold row₂
    rw [Submodule.map_span,← Set.range_comp]
    rfl
  have eq : (M.submatrix id (Sum.map e id)).submatrix id f = M := by
    ext i j
    cases j <;> simp [f]
  apply heq_of_eq
  rw [approximationByTUBlocks_aux_renamePorts]
  change row₂ (B.withPorts.submatrix id f) = row₂ M
  rw [hmap,eq_of_heq h,← hmap,eq]

section

variable {Ω : Type} {E : Env Ω} {n m p : Ω → ℕ}
    {X : ∀ i, Set (Fin (n i))}
    {M : ∀ i, Matrix (Fin (m i)) (↥(X i) ⊕ Fin (p i)) ℤ}

private theorem approximationByTUBlocks_aux_compact
    (mask : SP E (fun i ↦ .vec (n i) fun j ↦ .bit (decide (j ∈ X i))))
    (src : SP E (fun i ↦ .vec (m i) fun a ↦ .pair
      (.vec (n i) fun j ↦ if h : j ∈ X i then .rat (M i a (.inl ⟨j,h⟩)) else .bit false)
      (.vec (p i) fun j ↦ .rat (M i a (.inr j))))) :
    SP E (fun i ↦ .pair (.idx (X i).toFinset.card) (.integerMatrix
      (((M i).submatrix id (Sum.map (approximationByTUBlocks_aux_labelsOf (X i)) id)).submatrix
        id finSumFinEquiv.symm))) := by
  let e := fun i ↦ approximationByTUBlocks_aux_labelsOf (X i)
  have set : SP E (fun i ↦ .mask (X i).toFinset) := mask.congr fun _ ↦ by simp [Value.mask]
  have ids := set.orderedIndices (r := fun i ↦ (X i).toFinset.card) fun _ ↦ rfl
  refine ids.len.both (Q := fun _ _ ↦ True) (src.len.vec fun F f a ↦ ?_)
  have row := (src.pull f).get (i := fun i ↦ i.2) a
  have left : SP F (fun i ↦ .vec (X i.1).toFinset.card fun j ↦
      .rat (M i.1 i.2 (.inl (e i.1 j)))) := by
    refine (ids.len.pull f).vec fun G g j ↦ ?_
    have key := (ids.pull (g.trans f)).get (i := fun i ↦ i.2) j
    refine ((row.fst.pull g).get (i := fun i ↦ (e i.1.1 i.2).val) key).congr fun i ↦ ?_
    rw [dite_eq_left (e i.1.1 i.2).property]
  refine (left.appendArray row.snd).congr fun i ↦ congrArg (Value.vec _) ?_
  funext j
  induction j using Fin.addCases with
  | left j => simp [e]
  | right j => simp

private theorem approximationByTUBlocks_aux_makeChart
    (mask : SP E (fun i ↦ .vec (n i) fun j ↦ .bit (decide (j ∈ X i))))
    (ports : SP E (fun i ↦ .idx (p i)))
    (src : SP E (fun i ↦ .vec (m i) fun a ↦ .pair
      (.vec (n i) fun j ↦ if h : j ∈ X i then .rat (M i a (.inl ⟨j,h⟩)) else .bit false)
      (.vec (p i) fun j ↦ .rat (M i a (.inr j)))))
    (sizes : ∀ i, p i = 0 ∨ p i = 1 ∨ p i = 3) (tu : ∀ i, TU (M i))
    (onto : ∀ i, (row₂ (M i)).map (read _ Sum.inr) = allowed (p i)) :
    ∃ B : ∀ i, Block (X i), SP E (fun i ↦ approximationByTUBlocks_aux_chartData (B i)) ∧
      ∀ i, portCount (B i).r = p i ∧ HEq (row₂ (B i).withPorts) (row₂ (M i)) ∧
        approximationByTUBlocks_aux_chartSpec (B i) := by
  obtain ⟨r,hp,hr,axes⟩ : ∃ r : Ω → ℕ, p = (fun i ↦ portCount (r i)) ∧
      (∀ i, r i ≤ 2) ∧ SP E (fun i ↦ .idx (r i)) := by
    refine ⟨fun i ↦ if p i = 3 then 2 else p i,?_,?_,
      (ports.eq (Run.const E 3)).iteIdx (Run.const E 2) ports⟩
    · funext i
      rcases sizes i with h|h|h <;> simp [h,portCount]
    · intro i
      rcases sizes i with h|h|h <;> simp [h]
  subst p
  let e := fun i ↦ approximationByTUBlocks_aux_labelsOf (X i)
  let A := fun i ↦ (M i).submatrix id (Sum.map (e i) id)
  have full (i) : (row₂ (A i)).map (read _ Sum.inr) = allowed (portCount (r i)) := by
    rw [← onto i]
    exact (Replication.span_read (K := ZMod 2) (A i) Sum.inr).symm.trans
      (Replication.span_read (K := ZMod 2) (M i) Sum.inr)
  have compact := approximationByTUBlocks_aux_compact (M := M) (X := X) mask src
  obtain ⟨B,code,h⟩ := approximationByTUBlocks_aux_sumChart (M := A)
    compact.fst ports axes compact.snd hr (fun i ↦ (tu i).submatrix _ _) full
  exact ⟨fun i ↦ approximationByTUBlocks_aux_rename (B i) (e i).symm,
    code.congr fun i ↦ (approximationByTUBlocks_aux_renameBack (B i)).symm,fun i ↦
    ⟨(h i).1,approximationByTUBlocks_aux_backRows (M := M i) (h i).1 (h i).2.1,
      approximationByTUBlocks_aux_renameSpec (B i) _ (h i).2.2⟩⟩

end

private def approximationByTUBlocks_aux_chartProgram (c₀ : ℕ) : Prop :=
  ∀ {Ω : Type} {E : Env Ω} {n k s : Ω → ℕ} (C : ∀ i, Charts (n i) (k i))
    (E₀ : ∀ i, Set (Fin (n i)))
    (L : ∀ i, RationalSpace (Fin (n i))) (V : ∀ i, BinarySpace (Fin (n i)))
    (H : ∀ i, Graph ((C i).ports (E₀ i)).Center) (A : ∀ i, Matrix (Fin (s i)) (Fin (n i)) ℤ),
    E.pre = (fun _ _ ↦ True) → (∀ i, row (A i) = L i) →
    (∀ i, (C i).BranchCharts (E₀ i) (L i) (V i) (H i)) →
    Act E (fun _ ↦ Seed.seed true) → Act E (fun i ↦ OddPivot.input (A i)) →
    Act E (fun i ↦ approximationByTUBlocks_aux_branchMasks ((C i).ports (E₀ i))) →
    Act E (fun i ↦ .idx (H i).vertices) →
    Act E (fun i ↦ ((C i).ports (E₀ i)).centerData (approximationByTUBlocks_aux_ends (H i))) →
    Act E (fun i ↦ .vec (k i) fun j ↦ approximationByTUBlocks_aux_chartData ((C i).block j)) →
    ProgramBounds.ComputesProgram E (fun i ↦
      approximationByTUBlocks_aux_target c₀ (L i) (V i))

private theorem approximationByTUBlocks_aux_asCharts {c₀ : ℕ}
    (body : approximationByTUBlocks_aux_chartProgram c₀)
    {Ω : Type} {E : Env Ω} {n k s : Ω → ℕ} (C : ∀ i, Charts (n i) (k i))
    (E₀ : ∀ i, Set (Fin (n i))) (p : ∀ i, Fin (k i) → ℕ)
    (L : ∀ i, RationalSpace (Fin (n i))) (V : ∀ i, BinarySpace (Fin (n i)))
    (H : ∀ i, Graph (Ports.mk (E₀ i) (C i).X (p i)).Center)
    (A : ∀ i, Matrix (Fin (s i)) (Fin (n i)) ℤ)
    (W : ∀ i j, BinarySpace ((Ports.mk (E₀ i) (C i).X (p i)).Side j))
    (hp : ∀ i j, portCount ((C i).block j).r = p i j ∧
      HEq ((C i).spaces j) (W i j) ∧ approximationByTUBlocks_aux_chartSpec ((C i).block j))
    (ok : ∀ i, let D := Ports.mk (E₀ i) (C i).X (p i)
               D.GraphicCenter (L i) (V i) (H i) (W i) ∧ D.PhysicalParts (V i) (W i) ∧
                 D.Extends (H i).cut (W i))
    (pre : E.pre = (fun _ _ ↦ True)) (basis : ∀ i, row (A i) = L i)
    (seed : Act E (fun _ ↦ Seed.seed true)) (mat : Act E (fun i ↦ OddPivot.input (A i)))
    (masks : Act E (fun i ↦ approximationByTUBlocks_aux_branchMasks ((C i).ports (E₀ i))))
    (size : Act E (fun i ↦ .idx (H i).vertices))
    (graph : Act E (fun i ↦ (Ports.mk (E₀ i) (C i).X (p i)).centerData
      (approximationByTUBlocks_aux_ends (H i))))
    (charts : Act E (fun i ↦ .vec (k i) fun j ↦ approximationByTUBlocks_aux_chartData
      ((C i).block j))) :
    ProgramBounds.ComputesProgram E (fun i ↦
      approximationByTUBlocks_aux_target c₀ (L i) (V i)) := by
  have e : p = fun i j ↦ portCount ((C i).block j).r :=
    funext fun i ↦ funext fun j ↦ (hp i j).1.symm
  subst p
  have w : W = fun i j ↦ (C i).spaces j :=
    funext fun i ↦ funext fun j ↦ (eq_of_heq (hp i j).2.1).symm
  subst W
  exact body C E₀ L V H A pre basis (fun i ↦ ⟨(ok i).1,(ok i).2.1,(ok i).2.2,
    fun j ↦ (hp i j).2.2⟩) seed mat masks size graph charts

theorem approximationByTUBlocks_aux_normalize {c₀ : ℕ}
    (body : approximationByTUBlocks_aux_chartProgram c₀) :
    approximationByTUBlocks_aux_reducedProgram c₀ := by
  intro Ω E n k s D L V H A m B u pre basis tu ok seed mat masks size graph branches
  obtain ⟨_,src⟩ := masks.snd.pair branches
  let F : Env Ω := ⟨fun _ ↦ silent,E.N,fun i ↦ .pair
    (.vec (k i) fun j ↦ .vec (n i) fun x ↦ .bit (decide (x ∈ (D i).X j)))
    (.vec (k i) fun j ↦ (D i).branchData j (u i j) (B i j)),
    E.pre,src.out.1,src.out.2⟩
  let X := fun i : Steps k ↦ (D i.1).X i.2
  let P := fun (i : Steps k) (b : Block (X i)) ↦
    portCount b.r = (D i.1).p i.2 ∧ HEq (row₂ b.withPorts) (row₂ (B i.1 i.2)) ∧
      approximationByTUBlocks_aux_chartSpec b
  have readings (i : Steps k) := (ok i.1).1.2.2.2.2.2.2.2.1 i.2
  have h := approximationByTUBlocks_aux_vecEx (E := F) (n := k)
    (α := fun i ↦ Block (X i)) (P := P) (v := fun _ b ↦ approximationByTUBlocks_aux_chartData b)
    (Run.arg F).snd.len (by
      intro G f j
      have row := ((Run.arg F).snd.pull f).get (i := fun i ↦ i.2) j
      have mask := ((Run.arg F).fst.pull f).get (i := fun i ↦ i.2) j
      exact approximationByTUBlocks_aux_makeChart (X := X) (M := fun i ↦ B i.1 i.2)
        mask row.snd.fst row.snd.snd (fun i ↦ (readings i).1) (fun i ↦ tu i.1 i.2)
        (fun i ↦ (readings i).2.1))
  obtain ⟨b,out,good⟩ := h
  let C := fun i ↦ (⟨(D i).X,fun j ↦ b ⟨i,j⟩⟩ : Charts (n i) (k i))
  have ⟨_,z⟩ := seed
  obtain ⟨_,prog⟩ := Seed.Integral.simulated (out.integer (fun _ ↦ rfl))
  exact approximationByTUBlocks_aux_asCharts body C (fun i ↦ (D i).E₀) (fun i ↦ (D i).p)
    L V H A (fun i j ↦ row₂ (B i j)) (fun i j ↦ good ⟨i,j⟩) ok pre basis seed mat masks size graph
    ⟨_,(z.pair src).comp prog⟩

/-! ## Restricting ports to connected components -/

section

variable {X Y : Type} [Fintype Y] {r : ℕ} {A : Matrix (Fin r) Y ℤ}

omit [Fintype Y] in
/-- In a single column all nonzero entries of the port rows agree.
The extra interval column rules out opposite signs. -/
private theorem approximationByTUBlocks_aux_agree
    (hr : r ≤ 2) (tu : TU (A.fromCols (Approx.J r)))
    (a i : Fin r) (y : Y) (ha : A a y ≠ 0) (hi : A i y ≠ 0) :
    A a y = A i y := by
  by_cases e : a = i
  · rw [e]
  have ne := mt Fin.ext e
  have h : r = 2 := by omega
  subst r
  let t : Fin (portCount 2) := ⟨2,by decide⟩
  obtain ⟨s,hs⟩ := (isTotallyUnimodular_iff _).mp tu 2 ![a,i] ![Sum.inl y,Sum.inr t]
  have h : (s : ℤ) = A a y - A i y := by
    rw [det_fin_two] at hs
    simpa [Approx.J,t] using hs
  have unit (x : Fin 2) : A x y = 0 ∨ A x y = 1 ∨ A x y = -1 := by
    obtain ⟨u,hu⟩ := tu.apply x (.inl y)
    change (u : ℤ) = A x y at hu
    rw [← hu]
    cases u <;> decide
  have h₁ := unit a
  have h₂ := unit i
  cases s <;> norm_num at h <;> omega

private theorem approximationByTUBlocks_aux_rankOne
    (hr : r ≤ 2) (tu : TU (A.fromCols (Approx.J r)))
    (rank : (overQ A).rank = 1) :
    ∃ (a : Fin r) (t : Fin (portCount r)), Approx.J r a t = 1 ∧
      (∃ y, A a y ≠ 0) ∧ ∀ i y, A i y = Approx.J r i t * A a y := by
  rw [rank_eq_finrank_span_row] at rank
  obtain ⟨a,x,ha⟩ : ∃ a x, A a x ≠ 0 := by
    by_contra! zero
    have h : Submodule.span ℚ (Set.range (overQ A).row) = ⊥ := by
      apply eq_bot_iff.mpr
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact show (overQ A).row i = 0 from funext fun y ↦ by
        change (A i y : ℚ) = 0
        rw [zero,Int.cast_zero]
    rw [h,finrank_bot] at rank
    exact Nat.zero_ne_one rank
  have ax : (overQ A).row a x ≠ 0 := Int.cast_ne_zero.mpr ha
  have nonzero : (overQ A).row a ≠ 0 := fun h ↦ ax (congrFun h x)
  have gen : ℚ ∙ (overQ A).row a = Submodule.span ℚ (Set.range (overQ A).row) := by
    apply Submodule.eq_of_le_of_finrank_le
    · exact Submodule.span_mono (Set.singleton_subset_iff.mpr ⟨a,rfl⟩)
    rw [finrank_span_singleton nonzero,rank]
  let bit := fun i ↦ A i x ≠ 0
  obtain ⟨t,spec⟩ : ∃ t : Fin (portCount r), ∀ i, Approx.J r i t =
      if bit i then 1 else 0 := by
    by_cases h : ∀ i, bit i
    · by_cases h₂ : r = 2
      · subst r
        exact ⟨⟨2,by decide⟩,fun i ↦ by simp [Approx.J,h]⟩
      · refine ⟨approximationByTUBlocks_aux_axis a,fun i ↦ ?_⟩
        have e : i = a := Fin.ext (by omega)
        simp [Approx.J,approximationByTUBlocks_aux_axis,h,e]
    · push Not at h
      obtain ⟨b,hb⟩ := h
      have ab : a.val ≠ b.val := fun e ↦ hb ((Fin.ext e : a = b) ▸ ha)
      refine ⟨approximationByTUBlocks_aux_axis a,fun i ↦ ?_⟩
      have alt : i = a ∨ i = b := by
        by_cases e : i.val = a.val
        · exact Or.inl (Fin.ext e)
        exact Or.inr (Fin.ext (by omega))
      rcases alt with e|e
      · simp [Approx.J,approximationByTUBlocks_aux_axis,e,show bit a from ha]
      · simp [Approx.J,approximationByTUBlocks_aux_axis,e,hb,ab,show a.val ≠ 2 by omega]
  refine ⟨a,t,by rw [spec,ite_eq_left (show bit a from ha)],⟨x,ha⟩,fun i y ↦ ?_⟩
  have mem : (overQ A).row i ∈ ℚ ∙ (overQ A).row a := by
    rw [gen]
    exact Submodule.subset_span ⟨i,rfl⟩
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp mem
  have value (z) : c * (A a z : ℚ) = (A i z : ℚ) := congrFun hc z
  have cv : c = (Approx.J r i t : ℚ) := by
    apply mul_right_cancel₀ ax
    change c * (A a x : ℚ) = (Approx.J r i t : ℚ) * (A a x : ℚ)
    rw [value,spec]
    by_cases hi : bit i
    · rw [ite_eq_left hi,Int.cast_one,one_mul,
        approximationByTUBlocks_aux_agree hr tu a i x ha hi]
    · have hi' : A i x = 0 := not_not.mp hi
      rw [ite_eq_right hi,hi',Int.cast_zero,zero_mul]
  apply Int.cast_injective (α := ℚ)
  rw [Int.cast_mul,← cv,value]

end

section

variable {X Y : Type} {B : Block X} {b : ℕ}

private theorem approximationByTUBlocks_aux_stackInd (chart : TUChart B.T B.I)
    (vanish : ∀ i j, B.A i (B.I j) = 0)
    (ind : LinearIndependent ℚ (overQ B.A).row) :
    LinearIndependent ℚ (overQ B.stack).row := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc
  rw [Fintype.sum_sum_type] at hc
  have ht (i j) : B.T i (B.I j) = if i = j then 1 else 0 :=
    (congrFun (congrFun chart.2 i) j).trans Matrix.one_apply
  have zero (j) : c (.inl j) = 0 := by
    have q := congrFun hc (B.I j)
    simpa [Finset.sum_apply,Block.stack,overQ,ht,vanish] using q
  simp only [zero,zero_smul,Finset.sum_const_zero,zero_add] at hc
  intro i
  cases i with
  | inl j => exact zero j
  | inr j => exact Fintype.linearIndependent_iff.mp ind (fun a ↦ c (.inr a)) hc j

private theorem approximationByTUBlocks_aux_connected {G : SimpleGraph X} {H : SimpleGraph Y}
    {ι : Y ↪ X} (comp : ∃ x, Set.range ι = {y | G.Reachable x y})
    (adj : ∀ y z, G.Adj (ι y) (ι z) → H.Adj y z) :
    H.Connected := by
  obtain ⟨x,hx⟩ := comp
  obtain ⟨y,hy⟩ := (show x ∈ Set.range ι by rw [hx]; exact SimpleGraph.Reachable.rfl)
  subst x
  have path (a : X) (h : G.Reachable (ι y) a) :
      ∃ z, ι z = a ∧ H.Reachable y z := by
    rw [SimpleGraph.reachable_iff_reflTransGen] at h
    induction h with
    | refl => exact ⟨y,rfl,.rfl⟩
    | @tail u v hu hv ih =>
      obtain ⟨z,rfl,hz⟩ := ih
      have hv' : v ∈ Set.range ι := by
        rw [hx]
        exact ((G.reachable_iff_reflTransGen _ _).mpr hu).trans hv.reachable
      obtain ⟨w,rfl⟩ := hv'
      exact ⟨w,rfl,hz.trans (adj z w hv).reachable⟩
  have pre (u) : H.Reachable y u := by
    obtain ⟨z,e,h⟩ := path (ι u) (by
      have : ι u ∈ Set.range ι := ⟨_,rfl⟩
      rwa [hx] at this)
    rwa [← ι.injective e]
  have : Nonempty Y := ⟨y⟩
  exact ⟨fun u v ↦ (pre u).symm.trans (pre v)⟩

private theorem approximationByTUBlocks_aux_pieceConnected {ι : Y ↪ X}
    {f : Fin b ↪ Fin B.b} {I : Fin b → Y}
    (comp : ∃ x, Set.range ι = {y | (chartGraph B.T B.I).Reachable x y})
    (rows : Set.range f = {a | B.I a ∈ Set.range ι})
    (piv : ∀ a, ι (I a) = B.I (f a)) :
    (chartGraph (B.T.submatrix f ι) I).Connected := by
  have step (y z : Y) (h : ∃ i, ι y = B.I i ∧ ι z ∉ Set.range B.I ∧ B.T i (ι z) ≠ 0) :
      ∃ i, y = I i ∧ z ∉ Set.range I ∧ (B.T.submatrix f ι) i z ≠ 0 := by
    obtain ⟨i,hi,hz,ne⟩ := h
    have mem : i ∈ Set.range f := by rw [rows]; exact ⟨y,hi⟩
    obtain ⟨j,rfl⟩ := mem
    exact ⟨j,ι.injective (hi.trans (piv j).symm),
      fun ⟨k,hk⟩ ↦ hz ⟨f k,(piv k).symm.trans (congrArg ι hk)⟩,ne⟩
  apply approximationByTUBlocks_aux_connected comp
  intro y z h
  rw [chartGraph,SimpleGraph.fromRel_adj] at h ⊢
  exact ⟨fun e ↦ h.1 (congrArg ι e),h.2.imp (step y z) (step z y)⟩

end

section

variable {X Y : Type} [Fintype Y] {B : Block X} {b s : ℕ} {ι : Y ↪ X}
    {f : Fin b ↪ Fin B.b} {I : Fin b → Y}

/-- The row and column selectors for the port restriction on one component. -/
private def approximationByTUBlocks_aux_copySpec {r : ℕ} (A : Matrix (Fin r) Y ℤ)
    (g : Fin s → Fin r) (c : Fin (portCount s) ↪ Fin (portCount r)) : Prop :=
  s = (overQ A).rank ∧
  LinearIndependent ℚ (overQ (A.submatrix g id)).row ∧
  (∀ i j, Approx.J r (g i) (c j) = Approx.J s i j) ∧
  (s = 1 → ∀ i a j y, A i y = Approx.J r i (c j) * A (g a) y) ∧
  (s = 2 → r = 2 ∧ (∀ j, (c j).val = j.val) ∧ ∀ i a, i.val = a.val → g a = i)

private abbrev approximationByTUBlocks_aux_piece (B : Block X) (ι : Y ↪ X)
    (f : Fin b ↪ Fin B.b) (I : Fin b → Y) (g : Fin s → Fin B.r) : Block Y :=
  ⟨b,s,I,B.T.submatrix f ι,B.A.submatrix g ι⟩

private theorem approximationByTUBlocks_aux_pieceTU
    (chart : approximationByTUBlocks_aux_chartSpec B)
    (f : Fin b ↪ Fin B.b) (I : Fin b → Y)
    (g : Fin s → Fin B.r) (c : Fin (portCount s) ↪ Fin (portCount B.r))
    (spec : approximationByTUBlocks_aux_copySpec (B.A.submatrix id ι) g c) :
    TU (approximationByTUBlocks_aux_piece B ι f I g).withPorts := by
  let D := approximationByTUBlocks_aux_piece B ι f I g
  have eq : D.withPorts = B.withPorts.submatrix (Sum.map f g) (Sum.map ι c) := by
    ext (a : Fin b ⊕ Fin s) (y : Y ⊕ Fin (portCount s))
    cases a <;> cases y
    · rfl
    · rfl
    · rfl
    · exact (spec.2.2.1 _ _).symm
  exact eq.symm ▸ chart.2.2.2.submatrix (Sum.map f g) (Sum.map ι c)

private theorem approximationByTUBlocks_aux_isComponent
    (comp : ∃ x, Set.range ι = {y | (chartGraph B.T B.I).Reachable x y})
    (rows : Set.range f = {a | B.I a ∈ Set.range ι})
    (piv : ∀ a, ι (I a) = B.I (f a))
    (g : Fin s → Fin B.r) (c : Fin (portCount s) ↪ Fin (portCount B.r))
    (spec : approximationByTUBlocks_aux_copySpec (B.A.submatrix id ι) g c) :
    Component B (approximationByTUBlocks_aux_piece B ι f I g) ι c := by
  refine ⟨comp,⟨f,rows,piv,rfl⟩,spec.1,?_,?_⟩
  · exact spec.2.2.2.1
  · intro h
    obtain ⟨a,d,e⟩ := spec.2.2.2.2 h
    refine ⟨a,d,fun i j hij y ↦ ?_⟩
    change B.A i (ι y) = B.A (g j) (ι y)
    rw [e i j hij]

private theorem approximationByTUBlocks_aux_pieceGood
    (chart : approximationByTUBlocks_aux_chartSpec B)
    (comp : ∃ x, Set.range ι = {y | (chartGraph B.T B.I).Reachable x y})
    (rows : Set.range f = {a | B.I a ∈ Set.range ι})
    (piv : ∀ a, ι (I a) = B.I (f a))
    (g : Fin s → Fin B.r) (c : Fin (portCount s) ↪ Fin (portCount B.r))
    (spec : approximationByTUBlocks_aux_copySpec (B.A.submatrix id ι) g c) :
    Component B (approximationByTUBlocks_aux_piece B ι f I g) ι c ∧
    (approximationByTUBlocks_aux_piece B ι f I g).Good := by
  have iden : TUChart (B.T.submatrix f ι) I := by
    refine ⟨chart.1.1.submatrix _ _,?_⟩
    ext a d
    have h := congrFun (congrFun chart.1.2 (f a)) (f d)
    change B.T (f a) (ι (I d)) = _
    rw [piv]
    exact h.trans (by rw [Matrix.one_apply,Matrix.one_apply]; simp only [f.injective.eq_iff])
  have zero (i j) : (B.A.submatrix g ι) i (I j) = 0 := by
    rw [submatrix_apply,piv,chart.2.2.1]
  have size : s ≤ 2 := spec.1.le.trans ((rank_le_card_height (overQ (B.A.submatrix id ι))).trans
    ((Fintype.card_fin B.r).le.trans chart.2.1))
  have component := approximationByTUBlocks_aux_isComponent (B := B) (ι := ι) (f := f)
    (I := I) comp rows piv g c spec
  have conn := approximationByTUBlocks_aux_pieceConnected (B := B) (ι := ι) (f := f) (I := I)
    comp rows piv
  have ind : LinearIndependent ℚ (overQ (B.A.submatrix g ι)).row := by
    have hi := spec.2.1
    rw [submatrix_submatrix,Function.id_comp,Function.comp_id] at hi
    exact hi
  have full := approximationByTUBlocks_aux_stackInd
    (B := approximationByTUBlocks_aux_piece B ι f I g) iden zero ind
  exact ⟨component,iden,conn,size,zero,full,
    approximationByTUBlocks_aux_pieceTU (ι := ι) chart f I g c spec⟩

end

section

variable {Y : Type} [Fintype Y] {r : ℕ} {A : Matrix (Fin r) Y ℤ}

private def approximationByTUBlocks_aux_choosePort (A : Matrix (Fin r) Y ℤ)
    (a : Fin r) (t : Fin (portCount r)) : Prop :=
  Approx.J r a t = 1 ∧ (∃ y, A a y ≠ 0) ∧ ∀ i y, A i y = Approx.J r i t * A a y

private theorem approximationByTUBlocks_aux_oneCopy
    (rank : (overQ A).rank = 1) {a : Fin r} {t : Fin (portCount r)}
    (h : approximationByTUBlocks_aux_choosePort A a t) :
    approximationByTUBlocks_aux_copySpec A (fun _ : Fin 1 ↦ a)
      (⟨fun _ ↦ t,fun x y _ ↦ (Fin.eq_zero (x : Fin 1)).trans (Fin.eq_zero (y : Fin 1)).symm⟩ : Fin (portCount 1) ↪ _) := by
  refine ⟨rank.symm,?_,?_,fun _ i _ _ y ↦ h.2.2 i y,fun e ↦ by contradiction⟩
  · obtain ⟨y,hy⟩ := h.2.1
    apply Fintype.linearIndependent_iff.mpr
    intro c hc i
    rw [Fin.sum_univ_one] at hc
    have eq : c 0 * (A a y : ℚ) = 0 := congrFun hc y
    rw [Fin.eq_zero i]
    exact (mul_eq_zero.mp eq).resolve_right (Int.cast_ne_zero.mpr hy)
  · intro i j
    have e : j.val = 0 := by have : j.val < 1 := j.isLt; omega
    change Approx.J r a t = _
    rw [h.1]
    simp [Approx.J,e,Fin.eq_zero i]

private theorem approximationByTUBlocks_aux_noCopy (rank : (overQ A).rank = 0) :
    approximationByTUBlocks_aux_copySpec A (fun i : Fin 0 ↦ Fin.elim0 i)
      (⟨fun i ↦ Fin.elim0 i,fun i ↦ Fin.elim0 i⟩ : Fin (portCount 0) ↪ _) :=
  ⟨rank.symm,linearIndependent_empty_type,fun i ↦ Fin.elim0 i,fun h ↦ by contradiction,
    fun h ↦ by contradiction⟩

private theorem approximationByTUBlocks_aux_allCopies (hr : r = 2)
    (rank : (overQ A).rank = r) :
    approximationByTUBlocks_aux_copySpec A id (Function.Embedding.refl _) := by
  refine ⟨rank.symm,?_,fun _ _ ↦ rfl,fun h ↦ by omega,
    fun _ ↦ ⟨hr,fun _ ↦ rfl,fun _ _ e ↦ Fin.ext e.symm⟩⟩
  rw [submatrix_id_id,linearIndependent_iff_card_eq_finrank_span,
    Set.finrank,Fintype.card_fin,← rank_eq_finrank_span_row,rank]

end

private theorem approximationByTUBlocks_aux_casesEx {Ω : Type} {E : Env Ω}
    {α : Ω → Type} {P : ∀ i, α i → Prop} {v : ∀ i, α i → Value}
    {A : Ω → Prop} [DecidablePred A] (flag : SP E (fun i ↦ .bit (decide (A i))))
    (yes : ∀ D : Env {i // A i}, Lift D E Subtype.val → ∃ x : ∀ i : {i // A i}, α i.1,
      SP D (fun i ↦ v i.1 (x i)) ∧ ∀ i, P i.1 (x i))
    (no : ∀ D : Env {i // ¬ A i}, Lift D E Subtype.val → ∃ x : ∀ i : {i // ¬ A i}, α i.1,
      SP D (fun i ↦ v i.1 (x i)) ∧ ∀ i, P i.1 (x i)) :
    ∃ x : ∀ i, α i, SP E (fun i ↦ v i (x i)) ∧ ∀ i, P i (x i) := by
  obtain ⟨f,hf,pf⟩ := yes _ (E.on_lift _)
  obtain ⟨g,hg,pg⟩ := no _ (E.on_lift _)
  let x := fun i ↦ if h : A i then f ⟨i,h⟩ else g ⟨i,h⟩
  refine ⟨x,flag.branch (hf.congr fun i ↦ by simp [x,i.2])
    (hg.congr fun i ↦ by simp [x,i.2]),fun i ↦ ?_⟩
  unfold x
  split
  next h => exact pf ⟨i,h⟩
  next h => exact pg ⟨i,h⟩

private abbrev approximationByTUBlocks_aux_selection (r : ℕ) :=
  Σ s : ℕ, (Fin s → Fin r) × (Fin (portCount s) ↪ Fin (portCount r))

private def approximationByTUBlocks_aux_selData {r : ℕ}
    (p : approximationByTUBlocks_aux_selection r) :=
  Value.pair (.indices fun a ↦ (p.2.1 a).val) (.indices fun j ↦ (p.2.2 j).val)

section

variable {Ω : Type} {E : Env Ω} {n r : Ω → ℕ}
    {Y : Ω → Type} {e : ∀ i, Fin (n i) ≃ Y i}
    {A : ∀ i, Matrix (Fin (r i)) (Y i) ℤ}
    {a : ∀ i, Fin (r i)} {t : ∀ i, Fin (portCount (r i))}

theorem approximationByTUBlocks_aux_portEntry
    (row : SP E (fun i ↦ .idx (a i).val)) (port : SP E (fun i ↦ .idx (t i).val)) :
    SP E (fun i ↦ .rat (Approx.J (r i) (a i) (t i))) := by
  refine ((port.eq row).disj (port.eq (Run.const E 2))).iteQ (Run.oneQ E) (Run.zeroQ E)
    |>.congr fun i ↦ ?_
  simp [Approx.J]

private theorem approximationByTUBlocks_aux_chooseCode
    (cols : SP E (fun i ↦ .idx (n i)))
    (mat : SP E (fun i ↦ .integerMatrix ((A i).submatrix id (e i))))
    (row : SP E (fun i ↦ .idx (a i).val)) (port : SP E (fun i ↦ .idx (t i).val)) :
    SP E (fun i ↦ .bit (decide (approximationByTUBlocks_aux_choosePort (A i) (a i) (t i)))) := by
  have pos : SP E (fun i ↦ .bit (decide (Approx.J (r i) (a i) (t i) = 1))) := by
    refine ((port.eq row).disj (port.eq (Run.const E 2))).iff fun _ ↦ ?_
    simp [Approx.J]
    tauto
  have u := mat.get (i := a) row
  have ne : SP E (fun i ↦ .bit (decide (∃ y, A i (a i) y ≠ 0))) := by
    refine (cols.any (R := fun i j ↦ A i (a i) (e i j) ≠ 0) fun F f j ↦ ?_).iff
      fun i ↦ by rw [← (e i).surjective.exists (p := fun y ↦ A i (a i) y ≠ 0)]
    exact (((u.pull f).entry (j := fun i ↦ i.2) j).eqQ (Run.zeroQ F)).neg.iff
      fun _ ↦ not_congr Int.cast_eq_zero
  have same : SP E (fun i ↦ .bit (decide (∀ k y, A i k y =
      Approx.J (r i) k (t i) * A i (a i) y))) := by
    refine mat.len.all (R := fun i k ↦ ∀ y, A i k y = Approx.J (r i) k (t i) * A i (a i) y)
      fun F f k ↦ ?_
    have v := (mat.pull f).get (i := fun i ↦ i.2) k
    have coeff := approximationByTUBlocks_aux_portEntry (r := fun i : Steps r ↦ r i.1)
      (a := fun i ↦ i.2) (t := fun i ↦ t i.1) k (port.pull f)
    refine ((cols.pull f).all (R := fun (i : Steps r) j ↦ A i.1 i.2 (e i.1 j) =
      Approx.J (r i.1) i.2 (t i.1) * A i.1 (a i.1) (e i.1 j)) fun G g j ↦ ?_).iff
      fun i ↦ by
        constructor
        · intro h y
          obtain ⟨j,rfl⟩ := (e i.1).surjective y
          exact h j
        · exact fun h j ↦ h _
    refine (((v.pull g).entry (j := fun i ↦ i.2) j).eqQ ((coeff.pull g).mulQ
      ((u.pull (g.trans f)).entry (j := fun i ↦ i.2) j))).iff fun i ↦ ?_
    rw [← Int.cast_mul,Int.cast_inj]
    rfl
  exact (pos.conj (ne.conj same)).iff fun i ↦ Iff.rfl

end

section

variable {Ω : Type} {E : Env Ω} {n r : Ω → ℕ}
    {Y : Ω → Type} [∀ i, Fintype (Y i)] {e : ∀ i, Fin (n i) ≃ Y i}
    {A : ∀ i, Matrix (Fin (r i)) (Y i) ℤ}

theorem approximationByTUBlocks_aux_portCount (dim : SP E (fun i ↦ .idx (r i))) :
    SP E (fun i ↦ .idx (portCount (r i))) :=
  (dim.eq (Run.const E 2)).iteIdx (Run.const E 3) dim

private theorem approximationByTUBlocks_aux_pickCopy
    (cols : SP E (fun i ↦ .idx (n i)))
    (mat : SP E (fun i ↦ .integerMatrix ((A i).submatrix id (e i))))
    (hr : ∀ i, r i ≤ 2) (tu : ∀ i, TU ((A i).fromCols (Approx.J (r i))))
    (rank : ∀ i, (overQ (A i)).rank = 1) :
    ∃ p : ∀ i, approximationByTUBlocks_aux_selection (r i),
      SP E (fun i ↦ approximationByTUBlocks_aux_selData (p i)) ∧
      ∀ i, approximationByTUBlocks_aux_copySpec (A i) (p i).2.1 (p i).2.2 := by
  have ex (i) : ∃ a t, approximationByTUBlocks_aux_choosePort (A i) a t :=
    approximationByTUBlocks_aux_rankOne (hr i) (tu i) (rank i)
  let a := fun i ↦ pick (ex i)
  have exist (i) : ∃ t, approximationByTUBlocks_aux_choosePort (A i) (a i) t := pick_spec (ex i)
  let t := fun i ↦ pick (exist i)
  let c := fun i ↦ (⟨fun _ ↦ t i,fun x y _ ↦ (Fin.eq_zero (x : Fin 1)).trans
    (Fin.eq_zero (y : Fin 1)).symm⟩ : Fin (portCount 1) ↪ _)
  refine ⟨fun i ↦ ⟨1,fun _ ↦ a i,c i⟩,?_,
    fun i ↦ approximationByTUBlocks_aux_oneCopy (rank i) (pick_spec (exist i))⟩
  have ports := approximationByTUBlocks_aux_portCount mat.len
  have first : SP E (fun i ↦ .idx (a i).val) := by
    refine mat.len.selectIndex ex fun F f j ↦ (ports.pull f).any fun G g k ↦ ?_
    exact approximationByTUBlocks_aux_chooseCode (E := G) (A := fun i ↦ A i.1.1)
      (e := fun i ↦ e i.1.1) (a := fun i ↦ i.1.2) (t := fun i ↦ i.2)
      (cols.pull (g.trans f)) (mat.pull (g.trans f)) (j.pull g) k
  have second : SP E (fun i ↦ .idx (t i).val) := by
    refine ports.selectIndex exist fun F f k ↦ ?_
    exact approximationByTUBlocks_aux_chooseCode (E := F) (A := fun i ↦ A i.1) (e := fun i ↦ e i.1)
      (a := fun i ↦ a i.1) (t := fun i ↦ i.2) (cols.pull f) (mat.pull f) (first.pull f) k
  exact ((Run.one E).vec (x := fun i _ ↦ .idx (a i).val) fun _ f _ ↦ first.pull f).both
    ((Run.one E).vec (x := fun i _ ↦ .idx (t i).val) fun _ f _ ↦ second.pull f)

private theorem approximationByTUBlocks_aux_selectCopies
    (cols : SP E (fun i ↦ .idx (n i)))
    (mat : SP E (fun i ↦ .integerMatrix ((A i).submatrix id (e i))))
    (hr : ∀ i, r i ≤ 2) (tu : ∀ i, TU ((A i).fromCols (Approx.J (r i)))) :
    ∃ p : ∀ i, approximationByTUBlocks_aux_selection (r i),
      SP E (fun i ↦ approximationByTUBlocks_aux_selData (p i)) ∧
      ∀ i, approximationByTUBlocks_aux_copySpec (A i) (p i).2.1 (p i).2.2 := by
  have m : SP E (fun i ↦ .mat ((overQ (A i)).submatrix (Equiv.refl _) (e i))) := mat
  have rank : SP E (fun i ↦ .idx (overQ (A i)).rank) :=
    m.matrixRank.congr fun i ↦ congrArg Value.idx (rank_submatrix _ _ _)
  apply approximationByTUBlocks_aux_casesEx (α := fun i ↦ approximationByTUBlocks_aux_selection (r i))
    (P := fun i p ↦ approximationByTUBlocks_aux_copySpec (A i) p.2.1 p.2.2)
    (v := fun _ p ↦ approximationByTUBlocks_aux_selData p) (rank.eq (Run.one E))
  · intro D f
    exact approximationByTUBlocks_aux_pickCopy (E := D) (A := fun i ↦ A i.1)
      (e := fun i ↦ e i.1) (cols.pull f) (mat.pull f) (fun i ↦ hr i.1) (fun i ↦ tu i.1)
      (fun i ↦ i.2)
  intro D f
  apply approximationByTUBlocks_aux_casesEx (E := D) (α := fun i ↦ approximationByTUBlocks_aux_selection (r i.1))
    (P := fun i p ↦ approximationByTUBlocks_aux_copySpec (A i.1) p.2.1 p.2.2)
    (v := fun _ p ↦ approximationByTUBlocks_aux_selData p) ((rank.pull f).eq (Run.zero D))
  · intro F g
    refine ⟨fun i ↦ ⟨0,fun j ↦ Fin.elim0 j,⟨fun j ↦ Fin.elim0 j,fun j ↦ Fin.elim0 j⟩⟩,?_,
      fun i ↦ approximationByTUBlocks_aux_noCopy i.2⟩
    refine Run.both (P := fun _ _ ↦ True) (Q := fun _ _ ↦ True) ?_ ?_
    · exact (Run.zero F).vec fun _ _ j ↦ j.congr fun i ↦ Fin.elim0 i.2
    · exact (Run.zero F).vec fun _ _ j ↦ j.congr fun i ↦ Fin.elim0 i.2
  · intro F g
    have d := mat.len.pull (g.trans f)
    refine ⟨fun _ ↦ ⟨_,id,Function.Embedding.refl _⟩,
      (d.vec (x := fun _ i ↦ .idx i.val) fun _ _ x ↦ x).both
        ((approximationByTUBlocks_aux_portCount d).vec (x := fun _ i ↦ .idx i.val) fun _ _ x ↦ x),fun i ↦ ?_⟩
    have nz : (overQ (A i.1.1)).rank ≠ 0 := i.2
    have no : (overQ (A i.1.1)).rank ≠ 1 := i.1.2
    have hl := rank_le_card_height (overQ (A i.1.1))
    rw [Fintype.card_fin] at hl
    have hu := hr i.1.1
    exact approximationByTUBlocks_aux_allCopies (A := A i.1.1) (by omega) (by omega)

end

/-! ## Enumerating the components of each chart -/

section

variable {n k : ℕ} (C : Charts n k) {E₀ : Set (Fin n)}

private def approximationByTUBlocks_aux_related (x y : Fin n) : Prop :=
  ∃ (j : Fin k) (a b : C.X j), a.val = x ∧ b.val = y ∧
    (chartGraph (C.block j).T (C.block j).I).Reachable a b

private def approximationByTUBlocks_aux_heads : Finset (Fin n) :=
  Finset.univ.filter fun x ↦ approximationByTUBlocks_aux_related C x x ∧
    ∀ y, approximationByTUBlocks_aux_related C x y → x ≤ y

private abbrev approximationByTUBlocks_aux_head :=
  (approximationByTUBlocks_aux_heads C).orderEmbOfFin rfl

private def approximationByTUBlocks_aux_groups (j : Fin (approximationByTUBlocks_aux_heads C).card) :
    Set (Fin n) :=
  {y | approximationByTUBlocks_aux_related C (approximationByTUBlocks_aux_head C j) y}

private theorem approximationByTUBlocks_aux_headSpec
    (j : Fin (approximationByTUBlocks_aux_heads C).card) :
    let x := approximationByTUBlocks_aux_head C j
    approximationByTUBlocks_aux_related C x x ∧
    ∀ y, approximationByTUBlocks_aux_related C x y → x ≤ y := by
  have hx := (approximationByTUBlocks_aux_heads C).orderEmbOfFin_mem rfl j
  exact (Finset.mem_filter.mp hx).2

private theorem approximationByTUBlocks_aux_ownerExist
    (j : Fin (approximationByTUBlocks_aux_heads C).card) :
    ∃ a, approximationByTUBlocks_aux_head C j ∈ C.X a := by
  obtain ⟨a,x,_,e,_,_⟩ := (approximationByTUBlocks_aux_headSpec C j).1
  exact ⟨a,e ▸ x.property⟩

private def approximationByTUBlocks_aux_parent
    (j : Fin (approximationByTUBlocks_aux_heads C).card) :=
  pick (approximationByTUBlocks_aux_ownerExist C j)

private theorem approximationByTUBlocks_aux_relatedSymm {x y : Fin n}
    (h : approximationByTUBlocks_aux_related C x y) : approximationByTUBlocks_aux_related C y x := by
  obtain ⟨j,a,b,p,q,t⟩ := h
  exact ⟨j,b,a,q,p,t.symm⟩

variable {C} (parts : (C.ports E₀).Partition)

include parts

private theorem approximationByTUBlocks_aux_unique {j t : Fin k} {x : Fin n}
    (a : x ∈ C.X j) (b : x ∈ C.X t) : j = t := by
  by_contra h
  exact Set.disjoint_left.mp (parts.1 h) a b

private theorem approximationByTUBlocks_aux_relatedTrans {x y z : Fin n}
    (h : approximationByTUBlocks_aux_related C x y) (g : approximationByTUBlocks_aux_related C y z) :
    approximationByTUBlocks_aux_related C x z := by
  obtain ⟨j,a,b,rfl,rfl,u⟩ := h
  obtain ⟨t,c,d,e,rfl,v⟩ := g
  have f : t = j := approximationByTUBlocks_aux_unique parts (e ▸ c.property) b.property
  subst t
  obtain rfl := Subtype.ext e
  exact ⟨j,a,d,rfl,rfl,u.trans v⟩

private theorem approximationByTUBlocks_aux_groupsPart :
    Pairwise (fun i j ↦ Disjoint (approximationByTUBlocks_aux_groups C i)
      (approximationByTUBlocks_aux_groups C j)) ∧ E₀ = (⋃ j, approximationByTUBlocks_aux_groups C j)ᶜ := by
  constructor
  · intro i j ne
    apply Set.disjoint_left.mpr
    intro y hi hj
    have h := approximationByTUBlocks_aux_relatedTrans parts hi
      (approximationByTUBlocks_aux_relatedSymm C hj)
    exact ne ((approximationByTUBlocks_aux_head C).injective (le_antisymm
      ((approximationByTUBlocks_aux_headSpec C i).2 _ h)
      ((approximationByTUBlocks_aux_headSpec C j).2 _ (approximationByTUBlocks_aux_relatedSymm C h))))
  · have eq : (⋃ j, C.X j) = ⋃ i, approximationByTUBlocks_aux_groups C i := by
      ext x
      rw [Set.mem_iUnion,Set.mem_iUnion]
      constructor
      · rintro ⟨j,hx⟩
        let S := Finset.univ.filter fun y ↦ approximationByTUBlocks_aux_related C y x
        have ne : S.Nonempty := ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          j,⟨x,hx⟩,⟨x,hx⟩,rfl,rfl,.rfl⟩⟩
        let y := S.min' ne
        have rel : approximationByTUBlocks_aux_related C y x :=
          (Finset.mem_filter.mp (S.min'_mem ne)).2
        have mem : y ∈ Set.range (approximationByTUBlocks_aux_head C) := by
          rw [approximationByTUBlocks_aux_head,Finset.range_orderEmbOfFin]
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            approximationByTUBlocks_aux_relatedTrans parts rel
              (approximationByTUBlocks_aux_relatedSymm C rel),fun z hz ↦ ?_⟩
          exact S.min'_le z (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            approximationByTUBlocks_aux_relatedTrans parts
              (approximationByTUBlocks_aux_relatedSymm C hz) rel⟩)
        obtain ⟨i,hi⟩ := mem
        exact ⟨i,show approximationByTUBlocks_aux_related C _ x from hi.symm ▸ rel⟩
      · rintro ⟨i,j,a,b,_,e,_⟩
        exact ⟨j,e ▸ b.property⟩
    exact parts.2.trans (congrArg (fun U : Set (Fin n) ↦ Uᶜ) eq)

private def approximationByTUBlocks_aux_inclusion (parts : (C.ports E₀).Partition)
    (i : Fin (approximationByTUBlocks_aux_heads C).card) :
    ↥(approximationByTUBlocks_aux_groups C i) ↪ ↥(C.X (approximationByTUBlocks_aux_parent C i)) where
  toFun y := ⟨y.val,by
    obtain ⟨j,a,b,h,e,_⟩ := y.property
    have f : j = approximationByTUBlocks_aux_parent C i :=
      approximationByTUBlocks_aux_unique parts (h ▸ a.property)
        (pick_spec (approximationByTUBlocks_aux_ownerExist C i))
    rw [← f,← e]
    exact b.property⟩
  inj' _ _ h := Subtype.ext (Subtype.mk.inj h)

private theorem approximationByTUBlocks_aux_groupReach
    (i : Fin (approximationByTUBlocks_aux_heads C).card) :
    let B := C.block (approximationByTUBlocks_aux_parent C i)
    ∃ x, Set.range (approximationByTUBlocks_aux_inclusion parts i) =
      {y | (chartGraph B.T B.I).Reachable x y} := by
  let j := approximationByTUBlocks_aux_parent C i
  let x : C.X j := ⟨approximationByTUBlocks_aux_head C i,
    pick_spec (approximationByTUBlocks_aux_ownerExist C i)⟩
  refine ⟨x,?_⟩
  ext y
  constructor
  · rintro ⟨z,rfl⟩
    obtain ⟨t,a,b,ha,hb,h⟩ := z.property
    have e : t = j := approximationByTUBlocks_aux_unique parts
      (show approximationByTUBlocks_aux_head C i ∈ C.X t from ha ▸ a.property) x.property
    subst t
    have u : a = x := Subtype.ext ha
    have v : b = approximationByTUBlocks_aux_inclusion parts i z := Subtype.ext hb
    rw [u,v] at h
    exact h
  · intro h
    exact ⟨⟨y.val,j,x,y,rfl,rfl,h⟩,Subtype.ext rfl⟩

end

section

variable {Ω : Type} {E : Env Ω} {n k : Ω → ℕ}
    {C : ∀ i, Charts (n i) (k i)} {x y : ∀ i, Fin (n i)}

theorem approximationByTUBlocks_aux_ids {X : ∀ i, Set (Fin (n i))}
    (mask : SP E (fun i ↦ .vec (n i) fun a ↦ .bit (decide (a ∈ X i)))) :
    SP E (fun i ↦ .indices fun a ↦ (approximationByTUBlocks_aux_labelsOf (X i) a).val) := by
  have bits : SP E (fun i ↦ .mask (X i).toFinset) := mask.congr fun _ ↦ by simp [Value.mask]
  exact bits.orderedIndices (r := fun i ↦ (X i).toFinset.card) fun _ ↦ rfl

private theorem approximationByTUBlocks_aux_localPath {X : ∀ i, Set (Fin (n i))}
    {B : ∀ i, Block (X i)}
    (mask : SP E (fun i ↦ .vec (n i) fun a ↦ .bit (decide (a ∈ X i))))
    (data : SP E (fun i ↦ approximationByTUBlocks_aux_chartData (B i)))
    (src : SP E (fun i ↦ .idx (x i).val)) (dst : SP E (fun i ↦ .idx (y i).val)) :
    SP E (fun i ↦ .bit (decide (∃ a b : X i, a.val = x i ∧ b.val = y i ∧
      (chartGraph (B i).T (B i).I).Reachable a b))) := by
  let p := fun i ↦ (X i).toFinset.card
  let e := fun i ↦ approximationByTUBlocks_aux_labelsOf (X i)
  let R := fun (i : Ω) (a b : Fin (p i)) ↦ (e i a).val = x i ∧ (e i b).val = y i ∧
      (chartGraph (B i).T (B i).I).Reachable (e i a) (e i b)
  have ids := approximationByTUBlocks_aux_ids (X := X) mask
  refine (ids.len.any (R := fun i a ↦ ∃ b, R i a b) ?_).congr fun i ↦
    congrArg Value.bit (decide_eq_decide.mpr ?_)
  · intro F f a
    refine ((ids.len.pull f).any (R := fun (i : Steps p) b ↦ R i.1 i.2 b) ?_).congr
      fun _ ↦ congrArg Value.bit (decide_eq_decide.mpr Iff.rfl)
    intro G g b
    let S := Steps (fun i : Steps p ↦ p i.1)
    have pa := ((ids.pull f).get (i := fun i ↦ i.2) a).pull g
    have pb := (ids.pull (g.trans f)).get (i := fun i ↦ i.2) b
    have path := Approx.chartReach (E := G)
      (B := fun i : S ↦ B i.1.1) (e := fun i ↦ e i.1.1)
      (x := fun i ↦ e i.1.1 i.1.2) (y := fun i ↦ e i.1.1 i.2)
      (ids.len.pull (g.trans f)) ((data.fst.both data.snd.fst).pull (g.trans f))
      ((a.pull g).congr fun i ↦ by simp) (b.congr fun i ↦ by simp)
    exact ((pa.eqFin (src.pull (g.trans f))).conj
      ((pb.eqFin (dst.pull (g.trans f))).conj (B := fun i : S ↦
        (chartGraph (B i.1.1).T (B i.1.1).I).Reachable (e i.1.1 i.1.2) (e i.1.1 i.2))
        (Q := fun _ _ ↦ True) (path.congr fun _ ↦ congrArg Value.bit (decide_eq_decide.mpr Iff.rfl)))).iff
        fun _ ↦ Iff.rfl
  · constructor
    · rintro ⟨a,b,h⟩
      exact ⟨e i a,e i b,h⟩
    · rintro ⟨a,b,h⟩
      exact ⟨(e i).symm a,(e i).symm b,by simpa [R] using h⟩

private def approximationByTUBlocks_aux_masksOf {n k : ℕ} (C : Charts n k) :=
  Value.vec k fun j ↦ .vec n fun x ↦ .bit (decide (x ∈ C.X j))

def approximationByTUBlocks_aux_chartsOf {n k : ℕ} (C : Charts n k) :=
  Value.vec k fun j ↦ approximationByTUBlocks_aux_chartData (C.block j)

private theorem approximationByTUBlocks_aux_pathCode
    (mask : SP E (fun i ↦ approximationByTUBlocks_aux_masksOf (C i)))
    (data : SP E (fun i ↦ approximationByTUBlocks_aux_chartsOf (C i)))
    (src : SP E (fun i ↦ .idx (x i).val)) (dst : SP E (fun i ↦ .idx (y i).val)) :
    SP E (fun i ↦ .bit (decide (approximationByTUBlocks_aux_related (C i) (x i) (y i)))) := by
  refine (data.len.any (R := fun i j ↦ ∃ a b : (C i).X j, a.val = x i ∧ b.val = y i ∧
    (chartGraph ((C i).block j).T ((C i).block j).I).Reachable a b) ?_).iff fun _ ↦ Iff.rfl
  intro F f j
  exact approximationByTUBlocks_aux_localPath (E := F)
    (X := fun i ↦ (C i.1).X i.2) (B := fun i ↦ (C i.1).block i.2)
    (x := fun i ↦ x i.1) (y := fun i ↦ y i.1)
    ((mask.pull f).get (i := fun i ↦ i.2) j) ((data.pull f).get (i := fun i ↦ i.2) j)
    (src.pull f) (dst.pull f)

private def approximationByTUBlocks_aux_groupData {n k : ℕ} (C : Charts n k) :=
  Value.vec (approximationByTUBlocks_aux_heads C).card fun j ↦
    .pair (.idx (approximationByTUBlocks_aux_parent C j).val)
      (.vec n fun x ↦ .bit (decide (x ∈ approximationByTUBlocks_aux_groups C j)))

private theorem approximationByTUBlocks_aux_groupCode
    (cols : SP E (fun i ↦ .idx (n i)))
    (mask : SP E (fun i ↦ approximationByTUBlocks_aux_masksOf (C i)))
    (data : SP E (fun i ↦ approximationByTUBlocks_aux_chartsOf (C i))) :
    SP E (fun i ↦ approximationByTUBlocks_aux_groupData (C i)) := by
  let R := fun i ↦ approximationByTUBlocks_aux_related (C i)
  let l := fun i ↦ (approximationByTUBlocks_aux_heads (C i)).card
  have bits : SP E (fun i ↦ .mask (approximationByTUBlocks_aux_heads (C i))) := by
    refine cols.vec fun F f a ↦ ?_
    have live := approximationByTUBlocks_aux_pathCode (E := F)
      (C := fun i ↦ C i.1) (x := fun i ↦ i.2) (y := fun i ↦ i.2)
      (mask.pull f) (data.pull f) a a
    have least : SP F (fun i ↦ .bit (decide (∀ y, R i.1 i.2 y → i.2 ≤ y))) := by
      refine (cols.pull f).all fun G g b ↦ ?_
      have test := approximationByTUBlocks_aux_pathCode (E := G)
        (C := fun i ↦ C i.1.1) (x := fun i ↦ i.1.2) (y := fun i ↦ i.2)
        (mask.pull (g.trans f)) (data.pull (g.trans f)) (a.pull g) b
      exact (test.imp ((b.lt (a.pull g)).neg)).iff fun _ ↦
        imp_congr_right fun _ ↦ not_lt
    exact (live.conj least).iff fun i ↦ by simp [approximationByTUBlocks_aux_heads,R]
  have ids := bits.orderedIndices (r := l) fun _ ↦ rfl
  refine ids.len.vec fun F f j ↦ ?_
  let u := fun i : Steps l ↦ approximationByTUBlocks_aux_head (C i.1) i.2
  have key := (ids.pull f).get (i := fun i ↦ i.2) j
  refine Run.both (P := fun _ _ ↦ True) (Q := fun _ _ ↦ True) ?_ ?_
  · refine (mask.len.pull f).selectIndex
      (fun i ↦ approximationByTUBlocks_aux_ownerExist (C i.1) i.2) fun G g a ↦ ?_
    exact ((mask.pull (g.trans f)).get (i := fun i ↦ i.2) a).get
      (i := fun i ↦ u i.1) (key.pull g)
  · refine (cols.pull f).vec fun G g y ↦ ?_
    exact (approximationByTUBlocks_aux_pathCode (E := G)
      (C := fun i ↦ C i.1.1) (x := fun i ↦ u i.1) (y := fun i ↦ i.2)
      (mask.pull (g.trans f)) (data.pull (g.trans f)) (key.pull g) y).iff fun _ ↦ Iff.rfl

end

section

variable {Ω : Type} {E : Env Ω} {n b : Ω → ℕ}
    {X Y : ∀ i, Set (Fin (n i))}
    {ι : ∀ i, ↥(Y i) ↪ ↥(X i)}

theorem approximationByTUBlocks_aux_inverseLabel
    {y : ∀ i, X i}
    (ids : SP E (fun i ↦ .indices fun a ↦ (approximationByTUBlocks_aux_labelsOf (X i) a).val))
    (key : SP E (fun i ↦ .idx (y i).val)) :
    SP E (fun i ↦ .idx ((approximationByTUBlocks_aux_labelsOf (X i)).symm (y i)).val) := by
  let e := fun i ↦ approximationByTUBlocks_aux_labelsOf (X i)
  have ex (i) : ∃ a, e i a = y i := (e i).surjective (y i)
  refine (ids.len.selectIndex ex fun F f j ↦ ?_).congr fun i ↦ ?_
  · have a := (ids.pull f).get (i := fun i ↦ i.2) j
    exact (a.eqFin (key.pull f)).iff fun _ ↦ Subtype.val_inj
  · rw [← (e i).eq_symm_apply.mpr (pick_spec (ex i))]

private theorem approximationByTUBlocks_aux_sliceCode
    {A : ∀ i, Matrix (Fin (b i)) (X i) ℤ}
    (labels : ∀ i y, (ι i y).val = y.val)
    (u : SP E (fun i ↦ .indices fun a ↦ (approximationByTUBlocks_aux_labelsOf (X i) a).val))
    (v : SP E (fun i ↦ .indices fun a ↦ (approximationByTUBlocks_aux_labelsOf (Y i) a).val))
    (mat : SP E (fun i ↦ .integerMatrix
      ((A i).submatrix id (approximationByTUBlocks_aux_labelsOf (X i))))) :
    SP E (fun i ↦ .integerMatrix (((A i).submatrix id (ι i)).submatrix id
      (approximationByTUBlocks_aux_labelsOf (Y i)))) := by
  let e := fun i ↦ approximationByTUBlocks_aux_labelsOf (X i)
  let d := fun i ↦ approximationByTUBlocks_aux_labelsOf (Y i)
  let f := fun i j ↦ (e i).symm (ι i (d i j))
  have idx : SP E (fun i ↦ .indices fun j ↦ (f i j).val) := by
    refine v.len.vec fun F l j ↦ ?_
    have key := (v.pull l).get (i := fun i ↦ i.2) j
    exact approximationByTUBlocks_aux_inverseLabel (E := F) (X := fun i ↦ X i.1)
      (y := fun i ↦ ι i.1 (d i.1 i.2)) (u.pull l)
        (key.congr fun i ↦ by rw [labels])
  have a : SP E (fun i ↦ .mat (overQ ((A i).submatrix id (e i)))) := mat
  refine (a.pickColumns (C := f) idx).congr fun i ↦ congrArg Value.mat ?_
  change _ = overQ (((A i).submatrix id (ι i)).submatrix id (d i))
  ext j x
  simp [f,overQ]

private theorem approximationByTUBlocks_aux_pivotKeys
    {B : ∀ i, Block (X i)}
    (ids : SP E (fun i ↦ .indices fun a ↦ (approximationByTUBlocks_aux_labelsOf (X i) a).val))
    (data : SP E (fun i ↦ approximationByTUBlocks_aux_chartData (B i))) :
    SP E (fun i ↦ .indices fun a ↦ ((B i).I a).val) := by
  let e := fun i ↦ approximationByTUBlocks_aux_labelsOf (X i)
  refine data.fst.len.vec fun F f j ↦ ?_
  have a := (data.fst.pull f).get (i := fun i ↦ i.2) j
  refine ((ids.pull f).get (i := fun i ↦ (e i.1).symm ((B i.1).I i.2)) a).congr fun i ↦ ?_
  simp [e]

end

private abbrev approximationByTUBlocks_aux_result {X : Type} (B : Block X) (Y : Type) :=
  Σ D : Block Y, Fin (portCount D.r) ↪ Fin (portCount B.r)

private def approximationByTUBlocks_aux_pieceData {n : ℕ} {X Y : Set (Fin n)} {B : Block X}
    (d : approximationByTUBlocks_aux_result B Y) :=
  Value.pair (approximationByTUBlocks_aux_chartData d.1) (.indices fun j ↦ (d.2 j).val)

private theorem approximationByTUBlocks_aux_pieceCode {Ω : Type} {E : Env Ω} {n : Ω → ℕ}
    {X Y : ∀ i, Set (Fin (n i))} {ι : ∀ i, ↥(Y i) ↪ ↥(X i)} {B : ∀ i, Block (X i)}
    (labels : ∀ i y, (ι i y).val = y.val)
    (orig : SP E (fun i ↦ .vec (n i) fun a ↦ .bit (decide (a ∈ X i))))
    (mask : SP E (fun i ↦ .vec (n i) fun a ↦ .bit (decide (a ∈ Y i))))
    (data : SP E (fun i ↦ approximationByTUBlocks_aux_chartData (B i)))
    (chart : ∀ i, approximationByTUBlocks_aux_chartSpec (B i))
    (comp : ∀ i, ∃ x, Set.range (ι i) = {y | (chartGraph (B i).T (B i).I).Reachable x y}) :
    ∃ d : ∀ i, approximationByTUBlocks_aux_result (B i) (Y i),
      SP E (fun i ↦ approximationByTUBlocks_aux_pieceData (B := B i) (d i)) ∧
      ∀ i, Component (B i) (d i).1 (ι i) (d i).2 ∧ (d i).1.Good := by
  let e := fun i ↦ approximationByTUBlocks_aux_labelsOf (Y i)
  let A := fun i ↦ (B i).A.submatrix id (ι i)
  have u := approximationByTUBlocks_aux_ids (X := X) orig
  have v := approximationByTUBlocks_aux_ids (X := Y) mask
  have tu (i) : TU ((A i).fromCols (Approx.J (B i).r)) := by
    have eq : (A i).fromCols (Approx.J (B i).r) =
        (B i).withPorts.submatrix Sum.inr (Sum.map (ι i) id) := by
      ext a y
      cases y <;> rfl
    rw [eq]
    exact (chart i).2.2.2.submatrix _ _
  have mat := approximationByTUBlocks_aux_sliceCode (X := X) (Y := Y)
    (A := fun i ↦ (B i).A) (ι := ι) labels u v data.snd.snd
  obtain ⟨p,hp,spec⟩ := approximationByTUBlocks_aux_selectCopies
    (A := A) (e := e) v.len mat (fun i ↦ (chart i).2.1) tu
  let rows := fun i ↦ Finset.univ.filter fun j ↦ ((B i).I j).val ∈ Y i
  let b := fun i ↦ (rows i).card
  let f := fun i ↦ ((rows i).orderEmbOfFin rfl).toEmbedding
  have key := approximationByTUBlocks_aux_pivotKeys (X := X) (B := B) u data
  have bits : SP E (fun i ↦ .mask (rows i)) := by
    refine key.len.vec fun F l j ↦ ?_
    have t := (key.pull l).get (i := fun i ↦ i.2) j
    exact ((mask.pull l).get (i := fun i ↦ ((B i.1).I i.2).val) t).iff fun _ ↦ by simp [rows]
  have ids := bits.orderedIndices (r := b) fun _ ↦ rfl
  have hit (i j) : ((B i).I (f i j)).val ∈ Y i :=
    (Finset.mem_filter.mp ((rows i).orderEmbOfFin_mem rfl j)).2
  let I := fun i j ↦ (⟨_,hit i j⟩ : Y i)
  have piv (i j) : ι i (I i j) = (B i).I (f i j) := Subtype.ext (labels i (I i j))
  have subset (i) : Set.range (f i) = {a | (B i).I a ∈ Set.range (ι i)} := by
    change Set.range ((rows i).orderEmbOfFin rfl) = _
    rw [Finset.range_orderEmbOfFin]
    ext a
    simp only [rows,Finset.mem_coe,Finset.mem_filter,Finset.mem_univ,true_and,Set.mem_ofPred]
    constructor
    · intro h
      exact ⟨⟨_,h⟩,Subtype.ext (labels i _)⟩
    · rintro ⟨y,hy⟩
      rw [← hy,labels]
      exact y.property
  let D := fun i ↦ approximationByTUBlocks_aux_piece (B i) (ι i) (f i) (I i) (p i).2.1
  refine ⟨fun i ↦ ⟨D i,(p i).2.2⟩,?_,fun i ↦ approximationByTUBlocks_aux_pieceGood
    (B := B i) (ι := ι i) (f := f i) (I := I i) (chart i) (comp i)
    (subset i) (piv i) _ _ (spec i)⟩
  have idx : SP E (fun i ↦ .indices fun j ↦ ((e i).symm (I i j)).val) := by
    refine ids.len.vec fun F l j ↦ ?_
    have t := (ids.pull l).get (i := fun i ↦ i.2) j
    exact approximationByTUBlocks_aux_inverseLabel (E := F) (X := fun i ↦ Y i.1)
      (y := fun i ↦ I i.1 i.2) (v.pull l)
      ((key.pull l).get (i := fun i ↦ f i.1 i.2) t)
  have priv := approximationByTUBlocks_aux_sliceCode (X := X) (Y := Y)
    (A := fun i ↦ (B i).T) (ι := ι) labels u v data.snd.fst
  have t : SP E (fun i ↦ .mat (overQ (((B i).T.submatrix id (ι i)).submatrix id (e i)))) := priv
  have a : SP E (fun i ↦ .mat (overQ ((A i).submatrix id (e i)))) := mat
  exact (idx.both ((t.pickRows (R := fun i ↦ f i) ids).both
    (a.pickRows (R := fun i ↦ (p i).2.1) hp.fst))).both hp.snd

private theorem approximationByTUBlocks_aux_parallel {n k l : ℕ} {C : Charts n k}
    {Y : Charts n l} {E₀ : Set (Fin n)} {H : Graph (C.ports E₀).Center}
    {L : RationalSpace (Fin n)} {V : BinarySpace (Fin n)}
    (h : C.BranchCharts E₀ L V H) (P : Components C Y E₀) :
    (Y.ports E₀).PortEdges (P.graph H) := by
  have ports := h.1.2.2.2.2.2.1
  intro j
  refine ⟨fun a ↦ (ports (P.parent j)).1 (P.copy j a),fun eq ↦ ?_⟩
  change portCount (Y.block j).r = 3 at eq
  have le : portCount (Y.block j).r ≤ portCount (C.block (P.parent j)).r := by
    simpa using Fintype.card_le_of_embedding (P.copy j)
  have all : portCount (C.block (P.parent j)).r = 3 := by
    have bound : (C.block (P.parent j)).r ≤ 2 := (h.2.2.2 _).2.1
    unfold portCount at le ⊢
    unfold portCount at eq
    split_ifs at * <;> omega
  have bij : Function.Bijective (P.copy j) :=
    (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨(P.copy j).injective,by rw [Fintype.card_fin,Fintype.card_fin,eq,all]⟩
  obtain ⟨u,v,w,uv,vw,wu,range⟩ := (ports (P.parent j)).2 all
  refine ⟨u,v,w,uv,vw,wu,?_⟩
  let f := fun a ↦ s(H.left ((C.ports E₀).port (P.parent j) a),
    H.right ((C.ports E₀).port (P.parent j) a))
  change Set.range (f ∘ P.copy j) = _
  exact (bij.2.range_comp f).trans range

def approximationByTUBlocks_aux_componentData {n k : ℕ} (Y : Charts n k)
    (E₀ : Set (Fin n)) (H : Graph (Y.ports E₀).Center) :=
  Value.pair (approximationByTUBlocks_aux_branchMasks (Y.ports E₀))
    (.pair (approximationByTUBlocks_aux_chartsOf Y)
      ((Y.ports E₀).centerData (approximationByTUBlocks_aux_ends H)))

private theorem approximationByTUBlocks_aux_install {Ω : Type} {E : Env Ω} {n k : Ω → ℕ}
    {C : ∀ i, Charts (n i) (k i)} {E₀ : ∀ i, Set (Fin (n i))}
    {H : ∀ i, Graph ((C i).ports (E₀ i)).Center}
    (masks : SP E (fun i ↦ approximationByTUBlocks_aux_branchMasks ((C i).ports (E₀ i))))
    (data : SP E (fun i ↦ approximationByTUBlocks_aux_chartsOf (C i)))
    (graph : SP E (fun i ↦ ((C i).ports (E₀ i)).centerData (approximationByTUBlocks_aux_ends (H i))))
    (parts : ∀ i, ((C i).ports (E₀ i)).Partition)
    (spec : ∀ i j, approximationByTUBlocks_aux_chartSpec ((C i).block j)) :
    ∃ (l : Ω → ℕ) (Y : ∀ i, Charts (n i) (l i)) (P : ∀ i, Components (C i) (Y i) (E₀ i)),
      SP E (fun i ↦ approximationByTUBlocks_aux_componentData (Y i) (E₀ i)
        ((P i).graph (H i))) ∧ ∀ i j, ((Y i).block j).Good := by
  let l := fun i ↦ (approximationByTUBlocks_aux_heads (C i)).card
  let par := fun i : Steps l ↦ approximationByTUBlocks_aux_parent (C i.1) i.2
  let B := fun i : Steps l ↦ (C i.1).block (par i)
  let Y := fun i : Steps l ↦ approximationByTUBlocks_aux_groups (C i.1) i.2
  let ι := fun i : Steps l ↦ approximationByTUBlocks_aux_inclusion (parts i.1) i.2
  have groups := approximationByTUBlocks_aux_groupCode (C := C) masks.fst.len masks.snd data
  obtain ⟨d,run,h⟩ := approximationByTUBlocks_aux_vecEx (E := E) (n := l)
    (α := fun i ↦ approximationByTUBlocks_aux_result (B i) (Y i))
    (P := fun i d ↦ Component (B i) d.1 (ι i) d.2 ∧ d.1.Good)
    (v := fun i d ↦ approximationByTUBlocks_aux_pieceData (B := B i) d)
    groups.len (by
      intro F f a
      have q := (groups.pull f).get (i := fun i ↦ i.2) a
      have orig := (masks.snd.pull f).get (i := par) q.fst
      have chart := (data.pull f).get (i := par) q.fst
      exact approximationByTUBlocks_aux_pieceCode (E := F)
        (X := fun i ↦ (C i.1).X (par i)) (Y := Y) (ι := ι) (B := B) (fun _ _ ↦ rfl)
        orig q.snd chart (fun i ↦ spec _ _) (fun i ↦ approximationByTUBlocks_aux_groupReach
          (parts i.1) i.2))
  let T := fun i ↦ (⟨fun j ↦ Y ⟨i,j⟩,fun j ↦ (d ⟨i,j⟩).1⟩ : Charts (n i) (l i))
  let P := fun i ↦ (⟨approximationByTUBlocks_aux_groupsPart (parts i),fun j ↦ par ⟨i,j⟩,
    fun j ↦ ι ⟨i,j⟩,fun _ _ ↦ rfl,fun j ↦ (d ⟨i,j⟩).2,fun j ↦ (h ⟨i,j⟩).1⟩ :
      Components (C i) (T i) (E₀ i))
  refine ⟨l,T,P,?_,fun i j ↦ (h ⟨i,j⟩).2⟩
  have sets : SP E (fun i ↦ approximationByTUBlocks_aux_masksOf (T i)) :=
    groups.len.vec fun _ f j ↦ ((groups.pull f).get (i := fun i ↦ i.2) j).snd
  have charts : SP E (fun i ↦ approximationByTUBlocks_aux_chartsOf (T i)) :=
    groups.len.vec fun _ f j ↦ ((run.pull f).get (i := fun i ↦ i.2) j).fst
  refine (masks.fst.both sets).both (charts.both (graph.fst.both (Q := fun _ _ ↦ True) ?_))
  refine groups.len.vec fun F f j ↦ ?_
  have a := ((groups.pull f).get (i := fun i ↦ i.2) j).fst
  have ends := (graph.snd.pull f).get (i := par) a
  have ids := ((run.pull f).get (i := fun i ↦ i.2) j).snd
  refine ids.len.vec fun G g b ↦ ?_
  exact (ends.pull g).get (i := fun i ↦ (d i.1).2 i.2)
    ((ids.pull g).get (i := fun i ↦ i.2) b)

private def approximationByTUBlocks_aux_blocksProgram (c₀ : ℕ) : Prop :=
  ∀ {Ω : Type} {E : Env Ω} {n k s : Ω → ℕ} (Y : ∀ i, Charts (n i) (k i))
    (E₀ : ∀ i, Set (Fin (n i)))
    (L : ∀ i, RationalSpace (Fin (n i))) (V : ∀ i, BinarySpace (Fin (n i)))
    (H : ∀ i, Graph ((Y i).ports (E₀ i)).Center) (A : ∀ i, Matrix (Fin (s i)) (Fin (n i)) ℤ),
    E.pre = (fun _ _ ↦ True) → (∀ i, row (A i) = L i) →
    (∀ i, let D := (Y i).ports (E₀ i)
          D.Partition ∧ D.PortEdges (H i) ∧ D.Join (V i) (H i).cut (Y i).spaces ∧
          D.Extends (H i).cut (Y i).spaces ∧ ∀ j, ((Y i).block j).Good ∧
            Nested ((Y i).block j) (sect (L i) ((Y i).X j)) (proj (L i) ((Y i).X j))) →
    Act E (fun _ ↦ Seed.seed true) → Act E (fun i ↦ OddPivot.input (A i)) →
    Act E (fun i ↦ .idx (H i).vertices) →
    Act E (fun i ↦ approximationByTUBlocks_aux_componentData (Y i) (E₀ i) (H i)) →
    ProgramBounds.ComputesProgram E (fun i ↦
      approximationByTUBlocks_aux_target c₀ (L i) (V i))

theorem approximationByTUBlocks_aux_partition {c₀ : ℕ}
    (body : approximationByTUBlocks_aux_blocksProgram c₀) :
    approximationByTUBlocks_aux_chartProgram c₀ := by
  intro Ω E n k s C E₀ L V H A pre basis ok seed mat masks size graph data
  obtain ⟨_,src⟩ := masks.pair (data.pair graph)
  let F : Env Ω := ⟨fun _ ↦ silent,E.N,
    fun i ↦ approximationByTUBlocks_aux_componentData (C i) (E₀ i) (H i),
    E.pre,src.out.1,src.out.2⟩
  obtain ⟨l,Y,P,out,good⟩ := approximationByTUBlocks_aux_install
    (C := C) (E₀ := E₀) (H := H) (Run.arg F).fst (Run.arg F).snd.fst
    (Run.arg F).snd.snd (fun i ↦ (ok i).1.2.2.1) (fun i j ↦ (ok i).2.2.2 j)
  have ⟨_,z⟩ := seed
  obtain ⟨_,prog⟩ := Seed.Integral.simulated (out.integer fun _ ↦ rfl)
  refine body Y E₀ L V (fun i ↦ (P i).graph (H i)) A pre basis (fun i ↦ ?_)
    seed mat size ⟨_,(z.pair src).comp prog⟩
  obtain ⟨⟨join,extend⟩,nested⟩ := approximationByTUBlocks_aux_components (ok i) (P i)
  exact ⟨(P i).parts,approximationByTUBlocks_aux_parallel (ok i) (P i),join,extend,
    fun j ↦ ⟨good i j,(nested j).1⟩⟩

/-! ## Signing the two lifts of each component -/

section

variable {X Y : Type} [Fintype X] [Fintype Y] {B : Block X}

omit [Fintype X] [Fintype Y] in
private theorem approximationByTUBlocks_aux_stackRename (B : Block X) (e : Y ≃ X) :
    (approximationByTUBlocks_aux_rename B e).stack = B.stack.submatrix id e := by
  ext i j
  cases i <;> rfl

omit [Fintype X] [Fintype Y] in
private theorem approximationByTUBlocks_aux_renameGood (h : B.Good) (e : Y ≃ X) :
    (approximationByTUBlocks_aux_rename B e).Good := by
  obtain ⟨tu,hr,hz,all⟩ := approximationByTUBlocks_aux_renameSpec B e
    ⟨h.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.2⟩
  refine ⟨tu,?_,hr,hz,?_,all⟩
  · apply approximationByTUBlocks_aux_pieceConnected (B := B)
      (ι := e.toEmbedding) (f := Function.Embedding.refl _) (I := e.symm ∘ B.I)
    · obtain ⟨x⟩ := h.2.1.nonempty
      exact ⟨x,Set.ext fun y ↦ ⟨fun _ ↦ h.2.1.preconnected x y,fun _ ↦ e.surjective y⟩⟩
    · exact Set.ext fun a ↦ ⟨fun _ ↦ e.surjective (B.I a),fun _ ↦ ⟨a,rfl⟩⟩
    · exact fun a ↦ e.apply_symm_apply (B.I a)
  · rw [approximationByTUBlocks_aux_stackRename]
    exact h.2.2.2.2.1.map' (Replication.read ℚ e)
      (LinearMap.ker_eq_bot.mpr (Replication.read_injective e.surjective))

omit [Fintype X] [Fintype Y] in
theorem approximationByTUBlocks_aux_copyRows {R : Type} (A : Matrix R X ℤ) (e : Y ≃ X) :
    row (A.submatrix id e) = Replication.copies (row A) e := by
  unfold Replication.copies row
  rw [Submodule.map_span,← Set.range_comp]
  rfl

private theorem approximationByTUBlocks_aux_renameNested {U W : RationalSpace X}
    (h : Nested B U W) (e : Y ≃ X) :
    Nested (approximationByTUBlocks_aux_rename B e)
      (Replication.copies U e) (Replication.copies W e) := by
  refine ⟨Submodule.map_mono h.1,?_,?_,?_,?_⟩
  · exact (approximationByTUBlocks_aux_copies e e.surjective h.2.1 rfl).1
  · exact (approximationByTUBlocks_aux_copies e e.surjective h.2.2.1 rfl).1
  · change bin _ = bin (row (B.T.submatrix id e))
    rw [approximationByTUBlocks_aux_copyRows,bin_eq,bin_eq,Replication.modTwo_copies e.surjective,
      Replication.modTwo_copies e.surjective,← bin_eq,← bin_eq,h.2.2.2.1]
  · rw [approximationByTUBlocks_aux_stackRename,approximationByTUBlocks_aux_copyRows,
      bin_eq,bin_eq,Replication.modTwo_copies e.surjective,
      Replication.modTwo_copies e.surjective,← bin_eq,← bin_eq,h.2.2.2.2]

omit [Fintype X] [Fintype Y] in
private theorem approximationByTUBlocks_aux_signedRename (e : Y ≃ X) (ξ : Y → ℤˣ) :
    approximationByTUBlocks_aux_rename (approximationByTUBlocks_aux_signed B (ξ ∘ e.symm)) e =
      approximationByTUBlocks_aux_signed (approximationByTUBlocks_aux_rename B e) ξ := by
  simp only [approximationByTUBlocks_aux_rename,approximationByTUBlocks_aux_signed]
  congr 1 <;> ext i j <;>
    simp [approximationByTUBlocks_aux_rowSigns,signColumns,Function.comp_def]

omit [Fintype X] [Fintype Y] in
private theorem approximationByTUBlocks_aux_signedBinary (B : Block X) (ξ : X → ℤˣ) :
    row₂ (approximationByTUBlocks_aux_signed B ξ).withPorts = row₂ B.withPorts := by
  let rows : (Fin B.b ⊕ Fin B.r) → ℤˣ := Sum.elim (ξ ∘ B.I) (fun _ ↦ 1)
  let cols : (X ⊕ Fin (portCount B.r)) → ℤˣ := Sum.elim ξ (fun _ ↦ 1)
  have eq : (approximationByTUBlocks_aux_signed B ξ).withPorts =
      approximationByTUBlocks_aux_rowSigns (signColumns B.withPorts cols) rows := by
    ext (i : Fin B.b ⊕ Fin B.r) (j : X ⊕ Fin (portCount B.r))
    cases i <;> cases j <;>
      simp [rows,cols,approximationByTUBlocks_aux_signed,Block.withPorts,
        approximationByTUBlocks_aux_rowSigns,signColumns]
  rw [eq,approximationByTUBlocks_aux_flip]

end

private theorem approximationByTUBlocks_aux_sectionSegment {n : ℕ}
    (L : RationalSpace (Fin n)) (X : Set (Fin n)) :
    DisplayTree.segment L X.toFinset true =
      Replication.copies (sect L X) (approximationByTUBlocks_aux_labelsOf X) := by
  let S : Set (Fin n) := ↑X.toFinset
  have eq : approximationByTUBlocks_aux_pin L S = approximationByTUBlocks_aux_pin L X :=
    congrArg (approximationByTUBlocks_aux_pin L) (Set.coe_toFinset X)
  ext z
  constructor
  · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
    change x ∈ approximationByTUBlocks_aux_pin L S at hx
    rw [eq] at hx
    exact ⟨_,⟨x,hx,rfl⟩,rfl⟩
  · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
    change x ∈ approximationByTUBlocks_aux_pin L X at hx
    rw [← eq] at hx
    exact ⟨_,⟨x,hx,rfl⟩,rfl⟩

private theorem approximationByTUBlocks_aux_uncopy {X Y : Type} (e : X ≃ Y)
    {U V : RationalSpace Y} (h : Replication.copies U e = Replication.copies V e) :
    U = V :=
  (Replication.copies_leftInverse U e.apply_symm_apply).symm.trans
    ((congrArg (fun W ↦ Replication.copies W e.symm) h).trans
      (Replication.copies_leftInverse V e.apply_symm_apply))

private def approximationByTUBlocks_aux_matched {n : ℕ} {X : Set (Fin n)}
    (B : Block X) (L : RationalSpace (Fin n)) (y : Value) :=
  ∃ ξ : X → ℤˣ, let D := approximationByTUBlocks_aux_signed B ξ
    row D.T = sect L X ∧ row D.stack = proj L X ∧ y = approximationByTUBlocks_aux_chartData D

private theorem approximationByTUBlocks_aux_match {Ω : Type} {E : Env Ω} {n s : Ω → ℕ}
    {X : ∀ i, Set (Fin (n i))} {B : ∀ i, Block (X i)}
    {L : ∀ i, RationalSpace (Fin (n i))}
    {A : ∀ i, Matrix (Fin (s i)) (Fin (n i)) ℤ}
    (pre : E.pre = (fun _ _ ↦ True)) (basis : ∀ i, row (A i) = L i)
    (seed : Act E (fun _ ↦ Seed.seed true)) (mat : Act E (fun i ↦ OddPivot.input (A i)))
    (mask : Act E (fun i ↦ .vec (n i) fun j ↦ .bit (decide (j ∈ X i))))
    (data : Act E (fun i ↦ approximationByTUBlocks_aux_chartData (B i)))
    (good : ∀ i, (B i).Good)
    (nested : ∀ i, Nested (B i) (sect (L i) (X i)) (proj (L i) (X i))) :
    ProgramBounds.ComputesProgram E (fun i ↦
      approximationByTUBlocks_aux_matched (B i) (L i)) := by
  let e := fun i ↦ approximationByTUBlocks_aux_labelsOf (X i)
  let U := fun i ↦ Replication.copies (sect (L i) (X i)) (e i)
  let W := fun i ↦ Replication.copies (proj (L i) (X i)) (e i)
  let D := fun i ↦ approximationByTUBlocks_aux_rename (B i) (e i)
  have nest (i) : Nested (D i) (U i) (W i) :=
    approximationByTUBlocks_aux_renameNested (nested i) (e i)
  have m : Act E (fun i ↦ .mask (X i).toFinset) := actCongr mask fun _ ↦ by simp [Value.mask]
  obtain ⟨r,M,src,info⟩ := approximationByTUBlocks_aux_minor (A := A) true seed mat m
  have rep (i) : IntegralBasis (M i)ᵀ (U i) := by
    have h := info i
    rw [basis,approximationByTUBlocks_aux_sectionSegment] at h
    exact h
  obtain ⟨p,d,w,run⟩ := smallChartsAtFixedMu 1 le_rfl
  have call : ProgramBounds.ComputesProgram E (fun i ↦ SmallCharts 1 (U i) (r i)) := by
    apply ProgramBounds.call (q := p) (d := d) (e := w) (x := fun i ↦
      OddPivot.input (M i)) (seed.pair src) (approximationByTUBlocks_aux_rowsTime (A := M) src)
    intro i
    have eq : row (M i) = U i := (rep i).2
    rw [← eq]
    exact run _ (rep i).1 ((congrArg μ eq).trans (nest i).2.1).le
  refine ProgramBounds.recover (seed.pair (src.fst.pair data)) call
    fun z ok F _ hf input reply ↦ ?_
  choose I C chart _ _ _ _ eq using ok
  choose T tu ht using fun i ↦ Saturation.integral_of_rational_tu
    ((spacesWithMuOne.1 (U i)).2.1.mp (nest i).2.1 _ _ (chart i))
  have pres (i) : IntegralBasis (T i)ᵀ (U i) := by
    change BasisMatrix (overQ (T i))ᵀ (U i)
    rw [show overQ (T i) = C i from ht i]
    exact (chart i).1
  have t : Act F (fun i ↦ .integerMatrix (T i)) :=
    actCongr (actCongr reply eq).snd fun i ↦ congrArg Value.mat (ht i).symm
  obtain ⟨q,b,y,exec,sil,time,bits,ans⟩ := approximationByTUBlocks_aux_signRun
    (B := D) (U := U) (W := W) (A := T) (hf.trans pre) input.fst input.snd.snd
    (input.snd.fst.pair t) tu pres (fun i ↦ approximationByTUBlocks_aux_renameGood
      (good i) (e i)) nest
  refine ⟨q,b,y,exec,sil,time,bits,fun i ↦ ?_⟩
  have ans_i := ans i
  unfold D at ans_i
  obtain ⟨ξ,small,big,out⟩ := ans_i
  refine ⟨ξ ∘ (e i).symm,?_,?_,?_⟩
  · apply approximationByTUBlocks_aux_uncopy (e i)
    rw [← approximationByTUBlocks_aux_copyRows]
    rw [← approximationByTUBlocks_aux_signedRename (B := B i) (e i) ξ] at small
    exact small
  · apply approximationByTUBlocks_aux_uncopy (e i)
    rw [← approximationByTUBlocks_aux_copyRows,← approximationByTUBlocks_aux_stackRename]
    rw [← approximationByTUBlocks_aux_signedRename (B := B i) (e i) ξ] at big
    exact big
  · rw [← approximationByTUBlocks_aux_signedRename (B := B i) (e i) ξ] at out
    exact out

def approximationByTUBlocks_aux_finalProgram (c₀ : ℕ) : Prop :=
  ∀ {Ω : Type} {E : Env Ω} {n k s : Ω → ℕ} (Y : ∀ i, Charts (n i) (k i))
    (E₀ : ∀ i, Set (Fin (n i)))
    (L : ∀ i, RationalSpace (Fin (n i))) (V : ∀ i, BinarySpace (Fin (n i)))
    (H : ∀ i, Graph ((Y i).ports (E₀ i)).Center) (A : ∀ i, Matrix (Fin (s i)) (Fin (n i)) ℤ),
    E.pre = (fun _ _ ↦ True) → (∀ i, row (A i) = L i) →
    (∀ i, let D := (Y i).ports (E₀ i)
          D.Partition ∧ D.PortEdges (H i) ∧ D.Join (V i) (H i).cut (Y i).spaces ∧
          D.Extends (H i).cut (Y i).spaces ∧ ∀ j, ((Y i).block j).Good ∧
            row ((Y i).block j).T = sect (L i) ((Y i).X j) ∧
            row ((Y i).block j).stack = proj (L i) ((Y i).X j)) →
    Act E (fun _ ↦ Seed.seed true) → Act E (fun i ↦ OddPivot.input (A i)) →
    Act E (fun i ↦ .idx (H i).vertices) →
    Act E (fun i ↦ approximationByTUBlocks_aux_componentData (Y i) (E₀ i) (H i)) →
    ProgramBounds.ComputesProgram E (fun i ↦
      approximationByTUBlocks_aux_target c₀ (L i) (V i))

theorem approximationByTUBlocks_aux_signCharts {c₀ : ℕ}
    (body : approximationByTUBlocks_aux_finalProgram c₀) :
    approximationByTUBlocks_aux_blocksProgram c₀ := by
  intro Ω E n k s Y E₀ L V H A pre basis ok seed mat size data
  let R := fun i : Steps k ↦ approximationByTUBlocks_aux_matched ((Y i.1).block i.2) (L i.1)
  have call := approximationByTUBlocks_aux_tabulate (P := R) data.snd.fst.len
    (seed.pair (mat.pair data)) (by
      intro F _ hf src a
      have mask : Act F (fun i ↦ .vec (n i.1) fun j ↦ .bit (decide (j ∈ (Y i.1).X i.2))) :=
        mapAct src.fst (src.snd.snd.fst.snd.pair a) fun _ d ↦ d.fst.get (i := fun i ↦ i.2) d.snd
      have chart : Act F (fun i ↦ approximationByTUBlocks_aux_chartData ((Y i.1).block i.2)) :=
        mapAct src.fst (src.snd.snd.snd.fst.pair a) fun _ d ↦ d.fst.get (i := fun i ↦ i.2) d.snd
      exact approximationByTUBlocks_aux_match (E := F) (A := fun i ↦ A i.1)
        (X := fun i ↦ (Y i.1).X i.2) (B := fun i ↦ (Y i.1).block i.2) (L := fun i ↦ L i.1)
        (by rw [hf,pre]) (fun i ↦ basis i.1) src.fst src.snd.fst mask chart
        (fun i ↦ ((ok i.1).2.2.2.2 i.2).1) (fun i ↦ ((ok i.1).2.2.2.2 i.2).2))
  refine ProgramBounds.recover
    ((seed.pair mat).pair (size.pair (data.fst.pair data.snd.snd))) call
    fun z reply F _ hf arg ans ↦ ?_
  choose y h out using reply
  have each (i j) := h i j
  unfold R approximationByTUBlocks_aux_matched at each
  choose ξ small big eq using each
  let C := fun i ↦ (⟨(Y i).X,fun j ↦ approximationByTUBlocks_aux_signed ((Y i).block j)
    (ξ i j)⟩ : Charts (n i) (k i))
  have code : Act F (fun i ↦ approximationByTUBlocks_aux_chartsOf (C i)) :=
    actCongr ans fun i ↦ (out i).trans (congrArg (Value.vec _) (funext (eq i)))
  refine body C E₀ L V H A (hf.trans pre) basis (fun i ↦ ?_)
    arg.fst.fst arg.fst.snd arg.snd.fst (arg.snd.snd.fst.pair (code.pair arg.snd.snd.snd))
  have same : (C i).spaces = (Y i).spaces :=
    funext fun j ↦ approximationByTUBlocks_aux_signedBinary ((Y i).block j) (ξ i j)
  obtain ⟨part,edges,join,ext,hb⟩ := ok i
  refine ⟨part,edges,?_,?_,fun j ↦ ⟨approximationByTUBlocks_aux_signedGood
    (hb j).1 (ξ i j),small i j,big i j⟩⟩
  · rw [same]
    exact join
  · rw [same]
    exact ext

/-! ## Coefficients on the terminal rows -/

private theorem approximationByTUBlocks_aux_inverse {X R : Type} [Fintype X] [Fintype R]
    [DecidableEq R] {M : Matrix R X ℤ} (tu : TU M)
    (full : LinearIndependent ℚ (overQ M).row) :
    ∃ D : Matrix X R ℤ, M * D = 1 := by
  have hi : LinearIndependent ℚ (overQ M)ᵀ.col := full
  obtain ⟨I,hI⟩ := (MinorBounds.independent_iff_square _).mp hi
  rw [← transpose_submatrix,det_transpose] at hI
  have nz : (M.submatrix id I).det ≠ 0 := by
    apply (Int.cast_ne_zero (α := ℚ)).mp
    rw [Int.cast_det]
    exact hI
  have unit : IsUnit (M.submatrix id I).det := by
    obtain ⟨s,hs⟩ := (isTotallyUnimodular_iff_fintype M).mp tu R id I
    rw [← hs] at nz ⊢
    cases s <;> simp at nz ⊢
  let A := (1 : Matrix X X ℤ).submatrix (Equiv.refl X) I
  have eq : M * A = M.submatrix id I := (mul_submatrix_one (Equiv.refl X) I M)
  exact ⟨A * (M.submatrix id I)⁻¹,by rw [← Matrix.mul_assoc,eq,mul_nonsing_inv _ unit]⟩

theorem approximationByTUBlocks_aux_inverseBlock {X : Type} [Fintype X] {B : Block X}
    (h : B.Good) : ∃ D : Matrix X (Fin B.b ⊕ Fin B.r) ℤ, B.stack * D = 1 := by
  apply approximationByTUBlocks_aux_inverse _ h.2.2.2.2.1
  have eq : B.stack = B.withPorts.submatrix id Sum.inl := by
    ext i j
    cases i <;> rfl
  rw [eq]
  exact h.2.2.2.2.2.submatrix _ _

private theorem approximationByTUBlocks_aux_mulCast {K X Y R : Type} [CommRing K] [Fintype Y]
    (A : Matrix X Y ℤ) (B : Matrix Y R ℤ) :
    (A * B).map (Int.castRingHom K) = A.map (Int.castRingHom K) * B.map (Int.castRingHom K) := by
  ext i j
  exact (Int.castRingHom K).map_matrix_mul A B i j

theorem approximationByTUBlocks_aux_vecCast {K X Y : Type} [CommRing K] [Fintype X]
    (A : Matrix X Y ℤ) (x : X → ℤ) :
    (fun j ↦ ((x ᵥ* A) j : K)) = (fun i ↦ (x i : K)) ᵥ* A.map (Int.castRingHom K) :=
  funext fun j ↦ (Int.castRingHom K).map_vecMul A x j

theorem approximationByTUBlocks_aux_right {K X R : Type} [CommRing K] [Fintype X]
    [Fintype R] [DecidableEq R] {M : Matrix R X ℤ} {D : Matrix X R ℤ} (eq : M * D = 1)
    (x : R → K) :
    (x ᵥ* M.map (Int.castRingHom K)) ᵥ* D.map (Int.castRingHom K) = x := by
  have one : (1 : Matrix R R ℤ).map (Int.castRingHom K) = 1 := by
    ext i j
    simp [Matrix.one_apply]
  rw [vecMul_vecMul,← approximationByTUBlocks_aux_mulCast,eq,one,vecMul_one]

theorem approximationByTUBlocks_aux_combo {X R K : Type} [Field K] [Fintype R]
    (A : Matrix R X K) (x : X → K) :
    x ∈ Submodule.span K (Set.range A.row) ↔ ∃ c, c ᵥ* A = x := by
  rw [← range_vecMulLinear]
  rfl

section

variable {X : Type} [Fintype X] {B : Block X}
    {D : Matrix X (Fin B.b ⊕ Fin B.r) ℤ}

theorem approximationByTUBlocks_aux_resolve (inv : B.stack * D = 1)
    {x : X → ℚ} (mem : x ∈ row B.stack) :
    let c := x ᵥ* overQ D
    x = (c ∘ Sum.inl) ᵥ* overQ B.T + (c ∘ Sum.inr) ᵥ* overQ B.A := by
  obtain ⟨a,rfl⟩ := (approximationByTUBlocks_aux_combo _ _).mp mem
  have val : (a ᵥ* overQ B.stack) ᵥ* overQ D = a := approximationByTUBlocks_aux_right inv a
  have eq : overQ B.stack = (overQ B.T).fromRows (overQ B.A) := by
    ext i j
    cases i <;> rfl
  dsimp only
  rw [val,eq,vecMul_fromRows]

theorem approximationByTUBlocks_aux_portValues (inv : B.stack * D = 1)
    {w : X ⊕ Fin (portCount B.r) → ZMod 2} (mem : w ∈ row₂ B.withPorts) :
    let c := (w ∘ Sum.inl) ᵥ* D.map (Int.castRingHom (ZMod 2))
    w ∘ Sum.inr = (c ∘ Sum.inr) ᵥ* (Approx.J B.r).map (Int.castRingHom (ZMod 2)) := by
  let f := Int.castRingHom (ZMod 2)
  obtain ⟨a,rfl⟩ := (approximationByTUBlocks_aux_combo _ _).mp mem
  have phys : (a ᵥ* B.withPorts.map f) ∘ Sum.inl = a ᵥ* B.stack.map f := by
    funext j
    apply congrArg (dotProduct a)
    funext i
    cases i <;> rfl
  have port : (a ᵥ* B.withPorts.map f) ∘ Sum.inr =
      (a ∘ Sum.inr) ᵥ* (Approx.J B.r).map f := by
    funext j
    simp [vecMul,dotProduct,Fintype.sum_sum_type,Block.withPorts]
  dsimp only
  rw [phys,port,approximationByTUBlocks_aux_right inv]

end

theorem approximationByTUBlocks_aux_diagonal {ι E₀ K : Type} [Fintype ι] [Fintype E₀]
    [CommRing K] {U Y : ι → Type} [∀ i, Fintype (U i)]
    (A : ∀ i, Matrix (U i) (Y i) ℤ) (c : (Σ i, U i) ⊕ E₀ → K)
    (i : ι) (y : Y i) :
    (c ᵥ* (fromBlocks (blockDiagonal' A) 0 0 (1 : Matrix E₀ E₀ ℤ)).map
      (Int.castRingHom K)) (.inl ⟨i,y⟩) =
      ((fun a ↦ c (.inl ⟨i,a⟩)) ᵥ* (A i).map (Int.castRingHom K)) y := by
  simp only [vecMul,dotProduct,Fintype.sum_sum_type,Fintype.sum_sigma,map_apply,
    fromBlocks_apply₁₁,fromBlocks_apply₂₁]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ h
    simp [blockDiagonal'_apply_ne _ _ _ h]
  · simp

theorem approximationByTUBlocks_aux_untouched {ι E₀ K : Type} [Fintype ι] [Fintype E₀]
    [CommRing K] {U Y : ι → Type} [∀ i, Fintype (U i)]
    (A : ∀ i, Matrix (U i) (Y i) ℤ) (c : (Σ i, U i) ⊕ E₀ → K)
    (y : E₀) :
    (c ᵥ* (fromBlocks (blockDiagonal' A) 0 0 (1 : Matrix E₀ E₀ ℤ)).map
      (Int.castRingHom K)) (.inr y) = c (.inr y) := by
  simp [vecMul,dotProduct,Fintype.sum_sum_type,Matrix.one_apply]

theorem approximationByTUBlocks_aux_privateValue {ι E₀ K : Type} [Fintype ι]
    [CommRing K] {Y : ι → Type} (B : ∀ i, Block (Y i))
    (c : (Σ i, Fin (B i).b) → K) (i : ι) (y : Y i) :
    (c ᵥ* (privateCharts B E₀).map (Int.castRingHom K)) (.inl ⟨i,y⟩) =
      ((fun a ↦ c ⟨i,a⟩) ᵥ* (B i).T.map (Int.castRingHom K)) y := by
  simp only [vecMul,dotProduct,Fintype.sum_sigma,map_apply,privateCharts,fromCols_apply_inl]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ h
    simp [blockDiagonal'_apply_ne _ _ _ h]
  · simp

section

variable {n k : ℕ} (Y : Charts n k) (E₀ : Set (Fin n))

abbrev approximationByTUBlocks_aux_physical :=
  (Σ i, ↥(Y.X i)) ⊕ ↥E₀

abbrev approximationByTUBlocks_aux_edgesOf :=
  (Σ i, Fin (portCount (Y.block i).r)) ⊕ ↥E₀

abbrev approximationByTUBlocks_aux_decoders :=
  ∀ i, Matrix ↥(Y.X i) (Fin (Y.block i).b ⊕ Fin (Y.block i).r) ℤ

def approximationByTUBlocks_aux_flat :
    approximationByTUBlocks_aux_physical Y E₀ → Fin n :=
  Sum.elim (fun a ↦ a.2.val) Subtype.val

theorem approximationByTUBlocks_aux_indexed (h : (Y.ports E₀).Partition) :
    Function.Bijective (approximationByTUBlocks_aux_flat Y E₀) := by
  have disj (i) (a : Y.X i) (b : E₀) : a.val ≠ b.val := by
    intro e
    have mem : b.val ∈ E₀ := b.property
    have eq : E₀ = (⋃ i, Y.X i)ᶜ := h.2
    have off := Eq.mp (congrArg (fun s : Set (Fin n) ↦ b.val ∈ s) eq) mem
    exact off (Set.mem_iUnion.mpr ⟨i,e ▸ a.property⟩)
  constructor
  · rintro (⟨i,a⟩|b) (⟨j,c⟩|d) e
    · change a.val = c.val at e
      have eq : i = j := approximationByTUBlocks_aux_unique h
        (show c.val ∈ Y.X i from e ▸ a.property) c.property
      subst j
      obtain rfl := Subtype.ext e
      rfl
    · exact (disj i a d e).elim
    · exact (disj j c b e.symm).elim
    · exact congrArg Sum.inr (Subtype.ext e)
  · intro x
    by_cases hx : x ∈ E₀
    · exact ⟨.inr ⟨x,hx⟩,rfl⟩
    have mem : x ∈ ⋃ i, Y.X i := by
      by_contra ne
      apply hx
      rw [show E₀ = (⋃ i, Y.X i)ᶜ from h.2]
      exact ne
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp mem
    exact ⟨.inl ⟨i,⟨x,hi⟩⟩,rfl⟩

def approximationByTUBlocks_aux_coeff (D : approximationByTUBlocks_aux_decoders Y)
    (K : Type) [CommRing K] :
    (Fin n → K) →ₗ[K] (Channels Y.block E₀ → K) where
  toFun x := Sum.elim (fun a ↦
    ((fun y : Y.X a.1 ↦ x y.val) ᵥ* (D a.1).map (Int.castRingHom K)) (.inr a.2))
    (fun y ↦ x y.val)
  map_add' x y := by
    funext a
    cases a with
    | inl a =>
      exact congrFun (add_vecMul ((D a.1).map (Int.castRingHom K))
        (fun z : Y.X a.1 ↦ x z) (fun z : Y.X a.1 ↦ y z)) (.inr a.2)
    | inr => rfl
  map_smul' c x := by
    funext a
    cases a with
    | inl a =>
      exact congrFun (smul_vecMul c (fun z : Y.X a.1 ↦ x z)
        ((D a.1).map (Int.castRingHom K))) (.inr a.2)
    | inr => rfl

def approximationByTUBlocks_aux_psi (D : approximationByTUBlocks_aux_decoders Y)
    (K : Type) [CommRing K] :
    (Fin n → K) →ₗ[K] (approximationByTUBlocks_aux_edgesOf Y E₀ → K) :=
  ((intervalSum Y.block E₀).map (Int.castRingHom K)).vecMulLinear.comp
    (approximationByTUBlocks_aux_coeff Y E₀ D K)

theorem approximationByTUBlocks_aux_coeffCast
    (D : approximationByTUBlocks_aux_decoders Y) (K : Type) [CommRing K] (x : Fin n → ℤ) :
    approximationByTUBlocks_aux_coeff Y E₀ D K (fun i ↦ (x i : K)) =
      fun a ↦ (approximationByTUBlocks_aux_coeff Y E₀ D ℤ x a : K) := by
  funext a
  rcases a with ⟨i,a⟩|a
  · change _ = ((((fun z : Y.X i ↦ x z) ᵥ* (D i).map (Int.castRingHom ℤ)) (.inr a) : ℤ) : K)
    have eq : (D i).map (Int.castRingHom ℤ) = D i := by ext; simp
    rw [eq]
    exact ((Int.castRingHom K).map_vecMul (D i) (fun z ↦ x z) (.inr a)).symm
  · rfl

end
end GroupOptimization.DeltaModularIP
end
