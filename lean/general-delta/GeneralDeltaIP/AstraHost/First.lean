import GeneralDeltaIP.AstraHost.Anchor

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Host

open Matrix Module GroupSFM GroupSFM.Machine GroupConstrainedIP
open Polyhedra IP GroupConstrainedIP.Certificates TrimodularIP.Margin TrimodularIP.Program
open scoped Classical

/-! # Initial configuration, its relation and its exact direction count -/

open TrimodularIP.Sites

variable {m v n d : ℕ}

theorem dir_single {M : Mat ℤ 0 n} (P : Mat ℤ d n) {z}
    (h : Circuits.Circuit (Circuits.null M) z) {j} (hj : z j ≠ 0) :
    Dir (P *ᵥ z) (P.col j) := by
  have tu : M.IsTotallyUnimodular := incidence M (fun i ↦ i.elim0)
    (fun _ i ↦ i.elim0) (fun _ i ↦ i.elim0)
  obtain ⟨_,g⟩ := fundamental M tu
  have li : LinearIndependent ℚ (overQ M).row := linearIndependent_empty_type
  obtain ⟨I,_,_,s⟩ := g li z h j hj
  have eq : z = Pi.single j (z j) := by
    ext k
    by_cases a : k = j
    · simp [a]
    rw [Pi.single_eq_of_ne a]
    by_contra x
    obtain ⟨i,_⟩ := (s x).resolve_left a
    exact i.elim0
  have b := abs_le.mp ((UnitSpace.of_null tu).unit _ h j)
  rw [eq,mulVec_single]
  rcases show z j = 1 ∨ z j = -1 by omega with a|a <;> simp [a,Dir]

def oneMark (x : Fin d → ℤ) : Mat ℤ d 3 := fun i ↦ ![x i,0,0]

namespace Block

variable (B : Block v (m+1))

theorem w_inj : Function.Injective B.W.col := by
  intro i j e
  have h (l : Fin m) : (if l.succ = i then (1 : ℤ) else 0) =
      (if l.succ = j then 1 else 0) := by
    simpa [W,omitRoot,Matrix.one_apply] using congrFun e (Fin.natAdd B.q l)
  induction i using Fin.cases with
  | zero =>
    induction j using Fin.cases with
    | zero => rfl
    | succ j => have := h j; simp at this
  | succ i =>
    have := h i
    simpa using this

theorem covers (j) : RepresentsDir (Clean.matrix B.raw) (B.old.col j) := by
  by_cases h : B.old.col j = 0
  · exact .inl h
  exact .inr (Clean.covered B.raw h (j := Fin.castAdd _ j) (.inl (cjoin_col_left _ _ _).symm))

def board (large : 3 ≤ m) : Board m where
  d := B.q + m
  n := Clean.count B.raw
  H := Clean.matrix B.raw
  W := B.W
  large := large
  tu := Clean.tu _ B.raw_units B.raw_tu
  units := Clean.units _
  nz i := (Clean.mem _ i).1
  distinct := Clean.distinct _
  root := B.initial_root
  indep := B.initial_indep
  anchor i j ne := by
    have h : B.W.col i - B.W.col j ≠ 0 := sub_ne_zero.mpr (B.w_inj.ne ne)
    exact Clean.covered B.raw h (j := Fin.natAdd B.n (finProdFinEquiv (i,j)))
      (.inl ((cjoin_col_right _ _ _).trans (B.col_added i j)).symm)

open Finset in
theorem count : Clean.count B.raw ≤ B.n + (m+1).choose 2 := by
  let T := powersetCard 2 (univ : Finset (Fin (m+1)))
  have ex (t : T) : ∃ i j, i ≠ j ∧ t.val = {i,j} :=
    card_eq_two.mp (mem_powersetCard.mp t.property).2
  choose a b ne pair using ex
  let f : Fin B.n ⊕ T → Fin (B.q+m) → ℤ := Sum.elim B.old.col fun t ↦ B.W.col (a t) - B.W.col (b t)
  have cover (j) (h : B.raw.col j ≠ 0) : ∃ i, Dir (B.raw.col j) (f i) := by
    induction j using Fin.addCases with
    | left j => exact ⟨.inl j,.inl (cjoin_col_left _ _ _)⟩
    | right k =>
      obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective k
      rw [raw,cjoin_col_right,B.col_added] at h ⊢
      have diff : i ≠ j := fun e ↦ h (by simp [e])
      let t : T := ⟨{i,j},mem_powersetCard.mpr ⟨subset_univ _,by simp [diff]⟩⟩
      have ha : a t = i ∨ a t = j := by
        have g : a t ∈ t.val := by rw [pair]; simp
        simpa [t] using g
      have hb : b t = i ∨ b t = j := by
        have g : b t ∈ t.val := by rw [pair]; simp
        simpa [t] using g
      refine ⟨.inr t,?_⟩
      change Dir _ (B.W.col (a t) - B.W.col (b t))
      have := ne t
      rcases ha with h|h <;> rcases hb with g|g
      · exact (this (h.trans g.symm)).elim
      · exact .inl (by rw [h,g])
      · exact .inr (by rw [h,g,neg_sub])
      exact (this (h.trans g.symm)).elim
  simpa [T] using Clean.bound B.raw B.raw_units f cover

def start (large : 3 ≤ m) : Config m where
  toBoard := B.board large
  e := B.n
  p := 0
  t := B.n
  M := 0
  P := B.old
  I := Fin.elim0
  owner := id
  T := fun i ↦ oneMark (B.old.col i)

theorem start_valid (large : 3 ≤ m) : (B.start large).Valid where
  tu := incidence _ (fun i ↦ i.elim0) (fun _ i ↦ i.elim0) (fun _ i ↦ i.elim0)
  units := by ext i; exact i.elim0
  clear := by ext _ j; exact j.elim0
  localRows i := i.elim0
  marked u i := by
    change RepresentsDir (Clean.matrix B.raw) ((oneMark (B.old.col u)).col i)
    fin_cases i
    · exact B.covers u
    · exact .inl rfl
    exact .inl rfl
  shape _ := .inl ⟨rfl,rfl⟩
  exports _ h j hj := .inr ⟨0,dir_single B.old h hj⟩

theorem sum_eq {x y : Fin (m+1) → ℚ} (hx : ∑ i,x i = 0) (hy : ∑ i,y i = 0) :
    x ∘ Fin.succ = y ∘ Fin.succ ↔ x = y := by
  refine ⟨fun h ↦ ?_,fun h ↦ by rw [h]⟩
  ext i
  induction i using Fin.cases with
  | succ i => exact congrFun h i
  | zero =>
    rw [Fin.sum_univ_succ] at hx hy
    have e : ∀ i : Fin m, x i.succ = y i.succ := fun i ↦ congrFun h i
    simp_rw [e] at hx
    exact add_right_cancel (hx.trans hy.symm)

theorem first_rel (large : 3 ≤ m) (x : Fin B.n → ℚ) (ξ : Fin (m+1) → ℚ) (z : ∑ i, ξ i = 0) :
    (B.start large).rel x ξ ↔ B.rel x ξ := by
  have a : overQ B.bottom *ᵥ x = (overQ B.reading *ᵥ x) ∘ Fin.succ := rfl
  have b : overQ (omitRoot m) *ᵥ ξ = ξ ∘ Fin.succ := by
    ext i
    simp [overQ,omitRoot,mulVec,Matrix.one_apply,dotProduct]
  have eq := sum_eq (B.balanced x) z
  change overQ (0 : Mat ℤ 0 B.n) *ᵥ x = 0 ∧ overQ B.old *ᵥ x = overQ B.W *ᵥ ξ ↔ _
  rw [B.rel_iff,old,W,mapR,mapR,rjoin_vec,rjoin_vec,append_eq,a,b,eq]
  simp [overQ]

end Block

end GroupOptimization.GeneralDeltaIP.Astra.Host
