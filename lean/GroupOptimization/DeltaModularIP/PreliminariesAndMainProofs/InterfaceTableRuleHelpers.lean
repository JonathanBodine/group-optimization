import Challenges.DeltaModularIP.Shared.Slices
import GroupOptimization.DeltaModularIP.Defs
import GroupOptimization.DeltaModularIP.Shared.BoundedLoops
import GroupOptimization.DeltaModularIP.Shared.LocalPrograms

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Matrix Module GroupSFM.Machine
open scoped Classical

variable {E K : Type} [Field K] [Fintype E] {n r s : ℕ}

open Shared

/-! ## Spaces along a tree -/

open Interface

theorem interfaceTableRule_aux_cast {J : Type} [Fintype J]
    (Q : Matrix (Fin r) J ℤ) (x : J → ℤ) :
    overQ Q *ᵥ (fun j ↦ (x j : ℚ)) = fun i ↦ ((Q *ᵥ x) i : ℚ) := by
  ext i
  simp [mulVec, dotProduct, overQ]

theorem interfaceTableRule_aux_split (Q : Matrix (Fin r) E ℤ) (S : Set E)
    (x : E → ℚ) :
    overQ Q *ᵥ x = overQ (Q.submatrix id (Subtype.val : S → E)) *ᵥ (fun i ↦ x i) +
      overQ (Q.submatrix id (Subtype.val : ↥(Sᶜ) → E)) *ᵥ (fun i ↦ x i) := by
  ext i
  exact (Fintype.sum_subtype_add_sum_subtype (· ∈ S) (fun j ↦ (Q i j : ℚ) * x j)).symm

omit [Fintype E] in
theorem interfaceTableRule_aux_extend (S : Set E) (x : S → ℚ) (y : ↥(Sᶜ) → ℚ) :
    ∃ z : E → ℚ, (∀ i : S, z i = x i) ∧ ∀ i : ↥(Sᶜ), z i = y i := by
  refine ⟨fun i ↦ if h : i ∈ S then x ⟨i, h⟩ else y ⟨i, h⟩, ?_, ?_⟩
  · intro i
    simp [i.property]
  · intro i
    simp [show i.val ∉ S from i.property]

private theorem countingInterfaceValues_aux_kernel (Q : Matrix (Fin r) E ℤ) (S : Set E) :
    kernel (Q.submatrix id (Subtype.val : S → E)) = sect (kernel Q) S := by
  ext x
  constructor
  · intro hx
    obtain ⟨w, hw, hw'⟩ := interfaceTableRule_aux_extend S x 0
    refine ⟨w, ⟨?_, funext hw'⟩, funext hw⟩
    change overQ Q *ᵥ w = 0
    rw [interfaceTableRule_aux_split Q S w, funext hw, funext hw', mulVec_zero, add_zero]
    exact hx
  · rintro ⟨w, ⟨h, hz⟩, rfl⟩
    change overQ Q *ᵥ w = 0 at h
    change (fun i : ↥(Sᶜ) ↦ w i) = 0 at hz
    rw [interfaceTableRule_aux_split Q S w, hz, mulVec_zero, add_zero] at h
    exact h

private theorem countingInterfaceValues_aux_coset (L : RationalSpace E) (y₀ : E → ℚ)
    (S : Set E) {k : ℕ} (A : Matrix (Fin k) S ℤ)
    (hA : kernel A ⊓ proj L S = sect L S) (x : S → ℚ)
    (hx : (fun i ↦ x i - y₀ i) ∈ proj L S) (b : Fin k → ℚ)
    (hb : overQ A *ᵥ x = b) :
    {y : S → ℚ | (fun i ↦ y i - y₀ i) ∈ proj L S ∧ overQ A *ᵥ y = b} =
      {y | y - x ∈ sect L S} := by
  rw [← hA, ← hb]
  ext y
  simp only [Set.mem_ofPred_eq, Submodule.mem_inf, kernel, LinearMap.mem_ker,
    mulVecLin_apply, mulVec_sub, sub_eq_zero]
  let v := fun i : S ↦ y₀ i
  change y - v ∈ proj L S ∧ _ ↔ _ ∧ _
  have e : y - x = (y - v) - (x - v) := (sub_sub_sub_cancel_right _ _ _).symm
  rw [e, Submodule.sub_mem_iff_left _ (show x - v ∈ proj L S from hx), and_comm]

private theorem countingInterfaceValues_aux_card (S : Set E) {d : ℕ}
    (A : Matrix (Fin d) S ℤ) (ℓ u : S → ℤ) (W : ℕ) (c : ℝ) (hc : 0 ≤ c)
    (ha : ∀ i j, |(A i j : ℝ)| ≤ c) (hl : ℓ ≤ u) (hw : ∀ j, u j - ℓ j ≤ (W : ℤ)) :
    ((tuples S A ℓ u).card : ℝ) ≤ (1 + Fintype.card E * c * W) ^ d := by
  let lo := fun i j ↦ min (A i j * ℓ j) (A i j * u j)
  let hi := fun i j ↦ max (A i j * ℓ j) (A i j * u j)
  have diff (i j) : ((hi i j - lo i j : ℤ) : ℝ) ≤ c * W := by
    unfold hi lo
    rw [max_sub_min_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg (sub_nonneg.mpr (hl j))]
    push_cast
    exact mul_le_mul (ha i j) (by exact_mod_cast hw j)
      (sub_nonneg.mpr (by exact_mod_cast hl j)) hc
  have rowBound (i : Fin d) :
      ((Finset.Icc (∑ j, lo i j) (∑ j, hi i j)).card : ℝ) ≤ 1 + Fintype.card E * c * W := by
    have h : (∑ j, lo i j) ≤ ∑ j, hi i j :=
      Finset.sum_le_sum fun j _ ↦ min_le_max
    have he := Int.card_Icc_of_le _ _ (show (∑ j, lo i j) ≤ (∑ j, hi i j) + 1 by omega)
    have h' : ((Finset.Icc (∑ j, lo i j) (∑ j, hi i j)).card : ℝ) =
        1 + ∑ j, ((hi i j - lo i j : ℤ) : ℝ) := by
      rw [← Int.cast_sum, Finset.sum_sub_distrib]
      exact_mod_cast (show ((Finset.Icc (∑ j, lo i j) (∑ j, hi i j)).card : ℤ) =
        1 + ((∑ j, hi i j) - ∑ j, lo i j) by omega)
    rw [h']
    gcongr
    calc
      _ ≤ ∑ _j : S, c * W := Finset.sum_le_sum fun j _ ↦ diff i j
      _ = Fintype.card S * c * (W : ℝ) := by simp [mul_assoc]
      _ ≤ _ := by
        have hcard := Fintype.card_le_of_injective (Subtype.val : S → E) Subtype.val_injective
        gcongr
  rw [tuples, Pi.card_Icc, Nat.cast_prod]
  calc
    _ ≤ ∏ _i : Fin d, (1 + Fintype.card E * c * W) :=
      Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) (fun i _ ↦ rowBound i)
    _ = _ := by simp

private theorem countingInterfaceValues_aux_mem (S : Set E) {d : ℕ}
    (A : Matrix (Fin d) S ℤ) (ℓ u y : S → ℤ) (hl : ℓ ≤ y) (hu : y ≤ u) :
    A *ᵥ y ∈ tuples S A ℓ u := by
  have h (i j) : min (A i j * ℓ j) (A i j * u j) ≤ A i j * y j ∧
      A i j * y j ≤ max (A i j * ℓ j) (A i j * u j) := by
    rcases le_total 0 (A i j) with ha | ha
    · exact ⟨min_le_of_left_le (mul_le_mul_of_nonneg_left (hl j) ha),
        le_max_of_le_right (mul_le_mul_of_nonneg_left (hu j) ha)⟩
    · exact ⟨min_le_of_right_le (mul_le_mul_of_nonpos_left (hu j) ha),
        le_max_of_le_left (mul_le_mul_of_nonpos_left (hl j) ha)⟩
  exact Finset.mem_Icc.mpr ⟨fun i ↦ Finset.sum_le_sum fun j _ ↦ (h i j).1,
    fun i ↦ Finset.sum_le_sum fun j _ ↦ (h i j).2⟩

theorem countingInterfaceValues_aux_given (L : RationalSpace E) (y₀ : E → ℚ)
    (Q : Matrix (Fin r) E ℤ) (hQ : kernel Q = L)
    (S : Set E) (Q' : Matrix (Fin s) S ℤ) (cEq : ℝ) (hc : 0 ≤ cEq)
    (hentries : ∀ i j, |(Q' i j : ℝ)| ≤ cEq)
    (I : Fin (conn L S) ↪ Fin s) (hI : kernel (Q'.submatrix I id) ⊓ proj L S = sect L S) :
      ∀ (ℓ u : S → ℤ) (W : ℕ), ℓ ≤ u → (∀ i, u i - ℓ i ≤ (W : ℤ)) →
      let bound := (1 + Fintype.card E * cEq * W) ^ conn L S
      let values := Interface.values L y₀ S Q ℓ u
      let A := Q'.submatrix I id
      let tuples := Interface.tuples S A ℓ u
      let solve := Interface.solutions L y₀ S A
      values.Finite ∧ (values.ncard : ℝ) ≤ bound ∧ (tuples.card : ℝ) ≤ bound ∧
      (∀ τ ∈ tuples, (solve τ).Nonempty →
        ∃ x : S → ℚ, solve τ = {y | y - x ∈ sect L S} ∧
          ∃ ξ, solve τ ⊆ Interface.fiber L y₀ S Q ξ) ∧
      ∀ ξ ∈ values, ∃ τ ∈ tuples,
        solve τ = Interface.fiber L y₀ S Q (fun i ↦ (ξ i : ℚ)) := by
  intro ℓ u W hl hw bound vals A ts solve
  let M := Q.submatrix id (Subtype.val : S → E)
  have hM : kernel M ⊓ proj L S = sect L S := by
    rw [show kernel M = sect L S by rw [← hQ]; exact countingInterfaceValues_aux_kernel Q S]
    exact inf_eq_left.mpr (Submodule.map_mono inf_le_left)
  have card : (ts.card : ℝ) ≤ bound :=
    countingInterfaceValues_aux_card S A ℓ u W cEq hc (fun i j ↦ hentries (I i) j) hl hw
  have list (ξ) (hξ : ξ ∈ vals) :
      ∃ τ ∈ ts, solve τ = fiber L y₀ S Q (fun i ↦ (ξ i : ℚ)) := by
    obtain ⟨y, hy, hly, hyu, rfl⟩ := hξ
    let x := fun j ↦ (y j : ℚ)
    refine ⟨A *ᵥ y, countingInterfaceValues_aux_mem S A ℓ u y hly hyu, ?_⟩
    exact (countingInterfaceValues_aux_coset L y₀ S A hI x hy _
      (interfaceTableRule_aux_cast A y)).trans
        (countingInterfaceValues_aux_coset L y₀ S M hM x hy _
          (interfaceTableRule_aux_cast M y)).symm
  choose! f hf he using list
  have inj : Set.InjOn f vals := by
    intro ξ hξ η hη eq
    have h := (he ξ hξ).symm.trans ((congrArg solve eq).trans (he η hη))
    obtain ⟨y, hy, _, _, hξy⟩ := hξ
    have hx : (fun j ↦ (y j : ℚ)) ∈ fiber L y₀ S Q (fun i ↦ (ξ i : ℚ)) := by
      refine ⟨hy, ?_⟩
      rw [interfaceTableRule_aux_cast, hξy]
    have hx' := h ▸ hx
    have heq := hx.2.symm.trans hx'.2
    exact funext fun i ↦ Int.cast_injective (α := ℚ) (congrFun heq i)
  have fin : vals.Finite := Set.Finite.of_finite_image
    (ts.finite_toSet.subset (Set.image_subset_iff.mpr hf)) inj
  have hle := Set.ncard_le_ncard_of_injOn (t := ↑ts) f hf inj ts.finite_toSet
  rw [Set.ncard_coe_finset] at hle
  refine ⟨fin, le_trans (by exact_mod_cast hle) card, card, ?_, fun ξ hξ ↦ ⟨f ξ, hf ξ hξ, he ξ hξ⟩⟩
  rintro τ _ ⟨x, hx, hτ⟩
  have eq : solve τ = {y | y - x ∈ sect L S} :=
    countingInterfaceValues_aux_coset L y₀ S A hI x hx _ hτ
  refine ⟨x, eq, overQ M *ᵥ x, ?_⟩
  exact (eq.trans (countingInterfaceValues_aux_coset L y₀ S M hM x hx _ rfl).symm).subset

/-! ### Programs with separate bounds for work and register widths

The outer loops can be long. A single linear solve or a comparison of two
records, on the other hand, has a small input even in a large table. -/

section

open GroupSFM GroupConstrainedIP.Certificates

variable {Ω Δ : Type*} {N B m n : Ω → ℕ} {s x y z : Ω → Value}

def interfaceTableRule_aux_Fit (N B : Ω → ℕ) (a : Ω → Cost) :=
  (∀ i, (a i).calls = 0) ∧ Time N (fun i ↦ (a i).time) ∧ Time B (fun i ↦ (a i).bits)

def interfaceTableRule_aux_R (N B : Ω → ℕ) (s x : Ω → Value) :=
  ∃ (p : Program) (a : Ω → Cost), (∀ i, p.Exec (s i) (a i) (x i)) ∧ interfaceTableRule_aux_Fit N B a

def interfaceTableRule_aux_S (N B : Ω → ℕ) (x : Ω → Value) :=
  Time N (fun i ↦ (x i).words) ∧ Time B (fun i ↦ (x i).width)

theorem interfaceTableRule_aux_Fit.join {a b : Ω → Cost} (h : interfaceTableRule_aux_Fit N B a) (k : interfaceTableRule_aux_Fit N B b) :
    interfaceTableRule_aux_Fit N B (fun i ↦ (a i).join (b i)) :=
  ⟨fun i ↦ by simp [Cost.join,h.1,k.1], (h.2.1.add k.2.1).add (.const 1), h.2.2.max k.2.2⟩

theorem interfaceTableRule_aux_Fit.pull {a : Ω → Cost} (h : interfaceTableRule_aux_Fit N B a) (f : Δ → Ω) :
    interfaceTableRule_aux_Fit (fun i ↦ N (f i)) (fun i ↦ B (f i)) (fun i ↦ a (f i)) :=
  ⟨fun _ ↦ h.1 _,h.2.1.pull f,h.2.2.pull f⟩

theorem interfaceTableRule_aux_Fit.many {a : Steps n → Cost}
    (h : interfaceTableRule_aux_Fit (fun i ↦ N i.1) (fun i ↦ B i.1) a) (t : Time N n) :
    interfaceTableRule_aux_Fit N B (fun i ↦ .many fun j ↦ a ⟨i,j⟩) :=
  ⟨fun i ↦ by simp [Cost.many,h.1],
    (Small.sum (f:=fun i j ↦ (a ⟨i,j⟩).time) h.2.1 t).add ((t.add (.const 1)).pow 2),
    Small.sup (f:=fun i j ↦ (a ⟨i,j⟩).bits) h.2.2⟩

theorem interfaceTableRule_aux_S.pair (h : interfaceTableRule_aux_S N B x) (k : interfaceTableRule_aux_S N B y) :
    interfaceTableRule_aux_S N B (fun i ↦ .pair (x i) (y i)) := ⟨WordCost.pair h.1 k.1,h.2.max k.2⟩

theorem interfaceTableRule_aux_S.pull (h : interfaceTableRule_aux_S N B x) (f : Δ → Ω) :
    interfaceTableRule_aux_S (fun i ↦ N (f i)) (fun i ↦ B (f i)) (fun i ↦ x (f i)) :=
  ⟨h.1.pull f,h.2.pull f⟩

theorem interfaceTableRule_aux_S.idx (h : Time N n) : interfaceTableRule_aux_S N B (fun i ↦ .idx (n i)) :=
  ⟨h.add (.const 1),.const 0⟩

theorem interfaceTableRule_aux_S.steps (h : Time N n) :
    interfaceTableRule_aux_S (fun i : Steps n ↦ N i.1) (fun i ↦ B i.1) (fun i ↦ .idx i.2.val) :=
  ⟨(h.pull Sigma.fst).mono fun i ↦ i.2.isLt,.const 0⟩

theorem interfaceTableRule_aux_S.fst (h : interfaceTableRule_aux_S N B (fun i ↦ .pair (x i) (y i))) : interfaceTableRule_aux_S N B x :=
  ⟨h.1.mono fun i ↦ by simp only [Value.words];omega,h.2.mono fun i ↦ le_max_left _ _⟩

theorem interfaceTableRule_aux_S.snd (h : interfaceTableRule_aux_S N B (fun i ↦ .pair (x i) (y i))) : interfaceTableRule_aux_S N B y :=
  ⟨h.1.mono fun i ↦ by simp only [Value.words];omega,h.2.mono fun i ↦ le_max_right _ _⟩

theorem interfaceTableRule_aux_Fit.pair {a b : Ω → Cost} (h : interfaceTableRule_aux_Fit N B a) (k : interfaceTableRule_aux_Fit N B b)
    (u : interfaceTableRule_aux_S N B x) (v : interfaceTableRule_aux_S N B y) :
    interfaceTableRule_aux_Fit N B (fun i ↦ (a i).pair (b i) (x i) (y i)) :=
  ⟨(h.join k).1, (h.join k).2.1.add
    (((((Small.const 1).add u.1).add v.1).add (u.pair v).1).pow 2),
    (h.join k).2.2.max (u.pair v).2⟩

theorem interfaceTableRule_aux_Fit.step (u : interfaceTableRule_aux_S N B x) (v : interfaceTableRule_aux_S N B y) :
    interfaceTableRule_aux_Fit N B (fun i ↦ .step (x i) (y i)) :=
  ⟨fun _ ↦ rfl,((u.1.add v.1).add (.const 1)).pow 2,u.2.max v.2⟩

theorem interfaceTableRule_aux_R.size (h : interfaceTableRule_aux_R N B s x) : interfaceTableRule_aux_S N B x := by
  obtain ⟨_,_,e,_,a,b⟩ := h
  exact ⟨a.mono fun i ↦ (ProgramBounds.execSize (e i)).2.2.1,
    b.mono fun i ↦ (ProgramBounds.execSize (e i)).2.2.2⟩

private theorem interfaceTableRule_aux_R.source (h : interfaceTableRule_aux_R N B s x) : interfaceTableRule_aux_S N B s := by
  obtain ⟨_,_,e,_,a,b⟩ := h
  exact ⟨a.mono fun i ↦ (ProgramBounds.execSize (e i)).1,
    b.mono fun i ↦ (ProgramBounds.execSize (e i)).2.1⟩

theorem interfaceTableRule_aux_R.comp (h : interfaceTableRule_aux_R N B s x) (k : interfaceTableRule_aux_R N B x y) : interfaceTableRule_aux_R N B s y := by
  obtain ⟨p,a,e,u⟩ := h
  obtain ⟨q,b,f,v⟩ := k
  exact ⟨p.comp q,_,fun i ↦ .comp (e i) (f i),u.join v⟩

theorem interfaceTableRule_aux_R.pull (h : interfaceTableRule_aux_R N B s x) (f : Δ → Ω) :
    interfaceTableRule_aux_R (fun i ↦ N (f i)) (fun i ↦ B (f i)) (fun i ↦ s (f i)) (fun i ↦ x (f i)) := by
  obtain ⟨p,a,e,u⟩ := h
  exact ⟨p,_,fun i ↦ e _,u.pull f⟩

theorem interfaceTableRule_aux_R.congr (h : interfaceTableRule_aux_R N B s x) (e : ∀ i, x i = y i) : interfaceTableRule_aux_R N B s y :=
  funext e ▸ h

theorem interfaceTableRule_aux_R.pair (h : interfaceTableRule_aux_R N B s x) (k : interfaceTableRule_aux_R N B s y) :
    interfaceTableRule_aux_R N B s (fun i ↦ .pair (x i) (y i)) := by
  have hw := h.size
  have kw := k.size
  obtain ⟨p,a,e,u⟩ := h
  obtain ⟨q,b,f,v⟩ := k
  exact ⟨p.pair q,_,fun i ↦ .pair (e i) (f i),u.pair v hw kw⟩

private theorem interfaceTableRule_aux_prim (p : Prim) (u : interfaceTableRule_aux_S N B x) (v : interfaceTableRule_aux_S N B y)
    (e : ∀ i, p.eval (x i) = some (y i)) : interfaceTableRule_aux_R N B x y :=
  ⟨.code (.rational (.prim p)),_,fun i ↦ .code (.rational (.prim (e i))),interfaceTableRule_aux_Fit.step u v⟩

theorem interfaceTableRule_aux_arg (h : interfaceTableRule_aux_S N B (fun i ↦ .pair (x i) (y i))) :
    interfaceTableRule_aux_R N B (fun i ↦ .pair (x i) (y i)) (fun i ↦ .pair (x i) (y i)) :=
  (interfaceTableRule_aux_prim .fst h h.fst (fun _ ↦ rfl)).pair (interfaceTableRule_aux_prim .snd h h.snd fun _ ↦ rfl)

theorem interfaceTableRule_aux_R.fst (h : interfaceTableRule_aux_R N B s (fun i ↦ .pair (x i) (y i))) : interfaceTableRule_aux_R N B s x :=
  h.comp (interfaceTableRule_aux_prim .fst h.size h.size.fst fun _ ↦ rfl)

theorem interfaceTableRule_aux_R.snd (h : interfaceTableRule_aux_R N B s (fun i ↦ .pair (x i) (y i))) : interfaceTableRule_aux_R N B s y :=
  h.comp (interfaceTableRule_aux_prim .snd h.size h.size.snd fun _ ↦ rfl)

private theorem interfaceTableRule_aux_R.count (h : interfaceTableRule_aux_R N B s (fun i ↦ .idx (n i))) : Time N n :=
  h.size.1.mono fun _ ↦ Nat.le_succ _

theorem interfaceTableRule_aux_R.len {v : ∀ i, Fin (n i) → Value}
    (h : interfaceTableRule_aux_R N B s (fun i ↦ .vec (n i) (v i))) : interfaceTableRule_aux_R N B s (fun i ↦ .idx (n i)) :=
  h.comp (interfaceTableRule_aux_prim .len h.size ⟨h.size.1.mono fun i ↦ by simp [Value.words],.const 0⟩ fun _ ↦ rfl)

theorem interfaceTableRule_aux_R.get {v : ∀ i, Fin (n i) → Value} {j : ∀ i, Fin (n i)}
    (h : interfaceTableRule_aux_R N B s (fun i ↦ .vec (n i) (v i))) (k : interfaceTableRule_aux_R N B s (fun i ↦ .idx (j i).val)) :
    interfaceTableRule_aux_R N B s (fun i ↦ v i (j i)) := by
  refine (h.pair k).comp (interfaceTableRule_aux_prim .get (h.pair k).size ⟨h.size.1.mono ?_,h.size.2.mono ?_⟩
    fun i ↦ by simp [Prim.eval])
  · intro i
    have := Finset.single_le_sum (f:=fun a ↦ (v i a).words) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ (j i))
    simp only [Value.words];omega
  · exact fun i ↦ Finset.le_sup (f:=fun a ↦ (v i a).width) (Finset.mem_univ (j i))

theorem interfaceTableRule_aux_R.vec {v : ∀ i, Fin (n i) → Value}
    (h : interfaceTableRule_aux_R N B s (fun i ↦ .idx (n i)))
    (body : ∀ u : Steps n → Value,
      interfaceTableRule_aux_R (fun i ↦ N i.1) (fun i ↦ B i.1) u (fun i ↦ s i.1) →
      interfaceTableRule_aux_R (fun i ↦ N i.1) (fun i ↦ B i.1) u (fun i ↦ .idx i.2.val) →
      interfaceTableRule_aux_R (fun i ↦ N i.1) (fun i ↦ B i.1) u (fun i ↦ v i.1 i.2)) :
    interfaceTableRule_aux_R N B s (fun i ↦ .vec (n i) (v i)) := by
  have t := h.count
  have arg := interfaceTableRule_aux_arg ((h.source.pull (@Sigma.fst Ω (fun i ↦ Fin (n i)))).pair (interfaceTableRule_aux_S.steps t))
  obtain ⟨p,a,e,l⟩ := h
  obtain ⟨q,b,f,w⟩ := body _ arg.fst arg.snd
  exact ⟨.tab p q,_,fun i ↦ .tab (e i) (fun j ↦ f ⟨i,j⟩),l.join (w.many t)⟩

theorem interfaceTableRule_aux_R.loop {v : Ω → ℕ → Value} (h : interfaceTableRule_aux_R N B s (fun i ↦ .idx (n i)))
    (init : interfaceTableRule_aux_R N B s (fun i ↦ v i 0))
    (store : interfaceTableRule_aux_S (fun i : Steps n ↦ N i.1) (fun i ↦ B i.1) (fun i ↦ v i.1 i.2.val))
    (body : ∀ u : Steps n → Value,
      interfaceTableRule_aux_R (fun i ↦ N i.1) (fun i ↦ B i.1) u (fun i ↦ s i.1) →
      interfaceTableRule_aux_R (fun i ↦ N i.1) (fun i ↦ B i.1) u (fun i ↦ .idx i.2.val) →
      interfaceTableRule_aux_R (fun i ↦ N i.1) (fun i ↦ B i.1) u (fun i ↦ v i.1 i.2.val) →
      interfaceTableRule_aux_R (fun i ↦ N i.1) (fun i ↦ B i.1) u (fun i ↦ v i.1 (i.2.val+1))) :
    interfaceTableRule_aux_R N B s (fun i ↦ v i (n i)) := by
  have t := h.count
  have arg := interfaceTableRule_aux_arg ((h.source.pull (@Sigma.fst Ω (fun i ↦ Fin (n i)))).pair
    ((interfaceTableRule_aux_S.steps t).pair store))
  obtain ⟨p,a,e,l⟩ := h
  obtain ⟨q,b,f,w⟩ := init
  obtain ⟨r,c,g,d⟩ := body _ arg.fst arg.snd.fst arg.snd.snd
  exact ⟨.loop p q r,_,fun i ↦ .loop (y:=v i) (e i) (f i) (fun j ↦ g ⟨i,j⟩),
    l.join (w.join (d.many t))⟩

theorem interfaceTableRule_aux_R.lift (h : interfaceTableRule_aux_R N B s x) {π : Δ → Ω} {u : Δ → Value}
    (k : interfaceTableRule_aux_R (fun i ↦ N (π i)) (fun i ↦ B (π i)) u (fun i ↦ s (π i))) :
    interfaceTableRule_aux_R (fun i ↦ N (π i)) (fun i ↦ B (π i)) u (fun i ↦ x (π i)) := k.comp (h.pull π)

theorem interfaceTableRule_aux_sim {D : Ω → ℕ} (u : Time N D) (v : Time B D) (w : interfaceTableRule_aux_S N B x)
    (words : Time D (fun i ↦ (x i).words))
    (prog : SP (make D x words) y) : interfaceTableRule_aux_R N B (fun i ↦ start (x i)) y := by
  obtain ⟨q,t,run,time,e,hb⟩ := Seed.Integral.simulated (prog.integer (fun _ ↦ rfl))
  obtain ⟨d,hd⟩ := time.bound
  exact ⟨.code q,t,fun i ↦ .code (run i),fun i ↦ (Seed.Integral.noCalls (run i)).1,
    ((u.add (.const 2)).pow d).mono hd,
    (((v.add w.2).add (.const 2)).pow e).mono fun i ↦ hb i _ le_rfl⟩

theorem interfaceTableRule_aux_R.small (unit : interfaceTableRule_aux_R N B s (fun _ ↦ Seed.seed true)) (h : interfaceTableRule_aux_R N B s x)
    (w : Time B (fun i ↦ (x i).words))
    (prog : ∀ E : Env Ω, SP E x → SP E y) : interfaceTableRule_aux_R N B s y :=
  (unit.pair h).comp (interfaceTableRule_aux_sim h.size.1 w h.size Small.base (prog _ (Run.arg _)))

theorem interfaceTableRule_aux_R.add (h : interfaceTableRule_aux_R N B s (fun i ↦ .idx (m i))) (k : interfaceTableRule_aux_R N B s (fun i ↦ .idx (n i))) :
    interfaceTableRule_aux_R N B s (fun i ↦ .idx (m i + n i)) :=
  (h.pair k).comp (interfaceTableRule_aux_prim .add (h.pair k).size (.idx (h.count.add k.count)) fun _ ↦ rfl)

theorem interfaceTableRule_aux_R.sub (h : interfaceTableRule_aux_R N B s (fun i ↦ .idx (m i))) (k : interfaceTableRule_aux_R N B s (fun i ↦ .idx (n i))) :
    interfaceTableRule_aux_R N B s (fun i ↦ .idx (m i - n i)) :=
  (h.pair k).comp (interfaceTableRule_aux_prim .sub (h.pair k).size (.idx (h.count.mono fun _ ↦ Nat.sub_le ..)) fun _ ↦ rfl)

private theorem interfaceTableRule_aux_R.mul (h : interfaceTableRule_aux_R N B s (fun i ↦ .idx (m i))) (k : interfaceTableRule_aux_R N B s (fun i ↦ .idx (n i))) :
    interfaceTableRule_aux_R N B s (fun i ↦ .idx (m i * n i)) :=
  (h.pair k).comp (interfaceTableRule_aux_prim .mul (h.pair k).size (.idx (h.count.mul k.count)) fun _ ↦ rfl)

theorem interfaceTableRule_aux_R.test (h : interfaceTableRule_aux_R N B s x) (p : Prim) {P : Ω → Prop} [DecidablePred P]
    (e : ∀ i, p.eval (x i) = some (.bit (decide (P i)))) :
    interfaceTableRule_aux_R N B s (fun i ↦ .bit (decide (P i))) :=
  h.comp (interfaceTableRule_aux_prim p h.size ⟨.const 1,.const 0⟩ e)

theorem interfaceTableRule_aux_R.lt (h : interfaceTableRule_aux_R N B s (fun i ↦ .idx (m i))) (k : interfaceTableRule_aux_R N B s (fun i ↦ .idx (n i))) :
    interfaceTableRule_aux_R N B s (fun i ↦ .bit (decide (m i < n i))) := (h.pair k).test .lt fun _ ↦ rfl

private theorem interfaceTableRule_aux_on {P : Ω → Prop} {a : Subtype P → ℕ} (h : Time (fun i ↦ N i.val) a)
    [DecidablePred P] :
    Time N (fun i ↦ if e : P i then a ⟨i,e⟩ else 0) := by
  obtain ⟨d,hd⟩ := h
  refine ⟨d,fun i b _ ↦ ?_⟩
  dsimp only
  split
  · next e => exact hd ⟨i,e⟩ b trivial
  · exact Nat.zero_le _

theorem interfaceTableRule_aux_R.branch {P : Ω → Prop} [DecidablePred P]
    (h : interfaceTableRule_aux_R N B s (fun i ↦ .bit (decide (P i))))
    (yes : interfaceTableRule_aux_R (fun i : Subtype P ↦ N i.val) (fun i ↦ B i.val) (fun i ↦ s i.val) (fun i ↦ x i.val))
    (no : interfaceTableRule_aux_R (fun i : {i // ¬P i} ↦ N i.val) (fun i ↦ B i.val) (fun i ↦ s i.val) (fun i ↦ x i.val)) :
    interfaceTableRule_aux_R N B s x := by
  obtain ⟨p,a,ep,ap⟩ := h
  obtain ⟨q,b,eq,bq⟩ := yes
  obtain ⟨r,c,er,cr⟩ := no
  let f := fun i ↦ if e : P i then b ⟨i,e⟩ else c ⟨i,e⟩
  have fit : interfaceTableRule_aux_Fit N B f := by
    refine ⟨fun i ↦ ?_,((interfaceTableRule_aux_on (P:=P) bq.2.1).add (interfaceTableRule_aux_on (P:=fun i ↦ ¬P i) cr.2.1)).mono ?_,
      ((interfaceTableRule_aux_on (P:=P) bq.2.2).add (interfaceTableRule_aux_on (P:=fun i ↦ ¬P i) cr.2.2)).mono ?_⟩
    · unfold f;split
      · exact bq.1 _
      · exact cr.1 _
    all_goals intro i; by_cases e : P i <;> simp [f,e]
  refine ⟨.branch p q r,_,fun i ↦ ?_,ap.join fit⟩
  by_cases e : P i
  · simpa only [f,dite_eq_left e] using (Program.Exec.branchT (r:=r)
      (show p.Exec (s i) (a i) (.bit true) by simpa [e] using ep i) (eq ⟨i,e⟩))
  · simpa only [f,dite_eq_right e] using (Program.Exec.branchF (q:=q)
      (show p.Exec (s i) (a i) (.bit false) by simpa [e] using ep i) (er ⟨i,e⟩))

theorem interfaceTableRule_aux_R.ite {P : Ω → Prop} [DecidablePred P]
    (h : interfaceTableRule_aux_R N B s (fun i ↦ .bit (decide (P i)))) (l : interfaceTableRule_aux_R N B s x) (k : interfaceTableRule_aux_R N B s y) :
    interfaceTableRule_aux_R N B s (fun i ↦ if P i then x i else y i) := by
  refine h.branch ((l.pull Subtype.val).congr ?_) ((k.pull Subtype.val).congr ?_)
  · exact fun i ↦ (ite_eq_left i.property).symm
  · exact fun i ↦ (ite_eq_right i.property).symm

private theorem interfaceTableRule_aux_R.div (one : interfaceTableRule_aux_R N B s (fun _ ↦ .idx 1)) (h : interfaceTableRule_aux_R N B s (fun i ↦ .idx (m i)))
    (k : interfaceTableRule_aux_R N B s (fun i ↦ .idx (n i))) (pos : ∀ i, 0 < n i) :
    interfaceTableRule_aux_R N B s (fun i ↦ .idx (m i / n i)) := by
  have aux : interfaceTableRule_aux_R N B s (fun i ↦ .idx (min (m i) (m i / n i))) := by
    refine h.loop (v:=fun i j ↦ .idx (min j (m i / n i)))
      ((one.sub one).congr fun i ↦ by simp)
      (.idx ((h.count.pull Sigma.fst).mono fun i : Steps m ↦
        (min_le_left _ _).trans i.2.isLt.le)) ?_
    intro u f j a
    have l := j.add (one.lift (π:=Sigma.fst) f)
    have cmp := (h.lift (π:=Sigma.fst) f).lt (l.mul (k.lift (π:=Sigma.fst) f))
    refine (cmp.ite a l).congr fun i ↦ ?_
    split
    · next e =>
      have : m i.1 / n i.1 < i.2.val+1 := (Nat.div_lt_iff_lt_mul (pos _)).mpr e
      exact congrArg Value.idx (by omega)
    · next e =>
      have : i.2.val+1 ≤ m i.1 / n i.1 := (Nat.le_div_iff_mul_le (pos _)).mpr (not_lt.mp e)
      exact congrArg Value.idx (by omega)
  exact aux.congr fun i ↦ by rw [min_eq_right (Nat.div_le_self _ _)]

private theorem interfaceTableRule_aux_R.mod (one : interfaceTableRule_aux_R N B s (fun _ ↦ .idx 1)) (h : interfaceTableRule_aux_R N B s (fun i ↦ .idx (m i)))
    (k : interfaceTableRule_aux_R N B s (fun i ↦ .idx (n i))) (pos : ∀ i, 0 < n i) :
    interfaceTableRule_aux_R N B s (fun i ↦ .idx (m i % n i)) :=
  (h.sub (k.mul (one.div h k pos))).congr fun i ↦ by rw [← Nat.mod_eq_sub_mul_div]

/-! ### Enumerating a product by successive integer digits -/

def interfaceTableRule_aux_prefix {k : ℕ} (a : Fin k → ℕ) (i : ℕ) :=
  ∏ j ∈ Finset.univ.filter (fun j : Fin k ↦ j.val < i), a j

private theorem interfaceTableRule_aux_next {k : ℕ} (a : Fin k → ℕ) (i : Fin k) :
    interfaceTableRule_aux_prefix a (i.val+1) = interfaceTableRule_aux_prefix a i.val * a i := by
  have e : Finset.univ.filter (fun l : Fin k ↦ l.val < i.val+1) =
      insert i (Finset.univ.filter fun l ↦ l.val < i.val) := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,Fin.ext_iff]
    omega
  rw [interfaceTableRule_aux_prefix,e,Finset.prod_insert (by simp),mul_comm];rfl

theorem interfaceTableRule_aux_full {k : ℕ} (a : Fin k → ℕ) : interfaceTableRule_aux_prefix a k = ∏ j, a j := by
  simp [interfaceTableRule_aux_prefix]

private theorem interfaceTableRule_aux_pos {k : ℕ} {a : Fin k → ℕ} (x : Fin (∏ j, a j)) (i : Fin k) : 0 < a i := by
  by_contra! h
  have e := Finset.prod_eq_zero (f:=a) (Finset.mem_univ i) (Nat.eq_zero_of_le_zero h)
  have := x.isLt
  omega

def interfaceTableRule_aux_digit {k : ℕ} (a : Fin k → ℕ) (x : Fin (∏ j, a j)) (j : Fin k) : Fin (a j) :=
  ⟨(x.val / interfaceTableRule_aux_prefix a j.val) % a j, Nat.mod_lt _ (interfaceTableRule_aux_pos x j)⟩

def interfaceTableRule_aux_digits {k : ℕ} (a : Fin k → ℕ) : Fin (∏ j, a j) ≃ (∀ j, Fin (a j)) := by
  refine Equiv.ofBijective (interfaceTableRule_aux_digit a) ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨?_,by simp [Fintype.card_pi]⟩)
  intro x y eq
  have h (j : ℕ) (le : j ≤ k) : x.val % interfaceTableRule_aux_prefix a j = y.val % interfaceTableRule_aux_prefix a j := by
    induction j with
    | zero => simp [interfaceTableRule_aux_prefix,Nat.mod_one]
    | succ j ih =>
      let i : Fin k := ⟨j,le⟩
      rw [interfaceTableRule_aux_next a i,Nat.mod_mul,Nat.mod_mul,ih (by omega)]
      exact congrArg (fun z ↦ y.val % interfaceTableRule_aux_prefix a j + interfaceTableRule_aux_prefix a j * z)
        (congrArg Fin.val (congrFun eq i))
  have e := h k le_rfl
  rw [interfaceTableRule_aux_full,Nat.mod_eq_of_lt x.isLt,Nat.mod_eq_of_lt y.isLt] at e
  exact Fin.ext e

theorem interfaceTableRule_aux_R.product {a : ∀ i, Fin (n i) → ℕ} (u : interfaceTableRule_aux_R N B s (fun _ ↦ .idx 1))
    (w : interfaceTableRule_aux_R N B s (fun i ↦ .vec (n i) fun j ↦ .idx (a i j)))
    (h : interfaceTableRule_aux_R N B s (fun i ↦ .idx (m i))) (le : ∀ i, m i ≤ n i)
    {d : Ω → ℕ} (td : Time N d) (bd : ∀ i j, interfaceTableRule_aux_prefix (a i) j ≤ d i) :
    interfaceTableRule_aux_R N B s (fun i ↦ .idx (interfaceTableRule_aux_prefix (a i) (m i))) := by
  refine h.loop (v:=fun i j ↦ .idx (interfaceTableRule_aux_prefix (a i) j))
    (u.congr fun i ↦ by simp [interfaceTableRule_aux_prefix]) (.idx ((td.pull Sigma.fst).mono fun i : Steps m ↦ bd _ _)) ?_
  intro x f j prev
  let J := fun i : Steps m ↦ i.2.castLE (le i.1)
  exact (prev.mul ((w.lift (π:=Sigma.fst) f).get (j:=J) j)).congr fun i ↦
    congrArg Value.idx (interfaceTableRule_aux_next (a i.1) (J i)).symm

theorem interfaceTableRule_aux_prefixLe {k : ℕ} (a : Fin k → ℕ) (pos : ∀ i, 0 < a i) (j : ℕ) :
    interfaceTableRule_aux_prefix a j ≤ ∏ i, a i :=
  Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.filter_subset ..) (fun _ _ ↦ Nat.zero_le _) fun i _ _ ↦ pos i

theorem interfaceTableRule_aux_R.digit {a : ∀ i, Fin (n i) → ℕ} {v : ∀ i, Fin (∏ j, a i j)}
    {j : ∀ i, Fin (n i)} (u : interfaceTableRule_aux_R N B s (fun _ ↦ .idx 1))
    (w : interfaceTableRule_aux_R N B s (fun i ↦ .vec (n i) fun l ↦ .idx (a i l)))
    (h : interfaceTableRule_aux_R N B s (fun i ↦ .idx (v i).val)) (k : interfaceTableRule_aux_R N B s (fun i ↦ .idx (j i).val))
    (time : Time N (fun i ↦ ∏ l, a i l)) :
    interfaceTableRule_aux_R N B s (fun i ↦ .idx (interfaceTableRule_aux_digit (a i) (v i) (j i)).val) := by
  have pre := u.product w k (fun i ↦ (j i).isLt.le) time (fun i ↦ interfaceTableRule_aux_prefixLe _ (interfaceTableRule_aux_pos (v i)))
  have pos (i) : 0 < interfaceTableRule_aux_prefix (a i) (j i).val :=
    Finset.prod_pos fun l _ ↦ interfaceTableRule_aux_pos (v i) l
  exact u.mod (u.div h pre pos) (w.get (j:=j) k) (fun i ↦ interfaceTableRule_aux_pos (v i) _)

end
end GroupOptimization.DeltaModularIP
end
