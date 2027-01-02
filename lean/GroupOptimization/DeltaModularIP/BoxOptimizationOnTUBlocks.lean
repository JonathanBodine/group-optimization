import GroupOptimization.DeltaModularIP.StableSetsAndBoxOptimization.BoxOptimization.LeastModulusForAffinePricing
import GroupOptimization.DeltaModularIP.StableSetsAndBoxOptimization.BoxOptimization.LeastModulusPricingForBoxProblemHelpers
import GroupOptimization.DeltaModularIP.StableSetsAndBoxOptimization.BoxOptimization.SplittingInTheoremC

/-!
# Theorem C. Box optimization on TU blocks coupled through a signed graph
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Module
open GroupSFM.Machine

section

/-- The two endpoint representations have disjoint elimination operations.
Relate them at any depth in a pair or vector. -/
private inductive boxOptimizationOnTUBlocks_aux_Rel : Value → Value → Prop
  | bit (b) : boxOptimizationOnTUBlocks_aux_Rel (.bit b) (.bit b)
  | idx (i) : boxOptimizationOnTUBlocks_aux_Rel (.idx i) (.idx i)
  | rat (q) : boxOptimizationOnTUBlocks_aux_Rel (.rat q) (.rat q)
  | pair {x x' y y'} : boxOptimizationOnTUBlocks_aux_Rel x x' →
      boxOptimizationOnTUBlocks_aux_Rel y y' →
      boxOptimizationOnTUBlocks_aux_Rel (.pair x y) (.pair x' y')
  | vec {n} {f g : Fin n → Value} : (∀ i, boxOptimizationOnTUBlocks_aux_Rel (f i) (g i)) →
      boxOptimizationOnTUBlocks_aux_Rel (.vec n f) (.vec n g)
  | endpoint : boxOptimizationOnTUBlocks_aux_Rel (.bit false) (.pair (.bit true) (.rat 1))

local infix:50 " ≈ₑ " => boxOptimizationOnTUBlocks_aux_Rel

end

section

open Matrix StableBox Shared

variable {n m k D g h q : ℕ}

private theorem boxOptimizationOnTUBlocks_aux_integerKernel
    (T : Matrix (Fin m) (Fin n) ℤ) : kerZ T = lattice (kernel T) := by
  ext x
  change T *ᵥ x = 0 ↔ overQ T *ᵥ (fun i ↦ (x i : ℚ)) = 0
  constructor
  · intro hx
    ext i
    exact ((Int.castRingHom ℚ).map_mulVec T x i).symm.trans (by simp [hx])
  · intro hx
    ext i
    apply Int.cast_injective (α := ℚ)
    rw [Pi.zero_apply, Int.cast_zero]
    exact ((Int.castRingHom ℚ).map_mulVec T x i).trans (congrFun hx i)

/-- The equations for the two spaces can be chosen simultaneously. For
positive codimension Claim 18.A gives a splitting bound uniform over these
choices. Increasing it by one ensures a positive interpolation modulus. -/
private theorem boxOptimizationOnTUBlocks_aux_splitting (D h q : ℕ) (hD : 1 ≤ D) :
    ∃ B : ℕ, 1 ≤ B ∧ ∀ {n : ℕ} (S : TUBlocks n) (useKernel : Bool)
      (Z : RationalSpace (Fin n)), S.System → S.Independent → S.linkGraph.PackingAtMost q →
      let R := S.space useKernel
      Z ≤ R → finrank ℚ R - finrank ℚ Z ≤ h → μ R ≤ D → μ Z ≤ D →
      let k := finrank ℚ (dual Z) - finrank ℚ (dual R)
      ∀ {m : ℕ} (X : Matrix (Fin n) (Fin m) ℤ) (Y : Matrix (Fin n) (Fin k) ℤ),
        LatticeBasis X (dual R) → SmallExtension (dual R) (dual Z) Y →
        k ≤ h ∧ EntriesAtMost Yᵀ (D - 1 + h * D) ∧ kernel Xᵀ = R ∧
        kernel (Xᵀ.fromRows Yᵀ) = Z ∧ SplittingBound (kerZ Xᵀ) Yᵀ B := by
  obtain ⟨B, claim⟩ := splittingInTheoremC D h q hD
  refine ⟨B + 1, Nat.succ_pos _, ?_⟩
  intro n S useKernel Z hS hi hp R hz hc hR hZ k m X Y hT hY
  have hk : k = finrank ℚ R - finrank ℚ Z := by
    have := Binary.finrank_add_finrank_dual Z
    have := Binary.finrank_add_finrank_dual R
    unfold k
    rw [dual_eq, dual_eq]
    omega
  have hkh : k ≤ h := hk.trans_le hc
  have hTF : LatticeBasis (Xᵀ.fromRows Yᵀ)ᵀ (dual Z) := by
    rw [transpose_fromRows, transpose_transpose, transpose_transpose]
    exact hY.2.1 X hT
  have low : μ (dual R) ≤ D := (latticeBasesAndDuality R).2.2.1.trans_le hR
  have high : μ (dual Z) ≤ D := (latticeBasesAndDuality Z).2.2.1.trans_le hZ
  have short : EntriesAtMost Yᵀ (D - 1 + h * D) := fun i j ↦
    (hY.1 j i).trans (Nat.add_le_add (Nat.sub_le_sub_right low 1) (Nat.mul_le_mul hkh high))
  have eqT := (StableBox.splittingInTheoremC_aux_data.splittingInTheoremC_aux_minors Xᵀ R hT hR).1
  have eqTF := (StableBox.splittingInTheoremC_aux_data.splittingInTheoremC_aux_minors _ Z hTF hZ).1
  refine ⟨hkh, short, eqT, eqTF, ?_⟩
  rw [boxOptimizationOnTUBlocks_aux_integerKernel, eqT]
  refine ⟨Nat.succ_pos _, ?_⟩
  intro z hzr ζ prim a ha hf
  have hk₁ : 1 ≤ k := by
    by_contra! hn
    exact prim.1 (funext fun i ↦ by have := i.isLt; omega)
  have bound := claim S useKernel Z Xᵀ Yᵀ hS hi hp hz hc hZ hk₁ hT hTF
  obtain ⟨r, y, part, levels⟩ := bound.2 z hzr ζ prim a ha hf
  refine ⟨r, y, part, fun i ↦ ?_⟩
  obtain ⟨j, hj, eq⟩ := levels i
  exact ⟨j, Finset.Icc_subset_Icc le_rfl (Nat.le_succ _) hj, eq⟩

/-- Membership in the translate of an integral kernel, for an integral
right hand side. -/
private theorem boxOptimizationOnTUBlocks_aux_translate {I : Type}
    (A : Matrix I (Fin n) ℤ) (v : Fin n → ℚ) (b : I → ℤ)
    (hb : overQ A *ᵥ v = fun i ↦ (b i : ℚ)) (x : Fin n → ℤ) :
    (fun i ↦ (x i : ℚ) - v i) ∈ kernel A ↔ A *ᵥ x = b := by
  change overQ A *ᵥ ((fun i ↦ (x i : ℚ)) - v) = 0 ↔ _
  rw [mulVec_sub, sub_eq_zero, hb]
  have cast : overQ A *ᵥ (fun i ↦ (x i : ℚ)) = fun i ↦ ((A *ᵥ x) i : ℚ) :=
    funext fun i ↦ ((Int.castRingHom ℚ).map_mulVec A x i).symm
  rw [cast]
  simp [funext_iff]

/-- The exact slice restores the equations of the smaller space. -/
private theorem boxOptimizationOnTUBlocks_aux_exact (T : Matrix (Fin m) (Fin n) ℤ)
    (F : Matrix (Fin k) (Fin n) ℤ) (B : Box n) (l u : Fin n → ℤ)
    (b : Fin m → ℤ) (t : Fin k → ℤ)
    (hb : overQ T *ᵥ B.y₀.val = fun i ↦ (b i : ℚ))
    (ht : overQ F *ᵥ B.y₀.val = fun i ↦ (t i : ℚ)) :
    let X := labelledBox T b (IP.labelHom B.labels.γ) B.labels.r l u
    let B' := { B with lower := some ∘ l, upper := some ∘ u }
    ∀ x, B'.Feasible (kernel (T.fromRows F)) x ↔ x ∈ exactSlice X F t := by
  have both : overQ (T.fromRows F) *ᵥ B.y₀.val = fun i ↦ ((Sum.elim b t i : ℤ) : ℚ) := by
    funext i
    cases i with
    | inl i => exact congrFun hb i
    | inr i => exact congrFun ht i
  intro X B' x
  have split : (T.fromRows F) *ᵥ x = Sum.elim b t ↔ T *ᵥ x = b ∧ F *ᵥ x = t := by
    rw [fromRows_mulVec]
    constructor
    · exact fun eq ↦ ⟨funext fun i ↦ congrFun eq (.inl i), funext fun i ↦ congrFun eq (.inr i)⟩
    · rintro ⟨e₁, e₂⟩
      rw [e₁, e₂]
  change ((fun i ↦ (x i : ℚ) - B.y₀.val i) ∈ kernel (T.fromRows F) ∧
      IP.Within (some ∘ l) (some ∘ u) x ∧ IP.labelHom B.labels.γ x = B.labels.r) ↔
    (l ≤ x ∧ x ≤ u ∧ T *ᵥ x = b ∧ IP.labelHom B.labels.γ x = B.labels.r) ∧ F *ᵥ x = t
  rw [boxOptimizationOnTUBlocks_aux_translate _ _ _ both, split, StableBox.leastModulusPricingForBoxProblem_aux_data.leastModulusPricingForBoxProblem_aux_relaxation.within]
  tauto

/-- Pack the original target and all residues into one finite abelian group. -/
private def boxOptimizationOnTUBlocks_aux_query (B : Box n) (l u c : Fin n → ℤ)
    (F : Matrix (Fin k) (Fin n) ℤ) (t : Fin k → ℤ) (j : ℕ) [NeZero j] : Box n :=
  { B with
    lower := some ∘ l
    upper := some ∘ u
    profit := c
    labels := Gain.FactorTable.adjoin B.labels
      (Gain.FactorTable.basis k j (Nat.pos_of_ne_zero (NeZero.ne j))) F t }

/-- The whole-space optimization query for the j-th congruence has exactly
the prescribed feasible set. -/
private theorem boxOptimizationOnTUBlocks_aux_atModulus (T : Matrix (Fin m) (Fin n) ℤ)
    (F : Matrix (Fin k) (Fin n) ℤ) (B : Box n) (l u c : Fin n → ℤ)
    (b : Fin m → ℤ) (t : Fin k → ℤ)
    (hb : overQ T *ᵥ B.y₀.val = fun i ↦ (b i : ℚ)) (j : ℕ) [NeZero j] (x : Fin n → ℤ) :
    (boxOptimizationOnTUBlocks_aux_query B l u c F t j).Feasible (kernel T) x ↔
      x ∈ atModulus (labelledBox T b (IP.labelHom B.labels.γ) B.labels.r l u) F t j := by
  let H := (boxOptimizationOnTUBlocks_aux_query B l u c F t j).labels
  let pos := Nat.pos_of_ne_zero (NeZero.ne j)
  have labels : H.γ = Gain.augmentedLabel j F B.labels.γ := by
    funext i
    change (B.labels.γ i, IP.evaluate (Gain.FactorTable.basis k j pos).γ (F.col i)) = _
    rw [Gain.FactorTable.evaluate]
    rfl
  have target : H.r = Gain.augmentedTarget j t B.labels.r := by
    change (B.labels.r, IP.evaluate (Gain.FactorTable.basis k j pos).γ t) = _
    rw [Gain.FactorTable.evaluate]
    rfl
  change ((fun i ↦ (x i : ℚ) - B.y₀.val i) ∈ kernel T ∧
      IP.Within (some ∘ l) (some ∘ u) x ∧
        Gain.label H.γ x = H.r) ↔
    (l ≤ x ∧ x ≤ u ∧ T *ᵥ x = b ∧ Gain.label B.labels.γ x = B.labels.r) ∧
      ∃ z : Fin k → ℤ, F *ᵥ x = t + j • z
  rw [boxOptimizationOnTUBlocks_aux_translate _ _ _ hb, StableBox.leastModulusPricingForBoxProblem_aux_data.leastModulusPricingForBoxProblem_aux_relaxation.within,
    labels, target]
  erw [Gain.augmentedLabel_iff]
  simp only [natCast_zsmul]
  tauto

end
open ProgramBounds (Fast Solves)

namespace boxOptimizationOnTUBlocks_aux_Reduction

open GroupConstrainedIP.Certificates StableBox
open scoped Classical

variable {Ω Δ : Type 1} {E : Env Ω} {x y z : Ω → Value}

/-! ### Substituting an optimization program for a request -/

private def Fits (E : Env Ω) (a : Ω → Cost) :=
  Time E.N (fun i ↦ (a i).time) ∧ Small E.N E.pre (fun i ↦ (a i).bits)

private theorem Fits.mono {a b : Ω → Cost} (ha : Fits E a)
    (h : ∀ i, (b i).time ≤ (a i).time ∧ (b i).bits ≤ (a i).bits) : Fits E b :=
  ⟨ha.1.mono fun i ↦ (h i).1, ha.2.mono fun i ↦ (h i).2⟩

private theorem Fits.left {a b : Ω → Cost} (h : Fits E fun i ↦ (a i).join (b i)) : Fits E a :=
  h.mono fun i ↦ by simp only [Cost.join]; omega

private theorem Fits.right {a b : Ω → Cost} (h : Fits E fun i ↦ (a i).join (b i)) : Fits E b :=
  h.mono fun i ↦ by simp only [Cost.join]; omega

private theorem Fits.on {a : Ω → Cost} (h : Fits E a) (C : Ω → Prop) :
    Fits (E.on C) (fun i ↦ a i.val) := ⟨h.1.pull Subtype.val,h.2.pull Subtype.val⟩

private theorem Fits.join {a b : Ω → Cost} (h : Fits E a) (k : Fits E b) :
    Fits E fun i ↦ (a i).join (b i) := ⟨(h.1.add k.1).add (.const 1), h.2.max k.2⟩

private abbrev Relation := Value → Cost → Value → Prop

private def Sized (x : Value) (a : Cost) (y : Value) :=
  x.words ≤ a.time ∧ x.width ≤ a.bits ∧ y.words ≤ a.time ∧ y.width ≤ a.bits

/-- A choice of legal executions which works uniformly after restriction to
any family of bounded inputs. The extra data are passed to every request. -/
private structure Compiles (s : Ω → Value) (R : Ω → RunSpec) where
  trace : Ω → Relation
  choose : ∀ i x P, R i x P → ∃ a y, trace i x a y ∧ P a y
  sized : ∀ {i x a y}, trace i x a y → Sized x a y
  run : ∀ {Δ : Type 1} {E : Env Δ} (f : Δ → Ω) {x a y},
    (∀ i, trace (f i) (x i) (a i) (y i)) → Fits E a →
      Fast E (fun i ↦ s (f i)) → Fast E x → Fast E y

namespace Compiles

variable {s : Ω → Value} {p q r : Ω → RunSpec}

private def atomic (s : Ω → Value) (c : ICode) :
    Compiles s (fun _ x P ↦ ∃ a y, IExec c x a y ∧ P a y) where
  trace _ := IExec c
  choose _ _ _ h := h
  sized h := (Seed.Euclidean.integer_sized h).2
  run := by
    intro Δ E f x t z h fit hs hx
    exact hx.comp (fun i ↦ .code (h i))
      (fun i ↦ (Seed.Integral.noCalls (h i)).1) fit.1 fit.2

private def pair (a : Compiles s p) (b : Compiles s q) :
    Compiles s (fun i ↦ RunSpec.pair (p i) (q i)) where
  trace i x t z := ∃ u v y w, a.trace i x u y ∧ b.trace i x v w ∧ t = .pair u v y w ∧ z = .pair y w
  choose i x P h := by
    obtain ⟨u,y,hu,h⟩ := a.choose i x _ h
    obtain ⟨v,w,hv,h⟩ := b.choose i x _ h
    exact ⟨_,_,⟨u,v,y,w,hu,hv,rfl,rfl⟩,h⟩
  sized := by
    rintro _ _ _ _ ⟨u,v,y,w,hu,hv,rfl,rfl⟩
    have := a.sized hu
    have := b.sized hv
    simp only [Sized, Cost.pair, Cost.join, Value.words, Value.width] at *
    omega
  run := by
    intro Δ E f x t z he fit hs hx
    choose u v y w hu hv ht hz using he
    rw [funext ht] at fit
    have join : Fits E (fun i ↦ (u i).join (v i)) := fit.mono fun i ↦
      ⟨Nat.le_add_right .., le_max_left ..⟩
    exact ((a.run f hu join.left hs hx).pair (b.run f hv join.right hs hx)).congr
      fun i ↦ (hz i).symm

private def comp (a : Compiles s p) (b : Compiles s q) :
    Compiles s (fun i ↦ RunSpec.comp (p i) (q i)) where
  trace i x t z := ∃ u v y, a.trace i x u y ∧ b.trace i y v z ∧ t = .join u v
  choose i x P h := by
    obtain ⟨u,y,hu,h⟩ := a.choose i x _ h
    obtain ⟨v,w,hv,h⟩ := b.choose i y _ h
    exact ⟨_,_,⟨u,v,y,hu,hv,rfl⟩,h⟩
  sized := by
    rintro _ _ _ _ ⟨u,v,y,hu,hv,rfl⟩
    have := a.sized hu
    have := b.sized hv
    simp only [Sized, Cost.join] at *
    omega
  run := by
    intro Δ E f x t z he fit hs hx
    choose u v y hu hv ht using he
    rw [funext ht] at fit
    exact b.run f hv fit.right hs (a.run f hu fit.left hs hx)

private def branch (a : Compiles s p) (b : Compiles s q) (c : Compiles s r) :
    Compiles s (fun i ↦ RunSpec.branch (p i) (q i) (r i)) where
  trace i x t z := ∃ u v flag, a.trace i x u (.bit flag) ∧
    (if flag then b.trace i x v z else c.trace i x v z) ∧ t = .join u v
  choose i x P h := by
    obtain ⟨u,y,hu,h⟩ := a.choose i x _ h
    cases y <;> try contradiction
    rename_i flag
    cases flag
    · obtain ⟨v,w,hv,h⟩ := c.choose i x _ h
      exact ⟨_,_,⟨u,v,false,hu,hv,rfl⟩,h⟩
    · obtain ⟨v,w,hv,h⟩ := b.choose i x _ h
      exact ⟨_,_,⟨u,v,true,hu,hv,rfl⟩,h⟩
  sized := by
    rintro _ _ _ _ ⟨u,v,flag,hu,hv,rfl⟩
    split at hv
    · have := b.sized hv
      simp only [Sized, Cost.join] at *
      omega
    · have := c.sized hv
      simp only [Sized, Cost.join] at *
      omega
  run := by
    intro Δ E f x t z he fit hs hx
    choose u v flag hu hv ht using he
    rw [funext ht] at fit
    let P := fun i ↦ flag i = true
    have test : Fast E (fun i ↦ .bit (decide (P i))) :=
      (a.run f hu fit.left hs hx).congr fun i ↦ by simp [P]
    apply test.branch
    · exact b.run (fun i ↦ f i.val) (fun i ↦ by have h := hv i.val; rw [ite_eq_left i.property] at h; exact h)
        (fit.right.on _) (hs.on _) (hx.on _)
    · exact c.run (fun i ↦ f i.val) (fun i ↦ by have h := hv i.val; rw [ite_eq_right i.property] at h; exact h)
        (fit.right.on _) (hs.on _) (hx.on _)

end Compiles

private theorem Fits.many {n : Ω → ℕ} {a : ∀ i, Fin (n i) → Cost}
    (hn : Time E.N n)
    (ht : Time (fun i : Steps n ↦ E.N i.1) (fun i ↦ (a i.1 i.2).time))
    (hw : Small (fun i : Steps n ↦ E.N i.1) (fun i ↦ E.pre i.1) (fun i ↦ (a i.1 i.2).bits)) :
    Fits E (fun i ↦ .many (a i)) :=
  ⟨(Small.sum (f := fun i j ↦ (a i j).time) ht hn).add ((hn.add (.const 1)).pow 2),
   Small.sup (f := fun i j ↦ (a i j).bits) hw⟩

private theorem Fits.part {n : Ω → ℕ} {a : ∀ i, Fin (n i) → Cost}
    (h : Fits E fun i ↦ .many (a i)) (D : Env Δ) (f : Δ → Ω)
    (hn : D.N = E.N ∘ f) (hp : D.pre = E.pre ∘ f) (j : ∀ i, Fin (n (f i))) :
    Fits D (fun i ↦ a (f i) (j i)) := by
  unfold Fits
  rw [hn,hp]
  exact ⟨(h.1.pull f).mono fun i ↦ (Cost.many_le (a := a (f i)) (j i)).1,
    (h.2.pull f).mono fun i ↦ (Cost.many_le (a := a (f i)) (j i)).2.2⟩

private theorem Fits.count {n : Ω → ℕ} {a : ∀ i, Fin (n i) → Cost}
    (h : Fits E fun i ↦ .many (a i)) : Time E.N n :=
  h.1.mono fun i ↦ (Nat.le_succ _).trans
    ((Nat.le_self_pow (by decide : 2 ≠ 0) _).trans (Nat.le_add_left ..))

private def extend (E : Env Ω) (f : Δ → Ω) (v : Δ → Value)
    (hw : Time (E.N ∘ f) fun i ↦ (v i).words)
    (hb : Small (E.N ∘ f) (E.pre ∘ f) fun i ↦ (v i).width) : Env Δ :=
  ⟨fun _ ↦ silent, E.N ∘ f, fun i ↦ .pair (E.src (f i)) (v i), E.pre ∘ f,
    ((E.words.pull f).add hw).add (.const 1), (E.width.pull f).max hb⟩

private theorem collectTab {r : RunSpec} {t : Relation}
    (single : ∀ x P, r x P → ∃ a y, t x a y ∧ P a y)
    (x : Value) (n : ℕ) (P : (Fin n → Cost) → (Fin n → Value) → Prop)
    (h : tabRuns r x n P) :
    ∃ c v, (∀ j : Fin n, t (.pair x (.idx j.val)) (c j) (v j)) ∧ P c v := by
  induction n with
  | zero => exact ⟨Fin.elim0, Fin.elim0, fun i ↦ Fin.elim0 i, h⟩
  | succ n ih =>
    rw [tabRuns] at h
    obtain ⟨c,v,ok,rest⟩ := ih _ h
    obtain ⟨u,z,step,hz⟩ := single _ _ rest
    refine ⟨_,_,?_,hz⟩
    intro j
    induction j using Fin.lastCases with
    | last => simpa only [Fin.snoc_last, Fin.val_last] using step
    | cast j => simpa only [Fin.snoc_castSucc, Fin.val_castSucc] using ok j

private def Compiles.tab {s : Ω → Value} {p q : Ω → RunSpec}
    (a : Compiles s p) (b : Compiles s q) :
    Compiles s (fun i ↦ RunSpec.tab (p i) (q i)) where
  trace i x t z := ∃ (u : Cost) (n : ℕ) (c : Fin n → Cost) (v : Fin n → Value),
    a.trace i x u (.idx n) ∧ (∀ j, b.trace i (.pair x (.idx j.val)) (c j) (v j)) ∧
    t = .join u (.many c) ∧ z = .vec n v
  choose i x P h := by
    obtain ⟨u,y,hu,h⟩ := a.choose i x _ h
    cases y <;> try contradiction
    rename_i n
    obtain ⟨c,v,ok,h⟩ := collectTab (b.choose i) x n _ h
    exact ⟨_,_,⟨u,n,c,v,hu,ok,rfl,rfl⟩,h⟩
  sized := by
    rintro _ _ _ _ ⟨u,n,c,v,hu,ok,rfl,rfl⟩
    have h := a.sized hu
    have ht : ∑ j, (v j).words ≤ ∑ j, (c j).time :=
      Finset.sum_le_sum fun j _ ↦ (b.sized (ok j)).2.2.1
    have hw : (Value.vec n v).width ≤ (Cost.many c).bits :=
      Finset.sup_le fun j _ ↦ (b.sized (ok j)).2.2.2.trans (Cost.many_le (a := c) j).2.2
    have := Nat.le_self_pow (by decide : 2 ≠ 0) (n+1)
    exact ⟨h.1.trans (by simp only [Cost.join]; omega), h.2.1.trans (le_max_left ..),
      by simp only [Cost.join,Value.words,Cost.many]; omega, hw.trans (le_max_right ..)⟩
  run := by
    intro Δ E f x t z he fit hs hx
    choose u n c v hu ok ht hz using he
    rw [funext ht] at fit
    have hn := a.run f hu fit.left hs hx
    have cnt := fit.right.count
    let l := (Sigma.fst : Steps n → Δ)
    let D := extend E l (fun i ↦ .idx i.2.val)
      ((cnt.pull l).mono fun i ↦ i.2.isLt) (.const 0)
    have arg := Fast.arg D (x := E.src ∘ l) (y := fun i ↦ .idx i.2.val) rfl
    have run := b.run (E := D) (f ∘ l) (fun i ↦ ok i.1 i.2)
      (fit.right.part D l rfl rfl Sigma.snd) (hs.pull l rfl rfl arg.fst)
      ((hx.pull l rfl rfl arg.fst).pair arg.snd)
    obtain ⟨p,r,hp,cp,pt,pw⟩ := hn
    obtain ⟨q,w,hq,cq,qt,qw⟩ := run
    rw [funext hz]
    have cost := Fits.join (E := E) (a := r) ⟨pt,pw⟩
      (Fits.many (a := fun i j ↦ w ⟨i,j⟩) cnt qt qw)
    refine ⟨.tab p q,_,fun i ↦ .tab (hp i) (fun j ↦ hq ⟨i,j⟩),?_,cost⟩
    intro i
    simp [Cost.join,Cost.many,cp,cq]

private theorem collectLoop {r : RunSpec} {t : Relation}
    (single : ∀ x P, r x P → ∃ a y, t x a y ∧ P a y)
    (x y : Value) (n : ℕ) (P : (Fin n → Cost) → Value → Prop)
    (h : loopRuns r x y n P) :
    ∃ (c : Fin n → Cost) (v : ℕ → Value), v 0 = y ∧
      (∀ j : Fin n, t (.pair x (.pair (.idx j.val) (v j.val))) (c j) (v (j.val+1))) ∧
      P c (v n) := by
  induction n with
  | zero => exact ⟨Fin.elim0, fun _ ↦ y, rfl, fun i ↦ Fin.elim0 i, h⟩
  | succ n ih =>
    rw [loopRuns] at h
    obtain ⟨c,v,hv,ok,rest⟩ := ih _ h
    obtain ⟨u,z,step,hz⟩ := single _ _ rest
    refine ⟨Fin.snoc (α := fun _ ↦ Cost) c u, Function.update v (n+1) z,
      by simp [hv],?_,by simpa using hz⟩
    intro j
    induction j using Fin.lastCases with
    | last => simpa using step
    | cast j =>
      have hj := j.isLt
      simpa [Function.update_of_ne (show j.val ≠ n+1 by omega),
        Function.update_of_ne (show j.val+1 ≠ n+1 by omega)] using ok j

private def Compiles.loop {s : Ω → Value} {p q r : Ω → RunSpec}
    (a : Compiles s p) (b : Compiles s q) (d : Compiles s r) :
    Compiles s (fun i ↦ RunSpec.loop (p i) (q i) (r i)) where
  trace i x t z := ∃ (u w : Cost) (n : ℕ) (c : Fin n → Cost) (v : ℕ → Value),
    a.trace i x u (.idx n) ∧ b.trace i x w (v 0) ∧
    (∀ j, d.trace i (.pair x (.pair (.idx j.val) (v j.val))) (c j) (v (j.val+1))) ∧
    t = .join u (.join w (.many c)) ∧ z = v n
  choose i x P h := by
    obtain ⟨u,y,hu,h⟩ := a.choose i x _ h
    cases y <;> try contradiction
    rename_i n
    obtain ⟨w,z,hw,h⟩ := b.choose i x _ h
    obtain ⟨c,v,rfl,ok,h⟩ := collectLoop (d.choose i) x z n _ h
    exact ⟨_,_,⟨u,w,n,c,v,hu,hw,ok,rfl,rfl⟩,h⟩
  sized := by
    rintro _ _ _ _ ⟨u,w,n,c,v,hu,hw,ok,rfl,rfl⟩
    have h := b.sized hw
    cases n with
    | zero =>
      simp only [Sized, Cost.join] at *
      omega
    | succ n =>
      have hl := d.sized (ok ⟨n, Nat.lt_succ_self n⟩)
      have hm := Cost.many_le (a := c) ⟨n, Nat.lt_succ_self n⟩
      simp only [Sized, Cost.join] at h hl ⊢
      omega
  run := by
    intro Δ E f x t z he fit hs hx
    choose u w n c v hu hw ok ht hz using he
    rw [funext ht] at fit
    have hn := a.run f hu fit.left hs hx
    have init := b.run f hw fit.right.left hs hx
    have allSteps := fit.right.right
    have cnt := allSteps.count
    let l := (Sigma.fst : Steps n → Δ)
    let payload := fun i : Steps n ↦ Value.pair (.idx i.2.val) (v i.1 i.2.val)
    have sized (i : Steps n) := d.sized (ok i.1 i.2)
    let D := extend E l payload
      ((allSteps.1.pull l).mono fun i ↦
        (Nat.le_add_left _ _).trans ((Nat.le_succ _).trans
          ((sized i).1.trans (Cost.many_le (a := c i.1) i.2).1)))
      ((allSteps.2.pull l).mono fun i ↦
        (le_max_right _ _).trans ((sized i).2.1.trans (Cost.many_le (a := c i.1) i.2).2.2))
    have arg := Fast.arg D (x := E.src ∘ l) (y := payload) rfl
    have run := d.run (E := D) (f ∘ l) (fun i ↦ ok i.1 i.2)
      (allSteps.part D l rfl rfl Sigma.snd) (hs.pull l rfl rfl arg.fst)
      ((hx.pull l rfl rfl arg.fst).pair arg.snd)
    obtain ⟨p,cp,hp,zp,pt,pw⟩ := hn
    obtain ⟨q,cq,hq,zq,qt,qw⟩ := init
    obtain ⟨r,cr,hr,zr,rt,rw'⟩ := run
    rw [funext hz]
    have cost := Fits.join (E := E) (a := cp) ⟨pt,pw⟩ (Fits.join (a := cq) ⟨qt,qw⟩
      (Fits.many (a := fun i j ↦ cr ⟨i,j⟩) cnt rt rw'))
    refine ⟨.loop p q r,_,fun i ↦ .loop (y := v i) (hp i) (hq i) (fun j ↦ hr ⟨i,j⟩),?_,cost⟩
    intro i
    simp [Cost.join,Cost.many,zp,zq,zr]

private theorem collectWhile {p q : RunSpec} {t u : Relation}
    (test : ∀ x P, p x P → ∃ a y, t x a y ∧ P a y)
    (body : ∀ x P, q x P → ∃ a y, u x a y ∧ P a y)
    (fuel : ℕ) (x : Value) (P : (n : ℕ) → (Fin n → Cost) → Cost → Value → Prop)
    (h : loopRequests p q fuel x P) :
    ∃ (n : ℕ) (a b : Fin n → Cost) (last : Cost) (v : ℕ → Value),
      v 0 = x ∧ (∀ j, t (v j.val) (a j) (.bit true)) ∧
      (∀ j, u (v j.val) (b j) (v (j.val+1))) ∧ t (v n) last (.bit false) ∧
      P n (fun j ↦ (a j).join (b j)) last (v n) := by
  induction fuel generalizing x P with
  | zero => exact False.elim h
  | succ fuel ih =>
    rw [loopRequests] at h
    obtain ⟨a,flag,ha,cont⟩ := test x _ h
    cases flag <;> try contradiction
    rename_i d
    cases d
    · refine ⟨0,Fin.elim0,Fin.elim0,a,fun _ ↦ x,rfl,fun j ↦ Fin.elim0 j,
        fun j ↦ Fin.elim0 j,ha,?_⟩
      convert cont using 1
    · obtain ⟨b,y,hb,rest⟩ := body x _ cont
      obtain ⟨n,r,s,last,v,hv,tests,steps,stop,done⟩ := ih _ _ rest
      let v' : ℕ → Value := fun i ↦ Nat.casesOn i x v
      refine ⟨n+1,Fin.cons a r,Fin.cons b s,last,v',rfl,?_,?_,stop,?_⟩
      · intro j
        induction j using Fin.cases with
        | zero => simpa [v'] using ha
        | succ i => simpa [v'] using tests i
      · intro j
        induction j using Fin.cases with
        | zero => simpa [v',hv] using hb
        | succ i => simpa [v'] using steps i
      · change P (n+1) _ last (v n) at done
        convert done using 1
        funext j
        induction j using Fin.cases <;> simp

private def Compiles.whileLoop {s : Ω → Value} {p q : Ω → RunSpec}
    (a : Compiles s p) (b : Compiles s q) :
    Compiles s (fun i x P ↦ ∃ fuel, loopRequests (p i) (q i) fuel x fun _ steps last z ↦
      P ((Cost.many steps).join last) z) where
  trace i x t z := ∃ (n : ℕ) (r w : Fin n → Cost) (last : Cost) (v : ℕ → Value),
    v 0 = x ∧ (∀ j, a.trace i (v j.val) (r j) (.bit true)) ∧
    (∀ j, b.trace i (v j.val) (w j) (v (j.val+1))) ∧ a.trace i (v n) last (.bit false) ∧
    t = (Cost.many fun j ↦ (r j).join (w j)).join last ∧ z = v n
  choose i x P h := by
    obtain ⟨fuel,rest⟩ := h
    obtain ⟨n,r,w,last,v,hv,tests,steps,stop,done⟩ :=
      collectWhile (a.choose i) (b.choose i) fuel x _ rest
    exact ⟨_,_,⟨n,r,w,last,v,hv,tests,steps,stop,rfl,rfl⟩,done⟩
  sized := by
    rintro _ _ _ _ ⟨n,r,w,last,v,rfl,tests,steps,stop,rfl,rfl⟩
    have endSize := a.sized stop
    cases n with
    | zero =>
      simp only [Sized, Cost.join] at *
      omega
    | succ n =>
      have startSize := a.sized (tests 0)
      have hm := Cost.many_le (a := fun j ↦ (r j).join (w j)) 0
      simp only [Sized, Cost.join, Fin.val_zero] at startSize endSize hm ⊢
      omega
  run := by
    intro Δ E f x t z he fit hs hx
    choose n r w last v hv tests steps stop ht hz using he
    rw [funext ht] at fit
    let m := fun i ↦ n i + 1
    let l := (Sigma.fst : Steps m → Δ)
    let rc := fun i ↦ Fin.snoc (α := fun _ ↦ Cost) (r i) (last i)
    have test (i : Steps m) : a.trace (f i.1) (v i.1 i.2.val) (rc i.1 i.2)
        (.bit (decide (i.2.val < n i.1))) := by
      obtain ⟨i,j⟩ := i
      change Fin (n i + 1) at j
      induction j using Fin.lastCases with
      | last => simpa [rc] using stop i
      | cast j => simpa [rc,j.isLt] using tests i j
    have bound (i : Steps m) : (rc i.1 i.2).time ≤ (t i.1).time ∧
        (rc i.1 i.2).bits ≤ (t i.1).bits := by
      obtain ⟨i,j⟩ := i
      change Fin (n i + 1) at j
      induction j using Fin.lastCases with
      | last => simp only [rc, Fin.snoc_last, ht, Cost.join]; omega
      | cast j =>
        have := Cost.many_le (a := fun j ↦ (r i j).join (w i j)) j
        simp only [rc, Fin.snoc_castSucc, ht, Cost.join] at this ⊢
        omega
    have fc : Fits E t := by rw [funext ht]; exact fit
    let s := s ∘ f
    let state := fun i : Steps m ↦ Value.pair (s (l i)) (v i.1 i.2.val)
    let T : Env (Steps m) := ⟨fun _ ↦ silent,E.N ∘ l,state,E.pre ∘ l,
      ((hs.fit.1.pull l).add ((fc.1.pull l).mono fun i ↦
        (a.sized (test i)).1.trans (bound i).1)).add (.const 1),
      (hs.fit.2.pull l).max ((fc.2.pull l).mono fun i ↦
        (a.sized (test i)).2.1.trans (bound i).2)⟩
    have arg := Fast.arg T (x := s ∘ l) (y := fun i ↦ v i.1 i.2.val) rfl
    have tf : Fits T (fun i ↦ rc i.1 i.2) :=
      ⟨(fc.1.pull l).mono fun i ↦ (bound i).1,(fc.2.pull l).mono fun i ↦ (bound i).2⟩
    have check := a.run (f ∘ l) test tf arg.fst arg.snd
    let inc : Steps n → Steps m := fun i ↦ ⟨i.1, i.2.castSucc⟩
    let U : Env (Steps n) := ⟨fun _ ↦ silent,T.N ∘ inc,state ∘ inc,T.pre ∘ inc,
      T.words.pull inc, T.width.pull inc⟩
    have inp := Fast.arg U (x := fun i ↦ s i.1) (y := fun i ↦ v i.1 i.2.val) rfl
    have work := b.run (E := U) (fun i ↦ f i.1) (fun i ↦ steps i.1 i.2)
      (fit.left.part U Sigma.fst rfl rfl Sigma.snd).right inp.fst inp.snd
    obtain ⟨p,tc,tp,cp,pt,pw⟩ := check
    obtain ⟨q,bc,tq,cq,qt,qw⟩ := inp.fst.pair work
    have yes (i : Δ) (j : Fin (n i)) :
        p.Exec (.pair (s i) (v i j.val)) (tc ⟨i,j.castSucc⟩) (.bit true) := by
      have run := tp ⟨i,j.castSucc⟩
      simpa [T,state,l,j.isLt] using run
    have no (i : Δ) :
        p.Exec (.pair (s i) (v i (n i))) (tc ⟨i,Fin.last (n i)⟩) (.bit false) := by
      have run := tp ⟨i,Fin.last (n i)⟩
      simpa [T,state,l] using run
    let endIx : Δ → Steps m := fun i ↦ ⟨i,Fin.last (n i)⟩
    have cost := Fits.join (E := E)
      (Fits.many (a := fun i j ↦ (tc (inc ⟨i,j⟩)).join (bc ⟨i,j⟩)) fit.left.count
        (((pt.pull inc).add qt).add (.const 1)) ((pw.pull inc).max qw))
      (b := tc ∘ endIx) ⟨pt.pull endIx,pw.pull endIx⟩
    rw [funext hz]
    rw [← funext hv] at hx
    have result : Fast E (fun i ↦ .pair (s i) (v i (n i))) := by
      apply (hs.pair hx).comp (p := .whileLoop p q) (a := fun i ↦
        (Cost.many fun j ↦ (tc (inc ⟨i,j⟩)).join (bc ⟨i,j⟩)).join (tc (endIx i)))
        _ _ cost.1 cost.2
      · intro i
        exact .whileLoop (y := fun j ↦ .pair (s i) (v i j)) (yes i)
          (fun j ↦ tq ⟨i,j⟩) (no i)
      · intro i
        simp [Cost.join,Cost.many,cp,cq]
    exact result.snd

namespace Compiles

variable {s : Ω → Value} {call : Ω → Relation}

private def prim (s : Ω → Value) (op : Prim) :
    Compiles s (fun _ x P ↦ ∃ a y, Exec silent (.prim op) x a y ∧ P a y) where
  trace _ := Exec silent (.prim op)
  choose _ _ _ h := h
  sized h := (Seed.Euclidean.rational_sized h).2
  run := by
    intro Δ E f x a y h fit hs hx
    exact hx.comp (fun i ↦ .code (.rational (h i)))
      (fun i ↦ (Seed.noQueries (h i)).1) fit.1 fit.2

private def rational (ask : Compiles s (fun i ↦ WithRequests (call i) .ask)) (c : Code) :
    Compiles s (fun i ↦ WithRequests (call i) c) := by
  induction c with
  | prim op => exact prim s op
  | ask => exact ask
  | pair _ _ a b => exact a.pair b
  | comp _ _ a b => exact a.comp b
  | branch _ _ _ a b c => exact a.branch b c
  | tab _ _ a b => exact a.tab b
  | loop _ _ _ a b c => exact a.loop b c

private def integer (ask : Compiles s (fun i ↦ WithRequests (call i) .ask)) (c : ICode) :
    Compiles s (fun i ↦ IWithRequests (call i) c) := by
  induction c with
  | rational p => exact ask.rational p
  | divide => exact atomic s .divide
  | pair _ _ a b => exact a.pair b
  | comp _ _ a b => exact a.comp b
  | branch _ _ _ a b c => exact a.branch b c
  | tab _ _ a b => exact a.tab b
  | loop _ _ _ a b c => exact a.loop b c

private def program (ask : Compiles s (fun i ↦ WithRequests (call i) .ask)) (p : Program) :
    Compiles s (fun i ↦ withOracle (call i) p) := by
  induction p with
  | code p => exact ask.integer p
  | pair _ _ a b => exact a.pair b
  | comp _ _ a b => exact a.comp b
  | branch _ _ _ a b c => exact a.branch b c
  | tab _ _ a b => exact a.tab b
  | loop _ _ _ a b c => exact a.loop b c
  | whileLoop _ _ a b => exact a.whileLoop b

end Compiles

/-- Reuse a single implementation on all legal requests. The request semantics
guarantees that the chosen reply satisfies every subsequent postcondition. -/
private theorem substitute {s : Ω → Value} {call : Ω → Relation} {p : Program}
    {P : Ω → Value → Prop} {d e : ℕ} {N : Ω → ℕ}
    (hs : Fast E s) (hx : Fast E x) (hn : Time E.N N)
    (sizeCall : ∀ i x a y, call i x a y → Sized x a y)
    (service : ∀ {Δ : Type 1} (D : Env Δ) (f : Δ → Ω) (query : Δ → Value),
      Fast D (fun i ↦ s (f i)) → Fast D query → (∀ i, ∃ a y, call (f i) (query i) a y) →
      Solves D (fun i y ↦ ∃ a, call (f i) (query i) a y))
    {Q : Ω → Cost → Value → Prop}
    (h : ∀ i, withOracle (call i) p (x i) (Q i))
    (good : ∀ i a y, Q i a y → P i y ∧
      a.time ≤ (N i + 2)^d ∧ a.bits ≤ (N i + (x i).width + 2)^e) :
    Solves E P := by
  let Δ := {j : Ω × Value // ∃ a y, call j.1 j.2 a y}
  let f := fun i : Δ ↦ i.val.1
  let query := fun i : Δ ↦ i.val.2
  let src := fun i ↦ Value.pair (s (f i)) (query i)
  let D := make (fun i ↦ (src i).words) src Small.base
  have arg : Fast D src := Fast.arg _ rfl
  obtain ⟨y,⟨q,b,he,hc,ht,hw⟩,ok⟩ := service D f query arg.fst arg.snd (fun i ↦ i.2)
  choose cost legal using ok
  obtain ⟨dt,time⟩ := ht.bound
  obtain ⟨dw,bits⟩ := hw
  let ask : Compiles s (fun i ↦ WithRequests (call i) .ask) := {
    trace := fun i z a v ↦ ∃ h : ∃ a v, call i z a v,
      a = cost ⟨(i,z),h⟩ ∧ v = y ⟨(i,z),h⟩
    choose := by
      intro i z Q h
      obtain ⟨legal',next⟩ := h
      exact ⟨_,_,⟨legal',rfl,rfl⟩,next _ _ (legal ⟨(i,z),legal'⟩)⟩
    sized := by
      rintro i z a v ⟨l,rfl,rfl⟩
      exact sizeCall _ _ _ _ (legal ⟨(i,z),l⟩)
    run := by
      intro Γ A g z a v runs fit saved input
      choose l _ eq using runs
      let j := fun i ↦ (⟨(g i,z i),l i⟩ : Δ)
      have data : Fast A (fun i ↦ src (j i)) := saved.pair input
      rw [funext eq]
      exact data.comp (fun i ↦ he (j i)) (fun i ↦ hc (j i))
        (((data.fit.1.add (.const 2)).pow dt).mono fun i ↦ time (j i))
        ((((data.fit.1.of_time.add data.fit.2).add (.const 2)).pow dw).mono
          fun i ↦ bits (j i) (src (j i)).width le_rfl) }
  let c := ask.program p
  choose a v runs hQ using fun i ↦ c.choose i (x i) _ (h i)
  have hP i := (good i _ _ (hQ i)).1
  have ht i := (good i _ _ (hQ i)).2.1
  have hw i := (good i _ _ (hQ i)).2.2
  have fit : Fits E a := ⟨((hn.add (.const 2)).pow d).mono ht,
    (((hn.of_time.add hx.fit.2).add (.const 2)).pow e).mono hw⟩
  exact ⟨v,c.run id runs fit hs hx,hP⟩

open Matrix Shared

variable {n m k : Ω → ℕ}

/-- A finite labelled relaxation, with its extra equations. -/
private structure Slice where
  n : ℕ
  m : ℕ
  k : ℕ
  S : TUBlocks n
  use : Bool
  B : Box n
  T : Matrix (Fin m) (Fin n) ℤ
  F : Matrix (Fin k) (Fin n) ℤ
  b : Fin m → ℤ
  t : Fin k → ℤ
  l : Fin n → ℤ
  u : Fin n → ℤ

namespace Slice

private def X (I : Slice) :=
  labelledBox I.T I.b (IP.labelHom I.B.labels.γ) I.B.labels.r I.l I.u

private def M (I : Slice) (B : ℕ) := 2 * (I.k + 1) * scaledBound I.B.labels.G B

private def call (I : Slice) (B : ℕ) : Relation := fun x a y ↦
  pricingOracle I.X I.F I.t true x a y ∧
    ∀ (j : ℕ) (c : Value), x = .pair (.bit true) (.pair (.idx j) c) → j ≤ I.M B

private def data (I : Slice) : Value :=
  .pair (.pair (Seed.seed true) (.pair I.S.input (.pair (.bit I.use) I.B.input)))
    (.pair (.pair (.integerMatrix I.T) (.integerVector I.b))
      (sliceInput I.F I.t I.B.profit I.l I.u))

private structure Valid (I : Slice) (g h q B : ℕ) : Prop where
  sys : I.S.System
  pack : I.S.linkGraph.PackingAtMost q
  group : I.B.labels.m ≤ g
  rank : I.k ≤ h
  ker : kernel I.T = I.S.space I.use
  base : overQ I.T *ᵥ I.B.y₀.val = fun i ↦ (I.b i : ℚ)
  split : SplittingBound (kerZ I.T) I.F B

private def upper (g h B : ℕ) := 2 * (h + 1) * (g * B * (g * B).factorial)

variable {g h q B : ℕ} {I : Ω → Slice}

private theorem positive (i : Slice) (hb : 1 ≤ B) : 1 ≤ i.M B := by
  unfold M scaledBound
  have hc : 0 < Fintype.card i.B.labels.G := Fintype.card_pos
  dsimp
  exact Nat.succ_le_of_lt (by positivity)

private theorem le_upper {i : Slice} (v : i.Valid g h q B) : i.M B ≤ upper g h B := by
  have card : Fintype.card i.B.labels.G ≤ g := by
    rw [← Fintype.card_congr i.B.labels.e, Fintype.card_fin]
    exact v.group
  have bd := Nat.mul_le_mul_right B card
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.add_le_add_right v.rank 1))
    (Nat.mul_le_mul bd (Nat.factorial_le bd))

private theorem member (src : Fast E (fun i ↦ (I i).data))
    {w : ∀ i, Fin (I i).n → ℤ} (vec : Fast E (fun i ↦ .integerVector (w i))) :
    Fast E (fun i ↦ .bit (decide (w i ∈ (I i).X))) := by
  refine Fast.isp src.fst.fst (src.pair vec) fun _ hs a ↦ ?_
  have labels : SP _ (fun i ↦ (I i).B.labels.input) := a.fst.fst.snd.snd.snd.snd.snd.snd.snd
  have eqs := a.fst.snd.fst
  have bounds := a.fst.snd.snd.snd.snd.snd
  have test := (eqs.fst.matrixVecZ a.snd).heightsEq eqs.snd
  have lo := StableBox.leastModulusPricingForBoxProblem_aux_data.leastModulusPricingForBoxProblem_aux_estimates.Split.leCode bounds.fst a.snd
  have hi := StableBox.leastModulusPricingForBoxProblem_aux_data.leastModulusPricingForBoxProblem_aux_estimates.Split.leCode a.snd bounds.snd
  refine (labels.evaluateZ a.snd hs).share hs fun _ r val ↦ ?_
  have target := val.elementEq (labels.snd.snd.pull r)
  exact (((lo.pull r).conj ((hi.pull r).conj ((test.pull r).conj target))).iff
    (B := fun i ↦ w i ∈ (I i).X) (fun _ ↦ Iff.rfl)).integer (r.silent hs)

private theorem optimize (hg : 1 ≤ g) (hb : 1 ≤ B)
    (valid : ∀ i, (I i).Valid g h q B) (src : Fast E (fun i ↦ (I i).data))
    (j : Ω → ℕ) (c : ∀ i, Fin (I i).n → ℤ) (pos : ∀ i, 1 ≤ j i)
    (bd : ∀ i, j i ≤ (I i).M B)
    (query : Fast E (fun i ↦ .pair (.idx (j i)) (.integerVector (c i)))) :
    Solves E (fun i ↦ MaxReply (atModulus (I i).X (I i).F (I i).t (j i)) (c i)) := by
  let nz (i : Ω) : NeZero (j i) := ⟨Nat.ne_of_gt (pos i)⟩
  let A := fun i ↦ boxOptimizationOnTUBlocks_aux_query (I i).B (I i).l (I i).u (c i)
    (I i).F (I i).t (j i)
  have hu i := (bd i).trans (le_upper (valid i))
  have up : 1 ≤ upper g h B := by
    unfold upper
    exact Nat.succ_le_of_lt (by positivity)
  have gb : ∀ i, (A i).labels.m ≤ g * (upper g h B)^h := fun i ↦
    Nat.mul_le_mul (valid i).group ((Nat.pow_le_pow_left (hu i) _).trans
      (Nat.pow_le_pow_right up (valid i).rank))
  have unit := src.fst.fst
  have box := src.fst.snd.snd.snd
  have price := src.snd.snd
  have labels : Fast E (fun i ↦ (A i).labels.input) := by
    refine Fast.isp unit (box.snd.snd.snd.snd.pair (price.fst.pair
      (price.snd.fst.pair query.fst))) fun _ hs a ↦ ?_
    have code := Gain.FactorTable.basisCode h (upper g h B) (fun i ↦ (valid i).rank) pos hu
      a.snd.snd.fst.len a.snd.snd.snd
    exact Gain.FactorTable.adjoinCode hs a.fst code a.snd.fst a.snd.snd.fst
  have result := StableBox.leastModulusPricingForBoxProblem_aux_data.leastModulusPricingForBoxProblem_aux_relaxation.whole (Nat.mul_pos hg (pow_pos up h)) (fun i ↦ (I i).S)
    (fun i ↦ (I i).use) A (fun i ↦ (I i).l) (fun i ↦ (I i).u)
    (fun i ↦ (valid i).sys) (fun i ↦ (valid i).pack) gb unit src.fst.snd.fst
    src.fst.snd.snd.fst box.fst price.snd.snd.snd.fst price.snd.snd.snd.snd query.snd labels
  obtain ⟨v,hv,ok⟩ := result
  refine ⟨v,hv,fun i ↦ ?_⟩
  have eq : atModulus (I i).X (I i).F (I i).t (j i) =
      {x | (A i).Feasible ((I i).S.space (I i).use) x} := by
    rw [← (valid i).ker]
    exact Set.ext fun x ↦ (boxOptimizationOnTUBlocks_aux_atModulus _ _ _ _ _ _ _ _
      (valid i).base (j i) x).symm
  dsimp only
  rw [eq]
  exact ok i

private theorem sized (i : Slice) (x : Value) (a : Cost) (y : Value)
    (ha : call i B x a y) : Sized x a y := by
  obtain ⟨⟨opt,_,rfl⟩,_⟩ := ha
  have := Nat.le_self_pow (by decide : 2 ≠ 0) (x.words + y.words + 1)
  simp only [Sized, Cost.answer, Cost.step]
  omega

private theorem serve (hg : 1 ≤ g) (hb : 1 ≤ B)
    (valid : ∀ i, (I i).Valid g h q B) (src : Fast E (fun i ↦ (I i).data))
    (query : Fast E x) (legal : ∀ i, ∃ a y, call (I i) B (x i) a y) :
    Solves E (fun i y ↦ ∃ a, call (I i) B (x i) a y) := by
  refine StableBox.boxOptimizationOnWholeSpace_aux_program.tagged (A := fun i v ↦ ∃ j : ℕ, ∃ c : Fin (I i).n → ℤ,
      1 ≤ j ∧ j ≤ (I i).M B ∧ v = .pair (.idx j) (.integerVector c) ∧ x i = .pair (.bit true) v)
    (B := fun i v ↦ ∃ w : Fin (I i).n → ℤ, v = .integerVector w ∧ x i = .pair (.bit false) v)
    query ?_ ?_ ?_
  · intro i
    obtain ⟨a,y,⟨opt,h,_⟩,bound⟩ := legal i
    cases opt with
    | true =>
      obtain ⟨j,c,hj,eq,_⟩ := h
      exact .inl ⟨_,eq,j,c,hj,bound j _ eq,rfl,eq⟩
    | false =>
      obtain ⟨w,eq,_⟩ := h
      exact .inr ⟨_,eq,w,rfl,eq⟩
  · intro C v hv ok
    choose j c pos bd eq tag using ok
    obtain ⟨y,hy,ans⟩ := optimize hg hb (fun i : Subtype C ↦ valid i.val)
      (src.on C) j c pos bd (hv.congr eq)
    refine ⟨y,hy,fun i ↦ ⟨_,⟨true,⟨j i,c i,pos i,(tag i).trans (by rw [eq i]),ans i⟩,rfl⟩,?_⟩⟩
    intro k z hk
    rw [tag i,eq i] at hk
    have := Value.idx.inj (Value.pair.inj (Value.pair.inj hk).2).1
    exact this ▸ bd i
  · intro C v hv ok
    choose w eq tag using ok
    refine ⟨_,member (I := fun i : Subtype C ↦ I i.val) (src.on C) (w := w) (hv.congr eq),
      fun i ↦ ⟨_,⟨false,⟨w i,(tag i).trans (by rw [eq i]),rfl⟩,rfl⟩,?_⟩⟩
    intro j z h
    rw [tag i] at h
    cases h

private theorem sub (i : Slice) : i.X ⊆ Set.Icc i.l i.u :=
  fun _ hx ↦ ⟨hx.1,hx.2.1⟩

private def levels (i : Slice) := (i.F.mulVec '' i.X).ncard

private theorem price (hg : 1 ≤ g) (hb : 1 ≤ B)
    (valid : ∀ i, (I i).Valid g h q B) (src : Fast E (fun i ↦ (I i).data))
    (order : ∀ i, (I i).l ≤ (I i).u)
    {W : Ω → ℕ} {L : ℕ} (time : Time E.N W)
    (width : ∀ i j, (I i).u j - (I i).l j ≤ (W i : ℤ))
    (short : ∀ i, EntriesAtMost (I i).F L) :
    Solves E (fun i ↦ MaxReply (exactSlice (I i).X (I i).F (I i).t) (I i).B.profit) := by
  have hn : Time E.N (fun i ↦ (I i).n) :=
    src.fst.snd.fst.fst.fit.1.mono fun i ↦ by simp [Value.words]
  have hl : Time E.N (fun i ↦ (I i).levels) := by
    refine ((((Small.const 2).mul (hn.mul ((Small.const L).mul time))).add (.const 1)).pow h).mono
      fun i ↦ ?_
    exact (StableBox.leastModulusPricingForBoxProblem_aux_data.leastModulusPricingForBoxProblem_aux_levels _ (short i) (width i) _ (I i).sub).trans
      (Nat.pow_le_pow_right (Nat.succ_pos _) (valid i).rank)
  let U := upper g h B
  let N := fun i ↦ (I i).n + (I i).levels + U + h + U.size
  have hn' : Time E.N N := (((hn.add hl).add (.const U)).add (.const h)).add (.const U.size)
  obtain ⟨program,_c,d,e,pricing⟩ := leastModulusForAffinePricing
  -- Only the total charge needs a new polynomial degree for the row bound h.
  have charge : Time N (fun i ↦ ((N i + 2)^(h + 1) + 2)^d) :=
    (((Small.base.add (.const 2)).pow (h + 1)).add (.const 2)).pow d
  obtain ⟨D,hD⟩ := charge.bound
  let P := fun (i : Ω) (y : Value) ↦ ∃ z v, y = .pair z v ∧
    MaxReply (exactSlice (I i).X (I i).F (I i).t) (I i).B.profit v
  have run i := pricing (I i).k (I i).F (I i).t (I i).B.profit (I i).l (I i).u (I i).X
    ((I i).M B) (order i) (I i).sub ((I i).positive hb)
    (StableBox.leastModulusPricingForBoxProblem_aux_data.leastModulusPricingForBoxProblem_aux_mixtures _ _ _ (valid i).split _ _ _ _ _ _ _) true
  have ans : Solves E P := by
    refine substitute (call := fun i ↦ (I i).call B) (p := program) (d := D)
      (e := e) src (src.fst.fst.pair src.snd.snd) hn'
      (fun i ↦ sized (I i)) (fun _ f _ hs hx ok ↦ serve (I := I ∘ f)
        hg hb (fun i ↦ valid (f i)) hs hx ok) run ?_
    rintro i a y ⟨m,z,v,eq,hm,_,ok,_calls,_ops,_words,ht,hw⟩
    have hm' : m ≤ U := hm.trans (le_upper (valid i))
    have hk := (valid i).rank
    refine ⟨⟨z,v,eq,ok⟩, ht.trans ?_, hw.trans ?_⟩
    · have hN : (I i).n + (I i).levels + m + (I i).k + 2 ≤ N i + 2 := by
        unfold N
        omega
      refine le_trans (Nat.pow_le_pow_left (Nat.add_le_add_right ?_ 2) d) (hD i)
      exact (Nat.pow_le_pow_left hN _).trans
        (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.add_le_add_right hk 1))
    · refine Nat.pow_le_pow_left ?_ e
      have := Nat.size_le_size hm'
      simp only [start, Seed.seed, ite_true]
      unfold N
      omega
  obtain ⟨y,hy,ok⟩ := ans
  choose z v eq hv using ok
  exact ⟨v,(hy.congr eq).snd,hv⟩

end Slice

variable {D g h q : ℕ}

private theorem basisCode (hD : 1 ≤ D) (L : ∀ i, RationalSpace (Fin (n i)))
    (A : ∀ i, Presentation (n i) (m i))
    (desc : ∀ i, (A i).Describes (L i)) (cap : ∀ i, μ (L i) ≤ D)
    (unit : Fast E (fun _ ↦ Seed.seed true))
    (hn : Fast E (fun i ↦ .idx (n i))) (arg : Fast E (fun i ↦ (A i).input)) :
    ∃ (r : Ω → ℕ) (Y : ∀ i, Matrix (Fin (n i)) (Fin (r i)) ℤ),
      Fast E (fun i ↦ .integerMatrix (Y i)) ∧ ∀ i, IntegralBasis (Y i) (L i) := by
  obtain ⟨r,_,Y,_,hY,_,ok⟩ := StableBox.leastModulusPricingForBoxProblem_aux_data.leastModulusPricingForBoxProblem_aux_estimates.Dual.basisCode hD L A desc cap unit hn arg
  exact ⟨r,Y,hY,fun i ↦ (ok i).1⟩

private structure Problem (D g h q : ℕ) where
  n : ℕ
  s : ℕ
  S : TUBlocks n
  use : Bool
  Z : RationalSpace (Fin n)
  Φ : Matrix (Fin n) (Fin s) ℤ
  box : Box n
  sys : S.System
  indep : S.Independent
  pack : S.linkGraph.PackingAtMost q
  basis : IntegralBasis Φ Z
  sub : Z ≤ S.space use
  codim : finrank ℚ (S.space use) - finrank ℚ Z ≤ h
  low : μ (S.space use) ≤ D
  high : μ Z ≤ D
  order : box.labels.m ≤ g

namespace Problem

private def input (i : Problem D g h q) : Value :=
  .pair i.S.input (.pair (.bit i.use)
    (.pair (.integerMatrix i.Φ) (.pair i.box.boundMask i.box.input)))

private def N (i : Problem D g h q) := i.n + i.S.m + i.S.v + i.S.t + i.s

private theorem words : Time (N (D := D) (g := g) (h := h) (q := q))
    (fun i ↦ (start i.input).words) := by
  let size := fun i : Problem D g h q ↦ i.N
  have hn : Time size (fun i ↦ i.n) := Small.base.mono fun i ↦ by unfold size N; omega
  have hs : Time size (fun i ↦ i.s) := Small.base.mono fun i ↦ by unfold size N; omega
  have hm : Time size (fun i ↦ i.S.m) := Small.base.mono fun i ↦ by unfold size N; omega
  have hv : Time size (fun i ↦ i.S.v) := Small.base.mono fun i ↦ by unfold size N; omega
  have ht : Time size (fun i ↦ i.S.t) := Small.base.mono fun i ↦ by unfold size N; omega
  have hg : Time size (fun i ↦ i.box.labels.m) := (Small.const g).mono fun i ↦ i.order
  have labels : Time size (fun i ↦ i.box.labels.input.words) := by
    refine WordCost.pair (WordCost.vec hg (WordCost.vec (hg.pull Sigma.fst) ?_))
      (WordCost.pair (WordCost.vec hn ?_) ?_)
    · exact WordCost.index ((hg.pull Sigma.fst).pull Sigma.fst)
    · exact WordCost.index (hg.pull Sigma.fst)
    · exact WordCost.index hg
  have box : Time size (fun i ↦ i.box.input.words) := by
    refine WordCost.pair (WordCost.fractions hn) (WordCost.pair (WordCost.vec hn ?_)
      (WordCost.pair (WordCost.vec hn ?_) (WordCost.pair (WordCost.vec hn (.const 1)) labels)))
    · exact (Small.const 3).mono fun i ↦ by cases i.1.box.lower i.2 <;> simp [Box.endpoint, Value.words]
    · exact (Small.const 3).mono fun i ↦ by cases i.1.box.upper i.2 <;> simp [Box.endpoint, Value.words]
  have sys : Time size (fun i ↦ i.S.input.words) := by
    refine WordCost.pair (hn.add (.const 1)) (WordCost.pair
      (WordCost.vec hm (WordCost.vec (hn.pull Sigma.fst) (.const 1))) (WordCost.pair
      (WordCost.vec hv (WordCost.vec (hn.pull Sigma.fst) (.const 1))) (WordCost.vec ht ?_)))
    exact WordCost.pair (WordCost.vec (hn.pull Sigma.fst) (.const 1))
      (WordCost.pair (.const 1) (WordCost.vec (hv.pull Sigma.fst) (.const 3)))
  exact WordCost.pair (.const 4) (WordCost.pair sys (WordCost.pair (.const 1)
    (WordCost.pair (WordCost.vec hn (WordCost.vec (hs.pull Sigma.fst) (.const 1)))
      (WordCost.pair (WordCost.vec hn (.const 3)) box))))

variable {J : Ω → Problem D g h q}

private theorem cols (src : Fast E (fun i ↦ start (J i).input)) :
    Fast E (fun i ↦ .idx (J i).s) :=
  StableBox.leastModulusPricingForBoxProblem_aux_data.leastModulusPricingForBoxProblem_aux_estimates.Dual.countCols src.fst src.snd.snd.snd.fst fun i ↦
    ((integralBasis_iff _ _).mp (J i).basis).dim.symm.trans_le (StableBox.leastModulusPricingForBoxProblem_aux_data.leastModulusPricingForBoxProblem_aux_estimates.Dual.dim_le _)

private theorem equations (hD : 1 ≤ D) (src : Fast E (fun i ↦ start (J i).input)) :
    ∃ (B : ℕ) (r k : Ω → ℕ)
      (T : ∀ i, Matrix (Fin (r i)) (Fin (J i).n) ℤ)
      (F : ∀ i, Matrix (Fin (k i)) (Fin (J i).n) ℤ),
      1 ≤ B ∧ Fast E (fun i ↦ .integerMatrix (T i)) ∧ Fast E (fun i ↦ .integerMatrix (F i)) ∧
      ∀ i, k i ≤ h ∧ EntriesAtMost (F i) (D - 1 + h * D) ∧
        kernel (T i) = (J i).S.space (J i).use ∧
        kernel ((T i).fromRows (F i)) = (J i).Z ∧ SplittingBound (kerZ (T i)) (F i) B := by
  have unit := src.fst
  have sys := src.snd.fst
  have count := sys.fst
  let U := fun i ↦ dual ((J i).S.space (J i).use)
  let R := fun i ↦ dual (J i).Z
  have sub i : U i ≤ R i := Binary.dual_antitone (J i).sub
  have low i : μ (U i) ≤ D := (latticeBasesAndDuality _).2.2.1.trans_le (J i).low
  have high i : μ (R i) ≤ D := (latticeBasesAndDuality _).2.2.1.trans_le (J i).high
  obtain ⟨a,Φ,hΦ,basisU⟩ := basisCode hD U (fun i ↦ StableBox.leastModulusPricingForBoxProblem_aux_data.leastModulusPricingForBoxProblem_aux_estimates.Dual.dualRep (J i).S (J i).use)
    (fun i ↦ StableBox.leastModulusPricingForBoxProblem_aux_data.leastModulusPricingForBoxProblem_aux_estimates.Dual.dualRep_ok _ _ (J i).indep) low unit count
    (StableBox.leastModulusPricingForBoxProblem_aux_data.leastModulusPricingForBoxProblem_aux_estimates.Dual.dualRep_code unit sys src.snd.snd.fst)
  let A := fun i ↦ Presentation.equations (J i).Φᵀ
  have desc (i) : (A i).Describes (R i) := by
    change kernel (J i).Φᵀ = dual (J i).Z
    have eq : Cap.rowSpace (J i).Φᵀ = (J i).Z := ((integralBasis_iff _ _).mp (J i).basis).2
    rw [← eq]
    exact (Cap.dual_rowSpace _).symm
  have no := Fast.sp unit count fun D _ ↦ Run.no D
  have s := cols src
  obtain ⟨c,Ψ,hΨ,basisR⟩ := basisCode hD R A desc high unit count
    (no.pair (s.pair (StableBox.leastModulusPricingForBoxProblem_aux_data.leastModulusPricingForBoxProblem_aux_estimates.Dual.transpose unit src.snd.snd.snd.fst s)))
  let zero := fun i ↦ (0 : Matrix (Fin (J i).n) (Fin 0) ℤ)
  have empty : Fast E (fun i ↦ .integerMatrix (zero i)) := by
    refine Fast.sp unit count fun _ a ↦ a.vec fun D _ _ ↦ ?_
    exact (Run.zero D).zeroHeights
  have basis0 (i) : IntegralBasis (zero i) ⊥ :=
    ⟨linearIndependent_empty_type, by rw [Set.range_eq_empty, Submodule.span_empty]⟩
  obtain ⟨X,hX,xb⟩ := StableBox.leastModulusPricingForBoxProblem_aux_data.leastModulusPricingForBoxProblem_aux_estimates.Dual.extendCode hD (fun _ ↦ ⊥) U (fun _ ↦ bot_le)
    (fun i ↦ by rw [μ_eq_rho,Cap.rho_bot]; exact hD) low basis0 basisU unit empty hΦ
  obtain ⟨Y,hY,yb⟩ := StableBox.leastModulusPricingForBoxProblem_aux_data.leastModulusPricingForBoxProblem_aux_estimates.Dual.extendCode hD U R sub low high basisU basisR unit hΦ hΨ
  obtain ⟨B,hb,claim⟩ := boxOptimizationOnTUBlocks_aux_splitting D h q hD
  exact ⟨B,_,_,_,_,hb,hX,hY,fun i ↦ claim (J i).S (J i).use (J i).Z
    (J i).sys (J i).indep (J i).pack (J i).sub (J i).codim (J i).low (J i).high
    (X i) (Y i) ((xb i).2.2 rfl).1 (yb i)⟩

private def cut (i : Problem D g h q) (l u : Fin i.n → ℤ) : Box i.n :=
  { i.box with lower := some ∘ l, upper := some ∘ u }

private def width (i : Problem D g h q) := 2 * (finrank ℚ i.Z + g - 1) * D

private theorem rows_iff {m k n : ℕ} (T : Matrix (Fin m) (Fin n) ℤ)
    (F : Matrix (Fin k) (Fin n) ℤ) (x : Fin n → ℚ) :
    x ∈ kernel (T.fromRows F) ↔ x ∈ kernel T ∧ x ∈ kernel F := by
  simp only [kernel, LinearMap.mem_ker, mulVecLin_apply, overQ, fromRows_map, fromRows_mulVec]
  constructor
  · exact fun e ↦ ⟨funext fun i ↦ congrFun e (.inl i),funext fun i ↦ congrFun e (.inr i)⟩
  · rintro ⟨a,b⟩
    rw [a,b]
    ext (i|i) <;> rfl

variable {l u : ∀ i, Fin (J i).n → ℤ}

private theorem priced {B : ℕ} (hg : 1 ≤ g) (hb : 1 ≤ B)
    (src : Fast E (fun i ↦ start (J i).input))
    (lo : Fast E (fun i ↦ .integerVector (l i))) (hi : Fast E (fun i ↦ .integerVector (u i)))
    (order : ∀ i, l i ≤ u i) (narrow : ∀ i j, u i j - l i j ≤ ((J i).width : ℤ))
    (T : ∀ i, Matrix (Fin (m i)) (Fin (J i).n) ℤ)
    (F : ∀ i, Matrix (Fin (k i)) (Fin (J i).n) ℤ)
    (ht : Fast E (fun i ↦ .integerMatrix (T i))) (hf : Fast E (fun i ↦ .integerMatrix (F i)))
    (spec : ∀ i, k i ≤ h ∧ EntriesAtMost (F i) (D - 1 + h * D) ∧
      kernel (T i) = (J i).S.space (J i).use ∧ kernel ((T i).fromRows (F i)) = (J i).Z ∧
      SplittingBound (kerZ (T i)) (F i) B)
    (b : ∀ i, Fin (m i) → ℤ) (t : ∀ i, Fin (k i) → ℤ)
    (rhsB : Fast E (fun i ↦ .integerVector (b i))) (rhsT : Fast E (fun i ↦ .integerVector (t i)))
    (exactB : ∀ i, overQ (T i) *ᵥ (J i).box.y₀.val = fun j ↦ (b i j : ℚ))
    (exactT : ∀ i, overQ (F i) *ᵥ (J i).box.y₀.val = fun j ↦ (t i j : ℚ)) :
    Solves E (fun i ↦ MaxReply {x | ((J i).cut (l i) (u i)).Feasible (J i).Z x}
      (J i).box.profit) := by
  let I : Ω → Slice := fun i ↦ ⟨_,_,_,(J i).S,(J i).use,(J i).box,T i,F i,b i,t i,l i,u i⟩
  have valid i : (I i).Valid g h q B := ⟨(J i).sys,(J i).pack,(J i).order,
    (spec i).1,(spec i).2.2.1,exactB i,(spec i).2.2.2.2⟩
  have box := src.snd.snd.snd.snd.snd
  have data : Fast E (fun i ↦ (I i).data) :=
    (src.fst.pair (src.snd.fst.pair (src.snd.snd.fst.pair box))).pair
      ((ht.pair rhsB).pair (hf.pair (rhsT.pair (box.snd.snd.snd.fst.pair (lo.pair hi)))))
  have hn : Time E.N (fun i ↦ (J i).n) :=
    src.snd.fst.fst.fit.1.mono fun i ↦ by simp [Value.words]
  have wt : Time E.N (fun i ↦ (J i).width) := by
    refine ((Small.const 2).mul ((hn.add (.const g)).mono
      (x := fun i ↦ finrank ℚ (J i).Z + g - 1) ?_)).mul (.const D)
    intro i
    have := StableBox.leastModulusPricingForBoxProblem_aux_data.leastModulusPricingForBoxProblem_aux_estimates.Dual.dim_le (J i).Z
    omega
  obtain ⟨v,hv,ok⟩ := Slice.price hg hb valid data order wt narrow fun i ↦ (spec i).2.1
  refine ⟨v,hv,fun i ↦ ?_⟩
  have eq : {x | ((J i).cut (l i) (u i)).Feasible (J i).Z x} =
      exactSlice (I i).X (F i) (t i) := by
    rw [← (spec i).2.2.2.1]
    exact Set.ext (boxOptimizationOnTUBlocks_aux_exact _ _ _ _ _ _ _ (exactB i) (exactT i))
  dsimp only
  rw [eq]
  exact ok i

private theorem finiteBox (hD : 1 ≤ D) (hg : 1 ≤ g)
    (src : Fast E (fun i ↦ start (J i).input))
    (lo : Fast E (fun i ↦ .integerVector (l i))) (hi : Fast E (fun i ↦ .integerVector (u i)))
    (order : ∀ i, l i ≤ u i) (narrow : ∀ i j, u i j - l i j ≤ ((J i).width : ℤ)) :
    Solves E (fun i ↦ MaxReply {x | ((J i).cut (l i) (u i)).Feasible (J i).Z x}
      (J i).box.profit) := by
  obtain ⟨B,r,k,T,F,hb,ht,hf,spec⟩ := equations hD src
  have box := src.snd.snd.snd.snd.snd
  have v := box.fst
  obtain ⟨b,testB⟩ := StableBox.leastModulusPricingForBoxProblem_aux_data.leastModulusPricingForBoxProblem_aux_estimates.Keys.rhsCode src.fst ht v
  obtain ⟨t,testT⟩ := StableBox.leastModulusPricingForBoxProblem_aux_data.leastModulusPricingForBoxProblem_aux_estimates.Keys.rhsCode src.fst hf v
  let C := fun i ↦ StableBox.leastModulusPricingForBoxProblem_aux_data.leastModulusPricingForBoxProblem_aux_estimates.Keys.exactRhs (T i) (J i).box.y₀ ∧ StableBox.leastModulusPricingForBoxProblem_aux_data.leastModulusPricingForBoxProblem_aux_estimates.Keys.exactRhs (F i) (J i).box.y₀
  have test : Fast E (fun i ↦ .bit (decide (C i))) :=
    Fast.sp src.fst (testB.pair testT) fun _ a ↦ a.fst.conj a.snd
  refine Solves.branch test ?_ ?_
  · let K := fun i : Subtype C ↦ k i.val = 0
    have zero : Fast (E.on C) (fun i ↦ .bit (decide (K i))) :=
      Fast.sp (src.fst.on C) (hf.on C) fun D a ↦ a.len.eq (Run.zero D)
    refine Solves.branch zero ?_ ?_
    · obtain ⟨y,hy,ok⟩ := StableBox.leastModulusPricingForBoxProblem_aux_data.leastModulusPricingForBoxProblem_aux_relaxation.whole hg
        (fun i : Subtype K ↦ (J i.val.val).S) (fun i ↦ (J i.val.val).use)
        (fun i ↦ (J i.val.val).box) (fun i ↦ l i.val.val) (fun i ↦ u i.val.val)
        (fun i ↦ (J i.val.val).sys) (fun i ↦ (J i.val.val).pack) (fun i ↦ (J i.val.val).order)
        ((src.fst.on C).on K) ((src.snd.fst.on C).on K) ((src.snd.snd.fst.on C).on K)
        ((v.on C).on K) ((lo.on C).on K) ((hi.on C).on K)
        ((box.snd.snd.snd.fst.on C).on K) ((box.snd.snd.snd.snd.on C).on K)
      refine ⟨y,hy,fun i ↦ ?_⟩
      have eq : (J i.val.val).Z = (J i.val.val).S.space (J i.val.val).use := by
        rw [← (spec _).2.2.2.1, ← (spec _).2.2.1]
        ext x
        rw [rows_iff]
        have hk : k i.val.val = 0 := i.property
        exact and_iff_left (show x ∈ kernel (F i.val.val) from
          funext fun j ↦ by have := j.isLt; omega)
      dsimp only
      rw [eq]
      exact ok i
    · let f := fun i : {i : Subtype C // ¬ K i} ↦ i.val.val
      exact priced (J := J ∘ f) (l := fun i ↦ l (f i)) (u := fun i ↦ u (f i)) hg hb
        ((src.on C).on _) ((lo.on C).on _) ((hi.on C).on _) (fun i ↦ order (f i))
        (fun i ↦ narrow (f i)) (fun i ↦ T (f i)) (fun i ↦ F (f i))
        ((ht.on C).on _) ((hf.on C).on _) (fun i ↦ spec (f i))
        (fun i ↦ StableBox.leastModulusPricingForBoxProblem_aux_data.leastModulusPricingForBoxProblem_aux_estimates.Keys.rhs (T (f i)) (J (f i)).box.y₀) (fun i ↦ StableBox.leastModulusPricingForBoxProblem_aux_data.leastModulusPricingForBoxProblem_aux_estimates.Keys.rhs (F (f i)) (J (f i)).box.y₀)
        ((b.on C).on _) ((t.on C).on _) (fun i ↦ i.val.property.1) (fun i ↦ i.val.property.2)
  · have no := Fast.sp src.fst src fun D _ ↦ Run.no D
    refine ⟨_,(no.pair no).on _,fun i ↦ Or.inl ⟨Set.eq_empty_of_forall_notMem ?_,rfl⟩⟩
    intro x hx
    have hz := hx.1
    rw [← (spec i.val).2.2.2.1, rows_iff] at hz
    exact i.property ⟨StableBox.leastModulusPricingForBoxProblem_aux_data.leastModulusPricingForBoxProblem_aux_estimates.Keys.exactRhs_of_mem _ _ _ hz.1,StableBox.leastModulusPricingForBoxProblem_aux_data.leastModulusPricingForBoxProblem_aux_estimates.Keys.exactRhs_of_mem _ _ _ hz.2⟩

/-- A saved direction needs only feasibility of the new point. Thus the
original profit can be retained throughout the finite optimization. -/
private def Resume (i : Problem D g h q) (l u : Fin i.n → ℤ) (v : Value) : Prop :=
  ((∃ y, i.box.Feasible i.Z y) → ∃ y, (i.cut l u).Feasible i.Z y) ∧
  ((v = .pair (.bit false) (.bit false) ∧
    ∀ y, (i.cut l u).Correct i.Z (.optimal y) → i.box.Correct i.Z (.optimal y)) ∨
   ∃ w, v = .pair (.bit true) (.integerVector w) ∧
    ∀ y, (i.cut l u).Feasible i.Z y → i.box.Correct i.Z (.unbounded y w))

private theorem restore {v : Ω → Value}
    (unit : Fast E (fun _ ↦ Seed.seed true))
    (saved : Fast E v) (resume : ∀ i, (J i).Resume (l i) (u i) (v i))
    (ans : Solves E (fun i ↦ MaxReply {x | ((J i).cut (l i) (u i)).Feasible (J i).Z x}
      (J i).box.profit)) :
    Solves E (fun i ↦ Returns ((J i).box.Correct (J i).Z)) := by
  obtain ⟨y,hy,ok⟩ := ans
  have yes := Fast.sp unit unit fun D _ ↦ Run.yes D
  have no := Fast.sp unit unit fun D _ ↦ Run.no D
  refine StableBox.boxOptimizationOnWholeSpace_aux_program.tagged (A := fun i z ↦ ∃ x, z = .integerVector x ∧
      ((J i).cut (l i) (u i)).Correct (J i).Z (.optimal x))
    (B := fun i _ ↦ (J i).box.Correct (J i).Z .infeasible) hy ?_ ?_ ?_
  · intro i
    rcases ok i with ⟨empty,eq⟩ | ⟨x,hx,eq,best⟩
    · refine .inr ⟨_,eq,?_⟩
      intro x hx
      obtain ⟨z,hz⟩ := (resume i).1 ⟨x,hx⟩
      exact Set.notMem_empty z (empty ▸ (show z ∈ {x | ((J i).cut (l i) (u i)).Feasible
        (J i).Z x} from hz))
    · exact .inl ⟨_,eq,x,rfl,hx,best⟩
  · intro C z hz hz'
    choose x eq best using hz'
    let P := fun (i : Subtype C) (w : Value) ↦ ∃ d, w = .integerVector d ∧
      (J i.val).box.Correct (J i.val).Z (.unbounded (x i) d)
    refine StableBox.boxOptimizationOnWholeSpace_aux_program.tagged (A := P) (B := fun i _ ↦ (J i.val).box.Correct (J i.val).Z (.optimal (x i)))
      (saved.on C) ?_ ?_ ?_
    · intro i
      rcases (resume i.val).2 with ⟨he,optimal⟩ | ⟨w,he,dir⟩
      · exact .inr ⟨_,he,optimal _ (best i)⟩
      · exact .inl ⟨_,he,w,rfl,dir _ (best i).1⟩
    · intro H payload hp proof
      choose w hw dir using proof
      have bit := (yes.on C).on H
      exact ⟨_,bit.pair (bit.pair (((hz.congr eq).on H).pair (hp.congr hw))),
        fun i ↦ ⟨.unbounded _ _,rfl,dir i⟩⟩
    · intro H _ _ proof
      exact ⟨_,((yes.on C).on H).pair (((no.on C).on H).pair ((hz.congr eq).on H)),
        fun i ↦ ⟨.optimal _,rfl,proof i⟩⟩
  · intro C _ _ proof
    exact ⟨_,(no.pair no).on C,fun i ↦ ⟨.infeasible,rfl,proof i⟩⟩

private theorem solve (hD : 1 ≤ D) (hg : 1 ≤ g) (src : Fast E (fun i ↦ start (J i).input)) :
    Solves E (fun i ↦ Returns ((J i).box.Correct (J i).Z)) := by
  have unit := src.fst
  have yes := Fast.sp unit unit fun D _ ↦ Run.yes D
  have tail := src.snd.snd.snd
  have s := cols src
  have input : Fast E (fun i ↦ start ((J i).box.problemInput (.basis (J i).Φ))) :=
    unit.pair ((yes.pair (s.pair tail.fst)).pair tail.snd)
  have sz : Time E.N (fun i ↦ (J i).n + (J i).s) := by
    refine (src.snd.fst.fst.fit.1.add s.fit.1).mono fun i ↦ ?_
    simp only [Value.words]
    omega
  obtain ⟨program,d,e,run⟩ := narrowBoxes D g hD hg
  obtain ⟨y,hy,ok⟩ := input.call sz fun i ↦ run (J i).Z (.basis (J i).Φ) (J i).box
    (J i).basis (J i).high (J i).order
  refine StableBox.boxOptimizationOnWholeSpace_aux_program.tagged (A := fun i z ↦ ∃ l u : Fin (J i).n → ℤ, ∃ v,
      z = .pair (.pair (.integerVector l) (.integerVector u)) v ∧ l ≤ u ∧
      (∀ j, u j - l j ≤ ((J i).width : ℤ)) ∧ (J i).Resume l u v)
    (B := fun i _ ↦ (J i).box.Correct (J i).Z .infeasible) hy ?_ ?_ ?_
  · intro i
    rcases ok i with ⟨eq,infeasible⟩ | ⟨l,u,v,eq,le,_,_,bd,ex,reply⟩
    · exact .inr ⟨_,eq,infeasible⟩
    · refine .inl ⟨_,eq,l,u,v,rfl,le,bd,ex.mpr,?_⟩
      rcases reply with opt | ⟨w,he,_,_,_,_,dir⟩
      · exact .inl opt
      · exact .inr ⟨w,he,dir⟩
  · intro C z hz hz'
    choose l u v eq order width saved using hz'
    have data := hz.congr eq
    exact restore (J := fun i : Subtype C ↦ J i.val) (l := l) (u := u)
      (unit.on C) data.snd saved (finiteBox (J := fun i : Subtype C ↦ J i.val)
        (l := l) (u := u) hD hg (src.on C) data.fst.fst data.fst.snd order width)
  · intro C _ _ proof
    have no := Fast.sp unit unit fun D _ ↦ Run.no D
    exact ⟨_,(no.pair no).on C,fun i ↦ ⟨.infeasible,rfl,proof i⟩⟩

end Problem
end boxOptimizationOnTUBlocks_aux_Reduction
open boxOptimizationOnTUBlocks_aux_Reduction GroupConstrainedIP.Certificates in
private theorem boxOptimizationOnTUBlocks_aux_commonBound (D g h q : ℕ) (hD : 1 ≤ D)
    (hg : 1 ≤ g) :
    ∃ (program : Program) (d e : ℕ), ∀ {n s : ℕ} (S : TUBlocks n) (useKernel : Bool)
      (Z : RationalSpace (Fin n)) (Φ : Matrix (Fin n) (Fin s) ℤ) (B : Box n),
      S.System → S.Independent → S.linkGraph.PackingAtMost q →
      let R := S.space useKernel
      IntegralBasis Φ Z → Z ≤ R → finrank ℚ R - finrank ℚ Z ≤ h →
      μ R ≤ D → μ Z ≤ D → B.labels.m ≤ g →
      StrongRun program d e (n + S.m + S.v + S.t + s)
        (.pair S.input (.pair (.bit useKernel)
          (.pair (.integerMatrix Φ) (.pair B.boundMask B.input))))
        (Returns (B.Correct Z)) := by
  let Ω := Problem D g h q
  let src := fun i : Ω ↦ start i.input
  let E := make Problem.N src Problem.words
  have input : Fast E src := Fast.arg E rfl
  obtain ⟨v,⟨program,a,exec,calls,time,e,bits⟩,ok⟩ := Problem.solve (J := id) hD hg input
  obtain ⟨d,ht⟩ := time.bound
  refine ⟨program,d,e,?_⟩
  intro n s S useKernel Z Φ B hS hI hp R hΦ sub codim low high order
  let i : Ω := ⟨n,s,S,useKernel,Z,Φ,B,hS,hI,hp,hΦ,sub,codim,low,high,order⟩
  exact ⟨a i,v i,exec i,calls i,ht i,bits i (src i).width le_rfl,ok i⟩

/-- Theorem C (Section 3.4). In the row space or kernel R of a given independent
system with bounded unbalanced cycle packing, take a subspace Z of bounded
codimension given by an integral basis. At bounded μ for Z and bounded group
order, solve the labelled box problem on every translate of Z in deterministic
strongly polynomial time. Two-cycles count and there is no terminal arity bound. -/
theorem boxOptimizationOnTUBlocks (D g h q : ℕ) (hD : 1 ≤ D) (hg : 1 ≤ g) :
    ∃ (program : Program) (d e : ℕ), ∀ {n s : ℕ} (S : TUBlocks n) (useKernel : Bool)
      (Z : RationalSpace (Fin n)) (Φ : Matrix (Fin n) (Fin s) ℤ) (B : Box n),
      S.System → S.Independent → S.linkGraph.PackingAtMost q →
      let R := S.space useKernel
      IntegralBasis Φ Z → Z ≤ R → finrank ℚ R - finrank ℚ Z ≤ h →
      μ Z ≤ D → B.labels.m ≤ g →
      StrongRun program d e (n + S.m + S.v + S.t + s)
        (.pair S.input (.pair (.bit useKernel)
          (.pair (.integerMatrix Φ) (.pair B.boundMask B.input))))
        (Returns (B.Correct Z)) := by
  obtain ⟨program,d,e,run⟩ := boxOptimizationOnTUBlocks_aux_commonBound
    (max D (2^q)) g h q (hD.trans (le_max_left _ _)) hg
  refine ⟨program,d,e,?_⟩
  intro n s S useKernel Z Φ B hS hI hp R hΦ sub codim hZ order
  obtain ⟨eq,bound⟩ := StableBox.minorBoundOfSystem q S hS hp
  have hR : μ R ≤ 2^q := by
    unfold R TUBlocks.space
    split
    · exact bound
    · exact eq.trans_le bound
  exact run S useKernel Z Φ B hS hI hp hΦ sub codim
    (hR.trans (le_max_right _ _)) (hZ.trans (le_max_left _ _)) order

end GroupOptimization.DeltaModularIP
