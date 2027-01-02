import GroupOptimization.DeltaModularIP.Shared.IntegerProgramming.Gap

/-! # Saturation and a unit full minor after recombination -/

namespace GroupOptimization.DeltaModularIP.Shared.Panel

open Module Matrix Saturation Replication Schur

variable {X Y : Type} {t : ℕ} (P : Panel X t) (Q : Panel Y t)

theorem dim_private [Fintype X] : finrank (ZMod 2) P.side.privateSpace = P.p := by
  have h : LinearIndependent ℚ P.A.row := by
    apply LinearIndependent.of_comp (read ℚ P.I)
    exact linearIndependent_rows_of_det_ne_zero
      (A := P.A.submatrix id P.I) (by rw [P.pivot, det_one]; exact one_ne_zero)
  rw [P.section_eq,finrank_modTwo,Display.space,finrank_span_eq_card h,Fintype.card_fin]

/-- Private words and shared lifts already account for all the dimension.
In particular the exterior need not have a display with an identity block. -/
theorem modTwo_join [Fintype X] [Fintype Y] :
    modTwo (P.join Q) = Trace.glue P.side Q.side := by
  symm
  refine Submodule.eq_of_le_of_finrank_le (P.glue_le_modTwo Q) ?_
  rw [Trace.finrank_glue,dim_private,dim_private,finrank_modTwo,join,Display.space,
    ← rank_eq_finrank_span_row]
  have := (P.matrix Q).rank_le_card_height
  simp only [Fintype.card_sum,Fintype.card_fin] at this
  rw [Nat.card_eq_fintype_card,Fintype.card_fin]
  omega

/-- In the exterior columns on the public and private pivots, only the
lower-left block can differ from the identity matrix. -/
theorem exterior_minor (H : Fin t → Y) (hH : Q.B.submatrix id H = 1) :
    ((fromRows Q.B Q.A).submatrix id (Sum.elim H Q.I)).det = 1 := by
  have he : (fromRows Q.B Q.A).submatrix id (Sum.elim H Q.I) =
      fromBlocks (Q.B.submatrix id H) (Q.B.submatrix id Q.I)
        (Q.A.submatrix id H) (Q.A.submatrix id Q.I) := by
    ext (i | i) (j | j) <;> rfl
  rw [he,Q.pivot,Q.clear,hH,det_fromBlocks_zero₁₂,det_one,det_one,one_mul]

theorem unit_minor (h : Q.Exterior) : 1 ∈ magnitudes (P.matrix Q) := by
  obtain ⟨H,hH⟩ := h
  refine ⟨one_ne_zero,Sum.elim (Sum.inl ∘ P.I) (Sum.inr ∘ Sum.elim H Q.I),?_⟩
  rw [matrix,det_block _ _ _ _ _ (by rw [P.pivot,det_one]; exact one_ne_zero),
    P.pivot,det_one,one_mul]
  change |((fromRows Q.B Q.A).submatrix id (Sum.elim H Q.I)).det| = 1
  rw [exterior_minor Q H hH,abs_one]

/-- The binary projections retain all parameters after recombination.
When the exterior supplies a pivot the rational display has a unit minor. -/
theorem recombination :
    ∀ {X Y : Type} [Fintype X] [Fintype Y] {t : ℕ} (P : Panel X t) (Q : Panel Y t),
      modTwo (P.join Q) = Trace.glue P.side Q.side ∧
        (Q.Exterior → 1 ∈ Schur.magnitudes (P.matrix Q)) :=
  fun P Q ↦ ⟨P.modTwo_join Q,P.unit_minor Q⟩

end GroupOptimization.DeltaModularIP.Shared.Panel

/-! # Bounded public records of a private panel

Each nonzero coordinate left by eliminating a private basis occurs in
absolute value as a full minor of the joined display. This bounds the
set of possible records independently of the private rank or label set
in the finite replacement argument.
-/

set_option autoImplicit false

namespace GroupOptimization.DeltaModularIP.Shared.Panel

variable {X : Type} {t : ℕ}

def Bounded (P : Panel X t) (D : ℕ) : Prop :=
  Schur.unitFull P.A ∧ ∀ S ∈ Schur.records P.A P.B, ∀ v ∈ S, ∀ i,
    v i ≠ 0 → |v i| ∈ Display.ratio D

end GroupOptimization.DeltaModularIP.Shared.Panel

/-! # Reading a residual coordinate with one pivot replacement

Choose the exterior public and private pivots, replacing the public
pivot at the requested position by one column from the other panel.
After the private Schur step the upper-right block is zero, and the
upper-left block is the identity with a single replaced column.
-/

set_option autoImplicit false

namespace GroupOptimization.DeltaModularIP.Shared.Panel

open Matrix Schur

variable {X Y : Type} {t : ℕ} (P : Panel X t) (Q : Panel Y t)

theorem residual_minor (he : Q.Exterior) (I : Fin P.p → X)
    (hI : (P.A.submatrix id I).det ≠ 0) (x : X) (i : Fin t) :
    ∃ f : Fin P.p ⊕ (Fin t ⊕ Fin Q.p) → X ⊕ Y,
      ((P.matrix Q).submatrix id f).det =
        (P.A.submatrix id I).det * residual P.A P.B I i x := by
  obtain ⟨H, hH⟩ := he
  let R := residual P.A P.B I
  let g : Fin t → X ⊕ Y := fun j => if j = i then .inl x else .inr (H j)
  let f := Sum.elim g (Sum.inr ∘ Q.I)
  let N := remaining P.A P.B (fromRows Q.B Q.A) I
  have heq : N.submatrix id f =
      fromBlocks ((1 : Matrix (Fin t) (Fin t) ℚ).updateCol i (R.col x)) 0
        (N.submatrix Sum.inr g) (1 : Matrix (Fin Q.p) (Fin Q.p) ℚ) := by
    ext (k | k) (j | j)
    · rw [fromBlocks_apply₁₁, updateCol_apply]
      by_cases hj : j = i
      · simp [f, g, hj, N, remaining, R]
      · rw [ite_eq_right hj, ← hH]
        simp [f, g, hj, N, remaining]
    · exact congrArg (fun M => M k j) Q.clear
    · rfl
    · exact congrArg (fun M => M k j) Q.pivot
  refine ⟨Sum.elim (Sum.inl ∘ I) f, ?_⟩
  rw [matrix, det_block _ _ _ _ _ hI, heq, det_fromBlocks_zero₁₂, det_one, mul_one,
    ← cramer_apply, cramer_one]
  rfl

end GroupOptimization.DeltaModularIP.Shared.Panel

/-! # Bounding the records uniformly in the size of the wing -/

set_option autoImplicit false

namespace GroupOptimization.DeltaModularIP.Shared.Panel

open Matrix Schur

variable {X Y : Type} {t : ℕ}

theorem bounded [Fintype X] [Fintype Y] (P : Panel X t) (Q : Panel Y t) {D : ℕ}
    (he : Q.Exterior) (hA : Cap.AtMost (Display.space P.A) 1)
    (hd : Cap.AtMost (P.join Q) D) : P.Bounded D := by
  have h1 : 1 ∈ magnitudes P.A := ⟨one_ne_zero, P.I, by rw [P.pivot, det_one, abs_one]⟩
  have hu := Display.unitFull_of_cap_one h1 hA
  refine ⟨hu, ?_⟩
  rintro _ ⟨I, hI, rfl⟩ _ ⟨x, rfl⟩ i hi
  obtain ⟨f, hf⟩ := P.residual_minor Q he I hI x i
  apply Display.magnitudes_subset_ratio (P.unit_minor Q he) hd
  refine ⟨abs_ne_zero.mpr hi, f, ?_⟩
  rw [hf, abs_mul, hu I hI, one_mul]
  rfl

/-- Two powersets suffice after bounding the coordinates of each vector.
The row and column counts of the private block never enter this bound. -/
theorem bounded_records (D t : ℕ) :
    {R : Set (Set (Fin t → ℚ)) | ∃ (X : Type) (P : Panel X t),
      P.Bounded D ∧ Schur.records P.A P.B = R}.Finite := by
  let K : Set ℚ := insert 0 (Display.ratio D ∪ Neg.neg '' Display.ratio D)
  have hk : K.Finite :=
    ((Display.ratio_finite D).union ((Display.ratio_finite D).image Neg.neg)).insert 0
  have hf : (Set.univ.pi (fun _ : Fin t => K)).Finite := Set.Finite.pi fun _ => hk
  refine hf.powerset.powerset.subset ?_
  rintro _ ⟨X, P, hP, rfl⟩ S hS v hv i _
  by_cases hz : v i = 0
  · exact Or.inl hz
  have h := hP.2 S hS v hv i hz
  apply Or.inr
  rcases le_total 0 (v i) with hpos | hneg
  · exact Or.inl (abs_of_nonneg hpos ▸ h)
  · exact Or.inr ⟨|v i|, h, by rw [abs_of_nonpos hneg, neg_neg]⟩

end GroupOptimization.DeltaModularIP.Shared.Panel

/-! # Finite comparison profiles for a panel

In the replacement argument, the private rank and
label type may vary. Each profile records the panel itself through its
residual columns, and a set of comparison data at each allowed trace rank.
-/

set_option autoImplicit false

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Panel

abbrev Determinants (t : ℕ) := Set (Set (Fin t → ℚ))

abbrev Datum (t b : ℕ) :=
  ℕ × Determinants b × Submodule (ZMod 2) ((Fin t → ZMod 2) × (Fin b → ZMod 2))

variable {X : Type} {t b : ℕ}

def datum (P : Panel X t) (R : Panel X b) : Datum t b :=
  (Binary.codimSum P.side.privateSpace R.side.privateSpace,
    Schur.records R.A R.B, Trace.pairs P.side R.side)

def candidates (P : Panel X t) (b : ℕ) : Set (Datum t b) :=
  {d | ∃ R : Panel X b, R.Bounded 1 ∧
    Binary.codimSum P.side.privateSpace R.side.privateSpace ≤ t ∧ P.datum R = d}

abbrev Profile (t : ℕ) :=
  Determinants t × (∀ b : Fin (4 * t + 1), Set (Datum t b.val))

def profile (P : Panel X t) : Profile t :=
  (Schur.records P.A P.B, fun b ↦ P.candidates b.val)

end GroupOptimization.DeltaModularIP.Shared.Panel

end

/-! # Finitely many profiles at fixed cap and trace rank

The comparison cost is at most the input trace rank. The comparison
records have bound one, and the trace pairs form a subspace of a fixed
finite binary space. These bounds hold across all choices of labels.
-/

set_option autoImplicit false

namespace GroupOptimization.DeltaModularIP.Shared.Panel

theorem datum_finite (t b : ℕ) :
    {d : Datum t b | ∃ (X : Type) (P : Panel X t), d ∈ P.candidates b}.Finite := by
  have h : (Set.univ :
      Set (Submodule (ZMod 2) ((Fin t → ZMod 2) × (Fin b → ZMod 2)))).Finite :=
    Set.finite_univ
  refine ((Set.finite_Iic t).prod ((bounded_records 1 b).prod h)).subset ?_
  rintro _ ⟨X,P,R,hR,hcost,rfl⟩
  exact ⟨hcost,⟨X,R,hR,rfl⟩,Set.mem_univ _⟩

theorem profile_finite (D t : ℕ) :
    {r : Profile t | ∃ (X : Type) (P : Panel X t), P.Bounded D ∧ P.profile = r}.Finite := by
  have hf := Set.Finite.pi (fun b : Fin (4 * t + 1) ↦ (datum_finite t b.val).powerset)
  refine ((bounded_records D t).prod hf).subset ?_
  rintro _ ⟨X,P,hP,rfl⟩
  exact ⟨⟨X,P,hP,rfl⟩,fun _ _ _ hd ↦ ⟨X,P,hd⟩⟩

end GroupOptimization.DeltaModularIP.Shared.Panel

/-! # Small representatives at fixed cap

Take the minimum size among finite realizations with a regular projection,
then bound these minima on the finite set of profiles. This is an existence
argument and does not require a procedure for finding the representatives.
-/

set_option autoImplicit false

namespace GroupOptimization.DeltaModularIP.Shared.Panel

theorem representatives :
    ∀ D t : ℕ, ∃ n : ℕ, ∀ {X : Type} [Fintype X] (P : Panel X t),
      P.Bounded D → Binary.Regular P.side.space →
      ∃ (X' : Type) (_ : Fintype X') (P' : Panel X' t),
        P'.Bounded D ∧ Binary.Regular P'.side.space ∧ P'.profile = P.profile ∧ Nat.card X' ≤ n := by
  intro D t
  let sizes (r : Profile t) : Set ℕ :=
    {n | ∃ (X : Type) (_ : Fintype X) (P : Panel X t),
      P.Bounded D ∧ Binary.Regular P.side.space ∧ P.profile = r ∧ Nat.card X = n}
  obtain ⟨n,hn⟩ := ((profile_finite D t).image (fun r ↦ sInf (sizes r))).bddAbove
  refine ⟨n,?_⟩
  intro X inst P hp hr
  have hs : (sizes P.profile).Nonempty := ⟨_,X,inst,P,hp,hr,rfl,rfl⟩
  obtain ⟨Y,i,Q,hq,hreg,he,hsz⟩ := Nat.sInf_mem hs
  exact ⟨Y,i,Q,hq,hreg,he,hsz.trans_le (hn ⟨_,⟨X,P,hp,rfl⟩,rfl⟩)⟩

/-- A single positive nondecreasing bound at fixed cap, valid for every
trace rank including zero. -/
theorem uniform_representatives (D : ℕ) :
    ∃ g : ℕ → ℕ, Monotone g ∧ (∀ t, 0 < g t) ∧
      ∀ (t : ℕ) {X : Type} [Fintype X] (P : Panel X t),
        P.Bounded D → Binary.Regular P.side.space →
        ∃ (X' : Type) (_ : Fintype X') (P' : Panel X' t),
          P'.Bounded D ∧ Binary.Regular P'.side.space ∧ P'.profile = P.profile ∧
          Nat.card X' ≤ g t := by
  choose n hn using representatives D
  refine ⟨fun t ↦ (Finset.range (t+1)).sup n + 1,?_,fun _ ↦ Nat.succ_pos _,?_⟩
  · intro i j hij
    exact Nat.succ_le_succ (Finset.sup_mono (Finset.range_mono (Nat.succ_le_succ hij)))
  intro t X _ P hp hr
  obtain ⟨Y,i,Q,hq,hreg,he,hsz⟩ := hn t P hp hr
  have ht : n t ≤ (Finset.range (t+1)).sup n :=
    Finset.le_sup (f := n) (Finset.mem_range.mpr (Nat.lt_succ_self t))
  exact ⟨Y,i,Q,hq,hreg,he,hsz.trans (ht.trans (Nat.le_succ _))⟩

end GroupOptimization.DeltaModularIP.Shared.Panel
