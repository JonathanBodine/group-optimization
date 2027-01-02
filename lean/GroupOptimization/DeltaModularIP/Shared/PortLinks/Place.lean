import GroupOptimization.DeltaModularIP.Shared.Gain.ConeWidth
import GroupOptimization.DeltaModularIP.Shared.PortLinks.PortPolarity

/-! # Signed simple rows give allowed dart values -/

namespace GroupOptimization.DeltaModularIP.Shared.PortLinks

open Finset GroupOptimization.DeltaModularIP.Shared.Flow Gain.Reading
open Stable.Clause (Literal)
open Stable.Box (act)

variable {t : ℕ}

private theorem unit_abs (i : Literal (Fin t)) (k : Fin t) :
    |unit i k| = if k = i.1 then 1 else 0 := by
  by_cases h : k = i.1 <;> cases b : i.2 <;> simp [unit,act,h,b]

private theorem unit_mass (i : Literal (Fin t)) : mass (unit i) = 1 := by
  simp [mass,unit_abs]

theorem ternary :
    open Matrix Module Function in
    open scoped Classical in
    ∀ {t : ℕ} {x : Fin t → ℤ}, Simple x → mass x ≤ 2 ∧ ∀ i, |x i| ≤ 1 := by
  rintro t x (rfl | ⟨i,rfl⟩ | ⟨i,j,ne,rfl⟩)
  · simp [mass]
  · rw [unit_mass]
    exact ⟨by decide,fun k ↦ by rw [unit_abs]; split <;> decide⟩
  constructor
  · calc
      _ ≤ mass (unit i) + mass (unit j) := by
        rw [mass,mass,mass,← sum_add_distrib]
        exact sum_le_sum fun k _ ↦ abs_add_le _ _
      _ = 2 := by norm_num [unit_mass]
  intro k
  refine (abs_add_le (unit i k) (unit j k)).trans ?_
  rw [unit_abs,unit_abs]
  by_cases h : k = i.1
  · subst k
    simp [ne]
  simp [h]
  split <;> decide

/-- The second literal is reversed because a dart subtracts its head. -/
private theorem dart_value (i j : Literal (Fin t)) (ne : i.1 ≠ j.1) :
    (Dart.mk i (mate j) ne).val = unit i + unit j := by
  have rev : atom (mate j) = -unit j := by
    funext k
    by_cases h : k = j.1 <;> cases b : j.2 <;> simp [atom,mate,sgn,unit,act,h,b]
  change atom i - atom (mate j) = _
  rw [rev,sub_neg_eq_add]
  exact congrArg (· + unit j) (show atom i = unit i by
    funext k
    simp [atom,unit,sgn,act])

theorem allowedRows :
    open Matrix Module Function in
    open scoped Classical in
    ∀ {N t : ℕ} (A : Matrix (Fin N) (Fin t) ℤ), (∀ i, Simple (A i)) →
      ∀ z, Presents A z → Allowed (links A) z := by
  rintro N t A simple z (rfl | ⟨e,rfl⟩)
  · simp [Allowed,mass]
  have h := simple_signs A simple e
  refine ⟨(ternary h).1,fun two ↦ ?_⟩
  rcases h with zero | ⟨i,eq⟩ | ⟨i,j,ne,eq⟩
  · simp [zero,mass] at two
  · rw [eq,unit_mass] at two
    contradiction
  exact ⟨⟨i,mate j,ne⟩,⟨e,eq.trans (dart_value i j ne).symm⟩,(dart_value i j ne).trans eq.symm⟩

end GroupOptimization.DeltaModularIP.Shared.PortLinks

/-! # Constructing the local sites and signs for the expanded system -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PortLinks

open Finset Matrix Module Function
open GroupOptimization.DeltaModularIP.Shared.Flow Gain.Reading
open scoped Classical

open PortMinor Circuits

variable {I Y : Type} {E : I → Type} {p : I → ℕ} {t N : ℕ}
    {P : Parts E p t} {C : Matrix (Fin t) Y ℚ} {A : Matrix (Fin N) (Fin t) ℤ}
    {σ : ((I × Fin 3) ⊕ Y) → Fin N}

theorem expand_ok (h : shows P C A σ) :
    (expand P A σ).map (Int.castRingHom ℚ) = readingMat P C := by
  ext i (⟨j,k⟩|y)
  · have h0 : (P j).u i = (A (σ (.inl (j,0))) i : ℚ) := h i (.inl (j,0))
    have h1 : (P j).v i = (A (σ (.inl (j,1))) i : ℚ) := h i (.inl (j,1))
    simp [expand,readingMat,readings,inject,h0,h1]
  exact (h _ (.inr y)).symm

private theorem plus (h : shows P C A σ) (i : I) :
    A (σ (.inl (i,2))) = A (σ (.inl (i,0))) + A (σ (.inl (i,1))) := by
  funext j
  suffices (A (σ (.inl (i,2))) j : ℚ) = A (σ (.inl (i,0))) j + (A (σ (.inl (i,1))) j : ℚ) by
    exact_mod_cast this
  rw [← h,← h,← h]
  rfl

private def whereAt (σ : ((I × Fin 3) ⊕ Y) → Fin N)
    (b : I ⊕ Y) (j : Fin 3) : Fin N :=
  Sum.elim (fun i ↦ σ (.inl (i,j))) (fun y ↦ σ (.inr y)) b

theorem polarize :
    ∀ {t : ℕ} (x y : Fin t → ℤ), Simple x → Simple y → Simple (x+y) →
      ∃ (S : Finset (Fin t)) (η : Fin t → ℤ),
        S.card ≤ 3 ∧ Signs η ∧ place S η x ∧ place S η y ∧ place S η (x+y) := polarizeOf ternary

private theorem placement (h : shows P C A σ) (s : ∀ j, Simple (A j)) (b : I ⊕ Y) :
    ∃ (S : Finset (Fin t)) (η : Fin t → ℤ),
      S.card ≤ 3 ∧ Signs η ∧ ∀ j, place S η (A (whereAt σ b j)) := by
  cases b with
  | inr y =>
    have sum : Simple (A (σ (.inr y)) + 0) := by simpa using s (σ (.inr y))
    obtain ⟨S,η,small,sg,w,_⟩ := polarize _ 0 (s _) (.inl rfl) sum
    exact ⟨S,η,small,sg,fun _ ↦ w⟩
  | inl i =>
    have sum := s (σ (.inl (i,2)))
    rw [plus h] at sum
    obtain ⟨S,η,small,sg,w,x,y⟩ := polarize _ _ (s _) (s _) sum
    refine ⟨S,η,small,sg,fun j ↦ ?_⟩
    change place S η (A (σ (.inl (i,j))))
    fin_cases j
    · exact w
    · exact x
    exact (plus h i).symm ▸ y

private theorem shape {z : Fin t → ℤ} {b : I ⊕ Y}
    (signed : permits (Set.range fun j i ↦ (A (whereAt σ b j) i : ℚ)) (fun i ↦ (z i : ℚ)))
    {S η} (ok : ∀ j, place S η (A (whereAt σ b j))) : place S η z ∧ Presents A z := by
  rcases signed with h|⟨j,h⟩|⟨j,h⟩
  · have zero : z = 0 := funext fun i ↦ Int.cast_eq_zero.mp (congrFun h i)
    subst z
    exact ⟨⟨fun _ _ ↦ rfl,by simp⟩,.inl rfl⟩
  · have eq : A (whereAt σ b j) = z := funext fun i ↦ Int.cast_injective (α := ℚ) (congrFun h i)
    rw [← eq]
    exact ⟨ok j,.inr ⟨(_,true),rfl⟩⟩
  have eq : z = -A (whereAt σ b j) := by
    funext i
    have e : (A (whereAt σ b j) i : ℚ) = -(z i : ℚ) := congrFun h i
    change z i = -A (whereAt σ b j) i
    exact_mod_cast (show (z i : ℚ) = -(A (whereAt σ b j) i : ℚ) by rw [e,neg_neg])
  rw [eq]
  obtain ⟨support,balance⟩ := ok j
  refine ⟨⟨fun i hi ↦ by simp [support i hi],fun w ↦ ?_⟩,.inr ⟨(_,false),rfl⟩⟩
  rw [dotProduct_neg,balance (by simpa [mass] using w),neg_zero]

theorem realize :
    ∀ {I Y : Type} [Fintype Y] [Fintype I] [DecidableEq I] {E : I → Type} [∀ i, Fintype (E i)]
      {p : I → ℕ} {t N : ℕ} (P : Parts E p t) (C : Matrix (Fin t) Y ℚ)
      (A : Matrix (Fin N) (Fin t) ℤ) (σ : ((I × Fin 3) ⊕ Y) → Fin N),
      shows P C A σ → (∀ i, (P i).Good) → (∀ e, Simple (A e)) →
      (expand P A σ).map (Int.castRingHom ℚ) = readingMat P C ∧
        Nonempty (Local own (privateMat P Y) (expand P A σ) (links A)) := by
  intro I Y _ _ _ E _ p t N P C A σ h good simple
  choose S η small sg wherePlace using placement h simple
  refine ⟨expand_ok h,⟨⟨S,η,integralTU P good,?_,small,sg,?_⟩⟩⟩
  · intro z hz b
    rw [across] at hz ⊢
    intro i
    by_cases eq : Sum.inl i = b
    · simpa [show ∀ k : E i, own (Y := Y) (Sum.inl ⟨i,k⟩) = b from fun _ ↦ eq] using hz i
    refine Eq.trans (congrArg (fun w ↦ (P i).T *ᵥ w) ?_) (mulVec_zero _)
    exact funext fun _ ↦ ite_eq_right eq
  intro z hz b whereZ
  have localZ := localExport P C good z hz b whereZ
  let y := expand P A σ *ᵥ z
  have cast : (fun i ↦ (y i : ℚ)) = readingMat P C *ᵥ (fun j ↦ (z j : ℚ)) := by
    rw [← expand_ok h]
    exact funext ((Int.castRingHom ℚ).map_mulVec _ _)
  have ok : permits (Set.range fun j i ↦ (A (whereAt σ b j) i : ℚ)) (fun i ↦ (y i : ℚ)) := by
    rw [cast]
    cases b with
    | inl i =>
      refine permits.mono localZ ?_
      rintro _ ⟨j,rfl⟩
      exact ⟨j,funext fun k ↦ (h k (.inl (i,j))).symm⟩
    | inr u =>
      exact permits.mono localZ (Set.singleton_subset_iff.mpr ⟨0,funext fun k ↦ (h k (.inr u)).symm⟩)
  obtain ⟨zPlace,zLink⟩ := shape ok (wherePlace b)
  exact ⟨zPlace,allowedRows _ simple _ zLink⟩

end GroupOptimization.DeltaModularIP.Shared.PortLinks

end

/-! # Signed substitutions give the required private-block representation -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PortLinks

open Finset Matrix Module Function
open GroupOptimization.DeltaModularIP.Shared.Flow Gain.Reading
open scoped Classical

theorem represent :
    open Circuits PortMinor in
    ∀ {I Y : Type} [Fintype Y] [Fintype I] [DecidableEq I] {E : I → Type} [∀ i, Fintype (E i)]
      {p : I → ℕ} {t N : ℕ} (P : Parts E p t) (C : Matrix (Fin t) Y ℚ)
      (A : Matrix (Fin N) (Fin t) ℤ) (σ : ((I × Fin 3) ⊕ Y) → Fin N) {q n : ℕ} (d : Fin n ≃ Labels E Y),
      shows P C A σ → (∀ i, (P i).Good) → (∀ e, Simple (A e)) →
      Stable.Clause.Packing (physical A) q →
      WingFamily q n (Display.space ((expanded P C).submatrix id d)) := representOf realize number

end GroupOptimization.DeltaModularIP.Shared.PortLinks

end
