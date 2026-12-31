import GeneralDeltaIP.FlowEquality.Specialize
import GeneralDeltaIP.FlowEquality.Border
import GeneralDeltaIP.FlowEquality.WickCompare

/-! # A missing gain forces a collision between two boundary kernels -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Equality

open Matrix Finset Wick
open scoped Classical

variable {V I G : Type} [AddCommGroup G] {w : ℕ}

@[simp] theorem char_zero (V I : Type) (j : AddChar G ℂ) :
    char V I j 0 = 1 := by simp [char]

@[simp] theorem char_one (V I : Type) (g : G) :
    char V I 1 g = 1 := by simp [char]

theorem char_add (V I : Type) (j : AddChar G ℂ) (a b : G) :
    char V I j (a+b) = char V I j a * char V I j b := by
  simp [char,AddChar.map_add_eq_mul]

theorem char_ne (V I : Type) (j : AddChar G ℂ) (a : G) :
    char V I j a ≠ 0 :=
  left_ne_zero_of_mul (show char V I j a * char V I j (-a) ≠ 0 from by
    rw [← char_add,add_neg_cancel,char_zero]; exact one_ne_zero)

theorem baseline (γ : I → G) (j : AddChar G ℂ) (v : V) :
    twist γ j (.inr v) = 1 := j.map_zero_eq_one

variable [Fintype G] (f : I → Dart V) (γ : I → G) (τ : Terminals V w)

private lemma plug_kill (u : Probe w (Fn V I)) (x : State V) (a : AddChar G ℂ → Fn V I)
    (z : Bond f γ τ (.inl u) (.inr x) 0 → ∑ j, a j * char V I j 0 = 0) :
    (∑ j, a j) * plugs τ u x = 0 := by
  by_cases e : ∃ i, x = hole τ (u.1,i)
  · obtain ⟨i,rfl⟩ := e
    have zero := z (.hole u.1 u.2 i)
    simp only [char_zero,mul_one] at zero
    rw [zero,zero_mul]
  push Not at e
  simp [plugs,Finset.sum_apply,e]

variable [Fintype V] [Fintype I]

private theorem eval : Evaluation (char V I (G := G))
    (fun j ↦ border (generic f (twist γ j)) (plugs τ)) (Bond f γ τ) := by
  refine ⟨?_,char_add V I,char_zero V I⟩
  intro x y a nz
  by_contra fail
  push Not at fail
  apply nz
  cases x with
  | inl u =>
    cases y with
    | inl v => simp [border]
    | inr y =>
      simp only [border,mul_neg,sum_neg_distrib,← sum_mul]
      rw [plug_kill f γ τ u y a (fail 0),neg_zero]
  | inr x =>
    cases y with
    | inl u =>
      simp only [border,← sum_mul]
      exact plug_kill f γ τ u x a (fun h ↦ fail 0 h.flip)
    | inr y =>
      simp only [border,generic_eq,adjacency,Matrix.sum_apply,Finset.mul_sum]
      rw [sum_comm]
      refine sum_eq_zero fun e _ ↦ ?_
      let X := algebraMap (Pol V I) (Fn V I) (MvPolynomial.X e)
      have bond : Bond (K := Fn V I) f γ τ (.inr (leftEnd f e)) (.inr (rightEnd f e))
          (charge γ e) := by
        cases e with
        | inl i => exact .step i
        | inr v => exact .stay (v,true)
      have kill (h : Bond (K := Fn V I) f γ τ (.inr x) (.inr y) (charge γ e)) :
          ∑ j, a j * (X * char V I j (charge γ e)) = 0 := by
        simp_rw [mul_left_comm (a _) X]
        rw [← Finset.mul_sum,fail _ h,mul_zero]
      simp only [alt,of_apply,map_mul,mul_sub,sum_sub_distrib]
      apply sub_eq_zero.mpr
      trans (0 : Fn V I)
      · by_cases t : leftEnd f e = x ∧ rightEnd f e = y
        · simp only [t, and_self,ite_true]
          exact kill (t.1 ▸ t.2 ▸ bond)
        simp [t]
      · symm
        by_cases t : leftEnd f e = y ∧ rightEnd f e = x
        · simp only [t,and_self,ite_true]
          exact kill (t.1 ▸ t.2 ▸ bond.flip)
        simp [t]

omit [Fintype G] in
private theorem law {K : Type} [Field K] [CharZero K] (T : Matrix (State V) (State V) K)
    (sk : Tᵀ = -T) (u : IsUnit T.det) (L : List V) (all : ∀ v, v ∈ L)
    (M : List (Probe w K)) :
    pf (border T (plugs τ)) (M.map Sum.inl ++ (states L).map Sum.inr) =
      pf (block (T⁻¹.submatrix (hole τ) (hole τ))) M *
      pf (border T (plugs τ)) ((states L).map Sum.inr) := by
  rw [borderSchur T (plugs τ) (states L) sk u (fun x ↦ (states_mem _ _).mpr (all _)) M,
    pf_map Sum.inr]
  simp only [plug_block,border]

theorem missingComparison : MissingComparison := by
  intro V I G _ _ _ _ w h f γ τ H size sub missing
  obtain ⟨a,ha,absent⟩ := missing
  let L := (univ : Finset V).toList
  have nd : L.Nodup := nodup_toList _
  refine Wick.compare (eval f γ τ) ?_ 1 (char_one V I) H a ha
    ((states L).map Sum.inr) Sum.inl (fun j ↦ block (response f γ τ j)) Prod.fst h
    (by rwa [AddChar.card_eq]) ?_ ?_ ?_
  · intro g ne
    simp [char,← map_sum,AddChar.sum_apply_eq_ite,ne]
  · rw [pf_map]
    exact generic_pf f _ (baseline γ _) L nd
  · exact fun j ↦ law τ _ (generic_skew f (twist γ j)) (generic_unit f _ (baseline γ j)) L (by simp [L])
  · intro M ok len g wit
    have word := matchPort f γ τ L M g nd ok len wit
    exact ⟨sub g word,fun eq ↦ absent (eq ▸ word)⟩

end GroupOptimization.GeneralDeltaIP.Flow.Equality
