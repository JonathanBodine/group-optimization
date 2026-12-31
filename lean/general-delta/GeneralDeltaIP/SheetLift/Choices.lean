import GeneralDeltaChallenges.SheetModel
import GeneralDeltaIP.SiteRestriction.Results
import GeneralDeltaIP.NullDirection.Results
import GeneralDeltaIP.Collective.Results

/-!
# Width or rank loss from a model on the interior support

We use the zero-residue words in the original gain coordinates. No
additional estimate comparing their lattice to a compressed lattice
is needed.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Gain

open Finset Matrix Module Cap
open scoped Classical

variable {N h r a d : ℕ} {T : Matrix (Fin h) (Fin N) ℤ} {W : Matrix (Fin r) (Fin N) ℤ}

theorem supported_null {M J : ℕ} {K : ℝ}
    (nul : ∀ {N h r : ℕ} (T : Matrix (Fin h) (Fin N) ℤ) (W : Matrix (Fin r) (Fin N) ℤ),
      ¬ Wide (sites T W univ J) K → ∀ p : ℕ, p.Prime →
        ∃ b : Fin r → ℤ, (∃ i, ¬ ((p : ℤ) ∣ b i)) ∧ NullValue T W (b ᵥ* W) M)
    (F : Finset (Fin N)) (narrow : ¬ Wide (sites T W F J) K) :
    ∃ b : Fin r → ℤ, b ≠ 0 ∧ ∀ x : Fin N → ℤ, On F x →
      (∀ i, x i = 0 ∨ x i = 1) → T *ᵥ x = 0 →
      (∀ j, (M : ℤ) ∣ (W *ᵥ x) j) → b ⬝ᵥ (W *ᵥ x) = 0 := by
  rw [sites_restrict T W F _ rfl J] at narrow
  obtain ⟨b,⟨i,odd⟩,kill⟩ := nul _ _ narrow 2 Nat.prime_two
  refine ⟨b, fun e ↦ odd (by rw [e]; exact dvd_zero _), ?_⟩
  intro x hx box ker dv
  have val := kill (x ∘ F.orderEmbOfFin rfl) (fun j ↦ box _) ((restrict_int T hx).trans ker)
    (by rw [restrict_int W hx]; exact dv)
  rwa [← dotProduct_mulVec,restrict_int W hx] at val

theorem HasSheets.choices {P Q : Family} (cover : HasSheets P Q d)
    (support : ModelSupport) (pins : ModelPins) (hd : 0 < d) (a : ℕ) :
    ∃ C, 0 < C ∧ LiftChoices P Q a d C := by
  obtain ⟨l,H,c,give⟩ := cover
  refine ⟨(l+1)*H+1,by omega,?_⟩
  intro J hJ K hK
  obtain ⟨M,hM,nul⟩ := nullDirection J hJ K hK
  obtain ⟨k,applyPins⟩ := pins (a+1) d l H M hd hM
  refine ⟨c+k,?_⟩
  intro N h T W frame fit F face
  rcases give T fit F face with ⟨S,sz,eq⟩ | model
  · exact Or.inl ⟨S,by omega,eq⟩
  let D := Classical.choice model
  right
  by_cases wide : Wide (sites T W F J) K
  · exact Or.inr ⟨support T F D,wide⟩
  obtain ⟨b,nb,kill⟩ := supported_null nul F wide
  obtain ⟨S,sz,ann⟩ := applyPins T W frame F D b kill
  exact Or.inl ⟨S,by omega,Nat.le_of_lt_succ (collectiveLoss T W _ b nb ann)⟩

end GroupOptimization.GeneralDeltaIP.Gain
