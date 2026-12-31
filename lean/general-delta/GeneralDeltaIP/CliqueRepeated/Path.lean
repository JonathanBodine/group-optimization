import GeneralDeltaChallenges.CliquePoints

/-! # Independent readings on a path and an extra disjoint direction -/

namespace GroupOptimization.GeneralDeltaIP.Clique.Translates

open Finset Matrix Function

variable {m : ℕ}

theorem prefixes (v : Fin m → ZMod 2) :
    ∃ f : Fin (m+1) → ZMod 2, ∀ i : Fin m, f i.castSucc + f i.succ = v i := by
  let g : ℕ → ZMod 2 := extend Fin.val v 0
  refine ⟨fun j ↦ ∑ k ∈ range j.val, g k,fun i ↦ ?_⟩
  have h : g i.val = v i := Fin.val_injective.extend_apply _ _ _
  simp only [Fin.val_castSucc,Fin.val_succ,sum_range_succ,h,← add_assoc,
    CharTwo.add_self_eq_zero,zero_add]

theorem telescope (u : Fin (m+1) → ZMod 2) :
    u 0 + u (Fin.last m) = ∑ i : Fin m, (u i.castSucc + u i.succ) := by
  have h := (Fin.sum_univ_castSucc u).symm.trans (Fin.sum_univ_succ u)
  rw [sum_add_distrib]
  generalize (∑ i : Fin m, u i.castSucc) = a at h ⊢
  generalize (∑ i : Fin m, u i.succ) = b at h ⊢
  exact (by decide : ∀ a b c d : ZMod 2, a + d = c + b → c + d = a + b)
    _ _ _ _ h

variable {M ι : Type} [Fintype M] [DecidableEq M]
    {U : Submodule (ZMod 2) (ι → ZMod 2)} {A : Matrix M ι (ZMod 2)}
    {z : M → ZMod 2} {p : Fin (m+1) → M}

theorem assign (inj : Injective p) (zero : ∀ i, z (p i) = 0) (nz : z ≠ 0)
    (u : ZMod 2) (v : Fin m → ZMod 2) :
    ∃ w : M → ZMod 2, w ⬝ᵥ z = u ∧ ∀ i : Fin m,
      w (p i.castSucc) + w (p i.succ) = v i := by
  obtain ⟨f,hf⟩ := prefixes v
  obtain ⟨c,hc⟩ := Function.ne_iff.mp nz
  change z c ≠ 0 at hc
  let y := extend p f 0
  let w := y + Pi.single c ((u - y ⬝ᵥ z) / z c)
  have val (i) : w (p i) = f i := by
    have ne : p i ≠ c := fun h ↦ hc (h ▸ zero i)
    simpa [w,ne] using (show y (p i) = f i from inj.extend_apply f 0 i)
  refine ⟨w,?_,fun i ↦ by rw [val,val,hf]⟩
  unfold w
  rw [add_dotProduct,single_dotProduct,div_mul_cancel₀ _ hc]
  abel

def unitAt (i : M) : M → ZMod 2 := Pi.single i 1

theorem chart (showing : Shows U A) (inj : Injective p) (zero : ∀ i, z (p i) = 0)
    (nz : z ≠ 0) {a x : ι} {r q : Fin m → ι}
    (ha : A.col a = z) (hx : A.col x = unitAt (p 0) + unitAt (p (Fin.last m)))
    (hr : ∀ i, A.col (r i) = unitAt (p i.castSucc) + unitAt (p i.succ))
    (hq : ∀ i, A.col (q i) = A.col (r i) + z) :
    StarChart U a x r q := by
  refine ⟨?_,?_,0,?_⟩
  · intro u v
    obtain ⟨w,hu,hv⟩ := assign inj zero nz u v
    refine ⟨fun j ↦ w ⬝ᵥ A.col j,(showing _).mpr ⟨w,fun _ ↦ rfl⟩,?_,?_⟩
    · simpa only [ha] using hu
    simpa only [hr,unitAt,dotProduct_add,dotProduct_single,mul_one] using hv
  · intro y hy i
    obtain ⟨w,hw⟩ := (showing y).mp hy
    rw [hw,hw,hw,hq,ha,dotProduct_add,add_comm]
  intro y hy
  obtain ⟨w,hw⟩ := (showing y).mp hy
  simp only [hw,hx,hr,unitAt,dotProduct_add,dotProduct_single,mul_one,zero_mul,zero_add]
  exact telescope (w ∘ p)

end GroupOptimization.GeneralDeltaIP.Clique.Translates
