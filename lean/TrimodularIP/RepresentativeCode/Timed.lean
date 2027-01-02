import TrimodularIP.RepresentativeCode.Kernel

/-! # Theorem 1.2 on the integer machine -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.RepresentativeCode

open Matrix Finset Circuits Representatives Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

variable {m n p : ℕ} {M : Mat ℤ m n}


open GroupConstrainedIP.Certificates Program

structure Request extends Instance where
  c : Fractions n
  prices : 0 ≤ c.val
  cover : Covers (null T) p h (LP.toReal c.val) 1

namespace Request

variable (R : Request)

def W := LP.toReal R.c.val ⬝ᵥ LP.toReal R.x.val

theorem nonneg : 0 ≤ R.W := dotProduct_nonneg_of_nonneg
  (by rw [← LP.real_zero,LP.cast_le];exact R.prices)
  (by rw [← LP.real_zero,LP.cast_le];exact R.nn)

def src := R.input (.fractions R.c)

def ok := R.Returns R.W

theorem program {Ω : Type} {E : Env Ω} {Q : Ω → Request} (h : SP E (fun i ↦ (Q i).src)) :
    ∃ y, SP E y ∧ ∀ i, (Q i).ok (y i) := by
  obtain ⟨ha,hn⟩ := Instance.basisCode (R := fun i ↦ (Q i).toInstance)
    (aux := fun i ↦ .fractions (Q i).c) h
  obtain ⟨g,hg,he⟩ := timedRepresentative ha hn h.snd.fst h.snd.snd.fst
    h.snd.snd.snd.fst h.snd.snd.snd.snd (fun i ↦ (Q i).tuC) (fun i ↦ (Q i).modulus)
    (fun i ↦ (Q i).column_bound) (fun i ↦ (Q i).in_space) (fun i ↦ (Q i).nn)
    (fun i ↦ (Q i).prices) (fun i ↦ by rw [(Q i).space]; exact (Q i).cover)
  refine ⟨_,hg,fun i ↦ ⟨g i,rfl,?_,(he i).2⟩⟩
  rw [← (Q i).space]
  exact (he i).1

end Request

theorem timedKernelRepresentative :
    ∃ (q : ICode) (d e : ℕ), ∀ {m n : ℕ} (T : Mat ℤ m n) (p : ℕ)
      (h : Vec ℤ n) (x c : Fractions n),
      T.IsTotallyUnimodular → (p = 2 ∨ p = 3) →
      (∀ z, Circuits.Circuit (null T) z → |h ⬝ᵥ z| ≤ 3) →
      LP.toReal x.val ∈ null T → 0 ≤ x.val → 0 ≤ c.val →
      Covers (null T) p h (LP.toReal c.val) 1 →
      Runs q d e (m+n) (.pair (.integerMatrix T) (.pair (.idx p)
        (.pair (.integerVector h) (.pair (.fractions x) (.fractions c)))))
        (fun out ↦ ∃ g : Vec ℤ n, out = .integerVector g ∧
          (∀ v, realVec v ∈ null T → g ⬝ᵥ v ≡ h ⬝ᵥ v [ZMOD p]) ∧
          cost (realVec g) (LP.toReal x.val) ≤ 1170 * (LP.toReal c.val ⬝ᵥ LP.toReal x.val)) := by
  obtain ⟨q,d,e,run⟩ := Instance.finish (R := Request.toInstance)
    (aux := fun i ↦ .fractions i.c) (Instance.fractionWords (R := Request.toInstance) Request.c)
    Request.nonneg (fun π _ h ↦ Request.program (Q := π) h)
  refine ⟨q,d,e,?_⟩
  intro m n T p h x c ht hp hb hm hn hc hcov
  exact run ⟨⟨m,n,T,p,h,x,ht,hp,hb,hm,hn⟩,c,hc,hcov⟩

end GroupOptimization.TrimodularIP.RepresentativeCode
