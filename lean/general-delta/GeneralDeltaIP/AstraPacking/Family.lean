import GeneralDeltaIP.AstraPacking.Edge
import GeneralDeltaIP.LayoutReduction.Results

/-! # Lifting a marked packing to a packing of marked coupled atoms -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraPacking.Word
open Matrix Finset Gain
open scoped Classical

variable {N h n e b l : ℕ} {G : Type} [AddCommGroup G]
  {T : Matrix (Fin h) (Fin N) ℤ}
open Packing GroupConstrainedIP
variable {D : Arena N n e} {I : Type} [Fintype I] {w : I → ℝ}
  {γ : (Fin N → ℤ) →+ G} {H : AddSubgroup G} {x : I → Fin n → ℤ} {k J : ℕ}

theorem model (tu : T.IsTotallyUnimodular) (pos : 0 < N) :
    ∃ (n e b l : ℕ) (D : Arena N n e) (_ : Layout D b l),
      D.c = 0 ∧ Coupled T D.E D.π := by
  obtain ⟨b,l,S,tree⟩ := signedModels T pos tu
  obtain ⟨n,e,E,ρ,J,extn⟩ := signedExtension T S tree
  obtain ⟨home,own⟩ := exists_home tree.valid
  let D : Arena N n e := ⟨E,extn.coupled.tu,extn.coupled.full,ρ ∘ Sum.inl,0,0⟩
  refine ⟨n,e,b,l,D,⟨S,tree.valid,home,own,ρ,rfl,J,extn.auxiliary,1,
    fun _ ↦ by simp,fun _ _ ↦ rfl,?_⟩,rfl,extn.coupled⟩
  intro u
  rw [one_mul]
  exact extn.int u

structure Family (D : Arena N n e) (γ : (Fin N → ℤ) →+ G) (H : AddSubgroup G)
    (x : I → Fin n → ℤ) (w : I → ℝ) : Prop where
  work : ∀ i, D.Work univ (x i)
  atom : ∀ i, Atom D.E (x i)
  mark : ∀ i, γ (x i ∘ D.π) ∉ H
  nn : ∀ i, 0 ≤ w i
  load : ∀ a, ∑ i, w i * (x i (D.π a) : ℝ) ≤ 1

theorem Family.bits (f : Family D γ H x w) (i j) : x i (D.π j) = 0 ∨ x i (D.π j) = 1 := by
  have := (f.work i).pos j
  have := abs_le.mp ((f.atom i).unit (D.π j))
  omega

theorem markedAtom (couple : Coupled T D.E D.π) {u} (bin : BinaryKernel T u)
    (mark : γ u ∉ H) :
    ∃ y, D.Work univ y ∧ Atom D.E y ∧ γ (y ∘ D.π) ∉ H ∧ ∀ j, y (D.π j) ≤ u j := by
  obtain ⟨v,ker,proj⟩ := couple.up (realGain u) (by rw [real_image,bin.1]; ext; simp [realGain])
  obtain ⟨z,hz,close⟩ := round_kernel D.tu D.full v ker
  have eq (i) : z (D.π i) = u i := by
    have he : v (D.π i) = (u i : ℝ) := congrFun proj i
    have c := close (D.π i)
    rw [he] at c
    have h : |u i - z (D.π i)| < 1 := by exact_mod_cast c
    have := abs_lt.mp h
    omega
  obtain ⟨m,f,atoms,total,_,fit⟩ := atomization D.E D.tu z hz
  have sum : ∑ i, f i ∘ D.π = u := by
    ext i
    simp [Finset.sum_apply,total,eq]
  have nz : ∃ i, γ (f i ∘ D.π) ∉ H := by
    by_contra! bad
    apply mark
    rw [← sum,map_sum]
    exact H.sum_mem (fun i _ ↦ bad i)
  obtain ⟨i,hi⟩ := nz
  have le (j) : 0 ≤ f i (D.π j) ∧ f i (D.π j) ≤ u j := by
    have hh := fit i (D.π j)
    rw [eq] at hh
    have pos : 0 ≤ u j := by rcases bin.2 j with h|h <;> simp [h]
    simpa [min_eq_left pos, max_eq_right pos] using hh
  exact ⟨f i, ⟨(atoms i).ker,fun _ h ↦ (h (mem_univ _)).elim,fun j ↦ (le j).1⟩,
    atoms i,hi,fun j ↦ (le j).2⟩

theorem liftFamily (couple : Coupled T D.E D.π) (u : I → Fin N → ℤ)
    (ok : ∀ i, BinaryKernel T (u i) ∧ γ (u i) ∉ H)
    (nn : ∀ i, 0 ≤ w i) (load : ∀ j, ∑ i, w i * (u i j : ℝ) ≤ 1) :
    ∃ x, Family D γ H x w := by
  choose x work atom mark le using fun i ↦ markedAtom (γ := γ) couple (ok i).1 (ok i).2
  exact ⟨x,work,atom,mark,nn,fun j ↦ (sum_le_sum fun i _ ↦
    mul_le_mul_of_nonneg_left (Int.cast_le.mpr (le i j)) (nn i)).trans (load j)⟩

end GroupOptimization.GeneralDeltaIP.AstraPacking.Word
