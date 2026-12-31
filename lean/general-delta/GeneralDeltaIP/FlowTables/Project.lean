import GeneralDeltaChallenges.FlowTables

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow

open Finset Matrix GroupSFM GroupSFM.Machine GroupConstrainedIP
open FlowPrivate Terminals ResiduePatterns
open scoped Classical

namespace Wire


variable {t : ℕ} {G : Type} [AddCommGroup G] (P : Path t)

def live (i : Fin 3) := ∀ j, P j = P i → i ≤ j

def bin (i j : Fin 3) := live P i ∧ P j = P i

theorem rep (j : Fin 3) : ∃! i, bin P i j := by
  let s := univ.filter fun i ↦ P i = P j
  have mem (i) : i ∈ s ↔ P i = P j := by simp [s]
  have hs : s.Nonempty := ⟨j,(mem j).mpr rfl⟩
  have eq := (mem _).mp (min'_mem s hs)
  refine ⟨s.min' hs, ⟨fun i e ↦ min'_le s i ((mem _).mpr (e.trans eq)),eq.symm⟩,
    fun i h ↦ le_antisymm (h.1 _ (eq.trans h.2)) (min'_le _ _ ((mem i).mpr h.2.symm))⟩

def fuse : Triple →+ Triple where
  toFun x i := ∑ j, if bin P i j then x j else 0
  map_zero' := by ext; simp
  map_add' x y := by ext; simp [ite_add_zero,sum_add_distrib]

theorem fuse_apply (x : Triple) (i) :
    fuse P x i = ∑ j, if bin P i j then x j else 0 := rfl

theorem sum_fuse {M : Type} [AddCommMonoid M] [Module ℤ M]
    (x : Triple) (v : Fin 3 → M) (h : ∀ i j, bin P i j → v i = v j) :
    ∑ i, fuse P x i • v i = ∑ j, x j • v j := by
  simp only [fuse_apply,sum_smul]
  rw [sum_comm]
  refine sum_congr rfl fun j _ ↦ ?_
  obtain ⟨i,b,only⟩ := rep P j
  rw [sum_eq_single i]
  · rw [ite_eq_left b,h i j b]
  · intro k _ ne
    rw [ite_eq_right (mt (only k) ne),zero_smul]
  simp

theorem zeroSum {x : Triple} (h : x ∈ W) : ∑ j, x j = 0 := by
  change x 0 + x 1 + x 2 = 0 at h
  simpa [Fin.sum_univ_succ,← add_assoc] using h

theorem balanced {x : Triple} (h : x ∈ W) : fuse P x ∈ W := by
  have e := sum_fuse P x (fun _ ↦ (1:ℤ)) (fun _ _ _ ↦ rfl)
  change fuse P x 0 + fuse P x 1 + fuse P x 2 = 0
  simpa [Fin.sum_univ_succ,← add_assoc] using
    (show ∑ i, fuse P x i = 0 by simpa [zeroSum h] using e)

theorem coord (i : Fin 3) :
    (∀ x ∈ W, fuse P x i = 0) ∨
    ∃ j, (∀ x ∈ W, fuse P x i = x j) ∨ (∀ x ∈ W, fuse P x i = -x j) := by
  have run (x : Triple) : fuse P x i =
      (if bin P i 0 then x 0 else 0) + (if bin P i 1 then x 1 else 0) +
        (if bin P i 2 then x 2 else 0) := by simp [fuse_apply,Fin.sum_univ_succ,add_assoc]
  by_cases a : bin P i 0 <;> by_cases b : bin P i 1 <;> by_cases c : bin P i 2
  · left; intro x h; simpa [run,a,b,c] using (show x 0 + x 1 + x 2 = 0 from h)
  · exact .inr ⟨2,.inr (fun x h ↦ by
      simp [run,a,b,c]; exact eq_neg_of_add_eq_zero_left h)⟩
  · right; refine ⟨1,.inr ?_⟩; intro x h; change x 0 + x 1 + x 2 = 0 at h; simp [run,a,b,c]; omega
  · exact .inr ⟨0,.inl (fun x _ ↦ by simp [run,a,b,c])⟩
  · right; refine ⟨0,.inr ?_⟩; intro x h; change x 0 + x 1 + x 2 = 0 at h; simp [run,a,b,c]; omega
  · exact .inr ⟨1,.inl (fun x _ ↦ by simp [run,a,b,c])⟩
  · exact .inr ⟨2,.inl (fun x _ ↦ by simp [run,a,b,c])⟩
  · exact .inl (fun x _ ↦ by simp [run,a,b,c])

theorem bound {x : Triple} {B : ℤ} (h : x ∈ W) (b : ∀ j, |x j| ≤ B) (i) :
    |fuse P x i| ≤ B := by
  rcases coord P i with e|⟨j,e|e⟩
  · rw [e x h,abs_zero]; exact (abs_nonneg _).trans (b 0)
  · rw [e x h]; exact b j
  rw [e x h,abs_neg]; exact b j

theorem conform {x y : Triple} (ax : x ∈ W) (ay : y ∈ W)
    (h : Polyhedra.ConformalTo x y) : Polyhedra.ConformalTo (fuse P x) (fuse P y) := by
  intro i
  rcases coord P i with e|⟨j,e|e⟩
  · simp [e x ax]
  · rw [e x ax,e y ay]; exact h j
  rw [e x ax,e y ay,neg_mul_neg]
  exact ⟨fun eq ↦ neg_eq_zero.mpr ((h j).1 (neg_eq_zero.mp eq)), (h j).2⟩

end Wire
end GroupOptimization.GeneralDeltaIP.Flow
