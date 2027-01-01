import GeneralDeltaIP.AstraPacking.Axes

/-! # Two-end motion with the same linear shift in the finite label group -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraPacking.Word
open Matrix Finset Gain
open scoped Classical

variable {N h n e b l : ℕ} {G : Type} [AddCommGroup G]
  {T : Matrix (Fin h) (Fin N) ℤ}
open Packing
variable {A : Arm G} {m q J : ℕ} {t s : Transfer} {z : G}
variable [Fintype G] {D : Axes} {x y : Transfer} {a b : G} {K B : ℕ}

theorem rectangle (lo : offer A x a) (hi : offer A y b) (gap : y - x = D.diag m)
    (room : Fintype.card G * q ≤ m) :
    ∃ u v : G, ∀ i ≤ q, ∀ j ≤ q,
      let t := (i : ℤ) • D.t + (j : ℤ) • D.s
      let z := (i : ℤ) • u + (j : ℤ) • v
      offer A (x + t) (a + z) ∧ offer A (y - t) (b - z) := by
  obtain ⟨X,hx,rfl,rfl⟩ := lo
  obtain ⟨Y,hy,rfl,rfl⟩ := hi
  rcases D.basis with pos|neg|⟨tt,ss⟩
  · obtain ⟨u,v,_,pool⟩ := HighMotion.rectangle (A := A) pos hx hy gap room
    refine ⟨u,v,fun i hi j hj ↦ ?_⟩
    obtain ⟨z,h,k,e,p⟩ := pool i hi j hj
    exact ⟨⟨_,h,by rw [← e];rfl,by rw [map_add,p]⟩,⟨_,k,by rw [← e];rfl,by rw [map_sub,p]⟩⟩
  · have rev : X ∘ A.σ - Y ∘ A.σ = (m : ℤ) • (-D.t + -D.s) := by
      unfold Axes.diag at gap
      rw [← neg_add,smul_neg,← gap,neg_sub]
    obtain ⟨u,v,_,pool⟩ := HighMotion.rectangle (A := A) neg hy hx rev room
    refine ⟨-u,-v,fun i hi j hj ↦ ?_⟩
    obtain ⟨z,h,k,e,p⟩ := pool i hi j hj
    rw [smul_neg,smul_neg,← neg_add] at e
    dsimp only
    rw [smul_neg,smul_neg,← neg_add,← p,← neg_eq_iff_eq_neg.mpr e,
      ← sub_eq_add_neg,← sub_eq_add_neg,sub_neg_eq_add,sub_neg_eq_add]
    exact ⟨⟨_,k,rfl,map_sub _ _ _⟩,⟨_,h,rfl,map_add _ _ _⟩⟩
  · refine ⟨0,0,fun _ _ _ _ ↦ ?_⟩
    simp only [tt,ss,smul_zero,add_zero,sub_zero]
    exact ⟨⟨_,hx,rfl,rfl⟩,⟨_,hy,rfl,rfl⟩⟩

def Axes.price (D : Axes) (u v : G) : Transfer →+ G where
  toFun x := D.α x • u + D.β x • v
  map_zero' := by simp
  map_add' _ _ := by simp [add_smul]; abel

theorem common (lo : offer A x a) (hi : offer A y b) (gap : y - x = D.diag m)
    (big : B ≤ K) (kill : ∀ z : G, (K : ℤ) • z = 0)
    (room : Fintype.card G * (K+B) ≤ m) :
    ∃ c : Transfer →+ G, ∀ t, valid D.I t → Box B t →
      offer A (x + (D.diag K + t)) (a + c t) ∧
      offer A (y - (D.diag K - t)) (b + c t) := by
  obtain ⟨u,v,pool⟩ := rectangle lo hi gap room
  have count (r : ℤ) (hr : |r| ≤ B) :
      (K+r : ℤ).toNat ≤ K+B ∧ ((K+r : ℤ).toNat : ℤ) = K+r := by
    have := abs_le.mp hr
    omega
  have pair (t) (ht : valid D.I t) (bt : Box B t) :
      offer A (x + (D.diag K + t)) (a + D.price u v t) ∧
      offer A (y - (D.diag K + t)) (b - D.price u v t) := by
    obtain ⟨sa,sb⟩ := D.bound B t bt
    obtain ⟨ia,ea⟩ := count _ sa
    obtain ⟨ib,eb⟩ := count _ sb
    have h := pool _ ia _ ib
    dsimp only at h
    rw [ea,eb,add_smul,add_smul,add_smul,add_smul,kill,kill,zero_add,zero_add,
      add_add_add_comm ((K : ℤ) • D.t), D.expand t ht, ← smul_add] at h
    exact h
  refine ⟨D.price u v,fun t ht bt ↦ ⟨(pair t ht bt).1,?_⟩⟩
  have hn : valid D.I (-t) := by
    refine ⟨?_, fun i hi ↦ by simp [ht.2 i hi]⟩
    simp only [Pi.neg_apply, ← neg_add, ht.1, neg_zero]
  simpa only [map_neg,← sub_eq_add_neg,sub_neg_eq_add] using
    (pair (-t) hn (fun i ↦ by simpa using bt i)).2

end GroupOptimization.GeneralDeltaIP.AstraPacking.Word
