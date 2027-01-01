import GeneralDeltaIP.Paper2.BareissControl

/-! # The two certified output routines of Theorem 2.4(1) -/

namespace GroupOptimization.GeneralDeltaIP.Paper.S2.Bareiss

open Matrix

variable {p q n K : ℕ} {A : Grid n n} {T : Tableau n n}

theorem rank_basis (M : Grid p q) (hp : 1 ≤ p) (hq : 1 ≤ q) :
    (rankBasis M hp hq).val.spec M ∧ BareissCost M (rankBasis M hp hq) := by
  let K := max (height M) 2
  have b : Fits M K := (fits_height M).mono (le_max_left _ _)
  have hk : 1 ≤ K := le_trans (by decide : 1 ≤ 2) (le_max_right _ _)
  have area : 1 ≤ p*q*min p q :=
    (hp.trans (Nat.le_mul_of_pos_right _ hq)).trans (Nat.le_mul_of_pos_right _ (le_min hp hq))
  unfold rankBasis
  split
  · rename_i h
    obtain ⟨spec,cost⟩ := basis_correct h hp hq b hk
    refine ⟨spec,bareiss_cost M hp hq ?_⟩
    rw [min_eq_left h] at area ⊢
    refine ((Run.control_cost 8 ()).seq cost).time ?_
    rw [show 640*p*q*p = 640*(p*q*p) by ring,show 1024*p*q*p = 1024*(p*q*p) by ring]
    omega
  · rename_i h
    have ht : q ≤ p := le_of_not_ge h
    have bt : Fits Mᵀ K := fun i j ↦ b j i
    obtain ⟨spec,cost⟩ := basis_correct ht hq hp bt hk
    refine ⟨Indices.spec_flip spec,bareiss_cost M hp hq ?_⟩
    rw [min_eq_right ht] at area ⊢
    refine ((Run.control_cost 8 ()).seq (cost.seq (Run.control_cost _ _))).time ?_
    rw [show 640*q*p*q = 640*(p*q*q) by ring,show 1024*p*q*q = 1024*(p*q*q) by ring]
    omega

theorem correctSign_cost (neg : Bool) {x : ℤ} (hx : x.natAbs ≤ K) :
    (correctSign neg 0 x).Within 10 K := by
  rw [correctSign]
  split
  · exact (Run.control_cost 2 ()).seq (Run.sub_cost (by simp) hx (by simpa))
  exact ((Run.control_cost 2 ()).seq (Run.load_cost hx)).time (by decide)

theorem recover_cost (hn : 1 ≤ n) (a : Invariant le_rfl A T) (b : Fits A K) (hk : 1 ≤ K) :
    (recover 0 T).Within (16+n*n*23) (space n K) := by
  have u := (a.fits_U b hk).mono (minorBound_le _ _)
  have d := (a.fits_d b hk).trans (minorBound_le _ _)
  unfold recover
  refine ((correctSign_cost T.neg d).seq
    ((Run.dense_cost (t := 13) hn ?_).seq (Run.control_cost 4 _))).time ?_
  · intro i j
    exact (Run.control_cost 3 ()).seq (correctSign_cost T.neg (u _ _))
  omega

theorem square_correct (A : Grid n n) (hn : 1 ≤ n) :
    let a := square A hn
    BareissCost A a ∧
    (A.det ≠ 0 → a.val.1 = A.det ∧ a.val.2 = A.adjugate ∧ A * a.val.2 = A.det • 1) := by
  let K := max (height A) 2
  have b : Fits A K := (fits_height A).mono (le_max_left _ _)
  have hk : 1 ≤ K := le_trans (by decide : 1 ≤ 2) (le_max_right _ _)
  have z := zero_cost hn hn (b.mono (height_le_space hn _))
  have area : n*n ≤ n*n*n := Nat.le_mul_of_pos_right _ hn
  have area1 : 1 ≤ n*n := hn.trans (Nat.le_mul_of_pos_right _ hn)
  obtain ⟨out,cost⟩ := core_correct le_rfl hn b hk
  dsimp only [square]
  rw [zero_val]
  cases e : (core le_rfl A 0).val with
  | none =>
    rw [e] at out
    refine ⟨bareiss_cost A hn hn ?_,fun h ↦ False.elim (h ?_)⟩
    · rw [min_self]
      refine (z.seq (cost.seq (Run.control_cost 4 _))).time ?_
      rw [show 512*n*n*n = 512*(n*n*n) by ring,show 1024*n*n*n = 1024*(n*n*n) by ring]
      omega
    · let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
      rw [show A = 0 from out,Matrix.det_zero]
  | some T =>
    rw [e] at out
    refine ⟨bareiss_cost A hn hn ?_,recover_correct out.1 out.2⟩
    rw [min_self]
    refine (z.seq (cost.seq (recover_cost hn out.1 b hk))).time ?_
    rw [show 512*n*n*n = 512*(n*n*n) by ring,show 1024*n*n*n = 1024*(n*n*n) by ring]
    omega

theorem rankAndAdjugate : RankAndAdjugate :=
  ⟨@rank_basis,@square_correct⟩

end GroupOptimization.GeneralDeltaIP.Paper.S2.Bareiss
