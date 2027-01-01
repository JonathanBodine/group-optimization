import GeneralDeltaIP.AstraWalks.Ancestor

/-! # Successive subdivisions that remove large families of parallel returns -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Trails
open GeneralDeltaIP.Flow Finset
open scoped Classical

variable {V I U E : Type} {f : I → Dart V} {g : E → Dart U} {a b q : ℕ}

namespace Tour

variable {S : Finset I} {T : Tour f S} {C : Series} {m i j k : ℕ} {R : ℕ → Bool}
  {L : Tracks} {X Y : Finset ℕ}


def Sparse (T : Tour f S) (L : Tracks) (n : ℕ) :=
  ∀ m < n, ∀ C, ClosedList L C m → ∀ {J : Type} [Fintype J] (t : J → Thread),
    T.Returns C m t → Fintype.card J < bandSize m

theorem cutPackets (w : FewWords f a) (o : T.Orderly L) (first : 2 ≤ m)
    (last : m < listSize a) (h : T.Sparse L m) :
    ∃ M, Refines M L ∧ T.Orderly M ∧ T.Sparse M (m+1) ∧ M.card ≤ L.card + 2*a*L.card^m := by
  have pos : 1 ≤ a := by unfold listSize at last; omega
  obtain ⟨Z,size,hit⟩ := hit_lists o w pos m
  obtain ⟨M,l,r,iso,small⟩ := subdivide o.layout Z
  refine ⟨M,r,o.refine l r,?_,small.trans (Nat.add_le_add_left ?_ _)⟩
  · intro k lt C c J _ t p
    by_contra! high
    have nt : Nonempty J := Fintype.card_pos_iff.mp
      (lt_of_lt_of_le (by unfold bandSize; omega) high)
    rcases project o l r c p with ⟨u,v⟩|⟨B,d,z,diff,b,p'⟩
    · rcases Nat.le_of_lt_succ lt |>.eq_or_lt with eq|e
      · subst k
        have start := c.mem (Nat.zero_le _)
        obtain ⟨P⟩ := sortPacket v high (X := C 0) (fun j ↦ by
          have a := ((p.1.valid j).points 0 (by omega)).2
          have b := ((p.1.valid j).points m (by omega)).1
          rw [c.2.2] at b
          exact ⟨a,b⟩)
        obtain ⟨i,hi,z⟩ := hit _ u _ (ancestor r start).2 (l.ok _ start).2.2 P
        let j := Classical.arbitrary J
        have one := iso _ start i hi z
        have a := one _ (((p.1.valid j).points 0 (by omega)).2)
        have endp := ((p.1.valid j).points m (by omega)).1
        rw [c.2.2] at endp
        have same := a.symm.trans (one _ endp)
        obtain ⟨k,hk⟩ := p.2
        rcases hk with hk|hk <;> have := hk j <;> omega
      exact high.not_gt (h k e _ u t v)
    have less := h d (by omega) _ b z p'
    unfold bandSize at less high
    omega
  rw [mul_assoc]
  exact Nat.mul_le_mul_left _ size

theorem cutMany (w : FewWords f a) (o : T.Orderly L) (i : ℕ) (u : i ≤ listSize a-2) :
    ∃ M, Refines M L ∧ T.Orderly M ∧ T.Sparse M (i+2) ∧ M.card ≤ bound a L.card i := by
  induction i with
  | zero =>
    exact ⟨L,fun X x ↦ ⟨_,x,Subset.rfl⟩,o,fun _ lt _ c ↦ (lt.not_ge c.1).elim,le_rfl⟩
  | succ i ih =>
    obtain ⟨K,r,k,s,b⟩ := ih (by omega)
    obtain ⟨M,v,m,h,n⟩ := cutPackets w k (by omega) (by omega) s
    refine ⟨M,?_,m,h,n.trans (Nat.add_le_add b (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left b _)))⟩
    intro X x
    obtain ⟨Y,y,l⟩ := v _ x
    obtain ⟨Z,z,p⟩ := r _ y
    exact ⟨Z,z,l.trans p⟩

theorem parallelReturns : ParallelReturns := by
  intro V I f S T a L w o
  obtain ⟨M,r,m,h,n⟩ := cutMany w o (listSize a - 2) le_rfl
  refine ⟨M,r,m,n,?_⟩
  intro k big C u eq J _ t p
  rcases lt_or_ge k (listSize a) with short|long
  · have less := h k (by omega) C ⟨big,u,eq⟩ t p
    unfold bandSize at less
    unfold returnLimit
    omega
  have pos : 0 < listSize a := Nat.zero_lt_succ _
  have init : Distinct M C (listSize a) := ⟨fun i v ↦ u.1 _ (v.trans_le long),fun _ a _ b ↦
    u.2 (lt_of_lt_of_le a long) (lt_of_lt_of_le b long)⟩
  have sub := p.1.trim 0 (listSize a) pos (by omega) C
    (fun i _ ↦ by rw [Nat.zero_add])
  have less := parallelChains T a M w m C init _ sub
  unfold returnLimit
  omega

end Tour
end GroupOptimization.GeneralDeltaIP.AstraWalks.Trails
