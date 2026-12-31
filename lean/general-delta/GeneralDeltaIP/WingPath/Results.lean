import GeneralDeltaChallenges.WingClasses

/-! # Pivoting along a shortest path of zero columns

If the initial mixed row meets a later step column, the path can skip
straight to that step. Otherwise exchanging the first step column into
the basis preserves the remaining path and moves the mixed row one
step closer to the other class.
-/

namespace GroupOptimization.GeneralDeltaIP.Wing

namespace Path

variable {ι : Type} {U : Submodule (ZMod 2) (ι → ZMod 2)} {D I J : Set ι}
    {P Q : Chart U D} {i e t : ι}

/-- A path of exactly n steps ending at a row that hits J. -/
def Escape (P : Chart U D) (I J : Set ι) : ℕ → ι → Prop
  | 0, i => Hits P i J
  | n+1, i => ∃ t, Step P I J i t ∧ Escape P I J n t

theorem prepend (h : Relation.ReflTransGen (Step P I J) i t) :
    ∀ n, Escape P I J n t → ∃ m, Escape P I J m i := by
  induction h with
  | refl => exact fun n hn ↦ ⟨n,hn⟩
  | tail _ step ih => exact fun n hn ↦ ih (n+1) ⟨_,step,hn⟩

theorem sameClasses (swap : P.Swap Q i e) (cl : Classes P I J)
    (he : e ∈ D) (left : e ∉ I) (right : e ∉ J) : Classes Q I J := by
  have zero (x) (hx : x ∈ P.space) : x e = 0 := by
    obtain ⟨a,b,eq⟩ := cl.values x hx
    simpa [left,right] using eq e he
  have eq : P.space = Q.space := by
    ext x
    constructor
    · intro hx
      simpa [zero _ hx] using swap.2.2.2.1 x hx
    intro hx
    obtain ⟨y,hy,rfl⟩ := swap.2.2.2.2 x hx
    simpa [zero _ hy] using hy
  refine ⟨cl.left,cl.right,cl.disjoint,cl.first,cl.second,?_,?_⟩
  · rw [← eq]
    exact cl.values
  rw [← eq]
  exact cl.attain

theorem kept (swap : P.Swap Q i e) (ht : t ∈ P.slots) (ne : t ≠ i) : t ∈ Q.slots := by
  rw [swap.1]
  exact .inr ⟨ht,ne⟩

theorem move (swap : P.Swap Q i e) (ht : t ∈ P.slots) (ne : t ≠ i)
    (hit : P.row t e = 1) (mix : Mixed P i I) (flat : ¬ Mixed P t I) : Mixed Q t I := by
  obtain ⟨j,hj,k,hk,diff⟩ := mix
  have same : P.row t j = P.row t k := by_contra fun bad ↦ flat ⟨j,hj,k,hk,bad⟩
  refine ⟨j,hj,k,hk,?_⟩
  rw [swap.2.2.1 t ht ne,hit,one_smul,Pi.add_apply,Pi.add_apply,same]
  exact fun eq ↦ diff (add_left_cancel eq)

/-- A shorter suffix survives the pivot. Any step affected by elimination
would supply a shortcut from the original pivot row. -/
theorem carry (swap : P.Swap Q i e) (hi : i ∈ P.slots)
    (n : ℕ) (short : ∀ m ≤ n, ¬ Escape P I J m i) (ht : t ∈ P.slots)
    (path : Escape P I J n t) : Escape Q I J n t := by
  have zero (z) (nz : P.row i z ≠ 1) : P.row i z = 0 :=
    (by decide : ∀ a : ZMod 2, a ≠ 1 → a = 0) _ nz
  have preserve (s) (hs : s ∈ P.slots) (ne : s ≠ i) (z) (hz : P.row i z = 0) :
      Q.row s z = P.row s z := by
    simp [swap.2.2.1 s hs ne,hz]
  induction n generalizing t with
  | zero =>
    have ne : t ≠ i := fun eq ↦ short 0 le_rfl (eq ▸ path)
    obtain ⟨j,hj,hit⟩ := path
    have hz := zero j (fun h ↦ short 0 le_rfl ⟨j,hj,h⟩)
    exact ⟨j,hj,(preserve t ht ne j hz).trans hit⟩
  | succ n ih =>
    obtain ⟨s,⟨_,hs,z,hz,left,right,a,b⟩,rest⟩ := path
    have miss := zero z (fun h ↦ short (n+1) le_rfl
      ⟨s,⟨hi,hs,z,hz,left,right,h,b⟩,rest⟩)
    have nt : t ≠ i := by rintro rfl; exact zero_ne_one (miss.symm.trans a)
    have ns : s ≠ i := by rintro rfl; exact zero_ne_one (miss.symm.trans b)
    exact ⟨s,⟨kept swap ht nt,kept swap hs ns,z,hz,left,right,
      (preserve t ht nt z miss).trans a,(preserve s hs ns z miss).trans b⟩,
      ih (fun m hm ↦ short m (Nat.le_succ_of_le hm)) hs rest⟩

theorem impossible [Fintype ι] (ex : Exchange) (nm : NoMixed)
    (order : Binary.cutOrder U D = 2) (un : Unexposed U D) (n : ℕ)
    (cl : Classes P I J) (hi : i ∈ P.slots) (mix : Mixed P i I) :
    ¬ Escape P I J n i := by
  induction n using Nat.strong_induction_on generalizing P i with
  | ind n ih =>
    cases n with
    | zero => exact nm U D P I J order un cl i hi mix
    | succ n =>
      intro path
      obtain ⟨t,⟨_,ht,e,he,left,right,a,b⟩,rest⟩ := path
      have ne : t ≠ i := fun eq ↦ ih n (Nat.lt_succ_self n) cl hi mix (eq ▸ rest)
      have flat : ¬ Mixed P t I := fun h ↦ ih n (Nat.lt_succ_self n) cl ht h rest
      have out : e ∉ P.slots := by
        intro slot
        have same : t = e := by
          by_contra bad
          simp [P.entry t ht e slot,bad] at b
        subst e
        simp [P.entry i hi t slot,Ne.symm ne] at a
      obtain ⟨Q,swap⟩ := ex U D P i e hi he out a
      exact ih n (Nat.lt_succ_self n) (sameClasses swap cl he left right)
        (kept swap ht ne) (move swap ht ne b mix flat)
        (carry swap hi n (fun m hm ↦ ih m (Nat.lt_succ_of_le hm) cl hi mix) ht rest)

end Path

theorem noPath_of_exchange (ex : Exchange) (nm : NoMixed) : NoPath := by
  rintro ι _ U D P I J order un cl t _ ⟨i,hi,mix,path⟩ hit
  obtain ⟨n,escape⟩ := Path.prepend path 0 hit
  exact Path.impossible ex nm order un n cl hi mix escape

end GroupOptimization.GeneralDeltaIP.Wing
