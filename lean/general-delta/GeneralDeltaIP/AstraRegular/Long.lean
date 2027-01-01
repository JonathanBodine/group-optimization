import GeneralDeltaIP.AstraRegular.Active
import GeneralDeltaIP.RepairLong.Results

/-! # Short lifts with the first threshold equal to two -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Regular.Pins

open Binary PairRepair Relations Block Module Function
open scoped Classical

variable {I : Type} [Fintype I] {U : Space I} {O K : Set I} {n m t s : ℕ}

private def θ (n : ℕ) : ℕ → ℕ
  | 0 => 2
  | k+1 => (4*n+2)*(4*n+pairs n+4)^k

private theorem growth (hn : 1 ≤ n) (k : ℕ) :
    3 * θ n k ≤ θ n (k+1) ∧ 4*n+2 ≤ θ n (k+1) := by
  induction k with
  | zero => simp only [θ,pow_zero,Nat.mul_one]; omega
  | succ k ih =>
    have eq : θ n (k+1+1) = θ n (k+1) * (4*n+pairs n+4) := by
      simp only [θ,pow_succ,mul_assoc]
    rw [eq]
    have h : 3 * θ n (k+1) ≤ θ n (k+1) * (4*n+pairs n+4) := by
      rw [mul_comm 3]
      gcongr
      omega
    exact ⟨h,by omega⟩

private theorem plateau (hn : 1 ≤ n) (lim : Limit U O n) (large : rankAt U O (limitLong n) 1) :
    ∃ m t s, 2 ≤ m ∧ 3*m ≤ t ∧ 4*n+2 ≤ t ∧
      ((m = 2 ∧ s = n) ∨ 3*n+m*pairs n+2*n ≤ t) ∧
      0 < s ∧ s ≤ n ∧ RankLimit U O m s ∧ RankLimit U O t s := by
  have mono : Monotone (θ n) := by
    apply monotone_nat_of_le_succ
    intro k
    have := (growth hn k).1
    omega
  have eq : limitLong n = θ n n := by
    cases n with
    | zero => omega
    | succ k => simp [limitLong,θ]
  rw [eq] at large
  choose r best using fun k ↦ maximumExists U O (θ n k)
  have upper (k) : r k ≤ n := (best k).1.bound lim
  have lower (k) (le : k ≤ n) : 1 ≤ r k :=
    (best k).2 1 (large.lower (mono le))
  have down (k) : r (k+1) ≤ r k :=
    (best k).2 _ ((best _).1.lower (mono (Nat.le_succ _)))
  by_contra deny
  have descend (k) (le : k ≤ n) : r k + k ≤ n := by
    induction k with
    | zero => exact upper 0
    | succ k ih =>
      have before := ih (by omega)
      have dec := down k
      by_contra! bad
      have same : r (k+1) = r k := by omega
      apply deny
      refine ⟨_,_,_,mono (Nat.zero_le k),(growth hn k).1,(growth hn k).2,?_,
        lower k (by omega),upper k,best k,same ▸ best (k+1)⟩
      cases k with
      | zero => exact .inl ⟨rfl,by omega⟩
      | succ k =>
        right
        have high := (growth hn k).2
        have step : θ n (k+1+1) = θ n (k+1) * (4*n+pairs n+4) := by
          simp only [θ,pow_succ,mul_assoc]
        rw [step,mul_add,mul_add]
        omega
  have := descend n le_rfl
  have := lower n le_rfl
  omega

/-- Pinning the zeros of an atom on K leaves exactly one dimension
above the section pinned on K. Its new words all lift that atom. -/
private theorem atom_line {I : Type} [Fintype I] {U : Space I} {K O : Set I}
    {x : Bits I} {m s : ℕ} (atom : Atom U K x)
    (rank : finrank (ZMod 2) (center U K) = s) (large : Large (center U K) O t)
    (base : 2 ≤ m) (bound : 4*s+2 ≤ t) (le : m ≤ t) (long : ∀ y ∈ U, (∀ i ∈ K, x i = y i) → m < size O y) :
    rankAt U O m (s+1) := by
  let V := center U (K \ support x)
  have fiber (y) (hy : y ∈ V) (nz : ¬ zeroOn K y) : ∀ i ∈ K, x i = y i := by
    have sub : support y ∩ K ⊆ support x ∩ K := by
      rintro j ⟨hit,hj⟩
      exact ⟨by_contra fun miss ↦ hit ((mem_cut.mp hy).2 j ⟨hj,miss⟩),hj⟩
    exact fun i hi ↦ (atom.2.2 y (cut_le _ _ hy) nz sub i hi).symm
  have heavy : Large V O m := by
    intro y hy live
    by_cases zero : zeroOn K y
    · exact (large.lower le) y (mem_cut.mpr ⟨cut_le _ _ hy,zero⟩) live
    exact long y (cut_le _ _ hy) (fiber y hy zero)
  obtain ⟨i,hi,hit⟩ : ∃ i ∈ K, x i ≠ 0 := by
    by_contra! miss
    exact atom.2.1 miss
  have eq : center V {i} = center U K := by
    apply le_antisymm
    · intro y hy
      obtain ⟨hv,zero⟩ := mem_cut.mp hy
      refine mem_cut.mpr ⟨cut_le _ _ hv,?_⟩
      by_contra nz
      exact hit ((fiber y hv nz i hi).trans (zero i rfl))
    intro y hy
    exact mem_cut.mpr ⟨cut_sub le_rfl Set.sdiff_subset hy,
      fun j hj ↦ (mem_cut.mp hy).2 j (Set.singleton_subset_iff.mpr hi hj)⟩
  have free : onto V {i} := by
    apply (onUnits V {i}).mpr
    rintro _ rfl
    have mem : x ∈ V := mem_cut.mpr ⟨atom.1,fun j hj ↦ by_contra fun h ↦ hj.2 h⟩
    refine ⟨x,mem,?_⟩
    rintro _ rfl
    rw [ite_eq_left rfl]
    exact (by decide : ∀ a : ZMod 2, a ≠ 0 → a = 1) _ hit
  have dim := (rankRules V {i}).2.2
  rw [(rankRules V {i}).2.1.mp free,Set.ncard_singleton,eq,rank,add_comm] at dim
  refine ⟨V,⟨K \ support x,rfl⟩,?_,heavy,dim.symm⟩
  by_cases big : Large V O (2*s+2)
  · have three := wideThree_of_basis chartOn V O ∅
      (big.lower (by rw [Set.ncard_empty,← dim]; omega))
    simpa using three
  unfold Large at big
  push Not at big
  obtain ⟨y,hy,ny,small⟩ := big
  let W := Submodule.span (ZMod 2) {y}
  have incl : W ≤ V := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hy)
  have dimW : finrank (ZMod 2) W = 1 := finrank_span_singleton ny
  have outside : y ∉ center U K := fun h ↦ (large y h ny).not_ge (by omega)
  have split : center U K ⊔ W = V := by
    have sub : center U K ≤ V := cut_sub le_rfl Set.sdiff_subset
    have gt : s < finrank (ZMod 2) (center U K ⊔ W : Space I) := by
      by_contra! h
      have e : center U K = center U K ⊔ W := Submodule.eq_of_le_of_finrank_le
        le_sup_left (h.trans rank.ge)
      apply outside
      rw [e]
      exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
    exact Submodule.eq_of_le_of_finrank_le (sup_le sub incl) (dim.symm.trans_le gt)
  have sub : live W ∩ O ⊆ support y ∩ O := by
    rintro j ⟨⟨z,hz,hit⟩,ho⟩
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hz
    exact ⟨fun zero ↦ hit (show c • y j = 0 by rw [zero,smul_zero]),ho⟩
  have few := (Set.ncard_le_ncard sub).trans small
  have left : Three (center U K) (O \ live W) := by
    apply (wideThree_of_basis chartOn _ O (live W ∩ O) (large.lower (by rw [rank]; omega))).more
    exact fun _ hi ↦ ⟨hi.1,fun h ↦ hi.2 ⟨h,hi.1⟩⟩
  have right : Three (center W ∅) O := by
    rw [cut_empty]
    have wide : Large W O 2 := fun z hz nz ↦ (heavy.lower base) z (incl hz) nz
    simpa using wideThree_of_basis chartOn W O ∅
      (wide.lower (by rw [Set.ncard_empty,dimW]))
  have both := combineLists _ _ _ _ left right
  rwa [cut_empty,split] at both

private theorem short (base : 2 ≤ m) (bound : 4*s+2 ≤ t) (le : m ≤ t)
    (limit : RankLimit U O m s) (rank : finrank (ZMod 2) (center U K) = s)
    (large : Large (center U K) O t) : ShortReps U O K m := by
  intro x atom
  by_contra! long
  exact (Nat.lt_irrefl s) (limit.2 _ (atom_line atom rank large base bound le long))

theorem long : Long := by
  intro E M _ _ U n hn even lim x elem lng
  let O := output E M
  have low : 2 ≤ limitLong n := by
    unfold limitLong
    exact (show 2 ≤ 4*n+2 by omega).trans (Nat.le_mul_of_pos_right _ (by positivity))
  obtain ⟨m,t,s,lo,triple,high,alt,pos,bnd,base,top⟩ :=
    plateau hn lim (elementaryLine U O _ low x elem lng)
  obtain ⟨_,⟨K,rfl⟩,_,wide,dim⟩ := top.1
  have small := short lo (by omega) (by omega) base dim wide
  obtain ⟨V,lift,small⟩ := shortLift U O K m small (wide.lower triple)
  refine ⟨V,lift.1,s,pos,bnd,?_,?_⟩
  · have eq := (liftSplit U V K ∅ lift (Set.empty_subset K)).2
    rw [cut_empty,cut_empty,dim,add_comm] at eq
    exact eq
  intro Z sect three
  by_contra! large
  let u := n-s+1
  have le : u ≤ n := by unfold u; omega
  have witness := exactRank V O u ⟨Z,sect,three,large⟩
  obtain ⟨H,D,pins⟩ := reducePins V O K u witness
  have words := smallOnPins V O K H m lift.2.1 pins.valid.1 small
  have bound : (live (center V H) ∩ O).ncard + 2*s ≤ t := by
    rcases alt with ⟨rfl,rfl⟩ | big
    · have one : u = 1 := by unfold u; omega
      rw [one] at pins
      have even' : EvenMarks V := fun y hy ↦ even y (lift.1 hy)
      have low : (live (center V H) ∩ O).ncard ≤ 4 := activeOne pins lift.2.1 even' words
      omega
    have estimate : (live (center V H) ∩ O).ncard ≤ 3*u + m*pairs u :=
      activeGeneral pins lift.2.1 words
    have mono := Nat.mul_le_mul_left m (pairs_mono le)
    omega
  have tooBig := (recoverWitness U V O K H D u lift pins
    (wide.lower (by rw [dim]; exact bound))).bound lim
  rw [dim] at tooBig
  unfold u at tooBig
  omega

end GroupOptimization.GeneralDeltaIP.Astra.Regular.Pins
