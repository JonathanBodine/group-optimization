import GroupOptimization.DeltaModularIP.BinaryReductionAndRegularity.Definitions
import GroupOptimization.DeltaModularIP.BinaryReductionAndRegularity.SignedSumTreesHelpers

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Module Matrix Function GroupSFM.Machine
open scoped Classical
open GroupOptimization.DeltaModularIP renaming pin → pinned
open BinaryReduction

variable {E : Type} [Fintype E]

open Shared

section TreeCounts

variable {n b l : ℕ} (T : SumTree (Fin n) b l)

/-- Orient each edge away from the specified vertex. Two edges cannot
point to the same vertex since the union of their far sides would then
be invariant across every edge and yet omit the specified vertex. -/
private theorem signedSumTrees_aux_orient (v : Fin b) :
    ∃ d : Fin l → Bool, (∀ j, v ∉ T.subtree j (d j)) ∧
      Injective (fun j ↦ endpoint T.tree j (d j)) := by
  let d := fun j ↦ decide (v ∉ T.tree.branch j)
  have off (j) : v ∉ T.subtree j (d j) := by
    by_cases h : v ∈ T.tree.branch j <;> simp [SumTree.subtree,d,h]
  have inside (j) : endpoint T.tree j (d j) ∈ T.subtree j (d j) :=
    (signedSumTrees_aux_across T j _ _).mpr rfl
  have ends (j k) (ne : j ≠ k)
      (eq : endpoint T.tree j (d j) = endpoint T.tree k (d k)) :
      T.tree.parent k ∈ T.subtree j (d j) ∧ T.tree.child k ∈ T.subtree j (d j) := by
    have h := inside j
    rw [eq] at h
    have e := signedSumTrees_aux_equal T j (d j) ne
    unfold endpoint at h
    split at h
    · exact ⟨e.mpr h,h⟩
    · exact ⟨h,e.mp h⟩
  refine ⟨d,off,?_⟩
  intro j k eq
  by_contra ne
  let A := T.subtree j (d j) ∪ T.subtree k (d k)
  have edge (i) : T.tree.parent i ∈ A ↔ T.tree.child i ∈ A := by
    by_cases ji : j = i
    · subst i
      have h := ends k j (Ne.symm ne) eq.symm
      exact iff_of_true (.inr h.1) (.inr h.2)
    by_cases ki : k = i
    · subst i
      have h := ends j k ne eq
      exact iff_of_true (.inl h.1) (.inl h.2)
    exact or_congr (signedSumTrees_aux_equal T j _ ji) (signedSumTrees_aux_equal T k _ ki)
  by_cases h : T.tree.root ∈ A
  · exact (T.tree.connected (· ∈ A) h edge v).elim (off j) (off k)
  · exact T.tree.connected (· ∉ A) h (fun i ↦ not_congr (edge i)) _ (.inl (inside j))

private theorem signedSumTrees_aux_total (p : Fin b → ℕ) :
    ∑ u, T.cols u * p u = (∑ e, p (T.real e).1) +
      ∑ j, ∑ s, T.size j * p (endpoint T.tree j s) := by
  let eq := Equiv.ofBijective _ T.placement
  have h := eq.sum_comp (fun a ↦ p a.1)
  rw [Fintype.sum_sum_type,Fintype.sum_sigma,Fintype.sum_sigma] at h
  simpa [eq,Fintype.sum_prod_type] using h.symm

private theorem signedSumTrees_aux_shore (room : ∀ j s, 2*T.size j+1 ≤ T.cols (endpoint T.tree j s))
    (j : Fin l) (s : Bool) : T.size j + 1 ≤ (T.shore j s).ncard := by
  let p := fun u ↦ if u ∈ T.subtree j s then 1 else (0 : ℕ)
  let a := fun i ↦ ∑ r, T.size i * p (endpoint T.tree i r)
  obtain ⟨d,off,inj⟩ := signedSumTrees_aux_orient T (endpoint T.tree j (!s))
  let u := fun i ↦ endpoint T.tree i (d i)
  have dj : d j = s := by
    have ne : (!s) ≠ d j := fun h ↦ off j ((signedSumTrees_aux_across T j _ _).mpr h)
    cases s <;> cases h : d j <;> simp [h] at ne ⊢
  have point (i) : a i + (if i = j then T.size j + 1 else 0) ≤ T.cols (u i) * p (u i) := by
    by_cases eq : i = j
    · subst i
      have h := room j s
      cases s <;> simp [a,p,u,dj,signedSumTrees_aux_across] <;> omega
    have he : ∀ r, p (endpoint T.tree i r) = p (u i) := by
      intro r
      cases r <;> cases hi : d i <;>
        simp [p,u,hi,endpoint,signedSumTrees_aux_equal T j s (Ne.symm eq)]
    have h : a i = (2*T.size i)*p (u i) := by
      simp only [a,Fintype.sum_bool,he,two_mul,add_mul]
    rw [h,ite_eq_right eq,add_zero]
    exact Nat.mul_le_mul_right _ (Nat.le_of_succ_le (room i (d i)))
  have le : (∑ i, T.cols (u i) * p (u i)) ≤ ∑ v, T.cols v * p v := by
    have h := Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun v ↦ T.cols v * p v) (Finset.subset_univ (Finset.univ.image u))
      (fun _ _ _ ↦ Nat.zero_le _)
    rw [Finset.sum_image (show Injective u from inj).injOn] at h
    exact h
  have total := (Finset.sum_le_sum (fun i _ ↦ point i)).trans le
  have count : ∑ e, p (T.real e).1 = (T.shore j s).ncard := by
    unfold p
    rw [Finset.sum_boole,Nat.cast_id,Set.ncard_eq_toFinset_card]
    congr 1
    ext e
    simp [SumTree.shore]
  rw [Finset.sum_add_distrib,signedSumTrees_aux_total,count] at total
  change (∑ i, a i) + _ ≤ _ + ∑ i, a i at total
  simpa [add_comm] using total

private theorem signedSumTrees_aux_count (hn : 1 ≤ n)
    (room : ∀ j s, 2*T.size j+1 ≤ T.cols (endpoint T.tree j s)) :
    b ≤ 2*n ∧ (∑ u, T.cols u) ≤ 13*n := by
  obtain ⟨_,_,inj⟩ := signedSumTrees_aux_orient T T.tree.root
  have edges : l ≤ b := by simpa using Fintype.card_le_of_injective _ inj
  let hit := fun (u v : Fin b) ↦ if u = v then 1 else (0 : ℕ)
  let real := fun u ↦ ∑ e, hit u (T.real e).1
  let deg := fun u ↦ ∑ j, ∑ s, hit u (endpoint T.tree j s)
  have nodes : b ≤ 2*n := by
    by_cases few : b ≤ 1
    · omega
    have pos (u) : 1 ≤ deg u := by
      have touch : ∃ j s, endpoint T.tree j s = u := by
        by_contra! no
        have h (v) : v = u ↔ T.tree.root = u := by
          apply T.tree.connected (fun a ↦ a = u ↔ T.tree.root = u) Iff.rfl _ v
          intro j
          have a : T.tree.parent j ≠ u := no j false
          have b : T.tree.child j ≠ u := no j true
          simp [a,b]
        have un : Subsingleton (Fin b) :=
          ⟨fun i j ↦ ((h i).mpr ((h u).mp rfl)).trans ((h j).mpr ((h u).mp rfl)).symm⟩
        exact few (by simpa using Fintype.card_le_one_iff_subsingleton.mpr un)
      obtain ⟨j,s,h⟩ := touch
      have one : hit u (endpoint T.tree j s) = 1 := by simp [hit,h]
      rw [← one]
      exact (Finset.single_le_sum (f := fun s ↦ hit u (endpoint T.tree j s))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ s)).trans
          (Finset.single_le_sum (f := fun j ↦ ∑ s, hit u (endpoint T.tree j s))
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j))
    have point (u) : 3 ≤ 2*real u + deg u := by
      have lo := pos u
      by_cases many : 3 ≤ deg u
      · omega
      have eq := signedSumTrees_aux_total T (hit u)
      simp only [hit,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,↓reduceIte] at eq
      have count : T.cols u = real u + ∑ j, ∑ s, T.size j * hit u (endpoint T.tree j s) := by
        simpa [hit,real,mul_ite] using eq
      have bound : 2*(∑ j, ∑ s, T.size j * hit u (endpoint T.tree j s)) + deg u ≤
          T.cols u * deg u := by
        simp only [deg,Finset.mul_sum,← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun s _ ↦ ?_
        by_cases he : u = endpoint T.tree j s
        · simpa [hit,he] using room j s
        · simp [hit,he]
      have le : T.cols u * deg u ≤ T.cols u * 2 := Nat.mul_le_mul_left _ (by omega)
      omega
    have sumReal : ∑ u, real u = n := by
      unfold real
      rw [Finset.sum_comm]
      simp [hit]
    have sumDeg : ∑ u, deg u = 2*l := by
      unfold deg
      rw [Finset.sum_comm]
      simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin b)))
        (t := (Finset.univ : Finset Bool))]
      simp [hit,mul_comm]
    have h := Finset.sum_le_sum (s := Finset.univ) (fun u _ ↦ point u)
    rw [Finset.sum_add_distrib,← Finset.mul_sum,sumReal,sumDeg] at h
    simp at h
    omega
  have all := signedSumTrees_aux_total T (fun _ ↦ 1)
  have le : (∑ j, ∑ _ : Bool, T.size j) ≤ ∑ _ : Fin l, 6 := by
    apply Finset.sum_le_sum
    intro j _
    have := T.arity j
    rw [Fintype.sum_bool]
    omega
  simp only [mul_one,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    Fintype.card_bool,smul_eq_mul] at le all
  exact ⟨nodes,by omega⟩

end TreeCounts

section TreeLifts

variable {m n r b l : ℕ} {A : Matrix (Fin m) (Fin n) ℤ}

/-- Full projection of a binary TU kernel to a copy implies full projection
over the integers. Sign a preimage of each unit vector separately. -/
private theorem signedSumTrees_aux_project (tu : TU A) (f : Fin r → Fin n)
    (full : ∀ d, ∃ y ∈ binaryCycles A, y ∘ f = d) (a : Fin r → ℤ) :
    ∃ z, A *ᵥ z = 0 ∧ z ∘ f = a := by
  have unit (i : Fin r) : ∃ z : Fin n → ℤ, A *ᵥ z = 0 ∧ z ∘ f = Pi.single i 1 := by
    obtain ⟨x,hx,eq⟩ := full (Pi.single i 1)
    obtain ⟨y,hy,red,small⟩ := signedSumTrees_aux_lift tu hx
    refine ⟨y (f i) • y,by rw [mulVec_smul,hy,smul_zero],?_⟩
    funext j
    have h := (red (f j)).trans (congrFun eq j)
    by_cases e : j = i
    · subst j
      rcases small (f i) with g | g | g <;> simp [g] at h ⊢
    · rcases small (f j) with g | g | g <;> simp [Pi.single_eq_of_ne e,g] at h ⊢
  choose z hz ez using unit
  refine ⟨∑ i, a i • z i,?_,?_⟩
  · rw [mulVec_sum]
    simp only [mulVec_smul,hz,smul_zero,Finset.sum_const_zero]
  · funext j
    have w (i) : z i (f j) = (Pi.single i 1 : Fin r → ℤ) j := congrFun (ez i) j
    simp only [Function.comp_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,w]
    simp [Pi.single_apply]

/-- Correct the prescribed integral trace by adding twice a kernel vector. -/
private theorem signedSumTrees_aux_prescribe (tu : TU A) (f : Fin r → Fin n)
    (full : ∀ d, ∃ y ∈ binaryCycles A, y ∘ f = d) {x} (hx : x ∈ binaryCycles A)
    (a : Fin r → ℤ) (ha : ∀ i, (a i : ZMod 2) = x (f i)) :
    ∃ z : Fin n → ℤ, (A *ᵥ z = 0 ∧ ∀ i, (z i : ZMod 2) = x i) ∧ z ∘ f = a := by
  obtain ⟨y,hy,red,_⟩ := signedSumTrees_aux_lift tu hx
  have even (i) : (2 : ℤ) ∣ a i - y (f i) := by
    have h : ((a i - y (f i) : ℤ) : ZMod 2) = 0 := by simp [red,ha]
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp h
  choose w hw using even
  obtain ⟨z,hz,ez⟩ := signedSumTrees_aux_project tu f full w
  refine ⟨y + (2 : ℤ) • z,⟨by rw [mulVec_add,mulVec_smul,hz,hy,smul_zero,add_zero],
    fun i ↦ by simp [red,show (2 : ZMod 2) = 0 by decide]⟩,?_⟩
  funext i
  have h : z (f i) = w i := congrFun ez i
  simp only [Function.comp_apply, Pi.add_apply, Pi.smul_apply,smul_eq_mul,h,← hw]
  ring

variable (S : SignedSumTree n b l)

private abbrev signedSumTrees_aux_Family := ∀ u, Fin (S.cols u) → ℤ

private def signedSumTrees_aux_good (y : ∀ u, Fin (S.cols u) → ZMod 2)
    (u : Fin b) (v : Fin (S.cols u) → ℤ) :=
  S.A u *ᵥ v = 0 ∧ ∀ i, (v i : ZMod 2) = y u i

private def signedSumTrees_aux_match (z : signedSumTrees_aux_Family S) (j : Fin l) :=
  ∀ i, S.trace z j false i = S.sign j i * S.trace z j true i

private theorem signedSumTrees_aux_sign (signs : ∀ j i, S.sign j i = 1 ∨ S.sign j i = -1) (j i) :
    (S.sign j i : ZMod 2) = 1 := by
  rcases signs j i with eq | eq <;> simp [eq,CharTwo.neg_eq]

/-- Match lifts on a forest, keeping the chosen lift at a specified vertex. -/
private theorem signedSumTrees_aux_forest (copies : S.ValidCopies)
    (signs : ∀ j i, S.sign j i = 1 ∨ S.sign j i = -1)
    (bags : ∀ u, TU (S.A u) ∧ binaryCycles (S.A u) = S.cycles u)
    {x y} (hy : S.MatchedOn Set.univ x y)
    (J : Finset (Fin l)) (u : Fin b) (v : Fin (S.cols u) → ℤ) (hv : signedSumTrees_aux_good S y u v) :
    ∃ z : signedSumTrees_aux_Family S, (∀ a, signedSumTrees_aux_good S y a (z a)) ∧
      (∀ k ∈ J, signedSumTrees_aux_match S z k) ∧ z u = v := by
  have cyc (a) : y a ∈ binaryCycles (S.A a) := by rw [(bags a).2]; exact hy.1 a trivial
  induction J using Finset.induction_on generalizing u with
  | empty =>
    have localLift (a) : ∃ w, signedSumTrees_aux_good S y a w := by
      obtain ⟨w,e,p,_⟩ := signedSumTrees_aux_lift (bags a).1 (cyc a)
      exact ⟨w,e,p⟩
    choose w hw using localLift
    refine ⟨Function.update w u v,?_,by simp,Function.update_self ..⟩
    intro a
    by_cases h : a = u
    · subst a
      simpa using hv
    · rw [Function.update_of_ne h]
      exact hw a
  | @insert j J hj ih =>
    obtain ⟨z,hz,ag,eq⟩ := ih u v hv
    obtain ⟨s,hs⟩ : ∃ s, u ∈ S.subtree j s := by
      by_cases h : u ∈ S.subtree j true
      · exact ⟨true,h⟩
      · exact ⟨false,h⟩
    let d := fun i ↦ S.sign j i * S.trace z j s i
    have par (i) : (d i : ZMod 2) = S.trace y j (!s) i := by
      have e : ((S.trace z j s i : ℤ) : ZMod 2) = S.trace y j s i := (hz _).2 _
      dsimp only [d]
      rw [Int.cast_mul,signedSumTrees_aux_sign S signs,e,one_mul]
      cases s <;> simp [hy.2.2 j trivial trivial]
    let a := endpoint S.tree j (!s)
    have full : ∀ d, ∃ w ∈ binaryCycles (S.A a), w ∘ S.copy j (!s) = d := by
      rw [(bags a).2]
      exact (copies j (!s)).1
    obtain ⟨w,hw,ew⟩ := signedSumTrees_aux_prescribe (bags a).1 _ full (cyc a) d par
    obtain ⟨z',hz',ag',eq'⟩ := ih a w hw
    have trace : S.trace z' j (!s) = d := by
      change z' a ∘ S.copy j (!s) = d
      rw [eq',ew]
    let Z : signedSumTrees_aux_Family S := fun c ↦ if c ∈ S.subtree j s then z c else z' c
    have get (k t i) : S.trace Z k t i =
        if endpoint S.tree k t ∈ S.subtree j s then S.trace z k t i else S.trace z' k t i := by
      simp only [SumTree.trace,Function.comp_apply,Z,ite_apply]
    refine ⟨Z,fun c ↦ ?_,?_,(ite_eq_left hs).trans eq⟩
    · dsimp only [Z]
      split
      · exact hz c
      · exact hz' c
    intro k hk i
    rw [get,get]
    rcases Finset.mem_insert.mp hk with rfl | hk
    · rw [signedSumTrees_aux_across,signedSumTrees_aux_across]
      have e := congrFun trace i
      dsimp only [d] at e
      cases s
      · simp only [Bool.not_false] at e
        rcases signs k i with h | h <;> simp [e,h]
      · simpa using e
    · have h := signedSumTrees_aux_equal S.toSumTree j s (fun e ↦ hj (e.symm ▸ hk))
      by_cases p : S.tree.parent k ∈ S.subtree j s
      · rw [ite_eq_left (show endpoint S.tree k false ∈ _ from p),
          ite_eq_left (show endpoint S.tree k true ∈ _ from h.mp p)]
        exact ag k hk i
      · rw [ite_eq_right (show endpoint S.tree k false ∉ _ from p),
          ite_eq_right (show endpoint S.tree k true ∉ _ from mt h.mpr p)]
        exact ag' k hk i

/-- The integer recovery invariant implies the binary one. Surjectivity of
the copy projections allows prescribed lifts on the incoming edge. -/
private theorem signedSumTrees_aux_represents (copies : S.ValidCopies)
    (signs : ∀ j i, S.sign j i = 1 ∨ S.sign j i = -1)
    (bags : ∀ u, TU (S.A u) ∧ binaryCycles (S.A u) = S.cycles u)
    (tu : TU A) (recovers : S.Recovers A) : S.Represents (binaryCycles A) := by
  intro x
  constructor
  · intro hx
    obtain ⟨w,hw,red,_⟩ := signedSumTrees_aux_lift tu hx
    obtain ⟨z,hz,reals,edges⟩ := (recovers w).mp hw
    refine ⟨fun u i ↦ (z u i : ZMod 2),fun u _ ↦ ?_,fun e _ ↦ ?_,fun j _ _ ↦ ?_⟩
    · rw [← (bags u).2]
      exact signedSumTrees_aux_reduce (hz u)
    · dsimp only
      rw [reals,red]
    · funext i
      change ((S.trace z j false i : ℤ) : ZMod 2) = ((S.trace z j true i : ℤ) : ZMod 2)
      rw [edges,Int.cast_mul,signedSumTrees_aux_sign S signs,one_mul]
  · rintro ⟨y,hy⟩
    let u := S.tree.root
    obtain ⟨v,hv,p,_⟩ := signedSumTrees_aux_lift (bags u).1 (x := y u) (by
      rw [(bags u).2]
      exact hy.1 _ trivial)
    obtain ⟨z,hz,ag,_⟩ := signedSumTrees_aux_forest S copies signs bags hy Finset.univ u v ⟨hv,p⟩
    let w := fun e ↦ z (S.real e).1 (S.real e).2
    have hw : A *ᵥ w = 0 := (recovers w).mpr
      ⟨z,fun a ↦ (hz a).1,fun _ ↦ rfl,fun j ↦ ag j (Finset.mem_univ _)⟩
    have red : (fun e ↦ (w e : ZMod 2)) = x :=
      funext fun e ↦ ((hz _).2 _).trans (hy.2.1 e trivial)
    exact red ▸ signedSumTrees_aux_reduce hw

end TreeLifts

section SignedConstruction

open binaryDecomposition_aux_view GroupSFM.Machine.Run LaminarTrees
open StarRefinement (Bag Link Display)
open private key_owner label_at_end triangle_flow circulation from GroupOptimization.TU.StarRefinement
open private triangle_line from GroupOptimization.TU.LaminarTreeAlg

variable (D : signedSumTrees_aux_data)

private abbrev signedSumTrees_aux_tree := D.o.tree

private abbrev signedSumTrees_aux_B := Fin (signedSumTrees_aux_tree D).bags.length

private abbrev signedSumTrees_aux_J := Fin (signedSumTrees_aux_tree D).links.length

private abbrev signedSumTrees_aux_bag (u : signedSumTrees_aux_B D) := (signedSumTrees_aux_tree D).bags.get u

private abbrev signedSumTrees_aux_link (j : signedSumTrees_aux_J D) := (signedSumTrees_aux_tree D).links.get j

private abbrev signedSumTrees_aux_block (u : signedSumTrees_aux_B D) := block (signedSumTrees_aux_bag D u).rep (D.o.extra u)

private theorem signedSumTrees_aux_proper : (signedSumTrees_aux_tree D).proper D.n := by
  obtain ⟨_,_,h,_⟩ := D.h.2.2.1
  exact h

private theorem signedSumTrees_aux_shape : (signedSumTrees_aux_tree D).binaryShape D.n :=
  ⟨(signedSumTrees_aux_proper D).1,(signedSumTrees_aux_proper D).2.1,fun _ hl ↦ Verifier.permitted_length (signedSumTrees_aux_proper D) hl⟩

private abbrev signedSumTrees_aux_root := rooted (signedSumTrees_aux_shape D).1

private abbrev signedSumTrees_aux_end (j : signedSumTrees_aux_J D) (s : Bool) := endpoint (signedSumTrees_aux_root D) j s

private theorem signedSumTrees_aux_endAt (j : signedSumTrees_aux_J D) (s : Bool) :
    EndAt (signedSumTrees_aux_bag D (signedSumTrees_aux_end D j s)) (signedSumTrees_aux_link D j) :=
  (binaryDecomposition_aux_incidence (signedSumTrees_aux_shape D) _ j).mp (by
    cases s
    · exact .inl rfl
    · exact .inr rfl)

private theorem signedSumTrees_aux_distinct (j : signedSumTrees_aux_J D) : Injective (signedSumTrees_aux_end D j) := by
  have ne : (signedSumTrees_aux_root D).parent j ≠ (signedSumTrees_aux_root D).child j := by
    intro he
    exact (signedSumTrees_aux_root D).outside j (he.symm ▸ (signedSumTrees_aux_root D).inside j)
  intro s t
  cases s <;> cases t <;> simp [signedSumTrees_aux_end,endpoint,ne,Ne.symm ne]

private abbrev signedSumTrees_aux_loc (u : signedSumTrees_aux_B D) := Fin (signedSumTrees_aux_bag D u).edges

private def signedSumTrees_aux_copy (j : signedSumTrees_aux_J D) (s : Bool) :
    Fin (signedSumTrees_aux_link D j).keys.length → signedSumTrees_aux_loc D (signedSumTrees_aux_end D j s) := leg (signedSumTrees_aux_endAt D j s) rfl

private theorem signedSumTrees_aux_key (j : signedSumTrees_aux_J D) (s : Bool) (i) :
    (signedSumTrees_aux_bag D (signedSumTrees_aux_end D j s)).label (signedSumTrees_aux_copy D j s i) = (signedSumTrees_aux_link D j).keys.get i :=
  binaryDecomposition_aux_label_leg (signedSumTrees_aux_endAt D j s) rfl i

private theorem signedSumTrees_aux_inj (u) : Injective (signedSumTrees_aux_bag D u).label :=
  ((signedSumTrees_aux_shape D).2.1.1 _ (List.get_mem _ u)).1

private theorem signedSumTrees_aux_range (j : signedSumTrees_aux_J D) (s : Bool) :
    Set.range (signedSumTrees_aux_copy D j s) = (signedSumTrees_aux_bag D (signedSumTrees_aux_end D j s)).label ⁻¹' (signedSumTrees_aux_link D j).labels :=
  binaryDecomposition_aux_all_legs (signedSumTrees_aux_endAt D j s) rfl (signedSumTrees_aux_inj D _)

private theorem signedSumTrees_aux_found (a : Fin D.n) :
    ∃ u, ∃ i, (signedSumTrees_aux_bag D u).label i = a.val := by
  obtain ⟨b,⟨hb,ha⟩,_⟩ := (signedSumTrees_aux_shape D).2.1.2.1 a
  obtain ⟨u,rfl⟩ := List.mem_iff_get.mp hb
  exact ⟨u,ha⟩

private def signedSumTrees_aux_real (a : Fin D.n) : Σ u, signedSumTrees_aux_loc D u :=
  ⟨pick (signedSumTrees_aux_found D a),pick (pick_spec (signedSumTrees_aux_found D a))⟩

private abbrev signedSumTrees_aux_lab (p : Σ u, signedSumTrees_aux_loc D u) := (signedSumTrees_aux_bag D p.1).label p.2

private theorem signedSumTrees_aux_label (a) : signedSumTrees_aux_lab D (signedSumTrees_aux_real D a) = a.val :=
  pick_spec (pick_spec (signedSumTrees_aux_found D a))

private theorem signedSumTrees_aux_unique (a : Fin D.n) (u : signedSumTrees_aux_B D) (i : signedSumTrees_aux_loc D u)
    (h : (signedSumTrees_aux_bag D u).label i = a.val) : signedSumTrees_aux_real D a = ⟨u,i⟩ := by
  generalize eq : signedSumTrees_aux_real D a = p
  have e := signedSumTrees_aux_label D a
  rw [eq] at e
  rcases p with ⟨v,t⟩
  have same : signedSumTrees_aux_bag D v = signedSumTrees_aux_bag D u := ((signedSumTrees_aux_shape D).2.1.2.1 a).unique
    ⟨List.get_mem _ v, t,e⟩ ⟨List.get_mem _ u,i,h⟩
  obtain rfl : v = u := (List.Nodup.of_map _ (signedSumTrees_aux_shape D).1.2.1).injective_get same
  exact congrArg (Sigma.mk v) (signedSumTrees_aux_inj D v (e.trans h.symm))

private abbrev signedSumTrees_aux_virtual := Σ j : signedSumTrees_aux_J D, Bool × Fin (signedSumTrees_aux_link D j).keys.length

private def signedSumTrees_aux_at (p : signedSumTrees_aux_virtual D) : Σ u, signedSumTrees_aux_loc D u :=
  ⟨signedSumTrees_aux_end D p.1 p.2.1,signedSumTrees_aux_copy D p.1 p.2.1 p.2.2⟩

private theorem signedSumTrees_aux_virt (p) : signedSumTrees_aux_lab D (signedSumTrees_aux_at D p) = (signedSumTrees_aux_link D p.1).keys.get p.2.2 :=
  signedSumTrees_aux_key D _ _ _

private theorem signedSumTrees_aux_fresh (p) : D.n ≤ signedSumTrees_aux_lab D (signedSumTrees_aux_at D p) := by
  rw [signedSumTrees_aux_virt]
  exact (signedSumTrees_aux_shape D).2.1.2.2.2.1 _ (List.get_mem _ _) _ (List.get_mem _ _)

private theorem signedSumTrees_aux_owners (p q) (h : signedSumTrees_aux_lab D (signedSumTrees_aux_at D p) = signedSumTrees_aux_lab D (signedSumTrees_aux_at D q)) :
    p.1 = q.1 ∧ (signedSumTrees_aux_link D p.1).keys.get p.2.2 = (signedSumTrees_aux_link D q.1).keys.get q.2.2 := by
  rw [signedSumTrees_aux_virt,signedSumTrees_aux_virt] at h
  have own : signedSumTrees_aux_link D p.1 = signedSumTrees_aux_link D q.1 :=
    key_owner (signedSumTrees_aux_shape D).2.1.2.2.1 (List.get_mem _ _) (List.get_mem _ _)
      (List.get_mem _ _) (h.symm ▸ List.get_mem _ q.2.2)
  exact ⟨(List.Nodup.of_map _ (signedSumTrees_aux_shape D).1.2.2.1).injective_get own,h⟩

private theorem signedSumTrees_aux_place : Bijective (Sum.elim (signedSumTrees_aux_real D) (signedSumTrees_aux_at D)) := by
  have apart (a p) (eq : signedSumTrees_aux_real D a = signedSumTrees_aux_at D p) : False := by
    have z := signedSumTrees_aux_fresh D p
    rw [← eq,signedSumTrees_aux_label] at z
    exact a.isLt.not_ge z
  constructor
  · rintro (a|p) (b|q) e
    · apply congrArg Sum.inl
      exact Fin.ext ((signedSumTrees_aux_label D a).symm.trans ((congrArg (signedSumTrees_aux_lab D) e).trans (signedSumTrees_aux_label D b)))
    · exact (apart a q e).elim
    · exact (apart b p e.symm).elim
    apply congrArg Sum.inr
    rcases p with ⟨j,s,i⟩
    rcases q with ⟨k,t,l⟩
    change signedSumTrees_aux_at D ⟨j,s,i⟩ = signedSumTrees_aux_at D ⟨k,t,l⟩ at e
    obtain ⟨jk,eq⟩ := signedSumTrees_aux_owners D ⟨j,s,i⟩ ⟨k,t,l⟩ (congrArg (signedSumTrees_aux_lab D) e)
    change j = k at jk
    subst k
    have st : s = t := signedSumTrees_aux_distinct D j (congrArg Sigma.fst e)
    have il : i = l := ((List.nodup_flatMap.mp (signedSumTrees_aux_shape D).2.1.2.2.1).1 _
      (List.get_mem _ j)).injective_get eq
    rw [st,il]
  · rintro ⟨u,i⟩
    by_cases z : (signedSumTrees_aux_bag D u).label i < D.n
    · exact ⟨.inl ⟨_,z⟩,signedSumTrees_aux_unique D _ _ _ rfl⟩
    obtain ⟨l,hl,hi,hk⟩ := ((signedSumTrees_aux_shape D).2.1.2.2.2.2 _ (List.get_mem _ u) _
      (le_of_not_gt z)).mp ⟨i,rfl⟩
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hl
    have hu : ∃ s, signedSumTrees_aux_end D j s = u := by
      rcases (binaryDecomposition_aux_endpoints (signedSumTrees_aux_shape D)
        (binaryDecomposition_aux_oriented _) u j).mp hi with h|h
      · exact ⟨false,h⟩
      · exact ⟨true,h⟩
    obtain ⟨s,rfl⟩ := hu
    obtain ⟨a,rfl⟩ := (show i ∈ Set.range (signedSumTrees_aux_copy D j s) by rw [signedSumTrees_aux_range]; exact hk)
    exact ⟨.inr ⟨j,s,a⟩,rfl⟩

private def signedSumTrees_aux_base : SumTree (Fin D.n) (signedSumTrees_aux_tree D).bags.length (signedSumTrees_aux_tree D).links.length where
  tree := signedSumTrees_aux_root D
  cols u := (signedSumTrees_aux_bag D u).edges
  cycles u := binaryCycles (signedSumTrees_aux_block D u).matrix
  size j := (signedSumTrees_aux_link D j).keys.length
  arity j := (signedSumTrees_aux_shape D).2.2 _ (List.get_mem _ j)
  real := signedSumTrees_aux_real D
  copy := signedSumTrees_aux_copy D
  placement := signedSumTrees_aux_place D

private theorem signedSumTrees_aux_spec (u : signedSumTrees_aux_B D) : BagSpec (signedSumTrees_aux_tree D) (signedSumTrees_aux_bag D u) (D.o.extra u) :=
  D.h.2.2.2 u

private theorem signedSumTrees_aux_room (j : signedSumTrees_aux_J D) (s) :
    2 * (signedSumTrees_aux_link D j).keys.length + 1 ≤ (signedSumTrees_aux_bag D (signedSumTrees_aux_end D j s)).edges := by
  obtain ⟨_,M,_,_,ends,_⟩ := signedSumTrees_aux_spec D (signedSumTrees_aux_end D j s)
  have h := ends _ (List.get_mem _ j) (signedSumTrees_aux_endAt D j s).1
  have ar : (signedSumTrees_aux_link D j).keys.length = 0 ∨ (signedSumTrees_aux_link D j).keys.length = 1 ∨
      (signedSumTrees_aux_link D j).keys.length = 3 := (signedSumTrees_aux_base D).arity j
  change StarRefinement.ProperEnd _ M (signedSumTrees_aux_link D j) at h
  rcases ar with a|a|a <;> simp only [StarRefinement.ProperEnd,a] at h ⊢ <;> omega

open private mem_binary_span no_cocircuit span_survivors circuit_subsum from GroupOptimization.Matroid.Sums
open private action_eq_support_sum toFinset_sum_eq from GroupOptimization.TU.SignedFactorization

private theorem signedSumTrees_aux_sum {r e : ℕ} (A : Matrix (Fin r) (Fin e) (ZMod 2)) (z : Bits (Fin e)) :
    A *ᵥ z = BinaryMatroids.colSum A.col (support z) := by
  rw [action_eq_support_sum,← toFinset_sum_eq]
  rfl

private theorem signedSumTrees_aux_coindep {r e d : ℕ} {A : Matrix (Fin r) (Fin e) ℤ}
    {M : Matroid (Fin e)} (hm : SignedSums.RepresentsAll A M) (tu : TU A)
    (f : Fin d → Fin e) (hf : Injective f) (co : M.Coindep (Set.range f)) (w : Bits (Fin d)) :
    ∃ z ∈ binaryCycles A, z ∘ f = w := by
  let B := A.map (Int.castRingHom (ZMod 2))
  have hr : BinaryMatroids.Represents B M := (BinaryMatroids.tuReduction _ _ tu M).mp hm.2
  let x := Function.extend f w (0 : Bits (Fin e))
  have mem : B *ᵥ x ∈ Submodule.span (ZMod 2) (B.col '' (M.E \ Set.range f)) := by
    rw [span_survivors hr co,hm.1,signedSumTrees_aux_sum]
    exact (mem_binary_span B.col).mpr ⟨_,Set.subset_univ _,rfl⟩
  obtain ⟨Y,sub,eq⟩ := (mem_binary_span B.col).mp mem
  let v : Bits (Fin e) := Y.indicator (fun _ ↦ 1)
  have supp : support v = Y := by ext; simp [v,Function.mem_support]
  refine ⟨x - v,?_,?_⟩
  · change B *ᵥ (x - v) = 0
    rw [mulVec_sub,signedSumTrees_aux_sum B v,supp,eq,sub_self]
  · funext i
    have off : f i ∉ Y := fun h ↦ (sub h).2 (Set.mem_range_self _)
    change x (f i) - v (f i) = w i
    rw [show x (f i) = w i from hf.extend_apply _ _ _,show v (f i) = 0 from
      Set.indicator_of_notMem off _,sub_zero]

private theorem signedSumTrees_aux_supported {r e d : ℕ} {A : Matrix (Fin r) (Fin e) ℤ}
    {M : Matroid (Fin e)} (hm : SignedSums.RepresentsAll A M) (tu : TU A)
    (f : Fin d → Fin e) (hd : M.Indep (Set.range f) ∨ M.IsCircuit (Set.range f))
    {z} (hz : z ∈ binaryCycles A) (sub : support z ⊆ Set.range f) :
    z = 0 ∨ M.IsCircuit (Set.range f) ∧ z ∘ f = 1 := by
  by_cases e : z = 0
  · exact .inl e
  have ne : (support z).Nonempty := Function.support_nonempty_iff.mpr e
  let B := A.map (Int.castRingHom (ZMod 2))
  have hr : BinaryMatroids.Represents B M := (BinaryMatroids.tuReduction _ _ tu M).mp hm.2
  have zero : BinaryMatroids.colSum B.col (support z) = 0 := (signedSumTrees_aux_sum B z).symm.trans hz
  rcases hd with h|h
  · exact (BinaryMatroids.indep_iff_no_zero_sum.mp ((hr _ h.subset_ground).mp h)
      _ sub ne zero).elim
  have same := ((circuit_subsum hr h sub).mp zero).resolve_left ne.ne_empty
  refine .inr ⟨h,?_⟩
  funext i
  have nz : z (f i) ≠ 0 := show f i ∈ support z by rw [same]; exact Set.mem_range_self _
  change z (f i) = 1
  revert nz
  generalize z (f i) = a
  fin_cases a <;> intro h <;> first | rfl | exact (h rfl).elim

private theorem signedSumTrees_aux_copies : (signedSumTrees_aux_base D).ValidCopies := by
  intro j s
  let u := signedSumTrees_aux_end D j s
  let f := signedSumTrees_aux_copy D j s
  let d := (signedSumTrees_aux_link D j).keys.length
  let A := (signedSumTrees_aux_block D u).matrix
  let X := Set.range f
  obtain ⟨tu,M,hm,_,ends,_⟩ := signedSumTrees_aux_spec D u
  have endp := ends (signedSumTrees_aux_link D j) (List.get_mem _ j) (signedSumTrees_aux_endAt D j s).1
  have inj : Injective f := binaryDecomposition_aux_leg_inj (signedSumTrees_aux_endAt D j s) rfl
    ((List.nodup_flatMap.mp (signedSumTrees_aux_shape D).2.1.2.2.1).1 _ (List.get_mem _ j))
  have card : X.ncard = d := by rw [Set.ncard_range_of_injective inj];simp [d]
  have prop : M.Coindep X ∧ (if d = 3 then M.IsCircuit X else M.Indep X) := by
    have ground : X ⊆ M.E := by rw [hm.1];exact Set.subset_univ _
    have ex : X = (signedSumTrees_aux_bag D u).label ⁻¹' (signedSumTrees_aux_link D j).labels := signedSumTrees_aux_range D j s
    rcases (signedSumTrees_aux_base D).arity j with h|h|h
    · change d = 0 at h
      have e := (Set.ncard_eq_zero (Set.toFinite X)).mp (card.trans h)
      simp [e,h,Matroid.Coindep]
    · change d = 1 at h
      obtain ⟨i,hi⟩ := Set.ncard_eq_one.mp (card.trans h)
      have hp : ¬ M.IsLoop i ∧ ¬ M.IsColoop i := by
        simp only [StarRefinement.ProperEnd,show (signedSumTrees_aux_link D j).keys.length = 1 from h] at endp
        exact endp.2 i (by change i ∈ (signedSumTrees_aux_bag D u).label ⁻¹' (signedSumTrees_aux_link D j).labels
                           rw [← ex,hi];simp)
      have mem : i ∈ M.E := by rw [hm.1];trivial
      rw [hi,ite_eq_right (by omega : d ≠ 3)]
      exact ⟨(M.dual.isNonloop_of_not_isLoop mem hp.2).indep,
        (M.isNonloop_of_not_isLoop mem hp.1).indep⟩
    · change d = 3 at h
      simp only [StarRefinement.ProperEnd,show (signedSumTrees_aux_link D j).keys.length = 3 from h] at endp
      rw [ite_eq_left h]
      exact ⟨no_cocircuit ground (ex.symm ▸ endp.2.2),ex.symm ▸ endp.2.1⟩
  refine ⟨signedSumTrees_aux_coindep hm tu f inj prop.1,?_⟩
  intro w
  change Bits (Fin d) at w
  change w ∈ (if d = 3 then Submodule.span (ZMod 2) {1} else (⊥ : BinarySpace (Fin d))) ↔
    ∃ z ∈ binaryCycles A, support z ⊆ X ∧ z ∘ f = w
  constructor
  · intro hw
    by_cases hd : d = 3
    · rw [ite_eq_left hd,Submodule.mem_span_singleton] at hw
      obtain ⟨c,hc⟩ := hw
      subst w
      have circ : M.IsCircuit X := by simpa [hd] using prop.2
      let z : Bits (signedSumTrees_aux_loc D u) := fun i ↦ if i ∈ X then 1 else 0
      have hz : z ∈ binaryCycles A := by
        change A.map (Int.castRingHom (ZMod 2)) *ᵥ z = 0
        rw [signedSumTrees_aux_sum,show support z = X by ext; simp [z,Function.mem_support]]
        exact BinaryMatroids.circuit_sum ((BinaryMatroids.tuReduction _ _ tu M).mp hm.2) circ
      refine ⟨c • z,(binaryCycles A).smul_mem c hz,?_,?_⟩
      · intro i h
        by_contra n
        exact h (by simp [z,n])
      funext i
      have hi : f i ∈ X := Set.mem_range_self _
      change c * z (f i) = c * (1 : ZMod 2)
      rw [show z (f i) = 1 from ite_eq_left hi]
    · rw [ite_eq_right hd] at hw
      exact ⟨0,Submodule.zero_mem _,by simp,((Submodule.mem_bot (ZMod 2)).mp hw).symm⟩
  · rintro ⟨z,hz,supp,rfl⟩
    have typ := prop.2
    split at typ
    · rw [ite_eq_left (by assumption)]
      rcases signedSumTrees_aux_supported hm tu f (.inr typ) hz supp with rfl|⟨_,e⟩
      · exact Submodule.zero_mem _
      rw [e]
      exact Submodule.subset_span (Set.mem_singleton _)
    rcases signedSumTrees_aux_supported hm tu f (.inl typ) hz supp with rfl|⟨hc,_⟩
    · exact Submodule.zero_mem _
    exact (hc.not_indep typ).elim

/-- In the first signed R₁₀ tableau, send the basis columns to complements
of consecutive pairs. The other five become complements of the diagonals. -/
private def signedSumTrees_aux_ten : Fin 10 → Fin 5 → ZMod 2 :=
  ![![0,0,1,1,1],
    ![1,0,0,1,1],
    ![1,1,0,0,1],
    ![1,1,1,0,0],
    ![0,1,1,1,0],
    ![1,1,0,1,0],
    ![0,1,1,0,1],
    ![1,0,1,1,0],
    ![0,1,0,1,1],
    ![1,0,1,0,1]]

private def signedSumTrees_aux_change : Matrix (Fin 5) (Fin 5) (ZMod 2) :=
  !![0,1,1,1,0; 0,0,1,1,1; 1,0,0,1,1; 1,1,0,0,1; 1,1,1,0,0]

private theorem signedSumTrees_aux_weights :
    Set.range signedSumTrees_aux_ten = {v : Fin 5 → ZMod 2 | (support v).ncard = 3} := by
  have test : ∀ a b c d e : ZMod 2, let v := ![a,b,c,d,e]
      (∃ i, ∀ j, signedSumTrees_aux_ten i j = v j) ↔ (Finset.univ.filter (fun j ↦ v j ≠ 0)).card = 3 := by
    decide +kernel
  ext v
  have h := test (v 0) (v 1) (v 2) (v 3) (v 4)
  have e : ![v 0,v 1,v 2,v 3,v 4] = v := by funext i;fin_cases i <;> rfl
  rw [e] at h
  have same : (support v).toFinset = Finset.univ.filter (fun j ↦ v j ≠ 0) := by
    ext; simp [Function.mem_support]
  simp only [Set.mem_range,Set.mem_ofPred_eq,Set.ncard_eq_toFinset_card',same]
  exact (exists_congr fun _ ↦ funext_iff).trans h

private theorem signedSumTrees_aux_changeInj : Injective signedSumTrees_aux_change.mulVecLin := by
  let L : Matrix (Fin 5) (Fin 5) (ZMod 2) :=
    !![1,1,0,1,0; 0,1,1,0,1; 1,0,1,1,0; 0,1,0,1,1; 1,0,1,0,1]
  have eq : L * signedSumTrees_aux_change = 1 := by
    ext i j
    rw [Matrix.one_apply]
    revert i j
    unfold L
    decide +kernel
  intro x y h
  have q := congrArg (L *ᵥ ·) h
  simpa only [mulVecLin_apply,mulVec_mulVec,eq,one_mulVec] using q

private theorem signedSumTrees_aux_rten {e r : ℕ} {A : Matrix (Fin r) (Fin e) ℤ}
    (tu : TU A) {M : Matroid (Fin e)} (rep : SignedSums.RepresentsAll A M)
    {cls} (h : ParallelR10 M cls) (x : Bits (Fin e)) :
    x ∈ binaryCycles A ↔ ∑ i, x i • signedSumTrees_aux_ten (cls i) = 0 := by
  let R := (BinaryMatroids.tableau BinaryMatroids.r10Block).map (fun z ↦ (z : ZMod 2))
  have change (i : Fin 10) : signedSumTrees_aux_change.mulVecLin (R.col i) = signedSumTrees_aux_ten i := by
    funext j
    revert i j
    unfold R
    decide +kernel
  let B := R.submatrix id cls
  have eq : ∑ i, x i • signedSumTrees_aux_ten (cls i) = signedSumTrees_aux_change.mulVecLin (B *ᵥ x) := by
    have sum : B *ᵥ x = ∑ i, x i • B.col i := by
      funext j; rw [Matrix.mulVec]; simp [dotProduct,Finset.sum_apply,mul_comm]
    rw [sum,map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul];exact congrArg (x i • ·) (change _).symm
  rw [eq,map_eq_zero_iff _ signedSumTrees_aux_changeInj]
  have ok {p} (W : Matrix (Fin p) (Fin e) (ZMod 2)) (hr : BinaryMatroids.Represents W M) :
      W *ᵥ x = 0 ↔ BinaryMatroids.IsCycle M (support x) := by
    rw [signedSumTrees_aux_sum,BinaryMatroids.binaryCycles _ _ _ hr,and_iff_right (rep.1.symm ▸ Set.subset_univ _)]
    rfl
  exact (ok _ ((BinaryMatroids.tuReduction _ _ tu M).mp rep.2)).trans (ok B h.2).symm

private def signedSumTrees_aux_model {e} (d : Display e) : Supplement d → BagModel e :=
  match d with
  | .graphic v G => fun _ ↦ .graphic v G
  | .cographic v G => fun _ ↦ .cographic v G
  | .matrix .. => fun cls ↦ .rTen (signedSumTrees_aux_ten ∘ cls)

private theorem signedSumTrees_aux_tri (u : signedSumTrees_aux_B D) {X} (h : (signedSumTrees_aux_base D).VirtualTriangle u X) :
    ∃ l ∈ (signedSumTrees_aux_tree D).links, StarRefinement.Link.incident l (signedSumTrees_aux_bag D u).id ∧
      l.keys.length = 3 ∧ X = (signedSumTrees_aux_bag D u).label ⁻¹' l.labels := by
  rcases h with ⟨j,s,hs,eq,rfl⟩
  subst u
  exact ⟨signedSumTrees_aux_link D j,List.get_mem _ j,(signedSumTrees_aux_endAt D j s).1,hs,signedSumTrees_aux_range D j s⟩

private theorem signedSumTrees_aux_hasCol (u : signedSumTrees_aux_B D) : Nonempty (signedSumTrees_aux_loc D u) := by
  let P := fun i ↦ Nonempty (signedSumTrees_aux_loc D i)
  have ends (j s) : P (signedSumTrees_aux_end D j s) := by
    have a := signedSumTrees_aux_room D j s
    exact ⟨⟨0,by omega⟩⟩
  have step (j) : P ((signedSumTrees_aux_root D).parent j) ↔ P ((signedSumTrees_aux_root D).child j) :=
    iff_of_true (ends j false) (ends j true)
  by_contra q
  have off : ¬ P (signedSumTrees_aux_root D).root := fun h ↦ q ((signedSumTrees_aux_root D).connected P h step u)
  let p := signedSumTrees_aux_real D ⟨0,D.pos⟩
  exact (signedSumTrees_aux_root D).connected (fun i ↦ ¬ P i) off (fun j ↦ not_congr (step j)) p.1 ⟨p.2⟩

private theorem signedSumTrees_aux_connected {v e} (G : Polyhedra.Digraph v e) (ne : Nonempty (Fin e))
    (hc : Polyhedra.Digraph.Connected G) : ArcEndpoints.Connected G := by
  have : Nonempty (Fin v) := ne.map G.head
  refine ⟨fun x y ↦ ?_⟩
  have h := hc x y
  induction h with
  | rel x y e =>
    by_cases a : x = y
    · subst y; exact .rfl
    obtain ⟨i,_,p,q⟩ := e
    exact SimpleGraph.Adj.reachable ⟨a,.inl ⟨i,p,q⟩⟩
  | refl => exact .rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

private theorem signedSumTrees_aux_modelOK (u : signedSumTrees_aux_B D) :
    (signedSumTrees_aux_model (signedSumTrees_aux_bag D u).rep (D.o.extra u)).Valid (signedSumTrees_aux_block D u).matrix
      ((signedSumTrees_aux_base D).cycles u) ((signedSumTrees_aux_base D).VirtualTriangle u) := by
  obtain ⟨tu,M,rep,_,_,spec⟩ := signedSumTrees_aux_spec D u
  suffices aux : ∀ (d : Display (signedSumTrees_aux_bag D u).edges) (s : Supplement d),
      TU (block d s).matrix → SignedSums.RepresentsAll (block d s).matrix M →
      DisplaySpec (signedSumTrees_aux_tree D) (signedSumTrees_aux_bag D u) M d s →
      (signedSumTrees_aux_model d s).Valid (block d s).matrix (binaryCycles (block d s).matrix)
        ((signedSumTrees_aux_base D).VirtualTriangle u) from aux _ _ tu rep spec
  intro d
  cases d with
  | graphic v G =>
    intro b ht hm hd
    refine ⟨hd.1,fun x ↦ (hd.2.1 x).trans (signedSumTrees_aux_outflow G x),?_⟩
    intro X h
    obtain ⟨l,hl,hi,he,rfl⟩ := signedSumTrees_aux_tri D u h
    exact hd.2.2 _ hl hi he
  | cographic v G =>
    intro b ht hm hd
    refine ⟨signedSumTrees_aux_connected G (signedSumTrees_aux_hasCol D u) hd.1,hd.2.1,hd.2.2.1,?_⟩
    intro X h
    obtain ⟨l,hl,hi,he,rfl⟩ := signedSumTrees_aux_tri D u h
    obtain ⟨card,w,e,g⟩ := hd.2.2.2 l hl hi he
    exact ⟨card,w,e,g.imp (fun k i hi ↦ (k.1 i hi).1) (fun k i hi ↦ (k.1 i hi).1)⟩
  | matrix r A =>
    intro b ht hm hd
    refine ⟨?_,?_,signedSumTrees_aux_rten ht hm hd.1⟩
    · intro X h
      obtain ⟨l,hl,hi,he,_⟩ := signedSumTrees_aux_tri D u h
      have := hd.2 _ hl hi
      omega
    · rw [← signedSumTrees_aux_weights]
      exact Set.ext fun v ↦ ⟨fun ⟨i,h⟩ ↦ ⟨b i,h⟩,fun ⟨j,h⟩ ↦ by
        obtain ⟨i,rfl⟩ := hd.1.1 j
        exact ⟨i,h⟩⟩

private theorem signedSumTrees_aux_positive {r e} {d : BagModel e} {A : Matrix (Fin r) (Fin e) ℤ}
    {K : BinarySpace (Fin e)} {P} (ok : d.Valid A K P) {X} (tri : P X) :
    A *ᵥ X.indicator (fun _ ↦ (1 : ℤ)) = 0 := by
  cases d with
  | rTen _ => exact (ok.1 X tri).elim
  | graphic v G =>
    apply (ok.2.1 _).mpr
    rw [← signedSumTrees_aux_outflow]
    have h := (triangle_flow (ok.2.2 X tri) (X.indicator (fun _ ↦ (1 : ℤ)))
      (fun _ hi ↦ Set.indicator_of_notMem hi _)).mpr ⟨1,fun _ hi ↦ Set.indicator_of_mem hi _⟩
    simpa [circulation] using h
  | cographic v G =>
    apply (ok.2.2.1 _).mpr
    obtain ⟨_,w,eq,sign⟩ := ok.2.2.2 X tri
    rcases sign with h|h
    · refine ⟨fun u ↦ if u = w then -1 else 0, fun i ↦ ?_⟩
      by_cases hi : i ∈ X
      · have t := h i hi
        have ne : G.head i ≠ w := t ▸ Ne.symm (ok.2.1 i)
        simp [Set.indicator_of_mem hi,ne,t]
      have f := hi
      rw [eq] at f
      simp only [Set.mem_ofPred_eq,not_or] at f
      simp [Set.indicator_of_notMem hi,f.1,f.2]
    · refine ⟨fun u ↦ if u = w then 1 else 0, fun i ↦ ?_⟩
      by_cases hi : i ∈ X
      · have t := h i hi
        have ne : G.tail i ≠ w := t ▸ ok.2.1 i
        simp [Set.indicator_of_mem hi,ne,t]
      have f := hi
      rw [eq] at f
      simp only [Set.mem_ofPred_eq,not_or] at f
      simp [Set.indicator_of_notMem hi,f.1,f.2]

private def signedSumTrees_aux_neg (j : signedSumTrees_aux_J D) (s : Bool) (i : Fin (signedSumTrees_aux_link D j).keys.length) :=
  (signedSumTrees_aux_bag D (signedSumTrees_aux_end D j s)).neg (signedSumTrees_aux_copy D j s i)

private def signedSumTrees_aux_mult (j : signedSumTrees_aux_J D) (i : Fin (signedSumTrees_aux_link D j).keys.length) : ℤ :=
  if signedSumTrees_aux_neg D j false i = signedSumTrees_aux_neg D j true i then 1 else -1

private theorem signedSumTrees_aux_signEq (j i) (a b : ℤ) :
    a = signedSumTrees_aux_mult D j i * b ↔ StarRefinement.signed (signedSumTrees_aux_neg D j false i) a =
      StarRefinement.signed (signedSumTrees_aux_neg D j true i) b := by
  unfold signedSumTrees_aux_mult
  cases signedSumTrees_aux_neg D j false i <;> cases signedSumTrees_aux_neg D j true i <;>
    simp [StarRefinement.signed,neg_eq_iff_eq_neg]

private theorem signedSumTrees_aux_allows (u : signedSumTrees_aux_B D) (w : ℕ → ℤ) :
    (signedSumTrees_aux_bag D u).allows w ↔ (signedSumTrees_aux_block D u).matrix *ᵥ Verifier.coords (signedSumTrees_aux_bag D u) w = 0 := by
  obtain ⟨tu,M,rep,_,_,spec⟩ := signedSumTrees_aux_spec D u
  rw [Verifier.allows_iff]
  exact (Verifier.display_spec tu rep spec).2 _

private theorem signedSumTrees_aux_uniform (j : signedSumTrees_aux_J D) (s : Bool)
    (len : (signedSumTrees_aux_link D j).keys.length = 3) (w : ℕ → ℤ)
    (hw : Verifier.Ker (signedSumTrees_aux_tree D) w) (off : ∀ a ∉ (signedSumTrees_aux_link D j).keys, w a = 0) (i k) :
    StarRefinement.signed (signedSumTrees_aux_neg D j s i) (w ((signedSumTrees_aux_link D j).keys.get i)) =
    StarRefinement.signed (signedSumTrees_aux_neg D j s k) (w ((signedSumTrees_aux_link D j).keys.get k)) := by
  let u := signedSumTrees_aux_end D j s
  let X := (signedSumTrees_aux_bag D u).label ⁻¹' (signedSumTrees_aux_link D j).labels
  have tri : (signedSumTrees_aux_base D).VirtualTriangle u X := ⟨j,s,len,rfl,(signedSumTrees_aux_range D j s).symm⟩
  obtain ⟨_,M,rep,_,ends,_⟩ := signedSumTrees_aux_spec D u
  have endp := ends (signedSumTrees_aux_link D j) (List.get_mem _ j) (signedSumTrees_aux_endAt D j s).1
  simp only [StarRefinement.ProperEnd,len] at endp
  let z := Verifier.coords (signedSumTrees_aux_bag D u) w
  have ht : (signedSumTrees_aux_block D u).matrix *ᵥ z = 0 := (signedSumTrees_aux_allows D u w).mp
    ((Verifier.allows_iff _ _).mpr (hw _ (List.get_mem _ u)))
  have zero : ∀ i ∉ X, z i = 0 := by
    intro a ha
    have t := off _ ha
    simp only [z,Verifier.coords,t,StarRefinement.signed,neg_zero,ite_self]
  have line := (triangle_line rep endp.2.1 (signedSumTrees_aux_positive (signedSumTrees_aux_modelOK D u) tri) zero).mp ht
  have mem (a) : signedSumTrees_aux_copy D j s a ∈ X := by
    change (signedSumTrees_aux_bag D (signedSumTrees_aux_end D j s)).label _ ∈ (signedSumTrees_aux_link D j).keys
    rw [signedSumTrees_aux_key]
    exact List.get_mem _ _
  have e := line _ (mem i) _ (mem k)
  simpa only [z,Verifier.coords,u,signedSumTrees_aux_key,signedSumTrees_aux_neg] using e

private theorem signedSumTrees_aux_common (j : signedSumTrees_aux_J D) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∀ i, signedSumTrees_aux_mult D j i = ε := by
  let l := signedSumTrees_aux_link D j
  by_cases h : Nonempty (Fin l.keys.length)
  · obtain ⟨a⟩ := h
    refine ⟨signedSumTrees_aux_mult D j a,by unfold signedSumTrees_aux_mult;split <;> simp,fun i ↦ ?_⟩
    have ar : l.keys.length = 0 ∨ l.keys.length = 1 ∨ l.keys.length = 3 := (signedSumTrees_aux_base D).arity j
    by_cases len : l.keys.length = 3
    · obtain ⟨w,hw,unit,off⟩ := Verifier.common_line D.h (List.get_mem _ j) len
      have eq := signedSumTrees_aux_uniform D j false len w hw off i a
      have eq' := signedSumTrees_aux_uniform D j true len w hw off i a
      have t := unit _ (List.get_mem l.keys a)
      have t' := unit _ (List.get_mem l.keys i)
      unfold signedSumTrees_aux_mult
      unfold StarRefinement.signed at eq eq'
      dsimp only [l] at t t'
      grind
    have same : i = a := Fin.ext (by have := a.isLt; have h' : i.val < l.keys.length := i.isLt; omega)
    rw [same]
  exact ⟨1,.inl rfl,fun i ↦ (h ⟨i⟩).elim⟩

private def signedSumTrees_aux_result : SignedSumTree D.n (signedSumTrees_aux_tree D).bags.length (signedSumTrees_aux_tree D).links.length where
  toSumTree := signedSumTrees_aux_base D
  rows u := (signedSumTrees_aux_block D u).rows
  A u := (signedSumTrees_aux_block D u).matrix
  model u := signedSumTrees_aux_model (signedSumTrees_aux_bag D u).rep (D.o.extra u)
  sign := signedSumTrees_aux_mult D

private abbrev signedSumTrees_aux_localVal (z : ∀ u, signedSumTrees_aux_loc D u → ℤ) (p : Σ u, signedSumTrees_aux_loc D u) :=
  StarRefinement.signed ((signedSumTrees_aux_bag D p.1).neg p.2) (z p.1 p.2)

private theorem signedSumTrees_aux_realSign (a) :
    (signedSumTrees_aux_bag D (signedSumTrees_aux_real D a).1).neg (signedSumTrees_aux_real D a).2 = false :=
  ((signedSumTrees_aux_proper D).2.1.1 _ (List.get_mem _ _)).2 _ (show signedSumTrees_aux_lab D (signedSumTrees_aux_real D a) < D.n by
    rw [signedSumTrees_aux_label];exact a.isLt)

private theorem signedSumTrees_aux_consistent (z : ∀ u, signedSumTrees_aux_loc D u → ℤ)
    (edges : ∀ j i, (signedSumTrees_aux_base D).trace z j false i = signedSumTrees_aux_mult D j i * (signedSumTrees_aux_base D).trace z j true i)
    (p q : Σ u, signedSumTrees_aux_loc D u) (eq : signedSumTrees_aux_lab D p = signedSumTrees_aux_lab D q) :
    signedSumTrees_aux_localVal D z p = signedSumTrees_aux_localVal D z q := by
  have apart (a w) (he : signedSumTrees_aux_lab D (signedSumTrees_aux_real D a) = signedSumTrees_aux_lab D (signedSumTrees_aux_at D w)) : False := by
    have h := signedSumTrees_aux_fresh D w
    rw [← he,signedSumTrees_aux_label] at h
    exact a.isLt.not_ge h
  obtain ⟨a,rfl⟩ := (signedSumTrees_aux_place D).2 p
  obtain ⟨b,rfl⟩ := (signedSumTrees_aux_place D).2 q
  rcases a with a|⟨j,s,i⟩ <;> rcases b with b|⟨k,t,l⟩
  · have e := Fin.ext ((signedSumTrees_aux_label D a).symm.trans (eq.trans (signedSumTrees_aux_label D b)))
    rw [e]
  · exact (apart a _ eq).elim
  · exact (apart b _ eq.symm).elim
  obtain ⟨jk,keyeq⟩ := signedSumTrees_aux_owners D ⟨j,s,i⟩ ⟨k,t,l⟩ eq
  change j = k at jk
  subst k
  obtain rfl : i = l := ((List.nodup_flatMap.mp (signedSumTrees_aux_shape D).2.1.2.2.1).1 _
    (List.get_mem _ j)).injective_get keyeq
  have e := (signedSumTrees_aux_signEq D j i _ _).mp (edges j i)
  cases s <;> cases t <;> first | rfl | exact e | exact e.symm

private theorem signedSumTrees_aux_recover : (signedSumTrees_aux_result D).Recovers D.A := by
  intro x
  obtain ⟨M,hm,h⟩ := D.h.2.2.1
  rw [← h.2.2.1 x]
  constructor
  · rintro ⟨w,real,ok⟩
    let z := fun u ↦ Verifier.coords (signedSumTrees_aux_bag D u) w
    refine ⟨z,fun u ↦ (signedSumTrees_aux_allows D u w).mp (ok _ (List.get_mem _ u)),?_,?_⟩
    · intro a
      change StarRefinement.signed ((signedSumTrees_aux_bag D (signedSumTrees_aux_real D a).1).neg (signedSumTrees_aux_real D a).2)
        (w (signedSumTrees_aux_lab D (signedSumTrees_aux_real D a))) = x a
      rw [signedSumTrees_aux_realSign,signedSumTrees_aux_label,real]
      rfl
    · intro j i
      apply (signedSumTrees_aux_signEq D j i _ _).mpr
      have read (s) : (signedSumTrees_aux_base D).trace z j s i =
          StarRefinement.signed (signedSumTrees_aux_neg D j s i) (w ((signedSumTrees_aux_link D j).keys.get i)) := by
        change StarRefinement.signed (signedSumTrees_aux_neg D j s i)
          (w ((signedSumTrees_aux_bag D (signedSumTrees_aux_end D j s)).label (signedSumTrees_aux_copy D j s i))) = _
        exact congrArg (fun a ↦ StarRefinement.signed (signedSumTrees_aux_neg D j s i) (w a)) (signedSumTrees_aux_key D j s i)
      change StarRefinement.signed _ ((signedSumTrees_aux_base D).trace z j false i) =
        StarRefinement.signed _ ((signedSumTrees_aux_base D).trace z j true i)
      rw [read,read,Verifier.sign_invol,Verifier.sign_invol]
  · rintro ⟨z,bags,real,edges⟩
    let w := Function.extend (signedSumTrees_aux_lab D) (signedSumTrees_aux_localVal D z) 0
    have get (p) : w (signedSumTrees_aux_lab D p) = signedSumTrees_aux_localVal D z p := by
      unfold w Function.extend
      split
      · next h => exact signedSumTrees_aux_consistent D z edges _ p (Classical.choose_spec h)
      · next h => exact (h ⟨p,rfl⟩).elim
    refine ⟨w,fun a ↦ ?_,?_⟩
    · rw [← signedSumTrees_aux_label D a,get]
      change StarRefinement.signed ((signedSumTrees_aux_bag D (signedSumTrees_aux_real D a).1).neg (signedSumTrees_aux_real D a).2) _ = _
      rw [signedSumTrees_aux_realSign]
      exact real a
    intro b hb
    obtain ⟨u,rfl⟩ := List.mem_iff_get.mp hb
    apply (signedSumTrees_aux_allows D u w).mpr
    have same : Verifier.coords (signedSumTrees_aux_bag D u) w = z u := by
      funext i
      change StarRefinement.signed ((signedSumTrees_aux_bag D u).neg i) (w (signedSumTrees_aux_lab D ⟨u,i⟩)) = _
      rw [get]
      exact Verifier.sign_invol _ _
    rw [same]
    exact bags u

section OrientationCode

open binaryDecomposition_aux_view.Orient

variable {Ω : Type*} {E : Env Ω} {T : Ω → StarRefinement.SumTree} {j : ∀ u, Fin (T u).links.length}

private theorem signedSumTrees_aux_bagIndex {a : Ω → ℕ} (hb : SP E (fun u ↦ .list .signedBag (T u).bags))
    (ha : SP E (fun u ↦ .rat (a u)))
    (hx : ∀ u, ∃ i, ((T u).bags.get i).id = a u) :
    SP E (fun u ↦ .idx (pick (hx u)).val) := by
  refine hb.len.selectIndex (R := fun u i ↦ ((T u).bags.get i).id = a u) hx ?_
  intro _ l hi
  have h := (hb.pull l).listGet (i := fun i ↦ i.2) hi
  exact h.fst.fst.sameName (ha.pull l)

variable (ht : SP E (fun u ↦ .signedTree (T u))) (h : ∀ u, (T u).topology)

include ht

private theorem signedSumTrees_aux_linkEnds (hj : SP E (fun u ↦ .idx (j u).val)) :
    SP E (fun u ↦ .pair (.idx (left (h u) (j u)).val) (.idx (right (h u) (j u)).val)) := by
  have hn := (ht.snd.listGet (i := j) hj).fst.snd
  exact (signedSumTrees_aux_bagIndex ht.fst hn.fst (fun u ↦ binaryDecomposition_aux_left_exists (h u) (j u))).both
    (signedSumTrees_aux_bagIndex ht.fst hn.snd fun u ↦ binaryDecomposition_aux_right_exists (h u) (j u))

private theorem signedSumTrees_aux_orientEdges (hj : SP E (fun u ↦ .idx (j u).val)) :
    SP E (fun u ↦ .list .arc (edges (h u) (j u))) := by
  refine ht.snd.len.finRange.listMap (f := fun u ↦ arcAt (h u) (j u)) ?_
  intro D l hi
  have hw := signedSumTrees_aux_linkEnds (ht.pull l) (fun i ↦ h i.1) hi
  exact ((hi.eqFin (hj.pull l)).ite ((zero D).both (zero D)) hw).congr fun i ↦ by
    unfold arcAt
    split <;> rfl

private theorem signedSumTrees_aux_orientRules (hj : SP E (fun u ↦ .idx (j u).val)) :
    SP E (fun u ↦ .presentation (rules (h u) (j u))) := by
  have he := signedSumTrees_aux_orientEdges ht h hj
  have ha := ht.fst.len.empty
  exact (no E).both ((ha.both ha).both
    (he.append (he.listMap fun _ _ hi ↦ hi.snd.both hi.fst)))

private theorem signedSumTrees_aux_orientSide (hj : SP E (fun u ↦ .idx (j u).val)) :
    SP E (fun u ↦ .mask (shore (h u) (j u))) := by
  have hs := ht.fst.len.empty.insert (i := fun u ↦ root (h u)) (zero E)
  exact (signedSumTrees_aux_orientRules ht h hj).closure (hs.congr fun _ ↦ by simp)

private theorem signedSumTrees_aux_branchEnds :
    SP E (fun u ↦ .branchEnds (rooted (h u))) := by
  refine (zero E).both (ht.snd.len.vec fun _ l hj ↦ ?_)
  have hu := signedSumTrees_aux_linkEnds (ht.pull l) (fun i ↦ h i.1) hj
  have hx := signedSumTrees_aux_orientSide (ht.pull l) (fun i ↦ h i.1) hj
  have hm := hx.mem hu.fst
  refine ((hm.ite hu.fst hu.snd).both (hm.ite hu.snd hu.fst)).congr fun i ↦ ?_
  simp only [rooted,parent,child]
  split <;> rfl

end OrientationCode

section PackingCode

variable {Ω : Type} {E : Env Ω} {d : Ω → signedSumTrees_aux_data} {u : ∀ w, signedSumTrees_aux_B (d w)}
  {j : ∀ w, signedSumTrees_aux_J (d w)} {a : ∀ w, Fin (d w).n}
  {i : ∀ w, Fin (signedSumTrees_aux_link (d w) (j w)).keys.length}

private theorem signedSumTrees_aux_bagCode (ho : SP E (fun w ↦ .decomposition (d w).o))
    (hu : SP E (fun w ↦ .idx (u w).val)) :
    SP E (fun w ↦ .signedBag (signedSumTrees_aux_bag (d w) (u w))) :=
  ho.fst.fst.listGet (i := u) hu

private theorem signedSumTrees_aux_linkCode (ho : SP E (fun w ↦ .decomposition (d w).o))
    (hj : SP E (fun w ↦ .idx (j w).val)) :
    SP E (fun w ↦ .signedLink (signedSumTrees_aux_link (d w) (j w))) :=
  ho.fst.snd.listGet (i := j) hj

private theorem signedSumTrees_aux_locCode {b : Ω → Bag} {x : Ω → ℕ}
    (hb : SP E (fun w ↦ .signedBag (b w))) (hx : SP E (fun w ↦ .rat (x w)))
    (ex : ∀ w, ∃ i, (b w).label i = x w) :
    SP E (fun w ↦ .idx (pick (ex w)).val) := by
  refine hb.fst.snd.selectIndex (R := fun w i ↦ (b w).label i = x w) ex ?_
  intro F l hi
  exact ((hb.snd.fst.fst.pull l).get (i := fun p ↦ p.2) hi).sameName (hx.pull l)

private theorem signedSumTrees_aux_realCode (ho : SP E (fun w ↦ .decomposition (d w).o))
    (ha : SP E (fun w ↦ .idx (a w).val)) :
    SP E (fun w ↦ .pair (.idx (signedSumTrees_aux_real (d w) (a w)).1.val) (.idx (signedSumTrees_aux_real (d w) (a w)).2.val)) := by
  have found := fun w ↦ signedSumTrees_aux_found (d w) (a w)
  have owner : SP E (fun w ↦ .idx (pick (found w)).val) := by
    refine ho.fst.fst.len.selectIndex (R := fun w v ↦ ∃ i, (signedSumTrees_aux_bag (d w) v).label i = (a w).val) found ?_
    intro F l hv
    have b := signedSumTrees_aux_bagCode (E := F) (d := fun p ↦ d p.1) (u := fun p ↦ p.2) (ho.pull l) hv
    refine b.fst.snd.any (R := fun p i ↦ (signedSumTrees_aux_bag (d p.1) p.2).label i = (a p.1).val) ?_
    intro G r hi
    exact ((b.snd.fst.fst.pull r).get (i := fun p ↦ p.2) hi).sameName (ha.castQ.pull (r.trans l))
  have b := signedSumTrees_aux_bagCode (d := d) (u := fun w ↦ pick (found w)) ho owner
  exact owner.both (signedSumTrees_aux_locCode b ha.castQ (fun w ↦ pick_spec (found w)))

private theorem signedSumTrees_aux_endCode (ho : SP E (fun w ↦ .decomposition (d w).o))
    (hj : SP E (fun w ↦ .idx (j w).val)) (s : Bool) :
    SP E (fun w ↦ .idx (signedSumTrees_aux_end (d w) (j w) s).val) := by
  have h := (signedSumTrees_aux_branchEnds (T := fun w ↦ signedSumTrees_aux_tree (d w)) ho.fst
    (fun w ↦ (signedSumTrees_aux_shape (d w)).1)).snd.get (i := j) hj
  cases s
  · exact h.fst
  · exact h.snd

private theorem signedSumTrees_aux_copyCode (ho : SP E (fun w ↦ .decomposition (d w).o))
    (hj : SP E (fun w ↦ .idx (j w).val)) (hi : SP E (fun w ↦ .idx (i w).val)) (s : Bool) :
    SP E (fun w ↦ .pair (.idx (signedSumTrees_aux_copy (d w) (j w) s (i w)).val)
        (.bit (signedSumTrees_aux_neg (d w) (j w) s (i w)))) := by
  let b := fun w ↦ signedSumTrees_aux_bag (d w) (signedSumTrees_aux_end (d w) (j w) s)
  have hb : SP E (fun w ↦ .signedBag (b w)) := signedSumTrees_aux_bagCode (d := d)
    (u := fun w ↦ signedSumTrees_aux_end (d w) (j w) s) ho (signedSumTrees_aux_endCode ho hj s)
  have hx := (signedSumTrees_aux_linkCode ho hj).snd.listGet (i := i) hi
  have leg : SP E (fun w ↦ .idx (signedSumTrees_aux_copy (d w) (j w) s (i w)).val) :=
    signedSumTrees_aux_locCode hb hx (fun w ↦ (signedSumTrees_aux_endAt (d w) (j w) s).2 (List.get_mem _ (i w)))
  exact leg.both (hb.snd.fst.snd.get (i := fun w ↦ signedSumTrees_aux_copy (d w) (j w) s (i w)) leg)

private theorem signedSumTrees_aux_entriesCode (ho : SP E (fun w ↦ .decomposition (d w).o))
    (hj : SP E (fun w ↦ .idx (j w).val)) (hi : SP E (fun w ↦ .idx (i w).val)) :
    SP E (fun w ↦ .pair (.idx (signedSumTrees_aux_copy (d w) (j w) false (i w)).val)
        (.pair (.idx (signedSumTrees_aux_copy (d w) (j w) true (i w)).val) (.rat (signedSumTrees_aux_mult (d w) (j w) (i w))))) := by
  have a := signedSumTrees_aux_copyCode ho hj hi false
  have b := signedSumTrees_aux_copyCode ho hj hi true
  have eq : SP E (fun w ↦ .bit (decide (signedSumTrees_aux_neg (d w) (j w) false (i w) =
      signedSumTrees_aux_neg (d w) (j w) true (i w)))) :=
    ((a.snd.holds.imp b.snd.holds).conj (b.snd.holds.imp a.snd.holds)).iff fun w ↦ by
      cases signedSumTrees_aux_neg (d w) (j w) true (i w) <;>
        cases signedSumTrees_aux_neg (d w) (j w) false (i w) <;> simp
  refine a.fst.both (b.fst.both ((eq.iteQ (oneQ E) (oneQ E).negQ).congr ?_))
  intro w
  simp [signedSumTrees_aux_mult,apply_ite Int.cast]

private theorem signedSumTrees_aux_table {x : Ω → Fin 10} {y : Ω → Fin 5}
    (hx : SP E (fun w ↦ .idx (x w).val)) (hy : SP E (fun w ↦ .idx (y w).val)) :
    SP E (fun w ↦ .bit (decide (signedSumTrees_aux_ten (x w) (y w) ≠ 0))) := by
  have test (s : Finset (Fin 10 × Fin 5)) :
      SP E (fun w ↦ .bit (decide ((x w, y w) ∈ s))) := by
    induction s using Finset.induction_on with
    | empty => exact (no E).congr fun w ↦ by simp
    | @insert p s _ ih =>
      have a := hx.eqFin (j := fun _ ↦ p.1) (Run.const E p.1.val)
      have b := hy.eqFin (j := fun _ ↦ p.2) (Run.const E p.2.val)
      exact ((a.conj b).disj ih).iff fun w ↦ by simp [Prod.ext_iff]
  exact (test (Finset.univ.filter fun p ↦ signedSumTrees_aux_ten p.1 p.2 ≠ 0)).iff fun w ↦ by simp

private def signedSumTrees_aux_emit {e} (t : Display e) (b : Supplement t) : Value :=
  .pair (.integerMatrix (block t b).matrix) (SignedSumTree.modelCode (signedSumTrees_aux_model t b))

private theorem signedSumTrees_aux_matrixTag {e} (t : Display e) (b : Supplement t)
    (h : Recognition.tag t = 2) :
    ∃ cls : Fin e → Fin 10, Value.signedExtra t b = .vec e (fun i ↦ .idx (cls i).val) ∧
      signedSumTrees_aux_emit t b = .pair (Recognition.payload t)
        (.pair (.idx 2) (.vec e fun i ↦ .vec 5 fun k ↦ .bit (decide (signedSumTrees_aux_ten (cls i) k ≠ 0)))) := by
  cases t with
  | graphic | cographic => simp [Recognition.tag] at h
  | matrix => exact ⟨b,rfl,rfl⟩

private theorem signedSumTrees_aux_graphTag {e} (t : Display e) (b : Supplement t)
    (h : ¬Recognition.tag t = 2) :
    Value.pair (.signedExtra t b) (.signedDisplay t) = signedSumTrees_aux_emit t b := by
  cases t with
  | graphic | cographic => rfl
  | matrix => exact (h rfl).elim

private theorem signedSumTrees_aux_emitCode {e : Ω → ℕ} {t : ∀ w, Display (e w)} {b : ∀ w, Supplement (t w)}
    (ht : SP E (fun w ↦ .signedDisplay (t w))) (hb : SP E (fun w ↦ .signedExtra (t w) (b w))) :
    SP E (fun w ↦ signedSumTrees_aux_emit (t w) (b w)) := by
  refine (ht.displayPair.fst.eq (Run.const E 2)).branchOn ?_ ?_
  · intro F l
    choose cls hc he using fun w : {w // Recognition.tag (t w) = 2} ↦
      signedSumTrees_aux_matrixTag (t w.1) (b w.1) w.2
    have hv := (hb.pull l).congr hc
    have bits : SP F (fun w ↦ .vec (e w.1) fun i ↦ .vec 5 fun k ↦
        .bit (decide (signedSumTrees_aux_ten (cls w i) k ≠ 0))) := by
      refine hv.len.vec ?_
      intro G r hi
      have hx := (hv.pull r).get (i := fun p ↦ p.2) hi
      refine (Run.const G 5).vec ?_
      intro H s hk
      exact signedSumTrees_aux_table (hx.pull s) hk
    exact ((ht.displayPair.snd.pull l).both ((Run.const F 2).both bits)).congr
      fun w ↦ (he w).symm
  · intro F l
    exact ((hb.pull l).both (ht.pull l)).congr fun w ↦ signedSumTrees_aux_graphTag _ _ w.2

private theorem signedSumTrees_aux_encode (ho : SP E (fun w ↦ .decomposition (d w).o))
    (hn : SP E (fun w ↦ .idx (d w).n)) :
    SP E (fun w ↦ (signedSumTrees_aux_result (d w)).encode) := by
  have ends := signedSumTrees_aux_branchEnds (T := fun w ↦ signedSumTrees_aux_tree (d w)) ho.fst
    (fun w ↦ (signedSumTrees_aux_shape (d w)).1)
  have bags : SP E (fun w ↦ .vec (signedSumTrees_aux_tree (d w)).bags.length fun u ↦
      .pair (.idx (signedSumTrees_aux_bag (d w) u).edges) (signedSumTrees_aux_emit (signedSumTrees_aux_bag (d w) u).rep ((d w).o.extra u))) := by
    refine ho.fst.fst.len.vec ?_
    intro F l hu
    have b := signedSumTrees_aux_bagCode (E := F) (d := fun p ↦ d p.1) (u := fun p ↦ p.2) (ho.pull l) hu
    exact b.fst.snd.both (signedSumTrees_aux_emitCode (b := fun p ↦ (d p.1).o.extra p.2) b.snd.snd
      ((ho.snd.pull l).get (i := fun p ↦ p.2) hu))
  unfold SignedSumTree.encode
  refine ends.both (bags.both ((hn.vec ?_).both (ho.fst.snd.len.vec ?_)))
  · intro F l ha
    exact signedSumTrees_aux_realCode (E := F) (d := fun p ↦ d p.1) (a := fun p ↦ p.2) (ho.pull l) ha
  · intro F l hj
    have b := signedSumTrees_aux_linkCode (E := F) (d := fun p ↦ d p.1) (j := fun p ↦ p.2) (ho.pull l) hj
    refine b.snd.len.vec ?_
    intro G r hi
    exact signedSumTrees_aux_entriesCode (E := G) (d := fun p ↦ d p.1.1) (j := fun p ↦ p.1.2)
      (i := fun p ↦ p.2) (ho.pull (r.trans l)) (hj.pull r) hi

end PackingCode

section CompactIndices

variable {Ω : Type} {E : Env Ω} {v m : Ω → ℕ} {l : ∀ w, List (Fin (v w))}

private abbrev signedSumTrees_aux_name {v} (i : Fin v) : Value := .rat i.val

private theorem signedSumTrees_aux_push {v} (a : Fin v) (x : List (Fin v)) :
    (x ++ [a]).eraseDups = if a ∈ x then x.eraseDups else x.eraseDups ++ [a] := by
  rw [List.eraseDups_append]
  rw [List.cons_removeAll]
  have nil : ([] : List (Fin v)).removeAll x = [] := rfl
  by_cases h : a ∈ x <;> simp [h,nil,List.eraseDups_cons]

private theorem signedSumTrees_aux_short {v} (x : List (Fin v)) : x.eraseDups.length ≤ x.length := by
  induction x using List.reverseRecOn with
  | nil => simp
  | append_singleton x a ih =>
    rw [signedSumTrees_aux_push]
    split <;> simp <;> omega

private theorem signedSumTrees_aux_scanNames (hl : SP E (fun w ↦ .list signedSumTrees_aux_name (l w)))
    (f : ∀ {v}, List (Fin v) → List (Fin v)) (hn : ∀ {v} (x : List (Fin v)), (f x).length ≤ x.length)
    (hs : ∀ {v} (x : List (Fin v)), f x ⊆ x)
    (step : ScanStep E l (fun _ ↦ signedSumTrees_aux_name) (fun _ xs ↦ .list signedSumTrees_aux_name (f xs))) :
    SP E (fun w ↦ .list signedSumTrees_aux_name (f (l w))) := by
  refine hl.share fun D k hp hw ↦ ?_
  have bound (i : Scan l) : ∀ a ∈ f ((l i.1).drop ((l i.1).length - i.2.val)),
      (signedSumTrees_aux_name a).width ≤ (Value.list signedSumTrees_aux_name (l i.1)).width := by
    intro a ha
    exact (Value.list_mem (enc := signedSumTrees_aux_name) (List.mem_of_mem_drop (hs _ ha))).2
  refine hp.scan (g := fun _ xs ↦ .list signedSumTrees_aux_name (f xs)) ?_ ⟨?_,?_⟩ ?_
  · exact (Run.nil D (A := fun i ↦ Fin (v i)) (fun _ ↦ signedSumTrees_aux_name)).congr fun i ↦ by
      rw [List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero (hn ([] : List (Fin (v i)))))]
  · have len := hp.len.idx_time
    refine (((len.add len).add (.const 1)).pull Sigma.fst).mono fun i ↦ ?_
    refine (Value.list_words (enc := signedSumTrees_aux_name) (w := 1) (fun _ _ ↦ le_rfl)).trans ?_
    have := hn ((l i.1).drop ((l i.1).length - i.2.val))
    rw [List.length_drop] at this
    omega
  · exact ((hw.pull Sigma.fst).restrict fun _ _ t ↦ t.1).mono fun i ↦ Value.list_width (bound i)
  · exact fun F r ↦ step F (r.trans k)

/-- Keep the first occurrence in tail-then-head order. The scans store only
lists of input names, with at most one entry per endpoint position. -/
private theorem signedSumTrees_aux_vertices (hl : SP E (fun w ↦ .list signedSumTrees_aux_name (l w))) :
    SP E (fun w ↦ .list signedSumTrees_aux_name (l w).eraseDups) := by
  have rev := signedSumTrees_aux_scanNames hl List.reverse (fun x ↦ by simp)
    (fun _ _ h ↦ List.mem_reverse.mp h) (by
      intro D _ a xs ha h
      exact (h.append (ha.singleton (e := fun _ ↦ signedSumTrees_aux_name) (a := a))).congr fun i ↦ by simp)
  refine (signedSumTrees_aux_scanNames rev (fun xs ↦ xs.reverse.eraseDups)
    (fun x ↦ (signedSumTrees_aux_short x.reverse).trans_eq (List.length_reverse))
    (fun _ _ h ↦ List.mem_reverse.mp (List.mem_eraseDups.mp h)) ?_).congr fun i ↦ by simp
  intro D _ a xs ha h
  have seen := h.len.any (R := fun i j ↦ (xs i).reverse.eraseDups.get j = a i) (by
    intro F k hj
    have name := (h.pull k).listGet (i := fun i ↦ i.2) hj
    exact (name.sameName (ha.pull k)).iff fun i ↦ Fin.ext_iff.symm)
  have test := seen.iff (B := fun i ↦ a i ∈ (xs i).reverse) fun i ↦ by
    rw [← List.mem_eraseDups, List.mem_iff_get]
  refine (test.ite h (h.append (ha.singleton (e := fun _ ↦ signedSumTrees_aux_name) (a := a)))).congr fun i ↦ ?_
  simp only [List.reverse_cons,signedSumTrees_aux_push]
  split <;> rfl

private theorem signedSumTrees_aux_lookup (hl : SP E (fun w ↦ .list signedSumTrees_aux_name (l w)))
    {x : ∀ w, Fin (v w)} (hx : SP E (fun w ↦ signedSumTrees_aux_name (x w))) :
    SP E (fun w ↦ .idx ((l w).idxOf (x w))) := by
  refine hl.scan (g := fun w xs ↦ .idx (xs.idxOf (x w))) (Run.zero E) ⟨?_,?_⟩ ?_
  · refine ((hl.len.idx_time.add (.const 1)).pull Sigma.fst).mono fun i ↦ ?_
    apply Nat.add_le_add_right
    exact List.idxOf_le_length.trans (List.drop_sublist ..).length_le
  · exact Small.const 0
  intro D k a xs ha h
  have eq := (ha.sameName (hx.pull k)).iff (B := fun i ↦ a i = x i.1) fun _ ↦ Fin.ext_iff.symm
  refine (eq.iteIdx (Run.zero D) (h.add (Run.one D))).congr fun i ↦ ?_
  simp [List.idxOf_cons]

private theorem signedSumTrees_aux_ofFn {a : ∀ w, Fin (m w) → Fin (v w)}
    (ha : SP E (fun w ↦ .vec (m w) fun i ↦ signedSumTrees_aux_name (a w i))) :
    SP E (fun w ↦ .list signedSumTrees_aux_name (List.ofFn (a w))) := by
  refine ha.congr fun w ↦ Value.vec_eq List.length_ofFn.symm fun i j h ↦ ?_
  simp only [List.get_eq_getElem,List.getElem_ofFn]
  exact congrArg (fun k ↦ signedSumTrees_aux_name (a w k)) (Fin.ext h)

private theorem signedSumTrees_aux_ids {a : ∀ w, Fin (m w) → Fin (v w)}
    (hl : SP E (fun w ↦ .list signedSumTrees_aux_name (l w)))
    (ha : SP E (fun w ↦ .vec (m w) fun i ↦ signedSumTrees_aux_name (a w i))) :
    SP E (fun w ↦ .vec (m w) fun i ↦ .idx ((l w).idxOf (a w i))) := by
  refine ha.len.vec fun D k hi ↦ ?_
  exact signedSumTrees_aux_lookup (hl.pull k) (x := fun i ↦ a i.1 i.2) ((ha.pull k).get (i := fun i ↦ i.2) hi)

theorem signedSumTrees_aux_indexGraph {G : ∀ w, Polyhedra.Digraph (v w) (m w)}
    (h : SP E (fun w ↦ .signedGraph (G w))) :
    SP E (fun w ↦ indexedGraph (G w).tail (G w).head) := by
  have a := signedSumTrees_aux_ofFn (a := fun w ↦ (G w).tail) h.snd.fst
  have b := signedSumTrees_aux_ofFn (a := fun w ↦ (G w).head) h.snd.snd
  have names := signedSumTrees_aux_vertices (a.append b)
  have base : SP E (fun w ↦ .idx (min (v w) 1)) := by
    refine ((h.fst.sameName (Run.zero E).castQ).iteIdx (Run.zero E) (Run.one E)).congr fun w ↦ ?_
    split <;> congr 1 <;> omega
  have count : SP E (fun w ↦ .idx (max (min (v w) 1)
      (List.ofFn (G w).tail ++ List.ofFn (G w).head).eraseDups.length)) := by
    refine ((base.lt names.len).iteIdx names.len base).congr fun w ↦ ?_
    split <;> congr 1 <;> omega
  exact count.both ((signedSumTrees_aux_ids (a := fun w ↦ (G w).tail) names h.snd.fst).both
    (signedSumTrees_aux_ids (a := fun w ↦ (G w).head) names h.snd.snd))

private def signedSumTrees_aux_encodeTag {e} (fallback : Value) : Display e → Value
  | .graphic _ G => .pair (.idx 0) (indexedGraph G.tail G.head)
  | .cographic _ G => .pair (.idx 1) (indexedGraph G.tail G.head)
  | .matrix .. => fallback

private theorem signedSumTrees_aux_changed {e} (t : Display e) (b : Supplement t) :
    signedSumTrees_aux_encodeTag (SignedSumTree.modelCode (signedSumTrees_aux_model t b)) t =
      SignedSumTree.indexedModelCode (signedSumTrees_aux_model t b) := by
  cases t <;> rfl

private theorem signedSumTrees_aux_indexDisplay {t : ∀ w, Display (m w)} {b : ∀ w, Supplement (t w)}
    (ht : SP E (fun w ↦ .signedDisplay (t w)))
    (h : SP E (fun w ↦ SignedSumTree.modelCode (signedSumTrees_aux_model (t w) (b w)))) :
    SP E (fun w ↦ SignedSumTree.indexedModelCode (signedSumTrees_aux_model (t w) (b w))) := by
  refine (ht.byDisplay (fun w ↦ signedSumTrees_aux_encodeTag (SignedSumTree.modelCode (signedSumTrees_aux_model (t w) (b w))))
    ?_ ?_ ?_).congr (fun w ↦ signedSumTrees_aux_changed (t w) (b w))
  · intro U j z D k G hg
    exact (Run.zero D).both (signedSumTrees_aux_indexGraph hg)
  · intro U j z D k G hg
    exact (Run.one D).both (signedSumTrees_aux_indexGraph hg)
  · intro U j r D k A ha
    exact h.pull k

private theorem signedSumTrees_aux_indexed {d : Ω → signedSumTrees_aux_data}
    (ho : SP E (fun w ↦ .decomposition (d w).o))
    (hn : SP E (fun w ↦ .idx (d w).n)) :
    SP E (fun w ↦ (signedSumTrees_aux_result (d w)).indexedEncode) := by
  have raw := signedSumTrees_aux_encode ho hn
  unfold SignedSumTree.encode SignedSumTree.pack at raw
  unfold SignedSumTree.indexedEncode SignedSumTree.pack
  refine raw.fst.both ((raw.snd.fst.len.vec ?_).both raw.snd.snd)
  intro F k hi
  have old := (raw.snd.fst.pull k).get (i := fun p ↦ p.2) hi
  have bag := signedSumTrees_aux_bagCode (E := F) (d := fun p ↦ d p.1) (u := fun p ↦ p.2) (ho.pull k) hi
  exact old.fst.both (old.snd.fst.both (signedSumTrees_aux_indexDisplay (E := F)
    (m := fun p ↦ (signedSumTrees_aux_bag (d p.1) p.2).edges)
    (t := fun p ↦ (signedSumTrees_aux_bag (d p.1) p.2).rep)
    (b := fun p ↦ (d p.1).o.extra p.2)
    bag.snd.snd old.snd.snd))

end CompactIndices

private theorem signedSumTrees_aux_valid (tu : TU D.A) : (signedSumTrees_aux_result D).Valid D.A := by
  have signs (j i) : signedSumTrees_aux_mult D j i = 1 ∨ signedSumTrees_aux_mult D j i = -1 := by
    obtain ⟨ε,h,e⟩ := signedSumTrees_aux_common D j
    rw [e]
    exact h
  have rep := signedSumTrees_aux_represents (signedSumTrees_aux_result D) (signedSumTrees_aux_copies D) signs
    (fun u ↦ ⟨(signedSumTrees_aux_spec D u).1,rfl⟩) tu (signedSumTrees_aux_recover D)
  obtain ⟨nodes,count⟩ := signedSumTrees_aux_count (signedSumTrees_aux_base D) D.pos (signedSumTrees_aux_room D)
  refine ⟨⟨signedSumTrees_aux_copies D, signedSumTrees_aux_shore (signedSumTrees_aux_base D) (signedSumTrees_aux_room D)⟩, rep,
    nodes.trans ?_,count.trans ?_,signedSumTrees_aux_common D,signedSumTrees_aux_recover D,
    fun u ↦ ⟨(signedSumTrees_aux_spec D u).1,rfl,signedSumTrees_aux_modelOK D u⟩⟩ <;> omega

end SignedConstruction

section SignedProgram

open GroupConstrainedIP

private structure signedSumTrees_aux_input where
  k : ℕ
  n : ℕ
  T : Matrix (Fin k) (Fin n) ℤ
  pos : 1 ≤ n
  tu : TU T

private def signedSumTrees_aux_size (w : signedSumTrees_aux_input) := w.n + w.k

private def signedSumTrees_aux_source (w : signedSumTrees_aux_input) : Value := .pair (.idx w.n) (.integerMatrix w.T)

private theorem signedSumTrees_aux_words : Time signedSumTrees_aux_size (fun w ↦ (start (signedSumTrees_aux_source w)).words) := by
  have hn : Time signedSumTrees_aux_size (fun w ↦ w.n) := Small.base.mono fun w ↦ Nat.le_add_right _ _
  have hk : Time signedSumTrees_aux_size (fun w ↦ w.k) := Small.base.mono fun w ↦ Nat.le_add_left _ _
  have hm := ((hk.mul ((hn.add hn).add (.const 1))).add hk).add (.const 1)
  refine ((hn.add hm).add (.const 7)).mono fun w ↦ ?_
  change 4 + (w.n + 1 + (Value.mat (overQ w.T)).words + 1) + 1 ≤ _
  rw [Value.mat_words]
  omega

/-- Run the laminar decomposition, orient the links and pack the resulting
signed displays, including the five-bit columns in the exceptional bags. -/
private theorem signedSumTrees_aux_run
    (pack : ∀ {n b l}, SignedSumTree n b l → Value)
    (write : ∀ {Ω : Type} {E : Env Ω} {d : Ω → signedSumTrees_aux_data},
      SP E (fun w ↦ .decomposition (d w).o) → SP E (fun w ↦ .idx (d w).n) →
      SP E (fun w ↦ pack (signedSumTrees_aux_result (d w)))) :
    ∃ (q : Program) (a b : ℕ), ∀ w : signedSumTrees_aux_input,
      StrongRun q a b (signedSumTrees_aux_size w) (signedSumTrees_aux_source w) (fun out ↦
        ∃ (b l : ℕ) (S : SignedSumTree w.n b l), S.Valid w.T ∧ out = pack S) := by
  let E := Certificates.make signedSumTrees_aux_size (fun w ↦ start (signedSumTrees_aux_source w)) signedSumTrees_aux_words
  have arg : Certificates.Act E (fun w ↦ start (signedSumTrees_aux_source w)) :=
    Certificates.Act.arg (a := fun _ ↦ .pair (.idx 1) (.rat 1)) (b' := signedSumTrees_aux_source) E rfl
  have input : SP E (fun w ↦ .pair (.pair (.idx 1) (.rat 1)) (signedSumTrees_aux_source w)) := Run.arg E
  have src : SP E (fun w ↦ .pair (.idx w.n) (.integerMatrix w.T)) := input.snd
  obtain ⟨o,ho,hc⟩ := Run.decompositionTrials (E := E)
    (m := fun w ↦ w.k) (n := fun w ↦ w.n) (A := fun w ↦ w.T) src.fst src.snd (by
    intro w i j
    obtain ⟨a,h⟩ := w.tu.apply i j
    rw [← h]
    unfold Polyhedra.Ternary
    cases a <;> decide)
  let d (w : signedSumTrees_aux_input) : signedSumTrees_aux_data := ⟨w.k,w.n,w.T,w.pos,o w,hc w w.pos w.tu⟩
  have out := write (d := d) ho src.fst
  obtain ⟨_,hr⟩ := Seed.Integral.simulated (out.integer fun _ ↦ rfl)
  have seed : Certificates.Act E (fun _ ↦ .pair (.idx 1) (.rat 1)) :=
    Certificates.Act.fst (b' := signedSumTrees_aux_source) arg
  obtain ⟨_,hp⟩ := seed.pair arg
  have full : Certificates.Act E (fun w ↦ pack (signedSumTrees_aux_result (d w))) := ⟨_,hp.comp hr⟩
  obtain ⟨q,a,b,h⟩ := Certificates.Act.finish (N := signedSumTrees_aux_size)
    (src := fun w ↦ start (signedSumTrees_aux_source w)) (h := signedSumTrees_aux_words) full (accept := fun w out ↦
      ∃ (b l : ℕ) (S : SignedSumTree w.n b l), S.Valid w.T ∧ out = pack S)
    (fun w ↦ ⟨_,_,_,signedSumTrees_aux_valid (d w) w.tu,rfl⟩)
  exact ⟨.code q,a,b,fun w ↦ strongRun_code.mpr (h w)⟩

private def signedSumTrees_aux_accept (w : signedSumTrees_aux_input) (out : Value) : Prop :=
  ∃ (b l : ℕ) (S : SignedSumTree w.n b l), S.Valid w.T ∧ out = S.indexedEncode

/-- The final pass numbers incident vertices and writes their indices in the output. -/
private theorem signedSumTrees_aux_program :
    ∃ (q : Program) (a b : ℕ), ∀ w : signedSumTrees_aux_input,
      StrongRun q a b (signedSumTrees_aux_size w) (signedSumTrees_aux_source w) (signedSumTrees_aux_accept w) := by
  exact signedSumTrees_aux_run SignedSumTree.indexedEncode signedSumTrees_aux_indexed

end SignedProgram

/-- Theorem 6.4 (Signed sum trees). The index `.idx n` gives the column count even when the TU
matrix has no rows. For n ≥ 1 construct a proper tree with at most 10n bags and 61n occurrences.
Bags are directed graphic, directed cographic or explicit parallel extensions of R₁₀. Signs agree
on each triangle separator. Matching recovers the binary cycles and integer kernel. Time (exponent
`d`) covers writing compact vertex counts and endpoint indices. Register width has exponent `e`. -/
theorem signedSumTrees :
    ∃ (q : Program) (d e : ℕ), ∀ {k n : ℕ} (T : Matrix (Fin k) (Fin n) ℤ),
      1 ≤ n → TU T → StrongRun q d e (n + k) (.pair (.idx n) (.integerMatrix T))
        (fun out ↦ ∃ (b l : ℕ) (S : SignedSumTree n b l), S.Valid T ∧ out = S.indexedEncode) := by
  obtain ⟨q,a,b,h⟩ := signedSumTrees_aux_program
  exact ⟨q,a,b,fun {k n} T hn tu ↦ h ⟨k,n,T,hn,tu⟩⟩

end GroupOptimization.DeltaModularIP
end
