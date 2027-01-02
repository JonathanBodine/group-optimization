import GroupOptimization.DeltaModularIP.Shared.Flow.EqualityGeometryLayout

/-! # Composing two roots and retaining a cheap same-key residue -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Tables.Instance

open Finset Matrix
open scoped Classical
open FlowPrivate Terminals ResiduePatterns

variable {G : Type} [AddCommGroup G] {r : ℕ} {J : Instance G}
  {E : Type} {R : J.Roots E} {t : ℚ}

private theorem inverse_step {x : Triple} {a b c : Fin 3} (ab : a ≠ b)
    (unit : x ∈ UnitTransferOrZero)
    (cf : Polyhedra.ConformalTo x (rootKey b c - rootKey a b)) (neg : x a < 0) :
    x = rootKey b a := by
  have le : ∀ k, x k ≤ rootKey b a k := by
    intro k
    by_cases ka : k = a
    · subst k
      simp [rootKey,ab]
      omega
    by_cases kb : k = b
    · subst k
      simp [rootKey,ab.symm]
      have := (abs_le.mp (unit.2 b)).2
      omega
    simp [rootKey,ka,kb]
    have nonpos : (rootKey b c - rootKey a b) k ≤ 0 := by
      simp [rootKey,ka,kb]
      split <;> omega
    obtain ⟨z,m⟩ := cf k
    rcases nonpos.eq_or_lt with h | h
    · exact (z h).le
    rcases mul_nonneg_iff.mp m with p|p <;> omega
  have s : ∑ k, x k = ∑ k, rootKey b a k := by
    rw [show ∑ k, rootKey b a k = 0 by simp [rootKey,sum_sub_distrib]]
    rw [Fin.sum_univ_three]
    exact unit.1
  funext k
  exact (sum_eq_sum_iff_of_le (fun j (_ : j ∈ (univ : Finset (Fin 3))) ↦ le j)).mp s k
    (mem_univ _)

theorem root_join (a b c : Fin 3) : rootKey a b + rootKey b c = rootKey a c := by
  ext
  simp only [Pi.add_apply,rootKey]
  omega

theorem compose {i : Fin J.s} {u v : Fin (J.T i).size} {a b c : Fin 3}
    (h : J.Ready r) (ab : a ≠ b) (m : J.move i u = rootKey a b)
    (n : J.move i v = rootKey b c) :
    ∃ z w, J.move i z = 0 ∧ J.move i w = rootKey a c ∧
      J.shift i z + J.shift i w = J.shift i u + J.shift i v ∧
      J.reduced i z + J.weight i w ≤ J.weight i u + J.weight i v := by
  obtain ⟨d,x,g,p,sx,sg,sp,st,offers⟩ := h.valid.exchange i u v
  have diff : (J.T i).q v - (J.T i).q u = rootKey b c - rootKey a b := by
    rw [← m,← n,move,move]
    abel
  obtain ⟨l,neg⟩ : ∃ l, x l a < 0 := by
    by_contra! pos
    have le : 0 ≤ (∑ l, x l) a := by
      rw [Finset.sum_apply]
      exact sum_nonneg fun j _ ↦ pos j
    rw [sx,diff] at le
    simp [rootKey,ab] at le
    split at le <;> omega
  have step := inverse_step ab (st l).1 (diff ▸ (st l).2 : Polyhedra.ConformalTo (x l)
    (rootKey b c - rootKey a b)) neg
  obtain ⟨_,⟨z,qz,hz,rfl⟩,cz⟩ := offers {l}
  obtain ⟨_,⟨w,qw,hw,rfl⟩,cw⟩ := offers (univ.erase l)
  simp only [sum_singleton] at qz hz cz
  have dec {A : Type} [AddCommGroup A] (f : Fin d → A) :
      ∑ j ∈ univ.erase l, f j = (∑ j, f j) - f l :=
    eq_sub_of_add_eq (sum_erase_add _ _ (mem_univ _))
  rw [dec,sx] at qw
  rw [dec,sg] at hw
  rw [dec,sp] at cw
  have inv : x l = -J.move i u := by
    rw [m,step]
    ext
    simp only [rootKey,Pi.neg_apply]
    omega
  have mz : J.move i z = 0 := by rw [move,qz,inv,move]; abel
  have mw : J.move i w = J.move i u + J.move i v := by
    rw [move,qw,inv,move,move]
    abel
  refine ⟨z,w,mz,by rw [mw,m,n,root_join],?_,?_⟩
  · unfold shift
    rw [hz,hw]
    abel
  have bound := mul_le_mul_of_nonneg_left
    (show (J.T i).c z + (J.T i).c w ≤ (J.T i).c u + (J.T i).c v by omega)
    h.quoted.pos.le
  have := h.quoted.nonneg i
  unfold reduced weight contrib
  rw [mz,mw,emit_zero,dotProduct_zero,emit_add,dotProduct_add]
  linarith

end GroupOptimization.DeltaModularIP.Shared.Flow.Tables.Instance

end

/-! # Reducing root lists at a single table -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Tables.Instance

open Finset Matrix
open scoped Classical
open FlowPrivate Terminals ResiduePatterns

variable {G : Type} [AddCommGroup G] {r : ℕ} {J : Instance G}
  {E : Type} {R : J.Roots E} {t : ℚ}

variable {i : Fin J.s} {u v : Fin (J.T i).size} {H : AddSubgroup G}

def IsRoot (J : Instance G) (i) (u) := ∃ a b, J.move i u = rootKey a b

private def Fits (J : Instance G) (H : AddSubgroup G) (i) (u v) :=
  ∃ w, J.IsRoot i w ∧ J.move i w = J.move i u + J.move i v ∧
    (QuotientAddGroup.mk' H) (J.shift i w) = (QuotientAddGroup.mk' H) (J.shift i u) + (QuotientAddGroup.mk' H) (J.shift i v) ∧
    J.weight i w ≤ J.weight i u + J.weight i v

private theorem Fits.swap (f : J.Fits H i u v) : J.Fits H i v u := by
  unfold Fits at *
  simpa only [add_comm (J.move i v),add_comm ((QuotientAddGroup.mk' H) (J.shift i v)),add_comm (J.weight i v)] using f

private theorem fit_zero (h : J.Ready r) (base : J.baseline t H i)
    (lim : ((J.weight i u + J.weight i v : ℤ) : ℚ) ≤ t)
    (zero : J.move i u = 0) (root : J.IsRoot i v) : J.Fits H i u v := by
  have nu := weight_nonneg h i u
  have nv := weight_nonneg h i v
  have le := reduced_le h i u
  have gone : (QuotientAddGroup.mk' H) (J.shift i u) = 0 := (QuotientAddGroup.eq_zero_iff _).mpr
    (base _ ⟨u,zero,rfl,le_trans (Int.cast_le.mpr
      (show J.reduced i u ≤ J.weight i u + J.weight i v by omega)) lim⟩)
  exact ⟨v,root,by rw [zero,zero_add],by rw [gone,zero_add],by omega⟩

private theorem fit_chain {a b c} (h : J.Ready r) (base : J.baseline t H i)
    (lim : ((J.weight i u + J.weight i v : ℤ) : ℚ) ≤ t)
    (ab : a ≠ b) (m : J.move i u = rootKey a b)
    (n : J.move i v = rootKey b c) : J.Fits H i u v := by
  obtain ⟨z,w,hz,hw,sh,cost⟩ := compose h ab m n
  have nz := base_nonneg h hz
  have nw := weight_nonneg h i w
  have gone : (QuotientAddGroup.mk' H) (J.shift i z) = 0 := (QuotientAddGroup.eq_zero_iff _).mpr
    (base _ ⟨z,hz,rfl,le_trans (Int.cast_le.mpr
      (show J.reduced i z ≤ J.weight i u + J.weight i v by omega)) lim⟩)
  refine ⟨w,⟨a,c,hw⟩,by rw [hw,m,n,root_join],?_,by omega⟩
  rw [← map_add,← sh,map_add,gone,zero_add]

omit [AddCommGroup G] in
private theorem find_tail {a b : Fin 3} {L : List (Fin (J.T i).size)}
    (ne : L ≠ []) (ab : a ≠ b)
    (lim : ∀ k, |(rootKey a b + (L.map (J.move i)).sum) k| ≤ 1) :
    ∃ v ∈ L, J.move i v a ≤ J.move i v b := by
  by_contra! all
  have aux (M : List (Fin (J.T i).size)) (sub : ∀ v ∈ M, v ∈ L) :
      (M.map (J.move i)).sum b ≤ (M.map (J.move i)).sum a := by
    induction M with
    | nil => simp
    | cons u M ih =>
      simp only [List.map_cons,List.sum_cons,Pi.add_apply]
      exact add_le_add (all u (sub u (by simp))).le (ih fun v hv ↦ sub v (by simp [hv]))
  have ha := (abs_le.mp (lim a)).2
  have hb := (abs_le.mp (lim b)).1
  cases L with
  | nil => contradiction
  | cons v L =>
    have := aux L fun _ hv ↦ List.mem_cons_of_mem _ hv
    have := all v (by simp)
    simp [rootKey,ab,ab.symm] at ha hb
    omega

private theorem root_cases {a b c d : Fin 3}
    (ab : a ≠ b) (cd : c ≠ d) (le : rootKey c d a ≤ rootKey c d b) :
    c = b ∨ d = a := by
  by_contra! bad
  simp only [rootKey, Ne.symm bad.1,Ne.symm bad.2] at le
  split_ifs at le <;> omega

theorem recover (h : J.Ready r) (base : J.baseline t H i)
    (L : List (Fin (J.T i).size)) (roots : ∀ u ∈ L, J.IsRoot i u)
    (lim : ∀ k, |(L.map (J.move i)).sum k| ≤ 1)
    (cheap : ((L.map (J.weight i)).sum : ℚ) ≤ t) :
    ∃ w, J.move i w = (L.map (J.move i)).sum ∧
      (QuotientAddGroup.mk' H) (J.shift i w) = (QuotientAddGroup.mk' H) (L.map (J.shift i)).sum ∧
      J.reduced i w ≤ (L.map (J.weight i)).sum := by
  induction hn : L.length using Nat.strong_induction_on generalizing L with
  | ind n ih =>
    cases L with
    | nil => exact ⟨J.x i,by simp⟩
    | cons u L =>
      by_cases ne : L = []
      · subst L
        exact ⟨u,by simpa using reduced_le h i u⟩
      obtain ⟨a,b,m⟩ := roots u (by simp)
      obtain ⟨v,hv,le⟩ : ∃ v ∈ L, J.move i v a ≤ J.move i v b := by
        by_cases ab : a = b
        · obtain ⟨v,hv⟩ := List.exists_mem_of_ne_nil _ ne
          exact ⟨v,hv,by rw [ab]⟩
        apply find_tail ne ab
        simpa only [List.map_cons,List.sum_cons,m] using lim
      obtain ⟨P,Q,rfl⟩ := List.mem_iff_append.mp hv
      have perm : (u :: (P ++ v :: Q)).Perm (u :: v :: (P ++ Q)) :=
        List.Perm.cons _ List.perm_middle
      have eq {A : Type} [AddCommMonoid A] (f : Fin (J.T i).size → A) :=
        (perm.map f).sum_eq
      rw [eq] at cheap
      rw [eq] at lim
      rw [eq (J.move i),eq (J.shift i),eq (J.weight i)]
      simp only [List.map_cons,List.sum_cons,← add_assoc] at cheap lim ⊢
      have rs : ∀ j ∈ u :: v :: (P ++ Q), J.IsRoot i j :=
        fun j hj ↦ roots j (perm.mem_iff.mpr hj)
      have rv := rs v (by simp)
      have small : ((J.weight i u + J.weight i v : ℤ) : ℚ) ≤ t := by
        have nn : 0 ≤ ((P ++ Q).map (J.weight i)).sum := List.sum_nonneg
          fun _ hj ↦ by obtain ⟨j,_,rfl⟩ := List.mem_map.mp hj; exact weight_nonneg h i j
        exact le_trans (Int.cast_le.mpr (le_add_of_nonneg_right nn)) cheap
      obtain ⟨w,rw',mw,sw,cw⟩ : J.Fits H i u v := by
        by_cases ab : a = b
        · exact fit_zero h base small (by rw [m,ab]; ext; simp [rootKey]) rv
        obtain ⟨c,d,mv⟩ := rv
        rw [mv] at le
        by_cases cd : c = d
        · exact (fit_zero h base (by rwa [add_comm]) (by rw [mv,cd]; ext; simp [rootKey])
            (rs u (by simp))).swap
        rcases root_cases ab cd le with rfl|rfl
        · exact fit_chain h base small ab m mv
        exact (fit_chain h base (by rwa [add_comm]) cd mv m).swap
      have len : (w :: (P ++ Q)).length < n := by simp at hn ⊢; omega
      obtain ⟨z,mz,sz,cz⟩ := ih _ len (w :: (P ++ Q))
        (by simp only [List.forall_mem_cons]; exact ⟨rw', fun _ hj ↦ rs _ (by simp [hj])⟩)
        (by simpa only [List.map_cons,List.sum_cons,mw] using lim)
        (by simp only [List.map_cons,List.sum_cons]; exact le_trans (Int.cast_le.mpr (add_le_add_left cw _)) cheap) rfl
      simp only [List.map_cons,List.sum_cons,mw,map_add,sw] at mz sz cz ⊢
      exact ⟨z,mz,sz,by omega⟩

end GroupOptimization.DeltaModularIP.Shared.Flow.Tables.Instance

end

/-! # A bounded supply of distinct same-key tables -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Tables.Instance

open Finset Matrix
open scoped Classical
open FlowPrivate Terminals ResiduePatterns

variable {G : Type} [AddCommGroup G] {r : ℕ} {J : Instance G}
  {E : Type} {R : J.Roots E} {t : ℚ}

variable [Fintype G]

def short (U : Set G) (n : ℕ) : Finset G :=
  univ.filter fun x ↦ ∃ L : List G, L.length ≤ n ∧ (∀ y ∈ L, y ∈ U) ∧ L.sum = x

theorem short_iff {U : Set G} {n : ℕ} {x : G} :
    x ∈ short U n ↔ ∃ L : List G, L.length ≤ n ∧ (∀ y ∈ L, y ∈ U) ∧ L.sum = x := by
  simp [short]

private theorem stable_short (U : Set G) :
    ∃ k < Fintype.card G, short U k = short U (k+1) := by
  by_contra! h
  have grow (n : ℕ) (hn : n ≤ Fintype.card G) : n < (short U n).card := by
    induction n with
    | zero => exact card_pos.mpr ⟨0,short_iff.mpr ⟨[],by simp⟩⟩
    | succ n ih =>
      have sub : short U n ⊆ short U (n+1) := by
        intro x hx
        obtain ⟨L,le,m,s⟩ := short_iff.mp hx
        exact short_iff.mpr ⟨L,le.trans (Nat.le_succ _),m,s⟩
      exact lt_of_le_of_lt (ih (by omega))
        (card_lt_card (ssubset_of_subset_of_ne sub (h n hn)))
  exact (card_le_univ _).not_gt (grow _ le_rfl)

private theorem short_words (U : Set G) :
    ∃ H : AddSubgroup G, U ⊆ H ∧ ∀ x ∈ H,
      ∃ L : List G, L.length ≤ Fintype.card G ∧ (∀ y ∈ L, y ∈ U) ∧ L.sum = x := by
  obtain ⟨k,lt,eq⟩ := stable_short U
  let S := short U k
  have z : (0 : G) ∈ S := short_iff.mpr ⟨[],by simp⟩
  have step {x y : G} (hx : x ∈ U) (hy : y ∈ S) : x + y ∈ S := by
    obtain ⟨L,le,m,rfl⟩ := short_iff.mp hy
    unfold S
    rw [eq]
    exact short_iff.mpr ⟨x::L,by simp [le,hx]; exact m⟩
  have add {x y : G} (hx : x ∈ S) (hy : y ∈ S) : x+y ∈ S := by
    obtain ⟨L,len,m,rfl⟩ := short_iff.mp hx
    clear hx len
    induction L with
    | nil => simpa
    | cons x L ih =>
      rw [List.sum_cons,add_assoc]
      exact step (m _ (by simp)) (ih fun _ hh ↦ m _ (by simp [hh]))
  have neg {x : G} (hx : x ∈ S) : -x ∈ S := by
    have reach : S.image (x+·) = S :=
      eq_of_subset_of_card_le (image_subset_iff.mpr fun _ hy ↦ add hx hy)
        (card_image_of_injective _ (add_right_injective x)).ge
    obtain ⟨y,hy,xy⟩ := mem_image.mp (reach.symm ▸ z : (0 : G) ∈ S.image (x+·))
    exact (neg_eq_of_add_eq_zero_right xy).symm ▸ hy
  let H : AddSubgroup G :=
    { carrier := ↑S
      zero_mem' := z
      add_mem' := fun ha hb ↦ add ha hb
      neg_mem' := fun ha ↦ neg ha }
  refine ⟨H,?_,?_⟩
  · intro x hx
    exact (add_zero x) ▸ step hx z
  intro x hx
  change x ∈ S at hx
  obtain ⟨L,le,m,s⟩ := short_iff.mp (show x ∈ S from hx)
  exact ⟨L,le.trans lt.le,m,s⟩

structure Reserve (J : Instance G) (t : ℚ) where
  H : AddSubgroup G
  S : Finset (Fin J.s)
  bound : S.card ≤ (Fintype.card G)^2
  outside : ∀ i ∉ S, J.baseline t H i
  fill : ∀ x ∈ H, ∃ (A : Finset (Fin J.s)) (y : J.Word), A ⊆ S ∧ A.card ≤ Fintype.card G ∧
    (∀ i ∈ A, J.move i (y i) = 0 ∧ (J.reduced i (y i) : ℚ) ≤ t) ∧
    ∑ i ∈ A, J.shift i (y i) = x

theorem reserve (J : Instance G) (t : ℚ) : Nonempty (J.Reserve t) := by
  let g := Fintype.card G
  let O (x : G) := univ.filter fun i ↦ J.offers t i x
  let U : Set G := {x | g ≤ (O x).card}
  choose P sub card using fun x ↦ exists_subset_card_eq (min_le_right g (O x).card)
  let S := univ.biUnion P
  obtain ⟨H,inc,cover⟩ := short_words U
  refine ⟨H,S,?_,?_,?_⟩
  · calc
      S.card ≤ ∑ x, (P x).card := card_biUnion_le
      _ ≤ ∑ _x : G, g := sum_le_sum fun x _ ↦ (card x).le.trans (min_le_left _ _)
      _ = _ := by simp [g,pow_two]
  · intro i hi x hx
    apply inc
    by_contra bad
    have eq : P x = O x :=
      eq_of_subset_of_card_le (sub x) ((card x).trans (min_eq_right
        (le_of_not_ge (show ¬ g ≤ (O x).card from bad)))).ge
    exact hi (mem_biUnion.mpr ⟨x,mem_univ _,eq.symm ▸ mem_filter.mpr ⟨mem_univ _,hx⟩⟩)
  intro x hx
  obtain ⟨L,le,m,rfl⟩ := cover x hx
  clear hx
  change L.length ≤ g at le
  suffices ∃ (A : Finset (Fin J.s)) (y : J.Word), A ⊆ S ∧ A.card ≤ L.length ∧
      (∀ i ∈ A, J.move i (y i) = 0 ∧ (J.reduced i (y i) : ℚ) ≤ t) ∧
      ∑ i ∈ A, J.shift i (y i) = L.sum by
    obtain ⟨A,y,hA,hc,p,q⟩ := this
    exact ⟨A,y,hA,hc.trans le,p,q⟩
  induction L with
  | nil => exact ⟨∅,J.x,by simp⟩
  | cons x L ih =>
    simp only [List.length_cons,List.forall_mem_cons,List.sum_cons] at le m ⊢
    obtain ⟨A,y,hA,hc,p,q⟩ := ih m.2 (by omega)
    have sz : (P x).card = g := (card x).trans (min_eq_left m.1)
    obtain ⟨i,hi,ne⟩ := exists_mem_notMem_of_card_lt_card
      (show A.card < (P x).card by omega)
    obtain ⟨u,mv,sh,co⟩ := (mem_filter.mp (sub x hi)).2
    have imy : ∀ j ∈ A, Function.update y i u j = y j := fun j hj ↦
      Function.update_of_ne (by rintro rfl; contradiction) _ _
    refine ⟨insert i A,Function.update y i u,insert_subset (mem_biUnion.mpr
      ⟨x,mem_univ _,hi⟩) hA,by rw [card_insert_of_notMem ne]; omega,?_,?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl|hj
      · simpa using And.intro mv co
      rw [imy j hj]
      exact p j hj
    rw [sum_insert ne,Function.update_self,sh,← q]
    exact congrArg (x+·) (sum_congr rfl fun j hj ↦ by rw [imy j hj])

end GroupOptimization.DeltaModularIP.Shared.Flow.Tables.Instance

end

/-! # Filling the residual gain on reserved tables -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Tables.Instance

open Finset Matrix
open scoped Classical
open FlowPrivate Terminals ResiduePatterns

variable {G : Type} [AddCommGroup G] {r : ℕ} {J : Instance G}
  {E : Type} {R : J.Roots E} {t : ℚ}

variable [Fintype G] (P : J.Reserve t)

theorem Reserve.rare {H : AddSubgroup G} (incl : P.H ≤ H) :
    (J.rare H t).card ≤ Fintype.card G ^ 2 := by
  refine le_trans (card_le_card ?_) P.bound
  intro i hi
  obtain ⟨j,mv,no,co⟩ := (mem_filter.mp hi).2
  by_contra absent
  exact no (incl (P.outside i absent _ ⟨j,mv,rfl,by rw [reduced_base mv]; exact co⟩))

def goal (J : Instance G) := J.a - mark J.T J.x

theorem Reserve.forbid {y w : J.Word} (h : J.Ready r) (opt : J.optimal y) (pos : 0 < t)
    (big : (Fintype.card G + 1 : ℚ) * t < J.excess y)
    (free : ∀ i ∈ P.S, w i = J.x i)
    (bal : J.effect w = 0)
    (gain : QuotientAddGroup.mk' P.H (J.net w) = QuotientAddGroup.mk' P.H J.goal)
    (small : (J.expense w : ℚ) ≤ t) : False := by
  have rem : J.goal - J.net w ∈ P.H := by
    apply (QuotientAddGroup.eq_zero_iff _).mp
    change QuotientAddGroup.mk' P.H _ = 0
    rw [map_sub,gain,sub_self]
  obtain ⟨A,x,sub,size,bounds,sum⟩ := P.fill _ rem
  let z : J.Word := fun i ↦ if i ∈ A then x i else w i
  have sz {K : Type} [AddCommGroup K] (f : ∀ i, Fin (J.T i).size → K)
      (hf : ∀ i, f i (J.x i) = 0) :
      ∑ i, f i (z i) = (∑ i, f i (w i)) + ∑ i ∈ A, f i (x i) := by
    have conv : ∑ i ∈ A, f i (x i) = ∑ i, if i ∈ A then f i (x i) else 0 := by
      rw [← sum_filter]
      simp
    rw [conv,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    by_cases hi : i ∈ A
    · simp [z,hi,free i (sub hi),hf]
    simp [z,hi]
  have eff : J.effect z = 0 := by
    rw [effect,sz J.contrib J.contrib_self,← effect,bal,zero_add]
    exact sum_eq_zero fun i hi ↦ by rw [contrib,(bounds i hi).1,emit_zero]
  have feas : J.feasible z := by
    refine ⟨sub_eq_zero.mp ((effect_eq z).symm.trans eff),?_⟩
    have eq : J.net z = J.goal := by
      rw [net,sz J.shift J.shift_self,← net,sum,add_sub_cancel]
    exact sub_left_injective ((net_eq z).symm.trans eq)
  have le : J.excess y ≤ J.expense z := by
    rw [expense_eq eff]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right (opt.2 z feas) _) h.quoted.pos.le
  have cost : (∑ i ∈ A, (J.reduced i (x i) : ℚ)) ≤ Fintype.card G * t := by
    calc
      _ ≤ ∑ _i ∈ A, t := sum_le_sum fun i hi ↦ (bounds i hi).2
      _ = (A.card : ℚ) * t := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast size) pos.le
  rw [expense,sz J.reduced J.reduced_self,← expense] at le
  have le' := (Int.cast_le (R := ℚ)).mpr le
  push_cast at le'
  linarith

end GroupOptimization.DeltaModularIP.Shared.Flow.Tables.Instance

end

/-! # Private copies of terminal vertices and unit connectors -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Tables.Instance

open Finset Matrix
open scoped Classical
open FlowPrivate Terminals ResiduePatterns

variable {G : Type} [AddCommGroup G] {r : ℕ} {J : Instance G}
  {E : Type} {R : J.Roots E} {t : ℚ}

abbrev Slot (J : Instance G) :=
  {p : Fin J.s × Fin 3 // (J.A p.1 p.2).isSome}

def loc (p : J.Slot) := (J.A p.val.1 p.val.2).get p.property

omit [AddCommGroup G] in
theorem at_loc (p : J.Slot) : J.A p.val.1 p.val.2 = some (loc p) :=
  (Option.some_get p.property).symm

abbrev Wide (J : Instance G) := Fin J.n ⊕ J.Slot
abbrev Edge (J : Instance G) (U : Finset E) := U ⊕ (J.Slot × Bool)

def embed (J : Instance G) (x : State (Fin J.n)) : State J.Wide := (.inl x.1,x.2)

def port (p : J.Slot) (b : Bool) : State J.Wide := (.inr p,b)

def join (p : J.Slot) (b : Bool) : Dart J.Wide where
  tail := port p b
  head := J.embed (if b then loc p else mate (loc p))
  diff := by simp [port,embed]

namespace Roots

variable (R : J.Roots E) (U : Finset E)

def src (u : E) : J.Slot := ⟨(R.table u,R.plus u),by simp [R.atPlus]⟩
def dst (u : E) : J.Slot := ⟨(R.table u,R.minus u),by simp [R.atMinus]⟩

omit [AddCommGroup G] in
theorem src_eq (u : E) : loc (R.src u) = (R.dart u).tail :=
  Option.some.inj ((at_loc (R.src u)).symm.trans (R.atPlus u))

omit [AddCommGroup G] in
theorem dst_eq (u : E) : loc (R.dst u) = (R.dart u).head :=
  Option.some.inj ((at_loc (R.dst u)).symm.trans (R.atMinus u))

def link (u : E) : Dart J.Wide where
  tail := port (R.src u) true
  head := port (R.dst u) true
  diff := by
    intro eq
    have := congrArg loc (Sum.inr.inj eq)
    rw [src_eq,dst_eq] at this
    exact (R.dart u).diff (congrArg Prod.fst this)

def network : J.Edge U → Dart J.Wide
  | .inl u => R.link u
  | .inr e => join e.1 e.2

def label (H : AddSubgroup G) : J.Edge U → G ⧸ H
  | .inl u => QuotientAddGroup.mk' H (R.gain u)
  | .inr _ => 0

def large (H : AddSubgroup G) := gainLift (R.network U) (R.label U H)

end Roots

end GroupOptimization.DeltaModularIP.Shared.Flow.Tables.Instance

end

/-! # Projection and local bounds from balance at the private copies -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Tables.Instance

open Finset Matrix
open scoped Classical
open FlowPrivate Terminals ResiduePatterns

variable {G : Type} [AddCommGroup G] {r : ℕ} {J : Instance G}
  {E : Type} {R : J.Roots E} {t : ℚ}

private def imagePin (J : Instance G) : J.Wide → Fin J.n → ℤ
  | .inl v => atom (v,true)
  | .inr p => atom (loc p)

private def collapse (J : Instance G) : (J.Wide → ℤ) →+ (Fin J.n → ℤ) where
  toFun z := ∑ v, z v • J.imagePin v
  map_zero' := by simp
  map_add' := by intros; simp [add_smul,sum_add_distrib]

omit [AddCommGroup G] in
private theorem collapse_atom (J : Instance G) (x : State J.Wide) :
    J.collapse (atom x) = sgn x.2 • J.imagePin x.1 := by
  rcases x with ⟨v|v,b⟩ <;> simp [collapse,atom]

omit [AddCommGroup G] in
private theorem collapse_join (p : J.Slot) (b : Bool) : J.collapse (join p b).val = 0 := by
  rw [Dart.val,map_sub,collapse_atom,collapse_atom]
  ext v
  cases b <;> cases e : (loc p).2 <;>
    simp [join,port,embed,mate,imagePin,sgn,atom,e] <;> split <;> simp

namespace Roots

variable {U : Finset E} {H : AddSubgroup G} {S : Finset (J.Edge U)}

omit [AddCommGroup G] in
private theorem collapse_link (R : J.Roots E) (u : E) :
    J.collapse (R.link u).val = Values R.dart u := by
  rw [Dart.val,map_sub,collapse_atom,collapse_atom]
  simp [link,port,imagePin,src_eq,dst_eq,sgn,Values,Dart.val]

def picked (S : Finset (J.Edge U)) := univ.filter fun u : U ↦ Sum.inl u ∈ S

omit [AddCommGroup G] in
private theorem split_edges {M : Type} [AddCommMonoid M] (S : Finset (J.Edge U))
    (f : J.Edge U → M) :
    (∑ a ∈ S, f a) = (∑ u ∈ picked S, f (.inl u)) +
      ∑ p : J.Slot, ∑ b : Bool, if Sum.inr (p,b) ∈ S then f (.inr (p,b)) else 0 := by
  rw [picked,sum_filter,← Fintype.sum_prod_type' (fun p b ↦
    if Sum.inr (p,b) ∈ S then f (.inr (p,b)) else 0)]
  have eq : S = univ.filter (· ∈ S) := by simp
  conv =>
    lhs
    rw [eq,sum_filter,Fintype.sum_sum_type]

theorem picked_gain (R : J.Roots E) (H : AddSubgroup G) (S : Finset (J.Edge U)) :
    (∑ e ∈ S, R.label U H e) = QuotientAddGroup.mk' H (∑ u ∈ picked S, R.gain u.val) := by
  rw [split_edges]
  simp [label]

omit [AddCommGroup G] in
theorem picked_values (bal : (∑ e ∈ S, Values (R.network U) e) = 0) :
    (∑ u ∈ picked S, Values R.dart u.val) = 0 := by
  have eq := congrArg J.collapse bal
  rw [split_edges] at eq
  simpa [Values,network,map_sum,apply_ite J.collapse,collapse_link,collapse_join] using eq

def bucket (R : J.Roots E) (S : Finset (J.Edge U)) (i : Fin J.s) :=
  (picked S).filter fun u : U ↦ R.table u = i

omit [AddCommGroup G] in
private theorem link_at (R : J.Roots E) (p : J.Slot) (u : E) :
    (R.link u).val (.inr p) =
      if R.table u = p.val.1 then rootKey (R.plus u) (R.minus u) p.val.2 else 0 := by
  by_cases e : R.table u = p.val.1
  · simp [Dart.val,link,atom,port,sgn,Subtype.ext_iff,src,dst,Prod.ext_iff,e,rootKey]
  simp [Dart.val,link,atom,port,Subtype.ext_iff,src,dst,Prod.ext_iff,e,Ne.symm e]

omit [AddCommGroup G] in
private theorem copy_bound (p : J.Slot)
    (bal : (∑ e ∈ S, Values (R.network U) e) = 0) :
    |(∑ u ∈ R.bucket S p.val.1, rootKey (R.plus u.val) (R.minus u.val)) p.val.2| ≤ 1 := by
  have conn (q : J.Slot) (b : Bool) :
      (join q b).val (.inr p) = if q = p then sgn b else 0 := by
    simp [Dart.val,atom,join,port,embed,eq_comm]
  have eq := congrFun bal (.inr p)
  rw [split_edges] at eq
  simp only [Pi.add_apply,Finset.sum_apply,Values,network,link_at,ite_apply,conn,
    Pi.zero_apply] at eq
  have aux (q : J.Slot) (b : Bool) :
      (if Sum.inr (q,b) ∈ S then if q = p then sgn b else 0 else 0) =
        if q = p then (if Sum.inr (p,b) ∈ S then sgn b else 0) else 0 := by
    by_cases e : q = p <;> simp [e]
  simp only [aux,← ite_sum_zero] at eq
  rw [bucket,Finset.sum_apply,sum_filter]
  rw [sum_ite_eq' _ p] at eq
  simp only [mem_univ,ite_true,Fintype.sum_bool,sgn] at eq
  simp only [Bool.false_eq_true,ite_false] at eq
  rw [abs_le]
  split_ifs at eq <;> omega

omit [AddCommGroup G] in
theorem picked_bound (i : Fin J.s) (k : Fin 3)
    (bal : (∑ e ∈ S, Values (R.network U) e) = 0) :
    |(∑ u ∈ R.bucket S i, rootKey (R.plus u.val) (R.minus u.val)) k| ≤ 1 := by
  by_cases ex : (J.A i k).isSome
  · exact copy_bound ⟨(i,k),ex⟩ bal
  rw [Finset.sum_apply,sum_eq_zero]
  · simp
  intro u hu
  have eq : R.table u = i := (mem_filter.mp hu).2
  have a : k ≠ R.plus u := by
    rintro rfl
    simp [← eq,R.atPlus] at ex
  have b : k ≠ R.minus u := by
    rintro rfl
    simp [← eq,R.atMinus] at ex
  simp [rootKey,a,b]

end Roots

end GroupOptimization.DeltaModularIP.Shared.Flow.Tables.Instance

end

/-! # Expanding a cycle through the private copies without losing gain -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Tables.Instance

open Finset Matrix
open scoped Classical
open FlowPrivate Terminals ResiduePatterns

variable {G : Type} [AddCommGroup G] {r : ℕ} {J : Instance G}
  {E : Type} {R : J.Roots E} {t : ℚ}

open GainGraphs PackingTransversals WallAccess

def site (J : Instance G) : J.Wide → Fin J.n
  | .inl v => v
  | .inr p => (loc p).1

namespace Roots

variable {U : Finset E} {H : AddSubgroup G} {X : Finset J.Wide}

private def triple (R : J.Roots E) (u : U) (b : Bool) : List (J.Edge U × Bool) :=
  [(.inr ((if b then R.src u else R.dst u),!b),false),
   (.inl u,b),
   (.inr ((if b then R.dst u else R.src u),b),true)]

private theorem triple_path (R : J.Roots E) (H : AddSubgroup G) (u : U) (b : Bool) :
    Follows (R.large U H) (J.embed (R.graph.tail (u,b))) (R.triple u b)
      (J.embed (R.graph.head (u,b))) := by
  cases b <;> simp [Follows,triple,graph,large,gainLift,network,join,link,
    port,embed,mate,src_eq,dst_eq]

private theorem triple_safe (R : J.Roots E) (H : AddSubgroup G) (u : U) (b : Bool)
    (ht : (R.graph.tail (u,b)).1 ∉ X.image J.site)
    (hh : (R.graph.head (u,b)).1 ∉ X.image J.site)
    (a) (ha : a ∈ R.triple u b) : ((R.large U H).head a).1 ∉ X := by
  intro mem
  have bad := mem_image_of_mem J.site mem
  simp only [triple,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl <;> cases b <;>
    simp only [graph,large,gainLift,network,join,link,port,embed,mate,site,src_eq,dst_eq,
      Bool.not_true,Bool.not_false,Bool.false_eq_true,ite_true,ite_false] at ht hh bad <;>
    contradiction

private theorem expand {x y : State (Fin J.n)} {L : List (E × Bool)} (H : AddSubgroup G)
    (path : Follows R.graph x L y) (ok : ∀ a ∈ L, a.1 ∈ U)
    (free : ∀ a ∈ L, (R.graph.tail a).1 ∉ X.image J.site ∧
      (R.graph.head a).1 ∉ X.image J.site) :
    ∃ T, Follows (R.large U H) (J.embed x) T (J.embed y) ∧
      (T.map (R.large U H).gain).sum = QuotientAddGroup.mk' H (L.map R.graph.gain).sum ∧
      ∀ a ∈ T, ((R.large U H).head a).1 ∉ X := by
  induction L generalizing x with
  | nil => obtain rfl : x = y := path; exact ⟨[],rfl,by simp⟩
  | cons e L ih =>
    obtain ⟨u,b⟩ := e
    obtain ⟨rfl,path⟩ := path
    obtain ⟨T,p,g,s⟩ := ih path (fun _ h ↦ ok _ (List.mem_cons_of_mem _ h))
      (fun _ h ↦ free _ (List.mem_cons_of_mem _ h))
    let z : U := ⟨u,ok _ List.mem_cons_self⟩
    refine ⟨R.triple z b ++ T,(follows_append _ _).mpr ⟨_,R.triple_path H z b,p⟩,?_,?_⟩
    · rw [List.map_append,List.sum_append,g,List.map_cons,List.sum_cons,map_add]
      simp [triple,large,graph,gainLift,label,z]
    intro a ha
    rcases List.mem_append.mp ha with m|m
    · obtain ⟨l,r⟩ := free _ List.mem_cons_self
      exact triple_safe R H z b l r _ m
    exact s a m

theorem expansion (C : SimpleCycle R.graph) (H : AddSubgroup G)
    (ok : ∀ a ∈ C.arcs, a.1 ∈ U)
    (safe : Disjoint C.verts (both (X.image J.site))) :
    ∃ W : Walk (R.large U H), W.finish = W.start ∧ W.Avoids (both X) ∧
      W.gain = QuotientAddGroup.mk' H C.gain := by
  have free {v} (hv : v ∈ C.verts) : v.1 ∉ X.image J.site :=
    fun bad ↦ disjoint_left.mp safe hv (mem_product.mpr ⟨bad,mem_univ _⟩)
  obtain ⟨T,p,g,s⟩ := expand (X := X) H C.follows ok
    (fun _ he ↦ ⟨free ((cycle_visit C).mp (tail_mem_verts _ he)),
      free ((cycle_visit C).mp (head_mem_verts _ he))⟩)
  let W : Walk (R.large U H) := ⟨_,_,T,p⟩
  refine ⟨W,congrArg J.embed C.closed,?_,g⟩
  intro v hv bad
  have hit := (mem_product.mp bad).1
  rcases List.mem_cons.mp hv with rfl | hv
  · exact free (cycle_start_mem C) (mem_image_of_mem J.site hit)
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hv
  exact s a ha hit

end Roots

end GroupOptimization.DeltaModularIP.Shared.Flow.Tables.Instance

end

/-! # A single cheap family of moves surviving deletion and avoiding reserved tables -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Tables.Instance

open Finset Matrix
open scoped Classical
open FlowPrivate Terminals ResiduePatterns

variable {G : Type} [AddCommGroup G] {r : ℕ} {J : Instance G}
  {E : Type} {R : J.Roots E} {t : ℚ}

open GainGraphs PackingTransversals WallAccess

private theorem pooled_cost {I : Type} [Fintype I] (w : E → ℚ) (nonneg : ∀ u, 0 ≤ w u)
    (A : I → Finset (E × Bool)) (U : Finset E)
    (sub : ∀ u ∈ U, ∃ i b, (u,b) ∈ A i)
    (bound : ∀ i, (Fintype.card I : ℚ) * ∑ j ∈ A i, w j.1 ≤ t)
    (pos : 0 < Fintype.card I) : ∑ u ∈ U, w u ≤ t := by
  let f (u : E) (a : E × Bool) := if u = a.1 then w a.1 else 0
  have nn (u) (a) : 0 ≤ f u a := by unfold f; split <;> simp [nonneg]
  have le : ∑ u ∈ U, w u ≤ ∑ i, ∑ j ∈ A i, w j.1 := by
    calc
      _ ≤ ∑ u ∈ U, ∑ i, ∑ j ∈ A i, f u j := by
        apply sum_le_sum
        intro u hu
        obtain ⟨i,b,hb⟩ := sub u hu
        have le := single_le_sum (s := univ) (f := fun k ↦ ∑ a ∈ A k, f u a)
          (fun _ _ ↦ sum_nonneg fun _ _ ↦ nn ..) (mem_univ i)
        exact le_trans (by simpa [f] using single_le_sum (f := f u) (fun _ _ ↦ nn ..) hb) le
      _ ≤ _ := by
        rw [sum_comm]
        apply sum_le_sum
        intro i _
        rw [sum_comm]
        apply sum_le_sum
        intro j _
        simp [f]
        split <;> simp [nonneg]
  apply le_of_mul_le_mul_left _ (show (0 : ℚ) < Fintype.card I by exact_mod_cast pos)
  apply le_trans (mul_le_mul_of_nonneg_left le (by positivity))
  rw [mul_sum]
  simpa using sum_le_sum (s := univ) (fun i _ ↦ bound i)

variable [Fintype G]

def Reserve.blocked (P : J.Reserve t) : Finset (State (Fin J.n)) :=
  both (P.S.biUnion fun i ↦ univ.biUnion fun k ↦
    ((J.A i k).map Prod.fst).toFinset)

theorem Reserve.blocked_size (P : J.Reserve t) :
    P.blocked.card ≤ 6 * Fintype.card G ^ 2 := by
  have le (i : Fin J.s) :
      (univ.biUnion fun k ↦ ((J.A i k).map Prod.fst).toFinset).card ≤ 3 := by
    refine le_trans card_biUnion_le ?_
    apply le_trans (b := ∑ _k : Fin 3, 1)
    · apply sum_le_sum
      intro k _
      cases J.A i k <;> simp
    simp
  unfold blocked both
  rw [card_product,card_univ,Fintype.card_bool]
  have lt := card_biUnion_le.trans (sum_le_sum (s := P.S) (fun i _ ↦ le i))
  simp at lt
  have := P.bound
  omega

theorem Reserve.blocked_hit (P : J.Reserve t) {a : E × Bool} (ha : R.table a.1 ∈ P.S) :
    R.graph.tail a ∈ P.blocked := by
  refine mem_product.mpr ⟨mem_biUnion.mpr ⟨_,ha,?_⟩,mem_univ _⟩
  obtain ⟨u,_|_⟩ := a
  · exact mem_biUnion.mpr ⟨R.minus u,mem_univ _,by simp [Roots.graph,gainLift,mate,R.atMinus]⟩
  exact mem_biUnion.mpr ⟨R.plus u,mem_univ _,by simp [Roots.graph,gainLift,R.atPlus]⟩

variable [Fintype E] [Fintype (AddSubgroup G)]

def Robust (R : J.Roots E) (t : ℚ) (c : ℕ) (H : AddSubgroup G) : Prop :=
  ∃ S : Finset (E × Bool), (Fintype.card (AddSubgroup G) : ℚ) * ∑ j ∈ S, (R.w j.1 : ℚ) ≤ t ∧
    ∀ X : Finset (State (Fin J.n)), X.card ≤ c →
      ∃ C : SimpleCycle R.graph, C.gain ∉ H ∧ Disjoint C.verts X ∧ ∀ j ∈ C.arcs, j ∈ S

theorem Reserve.pool (P : J.Reserve t) {d : ℕ} (h : J.Ready r) (pos : 0 < t)
    (rob : ∀ H : AddSubgroup G, P.H ≤ H → H ≠ ⊤ →
      Robust R t (2*d + 6 * Fintype.card G ^ 2) H) :
    ∃ U : Finset E, (∑ u ∈ U, (R.w u : ℚ)) ≤ t ∧ (∀ u ∈ U, R.table u ∉ P.S) ∧
      ∀ H : AddSubgroup G, P.H ≤ H → H ≠ ⊤ → ∀ X : Finset J.Wide, X.card ≤ d →
        ∃ C : SimpleCycle R.graph, C.gain ∉ H ∧ Disjoint C.verts (both (X.image J.site)) ∧
          ∀ j ∈ C.arcs, j.1 ∈ U := by
  have pick (H : AddSubgroup G) :
      ∃ S : Finset (E × Bool), (Fintype.card (AddSubgroup G) : ℚ) * ∑ j ∈ S, (R.w j.1 : ℚ) ≤ t ∧
        (P.H ≤ H ∧ H ≠ ⊤ → ∀ X : Finset (State (Fin J.n)),
          X.card ≤ 2*d + 6 * Fintype.card G ^ 2 →
          ∃ C : SimpleCycle R.graph, C.gain ∉ H ∧ Disjoint C.verts X ∧ ∀ j ∈ C.arcs, j ∈ S) := by
    by_cases e : P.H ≤ H ∧ H ≠ ⊤
    · obtain ⟨S,cheap,ok⟩ := rob H e.1 e.2
      exact ⟨S,cheap,fun _ ↦ ok⟩
    exact ⟨∅,by simp [pos.le],fun hh ↦ (e hh).elim⟩
  choose S cheap ok using pick
  let U := univ.filter fun u ↦ R.table u ∉ P.S ∧ ∃ H b, (u,b) ∈ S H
  refine ⟨U,pooled_cost _ (fun u ↦ by exact_mod_cast weight_nonneg h (R.table u) (R.item u))
    S U (fun _ hu ↦ (mem_filter.mp hu).2.2) cheap Fintype.card_pos,
    fun _ hu ↦ (mem_filter.mp hu).2.1,?_⟩
  intro H sub proper X size
  have small : (both (X.image J.site) ∪ P.blocked).card ≤ 2*d + 6 * Fintype.card G ^ 2 := by
    refine (card_union_le ..).trans (Nat.add_le_add ?_ P.blocked_size)
    rw [both,card_product,card_univ,Fintype.card_bool,mul_comm]
    exact Nat.mul_le_mul_left _ (card_image_le.trans size)
  obtain ⟨C,g,free,use⟩ := ok H ⟨sub,proper⟩ _ small
  refine ⟨C,g,disjoint_union_right.mp free |>.1,?_⟩
  intro j hj
  refine mem_filter.mpr ⟨mem_univ _,?_,H,j.2,use j hj⟩
  intro hit
  exact disjoint_left.mp free ((cycle_visit C).mp (tail_mem_verts _ hj))
    (mem_union_right _ (P.blocked_hit hit))

end GroupOptimization.DeltaModularIP.Shared.Flow.Tables.Instance

end

/-! # Realizing a balanced binary selection at cost at most its weight -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Tables.Instance

open Finset Matrix
open scoped Classical
open FlowPrivate Terminals ResiduePatterns

variable {G : Type} [AddCommGroup G] {r : ℕ} {J : Instance G}
  {E : Type} {R : J.Roots E} {t : ℚ}

namespace Roots

variable {U : Finset E} {S : Finset (J.Edge U)}

private def localItem (R : J.Roots E) (i : Fin J.s) (u : E) : Fin (J.T i).size :=
  if eq : R.table u = i then eq ▸ R.item u else J.x i

private theorem bucket_word (h : J.Ready r)
    (cheap : ∑ u ∈ U, (R.w u : ℚ) ≤ t)
    (bal : (∑ e ∈ S, Values (R.network U) e) = 0)
    (i : Fin J.s) (H : AddSubgroup G)
    (base : R.bucket S i ≠ ∅ → J.baseline t H i) :
    ∃ w, (R.bucket S i = ∅ → w = J.x i) ∧
      J.contrib i w = ∑ u ∈ R.bucket S i, Values R.dart u.val ∧
      QuotientAddGroup.mk' H (J.shift i w) =
        QuotientAddGroup.mk' H (∑ u ∈ R.bucket S i, R.gain u.val) ∧
      J.reduced i w ≤ ∑ u ∈ R.bucket S i, R.w u.val := by
  by_cases ne : R.bucket S i = ∅
  · exact ⟨J.x i,by simp [ne]⟩
  let L := (R.bucket S i).toList.map (fun u ↦ R.localItem i u.val)
  have eq {K : Type} [AddCommMonoid K] (f : ∀ i, Fin (J.T i).size → K) :
      (L.map (f i)).sum = ∑ u ∈ R.bucket S i, f (R.table u.val) (R.item u.val) := by
    unfold L
    rw [List.map_map,← List.sum_toFinset _ (Finset.nodup_toList _),Finset.toList_toFinset]
    apply sum_congr rfl
    intro u hu
    obtain rfl := (mem_filter.mp hu).2
    simp [localItem]
  have em : (L.map (J.move i)).sum =
      ∑ u ∈ R.bucket S i, rootKey (R.plus u.val) (R.minus u.val) := by
    rw [eq J.move]
    simp only [R.key]
  have ew : (L.map (J.weight i)).sum = ∑ u ∈ R.bucket S i, R.w u.val := eq J.weight
  have roots : ∀ u ∈ L, J.IsRoot i u := by
    intro v hv
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hv
    obtain rfl := (mem_filter.mp (Finset.mem_toList.mp hu)).2
    exact ⟨_,_,by simpa [localItem] using R.key u.val⟩
  have small : ((L.map (J.weight i)).sum : ℚ) ≤ t := by
    rw [ew,Int.cast_sum]
    rw [← sum_attach U (fun u ↦ (R.w u : ℚ))] at cheap
    exact le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun u _ _ ↦
      by exact_mod_cast weight_nonneg h (R.table u.val) (R.item u.val)) cheap
  obtain ⟨w,mv,sh,cost⟩ := recover h (base ne) L roots
    (by rw [em]; exact fun k ↦ picked_bound i k bal) small
  rw [ew] at cost
  refine ⟨w,fun e ↦ (ne e).elim,?_,?_,cost⟩
  · rw [contrib,mv,eq J.move,emit_sum]
    apply sum_congr rfl
    intro u hu
    obtain rfl := (mem_filter.mp hu).2
    exact R.contrib_eq _
  rw [eq J.shift] at sh
  exact sh

variable [Fintype G]

theorem missing (P : J.Reserve t) (R : J.Roots E) (U : Finset E)
    {y : J.Word} (h : J.Ready r) (opt : J.optimal y) (pos : 0 < t)
    (big : (Fintype.card G + 1 : ℚ) * t < J.excess y)
    (cheap : ∑ u ∈ U, (R.w u : ℚ) ≤ t) (away : ∀ u ∈ U, R.table u ∉ P.S) :
    ∃ a, ∀ S : Finset (J.Edge U), (∑ e ∈ S, Values (R.network U) e) = 0 →
      ∑ e ∈ S, R.label U P.H e ≠ a := by
  refine ⟨QuotientAddGroup.mk' P.H J.goal,?_⟩
  intro S bal gain
  have nil (i) (hi : i ∈ P.S) : R.bucket S i = ∅ := by
    apply eq_empty_of_forall_notMem
    intro u hu
    exact away _ u.property ((mem_filter.mp hu).2.symm ▸ hi)
  choose w free eff net cost using fun i ↦ bucket_word h cheap bal i P.H
    (fun ne ↦ P.outside i fun hi ↦ ne (nil i hi))
  have collect {K : Type} [AddCommMonoid K] (f : E → K) :
      ∑ i, ∑ u ∈ R.bucket S i, f u.val = ∑ u ∈ picked S, f u.val :=
    sum_fiberwise (picked S) (fun u ↦ R.table u.val) (fun u ↦ f u.val)
  apply P.forbid h opt pos big (w := w) (fun i hi ↦ free i (nil i hi))
  · rw [effect,sum_congr rfl (fun i _ ↦ eff i),collect (Values R.dart)]
    exact picked_values bal
  · rw [picked_gain] at gain
    rw [Instance.net,map_sum,sum_congr rfl (fun i _ ↦ net i),← map_sum,collect R.gain]
    exact gain
  have le := sum_le_sum (s := univ) (fun i _ ↦ cost i)
  rw [collect R.w] at le
  apply le_trans (Int.cast_le.mpr le)
  rw [Int.cast_sum]
  rw [← sum_attach U (fun u ↦ (R.w u : ℚ))] at cheap
  exact le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun u _ _ ↦
    by exact_mod_cast weight_nonneg h (R.table u.val) (R.item u.val)) cheap

end Roots

end GroupOptimization.DeltaModularIP.Shared.Flow.Tables.Instance

end

/-! # Projecting disjoint obstructions to the original terminal sets -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Tables.Instance

open Finset Matrix
open scoped Classical
open FlowPrivate Terminals ResiduePatterns

variable {G : Type} [AddCommGroup G] {r : ℕ} {J : Instance G}
  {E : Type} {R : J.Roots E} {t : ℚ}

namespace Roots

variable {U : Finset E}

private def physical (X : Finset (State J.Wide)) :=
  univ.filter fun v ↦ ∃ b, J.embed (v,b) ∈ X

omit [AddCommGroup G] in
private theorem obstruction {X : Finset (State J.Wide)}
    (bad : (lift (Set.range (R.network U))).Bad X) : ¬ balance J.A (physical X) := by
  rintro ⟨c,co⟩
  let common (i : Fin J.s) := decide
    (∃ k v a, J.A i k = some (v,a) ∧ v ∈ physical X ∧ c v = a)
  have eq (p : J.Slot) (hp : (loc p).1 ∈ physical X) :
      common p.val.1 = (c (loc p).1 == (loc p).2) := by
    apply Bool.eq_iff_iff.mpr
    simp only [common,decide_eq_true_eq,beq_iff_eq]
    constructor
    · rintro ⟨k,v,a,hk,hv,e⟩
      have := co _ _ _ _ _ (loc p).1 (loc p).2 hk (at_loc p) hv hp
      simpa [e] using this.symm
    exact fun h ↦ ⟨p.val.2,_,_,at_loc p,hp,h⟩
  let color : J.Wide → Bool := Sum.elim c fun p ↦ common p.val.1
  let tag (x : State J.Wide) := (color x.1 == x.2)
  have eq_conn (p : J.Slot) (b : Bool) (hp : (loc p).1 ∈ physical X) :
      tag (join p b).tail = tag (join p b).head := by
    cases b <;> simp [tag,color,join,port,embed,mate,eq p hp]
    cases c (loc p).1 <;> cases (loc p).2 <;> rfl
  have edge (i : J.Edge U) (sub : ∃ b, ((R.network U i).head.1,b) ∈ X) :
      tag (R.network U i).tail = tag (R.network U i).head := by
    cases i with
    | inl u => rfl
    | inr e =>
      obtain ⟨p,b⟩ := e
      apply eq_conn
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      cases b <;> simpa [network,join,embed,mate] using sub
  have step {x y} (hx : x ∈ X) (hy : y ∈ X) (i : J.Edge U)
      (go : (R.network U i).Goes x y) : tag x = tag y := by
    rcases go with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact edge i ⟨_,hy⟩
    have := edge i ⟨_,hx⟩
    have flip (x : State J.Wide) : tag (mate x) = !tag x := by
      rcases x with ⟨v,_|_⟩ <;> simp [tag,mate]
    rw [flip,flip,this]
  have walk {x y k} (p : (lift (Set.range (R.network U))).Walk X k x y) :
      x ∈ X ∧ tag x = tag y := by
    induction p with
    | here hx => exact ⟨hx,rfl⟩
    | step hx e _ ih =>
      refine ⟨hx,Eq.trans ?_ ih.2⟩
      rcases e with ⟨_,⟨i,rfl⟩,go|go⟩
      · exact step hx ih.1 i go
      exact (step ih.1 hx i go).symm
  obtain ⟨_,⟨v,b⟩,_,_,_,path⟩ := bad
  have impossible := (walk path).2
  cases b <;> cases hv : color v <;> simp [tag,lift,mate,hv] at impossible

omit [AddCommGroup G] in
private theorem present {X : Finset (State J.Wide)} {v : Fin J.n}
    (stable : (lift (Set.range (R.network U))).Stable X)
    (hv : v ∈ physical X) : J.embed (v,true) ∈ X := by
  obtain ⟨_|_,h⟩ := (mem_filter.mp hv).2
  · exact stable _ h
  exact h

theorem packed (R : J.Roots E) (U : Finset E) (h : J.Ready r) :
    (lift (Set.range (R.network U))).Pack univ r := by
  intro A bad dis
  let e := (Fintype.equivFinOfCardEq (Fintype.card_coe A)).symm
  apply h.valid.packed (fun i ↦ physical (e i).val)
  · intro i j ne
    apply disjoint_left.mpr
    intro v hi hj
    have diff : (e i).val ≠ (e j).val := fun he ↦ ne (e.injective (Subtype.ext he))
    exact disjoint_left.mp (dis _ (e i).property _ (e j).property diff)
      (present (bad _ (e i).property).2.1 hi) (present (bad _ (e j).property).2.1 hj)
  exact fun i ↦ obstruction (bad _ (e i).property).2.2

end Roots

end GroupOptimization.DeltaModularIP.Shared.Flow.Tables.Instance

end

/-! # Cheap robust cycles force a repair cheaper than the optimal gap -/

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Tables

open Finset
open scoped Classical

theorem cheapRepair : CheapRepair := by
  intro r G _ _
  let _ := Fintype.ofFinite (AddSubgroup G)
  obtain ⟨d,equality⟩ := flowWalkEquality r (Fintype.card G)
  refine ⟨2*d + 6 * Fintype.card G ^ 2,Fintype.card (AddSubgroup G),Fintype.card_pos,?_⟩
  intro J E _ R y t h opt pos big
  obtain ⟨P⟩ := J.reserve t
  by_contra bad
  have rob (H : AddSubgroup G) (sub : P.H ≤ H) (proper : H ≠ ⊤) :
      Instance.Robust R t (2*d + 6 * Fintype.card G ^ 2) H := by
    by_contra no
    exact bad ⟨H,proper,P.rare sub,no⟩
  obtain ⟨U,cheap,away,survive⟩ := P.pool h pos rob
  let π := QuotientAddGroup.mk' P.H
  have surj : Function.Surjective π := QuotientAddGroup.mk'_surjective _
  let _ := Fintype.ofSurjective π surj
  obtain ⟨X,H,size,proper,cut⟩ := equality (R.network U) (R.label U P.H)
    (Fintype.card_le_of_surjective π surj) (R.packed U h)
    (R.missing P U h opt pos big cheap away)
  have sub : P.H ≤ H.comap π := by
    intro x hx
    change π x ∈ H
    have eq : π x = 0 := (QuotientAddGroup.eq_zero_iff x).mpr hx
    rw [eq]
    exact H.zero_mem
  have strict : H.comap π ≠ ⊤ := by
    intro eq
    apply proper
    apply top_unique
    intro z _
    obtain ⟨x,rfl⟩ := surj z
    exact show x ∈ H.comap π by rw [eq]; trivial
  obtain ⟨C,escape,safe,ok⟩ := survive _ sub strict _ size
  obtain ⟨W,closed,dis,gain⟩ := Instance.Roots.expansion C P.H ok safe
  exact escape (show π C.gain ∈ H from gain ▸ cut W closed dis)

end GroupOptimization.DeltaModularIP.Shared.Flow.Tables

/-! # Computing the scaled tie-breaking prices -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Tables

open Finset Matrix
open scoped Classical

open FlowPrivate Terminals ResiduePatterns GroupSFM GroupSFM.Machine GroupConstrainedIP
open TrimodularIP.Margin Certificates

variable {G : Type} [AddCommGroup G] {g r : ℕ} {e : Fin g ≃ G}
  {Ω : Type} {src : Ω → Value} {E : Env Ω} {s n : Ω → ℕ} {a : Ω → G}
  {T : ∀ i, Fin (s i) → Menu G} {A : ∀ i, Fin (s i) → Path (n i)}
  {x y : ∀ i, Pick (T i)} {d : ∀ i, Fin (n i) → ℤ}
  {q : ∀ i, Quote (n i) (s i)} {J : Ω → Instance G}

def indices {k : ℕ} (U : Fin k → Menu G) (x : Pick U) : Value :=
  .vec k fun j ↦ .idx (x j).val

theorem travelCode {u v : Ω → Triple}
    (left : SP E (fun i ↦ .integerVector (u i)))
    (right : SP E (fun i ↦ .integerVector (v i))) :
    SP E (fun i ↦ .rat (travel (u i) (v i))) := by
  simp only [travel,Int.cast_sum]
  refine left.len.sumQ fun _ l j ↦ ?_
  exact (((right.pull l).entry j).subQ ((left.pull l).entry j)).absQ.congr
    fun _ ↦ by simp

omit [AddCommGroup G] in
theorem spreadCode (data : SP E (fun i ↦ menus (T i) e))
    (p : SP E (fun i ↦ indices (T i) (x i))) :
    SP E (fun i ↦ .rat (spread (T i) (x i))) := by
  simp only [spread,Int.cast_sum]
  refine data.len.sumQ fun _ h j ↦ ?_
  have menu := (data.pull h).get (i := fun i ↦ i.2) j
  have idx := (p.pull h).get (i := fun i ↦ i.2) j
  have x := (menu.get (i := fun i ↦ x i.1 i.2) idx).fst
  exact menu.len.sumQ fun _ l k ↦
    travelCode (x.pull l) ((menu.pull l).get (i := fun i ↦ i.2) k).fst

omit [AddCommGroup G] in
theorem tiltCode (data : SP E (fun i ↦ menus (T i) e))
    (p : SP E (fun i ↦ indices (T i) (x i))) :
    SP E (fun i ↦ menus (tilted (T i) (x i)) e) := by
  have b := (spreadCode data p).addQ (Run.oneQ E)
  refine data.len.vec fun _ h j ↦ ?_
  have menu := (data.pull h).get (i := fun i ↦ i.2) j
  have idx := (p.pull h).get (i := fun i ↦ i.2) j
  have base := (menu.get (i := fun i ↦ x i.1 i.2) idx).fst
  refine menu.len.vec fun _ l k ↦ ?_
  have item := (menu.pull l).get (i := fun i ↦ i.2) k
  have dist := travelCode (base.pull l) item.fst
  have val := (((b.pull (l.trans h)).mulQ item.snd.snd).addQ dist)
  refine item.fst.both (item.snd.fst.both (Q := fun _ _ ↦ True) ?_)
  exact val.congr fun _ ↦ by simp [tilted,recost]

end GroupOptimization.DeltaModularIP.Shared.Flow.Tables

end

/-! # Selecting the entries with the original key and cost -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Tables

open Finset Matrix
open scoped Classical

open FlowPrivate Terminals ResiduePatterns GroupSFM GroupSFM.Machine GroupConstrainedIP
open TrimodularIP.Margin Certificates

variable {G : Type} [AddCommGroup G] {g r : ℕ} {e : Fin g ≃ G}
  {Ω : Type} {src : Ω → Value} {E : Env Ω} {s n : Ω → ℕ} {a : Ω → G}
  {T : ∀ i, Fin (s i) → Menu G} {A : ∀ i, Fin (s i) → Path (n i)}
  {x y : ∀ i, Pick (T i)} {d : ∀ i, Fin (n i) → ℤ}
  {q : ∀ i, Quote (n i) (s i)} {J : Ω → Instance G}

open private Wire.sameTriple from GroupOptimization.DeltaModularIP.Shared.Flow.EqualityGeometryLayout

omit [AddCommGroup G] in
theorem homeCode (arg : SP E (fun i ↦ (J i).input e)) :
    SP E (fun i ↦ masks (J i).T (J i).home) := by
  have ms := arg.fst.snd
  refine ms.len.vec fun _ h j ↦ ?_
  have menu := (ms.pull h).get (i := fun i ↦ i.2) j
  have idx := (arg.snd.fst.pull h).get (i := fun i ↦ i.2) j
  have home := menu.get (i := fun i ↦ (J i.1).x i.2) idx
  refine menu.len.mask fun _ l k ↦ ?_
  have item := (menu.pull l).get (i := fun i ↦ i.2) k
  have same := Wire.sameTriple item.fst (home.fst.pull l)
  exact (same.conj (item.snd.snd.eqQ (home.snd.snd.pull l))).iff fun _ ↦ by
    simp [Instance.home]

theorem home_opt {K : Instance G} {v : K.Word} (h : Quoted K.A K.T (total K.A K.T K.x) K.x K.q)
    (m : ∀ i, v i ∈ K.home i) (a : mark K.T v = K.a) :
    answer K.A K.T (total K.A K.T K.x) K.a True v := by
  have eq (i) := (mem_filter.mp (m i)).2
  have b : total K.A K.T v = total K.A K.T K.x :=
    sum_congr rfl fun i _ ↦ congrArg (emit (K.A i)) (eq i).1
  have w : cost K.T v = cost K.T K.x := sum_congr rfl fun i _ ↦ (eq i).2
  exact ⟨fun _ ↦ ⟨b,a⟩,fun y hy _ ↦ ⟨trivial,w.trans_le (h.best y hy)⟩⟩

theorem gap_of_no_home {K : Instance G}
    (h : Quoted K.A K.T (total K.A K.T K.x) K.x K.q)
    (s : Separated K.A K.T (total K.A K.T K.x) K.x)
    (no : ∀ y, (∀ i, y i ∈ K.home i) → mark K.T y = K.a → False) :
    ∀ y, K.feasible y → 0 < K.excess y := by
  intro y hy
  refine mul_pos h.pos (sub_pos.mpr (lt_of_not_ge fun le ↦ ?_))
  exact no y (fun i ↦ mem_filter.mpr ⟨mem_univ _,s y hy.1 le i⟩) hy.2

end GroupOptimization.DeltaModularIP.Shared.Flow.Tables

end

/-! # Testing the target mark at the uncolored optimum -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Tables

open Finset Matrix
open scoped Classical

open FlowPrivate Terminals ResiduePatterns GroupSFM GroupSFM.Machine GroupConstrainedIP
open TrimodularIP.Margin Certificates

variable {G : Type} [AddCommGroup G] {g r : ℕ} {e : Fin g ≃ G}
  {Ω : Type} {src : Ω → Value} {E : Env Ω} {s n : Ω → ℕ} {a : Ω → G}
  {T : ∀ i, Fin (s i) → Menu G} {A : ∀ i, Fin (s i) → Path (n i)}
  {x y : ∀ i, Pick (T i)} {d : ∀ i, Fin (n i) → ℤ}
  {q : ∀ i, Quote (n i) (s i)} {J : Ω → Instance G}

theorem afterTie (marks : MarkPrice) (gap : GapPrice r e)
    (seed : Binary src (fun _ ↦ Seed.seed true)) (arg : Binary src (fun i ↦ (J i).input e))
    (valid : ∀ i, Valid (J i).A (J i).T r)
    (hq : ∀ i, Quoted (J i).A (J i).T (total (J i).A (J i).T (J i).x) (J i).x (J i).q)
    (sep : ∀ i, Separated (J i).A (J i).T (total (J i).A (J i).T (J i).x) (J i).x) :
    Procedure src (fun i ↦ Fixed.good (J i).A (J i).T
      (total (J i).A (J i).T (J i).x) (J i).a) := by
  have sets := Binary.map seed arg fun _ h ↦ homeCode (J := J) h
  obtain ⟨yes,y,out,h⟩ := marks e (target := fun i ↦ (J i).a) (T := fun i ↦ (J i).T)
    (M := fun i ↦ (J i).home) (bitData_iff.mpr seed) (bitData_iff.mpr arg.snd.snd.snd)
    (bitData_iff.mpr arg.fst.snd) (bitData_iff.mpr sets) (fun i ↦ (valid i).nonempty)
  have data := bitData_iff.mp out
  refine Procedure.branch (C := yes) data.fst ?_ ?_
  · refine (data.pull Subtype.val).result fun i ↦ ⟨yes i.1,y i.1,rfl,?_⟩
    obtain ⟨m,a⟩ := (h i.1).1 i.2
    have win := home_opt (hq i.1) m a
    exact ⟨fun _ ↦ win.1 trivial,fun z b u ↦ ⟨i.2,(win.2 z b u).2⟩⟩
  let U := {i // ¬ yes i}
  have ok (i : U) : (J i.1).Ready r := by
    refine ⟨valid i.1,hq i.1,gap_of_no_home (hq i.1) (sep i.1) ?_⟩
    exact fun z hz ha ↦ i.2 ((h i.1).2 z hz ha).1
  obtain ⟨p,z,b,c⟩ := gap (J := fun i : U ↦ J i.1) (bitData_iff.mpr (seed.pull Subtype.val))
    (bitData_iff.mpr (arg.pull Subtype.val)) ok
  exact (bitData_iff.mp b).result fun i ↦ ⟨p i,z i,rfl,c i⟩

end GroupOptimization.DeltaModularIP.Shared.Flow.Tables

end

/-! # Using the scalar solver with a fixed ambient group -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Tables

open Finset Matrix
open scoped Classical

open FlowPrivate Terminals ResiduePatterns GroupSFM GroupSFM.Machine GroupConstrainedIP
open TrimodularIP.Margin Certificates

variable {G : Type} [AddCommGroup G] {g r : ℕ} {e : Fin g ≃ G}
  {Ω : Type} {src : Ω → Value} {E : Env Ω} {s n : Ω → ℕ} {a : Ω → G}
  {T : ∀ i, Fin (s i) → Menu G} {A : ∀ i, Fin (s i) → Path (n i)}
  {x y : ∀ i, Pick (T i)} {d : ∀ i, Fin (n i) → ℤ}
  {q : ∀ i, Quote (n i) (s i)} {J : Ω → Instance G}

def blank {G : Type} [AddCommGroup G] {g : ℕ} (e : Fin g ≃ G) : Labelling.{0} 0 :=
  ⟨g,G,inferInstance,e,0,0⟩

theorem blankCode (e : Fin g ≃ G) (E : Env Ω) :
    SP E (fun _ ↦ (blank e).input) := by
  have table : SP E (fun _ ↦ .fixedTable (blank e).e) :=
    Run.fixedVector fun _ ↦ Run.fixedVector fun _ ↦ Run.const E _
  have labs : SP E (fun _ ↦ .labels (blank e).e (blank e).γ) :=
    Run.fixedVector fun _ ↦ Run.const E _
  exact table.both (labs.both (Run.const E _))

theorem scalar (glue : FlowGlue) (seed : Binary src (fun _ ↦ Seed.seed true))
    (path : Binary src (fun i ↦ paths (A i))) (menu : Binary src (fun i ↦ menus (T i) e))
    (dem : Binary src (fun i ↦ .integerVector (d i))) (ok : ∀ i, Valid (A i) (T i) r) :
    ∃ (yes : Ω → Prop) (x : ∀ i, Pick (T i)) (q : ∀ i, Quote (n i) (s i)),
      Binary src (fun i ↦ .pair (output (T i) (yes i) (x i)) (q i).encode) ∧
      ∀ i, (yes i → Quoted (A i) (T i) (d i) (x i) (q i)) ∧
        (∀ y, total (A i) (T i) y = d i → yes i) := by
  have lab := Binary.map seed seed fun D _ ↦ blankCode e D
  obtain ⟨b,v,z,out,h⟩ := glue r g (L := fun _ ↦ blank e) (A := A) (T := T) (d := d)
    (bitData_iff.mpr seed) (bitData_iff.mpr lab) (bitData_iff.mpr path)
    (bitData_iff.mpr menu) (bitData_iff.mpr dem) (fun _ ↦ le_rfl) ok
  exact ⟨b,v,z,bitData_iff.mp out,h⟩

theorem tilted_valid {n s : ℕ} {T : Fin s → Menu G} {A : Fin s → Path n} (x : Pick T)
    (v : Valid A T r) : Valid A (tilted T x) r := by
  refine ⟨v.nonempty,fun j ↦ tiltExchange _ _ _ (v.exchange j) ?_,
    v.separate,v.missing,v.packed⟩
  exact add_nonneg (spread_nn _ _) (by decide)

def batch {n s : ℕ} {T : Fin s → Menu G} (A : Fin s → Path n)
    (x y : Pick T) (q : Quote n s) (a : G) : Instance G :=
  ⟨n,s,A,tilted T x,y,q,a⟩

theorem live {n s : ℕ} {T : Fin s → Menu G} {A : Fin s → Path n} {x y : Pick T}
    {d : Fin n → ℤ} {q u : Quote n s} (a : G) (hx : Quoted A T d x u)
    (hy : Quoted A (tilted T x) d y q) :
    let K := batch (T := T) A x y q a
    Quoted K.A K.T (total K.A K.T K.x) K.x K.q ∧
      Separated K.A K.T (total K.A K.T K.x) K.x := by
  change Quoted A (tilted T x) (total A (tilted T x) y) y q ∧
    Separated A (tilted T x) (total A (tilted T x) y) y
  rw [hy.feasible]
  exact ⟨hy,(tiltSeparates A T d x y u q hx hy).1⟩

end GroupOptimization.DeltaModularIP.Shared.Flow.Tables

end

/-! # Two uncolored solves and the positive-gap reduction -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Tables

open Finset Matrix
open scoped Classical

open FlowPrivate Terminals ResiduePatterns GroupSFM GroupSFM.Machine GroupConstrainedIP
open TrimodularIP.Margin Certificates

variable {G : Type} [AddCommGroup G] {g r : ℕ} {e : Fin g ≃ G}
  {Ω : Type} {src : Ω → Value} {E : Env Ω} {s n : Ω → ℕ} {a : Ω → G}
  {T : ∀ i, Fin (s i) → Menu G} {A : ∀ i, Fin (s i) → Path (n i)}
  {x y : ∀ i, Pick (T i)} {d : ∀ i, Fin (n i) → ℤ}
  {q : ∀ i, Quote (n i) (s i)} {J : Ω → Instance G}

theorem bridge (glue : FlowGlue) (marks : MarkPrice) (gap : GapPrice r e)
    (seed : Binary src (fun _ ↦ Seed.seed true))
    (target : Binary src (fun i ↦ .groupIndex e (a i)))
    (path : Binary src (fun i ↦ paths (A i))) (menu : Binary src (fun i ↦ menus (T i) e))
    (dem : Binary src (fun i ↦ .integerVector (d i))) (ok : ∀ i, Valid (A i) (T i) r) :
    Procedure src (fun i ↦ Fixed.good (A i) (T i) (d i) (a i)) := by
  obtain ⟨_,x,u,raw,h⟩ := scalar glue seed path menu dem ok
  have prices := Binary.map seed (menu.pair raw.fst.snd) fun _ z ↦
    tiltCode (T := T) (x := x) z.fst z.snd
  have val (i) := tilted_valid (x i) (ok i)
  obtain ⟨yes,y,q,out,k⟩ := scalar glue seed path prices dem val
  let K i := batch (T := T i) (A i) (x i) (y i) (q i) (a i)
  have arg : Binary src (fun i ↦ (K i).input e) :=
    (path.pair prices).pair (out.fst.snd.pair (out.snd.pair target))
  refine Procedure.branch (C := yes) out.fst.fst ?_ ?_
  · let U := {i // yes i}
    have yq (i : U) := (k i.1).1 i.2
    have xq (i : U) := (h i.1).1 ((h i.1).2 (y i.1) (yq i).feasible)
    have both (i : U) := live (a i.1) (xq i) (yq i)
    have sol := afterTie (J := fun i : U ↦ K i.1) marks gap
      (seed.pull Subtype.val) (arg.pull Subtype.val) (fun i ↦ val i.1)
      (fun i ↦ (both i).1) (fun i ↦ (both i).2)
    apply sol.mono
    intro i v eq
    obtain ⟨yes,z,hv,hz⟩ := eq
    refine ⟨yes,z,hv,(tiltSeparates _ _ _ _ _ _ _ (xq i) (yq i)).2 _ _ _ ?_⟩
    have eqd : total (K i.1).A (K i.1).T (K i.1).x = d i.1 := (yq i).feasible
    rw [eqd] at hz
    exact hz
  refine (out.fst.pull Subtype.val).result fun i ↦ ⟨yes i.1,y i.1,rfl,?_,?_⟩
  · exact fun hy ↦ (i.2 hy).elim
  exact fun z hz _ ↦ (i.2 ((k i.1).2 z hz)).elim

theorem fromGap :
    FlowGlue → MarkPrice →
     ∀ (r : ℕ) {G : Type} [AddCommGroup G] {g : ℕ} (e : Fin g ≃ G),
       GapPrice r e → FixedPrice r e := by
  intro glue marks r G _ g e gap Ω src n s a A T d seed target path menu dem ok
  have sol := bridge (T := T) (A := A) (a := a) glue marks gap
    (bitData_iff.mp seed) (bitData_iff.mp target) (bitData_iff.mp path)
    (bitData_iff.mp menu) (bitData_iff.mp dem) ok
  obtain ⟨_,out,best⟩ := Procedure.iff_binary.mp sol
  choose yes y prop using best
  exact ⟨yes,y,bitData_iff.mpr (out.congr fun i ↦ (prop i).1.symm),fun i ↦ (prop i).2⟩

end GroupOptimization.DeltaModularIP.Shared.Flow.Tables

end

/-! # Concatenating arbitrary directed walks with unit-length jumps -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Orders

open Finset GainGraphs GroupSFM GroupSFM.Machine
open scoped Classical
open NetworkOpt

variable {n : ℕ} {d : Space n}

namespace Trace

def prepend (T : Trace d) (x : Fin n) (a : ℚ) (h : d.dist x (T.x 0) ≤ a) : Trace d where
  x := fun i ↦ Nat.casesOn i x T.x
  t := fun i ↦ Nat.casesOn i 0 (fun j ↦ a + T.t j)
  last := T.last + 1
  start := rfl
  cost := by
    rintro (_|i) (_|j) le
    · rw [d.self,sub_self]
    · change d.dist x (T.x j) ≤ a + T.t j - 0
      linarith [d.tri x (T.x 0) (T.x j),T.cost 0 j (Nat.zero_le _),T.start]
    · omega
    change d.dist (T.x i) (T.x j) ≤ (a + T.t j) - (a + T.t i)
    linarith [T.cost i j (by omega)]

theorem prepend_changes (T : Trace d) (x : Fin n) (a : ℚ) (h : d.dist x (T.x 0) ≤ a)
    (A : Finset (Fin n)) :
    (T.prepend x a h).changes A = T.changes A + (if x ∈ A ↔ T.x 0 ∈ A then 0 else 1) := by
  unfold changes
  change ∑ i ∈ range (T.last+1), _ = _
  rw [sum_range_succ']
  rfl

end Trace

variable {n e : ℕ} {G : Type} [AddCommGroup G] (D : Digraph G n e)
    (w : Fin e → ℚ) (h : 0 ≤ w)

theorem attach (x : Fin n) (l : List (Fin e)) (T : Trace (metric D w h))
    (path : Follows D x l (T.x 0)) :
    ∃ U : Trace (metric D w h), U.x 0 = x ∧ U.t U.last = (l.map w).sum + T.t T.last ∧
      ∀ A, U.changes A =
        (l.filter fun j ↦ decide (crosses D A j)).length + T.changes A := by
  induction l generalizing x with
  | nil => exact ⟨T,path.symm,by simp,by simp⟩
  | cons j l ih =>
    obtain ⟨hx,hp⟩ := path
    obtain ⟨U,eq,time,c⟩ := ih _ hp
    have cost : (metric D w h).dist x (U.x 0) ≤ w j := by
      rw [eq]
      change distance D w x (D.head j) ≤ w j
      simpa only [List.map_singleton,List.sum_singleton] using
        distance_le D w h x (D.head j) (l := [j]) ⟨hx,rfl⟩
    refine ⟨U.prepend x _ cost,rfl,?_,?_⟩
    · change w j + U.t U.last = _
      simp [time,add_assoc]
    intro A
    rw [Trace.prepend_changes,eq,c]
    simp only [← hx,List.filter_cons,crosses]
    split_ifs <;> simp_all
    omega

theorem concatenate (v : Fin n) (W : List (Walk D)) :
    ∃ U : Trace (metric D w h),
      U.t U.last = ((W.flatMap Walk.arcs).map w).sum + W.length ∧
      ∀ A, hits D W A ≤ U.changes A := by
  induction W with
  | nil =>
    let T : Trace (metric D w h) := ⟨fun _ ↦ v,fun _ ↦ 0,0,rfl,
      fun i j _ ↦ by simp [(metric D w h).self]⟩
    exact ⟨T,by simp [T],by simp [hits]⟩
  | cons p W ih =>
    obtain ⟨T,time,ok⟩ := ih
    have link : (metric D w h).dist p.finish (T.x 0) ≤ 1 := distance_cap D w h p.finish (T.x 0)
    let U := T.prepend p.finish 1 link
    obtain ⟨R,_,hc,changes⟩ := attach D w h p.start p.arcs U p.follows
    refine ⟨R,?_,?_⟩
    · have eq : U.t U.last = 1 + T.t T.last := rfl
      rw [hc,eq,time]
      simp
      ring
    intro A
    rw [changes]
    unfold U
    rw [Trace.prepend_changes]
    simp only [hits,List.flatMap_cons,List.filter_append,List.length_append]
    exact Nat.add_le_add_left ((ok A).trans (Nat.le_add_right ..)) _

end GroupOptimization.DeltaModularIP.Shared.Flow.Orders

end

/-! # A polynomial acyclic order graph for arbitrary hidden walk families -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Orders

open Finset GainGraphs GroupSFM GroupSFM.Machine
open scoped Classical
open NetworkOpt TrimodularIP.Margin

variable {n e : ℕ} {G : Type} [AddCommGroup G] (D : Digraph G n e)
    (w : Fin e → ℚ) (h : 0 ≤ w)

theorem make_routed (k : ℕ) : (make D w h k).Routed D w := by
  intro x y mem
  have b : distance D w x y ≤ 1/4 ∧ distance D w y x ≤ 1/4 := (mem_filter.mp mem).2
  obtain ⟨p,ps,pf,pl,pg⟩ := route D w h x y (by linarith [b.1])
  obtain ⟨q,qs,qf,ql,_⟩ := route D w h y x (by linarith [b.2])
  exact ⟨p,q,ps,pf,qs,qf,pl.trans b.1,ql.trans b.2,pg⟩

private theorem translate {k b : ℕ} (W : List (Walk D)) (T : Trace (metric D w h))
    (bound : ∀ X, hits D W X ≤ T.changes X)
    {A B : Finset (Fin n)} (ch : Chain (metric D w h) k (fun X ↦ T.changes X ≤ b) A B) :
    Relation.ReflTransGen (fun X Y ↦ (make D w h k).Edge X Y ∧ hits D W X ≤ b) A B := by
  induction ch with
  | refl => exact .refl
  | @tail U V _ z ih =>
    obtain ⟨a,c,le,sub,nearby⟩ := z
    exact .tail ih ⟨⟨Menu.has_form a,Menu.has_form c,sub,nearby⟩,(bound U).trans le⟩

theorem make_covers (M k b : ℕ)
    (go : ∀ T : Trace (metric D w h), T.t T.last ≤ ↑(M+M) →
      Chain (metric D w h) k (fun X ↦ T.changes X ≤ b) univ ∅) :
    (make D w h k).Covers D w M b := by
  refine ⟨Menu.has_form (d := metric D w h) (k := k) Form.none,
    Menu.has_form (d := metric D w h) (k := k) Form.all,?_⟩
  intro W len cost
  by_cases non : Nonempty (Fin n)
  · obtain ⟨T,eq,le⟩ := concatenate D w h non.some W
    exact translate D w h W T le (go T (by
      rw [eq,Nat.cast_add]
      exact add_le_add cost (by exact_mod_cast len)))
  have empty : (univ : Finset (Fin n)) = ∅ := eq_empty_of_forall_notMem
    fun v _ ↦ non ⟨v⟩
  rw [empty]

theorem flowOrder :
    ∀ M : ℕ, ∃ B : ℕ, ∀ {Ω : Type} {src : Ω → Value} {n e : Ω → ℕ}
      {tail head : ∀ i, Fin (e i) → Fin (n i)} {L : ∀ i, Labelling.{0} (e i)}
      {w : ∀ i, Fin (e i) → ℚ},
      BitData src (fun _ ↦ .pair (.idx 1) (.rat 1)) →
      BitData src (fun i ↦ .idx (n i)) →
      BitData src (fun i ↦ .vec (e i) fun j ↦ .idx (tail i j).val) →
      BitData src (fun i ↦ .vec (e i) fun j ↦ .idx (head i j).val) →
      BitData src (fun i ↦ (L i).input) → BitData src (fun i ↦ .rats (w i)) →
      (∀ i, 0 ≤ w i) →
      ∃ P : ∀ i, Plan (n i) (L i).G,
        BitData src (fun i ↦ (P i).input (L i).e) ∧
        ∀ i, let D := Tolls.network (tail i) (head i) (L i)
             (P i).Covers D (w i) M B ∧ (P i).Routed D (w i) := by
  intro M
  obtain ⟨k,b,go⟩ := Trace.order (M+M)
  refine ⟨b,?_⟩
  intro Ω src n e tail head L w hs hn ht hh hl hw h
  let graph := fun i ↦ Tolls.network (tail i) (head i) (L i)
  refine ⟨fun i ↦ make (graph i) (w i) (h i) k,bitData_iff.mpr ?_,
    fun i ↦ ⟨make_covers _ _ _ M k b go,make_routed _ _ _ k⟩⟩
  have seed : Binary src (fun _ ↦ Seed.seed true) := bitData_iff.mp hs
  have p := (bitData_iff.mp hn).pair ((bitData_iff.mp ht).pair ((bitData_iff.mp hh).pair
    ((bitData_iff.mp hl).pair (bitData_iff.mp hw))))
  exact Binary.map seed p fun _ t ↦ encode (tail := tail) (head := head) (L := L)
    k h t.fst t.snd.fst t.snd.snd.fst t.snd.snd.snd.fst t.snd.snd.snd.snd

open WallAccess

theorem Plan.Routed.potential {D : Digraph G n e} {w : Fin e → ℚ} {P : Plan n G}
    (routes : P.Routed D w)
    (zero : ∀ W : Walk D, W.finish = W.start → (W.arcs.map w).sum < 1 → W.gain = 0)
    (u : Fin n) (j : Fin e) (left : D.tail j ∈ P.close u) (right : D.head j ∈ P.close u)
    (cheap : w j ≤ 1/4) :
    D.gain j = P.tag u (D.head j) - P.tag u (D.tail j) := by
  obtain ⟨p,_,ps,pf,_,_,pl,_,pg⟩ := routes _ _ left
  obtain ⟨r,q,rs,rf,qs,qf,rl,ql,rg⟩ := routes _ _ right
  have hp : Follows D u p.arcs (D.tail j) := ps ▸ pf ▸ p.follows
  have hr : Follows D u r.arcs (D.head j) := rs ▸ rf ▸ r.follows
  have hq : Follows D (D.head j) q.arcs u := qs ▸ qf ▸ q.follows
  have a := zero ⟨u,u,p.arcs ++ j :: q.arcs,
    (follows_append ..).mpr ⟨_,hp,⟨rfl,hq⟩⟩⟩ rfl (by
      simp only [List.map_append,List.sum_append,List.map_cons,List.sum_cons]
      linarith)
  have b := zero ⟨u,u,r.arcs ++ q.arcs,(follows_append ..).mpr ⟨_,hr,hq⟩⟩ rfl (by
    simp only [List.map_append,List.sum_append]
    linarith)
  simp only [Walk.gain,List.map_append,List.sum_append,List.map_cons,List.sum_cons] at a b pg rg
  rw [← rg,← pg]
  exact eq_sub_iff_add_eq.mpr (add_right_cancel
    (show _ + (q.arcs.map D.gain).sum = _ from by rw [b,add_comm (D.gain j),add_assoc,a]))

end GroupOptimization.DeltaModularIP.Shared.Flow.Orders

end

/-! # Computing full signed root systems and orders for all quotient groups -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Tables

open Finset GainGraphs GroupSFM GroupSFM.Machine
open scoped Classical

open Atlas GroupConstrainedIP TrimodularIP.Margin

theorem atlasPrice : AtlasPrice := by
  intro G _ _ g e c K hk
  obtain ⟨F,P,hf,_,charge⟩ := Tolls.flowToll (Fintype.card G) c
  refine ⟨P,K*F,mul_pos hk hf,fun M ↦ ?_⟩
  obtain ⟨B,order⟩ := Orders.flowOrder M
  refine ⟨B,?_⟩
  intro r U hu Ω src J t hs hj ht ok pos
  have seed : Binary src (fun _ ↦ Seed.seed true) := bitData_iff.mp hs
  have data := bitData_iff.mp hj
  let m := fun i ↦ (keep (J i)).card
  let R := fun i ↦ roots (ok i)
  have num : Binary src (fun i ↦ .idx (J i).n) :=
    Binary.map seed data fun _ a ↦ a.snd.snd.fst.fst.snd.len
  have size := Binary.map seed num fun _ a ↦ Stable.WalkLP.statesCount a
  have recs := Binary.map seed data fun _ a ↦ records a ok
  have first := Binary.map seed (num.pair recs) fun _ a ↦
    startCode (m := m) (J := J) (R := R) a.fst a.snd
  have last := Binary.map seed (num.pair recs) fun _ a ↦
    stopCode (m := m) (J := J) (R := R) a.fst a.snd
  have price := Binary.map seed recs fun _ a ↦ billCode (m := m) (J := J) (R := R) U (K*F) a
  refine ⟨m,R,fun i ↦ Atlas.full (ok i),fun H ↦ ?_⟩
  let π := QuotientAddGroup.mk' H
  have surj : Function.Surjective π := QuotientAddGroup.mk'_surjective _
  let _ := Fintype.ofSurjective π surj
  let d := (Fintype.equivFin (G ⧸ H)).symm
  let L := fun i ↦ labels (R i) H d
  have lab := Binary.map seed recs fun _ a ↦ labelCode (m := m) (J := J) (R := R) H d a
  obtain ⟨tag,y,hy,reply⟩ := charge
    (tail := fun i ↦ start (R i)) (head := fun i ↦ stop (R i)) (L := L)
    (w := fun i ↦ bill (R i) U (K*F)) (a := t)
    hs size.finish first.finish last.finish lab.finish price.finish ht
    (fun _ ↦ Fintype.card_le_of_surjective π surj) (fun i ↦ bill_nn (R i) U (K*F) (ok i)) pos
  have z := bitData_iff.mp hy
  have arg := (num.pair (first.pair last)).pair (price.pair (z.snd.pair (bitData_iff.mp ht)))
  have w := Binary.map seed arg fun _ a ↦
    lengthCode (m := m) (J := J) (R := R) (y := y) U (K*F) a.fst.fst a.fst.snd.fst
      a.fst.snd.snd a.snd.fst a.snd.snd.fst a.snd.snd.snd pos
  obtain ⟨p,plan,result⟩ := order
    (tail := fun i ↦ start (R i)) (head := fun i ↦ stop (R i)) (L := L)
    (w := fun i ↦ length4 (R i) (y i) (t i) U (K*F))
    hs size.finish first.finish last.finish lab.finish w.finish
    (fun i ↦ length_nn (R i) (y i) (t i) U (K*F) (ok i) (pos i))
  have out := Binary.map seed (z.snd.pair (bitData_iff.mp plan)) fun _ a ↦
    restoreCode (n := fun i ↦ (J i).n) (y := y) (p := p) H d e a.fst a.snd
  refine ⟨fun i ↦ tag i = true,fun i ↦ restore H (y i) (p i),bitData_iff.mpr ?_,fun i ↦ ⟨?_,?_⟩⟩
  · exact (z.fst.pair out).congr fun _ ↦ by simp
  · intro no
    exact survive (R i) H d (t i) U hu hf ((reply i).2 (by simpa using no))
  intro yes
  exact good (R i) H d (y i) (t i) U (K*F) (p i) (pos i)
    ((reply i).1 yes) (result i).1 (result i).2

end GroupOptimization.DeltaModularIP.Shared.Flow.Tables

end

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open Finset Matrix GroupSFM GroupSFM.Machine GroupConstrainedIP
open FlowPrivate Terminals ResiduePatterns
open scoped Classical

namespace Wire

open Gain PortMap Terrain.Sorted

variable {J : Base} {t f q : ℕ} {S : Shore.Family J.n} {p : Fin J.n → ℕ}
    {D : Boards (Shore.Domain S) p} {F : PortMap.Panel J.n (J.n*3) f}
    {A : Matrix (Fin (J.n*3)) (Fin t) ℤ} {P : Fin J.n → Terminals.Path t}
    {e : Fin J.n ≃ Shore.Cells S} {I : Gain.Box J.n} {c : Fin J.n → ℤ}
    {b : ∀ i, Fin (p i) → ℤ} {d : Fin t → ℤ}
    {T : Fin J.n → Menu J.L.G} {x : ∀ i, Fin (T i).size → Shore.Domain S i → ℤ}

def reads {n : ℕ} (F : PortMap.Panel n (n*3) f) (A : Matrix (Fin (n*3)) (Fin t) ℤ) :
    Duo n := ⟨fun _ ↦ false,fun b ↦ if b then ⟨t,F.back A,.bit false⟩ else ⟨f,F.M,.bit false⟩⟩

def PadRows {n : ℕ} (S : Shore.Family n) {p : Fin n → ℕ}
    (D : Boards (Shore.Domain S) p) (F : PortMap.Panel n (n*3) f) :=
  ∀ i j, ∃ l, F.M l = pad (Shore.label S i) ((D i).T j)

def gather {n : ℕ} {S : Shore.Family n} {p : Fin n → ℕ} {D : Boards (Shore.Domain S) p}
    {F : PortMap.Panel n (n*3) f} (h : PadRows S D F) (u : Fin f → ℤ) (i) (j : Fin (p i)) :=
  u (Machine.pick (h i j))

theorem targets (part : Shore.Partition S)
    (he : ⇑e.symm = Shore.physical S) (hm : panelMatches D (Shore.ports J.n) e F)
    (space : Cap.rowSpace J.T = F.space A)
    (u : Fin f → ℤ) (h : PadRows S D F) (hu : ∀ x, J.T *ᵥ x = J.f → F.M *ᵥ x = u)
    (hd : ∀ x, J.T *ᵥ x = J.f → F.back A *ᵥ x = d) : Targets J D F A (gather h u) d := by
  have loc (x) (eq : J.T *ᵥ x = J.f) (i) :
      (D i).T *ᵥ (x ∘ Shore.label S i) = gather h u i := by
    funext j
    rw [gather,← hu x eq]
    change _ = F.M _ ⬝ᵥ x
    rw [Machine.pick_spec (h i j),pad_dot]
    rfl
  refine ⟨loc,hd,?_⟩
  rintro ⟨y,hy⟩ x priv pub
  have zero : F.M *ᵥ (x-y) = 0 := by
    obtain ⟨ρ,mat⟩ := private_matrix part he hm
    funext l
    obtain ⟨⟨i,j⟩,rfl⟩ := ρ.symm.surjective l
    rw [mulVec_sub]
    change F.M _ ⬝ᵥ x - F.M _ ⬝ᵥ y = 0
    rw [mat,pad_dot,pad_dot]
    exact sub_eq_zero.mpr (congrFun ((priv i).trans (loc y hy i).symm) j)
  have both : F.back A *ᵥ (x-y) = 0 := by rw [mulVec_sub,pub,hd y hy,sub_self]
  exact (sub_eq_zero.mp (by rw [← mulVec_sub]; exact int_combined_kernel_mono space.le zero both)).trans hy

open TrimodularIP.Margin Certificates

variable {Ω : Type} {E : Env Ω} {n m : Ω → ℕ}

theorem padCode {π : ∀ i, Fin (m i) → Fin (n i)} {x : ∀ i, Fin (m i) → ℤ}
    (size : SP E (fun i ↦ .idx (n i)))
    (keys : SP E (fun i ↦ .vec (m i) fun j ↦ .idx (π i j).val))
    (data : SP E (fun i ↦ .integerVector (x i))) :
    SP E (fun i ↦ .integerVector (pad (π i) (x i))) := by
  refine size.vector fun _ h j ↦ ?_
  simp only [pad,Int.cast_sum]
  refine (keys.len.pull h).sumQ fun F l k ↦ ?_
  have a := (keys.pull (l.trans h)).get (i := fun i ↦ i.2) k
  have yes := a.eqFin (j.pull l)
  exact (yes.ite ((data.pull (l.trans h)).entry k) (Run.zeroQ F)).congr
    fun i ↦ by simp [apply_ite Value.rat]

theorem gatherCode {f : Ω → ℕ} {S : ∀ i, Shore.Family (n i)} {p : ∀ i, Fin (n i) → ℕ}
    {D : ∀ i, Boards (Shore.Domain (S i)) (p i)} {F : ∀ i, PortMap.Panel (n i) (n i * 3) (f i)}
    {u : ∀ i, Fin (f i) → ℤ} (h : ∀ i, PadRows (S i) (D i) (F i))
    (mat : SP E (fun i ↦ .integerMatrix (F i).M))
    (masks : SP E (fun i ↦ Shore.masks (S i)))
    (boards : SP E (fun i ↦ Shore.blocks (S i) (D i)))
    (rhs : SP E (fun i ↦ .integerVector (u i))) :
    SP E (fun i ↦ .vec (n i) fun j ↦ .integerVector (gather (h i) (u i) j)) := by
  refine masks.len.vec fun _ l a ↦ ?_
  have info := ((boards.pull l).get (i := fun i ↦ i.2) a).fst.fst
  have keys := ((SiteProof.idxCode masks).pull l).get (i := fun i ↦ i.2) a
  refine info.len.vector fun _ v b ↦ ?_
  let R := Steps (fun i : Steps n ↦ p i.1 i.2)
  have target := padCode (π := fun i : R ↦ Shore.label (S i.1.1) i.1.2)
    (x := fun i ↦ (D i.1.1 i.1.2).T i.2) (masks.len.pull (v.trans l)) (keys.pull v)
    ((info.pull v).get (i := fun i ↦ i.2) b)
  have key := (mat.len.pull (v.trans l)).selectIndex
    (R := fun i k ↦ (F i.1.1).M k = pad (Shore.label (S i.1.1) i.1.2) ((D i.1.1 i.1.2).T i.2))
    (fun i ↦ h i.1.1 i.1.2 i.2) (by
      intro _ r k
      have row := (mat.pull (r.trans (v.trans l))).get (i := fun i ↦ i.2) k
      refine (row.len.all (R := fun i j ↦ (F i.1.1.1).M i.2 j =
        pad (Shore.label (S i.1.1.1) i.1.1.2) ((D i.1.1.1 i.1.1.2).T i.1.2) j) ?_).congr
          fun _ ↦ congrArg Value.bit (decide_eq_decide.mpr funext_iff.symm)
      exact fun _ w j ↦ (((row.pull w).entry j).eqQ ((target.pull (w.trans r)).entry j)).iff
        fun _ ↦ by norm_cast)
  exact (rhs.pull (v.trans l)).entry key

end Wire
end GroupOptimization.DeltaModularIP.Shared.Flow

end

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open Finset Matrix GroupSFM GroupSFM.Machine GroupConstrainedIP
open FlowPrivate Terminals ResiduePatterns
open scoped Classical

namespace Wire

open Gain PortMap Terrain.Sorted

variable {J : Base} {t f q : ℕ} {S : Shore.Family J.n} {p : Fin J.n → ℕ}
    {D : Boards (Shore.Domain S) p} {F : PortMap.Panel J.n (J.n*3) f}
    {A : Matrix (Fin (J.n*3)) (Fin t) ℤ} {P : Fin J.n → Terminals.Path t}
    {e : Fin J.n ≃ Shore.Cells S} {I : Gain.Box J.n} {c : Fin J.n → ℤ}
    {b : ∀ i, Fin (p i) → ℤ} {d : Fin t → ℤ}
    {T : Fin J.n → Menu J.L.G} {x : ∀ i, Fin (T i).size → Shore.Domain S i → ℤ}

open Terrain.Sorted.SiteProof
open private sum_parts from GroupOptimization.DeltaModularIP.Shared.Terrain.PanelSites

theorem sound (part : Shore.Partition S) (valid : ∀ i, (D i).Valid)
    (he : ⇑e.symm = Shore.physical S) (hm : panelMatches D (Shore.ports J.n) e F)
    (ok : ∀ i, Placed (rows A i) (P i)) (pack : Stable.Clause.Packing (Reading.physical A) q)
    (rhs : Targets J D F A b d) (good : Good J D b I c T x) :
    (model J P T x d).Sound I c q := by
  let U := model J P T x d
  have small (i j k) : |(U.T i).q j k| ≤ (2:ℤ)*J.n := by
    have l : (S i).card ≤ J.n := by simpa using card_le_univ (S i)
    have e := bound (P i) ((T i).valid (index (P i) (T i) j)) ((good i).bounded _) k
    exact e.trans (by omega)
  constructor
  · intro ready
    refine ⟨ready,fun i ↦ exchange _ _ (stepExchange (valid i) (good i)),
      fun i ↦ separate _ (ok i),fun i k h j ↦ missing _ h _,packed ok pack⟩
  · intro z hz
    have sel (i) : ∃ j, (menu (P i) (T i)).q j =
        fuse (P i) (FlowPrivate.trace (D i) (z ∘ Shore.label S i)) ∧
        (menu (P i) (T i)).h j = Gain.label (J.L.γ ∘ Shore.label S i) (z ∘ Shore.label S i) ∧
        (menu (P i) (T i)).c j ≤ (c ∘ Shore.label S i) ⬝ᵥ (z ∘ Shore.label S i) := by
      obtain ⟨j,a,h,w⟩ := (good i).best _ (fun k ↦ hz.1 (Shore.label S i k))
        (rhs.localEq z hz.2.1 i)
      obtain ⟨l,g,r,v⟩ := choice (P i) (T i) j
      exact ⟨l,g.trans (congrArg _ a),r.trans h,v.trans w⟩
    choose y ys using sel
    have eq := public_eq (x := x) (d := d) part he hm ok z y (fun i ↦ (ys i).1)
    obtain ⟨k,target⟩ := U.demand small y fun v ↦ (eq v).trans (congrFun (rhs.globalEq z hz.2.1) v)
    refine ⟨k,y,target,?_,?_⟩
    · exact (sum_congr rfl fun i _ ↦ (ys i).2.1).trans
        ((sum_parts part (fun i ↦ z i • J.L.γ i)).trans hz.2.2)
    exact (sum_le_sum (s := univ) fun i _ ↦ (ys i).2.2).trans_eq
      (sum_parts part (fun i ↦ c i * z i))
  intro consistent k y target goal
  let z := U.word y
  have row (i) : (box S I i).Contains (z ∘ Shore.label S i) ∧
      (D i).T *ᵥ (z ∘ Shore.label S i) = b i ∧
      (T i).q (index (P i) (T i) (y i)) = FlowPrivate.trace (D i) (z ∘ Shore.label S i) ∧
      Gain.label (J.L.γ ∘ Shore.label S i) (z ∘ Shore.label S i) = (U.T i).h (y i) ∧
      (c ∘ Shore.label S i) ⬝ᵥ (z ∘ Shore.label S i) = (U.T i).c (y i) := by
    have h : z ∘ Shore.label S i = _ := word_part (P := P) (T := T) (x := x) (d := d) (D := D) (I := I) (c := c) part y i
    rw [h]
    obtain ⟨inside,eq,key,tag,value⟩ := (good i).row (index (P i) (T i) (y i))
    exact ⟨inside,eq,key.symm,tag,value⟩
  refine ⟨⟨?_,rhs.check consistent z (fun i ↦ (row i).2.1) ?_,?_⟩,?_⟩
  · intro j
    obtain ⟨⟨i,k⟩,rfl⟩ := (panelBijective part).2 j
    exact (row i).1 k
  · funext v
    exact (public_eq (x := x) (d := d) part he hm ok z y
      (fun i ↦ congrArg (fuse (P i)) (row i).2.2.1) v).symm.trans (congrFun target v.succ)
  · exact (sum_parts part (fun i ↦ z i • J.L.γ i)).symm.trans
      ((sum_congr rfl fun i _ ↦ (row i).2.2.2.1).trans goal)
  exact (sum_parts part (fun i ↦ c i * z i)).symm.trans
    (sum_congr rfl fun i _ ↦ (row i).2.2.2.2)

end Wire
end GroupOptimization.DeltaModularIP.Shared.Flow

end

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open Finset Matrix GroupSFM GroupSFM.Machine GroupConstrainedIP
open FlowPrivate Terminals ResiduePatterns
open scoped Classical

namespace Wire

open Gain PortMap Terrain.Sorted
open TrimodularIP.Margin Certificates

variable {Ω : Type} {src : Ω → Value} {g q : ℕ} {J : Ω → Base} {t f : Ω → ℕ}
  {S : ∀ i, Shore.Family (J i).n} {p : ∀ i, Fin (J i).n → ℕ}
  {D : ∀ i, Boards (Shore.Domain (S i)) (p i)}
  {P : ∀ i, Fin (J i).n → Terminals.Path (t i)}
  {I : ∀ i, Gain.Box (J i).n} {c : ∀ i, Fin (J i).n → ℤ}
  {b : ∀ i j, Fin (p i j) → ℤ} {d : ∀ i, Fin (t i) → ℤ}
  {T : ∀ i, Fin (J i).n → Menu (J i).L.G}
  {x : ∀ i j, Fin (T i j).size → Shore.Domain (S i) j → ℤ}

open SiteProof
open private restrictCode from GroupOptimization.DeltaModularIP.Shared.Terrain.PanelSites

theorem batch (arg : Binary src (fun i ↦ (J i).input (I i) (c i)))
    (masks : Binary src (fun i ↦ Shore.masks (S i)))
    (blocks : Binary src (fun i ↦ Shore.blocks (S i) (D i)))
    (rhs : Binary src (fun i ↦ .vec (J i).n fun j ↦ .integerVector (b i j)))
    (ok : ∀ i j, (D i j).Valid) (ord : ∀ i, (J i).L.m ≤ g) :
    ∃ (T : ∀ i, Fin (J i).n → Menu (J i).L.G)
      (x : ∀ i j, Fin (T i j).size → Shore.Domain (S i) j → ℤ),
      Binary src (fun i ↦ .vec (J i).n fun j ↦ (T i j).output (J i).L.e (x i j)) ∧
      ∀ i, Good (J i) (D i) (b i) (I i) (c i) (T i) (x i) := by
  let n i := (J i).n
  let R := Steps n
  let key := Binary.arg (fun i : R ↦ src i.1) (fun i ↦ .idx i.2.val)
  have start := key.fst.seq (arg.fst.pull Sigma.fst)
  have lab := key.fst.seq (arg.snd.snd.snd.fst.pull Sigma.fst)
  have data := key.fst.seq ((masks.pair (blocks.pair rhs)).pull Sigma.fst)
  have costs := key.fst.seq (arg.snd.snd.snd.snd.pull Sigma.fst)
  let π (i : R) := Shore.label (S i.1) i.2
  have keys : Binary (fun i : R ↦ .pair (src i.1) (.idx i.2.val)) (fun i : R ↦ .vec (S i.1 i.2).card fun k ↦ .idx (π i k).val) :=
    Binary.map start (data.fst.pair key.snd) fun _ h ↦
      (idxCode (S := fun i : R ↦ S i.1) h.fst).get (i := fun i ↦ i.2) h.snd
  have boards : Binary (fun i : R ↦ .pair (src i.1) (.idx i.2.val)) (fun i : R ↦ PortChart.boardData (D i.1 i.2)) :=
    Binary.map start (data.snd.fst.pair key.snd) fun _ h ↦ h.fst.get (i := fun i ↦ i.2) h.snd
  have target : Binary (fun i : R ↦ .pair (src i.1) (.idx i.2.val)) (fun i : R ↦ .integerVector (b i.1 i.2)) :=
    Binary.map start (data.snd.snd.pair key.snd) fun _ h ↦ h.fst.get (i := fun i ↦ i.2) h.snd
  have fields : Binary (fun i : R ↦ .pair (src i.1) (.idx i.2.val)) (fun i : R ↦ .pair (box (S i.1) (I i.1) i.2).input
      (.integerVector (c i.1 ∘ π i))) := by
    refine Binary.map start (keys.pair costs) fun _ h ↦ ?_
    exact ((restrictCode (idx := π) (z := fun i : R ↦ (I i.1).lower) h.fst h.snd.fst.fst).both
      (restrictCode (idx := π) (z := fun i : R ↦ (I i.1).upper) h.fst h.snd.fst.snd)).both
      (restrictCode (idx := π) (z := fun i : R ↦ c i.1) h.fst h.snd.snd)
  have tags : Binary (fun i : R ↦ .pair (src i.1) (.idx i.2.val)) (fun i : R ↦ .labels (J i.1).L.e ((J i.1).L.γ ∘ π i)) := by
    refine Binary.map start (keys.pair lab) fun _ h ↦ h.fst.len.vec fun _ l j ↦ ?_
    exact (h.snd.snd.fst.pull l).get (i := fun i ↦ π i.1 i.2)
      ((h.fst.pull l).get (i := fun i ↦ i.2) j)
  obtain ⟨U,z,enc,good⟩ := privateTables (D := fun i : R ↦ D i.1 i.2) (g := g)
    (b := fun i ↦ b i.1 i.2) (I := fun i ↦ box (S i.1) (I i.1) i.2)
    (c := fun i ↦ c i.1 ∘ π i) (L := fun i ↦ (J i.1).L)
    (γ := fun i ↦ (J i.1).L.γ ∘ π i) (bitData_iff.mpr start) (bitData_iff.mpr boards)
    (bitData_iff.mpr target) (bitData_iff.mpr fields.fst) (bitData_iff.mpr fields.snd)
    (bitData_iff.mpr lab) (bitData_iff.mpr tags) (fun i ↦ ok i.1 i.2) (fun i ↦ ord i.1)
  have size : Binary src (fun i ↦ .idx (n i)) := Binary.map arg.fst masks fun _ h ↦ h.len
  exact ⟨fun i j ↦ U ⟨i,j⟩,fun i j ↦ z ⟨i,j⟩,Binary.tab size (bitData_iff.mp enc),
    fun i j ↦ good ⟨i,j⟩⟩

end Wire
end GroupOptimization.DeltaModularIP.Shared.Flow

end

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open Finset Matrix GroupSFM GroupSFM.Machine GroupConstrainedIP
open FlowPrivate Terminals ResiduePatterns
open scoped Classical

namespace Wire

open Gain PortMap Terrain.Sorted
open TrimodularIP.Margin Certificates

variable {Ω : Type} {src : Ω → Value} {g q : ℕ} {J : Ω → Base} {t f : Ω → ℕ}
  {S : ∀ i, Shore.Family (J i).n} {p : ∀ i, Fin (J i).n → ℕ}
  {D : ∀ i, Boards (Shore.Domain (S i)) (p i)}
  {P : ∀ i, Fin (J i).n → Terminals.Path (t i)}
  {I : ∀ i, Gain.Box (J i).n} {c : ∀ i, Fin (J i).n → ℤ}
  {b : ∀ i j, Fin (p i j) → ℤ} {d : ∀ i, Fin (t i) → ℤ}
  {T : ∀ i, Fin (J i).n → Menu (J i).L.G}
  {x : ∀ i j, Fin (T i j).size → Shore.Domain (S i) j → ℤ}

private theorem inputCode {E : Env Ω}
    (masks : SP E (fun i ↦ Shore.masks (S i)))
    (paths : SP E (fun i ↦ Tables.paths (P i)))
    (rhs : SP E (fun i ↦ .integerVector (d i)))
    (out : SP E (fun i ↦ .vec (J i).n fun j ↦ (T i j).output (J i).L.e (x i j))) :
    SP E (fun i ↦ (model (J i) (P i) (T i) (x i) (d i)).input) := by
  refine rhs.both ((paths.len.vec ?_).both ((SiteProof.idxCode masks).both (paths.len.vec ?_)))
  · exact fun _ l j ↦ Wire.pathCode (P := fun i : Steps (fun i ↦ (J i).n) ↦ P i.1 i.2)
      ((paths.pull l).get (i := fun i ↦ i.2) j)
  intro _ l j
  let R := Steps fun i ↦ (J i).n
  exact menuCode (P := fun i : R ↦ P i.1 i.2) (T := fun i ↦ T i.1 i.2)
    (e := fun i ↦ (J i.1).L.e) (x := fun i ↦ x i.1 i.2)
    ((paths.pull l).get (i := fun i ↦ i.2) j) ((out.pull l).get (i := fun i ↦ i.2) j)

theorem prepare {y : Ω → Value}
    (arg : Binary src (fun i ↦ (J i).input (I i) (c i)))
    (data : Binary src y)
    (full : ∀ i, LinearIndependent ℚ (overQ (J i).T).row)
    (ord : ∀ i, (J i).L.m ≤ g)
    (supplied : ∀ i, Shore.supplied q (J i).n (Cap.rowSpace (J i).T) (y i)) :
    ∃ (t : Ω → ℕ) (U : ∀ i, Model (J i) (t i)), Binary src (fun i ↦ (U i).input) ∧
      ∀ i, (U i).Sound (I i) (c i) q := by
  unfold Shore.supplied at supplied
  choose S p D e f t F A valid using supplied
  have datum : Binary src (fun i ↦ Shore.data (S i) (D i) (F i) (A i)) := by
    refine data.congr fun i ↦ ?_
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,enc⟩ := valid i
    exact enc
  have space (i) : Cap.rowSpace (J i).T = (F i).space (A i) := by
    obtain ⟨_,_,_,_,_,_,_,_,_,eq,_⟩ := valid i
    exact eq
  have legal (i j) : Legal (rows (A i) j) := by
    obtain ⟨part,good,he,hm,sim,_,_,allowed,_⟩ := valid i
    exact ((layoutOf (S i) (D i) (e i) (F i) (A i) part good he hm sim allowed).2.2.1 j).1
  have size : Binary src (fun i ↦ .idx (J i).n) := Binary.map arg.fst datum.fst fun _ h ↦ h.len
  obtain ⟨P,paths,placed⟩ := SiteProof.pathsBits arg.fst size datum.snd.snd.snd.fst legal
  have bits := datum.snd.snd.snd.snd
  have parts : Binary src (fun i ↦ (reads (F i) (A i)).input) := by
    refine Binary.map arg.fst (size.pair bits) fun E h ↦ ?_
    exact (h.fst.vec fun G _ _ ↦ Run.no G).both
      ((h.snd.fst.both (Run.no E)).both (h.snd.snd.both (Run.no E)))
  obtain ⟨u,code,offset⟩ := Duo.targets (J := J) (I := I) (c := c)
    (A := fun i ↦ reads (F i) (A i)) full space arg parts
  have hp (i) : PadRows (S i) (D i) (F i) := by
    obtain ⟨part,_,he,hm,_⟩ := valid i
    obtain ⟨ρ,h⟩ := private_matrix part he hm
    exact fun j k ↦ ⟨_,h ⟨j,k⟩⟩
  let v (i) : Fin (f i) → ℤ := u i false
  let b i := gather (hp i) (v i)
  let d (i) : Fin (t i) → ℤ := u i true
  have rhs : Binary src (fun i ↦ .vec (J i).n fun j ↦ .integerVector (b i j)) :=
    Binary.map arg.fst (bits.fst.pair (datum.fst.pair (datum.snd.fst.pair (code false))))
      fun _ h ↦ gatherCode (u := v) hp h.fst h.snd.fst h.snd.snd.fst h.snd.snd.snd
  obtain ⟨T,x,enc,good⟩ := batch (J := J) (D := D) (b := b) (I := I) (c := c)
    arg datum.fst datum.snd.fst rhs (fun i ↦ (valid i).2.1) ord
  refine ⟨t,fun i ↦ model (J i) (P i) (T i) (x i) (d i),?_,fun i ↦ ?_⟩
  · refine Binary.map arg.fst (datum.fst.pair (paths.pair ((code true).pair enc))) fun _ h ↦ ?_
    exact inputCode (J := J) (S := S) (P := P) (d := d) (T := T) (x := x)
      h.fst h.snd.fst h.snd.snd.fst h.snd.snd.snd
  obtain ⟨part,ok,he,hm,_,_,pack,_⟩ := valid i
  exact sound part ok he hm (placed i) pack
    (targets part he hm (space i) (v i) (hp i) (fun z h ↦ offset i z h false)
      (fun z h ↦ offset i z h true)) (good i)

end Wire
end GroupOptimization.DeltaModularIP.Shared.Flow

end

/-! # From packed menu optimization to pricing the flow orientation -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open Finset Matrix GroupSFM GroupSFM.Machine GroupConstrainedIP
open FlowPrivate Terminals ResiduePatterns
open scoped Classical

namespace Wire

open Gain
open TrimodularIP.Margin Certificates

namespace Model

variable {Ω : Type} {src : Ω → Value} {g q : ℕ} {J : Ω → Base} {t : Ω → ℕ}
  {I : ∀ i, Gain.Box (J i).n} {c : ∀ i, Fin (J i).n → ℤ}
  {U : ∀ i, Model (J i) (t i)}
  {E : Env Ω} {j : ∀ i, Fin (bids (J i).n)}
  {yes : Ω → Prop} {x : ∀ i, Tables.Pick (U i).T}

theorem allBids (solve : TablePricing)
    (arg : Binary src (fun i ↦ (J i).input (I i) (c i)))
    (data : Binary src (fun i ↦ (U i).input))
    (ord : ∀ i, (J i).L.m ≤ g)
    (sound : ∀ i, (U i).Sound (I i) (c i) q)
    (pos : ∀ i, (U i).ready) :
    Procedure src (fun i ↦ (J i).optimal (I i) (c i)) := by
  let n i := bids (J i).n
  have size : Binary src (fun i ↦ .idx (n i)) :=
    Binary.map arg.fst data fun _ h ↦ Terrain.Sorted.Exc.radius (capCode (J := J) h.snd.fst.len)
  let key := Binary.arg (fun i : Steps n ↦ src i.1) (fun i ↦ .idx i.2.val)
  obtain ⟨yes,x,out,ha⟩ := one (J := fun i : Steps n ↦ J i.1) (U := fun i ↦ U i.1)
    (I := fun i ↦ I i.1) (c := fun i ↦ c i.1) (j := fun i ↦ i.2)
    (q := q) (g := g) solve (key.fst.seq (arg.pull Sigma.fst))
    (key.fst.seq (data.pull Sigma.fst)) key.snd (fun i ↦ ord i.1)
    (fun i ↦ (sound i.1).valid (pos i.1))
  let offers i := fun j : Fin (n i) ↦ (U i).report (yes ⟨i,j⟩) (x ⟨i,j⟩)
  have items : Binary src (fun i ↦ .vec (n i) (offers i)) := Binary.tab size out
  have best := Panel.bestCode (c := c) (v := offers) arg.fst arg.snd.snd.snd.snd.snd items
    (fun i j ↦ candidate _ _)
  exact best.mono fun i _ hb ↦ combine (sound i)
    (yes := fun j ↦ yes ⟨i,j⟩) (x := fun j ↦ x ⟨i,j⟩) (fun j ↦ ha ⟨i,j⟩) hb

theorem price (solve : TablePricing)
    (arg : Binary src (fun i ↦ (J i).input (I i) (c i)))
    (data : Binary src (fun i ↦ (U i).input))
    (ord : ∀ i, (J i).L.m ≤ g)
    (sound : ∀ i, (U i).Sound (I i) (c i) q) :
    Procedure src (fun i ↦ (J i).optimal (I i) (c i)) := by
  have test : Binary src (fun i ↦ .bit (decide (U i).ready)) := by
    refine Binary.map arg.fst data.snd.snd.snd fun _ h ↦ ?_
    refine (h.len.all (R := fun i j ↦ 0 < ((U i).T j).size) ?_).iff fun _ ↦ Iff.rfl
    exact fun F l j ↦ (Run.zero F).lt (((h.pull l).get (i := fun i ↦ i.2) j).fst.len)
  refine Procedure.branch (C := fun i ↦ (U i).ready) test ?_ ?_
  · let R := {i // (U i).ready}
    exact allBids (J := fun i : R ↦ J i.1) (U := fun i ↦ U i.1)
      (I := fun i ↦ I i.1) (c := fun i ↦ c i.1) (g := g) (q := q)
      solve (arg.pull Subtype.val) (data.pull Subtype.val) (fun i ↦ ord i.1)
      (fun i ↦ sound i.1) (fun i ↦ i.2)
  have no : Binary src (fun _ ↦ noResult) :=
    Binary.map arg.fst arg.fst fun E _ ↦ (Run.no E).both (Run.no E)
  refine (no.pull Subtype.val).result fun i ↦ .inl ⟨rfl,?_⟩
  rintro ⟨z,hz⟩
  obtain ⟨_,y,_⟩ := (sound i.1).cover z hz
  exact i.2 (fun j ↦ (y j).val.zero_le.trans_lt (y j).isLt)

end Model
end Wire

open Gain TrimodularIP.Margin

theorem fromTables :
    TablePricing → Terminals.FlowPricing := by
  intro solve q C _ g
  apply Base.compile
  intro Ω J ready I c
  let src := fun i ↦ (J i).input (I i) (c i)
  have arg : Binary src src := Binary.arg _ _
  choose F y info using fun i ↦ (ready i).display
  have datum : Binary src y := (arg.snd.snd.fst.congr (fun i ↦ (info i).2.2.2)).snd
  have supplied (i) : Shore.supplied q (J i).n (Cap.rowSpace (J i).T) (y i) := by
    have eq : Cap.rowSpace (J i).T = (F i).space := (info i).2.1
    rw [eq]
    exact (info i).2.2.1
  obtain ⟨t,U,data,sound⟩ := Wire.prepare (J := J) (I := I) (c := c) (g := g)
    arg datum (fun i ↦ (ready i).full) (fun i ↦ (ready i).order) supplied
  exact Wire.Model.price (J := J) (U := U) (I := I) (c := c) (g := g) solve arg data
    (fun i ↦ (ready i).order) sound

end GroupOptimization.DeltaModularIP.Shared.Flow

end

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Tables.Instance

open Finset Matrix GainGraphs GroupSFM GroupSFM.Machine FlowPrivate Terminals ResiduePatterns
open scoped Classical
open TrimodularIP.Margin GroupConstrainedIP Certificates

namespace Board

variable {G : Type} [AddCommGroup G] {g n r D P M B N : ℕ} {J : Instance G}

open Graphic.Grid

section

variable {m : ℕ} (e : Fin g ≃ G) (A : Atlas J.n G) (w : Fin m → J.Word)
  (d : J.Word)

def count {n : ℕ} (A : Atlas n G) (m g : ℕ) := A.count*A.count*g*g*m

def trial (i : Fin (count A m g)) : J.Trial :=
  ⟨A.state (row (row (row (row i)))), A.state (col (row (row (row i)))),
    e (col (row (row i))), e (col (row i)), w (col i)⟩

def mask := univ.filter fun i : Fin (count A m g) ↦
  A.Edge (trial e A w i).X (trial e A w i).Y ∧ J.separate d (trial e A w i).p

def choose (i : Fin (mask e A w d).card) : J.Trial :=
  trial e A w ((mask e A w d).orderEmbOfFin rfl i)

omit [AddCommGroup G] in
theorem selected (i : Fin (mask e A w d).card) : A.Edge (choose e A w d i).X
    (choose e A w d i).Y ∧ J.separate d (choose e A w d i).p :=
  (mem_filter.mp ((mask e A w d).orderEmbOfFin_mem rfl i)).2

omit [AddCommGroup G] in
theorem covers (rich : ∀ y, (Few.diff J y).card ≤ 2*B → ∃ i, w i = y)
    (t : J.Trial) (edge : A.Edge t.X t.Y) (sep : J.separate d t.p)
    (sm : (Few.diff J t.p).card ≤ 2*B) : ∃ i, choose e A w d i = t := by
  obtain ⟨i,hi⟩ := edge.1
  obtain ⟨j,hj⟩ := edge.2.1
  obtain ⟨k,hk⟩ := rich t.p sm
  let idx : Fin (count A m g) := Graphic.Grid.pack (Graphic.Grid.pack
    (Graphic.Grid.pack (Graphic.Grid.pack i j) (e.symm t.a)) (e.symm t.b)) k
  have hit : trial e A w idx = t := by simp [trial,idx,hi,hj,hk]
  have mem : idx ∈ mask e A w d := mem_filter.mpr ⟨mem_univ _,by rw [hit];exact ⟨edge,sep⟩⟩
  obtain ⟨l,hl⟩ := ((mask e A w d).range_orderEmbOfFin rfl).ge mem
  exact ⟨l,by unfold choose; rw [hl,hit]⟩

end

variable {Ω : Type} {F : Env Ω} {e : Fin g ≃ G} {K : Ω → Instance G}
    {y z : ∀ i, (K i).Word} {A : ∀ i, Atlas (K i).n G} {t b : Ω → ℚ}
    {X Y : ∀ i, Finset (State (Fin (K i).n))}
    {W : ∀ i, (K i).Trial} {τ : Ω → ℚ} {d : ∀ i, (K i).Word}

variable {m : Ω → ℕ} {w : ∀ i, Fin (m i) → (K i).Word}

omit [AddCommGroup G] in
theorem trialCode {a : ∀ i, Fin (count (A i) (m i) g)}
    (data : SP F (fun i ↦ (A i).input e))
    (list : SP F (fun i ↦ .vec (m i) fun j ↦ (K i).keys (w i j)))
    (idx : SP F (fun i ↦ .idx (a i).val)) :
    SP F (fun i ↦ input e (trial e (A i) (w i) (a i))) := by
  have v := data.snd.fst
  have pairs := v.len.mul v.len
  have gs := Run.const F g
  have gap := pairs.mul gs
  have full := gap.mul gs
  have h0 := full.gridRow list.len idx
  have h1 := gap.gridRow gs h0
  have h2 := pairs.gridRow gs h1
  have x := v.get (i := fun i ↦ row (row (row (row (a i))))) (v.len.gridRow v.len h2)
  have y := v.get (i := fun i ↦ col (row (row (row (a i))))) (v.len.unpackVertex v.len h2)
  have p := list.get (i := fun i ↦ col (a i)) (list.len.unpackVertex full idx)
  have marks := (gs.unpackVertex pairs h1).both (gs.unpackVertex gap h0)
  refine (x.both y).both (p.both (Q := fun _ _ ↦ True) ?_)
  exact marks.congr fun i ↦ by simp [Value.groupIndex,trial,Graphic.Grid.col]

omit [AddCommGroup G] in
theorem separateCode (data : SP F (fun i ↦ (K i).input e))
    (a : SP F (fun i ↦ (K i).keys (d i))) (b : SP F (fun i ↦ (K i).keys (y i))) :
    SP F (fun i ↦ .bit (decide ((K i).separate (d i) (y i)))) := by
  refine (a.len.all (R := fun i j ↦ d i j ≠ (K i).x j → y i j = (K i).x j) ?_).iff
    fun _ ↦ Iff.rfl
  intro _ l j
  have x := (data.snd.fst.pull l).get (i := fun i ↦ i.2) j
  have u := (a.pull l).get (i := fun i ↦ i.2) j
  have v := (b.pull l).get (i := fun i ↦ i.2) j
  exact (u.eqFin x).neg.imp (v.eqFin x)

omit [AddCommGroup G] in
theorem maskCode (data : SP F (fun i ↦ (K i).input e))
    (atlas : SP F (fun i ↦ (A i).input e)) (keys : SP F (fun i ↦ (K i).keys (d i)))
    (list : SP F (fun i ↦ .vec (m i) fun j ↦ (K i).keys (w i j))) :
    SP F (fun i ↦ .mask (mask e (A i) (w i) (d i))) := by
  have v := atlas.snd.fst.len
  have gs := Run.const F g
  have size : SP F (fun i ↦ .idx (count (A i) (m i) g)) :=
    (((v.mul v).mul gs).mul gs).mul list.len
  refine size.mask fun _ l j ↦ ?_
  let P := Steps fun i ↦ count (A i) (m i) g
  have h := trialCode (K := fun i : P ↦ K i.1) (w := fun i ↦ w i.1) (a := fun i ↦ i.2)
    (atlas.pull l) (list.pull l) j
  have edge := edgeCode (K := fun i : P ↦ K i.1) (atlas.pull l) h.fst.fst h.fst.snd
    (fun _ ↦ ⟨_,rfl⟩) (fun _ ↦ ⟨_,rfl⟩)
  have sep := separateCode (data.pull l) (keys.pull l) h.snd.fst
  exact (edge.conj sep).iff fun _ ↦ by simp [mask]

omit [AddCommGroup G] in
theorem chooseCode {a : ∀ i, Fin (mask e (A i) (w i) (d i)).card}
    (atlas : SP F (fun i ↦ (A i).input e))
    (list : SP F (fun i ↦ .vec (m i) fun j ↦ (K i).keys (w i j)))
    (msk : SP F (fun i ↦ .mask (mask e (A i) (w i) (d i))))
    (idx : SP F (fun i ↦ .idx (a i).val)) :
    SP F (fun i ↦ input e (choose e (A i) (w i) (d i) (a i))) := by
  have ar := msk.orderedIndices (r := fun i ↦ (mask e (A i) (w i) (d i)).card) (fun _ ↦ rfl)
  exact trialCode (K := K) (w := w)
    (a := fun i ↦ (mask e (A i) (w i) (d i)).orderEmbOfFin rfl (a i))
    atlas list (ar.get (i := a) idx)

end Board

end GroupOptimization.DeltaModularIP.Shared.Flow.Tables.Instance

end

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Tables.Instance

open Finset Matrix GainGraphs GroupSFM GroupSFM.Machine FlowPrivate Terminals ResiduePatterns
open scoped Classical
open TrimodularIP.Margin GroupConstrainedIP Certificates

namespace Board

variable {G : Type} [AddCommGroup G] {g n r D P M B N : ℕ} {J : Instance G}

variable {Ω : Type} {F : Env Ω} {e : Fin g ≃ G} {K : Ω → Instance G}
    {y z : ∀ i, (K i).Word} {A : ∀ i, Atlas (K i).n G} {t b : Ω → ℚ}
    {X Y : ∀ i, Finset (State (Fin (K i).n))}
    {W : ∀ i, (K i).Trial} {τ : Ω → ℚ} {d : ∀ i, (K i).Word}

omit [AddCommGroup G] in
theorem frontCode (data : SP F (fun i ↦ (K i).input e))
    (x : SP F (fun i ↦ (Atlas.number (K i).n).bits (X i)))
    (w : SP F (fun i ↦ (K i).keys (y i))) :
    SP F (fun i ↦ (K i).keys ((K i).front (X i) (y i))) := by
  have p := pastCode data x
  refine w.len.vec fun E l j ↦ ?_
  let P := Steps fun i ↦ (K i).s
  have k := (w.pull l).get (i := fun i ↦ i.2) j
  have old := (data.snd.fst.pull l).get (i := fun i ↦ i.2) j
  have vec := Limit.contribCode (K := fun i : P ↦ K i.1) (j := fun i ↦ i.2)
    (x := fun i ↦ y i.1 i.2) (data.pull l) j k
  have left := vec.len.any (R := fun (i : P) v ↦
      v ∈ past (X i.1) ∧ (K i.1).contrib i.2 (y i.1 i.2) v ≠ 0)
    fun D h v ↦ (((p.pull (h.trans l)).mem (i := fun i ↦ i.2) v).conj
      (((vec.pull h).entry v).eqQ (Run.zeroQ D)).neg).iff fun _ ↦ by simp
  have right := vec.len.any (R := fun (i : P) v ↦
      v ∉ past (X i.1) ∧ (K i.1).contrib i.2 (y i.1 i.2) v ≠ 0)
    fun D h v ↦ (((p.pull (h.trans l)).mem (i := fun i ↦ i.2) v).neg.conj
      (((vec.pull h).entry v).eqQ (Run.zeroQ D)).neg).iff fun _ ↦ by simp
  have test : SP E (fun i : P ↦ .bit (decide ((K i.1).straddles (X i.1) i.2 (y i.1 i.2)))) :=
    (left.conj right).iff fun _ ↦ Iff.rfl
  exact (test.ite k old).congr fun _ ↦ by unfold front; split <;> rfl

omit [AddCommGroup G] in
theorem costCode (data : SP F (fun i ↦ (K i).input e))
    (w : SP F (fun i ↦ (K i).keys (y i))) :
    SP F (fun i ↦ .rat (cost (K i).T (y i))) := by
  simp only [cost,Int.cast_sum]
  refine w.len.sumQ fun _ l j ↦ ?_
  have row := (data.fst.snd.pull l).get (i := fun i ↦ i.2) j
  have k := (w.pull l).get (i := fun i ↦ i.2) j
  exact (row.get (i := fun i ↦ y i.1 i.2) k).snd.snd

omit [AddCommGroup G] in
theorem overlayCode (data : SP F (fun i ↦ (K i).input e))
    (p : SP F (fun i ↦ (K i).keys (y i))) (w : SP F (fun i ↦ (K i).keys (z i))) :
    SP F (fun i ↦ (K i).keys ((K i).overlay (y i) (z i))) := by
  refine w.len.vec fun _ l j ↦ ?_
  have k := (w.pull l).get (i := fun i ↦ i.2) j
  have v := (p.pull l).get (i := fun i ↦ i.2) j
  have old := (data.snd.fst.pull l).get (i := fun i ↦ i.2) j
  exact ((v.eqFin old).ite k v).congr fun _ ↦ by unfold overlay; split <;> rfl

omit [AddCommGroup G] in
theorem offerCode {yes : Ω → Prop} (data : SP F (fun i ↦ (K i).input e))
    (arg : SP F (fun i ↦ input e (W i)))
    (out : SP F (fun i ↦ output (K i).T (yes i) (z i))) :
    SP F (fun i ↦ (Offer.mk (yes i) (W i) (z i)).data e) := by
  have left := frontCode data arg.fst.fst arg.snd.fst
  have right := frontCode data arg.fst.snd arg.snd.fst
  have x := arg.fst.fst.both (left.both arg.snd.snd.fst)
  have y := arg.fst.snd.both (right.both arg.snd.snd.snd)
  have lab := overlayCode (z := z) data (tokenCode data arg) out.snd
  have a := costCode data lab
  have b := costCode (y := fun i ↦ (K i).x) data data.snd.fst
  exact (out.fst.both (x.both (y.both ((a.subQ b).both lab)))).congr fun _ ↦ by
    simp only [Offer.data,Offer.fee,Trial.label,Int.cast_sub]; rfl

omit [AddCommGroup G] in
theorem simpleBits {n : Ω → ℕ} (all : Bool) (count : SP F (fun i ↦ .idx (n i))) :
    SP F (fun i ↦ (Atlas.number (n i)).bits (if all then univ else ∅)) := by
  have num : SP F (fun i ↦ .idx (Atlas.number (n i)).n) := count.mul (Run.const F 2)
  refine num.vec fun E _ _ ↦ ?_
  cases all
  · exact (Run.no E).congr fun _ ↦ by simp
  exact (Run.yes E).congr fun _ ↦ by simp

theorem startCode (data : SP F (fun i ↦ (K i).input e)) :
    SP F (fun i ↦ (K i).nodeData e (K i).startNode) :=
  (simpleBits true data.snd.snd.fst.fst.snd.len).both
    (data.snd.fst.both (Run.const F (e.symm 0).val))

theorem stopCode (hs : ∀ i, F.oracle i = silent) (data : SP F (fun i ↦ (K i).input e))
    (key : SP F (fun i ↦ (K i).keys (d i))) :
    ISP F (fun i ↦ (K i).nodeData e ((K i).stopNode (d i))) := by
  have lab : SP F (fun i ↦ .labels e (fun j ↦ ((K i).T j).h (d i j))) := by
    refine key.len.vec fun _ l j ↦ ?_
    have row := (data.fst.snd.pull l).get (i := fun i ↦ i.2) j
    have a := (key.pull l).get (i := fun i ↦ i.2) j
    exact (row.get (i := fun i ↦ d i.1 i.2) a).snd.fst
  have one : SP F (fun i ↦ .integerVector (fun _ : Fin (K i).s ↦ (1 : ℤ))) :=
    key.len.vector fun E _ _ ↦ (Run.oneQ E).congr fun _ ↦ by simp
  have m : ISP F (fun i ↦ .groupIndex e (mark (K i).T (d i))) :=
    (Limit.evalCode hs lab one).congr fun _ ↦ by simp [mark]
  have bits := simpleBits false data.snd.snd.fst.fst.snd.len
  refine m.share hs fun E l x ↦ ?_
  have z := groupMap₂ e (· - ·) (data.snd.snd.snd.pull l) x
  have eq (i) : (K i).a - mark (K i).T (K i).x - (K i).net (d i) =
      (K i).a - mark (K i).T (d i) := by rw [net_eq];abel
  unfold net at eq
  exact (((bits.pull l).both ((data.snd.fst.pull l).both z)).integer (l.silent hs)).congr
    fun i ↦ by simp only [nodeData,stopNode,eq]; rfl

end Board

end GroupOptimization.DeltaModularIP.Shared.Flow.Tables.Instance

end

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Tables.Instance

open Finset Matrix GainGraphs GroupSFM GroupSFM.Machine FlowPrivate Terminals ResiduePatterns
open scoped Classical
open TrimodularIP.Margin GroupConstrainedIP Certificates

namespace Board

variable {G : Type} [AddCommGroup G] {g n r D P M B N : ℕ} {J : Instance G}

theorem correctedLive {E : Type} {R : J.Roots E} {A : Atlas J.n G}
    {H : AddSubgroup G} {τ b : ℚ} {π : Fin J.n → G} {σ : G}
    {U : Fin J.s → Finset (Fin 3)} (t : J.Trial) (d : J.Word)
    (p : A.PieceData R H b t.X t.Y π σ U) (h : b ≤ τ) :
    J.corrected (t.live d H τ) U π σ (b/32) H := by
  intro i hi
  exact p.corrected τ h i (mem_sdiff.mpr ⟨mem_univ _,(mem_filter.mp hi).2.1⟩)

end Board

open Board in
theorem boardPrice : BoardPrice := by
  intro piece sparse restrict r G _ g e D
  obtain ⟨N,hN,go⟩ := restrict r e D
  refine ⟨N,hN,?_⟩
  intro H proper sub P M B Ω src J E R A τ b d hs hj ha ht hb hd ready full pos le good
  obtain ⟨m,w,hw,rich⟩ := sparse (2*B) e (J := J) hs hj
  have seed : Binary src (fun _ ↦ Seed.seed true) := bitData_iff.mp hs
  have data := bitData_iff.mp hj
  have atlas := bitData_iff.mp ha
  have keys := bitData_iff.mp hd
  have list := bitData_iff.mp hw
  have mask := Binary.map seed ((data.pair atlas).pair (keys.pair list)) fun _ t ↦
    Board.maskCode (K := J) (A := A) (d := d) (w := w) t.fst.fst t.fst.snd t.snd.fst t.snd.snd
  let n (i) := (Board.mask e (A i) (w i) (d i)).card
  have count : Binary src (fun i ↦ .idx (n i)) := Binary.map seed mask fun _ x ↦ x.card
  let T := Steps n
  let L (i : T) := J i.1
  let W (i : T) := Board.choose e (A i.1) (w i.1) (d i.1) i.2
  let arg := Binary.arg (fun i : T ↦ src i.1) (fun i ↦ .idx i.2.val)
  have ss := arg.fst.seq (seed.pull Sigma.fst)
  have dd := arg.fst.seq (data.pull Sigma.fst)
  have aa := arg.fst.seq (atlas.pull Sigma.fst)
  have kk := arg.fst.seq (keys.pull Sigma.fst)
  have ττ := arg.fst.seq ((bitData_iff.mp ht).pull Sigma.fst)
  have bb := arg.fst.seq ((bitData_iff.mp hb).pull Sigma.fst)
  have ww := arg.fst.seq (list.pull Sigma.fst)
  have mask' := arg.fst.seq (mask.pull Sigma.fst)
  have hW := Binary.map ss ((aa.pair ww).pair (mask'.pair arg.snd)) fun _ x ↦
    Board.chooseCode (K := L) (A := fun i : T ↦ A i.1) (d := fun i ↦ d i.1)
      (w := fun i ↦ w i.1) (a := fun i ↦ i.2)
      x.fst.fst x.fst.snd x.snd.fst x.snd.snd
  have valid (i : T) := Board.selected e (A i.1) (w i.1) (d i.1) i.2
  obtain ⟨π,σ,U,hπ,hσ,hU,p⟩ := piece r e H P M B (J := L)
    (E := fun i : T ↦ E i.1) (R := fun i ↦ R i.1) (A := fun i ↦ A i.1)
    (b := fun i ↦ b i.1) (X := fun i ↦ (W i).X) (Y := fun i ↦ (W i).Y)
    ss.finish dd.finish aa.finish hW.fst.fst.finish hW.fst.snd.finish
    (fun i ↦ ready i.1) (fun i ↦ full i.1) (fun i ↦ pos i.1) (fun i ↦ good i.1)
    (fun i ↦ (valid i).1)
  have live := Binary.map ss ((dd.pair hW).pair (ττ.pair kk)) fun _ x ↦
    Board.liveCode (K := L) (W := W) (d := fun i : T ↦ d i.1) H
      x.fst.fst x.fst.snd x.snd.fst x.snd.snd
  have demand := Binary.map ss ((dd.pair hW).pair kk) fun _ x ↦
    Board.demandCode (K := L) (W := W) (d := fun i : T ↦ d i.1) x.fst.fst x.fst.snd x.snd
  have target := Binary.integer ss (dd.pair hW) fun _ h x ↦
    Board.targetCode (K := L) (W := W) h x.fst x.snd
  have price : Binary _ (fun i : T ↦ .rat (b i.1 / 32)) :=
    Binary.map ss bb fun F h ↦ (h.divQ (Run.const F 32).castQ fun _ ↦ by norm_num).congr
      fun _ ↦ by norm_num
  obtain ⟨yes,y,code,spec⟩ := go H proper sub (J := L)
    (F := fun i ↦ (W i).live (d i.1) H (τ i.1)) (U := U) (π := π) (σ := σ)
    (T := fun i ↦ b i.1 / 32) (d := fun i ↦ (W i).demand (d i.1)) (a := fun i ↦ (W i).target)
    ss.finish dd.finish live.finish hU hπ hσ price.finish demand.finish target.finish
    (fun i ↦ ready i.1) (fun i ↦ div_pos (pos i.1) (by norm_num))
    (fun i ↦ Board.correctedLive (W i) (d i.1) (p i) (le i.1))
  let out (i : T) : (L i).Offer := ⟨yes i,W i,y i⟩
  have result := Binary.map ss ((dd.pair hW).pair (bitData_iff.mp code)) fun _ x ↦
    Board.offerCode (K := L) (W := W) (yes := yes) (z := y) x.fst.fst x.fst.snd x.snd
  refine ⟨n,fun i j ↦ out ⟨i,j⟩,?_,?_,(Binary.tab count result).finish,fun i ↦ ⟨?_,?_⟩⟩
  · exact (Binary.map seed data fun _ x ↦ Board.startCode x).finish
  · exact (Binary.integer seed (data.pair keys) fun _ h x ↦
      Board.stopCode h x.fst x.snd).finish
  · intro j ok
    obtain ⟨f,h,acc⟩ := (spec ⟨i,j⟩).1 ok
    exact ⟨(valid ⟨i,j⟩).1,(valid ⟨i,j⟩).2,⟨f,h⟩,fun k ne ↦ (acc k ne).1⟩
  intro t edge sep sm
  obtain ⟨j,eq⟩ := Board.covers (B := B) e (A i) (w i) (d i) (rich i) t edge sep sm
  subst t
  exact ⟨j,rfl,π ⟨i,j⟩,σ ⟨i,j⟩,U ⟨i,j⟩,p ⟨i,j⟩,fun z h ↦
    (spec ⟨i,j⟩).2 z h.1 h.2⟩

end GroupOptimization.DeltaModularIP.Shared.Flow.Tables.Instance

end

/-! # Solving a positive gap by cut decomposition and ordered quotient lifts -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Tables.Long

open Finset GroupSFM GroupSFM.Machine FlowPrivate Terminals ResiduePatterns
open scoped Classical
open TrimodularIP.Margin GroupConstrainedIP Certificates

variable {G : Type} [AddCommGroup G] {g r : ℕ} {J : Instance G}
    {Ω : Type} {E : Env Ω} {src : Ω → Value} {e : Fin g ≃ G} {K : Ω → Instance G}

theorem large [Fintype G] (repair : CheapRepair) (atlas : AtlasPrice) (order : OrderPrice)
    (smaller : ∀ (H : AddSubgroup G), H ≠ ⊤ → ∀ {k : ℕ} (u : Fin k ≃ H), FixedPrice r u)
    (seed : Binary src (fun _ ↦ Seed.seed true))
    (data : Binary src (fun i ↦ (K i).input e)) (ok : ∀ i, (K i).Ready r) :
    Hits src K (fun i z ↦ (K i).optimal z ∧ 2 * (K i).q.R ≤ (K i).excess z) := by
  let m := fun i ↦ count (K i)
  have times := Binary.map seed data fun _ a ↦ timeCode a
  have len : Binary src (fun i ↦ .idx (m i)) := Binary.map seed times fun _ a ↦ a.len
  let arg := Binary.arg (fun i : Steps m ↦ src i.1) (fun i ↦ .idx i.2.val)
  have ss := arg.fst.seq (seed.pull Sigma.fst)
  have dd := arg.fst.seq (data.pull Sigma.fst)
  have ts := arg.fst.seq (times.pull Sigma.fst)
  have tick := Binary.map ss (ts.pair arg.snd) fun _ h ↦ h.fst.entry (j := fun i ↦ i.2) h.snd
  have call := fixed (K := fun i : Steps m ↦ K i.1) (t := fun i ↦ time (K i.1) i.2)
    repair atlas order smaller ss dd tick (fun i ↦ ok i.1) (fun _ ↦ time_pos _ _)
  refine (collect seed data len (fun i j ↦ target (K i) (time (K i) j)) call).mono ?_
  rintro i z ⟨opt,big⟩
  obtain ⟨j,a,b⟩ := guesses (ok i) opt big
  exact ⟨j,opt,big,a,b⟩

end GroupOptimization.DeltaModularIP.Shared.Flow.Tables.Long

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Tables

open Long

theorem fromOrder :
    open Finset Matrix in
    open scoped Classical in
    open GroupSFM GroupSFM.Machine in
    CutPrice → CheapRepair → AtlasPrice → OrderPrice →
      ∀ (r : ℕ) {G : Type} [AddCommGroup G] [Fintype G] {g : ℕ} (e : Fin g ≃ G),
        (∀ u, u < r → FixedPrice u e) →
        (∀ (H : AddSubgroup G), H ≠ ⊤ → ∀ {k : ℕ} (u : Fin k ≃ H), FixedPrice r u) →
        GapPrice r e := by
  intro cut repair atlas order r G _ _ g e lower smaller Ω src K hs hd ok
  have seed := bitData_iff.mp hs
  have data := bitData_iff.mp hd
  obtain ⟨yes,y,h,spec⟩ := cut r e lower (J := K) hs hd ok
  have short : Hits src K (fun i z ↦ (K i).optimal z ∧ (K i).excess z < 2 * (K i).q.R) :=
    ⟨fun i ↦ ⟨yes i,y i⟩,bitData_iff.mp h,fun i ↦ ⟨(spec i).1,
      fun z p ↦ (spec i).2 z p.1 p.2⟩⟩
  have long := large repair atlas order smaller seed data ok
  refine Long.finish ((short.merge long seed data).mono ?_)
  intro i z opt
  exact (lt_or_ge ((K i).excess z) (2 * (K i).q.R)).imp (And.intro opt) (And.intro opt)

end GroupOptimization.DeltaModularIP.Shared.Flow.Tables

end

/-! # Closing the two recursions for marked table pricing -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open Finset Matrix
open scoped Classical

namespace Tables

theorem orderPrice : OrderPrice :=
  Instance.fromBoard Instance.boardPrice Instance.boardSearch Instance.boardSound
    Instance.boardCovers traceBounds Instance.optimalTrace piece sparse restrictPrice chainPrice

theorem fixedPrice (r : ℕ) {G : Type} [AddCommGroup G] {g : ℕ}
    (e : Fin g ≃ G) : FixedPrice r e := by
  suffices ∀ s : ℕ, ∀ (r : ℕ) {G : Type} [AddCommGroup G] {g : ℕ}
      (e : Fin g ≃ G), r + g = s → FixedPrice r e by
    exact @this (r+g) r G _ g e rfl
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro r G _ g e size
    let : Fintype G := Fintype.ofEquiv _ e
    apply fromGap flowGlue markPrice
    apply fromOrder cutPrice cheapRepair atlasPrice orderPrice
    · intro u hu
      exact @ih (u+g) (by omega) u G _ g e rfl
    intro H proper k u
    have smaller : Fintype.card H < Fintype.card G := by
      refine Fintype.card_lt_of_injective_not_surjective (Subtype.val : H → G)
        Subtype.val_injective ?_
      intro onto
      apply proper
      apply top_unique
      intro a _
      obtain ⟨x,hx⟩ := onto a
      exact hx ▸ x.property
    rw [← Fintype.card_congr u,← Fintype.card_congr e,
      Fintype.card_fin,Fintype.card_fin] at smaller
    exact @ih (r+k) (by omega) r H _ k u rfl

end Tables

theorem tablePricing : TablePricing := Tables.fromFixed Tables.fixedPrice

end GroupOptimization.DeltaModularIP.Shared.Flow

end
