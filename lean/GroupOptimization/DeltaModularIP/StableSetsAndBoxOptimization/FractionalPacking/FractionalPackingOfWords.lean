import GroupOptimization.DeltaModularIP.BinaryReductionAndRegularity.SignedSumTrees
import GroupOptimization.DeltaModularIP.SignedGraphsAndTransversals.LabelsOfWordsAfterBoundedDeletion
import GroupOptimization.DeltaModularIP.StableSetsAndBoxOptimization.FractionalPacking.FractionalPackingOfWords.Rectangle

noncomputable section

namespace GroupOptimization.DeltaModularIP.StableBox

open Matrix Module GroupSFM.Machine ResiduePatterns
open Polyhedra (intVec ratVec)
open Circuits (realMat)
open scoped Classical Pointwise

variable {n m t k g ν : ℕ} {E G : Type}

section Placement

open Finset StableBoxApp

variable {b l : ℕ} (C : CentralBag n b l)

private abbrev fractionalPackingOfWords_aux_index := fractionalPackingOfWords_aux_home C ⊕ fractionalPackingOfWords_aux_arm C

private def fractionalPackingOfWords_aux_size : fractionalPackingOfWords_aux_index C → ℕ
  | .inl _ => 1
  | .inr j => C.S.size j.val

private def fractionalPackingOfWords_aux_column : ∀ i : fractionalPackingOfWords_aux_index C, Fin (fractionalPackingOfWords_aux_size C i) → Fin (C.S.cols C.sink)
  | .inl e, _ => Fin.cast (congrArg C.S.cols e.property) (C.S.real e.val).2
  | .inr j, q => Fin.cast (congrArg C.S.cols j.property) (C.S.copy j.val (!C.side j.val) q)

private theorem fractionalPackingOfWords_aux_cast {u v : Fin b} (eq : u = v) (z : fractionalPackingOfWords_aux_bags C) (i : Fin (C.S.cols u)) :
    z v (Fin.cast (congrArg C.S.cols eq) i) = z u i := by
  subst v
  rfl

private theorem fractionalPackingOfWords_aux_places :
    Function.Bijective (fun u : Σ i, Fin (fractionalPackingOfWords_aux_size C i) ↦ fractionalPackingOfWords_aux_column C u.1 u.2) := by
  let p : Fin n ⊕ (Σ j, Bool × Fin (C.S.size j)) → Σ u, Fin (C.S.cols u) :=
    Sum.elim C.S.real (fun x ↦ ⟨endpoint C.S.tree x.1 x.2.1,C.S.copy x.1 x.2.1 x.2.2⟩)
  have bij : Function.Bijective p := C.S.placement
  let w : (Σ i, Fin (fractionalPackingOfWords_aux_size C i)) → Fin n ⊕ (Σ j, Bool × Fin (C.S.size j)) :=
    fun u ↦ match u with
      | ⟨.inl e,_⟩ => .inl e.val
      | ⟨.inr j,q⟩ => .inr ⟨j.val,!C.side j.val,q⟩
  have cast {u v : Fin b} (e : u = v) (q : Fin (C.S.cols u)) :
      (⟨v, Fin.cast (congrArg C.S.cols e) q⟩ : Σ i, Fin (C.S.cols i)) = ⟨u,q⟩ := by
    subst v; rfl
  have key (u : Σ i, Fin (fractionalPackingOfWords_aux_size C i)) :
      (⟨C.sink,fractionalPackingOfWords_aux_column C u.1 u.2⟩ : Σ i, Fin (C.S.cols i)) = p (w u) := by
    rcases u with ⟨e|j,q⟩
    · exact cast e.property _
    exact cast j.property _
  constructor
  · intro u v e
    have eq := bij.1 ((key u).symm.trans ((congrArg (fun a ↦ (⟨C.sink,a⟩ : Σ i, Fin (C.S.cols i))) e).trans (key v)))
    rcases u with ⟨⟨i,hi⟩|⟨j,hj⟩,q⟩ <;> rcases v with ⟨⟨a,ha⟩|⟨k,hk⟩,r⟩ <;>
      simp [w] at eq
    · subst a
      have eq : q = r := Subsingleton.elim (α := Fin 1) _ _
      rw [eq]
    obtain ⟨rfl,h⟩ := eq
    cases h
    rfl
  intro i
  obtain ⟨u,hu⟩ := bij.2 ⟨C.sink,i⟩
  have find : ∃ v, w v = u := by
    rcases u with e|⟨j,s,q⟩
    · have he : (C.S.real e).1 = C.sink := congrArg Sigma.fst hu
      exact ⟨⟨.inl ⟨e,he⟩,(0 : Fin 1)⟩,rfl⟩
    have he : endpoint C.S.tree j s = C.sink := congrArg Sigma.fst hu
    have eq : s = !C.side j := by
      have ne : s ≠ C.side j := fun e ↦ C.inward j (e ▸ he)
      cases s <;> cases e : C.side j <;> simp [e] at ne ⊢
    subst s
    exact ⟨⟨.inr ⟨j,he⟩,q⟩,rfl⟩
  obtain ⟨v,rfl⟩ := find
  exact ⟨v,eq_of_heq (Sigma.mk.inj ((key v).trans hu)).2⟩

variable [AddCommGroup G] {T : Matrix (Fin m) (Fin n) ℤ} {γ : Fin n → G}
  {m₀ n₀ : ℕ}

private def fractionalPackingOfWords_aux_realMenu (a : G) (t : Fin 1 → ℤ) : Set G :=
  {c | (t 0 = 0 ∨ t 0 = 1) ∧ c = t 0 • a}

private def fractionalPackingOfWords_aux_centerBoard (hs : C.S.Valid T) (γ : Fin n → G) (N : ℕ) :
    fractionalPackingOfWords_aux_board (fractionalPackingOfWords_aux_index C) (C.S.cols C.sink) G where
  d := fractionalPackingOfWords_aux_size C
  arity
    | .inl _ => .inr (.inl rfl)
    | .inr j => C.S.arity j.val
  col := fractionalPackingOfWords_aux_column C
  place := fractionalPackingOfWords_aux_places C
  sign
    | .inl _ => fun _ ↦ 1
    | .inr j => fun i ↦ if !C.side j.val then C.S.sign j.val i else 1
  uniform := by
    rintro (e|j)
    · exact ⟨1,Or.inl rfl,fun _ ↦ rfl⟩
    obtain ⟨a,ha,eq⟩ := hs.2.2.2.2.1 j.val
    refine ⟨if !C.side j.val then a else 1,by split <;> simp [ha],fun i ↦ ?_⟩
    change Fin (C.S.size j.val) at i
    simp [eq]
  menu
    | .inl e => fractionalPackingOfWords_aux_realMenu (γ e.val)
    | .inr j => C.menu γ j.val
  high
    | .inl _ => fun _ ↦ False
    | .inr j => C.High N j.val

private theorem fractionalPackingOfWords_aux_realRead (hs : C.S.Valid T) (γ : Fin n → G) (N : ℕ)
    (z : fractionalPackingOfWords_aux_bags C) (e : fractionalPackingOfWords_aux_home C) :
    fractionalPackingOfWords_aux_read (fractionalPackingOfWords_aux_centerBoard C hs γ N) (.inl e) (z C.sink) =
      (fun _ : Fin 1 ↦ z (C.S.real e.val).1 (C.S.real e.val).2) := by
  funext i
  change Fin 1 at i
  change (1 : ℤ) * (if (1 : ℕ) = 1 then z C.sink (fractionalPackingOfWords_aux_column C (.inl e) i) else
      z C.sink (fractionalPackingOfWords_aux_column C (.inl e) (SignedGraph.next (SignedGraph.next i))) -
      z C.sink (fractionalPackingOfWords_aux_column C (.inl e) i)) = _
  rw [ite_eq_left rfl,one_mul]
  exact fractionalPackingOfWords_aux_cast C e.property z _

private theorem fractionalPackingOfWords_aux_armRead (hs : C.S.Valid T) (γ : Fin n → G) (N : ℕ)
    (z : fractionalPackingOfWords_aux_bags C) (j : fractionalPackingOfWords_aux_arm C) :
    fractionalPackingOfWords_aux_read (fractionalPackingOfWords_aux_centerBoard C hs γ N) (.inr j) (z C.sink) =
      fractionalPackingOfWords_aux_ends C z j.val (!C.side j.val) := by
  funext i
  change Fin (C.S.size j.val) at i
  change (if !C.side j.val then C.S.sign j.val i else 1) *
    (if C.S.size j.val = 1 then z C.sink (fractionalPackingOfWords_aux_column C (.inr j) i) else
      z C.sink (fractionalPackingOfWords_aux_column C (.inr j) (SignedGraph.next (SignedGraph.next i))) -
      z C.sink (fractionalPackingOfWords_aux_column C (.inr j) i)) = _
  have cast (q : Fin (C.S.size j.val)) : z C.sink (fractionalPackingOfWords_aux_column C (.inr j) q) =
      C.S.trace z j.val (!C.side j.val) q := fractionalPackingOfWords_aux_cast C j.property z _
  simp only [cast,fractionalPackingOfWords_aux_ends,SignedSumTree.edgeTrace]
  congr 3
  exact cast _

private theorem fractionalPackingOfWords_aux_singleRoot {t : Fin 1 → ℤ} (h : t 0 = 0 ∨ t 0 = 1) :
    t = 0 ∨ IsRoot t := by
  rcases h with h|h
  · exact Or.inl (funext fun i ↦ by rw [Subsingleton.elim i 0]; exact h)
  exact Or.inr (Or.inl ⟨rfl,0,1,funext fun i ↦ by rw [Subsingleton.elim i 0]; simp [h,signedUnit]⟩)

variable [Fintype G] {C}

private theorem fractionalPackingOfWords_aux_menuZero (h : C.Valid T γ m₀ n₀) (j : Fin l) : C.menu γ j 0 = {0} := by
  ext a
  constructor
  · rintro ⟨_,x,cx,e,rfl⟩
    obtain ⟨f,hf⟩ := h.linear j
    have hz : C.trace j x ∈ C.highLattice n₀ j := e.symm ▸ (C.highLattice n₀ j).zero_mem
    have eq : (⟨C.trace j x,hz⟩ : C.highLattice n₀ j) = 0 := Subtype.ext e
    rw [Set.mem_singleton_iff,hf _ cx hz,eq,map_zero]
  rintro rfl
  obtain ⟨_,M,_,ker⟩ := tuSystemsOnSubtrees T h.tu C.S h.tree _ (Or.inr ⟨j,C.side j,rfl⟩)
  exact ⟨Or.inl rfl,0,⟨(ker _).mp (mulVec_zero _),fun _ ↦ Or.inl rfl⟩,
    map_zero (fractionalPackingOfWords_aux_trace C.S j (C.side j)),map_zero (fractionalPackingOfWords_aux_label C.S j (C.side j) γ)⟩

private theorem fractionalPackingOfWords_aux_menuHigh (h : C.Valid T γ m₀ n₀) (j : Fin l) (t : C.Trace j)
    (high : C.High n₀ j t) : (C.menu γ j t).Subsingleton := by
  rintro _ ⟨_,x,cx,ex,rfl⟩ _ ⟨_,y,cy,ey,rfl⟩
  obtain ⟨f,hf⟩ := h.linear j
  have ht : t ∈ C.highLattice n₀ j := AddSubgroup.subset_closure high
  rw [hf x cx (ex.symm ▸ ht),hf y cy (ey.symm ▸ ht)]
  exact congrArg f (Subtype.ext (ex.trans ey.symm))

private theorem fractionalPackingOfWords_aux_realBundle (h : C.Valid T γ m₀ n₀) (e : fractionalPackingOfWords_aux_home C) (N : ℕ)
    {t : Fin 1 → ℤ} {c : G}
    (r : fractionalPackingOfWords_aux_bundle (fractionalPackingOfWords_aux_centerBoard C h.tree γ n₀) N (.inl e) t c) :
    c ∈ fractionalPackingOfWords_aux_realMenu (γ e.val) t := by
  obtain ⟨u,d,mem,k,_,v,a,hv,_,eq,eq'⟩ := r
  have : k = 0 := Nat.eq_zero_of_not_pos fun p ↦ hv ⟨0,p⟩
  subst k
  simp only [Finset.univ_eq_empty, sum_empty,add_zero] at eq eq'
  rw [eq,eq']
  exact mem

private theorem fractionalPackingOfWords_aux_armBundle (h : C.Valid T γ m₀ n₀) (j : fractionalPackingOfWords_aux_arm C)
    {t : C.Trace j.val} {c : G}
    (r : fractionalPackingOfWords_aux_bundle (fractionalPackingOfWords_aux_centerBoard C h.tree γ n₀) (requestBound (Fintype.card G) m₀)
      (.inr j) t c) :
    ∃ x, C.Choice j.val x ∧ C.trace j.val x = t ∧ C.label γ j.val x = c := by
  obtain ⟨u,d,mem,k,le,v,a,hv,ha,eq,eq'⟩ := r
  rw [eq,eq']
  exact coupleHighRequests T γ C h _ j.property u d mem le v a hv ha

private theorem fractionalPackingOfWords_aux_boardLift (h : C.Valid T γ m₀ n₀)
    (z : fractionalPackingOfWords_aux_bags C) (kz : C.S.A C.sink *ᵥ z C.sink = 0) (c : fractionalPackingOfWords_aux_index C → G)
    (req : ∀ i, fractionalPackingOfWords_aux_bundle (fractionalPackingOfWords_aux_centerBoard C h.tree γ n₀) (requestBound (Fintype.card G) m₀)
      i (fractionalPackingOfWords_aux_read (fractionalPackingOfWords_aux_centerBoard C h.tree γ n₀) i (z C.sink)) (c i)) :
    ∑ i, c i ∈ wordLabels T γ := by
  have real (e : fractionalPackingOfWords_aux_home C) := fractionalPackingOfWords_aux_realBundle h e _ (req (.inl e))
  have real' (e : fractionalPackingOfWords_aux_home C) : c (.inl e) ∈ fractionalPackingOfWords_aux_realMenu (γ e.val)
      (fun _ ↦ z (C.S.real e.val).1 (C.S.real e.val).2) := by
    rw [← fractionalPackingOfWords_aux_realRead C h.tree γ n₀]
    exact real e
  choose x cx tx lx using fun (j : fractionalPackingOfWords_aux_arm C) ↦ fractionalPackingOfWords_aux_armBundle h j (req (.inr j))
  obtain ⟨y,cy,ry,ay⟩ := fractionalPackingOfWords_aux_paste C z kz x cx
    (fun j ↦ (tx j).trans (fractionalPackingOfWords_aux_armRead C h.tree γ n₀ z j))
  let R := fractionalPackingOfWords_aux_real C.S y
  have bit : Binary R := by
    intro e
    by_cases he : (C.S.real e).1 = C.sink
    · have eq : R e = _ := ry ⟨e,he⟩
      rw [eq]
      exact (real' ⟨e,he⟩).1
    obtain ⟨j,hj,_⟩ := fractionalPackingOfWords_aux_partition C _ he
    have eq : R e = _ := ay j ⟨e,hj⟩
    rw [eq]
    exact (cx j).2 _
  have eq : IP.evaluate γ R = ∑ i, c i := by
    rw [IP.evaluate,fractionalPackingOfWords_aux_partitionSum C,Fintype.sum_sum_type]
    refine congrArg₂ (· + ·) (sum_congr rfl fun e _ ↦ ?_) (sum_congr rfl fun j _ ↦ ?_)
    · unfold R
      rw [ry]
      exact (real' e).2.symm
    rw [← lx j]
    exact sum_congr rfl fun e _ ↦ congrArg (· • γ e.val) (ay j e)
  rw [← eq]
  by_cases zero : R = 0
  · exact Or.inl (by simp [zero,IP.evaluate])
  exact Or.inr ⟨R,⟨bit,fractionalPackingOfWords_aux_whole h.tree cy,zero⟩,rfl⟩

open private coupleHighRequests_aux_bound from
  GroupOptimization.DeltaModularIP.StableSetsSplittingAndBoxOptimization

private theorem fractionalPackingOfWords_aux_boardRules (h : C.Valid T γ m₀ n₀) :
    fractionalPackingOfWords_aux_rules (fractionalPackingOfWords_aux_centerBoard C h.tree γ n₀) (fun y ↦ C.S.A C.sink *ᵥ y = 0)
      (requestBound (Fintype.card G) m₀) (wordLabels T γ) := by
  constructor
  · rintro (e|j)
    · change fractionalPackingOfWords_aux_realMenu _ 0 = _
      ext; simp [fractionalPackingOfWords_aux_realMenu]
    exact fractionalPackingOfWords_aux_menuZero h _
  · rintro (e|j) t c mem
    · exact fractionalPackingOfWords_aux_singleRoot mem.1
    exact mem.1
  · rintro (e|j) t high
    · exact False.elim high
    exact ⟨high.1,fractionalPackingOfWords_aux_menuHigh h _ _ high⟩
  · rintro (e|j) k t c mem root
    · change Fin k → Fin 1 → ℤ at t
      change ∑ i, c i ∈ fractionalPackingOfWords_aux_realMenu _ (∑ i, t i)
      change (∑ j, t j) = 0 ∨ IsRoot (∑ j, t j) at root
      have hi (i) : c i ∈ fractionalPackingOfWords_aux_realMenu (γ e.val) (t i) := mem i
      have small := abs_le.mp (coupleHighRequests_aux_bound root (0 : Fin 1))
      refine ⟨?_,?_⟩
      · have nn : 0 ≤ (∑ i, t i) (0 : Fin 1) := by
          rw [Finset.sum_apply]
          exact sum_nonneg fun i _ ↦ by rcases (hi i).1 with b|b <;> simp [b]
        omega
      rw [Finset.sum_apply,sum_smul]
      exact sum_congr rfl (fun i _ ↦ (hi i).2)
    exact (coupleArmMenus T γ C h _ j.property).1 k t c mem root
  intro y ky c req
  let z : fractionalPackingOfWords_aux_bags C := Function.update 0 C.sink y
  have eq : z C.sink = y := Function.update_self _ _ _
  apply fractionalPackingOfWords_aux_boardLift h z (eq.symm ▸ ky) c
  rw [eq]
  exact req

private theorem fractionalPackingOfWords_aux_centerProject (h : C.Valid T γ m₀ n₀) {x : fractionalPackingOfWords_aux_full C.S}
    (hx : C.S.Coupled Set.univ x) (bx : Binary (fractionalPackingOfWords_aux_real C.S x)) (tiny : ∀ a, |x a| ≤ 1) :
    let P := fractionalPackingOfWords_aux_centerBoard C h.tree γ n₀
    ∃ (y : Fin (C.S.cols C.sink) → ℤ) (c : fractionalPackingOfWords_aux_index C → G), C.S.A C.sink *ᵥ y = 0 ∧
      (∀ i, c i ∈ P.menu i (fractionalPackingOfWords_aux_read P i y)) ∧ (∑ i, c i) = IP.evaluate γ (fractionalPackingOfWords_aux_real C.S x) ∧
      (∀ e : fractionalPackingOfWords_aux_home C, fractionalPackingOfWords_aux_read P (.inl e) y = (fun _ : Fin 1 ↦ fractionalPackingOfWords_aux_real C.S x e.val)) ∧
      ∀ j : fractionalPackingOfWords_aux_arm C, fractionalPackingOfWords_aux_read P (.inr j) y = fractionalPackingOfWords_aux_at C.S j.val x := by
  intro P
  obtain ⟨z,k,r,a,t⟩ := fractionalPackingOfWords_aux_matched hx
  choose u cu ru tu using fun (j : fractionalPackingOfWords_aux_arm C) ↦ fractionalPackingOfWords_aux_restrict hx j.val (C.side j.val)
  let c : fractionalPackingOfWords_aux_index C → G := Sum.elim (fun e ↦ fractionalPackingOfWords_aux_real C.S x e.val • γ e.val)
    (fun j ↦ C.label γ j.val (u j))
  have home (e : fractionalPackingOfWords_aux_home C) : fractionalPackingOfWords_aux_read P (.inl e) (z C.sink) =
      (fun _ : Fin 1 ↦ fractionalPackingOfWords_aux_real C.S x e.val) := by
    unfold P
    rw [fractionalPackingOfWords_aux_realRead,r ⟨e.val,Set.mem_univ _⟩]
    rfl
  have arm (j : fractionalPackingOfWords_aux_arm C) : fractionalPackingOfWords_aux_read P (.inr j) (z C.sink) = fractionalPackingOfWords_aux_at C.S j.val x := by
    unfold P
    rw [fractionalPackingOfWords_aux_armRead]
    funext i
    have he : fractionalPackingOfWords_aux_at C.S j.val x i = C.S.edgeTrace z j.val false i := by
      simpa [fractionalPackingOfWords_aux_at] using t ⟨j.val,Or.inl (Set.mem_univ _)⟩ i
    rw [he]
    cases e : C.side j.val <;> simp [fractionalPackingOfWords_aux_ends,a j.val (Set.mem_univ _) (Set.mem_univ _)]
  refine ⟨z C.sink,c,k _ (Set.mem_univ _),?_,?_,home,arm⟩
  · rintro (e|j)
    · rw [home]
      exact ⟨bx _,rfl⟩
    rw [arm]
    refine ⟨fractionalPackingOfWords_aux_wholeRoot h.tree hx tiny j.val,u j,⟨cu j,fun e ↦ ?_⟩,tu j,rfl⟩
    have h' : u j (.inl e) = fractionalPackingOfWords_aux_real C.S x e.val := ru j e
    exact (bx e.val).imp (fun h ↦ h'.trans h) (fun h ↦ h'.trans h)
  rw [IP.evaluate,fractionalPackingOfWords_aux_partitionSum C,Fintype.sum_sum_type]
  refine congrArg₂ (· + ·) rfl (sum_congr rfl fun j _ ↦ ?_)
  change (∑ e : C.S.shore j.val (C.side j.val), u j (.inl e) • γ e.val) = _
  apply sum_congr rfl
  intro e _
  exact congrArg (· • γ e.val) (ru j e)

private theorem fractionalPackingOfWords_aux_centerFamily (h : C.Valid T γ m₀ n₀) {A : AddSubgroup G}
    {J : Type} [Fintype J] {x : J → fractionalPackingOfWords_aux_full C.S} {w : J → ℝ}
    (pack : fractionalPackingOfWords_aux_packing C.S x w) (mark : ∀ i, IP.evaluate γ (fractionalPackingOfWords_aux_real C.S (x i)) ∉ A) :
    ∃ y c, fractionalPackingOfWords_aux_family (fractionalPackingOfWords_aux_centerBoard C h.tree γ n₀) (fun v ↦ C.S.A C.sink *ᵥ v = 0)
      A y c w (27 * n₀ + 1) := by
  choose y c ker mem total home arm using fun i ↦
    fractionalPackingOfWords_aux_centerProject h (pack.coupled i) (pack.bit i) (pack.tiny i)
  refine ⟨y,c,ker,mem,fun i ↦ (total i).symm ▸ mark i,pack.nn,?_⟩
  let P := fractionalPackingOfWords_aux_centerBoard C h.tree γ n₀
  rintro (e|j)
  · refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
    refine le_trans ?_ (pack.load e.val)
    rw [sum_filter]
    refine sum_le_sum fun i _ ↦ ?_
    rw [home]
    rcases pack.bit i e.val with h|h
    · rw [h,ite_eq_right (by exact fun bad ↦ bad.1 rfl)]
      simp
    rw [h]
    split <;> simp [pack.nn]
  apply le_trans _ (le_add_of_nonneg_right zero_le_one)
  apply fractionalPackingOfWords_aux_light h.tu h.tree pack n₀ (by have := h.large; omega) j.val
  intro i hi
  have h' := (mem_filter.mp hi).2
  rw [arm] at h'
  exact h'

end Placement

section CenterBound

open Finset StableBoxApp

variable {I : Type} {a : ℕ}

/-- The triples have the shapes specified by the model of the sink. -/
private def fractionalPackingOfWords_aux_triangle (P : fractionalPackingOfWords_aux_board I a G) (D : Set (Fin a)) : Prop :=
  ∃ i, P.d i = 3 ∧ D = Set.range (P.col i)

private theorem fractionalPackingOfWords_aux_shape [AddCommGroup G] [Fintype G] {b l m₀ n₀ : ℕ}
    {C : CentralBag n b l} {T : Matrix (Fin m) (Fin n) ℤ} {γ : Fin n → G}
    (h : C.Valid T γ m₀ n₀) :
    let M := C.S.A C.sink
    (C.S.model C.sink).Valid M (binaryCycles M) (fractionalPackingOfWords_aux_triangle (fractionalPackingOfWords_aux_centerBoard C h.tree γ n₀)) := by
  intro M
  obtain ⟨_,eq,hv⟩ := h.tree.2.2.2.2.2.2 C.sink
  have incl : ∀ D, fractionalPackingOfWords_aux_triangle (fractionalPackingOfWords_aux_centerBoard C h.tree γ n₀) D →
      C.S.VirtualTriangle C.sink D := by
    rintro D ⟨e|j,hd,rfl⟩
    · exact False.elim ((by decide : (1 : ℕ) ≠ 3) hd)
    exact ⟨j.val,!C.side j.val,hd,j.property,rfl⟩
  unfold M
  rw [eq]
  cases shape : C.S.model C.sink <;> rw [shape] at hv
  · exact ⟨hv.1,hv.2.1,fun D hD ↦ hv.2.2 D (incl D hD)⟩
  · exact ⟨hv.1,hv.2.1,hv.2.2.1,fun D hD ↦ hv.2.2.2 D (incl D hD)⟩
  exact ⟨fun D hD ↦ hv.1 D (incl D hD),hv.2⟩

variable [AddCommGroup G] [Fintype G]

private def fractionalPackingOfWords_aux_bagBound (G : Type) [AddCommGroup G] [Fintype G] (A : AddSubgroup G)
    (D : Set G) (m₀ : ℕ) (B : ℝ) : Prop :=
  ∃ L : ℝ, ∀ {I : Type} [Fintype I] {a r : ℕ} (P : fractionalPackingOfWords_aux_board I a G)
    (M : Matrix (Fin r) (Fin a) ℤ) (model : BagModel a),
    TU M → model.Valid M (binaryCycles M) (fractionalPackingOfWords_aux_triangle P) →
    fractionalPackingOfWords_aux_rules P (fun y ↦ M *ᵥ y = 0) (requestBound (Fintype.card G) m₀) D →
    ∀ {J : Type} [Fintype J] (x : J → Fin a → ℤ) (c : J → I → G) (w : J → ℝ),
    fractionalPackingOfWords_aux_family P (fun y ↦ M *ᵥ y = 0) A x c w B → (∑ j, w j) ≤ L

private theorem fractionalPackingOfWords_aux_viaBag {A : AddSubgroup G} {D : Set G} {W : ℝ}
    (orient : fractionalPackingOfWords_aux_orientation D A W) (order : 2 ≤ Fintype.card G)
    {m₀ : ℕ} (del : PackingDeletionBound (Fintype.card G) m₀)
    (bound : ∀ B : ℝ, 0 ≤ B → fractionalPackingOfWords_aux_bagBound G A D m₀ B) :
    fractionalPackingOfWords_aux_core G A D := by
  let k := fractionalPackingOfWords_aux_distance (Fintype.card G) + 4 * (requestBound (Fintype.card G) m₀ + 2) + 1
  let N := 3 * k
  obtain ⟨L,lim⟩ := bound (27 * (N : ℝ) + 1) (by positivity)
  refine ⟨max 0 (max (W + 27 * (N : ℝ)) L),?_⟩
  intro n m T γ tu lab J _ x w hx hw load
  by_cases hn : 1 ≤ n
  case neg =>
    have empty : IsEmpty J := by
      refine ⟨fun j ↦ (hx j).1.1.2.2 (funext fun i ↦ ?_)⟩
      have := i.isLt
      omega
    simp
  refine le_max_of_le_right ?_
  by_cases light : ∑ i, w i ≤ W + 27 * (N : ℝ)
  · exact le_max_of_le_left light
  apply le_max_of_le_right
  obtain ⟨q,d,e,program⟩ := signedSumTrees
  obtain ⟨_,_,_,_,_,_,b,l,S,hs,_⟩ := program T hn tu
  choose y cy ry tiny using fun i ↦ fractionalPackingOfWords_aux_unitLift tu hs (hx i).1
  have pack : fractionalPackingOfWords_aux_packing S y w := by
    refine ⟨cy,fun i ↦ ?_,tiny,hw,fun e ↦ ?_⟩
    · rw [ry]; exact (hx i).1.1.1
    simp_rw [ry]
    exact load e
  have mark (i) : IP.evaluate γ (fractionalPackingOfWords_aux_real S (y i)) ∉ A := by rw [ry]; exact (hx i).2.1
  obtain ⟨C,rfl,h⟩ := fractionalPackingOfWords_aux_central tu hs γ lab orient pack mark order del k
    (by unfold k; omega) (by unfold k; omega) (lt_of_not_ge light)
  obtain ⟨z,c,fam⟩ := fractionalPackingOfWords_aux_centerFamily h pack mark
  have rules := fractionalPackingOfWords_aux_boardRules h
  rw [lab] at rules
  exact lim _ _ _ (hs.2.2.2.2.2.2 C.sink).1 (fractionalPackingOfWords_aux_shape h) rules z c w fam

end CenterBound

section MatrixBag

open Finset StableBoxApp Shared

variable {a r : ℕ} {M : Matrix (Fin r) (Fin a) ℤ}

private theorem fractionalPackingOfWords_aux_rank (tu : TU M)
    {f : Fin a → Fin 5 → ZMod 2} (binary : ∀ x, x ∈ binaryCycles M ↔ ∑ i, x i • f i = 0) :
    (overQ M).rank ≤ 5 := by
  let F : (Fin a → ZMod 2) →ₗ[ZMod 2] (Fin 5 → ZMod 2) :=
    { toFun := fun x ↦ ∑ i, x i • f i
      map_add' := by simp [add_smul,sum_add_distrib]
      map_smul' := by simp [Finset.smul_sum,mul_smul] }
  have ker : binaryCycles M = LinearMap.ker F := Submodule.ext binary
  have bound := Submodule.finrank_le F.range
  rw [finrank_pi,Fintype.card_fin] at bound
  rw [rank_eq_finrank_span_row]
  change finrank ℚ (Cap.rowSpace M) ≤ 5
  rw [← Saturation.finrank_modTwo,(Shared.Binary.tu_lift tu).2,
    Shared.Binary.rowSpace,← rank_eq_finrank_span_row]
  let U := M.map (Int.castRingHom (ZMod 2))
  have h : U.rank + finrank (ZMod 2) (binaryCycles M) = finrank (ZMod 2) (Fin a → ZMod 2) :=
    LinearMap.finrank_range_add_finrank_ker U.mulVecLin
  rw [ker,← LinearMap.finrank_range_add_finrank_ker F] at h
  exact (Nat.add_right_cancel h).le.trans bound

open private coupleHighRequests_aux_bound from
  GroupOptimization.DeltaModularIP.StableSetsSplittingAndBoxOptimization

variable {I J : Type} [Fintype I] [AddCommGroup G] {P : fractionalPackingOfWords_aux_board I a G}
    {N : ℕ} {D : Set G} {A : AddSubgroup G}

private theorem fractionalPackingOfWords_aux_matrixAtom (tu : TU M) (rank : (overQ M).rank ≤ 5)
    (short : ∀ i, P.d i ≠ 3)
    (rules : fractionalPackingOfWords_aux_rules P (fun v ↦ M *ᵥ v = 0) N D)
    {x : Fin a → ℤ} (hx : M *ᵥ x = 0) {c : I → G}
    (mem : ∀ i, c i ∈ P.menu i (fractionalPackingOfWords_aux_read P i x)) (mark : ∑ i, c i ∉ A) :
    ∃ (y : Fin a → ℤ) (d : I → G), M *ᵥ y = 0 ∧
      (∀ i, d i ∈ P.menu i (fractionalPackingOfWords_aux_read P i y)) ∧ (∑ i, d i ∉ A) ∧
      (∀ i, fractionalPackingOfWords_aux_read P i y ≠ 0 → fractionalPackingOfWords_aux_read P i y = fractionalPackingOfWords_aux_read P i x) ∧
      (univ.filter (fun i ↦ fractionalPackingOfWords_aux_read P i y ≠ 0)).card ≤ 6 := by
  obtain ⟨k,y,atom,total,mass,box⟩ := Gain.atomization M tu x hx
  have single (i) (q : Fin (P.d i)) : P.d i = 1 := by
    have := short i
    have := P.arity i
    have := q.isLt
    omega
  have read (i) (q : Fin (P.d i)) (z) : fractionalPackingOfWords_aux_read P i z q = P.sign i q * z (P.col i q) := by
    change P.sign i q * (if P.d i = 1 then _ else _) = _
    rw [ite_eq_left (single i q)]
  have sign (i) (q : Fin (P.d i)) : |P.sign i q| = 1 := by
    obtain ⟨ε,h,eq⟩ := P.uniform i
    rcases h with rfl|rfl <;> simp [eq]
  have small (i) (q : Fin (P.d i)) : |x (P.col i q)| ≤ 1 := by
    have h := coupleHighRequests_aux_bound (rules.root _ _ _ (mem i)) q
    rwa [read,abs_mul,sign,one_mul] at h
  have eq (j i) (nz : fractionalPackingOfWords_aux_read P i (y j) ≠ 0) :
      ∀ q, y j (P.col i q) = x (P.col i q) ∧ y j (P.col i q) ≠ 0 := by
    obtain ⟨q,hq⟩ := Function.ne_iff.mp nz
    change fractionalPackingOfWords_aux_read P i (y j) q ≠ 0 at hq
    rw [read] at hq
    have ne := right_ne_zero_of_mul hq
    intro p
    have := single i q
    have e : p = q := by omega
    subst p
    have := abs_le.mp (small i q)
    have := box j (P.col i q)
    exact ⟨by omega,ne⟩
  have same (j i) (nz : fractionalPackingOfWords_aux_read P i (y j) ≠ 0) : fractionalPackingOfWords_aux_read P i (y j) = fractionalPackingOfWords_aux_read P i x :=
    funext fun q ↦ by rw [read,read,(eq j i nz q).1]
  have hit (i) (nz : fractionalPackingOfWords_aux_read P i x ≠ 0) : ∃! j, fractionalPackingOfWords_aux_read P i (y j) ≠ 0 := by
    obtain ⟨q,hq⟩ := Function.ne_iff.mp nz
    have ne : ∑ j, fractionalPackingOfWords_aux_read P i (y j) q ≠ 0 := by
      simp_rw [read,← mul_sum,total]
      rw [← read]; exact hq
    obtain ⟨j,_,hj⟩ := exists_ne_zero_of_sum_ne_zero ne
    have nj : fractionalPackingOfWords_aux_read P i (y j) ≠ 0 := fun e ↦ hj (congrFun e q)
    refine ⟨j,nj,fun u hu ↦ ?_⟩
    by_contra diff
    let a := P.col i q
    have le : ∑ s ∈ ({u,j} : Finset _), |y s a| ≤ ∑ s, |y s a| :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ ↦ abs_nonneg _)
    rw [sum_pair diff,mass] at le
    have hj' : 0 < |y j a| := abs_pos.mpr (eq j i nj q).2
    have hu' : 0 < |y u a| := abs_pos.mpr (eq u i hu q).2
    have : |x a| ≤ 1 := small i q
    omega
  obtain ⟨j,d,hd,marked⟩ := fractionalPackingOfWords_aux_select rules mem mark y hit same
  refine ⟨y j,d,(atom j).ker,hd,marked,same j,?_⟩
  apply le_trans _ (Packing.MatrixTables.size tu rank (atom j))
  let F := univ.filter fun i ↦ fractionalPackingOfWords_aux_read P i (y j) ≠ 0
  choose q hq using fun i : F ↦ Function.ne_iff.mp (mem_filter.mp i.property).2
  let f (i : F) := P.col i.val (q i)
  rw [← Fintype.card_coe F,← Fintype.card_coe]
  refine Fintype.card_le_of_injective (fun i : F ↦ (⟨f i,mem_filter.mpr ⟨mem_univ _,
    (eq j _ (mem_filter.mp i.property).2 (q i)).2⟩⟩ : ↥(univ.filter fun l ↦ y j l ≠ 0))) ?_
  intro u v e
  have he : (⟨u.val,q u⟩ : Σ i, Fin (P.d i)) = ⟨v.val,q v⟩ := P.place.1 (congrArg Subtype.val e)
  exact Subtype.ext (congrArg Sigma.fst he)

private theorem fractionalPackingOfWords_aux_matrix [Fintype G] [Fintype J] (tu : TU M) (rank : (overQ M).rank ≤ 5)
    (short : ∀ i, P.d i ≠ 3)
    (rules : fractionalPackingOfWords_aux_rules P (fun v ↦ M *ᵥ v = 0) N D) (le : Fintype.card G ≤ N)
    (closed : ∀ H : AddSubgroup G, (H : Set G) ⊆ D → H ≤ A)
    {x : J → Fin a → ℤ} {c : J → I → G} {w : J → ℝ} {B : ℝ} (nn : 0 ≤ B)
    (fam : fractionalPackingOfWords_aux_family P (fun v ↦ M *ᵥ v = 0) A x c w B) :
    ∑ j, w j ≤ ((Fintype.card G * Fintype.card G * 6 : ℕ) : ℝ) * B := by
  choose y d ker mem mark same size using fun j ↦
    fractionalPackingOfWords_aux_matrixAtom tu rank short rules (fam.ker j) (fam.mem j) (fam.mark j)
  let L (j : J) := univ.filter fun i ↦ fractionalPackingOfWords_aux_low P i (fractionalPackingOfWords_aux_read P i (y j))
  have low (j i) : i ∈ L j ↔ fractionalPackingOfWords_aux_low P i (fractionalPackingOfWords_aux_read P i (y j)) := by simp [L]
  have small (j) : (L j).card ≤ 6 :=
    (card_le_card fun i hi ↦ mem_filter.mpr ⟨mem_univ _,((low j i).mp hi).1⟩).trans (size j)
  have nonempty (j) : (L j).Nonempty := by
    by_contra no
    let g := Fintype.card G
    have lt := fractionalPackingOfWords_aux_disjoint closed (univ : Finset (Fin (g*g))) (fun _ ↦ ∑ i, d j i)
      (fun _ _ ↦ mark j) (by
        intro U _ hU
        refine fractionalPackingOfWords_aux_joint rules U (hU.trans le) (fun _ ↦ y j) (fun _ ↦ d j) ?_
          (fun _ _ ↦ mem j) (fun i _ _ _ _ h _ ↦ (no ⟨i,(low j i).mpr h⟩).elim)
        rw [mulVec_sum]
        exact sum_eq_zero fun _ _ ↦ ker j)
    rw [card_univ,Fintype.card_fin] at lt
    exact lt_irrefl _ lt
  let E := univ.filter fun S : Finset J ↦ (S : Set J).PairwiseDisjoint L
  obtain ⟨S,hs,maximal⟩ := E.exists_max_image card ⟨∅,by simp [E]⟩
  have disj := (mem_filter.mp hs).2
  have howmany := fractionalPackingOfWords_aux_disjoint closed S (fun j ↦ ∑ i, d j i)
    (fun j _ ↦ mark j) (by
      intro U sub hU
      refine fractionalPackingOfWords_aux_joint rules U (hU.trans le) y d ?_ (fun j _ ↦ mem j) ?_
      · rw [mulVec_sum]
        exact sum_eq_zero fun j _ ↦ ker j
      intro i j hj k hk a b
      exact Classical.byContradiction fun ne ↦ disjoint_left.mp (disj (sub hj) (sub hk) ne)
        ((low j i).mpr a) ((low k i).mpr b))
  let F := S.biUnion L
  have hit (j) : ∃ i ∈ F, i ∈ L j := by
    by_cases h : j ∈ S
    · obtain ⟨i,hi⟩ := nonempty j
      exact ⟨i,mem_biUnion.mpr ⟨j,h,hi⟩,hi⟩
    by_contra miss
    have sep (k) (hk : k ∈ S) : Disjoint (L j) (L k) :=
      disjoint_left.mpr fun i hi he ↦ miss ⟨i,mem_biUnion.mpr ⟨k,hk,he⟩,hi⟩
    have disj' : (↑(insert j S) : Set J).PairwiseDisjoint L := by
      intro a ha b hb ne
      rcases mem_insert.mp ha with ea|ha' <;> rcases mem_insert.mp hb with eb|hb'
      · exact (ne (ea.trans eb.symm)).elim
      · rw [ea]; exact sep _ hb'
      · rw [eb]; exact (sep _ ha').symm
      exact disj ha' hb' ne
    have mx := maximal _ (mem_filter.mpr ⟨mem_univ _,disj'⟩)
    rw [card_insert_of_notMem h] at mx
    omega
  have count : F.card ≤ Fintype.card G * Fintype.card G * 6 := calc
    _ ≤ ∑ j ∈ S, (L j).card := card_biUnion_le
    _ ≤ ∑ _j ∈ S, 6 := sum_le_sum fun j _ ↦ small j
    _ = S.card * 6 := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ howmany.le
  refine (fractionalPackingOfWords_aux_cover fam.nonneg (fun i j ↦ fractionalPackingOfWords_aux_low P i (fractionalPackingOfWords_aux_read P i (x j)))
    fam.load F ?_).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast count) nn)
  intro j
  obtain ⟨i,hi,mem⟩ := hit j
  have l := (low j i).mp mem
  exact ⟨i,hi,by rw [← same j i l.1]; exact l⟩

end MatrixBag

section GraphicReadings

open Finset StableBoxApp Shared.Packing GraphPorts

variable {a d v : ℕ} {I : Type}

private def fractionalPackingOfWords_aux_delta (ε : ℤ) (x : Fin d → ℤ) (q : Fin d) : ℤ :=
  ε * (if d = 1 then x q else x (SignedGraph.next (SignedGraph.next q)) - x q)

private theorem fractionalPackingOfWords_aux_readEq (P : fractionalPackingOfWords_aux_board I a G) (i : I)
    {ε : ℤ} (h : ∀ q, P.sign i q = ε) (x : Fin a → ℤ) :
    fractionalPackingOfWords_aux_read P i x = fractionalPackingOfWords_aux_delta ε (x ∘ P.col i) := by
  funext q
  exact congrArg (· * (if P.d i = 1 then x (P.col i q) else
    x (P.col i (SignedGraph.next (SignedGraph.next q))) - x (P.col i q))) (h q)

private theorem fractionalPackingOfWords_aux_readBalanced (P : fractionalPackingOfWords_aux_board I a G) (i : I) (x : Fin a → ℤ)
    (h : P.d i = 3) : ∑ q, fractionalPackingOfWords_aux_read P i x q = 0 := by
  obtain ⟨ε,_,eq⟩ := P.uniform i
  rw [fractionalPackingOfWords_aux_readEq P i eq]
  suffices ∀ {d : ℕ}, d = 3 → ∀ z : Fin d → ℤ, ∑ q, fractionalPackingOfWords_aux_delta ε z q = 0 from this h _
  rintro _ rfl z
  rw [Fin.sum_univ_three]
  change ε * (z 2 - z 0) + ε * (z 0 - z 1) + ε * (z 1 - z 2) = 0
  ring

private theorem fractionalPackingOfWords_aux_orderTriangle (U : Polyhedra.Digraph v a)
    (f : Fin 3 → Fin a) (shape : StarRefinement.DirectedTriangle U (Set.range f)) :
    (∀ q, U.head (f q) = U.tail (f (q+1))) ∨
    (∀ q, U.tail (f q) = U.head (f (q+1))) := by
  obtain ⟨_,p,cover⟩ := shape
  have hit (q) : ∃ k, U.tail (f k) = p q ∧ U.head (f k) = p (q+1) := by
    obtain ⟨_,⟨k,rfl⟩,h⟩ := cover q
    exact ⟨k,h⟩
  choose k t h using hit
  have inj : Function.Injective k := by
    intro i j e
    exact p.injective (by rw [← t,← t,e])
  have eq (i) : U.head (f (k i)) = U.tail (f (k (i+1))) := by rw [h,t]
  have e₀ := eq 0
  have e₁ := eq 1
  have e₂ := eq 2
  change U.head (f (k 0)) = U.tail (f (k 1)) at e₀
  change U.head (f (k 1)) = U.tail (f (k 2)) at e₁
  change U.head (f (k 2)) = U.tail (f (k 0)) at e₂
  have ne₀ := inj.ne (by decide : (0 : Fin 3) ≠ 1)
  have ne₁ := inj.ne (by decide : (1 : Fin 3) ≠ 2)
  have ne₂ := inj.ne (by decide : (2 : Fin 3) ≠ 0)
  generalize k 0 = u, k 1 = w, k 2 = z at e₀ e₁ e₂ ne₀ ne₁ ne₂
  fin_cases u <;> fin_cases w <;> fin_cases z <;> simp at ne₀ ne₁ ne₂
  all_goals
    first
    | left; intro i; fin_cases i <;> first | exact e₀ | exact e₁ | exact e₂
    | right; intro i; fin_cases i <;> first | exact e₀.symm | exact e₁.symm | exact e₂.symm

private theorem fractionalPackingOfWords_aux_port (U : Polyhedra.Digraph v a) (f : Fin d → Fin a)
    (arity : d = 0 ∨ d = 1 ∨ d = 3)
    (shape : d = 3 → StarRefinement.DirectedTriangle U (Set.range f))
    {ε : ℤ} (sign : ε = 1 ∨ ε = -1) :
    ∃ (p : Fin 3 → Option (Fin v)) (R : (Fin d → ℤ) →+ Transfer),
      (∀ t, Tiny (R t) ↔ ∀ q, |t q| ≤ 1) ∧
      (∀ z, ∑ q, R (fractionalPackingOfWords_aux_delta ε z) q = 0) ∧
      ∀ z (φ : Option (Fin v) → ℤ), ∑ q, R (fractionalPackingOfWords_aux_delta ε z) q * φ (p q) =
        ∑ q, z q * (φ (some (U.tail (f q))) - φ (some (U.head (f q)))) := by
  rcases arity with rfl|rfl|rfl
  · exact ⟨fun _ ↦ none,0,fun _ ↦ ⟨fun _ q ↦ Fin.elim0 q,fun _ q ↦ by simp⟩,
      fun _ ↦ by simp,fun _ _ ↦ by simp⟩
  · let R : (Fin 1 → ℤ) →+ Transfer :=
      { toFun := fun t ↦ ![ε * t 0,-(ε * t 0),0]
        map_zero' := by ext i; fin_cases i <;> simp
        map_add' := by intros; ext i; fin_cases i <;> simp [mul_add,add_comm] }
    have apply (t) : R t = ![ε * t 0,-(ε * t 0),0] := rfl
    refine ⟨![some (U.tail (f 0)),some (U.head (f 0)),none],R,fun t ↦ ?_,?_,?_⟩
    · constructor
      · intro h i
        have := h 0
        rw [Subsingleton.elim i 0]
        rcases sign with rfl|rfl <;> simpa [apply] using this
      intro h i
      rcases sign with rfl|rfl <;> fin_cases i <;> simp [apply,h]
    · intro z; simp [apply,Fin.sum_univ_three]
    intro z φ
    rcases sign with rfl|rfl <;> simp [apply,Fin.sum_univ_three,fractionalPackingOfWords_aux_delta,mul_add,sub_eq_add_neg]
  have triple (s : ℤ) (hs : s = 1 ∨ s = -1) :
      ∃ R : Transfer →+ Transfer, (∀ t, Tiny (R t) ↔ ∀ q, |t q| ≤ 1) ∧
        (∀ z : Fin 3 → ℤ, ∑ q, R (fractionalPackingOfWords_aux_delta ε z) q = 0) ∧
        ∀ z : Fin 3 → ℤ, R (fractionalPackingOfWords_aux_delta ε z) = fractionalPackingOfWords_aux_delta s z := by
    let R : Transfer →+ Transfer := (s*ε) • AddMonoidHom.id _
    have apply (t q) : R t q = (s*ε)*t q := by simp [R]
    have eq (z : Fin 3 → ℤ) : R (fractionalPackingOfWords_aux_delta ε z) = fractionalPackingOfWords_aux_delta s z := by
      funext i
      rw [apply]
      rcases sign with rfl|rfl <;> simp [fractionalPackingOfWords_aux_delta]
      ring
    refine ⟨R,fun t ↦ ?_,fun z ↦ ?_,eq⟩
    · rcases sign with rfl|rfl <;> rcases hs with rfl|rfl <;> simp [Tiny,apply]
    rw [eq,Fin.sum_univ_three]
    change s * (z 2 - z 0) + s * (z 0 - z 1) + s * (z 1 - z 2) = 0
    ring
  rcases fractionalPackingOfWords_aux_orderTriangle U f (shape rfl) with forward|back
  · obtain ⟨R,tiny,bal,eq⟩ := triple (-1) (Or.inr rfl)
    refine ⟨fun q ↦ some (U.tail (f q)),R,tiny,bal,fun z φ ↦ ?_⟩
    rw [eq,Fin.sum_univ_three,Fin.sum_univ_three,forward,forward,forward]
    change -1 * (z 2 - z 0) * _ + -1 * (z 0 - z 1) * _ + -1 * (z 1 - z 2) * _ =
      z 0 * (_ - φ (some (U.tail (f 1)))) + z 1 * (_ - φ (some (U.tail (f 2)))) +
      z 2 * (_ - φ (some (U.tail (f 0))))
    ring
  obtain ⟨R,tiny,bal,eq⟩ := triple 1 (Or.inl rfl)
  refine ⟨fun q ↦ some (U.head (f q)),R,tiny,bal,fun z φ ↦ ?_⟩
  rw [eq,Fin.sum_univ_three,Fin.sum_univ_three,back,back,back]
  change 1 * (z 2 - z 0) * _ + 1 * (z 0 - z 1) * _ + 1 * (z 1 - z 2) * _ =
    z 0 * (φ (some (U.head (f 1))) - _) + z 1 * (φ (some (U.head (f 2))) - _) +
    z 2 * (φ (some (U.head (f 0))) - _)
  ring

private theorem fractionalPackingOfWords_aux_outflow (U : Polyhedra.Digraph v a) (x : Fin a → ℤ) :
    U.outflow x = 0 ↔ ∀ φ : Option (Fin v) → ℤ,
      ∑ q, x q * (φ (some (U.tail q)) - φ (some (U.head q))) = 0 := by
  have test (φ : Option (Fin v) → ℤ) :
      ∑ i, U.outflow x i * φ (some i) =
      ∑ q, x q * (φ (some (U.tail q)) - φ (some (U.head q))) := by
    simp only [ArcEndpoints.outflow,GroupConstrainedIP.contribution,Pi.sub_apply,sub_mul,
      Finset.sum_mul,mul_sub,sum_sub_distrib]
    rw [sum_comm,sum_comm (f := fun i q ↦ (if U.head q = i then x q else 0) * φ (some i))]
    simp
  constructor
  · intro h φ; rw [← test,h]; simp
  intro h
  funext i
  have hi := h (fun q ↦ if q = some i then 1 else 0)
  rw [← test (fun q ↦ if q = some i then 1 else 0)] at hi
  simpa using hi

variable [Fintype I]

private theorem fractionalPackingOfWords_aux_network (P : fractionalPackingOfWords_aux_board I a G) (U : Polyhedra.Digraph v a)
    (tri : ∀ D, fractionalPackingOfWords_aux_triangle P D → StarRefinement.DirectedTriangle U D) :
    ∃ (p : I → Fin 3 → Option (Fin v)) (R : ∀ i, (Fin (P.d i) → ℤ) →+ Transfer),
      (∀ i t, Tiny (R i t) ↔ ∀ q, |t q| ≤ 1) ∧
      (∀ i x, ∑ q, R i (fractionalPackingOfWords_aux_read P i x) q = 0) ∧
      ∀ x, U.outflow x = 0 ↔ ∀ φ : Option (Fin v) → ℤ,
        ∑ i, ∑ q, R i (fractionalPackingOfWords_aux_read P i x) q * φ (p i q) = 0 := by
  choose ε s h using P.uniform
  choose p R tiny bal cost using fun i ↦ fractionalPackingOfWords_aux_port U (P.col i) (P.arity i)
    (fun e ↦ tri _ ⟨i,e,rfl⟩) (s i)
  refine ⟨p,R,tiny,fun i x ↦ ?_,fun x ↦ ?_⟩
  · rw [fractionalPackingOfWords_aux_readEq P i (h i)]; exact bal _ _
  rw [fractionalPackingOfWords_aux_outflow]
  apply forall_congr'
  intro φ
  let f := fun q ↦ x q * (φ (some (U.tail q)) - φ (some (U.head q)))
  change ∑ q, f q = 0 ↔ _
  let e := Equiv.ofBijective _ P.place
  rw [← Equiv.sum_comp e f,Fintype.sum_sigma]
  refine iff_of_eq (congrArg (· = (0 : ℤ)) (sum_congr rfl fun i _ ↦ ?_))
  rw [fractionalPackingOfWords_aux_readEq P i (h i)]
  exact (cost i (x ∘ P.col i) φ).symm

omit [Fintype I] in
private theorem fractionalPackingOfWords_aux_assembleRead (P : fractionalPackingOfWords_aux_board I a G) (x : I → Fin a → ℤ) :
    ∃ y, ∀ i, fractionalPackingOfWords_aux_read P i y = fractionalPackingOfWords_aux_read P i (x i) := by
  let e := Equiv.ofBijective _ P.place
  let y := (fun u : Σ i, Fin (P.d i) ↦ x u.1 (P.col u.1 u.2)) ∘ e.symm
  refine ⟨y,fun i ↦ ?_⟩
  have eq : y ∘ P.col i = x i ∘ P.col i := by
    funext q
    change ((fun u : Σ i, Fin (P.d i) ↦ x u.1 (P.col u.1 u.2)) ∘ e.symm) (e ⟨i,q⟩) = _
    rw [Function.comp_apply,e.symm_apply_apply]
    rfl
  obtain ⟨_,_,he⟩ := P.uniform i
  rw [fractionalPackingOfWords_aux_readEq P i he,fractionalPackingOfWords_aux_readEq P i he,eq]

open GainGraphs PackingTransversals in
private theorem fractionalPackingOfWords_aux_channels [AddCommGroup G] [Fintype G] {D : Set G} {A : AddSubgroup G}
    {m₀ : ℕ} (del : PackingDeletionBound (Fintype.card G) m₀)
    (closed : ∀ H : AddSubgroup G, (H : Set G) ⊆ D → H ≤ A)
    {C V E : Type} [Fintype C] [Fintype E] (L : Channels C V E) (tag : E → G)
    (inside : ∀ S, L.Valid S → ∑ i ∈ S, tag i ∈ D) :
    ∃ X : Finset C, X.card ≤ m₀ ∧ ∀ S, L.Valid S → ∑ i ∈ S, tag i ∉ A →
      ∃ i ∈ S, L.first i ∈ X ∨ L.last i ∈ X := by
  let M := L.graph tag
  obtain ⟨X,small,eq⟩ := del le_rfl M
  let H := AddSubgroup.closure (Set.range (SimpleCycle.gain (D := M.deleteVerts X)))
  change packingGains (M.deleteVerts X) = (H : Set G) at eq
  have sub : packingGains (M.deleteVerts X) ⊆ packingGains M :=
    spectrum_subset_of_embedding (D := M.deleteVerts X) (D' := M)
      Subtype.val Subtype.val_injective Subtype.val (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
  have incl : H ≤ A := by
    apply closed
    rw [← eq]
    intro g hg
    obtain ⟨Z,rfl⟩ := sub hg
    obtain ⟨S,valid,gain⟩ := Channels.decode (P := L) (tag := tag) Z
    rw [← gain]
    exact inside S valid
  refine ⟨X.image Channels.forget,card_image_le.trans small,fun S valid marked ↦ ?_⟩
  by_contra! avoid
  obtain ⟨Z,gain⟩ := valid.route tag X avoid
  apply marked
  apply incl
  exact (show ∑ i ∈ S, tag i ∈ (H : Set G) by rw [← eq]; exact ⟨Z,gain⟩)

omit [Fintype I] in
private theorem fractionalPackingOfWords_aux_tinyRoots {E : Type} (S : Finset E) (src dst : E → Fin 3)
    (left : Set.InjOn src S) (right : Set.InjOn dst S) :
    Tiny (∑ e ∈ S, root (src e) (dst e)) := by
  intro q
  have bound (p : E → Fin 3) (inj : Set.InjOn p S) :
      (∑ e ∈ S, if q = p e then (1 : ℤ) else 0) = 0 ∨
      (∑ e ∈ S, if q = p e then (1 : ℤ) else 0) = 1 := by
    by_cases h : ∃ e ∈ S, q = p e
    · obtain ⟨e,he,eq⟩ := h
      right
      rw [sum_eq_single_of_mem e he,ite_eq_left eq]
      intro b hb ne
      exact ite_eq_right fun g ↦ ne (inj hb he (g.symm.trans eq))
    exact Or.inl (sum_eq_zero fun e he ↦ ite_eq_right fun g ↦ h ⟨e,he,g⟩)
  rw [Finset.sum_apply]
  simp only [root,sum_sub_distrib]
  rw [abs_le]
  rcases bound src left with h|h <;> rcases bound dst right with e|e <;> rw [h,e] <;> decide

private theorem fractionalPackingOfWords_aux_roots {t : Transfer} (tiny : Tiny t) (sum : ∑ q, t q = 0) :
    ∃ u v, t = root u v := by
  by_cases h : t = 0
  · exact ⟨0,0,by ext; simp [h,root]⟩
  rw [Fin.sum_univ_three] at sum
  obtain ⟨u,v,_,eq⟩ := tiny_root tiny sum h
  exact ⟨u,v,eq⟩

private theorem fractionalPackingOfWords_aux_testRoot {V : Type} (φ : V → ℤ) (p : Fin 3 → V) (u v : Fin 3) :
    ∑ q, root u v q * φ (p q) = φ (p u) - φ (p v) := by
  simp [root,sub_mul,sum_sub_distrib]

variable [AddCommGroup G] {P : fractionalPackingOfWords_aux_board I a G} {J : Type}
  {D : Set G} {m₀ : ℕ} {K : (Fin a → ℤ) → Prop}

private theorem fractionalPackingOfWords_aux_matchLift [Fintype G] {V : Type}
    (rules : fractionalPackingOfWords_aux_rules P K (requestBound (Fintype.card G) m₀) D)
    (p : I → Fin 3 → V) (R : ∀ i, (Fin (P.d i) → ℤ) →+ Transfer)
    (tiny : ∀ i t, Tiny (R i t) ↔ ∀ q, |t q| ≤ 1)
    (test : ∀ x, K x ↔ ∀ φ : V → ℤ,
      ∑ i, ∑ q, R i (fractionalPackingOfWords_aux_read P i x) q * φ (p i q) = 0)
    (x : J → Fin a → ℤ) (c : J → I → G)
    (mem : ∀ j i, c j i ∈ P.menu i (fractionalPackingOfWords_aux_read P i (x j)))
    (src dst : I → J → Fin 3)
    (eq : ∀ i j, R i (fractionalPackingOfWords_aux_read P i (x j)) = root (src i j) (dst i j))
    (L : Channels (Lanes.Channel I m₀) V (I × J × Fin (m₀+1)))
    (first : ∀ i j k, L.first (i,j,k) = (i,if fractionalPackingOfWords_aux_low P i (fractionalPackingOfWords_aux_read P i (x j)) then none else some k,src i j))
    (last : ∀ i j k, L.last (i,j,k) = (i,if fractionalPackingOfWords_aux_low P i (fractionalPackingOfWords_aux_read P i (x j)) then none else some k,dst i j))
    (vert : ∀ e, L.vertex e = p e.1 e.2.2)
    (S : Finset (I × J × Fin (m₀+1))) (valid : L.Valid S) :
    ∑ e ∈ S, c e.2.1 e.1 ∈ D := by
  let U (i : I) := S.filter fun e ↦ e.1 = i
  let z := fun i ↦ ∑ e ∈ U i, x e.2.1
  obtain ⟨y,read⟩ := fractionalPackingOfWords_aux_assembleRead P z
  have ky : K y := by
    apply (test y).mpr
    intro φ
    have hz : (∑ e ∈ S, (φ (L.vertex (L.first e)) - φ (L.vertex (L.last e)))) = 0 :=
      by rw [sum_sub_distrib,valid.2.2 φ,sub_self]
    rw [← sum_fiberwise S Prod.fst] at hz
    refine Eq.trans (sum_congr rfl fun i _ ↦ ?_) hz
    rw [read]
    unfold z
    rw [map_sum,map_sum]
    simp only [Finset.sum_apply,Finset.sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    rintro ⟨b,j,k⟩ h
    have eb : b = i := (mem_filter.mp h).2
    subst b
    rw [eq,fractionalPackingOfWords_aux_testRoot,first,last,vert,vert]
  rw [← sum_fiberwise S Prod.fst]
  apply rules.lift _ ky
  intro i
  have tot : ∑ e ∈ U i, c e.2.1 e.1 = ∑ e ∈ U i, c e.2.1 i :=
    sum_congr rfl fun e h ↦ congrArg _ (mem_filter.mp h).2
  rw [read,tot]
  unfold z
  rw [map_sum]
  refine fractionalPackingOfWords_aux_collect rules i (U i) (fun e ↦ fractionalPackingOfWords_aux_read P i (x e.2.1)) (fun e ↦ c e.2.1 i)
    (fun _ _ ↦ mem _ _) ?_ ?_
  · let A := (U i).filter fun e ↦ ¬P.high i (fractionalPackingOfWords_aux_read P i (x e.2.1))
    let B := (U i).filter fun e ↦ fractionalPackingOfWords_aux_low P i (fractionalPackingOfWords_aux_read P i (x e.2.1))
    have drop : ∑ e ∈ A, fractionalPackingOfWords_aux_read P i (x e.2.1) = ∑ e ∈ B, fractionalPackingOfWords_aux_read P i (x e.2.1) := by
      symm
      refine sum_subset (fun e he ↦ ?_) (fun e he no ↦ ?_)
      · obtain ⟨h,l⟩ := mem_filter.mp he
        exact mem_filter.mpr ⟨h,l.2⟩
      obtain ⟨h,nh⟩ := mem_filter.mp he
      exact Classical.byContradiction fun nz ↦ no (mem_filter.mpr ⟨h,nz,nh⟩)
    have parts (e) (he : e ∈ B) :
        e ∈ S ∧ L.first e = (i,none,src i e.2.1) ∧ L.last e = (i,none,dst i e.2.1) := by
      rcases e with ⟨b,j,k⟩
      obtain ⟨h,l⟩ := mem_filter.mp he
      obtain ⟨mem,eb⟩ := mem_filter.mp h
      change b = i at eb
      subst b
      exact ⟨mem,by rw [first,ite_eq_left l],by rw [last,ite_eq_left l]⟩
    change (∑ e ∈ A, fractionalPackingOfWords_aux_read P i (x e.2.1)) = 0 ∨ IsRoot (∑ e ∈ A, fractionalPackingOfWords_aux_read P i (x e.2.1))
    rw [drop]
    refine or_iff_not_imp_left.mpr (fractionalPackingOfWords_aux_root (P.arity i) ((tiny i _).mp ?_) ?_)
    · rw [map_sum]
      simp_rw [eq]
      apply fractionalPackingOfWords_aux_tinyRoots
      · intro e he f hf h
        obtain ⟨es,ae,_⟩ := parts e he
        obtain ⟨fs,af,_⟩ := parts f hf
        apply valid.1 es fs
        rw [ae,af,show src i e.2.1 = src i f.2.1 from h]
      intro e he f hf h
      obtain ⟨es,_,ae⟩ := parts e he
      obtain ⟨fs,_,af⟩ := parts f hf
      apply valid.2.1 es fs
      rw [ae,af,show dst i e.2.1 = dst i f.2.1 from h]
    intro hd
    rw [← map_sum]
    exact fractionalPackingOfWords_aux_readBalanced _ _ _ hd
  let F := (U i).filter fun e ↦ P.high i (fractionalPackingOfWords_aux_read P i (x e.2.1))
  have one : Set.InjOn (fun e ↦ (L.first e).2) F := by
    intro e he f hf h
    have parts (e) (he : e ∈ F) : e ∈ S ∧ (L.first e).1 = i := by
      obtain ⟨h,eq⟩ := mem_filter.mp (mem_filter.mp he).1
      exact ⟨h,by rcases e with ⟨j,u,k⟩; rw [first]; exact eq⟩
    exact valid.1 (parts _ he).1 (parts _ hf).1 (Prod.ext
      ((parts _ he).2.trans (parts _ hf).2.symm) h)
  change F.card ≤ _
  rw [← card_image_of_injOn one]
  refine (card_le_univ _).trans ?_
  simp only [Fintype.card_prod,Fintype.card_option,Fintype.card_fin,requestBound]
  omega

open private coupleHighRequests_aux_bound from
  GroupOptimization.DeltaModularIP.StableSetsSplittingAndBoxOptimization

private theorem fractionalPackingOfWords_aux_graphic [Fintype J] [Fintype G] {U : Polyhedra.Digraph v a}
    (rules : fractionalPackingOfWords_aux_rules P K (requestBound (Fintype.card G) m₀) D)
    (ker : ∀ x, K x ↔ U.outflow x = 0)
    (tri : ∀ D, fractionalPackingOfWords_aux_triangle P D → StarRefinement.DirectedTriangle U D)
    (del : PackingDeletionBound (Fintype.card G) m₀) {A : AddSubgroup G}
    (closed : ∀ H : AddSubgroup G, (H : Set G) ⊆ D → H ≤ A)
    {x : J → Fin a → ℤ} {c : J → I → G} {w : J → ℝ} {B : ℝ} (nn : 0 ≤ B)
    (fam : fractionalPackingOfWords_aux_family P K A x c w B) : ∑ j, w j ≤ m₀ * B := by
  obtain ⟨p,R,tiny,bal,test⟩ := fractionalPackingOfWords_aux_network P U tri
  choose src dst eq using fun i j ↦ fractionalPackingOfWords_aux_roots ((tiny i _).mpr
    (coupleHighRequests_aux_bound (rules.root _ _ _ (fam.mem j i)))) (bal i (x j))
  let lane := fun (i : I) (j : J) (k : Fin (m₀+1)) ↦
    if fractionalPackingOfWords_aux_low P i (fractionalPackingOfWords_aux_read P i (x j)) then none else some k
  let L : Channels (Lanes.Channel I m₀) (Option (Fin v)) (I × J × Fin (m₀+1)) :=
    { first := fun e ↦ (e.1,lane e.1 e.2.1 e.2.2,src e.1 e.2.1)
      last := fun e ↦ (e.1,lane e.1 e.2.1 e.2.2,dst e.1 e.2.1)
      vertex := fun e ↦ p e.1 e.2.2 }
  let tag := fun e : I × J × Fin (m₀+1) ↦ c e.2.1 e.1
  obtain ⟨X,small,hit⟩ := fractionalPackingOfWords_aux_channels del closed L tag
    (fractionalPackingOfWords_aux_matchLift rules p R tiny (fun y ↦ (ker y).trans (test y)) x c fam.mem src dst eq L
      (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ ↦ rfl))
  obtain ⟨k,free⟩ := Lanes.free_lane X small
  refine (fractionalPackingOfWords_aux_cover fam.nonneg (fun i j ↦ fractionalPackingOfWords_aux_low P i (fractionalPackingOfWords_aux_read P i (x j)))
    fam.load (X.image Prod.fst) ?_).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_image_le.trans small)) nn)
  intro j
  let f := fun i : I ↦ (i,j,k)
  have inj : Function.Injective f := fun _ _ e ↦ congrArg Prod.fst e
  have endpoints {g : I × J × Fin (m₀+1) → Lanes.Channel I m₀} (hg : ∀ e, (g e).1 = e.1) :
      Set.InjOn g (univ.image f : Finset _) := by
    intro u hu v hv e
    obtain ⟨a,_,rfl⟩ := mem_image.mp hu
    obtain ⟨b,_,rfl⟩ := mem_image.mp hv
    have ab := congrArg Prod.fst e
    rw [hg,hg] at ab
    exact congrArg f ab
  have valid : L.Valid (univ.image f) := by
    refine ⟨endpoints (fun _ ↦ rfl),endpoints (fun _ ↦ rfl),fun φ ↦ ?_⟩
    rw [sum_image inj.injOn,sum_image inj.injOn,← sub_eq_zero,← sum_sub_distrib]
    refine Eq.trans (sum_congr rfl fun i _ ↦ ?_) ((test _).mp ((ker _).mp (fam.ker j)) φ)
    rw [eq,fractionalPackingOfWords_aux_testRoot]
  have marked : ∑ e ∈ univ.image f, tag e ∉ A := by
    rw [sum_image inj.injOn]
    exact fam.mark j
  obtain ⟨e,he,h⟩ := hit _ valid marked
  obtain ⟨i,_,rfl⟩ := mem_image.mp he
  have h' : ∃ u ∈ X, u.1 = i ∧ u.2.1 = lane i j k := by
    rcases h with h|h
    · exact ⟨_,h,rfl,rfl⟩
    exact ⟨_,h,rfl,rfl⟩
  obtain ⟨u,hu,ui,ul⟩ := h'
  refine ⟨i,mem_image.mpr ⟨u,hu,ui⟩,?_⟩
  by_contra bad
  exact free _ hu (ul.trans (ite_eq_right bad))

end GraphicReadings

section Pins

open Finset Positive.Local

variable {V : Type} [PartialOrder V] {W X : Finset V} [AddCommGroup G] {g : V → G}

/-- Upsets for the order induced on W. -/
private def fractionalPackingOfWords_aux_up (W X : Finset V) : Prop :=
  X ⊆ W ∧ ∀ x ∈ X, ∀ y ∈ W, x ≤ y → y ∈ X

omit [PartialOrder V] in
private theorem fractionalPackingOfWords_aux_enlarge {Y : Finset V} {x : V} (ne : x ∉ Y)
    (out : g x ∉ periods (changes g Y)) :
    changes g Y ⊂ changes g (insert x Y) ∧
    periods (changes g Y) ≤ periods (changes g (insert x Y)) := by
  have mem (a) : a ∈ changes g (insert x Y) ↔
      a ∈ changes g Y ∨ ∃ b ∈ changes g Y, a = g x + b := by
    constructor
    · intro ha
      obtain ⟨U,sub,rfl⟩ := mem_changes.mp ha
      by_cases hit : x ∈ U
      · refine Or.inr ⟨_,mem_changes.mpr ⟨U.erase x,?_,rfl⟩,(add_sum_erase _ _ hit).symm⟩
        intro i hi
        exact (mem_insert.mp (sub (mem_of_mem_erase hi))).resolve_left (mem_erase.mp hi).1
      exact Or.inl (mem_changes.mpr ⟨U,fun i hi ↦ (mem_insert.mp (sub hi)).resolve_left
        (fun e ↦ hit (e ▸ hi)),rfl⟩)
    rintro (h|⟨b,h,rfl⟩)
    · obtain ⟨U,s,rfl⟩ := mem_changes.mp h
      exact mem_changes.mpr ⟨U,s.trans (subset_insert _ _),rfl⟩
    obtain ⟨U,s,rfl⟩ := mem_changes.mp h
    exact mem_changes.mpr ⟨insert x U,insert_subset_insert x s,sum_insert (fun e ↦ ne (s e))⟩
  refine ⟨⟨fun a ha ↦ (mem a).mpr (Or.inl ha),fun h ↦ out ?_⟩,?_⟩
  · exact mem_periods.mpr fun b hb ↦ h ((mem _).mpr (Or.inr ⟨b,hb,rfl⟩))
  intro y hy
  apply mem_periods.mpr
  intro a ha
  rcases (mem a).mp ha with h|⟨b,h,rfl⟩
  · exact (mem _).mpr (Or.inl (mem_periods.mp hy h))
  exact (mem _).mpr (Or.inr ⟨_,mem_periods.mp hy h,add_left_comm _ _ _⟩)

private def fractionalPackingOfWords_aux_free (Y : Finset V) (x : V) := ∀ y ∈ Y, ¬x ≤ y

variable [Fintype G] {D : Set G} {A : AddSubgroup G}

/-- Grow an antichain until every label outside its down-closure
stabilizes the set of its subset sums. -/
private theorem fractionalPackingOfWords_aux_antichain (W : Finset V) (g : V → G) :
    ∃ Y ⊆ W, Y.card < Fintype.card G ∧
      (∀ y ∈ Y, ∀ z ∈ Y, y ≤ z → y = z) ∧
      ∀ x ∈ W, fractionalPackingOfWords_aux_free Y x → g x ∈ periods (changes g Y) := by
  let good (Y : Finset V) := (∀ y ∈ Y, ∀ z ∈ Y, y ≤ z → y = z) ∧
    Y.card < (changes g Y).card ∧
    ∀ y ∈ Y, ∀ x ∈ W, y < x → g x ∈ periods (changes g Y)
  let E := W.powerset.filter good
  have init : (∅ : Finset V) ∈ E := mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),
    by simp,by simpa using card_pos.mpr (show (changes g ∅).Nonempty from
      ⟨0,zero_mem_changes⟩),by simp⟩
  obtain ⟨Y,hY,maxi⟩ := E.exists_max_image card ⟨_,init⟩
  obtain ⟨s,anti,sz,above⟩ := mem_filter.mp hY
  have sub := mem_powerset.mp s
  refine ⟨Y,sub,sz.trans_le (card_le_univ _),anti,?_⟩
  intro x hx free
  by_contra bad
  let B := W.filter fun z ↦ fractionalPackingOfWords_aux_free Y z ∧ g z ∉ periods (changes g Y)
  obtain ⟨z,hz,top⟩ := B.exists_maximalFor id ⟨x,mem_filter.mpr ⟨hx,free,bad⟩⟩
  obtain ⟨wz,avoid,out⟩ := mem_filter.mp hz
  have ne : z ∉ Y := fun h ↦ avoid z h le_rfl
  obtain ⟨more,mono⟩ := fractionalPackingOfWords_aux_enlarge ne out
  have valid : good (insert z Y) := by
    refine ⟨?_,?_,?_⟩
    · intro a ha b hb le
      rcases mem_insert.mp ha with rfl|ha <;> rcases mem_insert.mp hb with e|hb
      · exact e.symm
      · exact (avoid b hb le).elim
      · subst b
        exact le.eq_or_lt.resolve_right fun h ↦ out (above a ha _ wz h)
      exact anti _ ha _ hb le
    · rw [card_insert_of_notMem ne]
      exact lt_of_le_of_lt sz (card_lt_card more)
    intro y hy a wa lt
    apply mono
    rcases mem_insert.mp hy with rfl|hy
    · by_contra h
      have fa : fractionalPackingOfWords_aux_free Y a := fun b hb le ↦ avoid b hb (lt.le.trans le)
      exact lt.not_ge (top (mem_filter.mpr ⟨wa,fa,h⟩) lt.le)
    exact above _ hy _ wa lt
  have lim := maxi _ (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset wz sub),valid⟩)
  rw [card_insert_of_notMem ne] at lim
  omega

private theorem fractionalPackingOfWords_aux_pins (g : V → G) (W : Finset V)
    (closed : ∀ H : AddSubgroup G, (H : Set G) ⊆ D → H ≤ A)
    (inD : ∀ X, fractionalPackingOfWords_aux_up W X → ∑ x ∈ X, g x ∈ D) :
    ∃ Y ⊆ W, Y.card < Fintype.card G ∧
      (∀ y ∈ Y, ∃ x ∈ W, g x ∉ A ∧ x ≤ y) ∧
      ∀ X, fractionalPackingOfWords_aux_up W X → ∑ x ∈ X, g x ∉ A → ∃ y ∈ Y, y ∈ X := by
  obtain ⟨Y,sub,sz,anti,done⟩ := fractionalPackingOfWords_aux_antichain W g
  let R := W.filter (fractionalPackingOfWords_aux_free Y)
  let H := periods (changes g Y)
  have sum : ∑ x ∈ R, g x ∈ H :=
    H.sum_mem fun x hx ↦ done x (mem_filter.mp hx).1 (mem_filter.mp hx).2
  have incl : H ≤ A := by
    apply closed
    intro h hh
    have m := mem_periods.mp (H.sub_mem hh sum) zero_mem_changes
    rw [add_zero] at m
    obtain ⟨U,s,e⟩ := mem_changes.mp m
    have disj : Disjoint U R := disjoint_left.mpr fun x hx hr ↦
      (mem_filter.mp hr).2 x (s hx) le_rfl
    have up : fractionalPackingOfWords_aux_up W (U ∪ R) := by
      refine ⟨union_subset (s.trans sub) (filter_subset _ _),?_⟩
      intro x hx y wy le
      by_cases fr : fractionalPackingOfWords_aux_free Y y
      · exact mem_union_right _ (mem_filter.mpr ⟨wy,fr⟩)
      unfold fractionalPackingOfWords_aux_free at fr
      push Not at fr
      obtain ⟨z,hz,yz⟩ := fr
      rcases mem_union.mp hx with hx|hx
      · have eq := anti x (s hx) z hz (le.trans yz)
        exact mem_union_left _ ((le.antisymm (yz.trans_eq eq.symm)) ▸ hx)
      exact ((mem_filter.mp hx).2 z hz (le.trans yz)).elim
    simpa only [sum_union disj,e,sub_add_cancel] using inD _ up
  let good := fun y ↦ ∃ x ∈ W, g x ∉ A ∧ x ≤ y
  refine ⟨Y.filter good,(filter_subset _ _).trans sub,(card_filter_le ..).trans_lt sz,
    fun y h ↦ (mem_filter.mp h).2,?_⟩
  intro X up bad
  by_contra hit
  apply bad
  refine A.sum_mem fun x hx ↦ ?_
  by_contra notin
  have wx := up.1 hx
  apply notin
  exact incl (done x wx fun y hy le ↦ hit ⟨y,mem_filter.mpr ⟨hy,x,wx,notin,le⟩,
    up.2 x hx y (sub hy) le⟩)

end Pins

section Strips

open Finset Shared.Packing CutSystem

variable {V J : Type} [PartialOrder V] [Fintype V] [Fintype J]
    [AddCommGroup G] [Fintype G] {g : V → G} {D : Set G} {A : AddSubgroup G}

private def fractionalPackingOfWords_aux_above (h : V → ℝ) (a : ℝ) : Finset V := univ.filter fun x ↦ a < h x

omit [PartialOrder V] in
private theorem fractionalPackingOfWords_aux_above_mem {h : V → ℝ} {a : ℝ} {x : V} :
    x ∈ fractionalPackingOfWords_aux_above h a ↔ a < h x := by simp [fractionalPackingOfWords_aux_above]

private def fractionalPackingOfWords_aux_clip (h : V → ℝ) (X : Finset V) (a b : ℝ) :=
  fractionalPackingOfWords_aux_up univ X ∧ (∀ x ∈ X, a ≤ h x) ∧ fractionalPackingOfWords_aux_above h b ⊆ X

/-- Additivity for up to |G| clippings on separated height intervals. -/
private def fractionalPackingOfWords_aux_intervals (g : V → G) (D : Set G) (h : V → ℝ) (b : ℝ) :=
  ∀ {I : Type} (S : Finset I) (X : I → Finset V) (l r : I → ℝ),
    S.card ≤ Fintype.card G →
    (∀ i ∈ S, l i ≤ r i ∧ fractionalPackingOfWords_aux_clip h (X i) (l i) (r i)) →
    (∀ i ∈ S, ∀ j ∈ S, i ≠ j → r i + b < l j ∨ r j + b < l i) →
      (∑ i ∈ S, ∑ x ∈ X i, g x) ∈ D

variable {h : V → ℝ} {b : ℝ}

private theorem fractionalPackingOfWords_aux_level (mono : Monotone h) (a : ℝ) :
    fractionalPackingOfWords_aux_clip h (fractionalPackingOfWords_aux_above h a) a a :=
  ⟨⟨subset_univ _,fun _ hx _ _ le ↦ fractionalPackingOfWords_aux_above_mem.mpr ((fractionalPackingOfWords_aux_above_mem.mp hx).trans_le (mono le))⟩,
    fun _ hx ↦ (fractionalPackingOfWords_aux_above_mem.mp hx).le,Subset.rfl⟩

private def fractionalPackingOfWords_aux_safe (g : V → G) (D : Set G) (A : AddSubgroup G)
    (h : V → ℝ) (a : ℝ) (top : Bool) :=
  (∑ x ∈ fractionalPackingOfWords_aux_above h a, g x) ∈ A ∧ ∀ X l r, l ≤ r → fractionalPackingOfWords_aux_clip h X l r →
    (if top then r = a else l = a) →
      (∑ x ∈ X, g x) - (∑ x ∈ fractionalPackingOfWords_aux_above h a, g x) ∈ D

private def fractionalPackingOfWords_aux_count (G : Type) [Fintype G] := Fintype.card G * Fintype.card G

private theorem fractionalPackingOfWords_aux_threshold (mono : Monotone h) (hb : 0 ≤ b)
    (intervals : fractionalPackingOfWords_aux_intervals g D h b)
    (closed : ∀ H : AddSubgroup G, (H : Set G) ⊆ D → H ≤ A)
    (a : ℝ) (top : Bool) :
    ∃ t, fractionalPackingOfWords_aux_safe g D A h t top ∧
      (if top then a ≤ t else t ≤ a) ∧ |t - a| ≤ fractionalPackingOfWords_aux_count G * (b + 1) := by
  let n := Fintype.card G
  let m := fractionalPackingOfWords_aux_count G
  let step (i : Fin m) := (i.val : ℝ) * (b+1)
  let t := fun i ↦ if top then a + step i else a - step i
  let val := fun i ↦ ∑ x ∈ fractionalPackingOfWords_aux_above h (t i), g x
  have sep (i j : Fin m) (lt : i < j) :
      if top then t i + b < t j else t j + b < t i := by
    have gap : step i + (b+1) ≤ step j := by
      unfold step
      have inc : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast (show i.val+1 ≤ j.val from lt)
      nlinarith [mul_le_mul_of_nonneg_right inc (show 0 ≤ b+1 by linarith)]
    cases top <;> simp [t] <;> linarith
  have apart (i j : Fin m) (ne : i ≠ j) : t i + b < t j ∨ t j + b < t i := by
    rcases ne.lt_or_gt with lt|lt
    · have := sep i j lt; split at this <;> tauto
    have := sep j i lt; split at this <;> tauto
  obtain ⟨c,_,many⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to
    (s := univ) (t := univ) (f := val) (n := n) (fun _ _ ↦ mem_univ _) univ_nonempty
    (by rw [card_univ,card_univ,Fintype.card_fin]; exact le_rfl)
  obtain ⟨S,sub,sz⟩ := exists_subset_card_eq many
  have eq (i) (hi : i ∈ S) : val i = c := (mem_filter.mp (sub hi)).2
  have pos : 0 < S.card := sz.symm ▸ Fintype.card_pos
  obtain ⟨i,hi,least⟩ := S.exists_min_image id (card_pos.mp pos)
  have selected : val i ∈ A := by
    by_contra bad
    -- Repetition realizes the cyclic subgroup, including every shorter sum.
    apply bad
    rw [eq i hi]
    refine closed (AddSubgroup.zmultiples c) ?_ (AddSubgroup.mem_zmultiples c)
    intro z hz
    obtain ⟨k,rfl⟩ := (AddSubmonoid.mem_multiples_iff _ _).mp
      (mem_multiples_iff_mem_zmultiples.mpr hz)
    have le := (Nat.mod_lt k (show 0 < n from Fintype.card_pos)).le
    obtain ⟨U,su,card⟩ := exists_subset_card_eq (le.trans sz.ge)
    have real := intervals U (fun j ↦ fractionalPackingOfWords_aux_above h (t j)) t t (card.le.trans le)
      (fun j _ ↦ ⟨le_rfl,fractionalPackingOfWords_aux_level mono _⟩) (fun j _ k _ ↦ apart j k)
    change (∑ j ∈ U, val j) ∈ D at real
    rw [sum_congr rfl (fun j hj ↦ eq j (su hj)),sum_const,card] at real
    rw [← Nat.mod_add_div k n,add_smul,mul_comm n,mul_smul,
      show n • c = 0 from card_nsmul_eq_zero,smul_zero,add_zero]
    exact real
  have nn : 0 ≤ step i := by unfold step; positivity
  have bound : step i ≤ (m : ℝ)*(b+1) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast i.isLt.le) (by positivity)
  refine ⟨t i,⟨selected,?_⟩,?_,?_⟩
  · intro X l r lr clip e
    let Y (j) := if j = i then X else fractionalPackingOfWords_aux_above h (t j)
    let L (j) := if j = i then l else t j
    let R (j) := if j = i then r else t j
    have strict (j) (hj : j ∈ S) (ne : j ≠ i) : i < j :=
      lt_of_le_of_ne (least j hj) ne.symm
    have ok : ∑ j ∈ S, ∑ x ∈ Y j, g x ∈ D := by
      apply intervals S Y L R sz.le
      · intro j _
        by_cases he : j = i
        · simpa [Y,L,R,he] using And.intro lr clip
        simpa [Y,L,R,he] using And.intro (le_refl (t j)) (fractionalPackingOfWords_aux_level mono (t j))
      intro j hj k hk ne
      by_cases ji : j = i
      · subst j
        have gap := sep i k (strict k hk ne.symm)
        cases top <;> simp [L,R,ne.symm] at e gap ⊢ <;> first | left; linarith | right; linarith
      by_cases ki : k = i
      · subst k
        have gap := sep i j (strict j hj ji)
        cases top <;> simp [L,R,ji] at e gap ⊢ <;> first | left; linarith | right; linarith
      simpa [L,R,ji,ki] using apart j k ne
    let u := fun j ↦ ∑ x ∈ Y j, g x
    have sum : (∑ j ∈ S, u j) = (∑ x ∈ X, g x) - val i := by
      have rest (j) (hj : j ∈ S) :
          u j = val i + (if j = i then (∑ x ∈ X, g x) - val i else 0) := by
        by_cases ji : j = i
        · subst j; simp [u,Y]
        simp only [u,Y,ite_eq_right ji,add_zero]
        exact (eq j hj).trans (eq i hi).symm
      rw [sum_congr rfl rest,sum_add_distrib,sum_const,sz]
      simp [hi,n,card_nsmul_eq_zero]
    exact sum ▸ ok
  · cases top <;> simp [t,nn]
  cases top <;> simp [t,abs_of_nonneg nn] <;> exact bound

private def fractionalPackingOfWords_aux_strip (h : V → ℝ) (l r : ℝ) := fractionalPackingOfWords_aux_above h l \ fractionalPackingOfWords_aux_above h r

omit [PartialOrder V] in
private theorem fractionalPackingOfWords_aux_strip_mem {x : V} {l r : ℝ} :
    x ∈ fractionalPackingOfWords_aux_strip h l r ↔ l < h x ∧ h x ≤ r := by
  simp [fractionalPackingOfWords_aux_strip,fractionalPackingOfWords_aux_above_mem]

private theorem fractionalPackingOfWords_aux_stripPins (mono : Monotone h)
    (closed : ∀ H : AddSubgroup G, (H : Set G) ⊆ D → H ≤ A)
    {l r : ℝ} (lo : fractionalPackingOfWords_aux_safe g D A h l false) (hi : fractionalPackingOfWords_aux_safe g D A h r true)
    (le : l ≤ r) :
    let W := fractionalPackingOfWords_aux_strip h l r
    ∃ P Q : Finset V, P.card < Fintype.card G ∧ Q.card < Fintype.card G ∧
      (∀ x ∈ P, x ∈ W ∧ ∃ y ∈ W, g y ∉ A ∧ y ≤ x) ∧
      (∀ x ∈ Q, x ∈ W ∧ ∃ y ∈ W, g y ∉ A ∧ x ≤ y) ∧
      ∀ X, fractionalPackingOfWords_aux_up W X → ∑ x ∈ X, g x ∉ A → (∃ x ∈ P, x ∈ X) ∧ ∃ y ∈ Q, y ∉ X := by
  intro W
  have incl : fractionalPackingOfWords_aux_above h r ⊆ fractionalPackingOfWords_aux_above h l :=
    fun _ hx ↦ fractionalPackingOfWords_aux_above_mem.mpr (le.trans_lt (fractionalPackingOfWords_aux_above_mem.mp hx))
  have total : ∑ x ∈ W, g x ∈ A := by
    have eq : (∑ x ∈ W, g x) + ∑ x ∈ fractionalPackingOfWords_aux_above h r, g x = ∑ x ∈ fractionalPackingOfWords_aux_above h l, g x :=
      sum_sdiff incl
    exact (eq_sub_of_add_eq eq).symm ▸ A.sub_mem lo.1 hi.1
  have both (X) (up : fractionalPackingOfWords_aux_up W X) :
      (∑ x ∈ X, g x) ∈ D ∧ -(∑ x ∈ W \ X, g x) ∈ D := by
    let Z := X ∪ fractionalPackingOfWords_aux_above h r
    have clip : fractionalPackingOfWords_aux_clip h Z l r := by
      refine ⟨⟨subset_univ _,?_⟩,?_,subset_union_right⟩
      · intro x hx y wy xy
        by_cases ry : r < h y
        · exact mem_union_right _ (fractionalPackingOfWords_aux_above_mem.mpr ry)
        rcases mem_union.mp hx with hx|hx
        · exact mem_union_left _ (up.2 x hx y (fractionalPackingOfWords_aux_strip_mem.mpr
            ⟨(fractionalPackingOfWords_aux_strip_mem.mp (up.1 hx)).1.trans_le (mono xy),not_lt.mp ry⟩) xy)
        exact mem_union_right _ ((fractionalPackingOfWords_aux_level mono r).1.2 _ hx _ wy xy)
      intro x hx
      exact (mem_union.mp hx).elim (fun hx ↦ (fractionalPackingOfWords_aux_strip_mem.mp (up.1 hx)).1.le)
        (fun hx ↦ le.trans (fractionalPackingOfWords_aux_above_mem.mp hx).le)
    have d : Disjoint X (fractionalPackingOfWords_aux_above h r) :=
      disjoint_left.mpr fun x hx hy ↦ (mem_sdiff.mp (up.1 hx)).2 hy
    have e : (∑ x ∈ Z, g x) = (∑ x ∈ X, g x) + ∑ x ∈ fractionalPackingOfWords_aux_above h r, g x := sum_union d
    have e' : (∑ x ∈ W \ X, g x) + ∑ x ∈ Z, g x = ∑ x ∈ fractionalPackingOfWords_aux_above h l, g x := by
      rw [e,← add_assoc,sum_sdiff up.1]
      exact sum_sdiff incl
    have hl := lo.2 Z l r le clip rfl
    rw [← e',sub_add_cancel_right] at hl
    exact ⟨by simpa [e] using hi.2 Z l r le clip rfl,hl⟩
  obtain ⟨P,ps,pc,pu,ph⟩ := fractionalPackingOfWords_aux_pins g W closed (fun X hx ↦ (both X hx).1)
  have dual (Y : Finset V) (hy : fractionalPackingOfWords_aux_up (V := Vᵒᵈ) W Y) : fractionalPackingOfWords_aux_up W (W \ Y) := by
    refine ⟨sdiff_subset,fun x hx y wy xy ↦ mem_sdiff.mpr ⟨wy,fun he ↦ ?_⟩⟩
    exact (mem_sdiff.mp hx).2 (hy.2 y he x (mem_sdiff.mp hx).1 xy)
  obtain ⟨Q,qs,qc,qu,qh⟩ := fractionalPackingOfWords_aux_pins (V := Vᵒᵈ) (fun x ↦ -g x) W closed (by
    intro Y hy
    have hz := (both _ (dual Y hy)).2
    change (∑ x ∈ (Y : Finset V), -g x) ∈ D
    have sub : (Y : Finset V) ⊆ W := hy.1
    have eq : W \ (W \ (Y : Finset V)) = (Y : Finset V) := Finset.sdiff_sdiff_eq_self sub
    rw [eq] at hz
    have neg (Z : Finset V) (h : -(∑ x ∈ Z, g x) ∈ D) : ∑ x ∈ Z, -g x ∈ D := by
      rwa [sum_neg_distrib]
    exact neg Y hz)
  refine ⟨P,Q,pc,qc,fun x hx ↦ ⟨ps hx,pu _ hx⟩,fun x hx ↦ ⟨qs hx,?_⟩,
    fun X up marked ↦ ⟨ph X up marked,?_⟩⟩
  · obtain ⟨y,hy,ne,le⟩ := qu _ hx
    exact ⟨y,hy,fun m ↦ ne (A.neg_mem m),le⟩
  have down : fractionalPackingOfWords_aux_up (V := Vᵒᵈ) W (W \ X) := by
    refine ⟨sdiff_subset,fun x hx y wy xy ↦ mem_sdiff.mpr ⟨wy,fun he ↦ ?_⟩⟩
    exact (mem_sdiff.mp hx).2 (up.2 y he x (mem_sdiff.mp hx).1 xy)
  obtain ⟨y,hy,miss⟩ := qh _ down (by
    change (∑ x ∈ W \ X, -g x) ∉ A
    rw [sum_neg_distrib]
    intro ha
    apply marked
    have e := sum_sdiff (f := g) up.1
    have hs := A.add_mem ha total
    rw [← e,neg_add_cancel_left] at hs
    exact hs)
  exact ⟨y,hy,(mem_sdiff.mp miss).2⟩

private theorem fractionalPackingOfWords_aux_spacing (mono : Monotone h)
    (closed : ∀ H : AddSubgroup G, (H : Set G) ⊆ D → H ≤ A)
    (intervals : fractionalPackingOfWords_aux_intervals g D h b)
    (E : Finset V) (essential : ∀ x ∈ E, g x ∉ A)
    (apart : ∀ x ∈ E, ∀ y ∈ E, x ≠ y → b < |h x - h y|) :
    E.card < fractionalPackingOfWords_aux_count G := by
  have change (x : V) (hx : x ∈ E) :
      ∃ X : Finset V, fractionalPackingOfWords_aux_clip h X (h x) (h x) ∧ ∑ v ∈ X, g v ∉ A := by
    let U := univ.filter fun y ↦ h x < h y ∨ x < y
    have mem (y) : y ∈ U ↔ h x < h y ∨ x < y := by simp [U]
    have base : fractionalPackingOfWords_aux_clip h U (h x) (h x) := by
      refine ⟨⟨subset_univ _,fun y hy z _ le ↦ (mem z).mpr ?_⟩,fun y hy ↦ ?_,
        fun y hy ↦ (mem y).mpr (Or.inl (fractionalPackingOfWords_aux_above_mem.mp hy))⟩
      · exact ((mem y).mp hy).imp (·.trans_le (mono le)) (·.trans_le le)
      exact ((mem y).mp hy).elim (·.le) (fun l ↦ mono l.le)
    by_cases bad : ∑ v ∈ U, g v ∉ A
    · exact ⟨U,base,bad⟩
    refine ⟨insert x U,⟨⟨subset_univ _,?_⟩,?_,base.2.2.trans (subset_insert ..)⟩,?_⟩
    · intro y hy z hz le
      rcases mem_insert.mp hy with rfl|hy
      · exact le.eq_or_lt.elim (fun e ↦ mem_insert.mpr (Or.inl e.symm))
          (fun e ↦ mem_insert_of_mem ((mem _).mpr (Or.inr e)))
      exact mem_insert_of_mem (base.1.2 _ hy _ hz le)
    · intro y hy
      rcases mem_insert.mp hy with rfl|hy
      · exact le_rfl
      exact base.2.1 _ hy
    intro ha
    rw [sum_insert (by simp [mem] : x ∉ U)] at ha
    exact essential x hx (by simpa using A.sub_mem ha (not_not.mp bad))
  choose! X clip mark using change
  apply fractionalPackingOfWords_aux_disjoint closed E (fun x ↦ ∑ v ∈ X x, g v) mark
  intro S sub bound
  apply intervals S X h h bound (fun x hx ↦ ⟨le_rfl,clip x (sub hx)⟩)
  intro x hx y hy ne
  have far := apart x (sub hx) y (sub hy) ne
  rcases lt_abs.mp far with d|d
  · right; linarith
  left; linarith

private theorem fractionalPackingOfWords_aux_monotone {S : J → Finset V} {w u : J → ℝ}
    (up : ∀ j, fractionalPackingOfWords_aux_up univ (S j)) (nn : ∀ j, 0 ≤ w j)
    (box : ∀ j, w j / 2 ≤ u j ∧ u j ≤ w j) {x y : V} (xy : x ≤ y) :
    cutHeight S u x ≤ cutHeight S u y ∧
      cutDistance S w x y ≤ 2 * |cutHeight S u x - cutHeight S u y| := by
  have inc (i) (h : x ∈ S i) : y ∈ S i := (up i).2 x h y (mem_univ _) xy
  have le : cutHeight S u x ≤ cutHeight S u y := by
    apply sum_le_sum
    intro i _
    have hu : 0 ≤ u i := by linarith [nn i,box i]
    by_cases hx : x ∈ S i
    · simp [hx,inc _ hx]
    simp only [ite_eq_right hx]
    split <;> simp [hu]
  refine ⟨le,?_⟩
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr le),cutHeight,cutHeight,← sum_sub_distrib,mul_sum]
  apply sum_le_sum
  intro i _
  by_cases hx : x ∈ S i
  · simp [hx,inc _ hx]
  by_cases hy : y ∈ S i <;> simp [hx,hy]
  linarith [box i]

private theorem fractionalPackingOfWords_aux_net {S : J → Finset V} {w : J → ℝ}
    (closed : ∀ H : AddSubgroup G, (H : Set G) ⊆ D → H ≤ A)
    (up : ∀ j, fractionalPackingOfWords_aux_up univ (S j)) (nn : ∀ j, 0 ≤ w j)
    (intervals : ∀ u, (∀ j, w j / 2 ≤ u j ∧ u j ≤ w j) →
      fractionalPackingOfWords_aux_intervals g D (cutHeight S u) b)
    (hb : 0 ≤ b) {C : ℝ} (pos : 0 < C)
    (separate : ∀ E : Finset V, E.card ≤ fractionalPackingOfWords_aux_count G →
      ∃ u : J → ℝ, (∀ j, w j / 2 ≤ u j ∧ u j ≤ w j) ∧
        ∀ x ∈ E, ∀ y ∈ E, cutDistance S w x y ≤ C * |cutHeight S u x - cutHeight S u y|) :
    let r := C * (b+1)
    ∃ E : Finset V, E.card < fractionalPackingOfWords_aux_count G ∧
      (∀ x, g x ∉ A → ∃ y ∈ E, cutDistance S w x y ≤ r) := by
  intro r
  let F := univ.filter fun E : Finset V ↦ (∀ x ∈ E, g x ∉ A) ∧
    ∀ x ∈ E, ∀ y ∈ E, x ≠ y → r < cutDistance S w x y
  obtain ⟨E,he,maximal⟩ := F.exists_max_image card ⟨∅,by simp [F]⟩
  obtain ⟨_,ess,gap⟩ := mem_filter.mp he
  refine ⟨E,?_,?_⟩
  · by_contra! big
    obtain ⟨T,sub,sz⟩ := exists_subset_card_eq big
    obtain ⟨u,box,sep⟩ := separate T sz.le
    have small := fractionalPackingOfWords_aux_spacing (fun _ _ le ↦ (fractionalPackingOfWords_aux_monotone up nn box le).1)
      closed (intervals u box) T (fun x hx ↦ ess x (sub hx)) (by
        intro x hx y hy ne
        have gt := (gap x (sub hx) y (sub hy) ne).trans_le (sep x hx y hy)
        exact (show b < b+1 by linarith).trans (lt_of_mul_lt_mul_left gt pos.le))
    exact small.ne sz
  intro x hx
  by_contra! far
  have ne : x ∉ E := fun he ↦ by
    have rpos : 0 < r := by unfold r; positivity
    have := far x he
    rw [CutSystem.dist_self] at this; linarith
  have join : insert x E ∈ F := by
    refine mem_filter.mpr ⟨mem_univ _,fun y hy ↦ ?_,?_⟩
    · rcases mem_insert.mp hy with rfl|hy
      · exact hx
      exact ess y hy
    intro y hy z hz diff
    rcases mem_insert.mp hy with e|hy <;> rcases mem_insert.mp hz with f|hz
    · exact (diff (e.trans f.symm)).elim
    · rw [e]; exact far z hz
    · rw [f,CutSystem.dist_comm]; exact far y hy
    exact gap y hy z hz diff
  have h := maximal _ join
  rw [card_insert_of_notMem ne] at h
  omega

omit [PartialOrder V] [Fintype V] [Fintype G] in
private theorem fractionalPackingOfWords_aux_splitSum (X W : Finset V) (g : V → G) :
    ∑ x ∈ X \ W, g x + ∑ x ∈ X ∩ W, g x = ∑ x ∈ X, g x := by
  have e : X \ (X ∩ W) = X \ W := by ext; simp
  rw [← e,sum_sdiff inter_subset_left]

omit [Fintype G] [PartialOrder V] in
private theorem fractionalPackingOfWords_aux_markedStrip {L R : V → ℝ} {T : ℝ}
    (bound : ∀ x, R x - L x ≤ T)
    (E X : Finset V)
    (cover : ∀ x ∈ X, g x ∉ A → ∃ y ∈ E, x ∈ fractionalPackingOfWords_aux_strip h (L y) (R y))
    (mark : ∑ x ∈ X, g x ∉ A) :
    ∃ i ∈ E, ∃ j ∈ E, R j - L i ≤ T ∧ (∑ x ∈ X ∩ fractionalPackingOfWords_aux_strip h (L i) (R j), g x) ∉ A := by
  induction E using Finset.induction_on generalizing X with
  | empty =>
    exact (mark (A.sum_mem fun x hx ↦ Classical.byContradiction fun ha ↦
      by simpa using cover x hx ha)).elim
  | @insert e E he ih =>
    let W := fractionalPackingOfWords_aux_strip h (L e) (R e)
    by_cases localMark : ∑ x ∈ X ∩ W, g x ∉ A
    · exact ⟨e,mem_insert_self ..,e,mem_insert_self ..,bound e,localMark⟩
    have mark' : ∑ x ∈ X \ W, g x ∉ A := by
      intro h
      exact mark (by simpa only [fractionalPackingOfWords_aux_splitSum] using A.add_mem h (not_not.mp localMark))
    have cover' (x) (hx : x ∈ X \ W) (ha : g x ∉ A) :
        ∃ y ∈ E, x ∈ fractionalPackingOfWords_aux_strip h (L y) (R y) := by
      obtain ⟨y,hy,xy⟩ := cover x (mem_sdiff.mp hx).1 ha
      exact ⟨y,(mem_insert.mp hy).resolve_left fun eq ↦ (mem_sdiff.mp hx).2 (by rw [eq] at xy; exact xy),xy⟩
    obtain ⟨i,hi,j,hj,le,bad⟩ := ih _ cover' mark'
    let U := fractionalPackingOfWords_aux_strip h (L i) (R j)
    by_cases m : ∑ x ∈ X ∩ U, g x ∉ A
    · exact ⟨i,mem_insert_of_mem hi,j,mem_insert_of_mem hj,le,m⟩
    let i' := if L e ≤ L i then i else e
    let j' := if R j ≤ R e then j else e
    have li : L i' = max (L e) (L i) := by unfold i'; split <;> simp [max_def, *]
    have rj : R j' = min (R j) (R e) := by unfold j'; split <;> simp [min_def, *]
    have ie : i' ∈ insert e E := by unfold i'; split <;> simp [hi]
    have je : j' ∈ insert e E := by unfold j'; split <;> simp [hj]
    refine ⟨i',ie,j',je,?_,?_⟩
    · rw [li,rj]
      exact (sub_le_sub (min_le_left _ _) (le_max_right _ _)).trans le
    have eq : X ∩ fractionalPackingOfWords_aux_strip h (L i') (R j') = X ∩ U ∩ W := by
      ext x
      simp only [mem_inter,U,W,fractionalPackingOfWords_aux_strip_mem,li,rj,max_lt_iff,le_min_iff]
      tauto
    rw [eq]
    intro hin
    apply bad
    have eq' : (X \ W) ∩ U = (X ∩ U) \ W := by ext; simp; tauto
    rw [eq']
    have sub := A.sub_mem (not_not.mp m) hin
    rw [← fractionalPackingOfWords_aux_splitSum (X ∩ U) W g] at sub
    simpa using sub

omit [Fintype G] in
private theorem fractionalPackingOfWords_aux_proximity {S : J → Finset V} {w u : J → ℝ}
    (up : ∀ j, fractionalPackingOfWords_aux_up univ (S j)) (nn : ∀ j, 0 ≤ w j)
    (box : ∀ j, w j / 2 ≤ u j ∧ u j ≤ w j)
    {C r T : ℝ} (pos : 0 < C) (E : Finset V)
    (cover : ∀ x, g x ∉ A → ∃ y ∈ E, cutDistance S w x y ≤ r)
    (gap : ∀ x ∈ E, ∀ y ∈ E, cutDistance S w x y ≤ C * |cutHeight S u x - cutHeight S u y|)
    {l t : ℝ} (lt : t - l ≤ T)
    {x y a b : V} (hx : x ∈ fractionalPackingOfWords_aux_strip (cutHeight S u) l t)
    (hy : y ∈ fractionalPackingOfWords_aux_strip (cutHeight S u) l t)
    (ha : a ∈ fractionalPackingOfWords_aux_strip (cutHeight S u) l t) (ea : g a ∉ A) (ax : a ≤ x)
    (hb : b ∈ fractionalPackingOfWords_aux_strip (cutHeight S u) l t) (eb : g b ∉ A) (yb : y ≤ b) :
    cutDistance S w x y ≤ 4*T + 2*r + C*(2*r+T) := by
  obtain ⟨p,hp,ap⟩ := cover a ea
  obtain ⟨q,hq,bq⟩ := cover b eb
  have pa := abs_le.mp ((dist_height nn box a p).trans ap)
  have qb := abs_le.mp ((dist_height nn box b q).trans bq)
  have x' := fractionalPackingOfWords_aux_strip_mem.mp hx
  have y' := fractionalPackingOfWords_aux_strip_mem.mp hy
  have a' := fractionalPackingOfWords_aux_strip_mem.mp ha
  have b' := fractionalPackingOfWords_aux_strip_mem.mp hb
  have diff : |cutHeight S u p - cutHeight S u q| ≤ 2*r+T :=
    abs_le.mpr (by constructor <;> linarith)
  have pq := (gap p hp q hq).trans (mul_le_mul_of_nonneg_left diff pos.le)
  have ca := (fractionalPackingOfWords_aux_monotone up nn box ax).2
  have cb := (fractionalPackingOfWords_aux_monotone up nn box yb).2
  rw [CutSystem.dist_comm a x,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (fractionalPackingOfWords_aux_monotone up nn box ax).1)] at ca
  rw [CutSystem.dist_comm y b,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (fractionalPackingOfWords_aux_monotone up nn box yb).1)] at cb
  rw [CutSystem.dist_comm b q] at bq
  linarith [CutSystem.dist_triangle (S := S) nn x a y,CutSystem.dist_triangle (S := S) nn a p y,
    CutSystem.dist_triangle (S := S) nn p q y,CutSystem.dist_triangle (S := S) nn q b y]

private theorem fractionalPackingOfWords_aux_stripBudget {S : J → Finset V} {w u : J → ℝ}
    (closed : ∀ H : AddSubgroup G, (H : Set G) ⊆ D → H ≤ A)
    (up : ∀ j, fractionalPackingOfWords_aux_up univ (S j)) (nn : ∀ j, 0 ≤ w j)
    (box : ∀ j, w j / 2 ≤ u j ∧ u j ≤ w j)
    {C r T : ℝ} (pos : 0 < C) (pr : 0 < r) (pt : 0 < T) (E : Finset V)
    (cover : ∀ x, g x ∉ A → ∃ y ∈ E, cutDistance S w x y ≤ r)
    (gap : ∀ x ∈ E, ∀ y ∈ E, cutDistance S w x y ≤ C * |cutHeight S u x - cutHeight S u y|)
    {l t : ℝ} (lo : fractionalPackingOfWords_aux_safe g D A (cutHeight S u) l false)
    (hi : fractionalPackingOfWords_aux_safe g D A (cutHeight S u) t true) (lt : t - l ≤ T) :
    (∑ j with ∑ x ∈ S j ∩ fractionalPackingOfWords_aux_strip (cutHeight S u) l t, g x ∉ A, w j) ≤
      fractionalPackingOfWords_aux_count G * (4*T + 2*r + C*(2*r+T)) := by
  let W := fractionalPackingOfWords_aux_strip (cutHeight S u) l t
  by_cases le : l ≤ t
  case neg =>
    have empty : fractionalPackingOfWords_aux_strip (cutHeight S u) l t = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun _ hx ↦
        le ((fractionalPackingOfWords_aux_strip_mem.mp hx).1.le.trans (fractionalPackingOfWords_aux_strip_mem.mp hx).2)
    simp [empty]
    positivity
  obtain ⟨P,Q,pc,qc,pu,qu,hit⟩ := fractionalPackingOfWords_aux_stripPins
    (fun _ _ h ↦ (fractionalPackingOfWords_aux_monotone up nn box h).1) closed lo hi le
  let L := 4*T + 2*r + C*(2*r+T)
  let cost (j : J) (p : V × V) := if p.1 ∈ S j ↔ p.2 ∈ S j then 0 else w j
  have nonneg (j p) : 0 ≤ cost j p := by unfold cost; split <;> simp [nn]
  rw [sum_filter]
  calc
    _ ≤ ∑ j, ∑ p ∈ P ×ˢ Q, cost j p := by
      apply sum_le_sum
      intro j _
      split
      · rename_i bad
        have up' : fractionalPackingOfWords_aux_up W (S j ∩ W) :=
          ⟨inter_subset_right,fun x hx y hy xy ↦ mem_inter.mpr
            ⟨(up j).2 x (mem_inter.mp hx).1 y (mem_univ _) xy,hy⟩⟩
        obtain ⟨⟨x,hp,hx⟩,y,hq,hy⟩ := hit _ up' bad
        have ymiss : y ∉ S j := fun h ↦ hy (mem_inter.mpr ⟨h,(qu _ hq).1⟩)
        have eq : cost j (x,y) = w j := ite_eq_right (fun iff ↦ ymiss (iff.mp (mem_inter.mp hx).1))
        exact eq.symm.trans_le (single_le_sum (fun p _ ↦ nonneg j p) (mem_product.mpr ⟨hp,hq⟩))
      exact sum_nonneg fun p _ ↦ nonneg _ _
    _ ≤ ∑ _p ∈ P ×ˢ Q, L := by
      rw [sum_comm]
      refine sum_le_sum ?_
      rintro ⟨x,y⟩ h
      obtain ⟨hx,a,ha,ea,ax⟩ := pu x (mem_product.mp h).1
      obtain ⟨hy,b,hb,eb,yb⟩ := qu y (mem_product.mp h).2
      exact fractionalPackingOfWords_aux_proximity up nn box pos E cover gap lt hx hy ha ea ax hb eb yb
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,card_product]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.mul_le_mul pc.le qc.le))
        (by unfold L; positivity)

private theorem fractionalPackingOfWords_aux_upsetBound (A : AddSubgroup G) (D : Set G)
    (closed : ∀ H : AddSubgroup G, (H : Set G) ⊆ D → H ≤ A)
    (b : ℝ) (hb : 0 ≤ b) :
    ∃ M : ℝ, ∀ {V J : Type} [PartialOrder V] [Fintype V] [Fintype J]
      (g : V → G) (S : J → Finset V) (w : J → ℝ),
      (∀ j, fractionalPackingOfWords_aux_up univ (S j)) → (∀ j, 0 ≤ w j) → (∀ j, ∑ x ∈ S j, g x ∉ A) →
      (∀ u, (∀ j, w j / 2 ≤ u j ∧ u j ≤ w j) → fractionalPackingOfWords_aux_intervals g D (cutHeight S u) b) →
      ∑ j, w j ≤ M := by
  obtain ⟨C,pos,separate⟩ := heightSeparation (fractionalPackingOfWords_aux_count G)
  let r := C * (b+1)
  let T := 2 * (r + 1 + fractionalPackingOfWords_aux_count G * (b+1))
  let L := fractionalPackingOfWords_aux_count G * (4*T + 2*r + C*(2*r+T))
  have pr : 0 < r := by unfold r; positivity
  have pt : 0 < T := by unfold T; positivity
  have pl : 0 ≤ L := by unfold L; positivity
  refine ⟨((fractionalPackingOfWords_aux_count G * fractionalPackingOfWords_aux_count G : ℕ) : ℝ)*L,?_⟩
  intro V J _ _ _ g S w up nn mark intervals
  obtain ⟨E,small,cover⟩ := fractionalPackingOfWords_aux_net closed up nn intervals hb pos (separate S w nn)
  obtain ⟨u,box,gap⟩ := separate S w nn E small.le
  let h := cutHeight S u
  have mono : Monotone h := fun _ _ le ↦ (fractionalPackingOfWords_aux_monotone up nn box le).1
  choose l lo left ll using fun x ↦ fractionalPackingOfWords_aux_threshold mono hb (intervals u box) closed
    (h x - r - 1) false
  choose t hi right tt using fun x ↦ fractionalPackingOfWords_aux_threshold mono hb (intervals u box) closed
    (h x + r + 1) true
  have len (x) : t x - l x ≤ T := by
    unfold T
    linarith [abs_le.mp (tt x),abs_le.mp (ll x)]
  let hit (p : V × V) (j : J) := t p.2 - l p.1 ≤ T ∧
    ∑ x ∈ S j ∩ fractionalPackingOfWords_aux_strip h (l p.1) (t p.2), g x ∉ A
  have load (p : V × V) : ∑ j with hit p j, w j ≤ L := by
    by_cases short : t p.2 - l p.1 ≤ T
    · simp only [hit,short,true_and]
      exact fractionalPackingOfWords_aux_stripBudget closed up nn box pos pr pt E cover gap (lo _) (hi _) short
    simp only [hit,short,false_and,filter_false,sum_empty]
    exact pl
  refine (fractionalPackingOfWords_aux_cover (B := L) nn hit (fun p ↦ by convert! load p using 3) (E ×ˢ E) ?_).trans (mul_le_mul_of_nonneg_right ?_ pl)
  · intro j
    have there (x) (_ : x ∈ S j) (ess : g x ∉ A) : ∃ y ∈ E, x ∈ fractionalPackingOfWords_aux_strip h (l y) (t y) := by
      obtain ⟨y,hy,dist⟩ := cover x ess
      have near : |h x - h y| ≤ r := (dist_height nn box x y).trans dist
      have lo : l y ≤ h y - r - 1 := left y
      have hi : h y + r + 1 ≤ t y := right y
      exact ⟨y,hy,fractionalPackingOfWords_aux_strip_mem.mpr (by constructor <;> linarith [abs_le.mp near])⟩
    obtain ⟨x,hx,y,hy,le,bad⟩ := fractionalPackingOfWords_aux_markedStrip len E (S j) there (mark j)
    exact ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,le,bad⟩
  rw [card_product]
  exact Nat.cast_le.mpr (Nat.mul_le_mul small.le small.le)

end Strips

section BitPaths

open Finset

variable {J : Type} [Fintype J] [AddCommGroup G]

private def fractionalPackingOfWords_aux_point (j : J) : Finset (Finset J) := univ.filter fun U ↦ j ∈ U

private theorem fractionalPackingOfWords_aux_point_up (j : J) : fractionalPackingOfWords_aux_up univ (fractionalPackingOfWords_aux_point j) := by
  refine ⟨subset_univ _,fun X hx Y _ le ↦ mem_filter.mpr ⟨mem_univ _,?_⟩⟩
  exact le (mem_filter.mp hx).2

private def fractionalPackingOfWords_aux_bit {V : Type} (Z : Finset V) (X : V) : ℤ := if X ∈ Z then 1 else 0

private theorem fractionalPackingOfWords_aux_point_bit (j : J) (U : Finset J) :
    fractionalPackingOfWords_aux_bit (fractionalPackingOfWords_aux_point j) U = if j ∈ U then 1 else 0 := by simp [fractionalPackingOfWords_aux_bit,fractionalPackingOfWords_aux_point]

private def fractionalPackingOfWords_aux_price (X Y : Finset J) (a : G) : Finset J → G :=
  Pi.single Y a - Pi.single X a

omit [Fintype J] in
private theorem fractionalPackingOfWords_aux_priceSum (Z : Finset (Finset J)) (X Y : Finset J) (a : G) :
    ∑ s ∈ Z, fractionalPackingOfWords_aux_price X Y a s = (fractionalPackingOfWords_aux_bit Z Y - fractionalPackingOfWords_aux_bit Z X) • a := by
  simp [fractionalPackingOfWords_aux_price,Pi.single_apply,sum_sub_distrib,fractionalPackingOfWords_aux_bit,sub_smul,ite_smul]

/-- A one-directional menu is encoded by a monotone path. Splitting
a step with repeated price into several steps preserves every cut label. -/
private theorem fractionalPackingOfWords_aux_chain (M : ℤ → Set G) (zero : M 0 = {0}) (c : J → G)
    (X Y : Finset J) (sub : X ⊆ Y) (ok : ∀ j ∈ Y, j ∉ X → c j ∈ M 1) :
    ∃ g : Finset J → G,
      (∀ Z, fractionalPackingOfWords_aux_up univ Z → ∑ v ∈ Z, g v ∈ M (fractionalPackingOfWords_aux_bit Z Y - fractionalPackingOfWords_aux_bit Z X)) ∧
      ∀ j, ∑ v ∈ fractionalPackingOfWords_aux_point j, g v = (fractionalPackingOfWords_aux_bit (fractionalPackingOfWords_aux_point j) Y - fractionalPackingOfWords_aux_bit (fractionalPackingOfWords_aux_point j) X) • c j := by
  induction Y using Finset.strongInductionOn with
  | _ Y ih =>
    by_cases eq : X = Y
    · subst Y; exact ⟨0,by simp [zero],by simp⟩
    obtain ⟨j,yj,xj⟩ := exists_of_ssubset (show X ⊂ Y from ⟨sub,fun h ↦ eq (Subset.antisymm sub h)⟩)
    let U := Y.erase j
    have su : X ⊆ U := subset_erase.mpr ⟨sub,xj⟩
    obtain ⟨g,hg,pg⟩ := ih U (erase_ssubset yj) su
      (fun k hk ↦ ok _ (mem_of_mem_erase hk))
    refine ⟨g + fractionalPackingOfWords_aux_price U Y (c j),fun Z up ↦ ?_,fun k ↦ ?_⟩
    · simp only [Pi.add_apply,sum_add_distrib,fractionalPackingOfWords_aux_priceSum]
      have r := hg Z up
      by_cases xu : U ∈ Z
      · have yy := up.2 _ xu Y (mem_univ _) (erase_subset ..)
        simpa [fractionalPackingOfWords_aux_bit,yy,xu] using r
      have xx : X ∉ Z := fun e ↦ xu (up.2 _ e U (mem_univ _) su)
      have h : ∑ v ∈ Z, g v = 0 := by simpa [fractionalPackingOfWords_aux_bit,xu,xx,zero] using r
      by_cases yy : Y ∈ Z
      · simpa [h,fractionalPackingOfWords_aux_bit,yy,xu,xx] using ok j yj xj
      simp [h,fractionalPackingOfWords_aux_bit,yy,xu,xx,zero]
    simp only [Pi.add_apply,sum_add_distrib,fractionalPackingOfWords_aux_priceSum,pg]
    by_cases e : k = j
    · subst k
      rw [← add_smul]
      congr 1
      abel
    simp [fractionalPackingOfWords_aux_point_bit,U,e]

private theorem fractionalPackingOfWords_aux_pair (M : ℤ → Set G) (zero : M 0 = {0})
    (cancel : ∀ a ∈ M 1, ∀ b ∈ M (-1), a + b = 0)
    (X Y : Finset J) (c : J → G)
    (ok : ∀ j, c j ∈ M (fractionalPackingOfWords_aux_bit (fractionalPackingOfWords_aux_point j) Y - fractionalPackingOfWords_aux_bit (fractionalPackingOfWords_aux_point j) X)) :
    ∃ g : Finset J → G,
      (∀ Z, fractionalPackingOfWords_aux_up univ Z → ∑ v ∈ Z, g v ∈ M (fractionalPackingOfWords_aux_bit Z Y - fractionalPackingOfWords_aux_bit Z X)) ∧
      ∀ j, ∑ v ∈ fractionalPackingOfWords_aux_point j, g v = c j := by
  have eq (j) (h : j ∈ X ↔ j ∈ Y) : c j = 0 := by
    simpa [fractionalPackingOfWords_aux_point_bit,h,zero] using ok j
  have pos (j) (y : j ∈ Y) (x : j ∉ X) : c j ∈ M 1 := by
    simpa [fractionalPackingOfWords_aux_point_bit,x,y] using ok j
  have neg (j) (x : j ∈ X) (y : j ∉ Y) : c j ∈ M (-1) := by
    simpa [fractionalPackingOfWords_aux_point_bit,x,y] using ok j
  by_cases xy : X ⊆ Y
  · obtain ⟨g,valid,read⟩ := fractionalPackingOfWords_aux_chain M zero c X Y xy pos
    refine ⟨g,valid,fun j ↦ ?_⟩
    rw [read]
    by_cases x : j ∈ X
    · simp [eq j (iff_of_true x (xy x))]
    by_cases y : j ∈ Y
    · simp [fractionalPackingOfWords_aux_point_bit,x,y]
    simp [eq j (iff_of_false x y)]
  by_cases yx : Y ⊆ X
  · obtain ⟨g,valid,read⟩ := fractionalPackingOfWords_aux_chain (fun z ↦ M (-z)) (by simpa) c Y X yx neg
    refine ⟨g,fun Z up ↦ by simpa using valid Z up,fun j ↦ ?_⟩
    rw [read]
    by_cases y : j ∈ Y
    · simp [eq j (iff_of_true (yx y) y)]
    by_cases x : j ∈ X
    · simp [fractionalPackingOfWords_aux_point_bit,x,y]
    simp [eq j (iff_of_false x y)]
  obtain ⟨i,ix,iy⟩ := not_subset.mp xy
  obtain ⟨k,ky,kx⟩ := not_subset.mp yx
  have a := pos k ky kx
  have b := neg i ix iy
  have e := eq_neg_of_add_eq_zero_left (cancel _ a _ b)
  refine ⟨fractionalPackingOfWords_aux_price X Y (c k),fun Z _ ↦ ?_,fun j ↦ ?_⟩
  · rw [fractionalPackingOfWords_aux_priceSum]
    by_cases x : X ∈ Z <;> by_cases y : Y ∈ Z <;> simp [fractionalPackingOfWords_aux_bit,x,y,zero]
    · simpa [e] using b
    exact a
  rw [fractionalPackingOfWords_aux_priceSum]
  by_cases x : j ∈ X <;> by_cases y : j ∈ Y
  · simp [fractionalPackingOfWords_aux_point_bit,x,y,eq j (iff_of_true x y)]
  · simpa [fractionalPackingOfWords_aux_point_bit,x,y] using (eq_neg_of_add_eq_zero_right (cancel _ a _ (neg j x y))).symm
  · simpa [fractionalPackingOfWords_aux_point_bit,x,y] using e.trans (eq_neg_of_add_eq_zero_left (cancel _ (pos j y x) _ b)).symm
  simp [fractionalPackingOfWords_aux_point_bit,x,y,eq j (iff_of_false x y)]

end BitPaths

section StarCuts

open Finset StableBoxApp
open private coupleHighRequests_aux_bound from
  GroupOptimization.DeltaModularIP.StableSetsSplittingAndBoxOptimization

variable {a d v : ℕ} {I J : Type} {P : fractionalPackingOfWords_aux_board I a G}

private def fractionalPackingOfWords_aux_diff (ε : ℤ) : (Fin d → ℤ) →+ (Fin d → ℤ) where
  toFun := fractionalPackingOfWords_aux_delta ε
  map_zero' := by ext; simp [fractionalPackingOfWords_aux_delta]
  map_add' := by
    intro x y; ext i
    simp only [fractionalPackingOfWords_aux_delta,Pi.add_apply]
    split <;> ring

private theorem fractionalPackingOfWords_aux_diff_apply (ε : ℤ) (z : Fin d → ℤ) (q) :
    fractionalPackingOfWords_aux_diff ε z q = fractionalPackingOfWords_aux_delta ε z q := rfl

private def fractionalPackingOfWords_aux_tension (U : Polyhedra.Digraph v a) (p : Fin v → ℤ) (q : Fin a) :=
  p (U.head q) - p (U.tail q)

/-- A triple is read from its neighbours. Subtracting any common
potential at its center has no effect on the cyclic differences. -/
private theorem fractionalPackingOfWords_aux_star (P : fractionalPackingOfWords_aux_board I a G) (U : Polyhedra.Digraph v a) (base : Fin v)
    (tri : ∀ D, fractionalPackingOfWords_aux_triangle P D → DirectedStar U D) (i : I) :
    ∃ (ε : ℤ) (u : Fin v) (f : Fin (P.d i) → Fin v), (ε = 1 ∨ ε = -1) ∧
      ∀ p : Fin v → ℤ, ∀ z : ℤ, (P.d i = 1 → z = p u) →
        fractionalPackingOfWords_aux_read P i (fractionalPackingOfWords_aux_tension U p) = fractionalPackingOfWords_aux_diff ε (fun q ↦ p (f q) - z) := by
  obtain ⟨s,hs,sign⟩ := P.uniform i
  rcases P.arity i with hd|hd|hd
  · exact ⟨s,base,fun _ ↦ base,hs,fun _ _ _ ↦ funext fun q ↦ by have := q.isLt; omega⟩
  · let q : Fin (P.d i) := ⟨0,by omega⟩
    refine ⟨s,U.tail (P.col i q),U.head ∘ P.col i,hs,fun p z eq ↦ ?_⟩
    rw [fractionalPackingOfWords_aux_readEq _ _ sign,eq hd]
    funext r
    have : r = q := by omega
    subst r
    rw [fractionalPackingOfWords_aux_diff_apply]
    simp [fractionalPackingOfWords_aux_delta,hd,fractionalPackingOfWords_aux_tension]
  obtain ⟨_,u,_,dir⟩ := tri _ ⟨i,hd,rfl⟩
  rcases dir with tail|head
  · refine ⟨s,u,U.head ∘ P.col i,hs,fun p z _ ↦ ?_⟩
    have eq (q) := tail _ (Set.mem_range_self (f := P.col i) q)
    rw [fractionalPackingOfWords_aux_readEq _ _ sign]
    funext q
    rw [fractionalPackingOfWords_aux_diff_apply]
    simp [fractionalPackingOfWords_aux_delta,show P.d i ≠ 1 by omega,fractionalPackingOfWords_aux_tension,eq]
  refine ⟨-s,u,U.tail ∘ P.col i,by omega,fun p z _ ↦ ?_⟩
  have eq (q) := head _ (Set.mem_range_self (f := P.col i) q)
  rw [fractionalPackingOfWords_aux_readEq _ _ sign]
  funext q
  rw [fractionalPackingOfWords_aux_diff_apply]
  simp [fractionalPackingOfWords_aux_delta,show P.d i ≠ 1 by omega,fractionalPackingOfWords_aux_tension,eq]
  ring

private theorem fractionalPackingOfWords_aux_cutLevel (arity : d = 0 ∨ d = 1 ∨ d = 3)
    (ε : ℤ) (sign : ε = 1 ∨ ε = -1) (w : Fin d → ℤ) (b : ℤ)
    (small : ∀ q, |fractionalPackingOfWords_aux_delta ε (fun i ↦ w i - b) q| ≤ 1) :
    ∃ t : ℤ, ∀ u : ℤ, fractionalPackingOfWords_aux_delta ε (fun i ↦
      (if u ≤ w i then 1 else 0) - (if u ≤ b then 1 else 0)) =
        if t = u then fractionalPackingOfWords_aux_delta ε (fun i ↦ w i - b) else 0 := by
  rcases arity with rfl|rfl|rfl
  · exact ⟨0,fun _ ↦ funext fun i ↦ Fin.elim0 i⟩
  · have le : |w 0 - b| ≤ 1 := by
      rcases sign with rfl|rfl
      · simpa [fractionalPackingOfWords_aux_delta] using small 0
      rw [abs_sub_comm]; simpa [fractionalPackingOfWords_aux_delta] using small 0
    refine ⟨max (w 0) b,fun u ↦ ?_⟩
    funext i
    rw [Subsingleton.elim i 0]
    simp only [fractionalPackingOfWords_aux_delta,ite_true,ite_apply,Pi.zero_apply]
    have := abs_le.mp le
    rcases sign with rfl|rfl <;> split_ifs <;> omega
  have spread (q : Fin 3) :
      -1 ≤ w (SignedGraph.next (SignedGraph.next q)) - w q ∧
      w (SignedGraph.next (SignedGraph.next q)) - w q ≤ 1 := by
    apply abs_le.mp
    rcases sign with rfl|rfl
    · simpa [fractionalPackingOfWords_aux_delta] using small q
    rw [abs_sub_comm]; simpa [fractionalPackingOfWords_aux_delta] using small q
  have lo (i j : Fin 3) : w i - w j ≤ 1 := by
    have a : -1 ≤ w 2 - w 0 ∧ w 2 - w 0 ≤ 1 := spread 0
    have b : -1 ≤ w 0 - w 1 ∧ w 0 - w 1 ≤ 1 := spread 1
    have c : -1 ≤ w 1 - w 2 ∧ w 1 - w 2 ≤ 1 := spread 2
    fin_cases i <;> fin_cases j <;> simp <;> omega
  obtain ⟨j,_,top⟩ := univ.exists_max_image w ⟨0,mem_univ _⟩
  refine ⟨w j,fun u ↦ ?_⟩
  funext i
  have edge (q) : (if u ≤ w q then (1 : ℤ) else 0) - (if u ≤ w i then 1 else 0) =
      if w j = u then w q - w i else 0 := by
    have := lo j q
    have := lo j i
    have := top q (mem_univ _)
    have := top i (mem_univ _)
    split_ifs <;> omega
  simp only [fractionalPackingOfWords_aux_delta,ite_eq_right (by decide : (3 : ℕ) ≠ 1),sub_sub_sub_cancel_right,
    edge,ite_apply,Pi.zero_apply]
  split <;> simp

variable [Fintype I] [AddCommGroup G] {K : (Fin a → ℤ) → Prop}
  {D : Set G} {A : AddSubgroup G} {N : ℕ} {U : Polyhedra.Digraph v a}

private theorem fractionalPackingOfWords_aux_selectCut (rules : fractionalPackingOfWords_aux_rules P K N D)
    (base : Fin v) (tri : ∀ D, fractionalPackingOfWords_aux_triangle P D → DirectedStar U D)
    {p : Fin v → ℤ} {c : I → G} (mem : ∀ i, c i ∈ P.menu i (fractionalPackingOfWords_aux_read P i (fractionalPackingOfWords_aux_tension U p)))
    (mark : ∑ i, c i ∉ A) :
    ∃ (q : Fin v → ℤ) (b : I → G), Binary q ∧
      (∀ i, b i ∈ P.menu i (fractionalPackingOfWords_aux_read P i (fractionalPackingOfWords_aux_tension U q))) ∧ (∑ i, b i ∉ A) ∧
      ∀ i, fractionalPackingOfWords_aux_read P i (fractionalPackingOfWords_aux_tension U q) ≠ 0 →
        fractionalPackingOfWords_aux_read P i (fractionalPackingOfWords_aux_tension U q) = fractionalPackingOfWords_aux_read P i (fractionalPackingOfWords_aux_tension U p) := by
  let y := fun (u : ℤ) (j : Fin v) ↦ if u ≤ p j then (1 : ℤ) else 0
  have thresh (i : I) : ∃ t : ℤ, ∀ u, fractionalPackingOfWords_aux_read P i (fractionalPackingOfWords_aux_tension U (y u)) =
      if t = u then fractionalPackingOfWords_aux_read P i (fractionalPackingOfWords_aux_tension U p) else 0 := by
    obtain ⟨ε,b,f,s,eq⟩ := fractionalPackingOfWords_aux_star P U base tri i
    have small := coupleHighRequests_aux_bound (rules.root _ _ _ (mem i))
    rw [eq p (p b) (fun _ ↦ rfl)] at small
    obtain ⟨t,ht⟩ := fractionalPackingOfWords_aux_cutLevel (P.arity i) ε s (p ∘ f) (p b) small
    refine ⟨t,fun u ↦ ?_⟩
    rw [eq p (p b) (fun _ ↦ rfl),eq (y u) (y u b) (fun _ ↦ rfl)]
    exact ht u
  choose t ht using thresh
  have sub (i) (_ : i ∈ univ) : t i ∈ univ.image t := mem_image_of_mem _ (mem_univ i)
  rw [← sum_fiberwise_of_maps_to sub] at mark
  obtain ⟨r,_,bad⟩ := show ∃ r ∈ univ.image t, ∑ i with t i = r, c i ∉ A from by
    by_contra! h
    exact mark (A.sum_mem h)
  refine ⟨y r,fun i ↦ if t i = r then c i else 0,fun i ↦ ?_,fun i ↦ ?_,?_,fun i h ↦ ?_⟩
  · unfold y; split <;> simp
  · dsimp only
    rw [ht]
    split
    · exact mem i
    rw [rules.zero]; rfl
  · rwa [← sum_filter]
  rw [ht] at h ⊢
  exact ite_eq_left (by by_contra e; exact h (ite_eq_right e))

private theorem fractionalPackingOfWords_aux_majority {d : ℕ} (arity : d = 0 ∨ d = 1 ∨ d = 3)
    (x : Fin d → ℤ) (bits : Binary x) (b : ℤ) :
    ∃ z : ℤ, (d = 1 → z = b) ∧ (d ≠ 1 → z = 0 ∨ z = 1) ∧
      ∀ i j, x i ≠ z → x j ≠ z → i = j := by
  rcases arity with rfl|rfl|rfl
  · exact ⟨0,by simp,by simp,fun i ↦ Fin.elim0 i⟩
  · exact ⟨b,fun _ ↦ rfl,by simp,fun i j _ _ ↦ Subsingleton.elim _ _⟩
  let z := if x 0 + x 1 + x 2 ≥ 2 then (1 : ℤ) else 0
  refine ⟨z,by simp,by unfold z; split <;> simp,fun i j ↦ ?_⟩
  have := bits 0
  have := bits 1
  have := bits 2
  fin_cases i <;> fin_cases j <;> simp [z] <;> split_ifs <;> omega

private def fractionalPackingOfWords_aux_leg (ε : ℤ) (q : Fin d) (s : ℤ) : Fin d → ℤ :=
  fractionalPackingOfWords_aux_diff ε (Pi.single q s)

private theorem fractionalPackingOfWords_aux_legs (ε : ℤ) (t : Fin d → ℤ) :
    ∑ q, fractionalPackingOfWords_aux_leg ε q (t q) = fractionalPackingOfWords_aux_diff ε t := by
  unfold fractionalPackingOfWords_aux_leg
  rw [← map_sum]
  congr 1
  ext i
  simp [Finset.sum_apply,Pi.single_apply]

private theorem fractionalPackingOfWords_aux_legZero (ε : ℤ) (q : Fin d) : fractionalPackingOfWords_aux_leg ε q 0 = 0 := by
  simp [fractionalPackingOfWords_aux_leg]

private theorem fractionalPackingOfWords_aux_legSum (arity : d = 0 ∨ d = 1 ∨ d = 3)
    {ε : ℤ} (s : ε = 1 ∨ ε = -1) (x : Fin d → ℤ) (bits : Binary x) {b : ℤ}
    (bit : b = 0 ∨ b = 1) (Q : Finset (Fin d)) :
    let t := ∑ q ∈ Q, fractionalPackingOfWords_aux_leg ε q (x q - b)
    t = 0 ∨ IsRoot t := by
  let z := fun q ↦ if q ∈ Q then x q - b else 0
  have eq : ∑ q ∈ Q, fractionalPackingOfWords_aux_leg ε q (x q - b) = fractionalPackingOfWords_aux_diff ε z := by
    unfold fractionalPackingOfWords_aux_leg
    rw [← map_sum]
    congr 1
    ext i
    simp [Finset.sum_apply,Pi.single_apply,z]
  intro t
  have bound (i) : 0 ≤ z i + b ∧ z i + b ≤ 1 := by
    have := bits i
    unfold z; split <;> omega
  unfold t
  rw [eq]
  refine or_iff_not_imp_left.mpr (fractionalPackingOfWords_aux_root arity ?_ ?_)
  · intro i
    change |fractionalPackingOfWords_aux_delta ε z i| ≤ 1
    have := bound i
    have := bound (SignedGraph.next (SignedGraph.next i))
    unfold fractionalPackingOfWords_aux_delta
    rcases s with rfl|rfl <;> split <;> rw [abs_le] <;> omega
  intro hd
  subst d
  rw [Fin.sum_univ_three]
  change ε * (z 2 - z 0) + ε * (z 0 - z 1) + ε * (z 1 - z 2) = 0
  ring

variable [Fintype J]

private def fractionalPackingOfWords_aux_event (p : J → ℤ) := univ.filter fun j ↦ p j = 1

private theorem fractionalPackingOfWords_aux_event_bit {p : J → ℤ} (bit : Binary p) (j : J) :
    fractionalPackingOfWords_aux_bit (fractionalPackingOfWords_aux_point j) (fractionalPackingOfWords_aux_event p) = p j := by
  rcases bit j with h|h <;> simp [fractionalPackingOfWords_aux_point_bit,fractionalPackingOfWords_aux_event,h]

private def fractionalPackingOfWords_aux_request (ε : ℤ) (X : Finset J) (Y : Fin d → Finset J)
    (Z : Finset (Finset J)) (q : Fin d) :=
  fractionalPackingOfWords_aux_leg ε q (fractionalPackingOfWords_aux_bit Z (Y q) - fractionalPackingOfWords_aux_bit Z X)

private theorem fractionalPackingOfWords_aux_cancel (rules : fractionalPackingOfWords_aux_rules P K N D) (i : I)
    (t : Fin (P.d i) → ℤ) {a b : G} (ha : a ∈ P.menu i t) (hb : b ∈ P.menu i (-t)) :
    a + b = 0 := by
  have req (j : Fin 2) : ![a,b] j ∈ P.menu i (![t,-t] j) := by
    fin_cases j
    · exact ha
    exact hb
  have eq := rules.combine i 2 ![t,-t] ![a,b] req (Or.inl (by simp [Fin.sum_univ_two]))
  simpa [Fin.sum_univ_two,rules.zero] using eq

private theorem fractionalPackingOfWords_aux_offer (rules : fractionalPackingOfWords_aux_rules P K N D) (i : I)
    (ε : ℤ) (X : Finset J) (Y : Fin (P.d i) → Finset J) (q : Fin (P.d i))
    (c : J → G) (ok : ∀ j, c j ∈ P.menu i (fractionalPackingOfWords_aux_request ε X Y (fractionalPackingOfWords_aux_point j) q)) :
    ∃ g : Finset J → G,
      (∀ Z, fractionalPackingOfWords_aux_up univ Z → ∑ v ∈ Z, g v ∈ P.menu i (fractionalPackingOfWords_aux_request ε X Y Z q)) ∧
      ∀ j, ∑ v ∈ fractionalPackingOfWords_aux_point j, g v = c j := by
  refine fractionalPackingOfWords_aux_pair (fun u ↦ P.menu i (fractionalPackingOfWords_aux_leg ε q u)) ?_ ?_ X (Y q) c ok
  · rw [fractionalPackingOfWords_aux_legZero,rules.zero]
  intro a ha b hb
  have neg : fractionalPackingOfWords_aux_leg ε q (-1) = -fractionalPackingOfWords_aux_leg ε q 1 := by
    unfold fractionalPackingOfWords_aux_leg
    rw [← map_neg]
    congr 1
    ext j
    by_cases e : j = q <;> simp [e]
  exact fractionalPackingOfWords_aux_cancel rules i _ ha (neg ▸ hb)

private def fractionalPackingOfWords_aux_potential (p : J → Fin v → ℤ) (Z : Finset (Finset J)) (a : Fin v) :=
  fractionalPackingOfWords_aux_bit Z (fractionalPackingOfWords_aux_event fun j ↦ p j a)

private theorem fractionalPackingOfWords_aux_encode (rules : fractionalPackingOfWords_aux_rules P K N D)
    (base : Fin v) (tri : ∀ D, fractionalPackingOfWords_aux_triangle P D → DirectedStar U D)
    (p : J → Fin v → ℤ) (bit : ∀ j, Binary (p j)) (i : I)
    (c : J → G) (mem : ∀ j, c j ∈ P.menu i (fractionalPackingOfWords_aux_read P i (fractionalPackingOfWords_aux_tension U (p j)))) :
    ∃ (ε : ℤ) (X : Finset J) (Y : Fin (P.d i) → Finset J) (g : Fin (P.d i) → Finset J → G),
      (ε = 1 ∨ ε = -1) ∧
      (∀ Z, ∑ q, fractionalPackingOfWords_aux_request ε X Y Z q = fractionalPackingOfWords_aux_read P i (fractionalPackingOfWords_aux_tension U (fractionalPackingOfWords_aux_potential p Z))) ∧
      (∀ j q, fractionalPackingOfWords_aux_request ε X Y (fractionalPackingOfWords_aux_point j) q ≠ 0 →
        fractionalPackingOfWords_aux_request ε X Y (fractionalPackingOfWords_aux_point j) q = fractionalPackingOfWords_aux_read P i (fractionalPackingOfWords_aux_tension U (p j))) ∧
      (∀ Z, fractionalPackingOfWords_aux_up univ Z → ∀ q, ∑ a ∈ Z, g q a ∈ P.menu i (fractionalPackingOfWords_aux_request ε X Y Z q)) ∧
      ∀ j, ∑ q, ∑ a ∈ fractionalPackingOfWords_aux_point j, g q a = c j := by
  obtain ⟨ε,u,f,s,he⟩ := fractionalPackingOfWords_aux_star P U base tri i
  choose b single other one using fun j ↦ fractionalPackingOfWords_aux_majority (P.arity i) (p j ∘ f)
    (fun q ↦ bit j (f q)) (p j u)
  have bb : Binary b := by
    intro j
    by_cases h : P.d i = 1
    · rw [single j h]; exact bit j _
    exact other j h
  let X := fractionalPackingOfWords_aux_event b
  let Y := fun q ↦ fractionalPackingOfWords_aux_event (fun j ↦ p j (f q))
  let r := fractionalPackingOfWords_aux_request ε X Y
  let t (j : J) := fractionalPackingOfWords_aux_read P i (fractionalPackingOfWords_aux_tension U (p j))
  have total (Z : Finset (Finset J)) :
      ∑ q, r Z q = fractionalPackingOfWords_aux_read P i (fractionalPackingOfWords_aux_tension U (fractionalPackingOfWords_aux_potential p Z)) := by
    rw [he _ (fractionalPackingOfWords_aux_bit Z X) (fun eq ↦ by
      have h : b = fun j ↦ p j u := funext fun j ↦ single j eq
      simp [X,h,fractionalPackingOfWords_aux_potential])]
    exact fractionalPackingOfWords_aux_legs ε (fun q ↦ fractionalPackingOfWords_aux_bit Z (Y q) - fractionalPackingOfWords_aux_bit Z X)
  have sum (j) : ∑ q, r (fractionalPackingOfWords_aux_point j) q = t j := by
    have eq : fractionalPackingOfWords_aux_potential p (fractionalPackingOfWords_aux_point j) = p j :=
      funext fun a ↦ fractionalPackingOfWords_aux_event_bit (p := fun j ↦ p j a) (fun k ↦ bit k a) j
    rw [total,eq]
  have active (j q) (nz : r (fractionalPackingOfWords_aux_point j) q ≠ 0) : p j (f q) ≠ b j := by
    intro e
    apply nz
    unfold r fractionalPackingOfWords_aux_request X Y
    rw [fractionalPackingOfWords_aux_event_bit (p := fun j ↦ p j (f q)) (fun k ↦ bit k _),fractionalPackingOfWords_aux_event_bit bb,e,sub_self,
      fractionalPackingOfWords_aux_legZero]
  have unique (j q k) (a : r (fractionalPackingOfWords_aux_point j) q ≠ 0) (b : r (fractionalPackingOfWords_aux_point j) k ≠ 0) :
      q = k := one j q k (active j q a) (active j k b)
  have eq (j q) (nz : r (fractionalPackingOfWords_aux_point j) q ≠ 0) : r (fractionalPackingOfWords_aux_point j) q = t j := by
    rw [← sum,sum_eq_single_of_mem q (mem_univ _)]
    intro k _ ne
    exact Classical.byContradiction fun h ↦ ne (unique j k q h nz)
  let a (q j) := if r (fractionalPackingOfWords_aux_point j) q = 0 then (0 : G) else c j
  have good (q j) : a q j ∈ P.menu i (r (fractionalPackingOfWords_aux_point j) q) := by
    unfold a
    split
    · rw [‹r (fractionalPackingOfWords_aux_point j) q = 0›,rules.zero]; rfl
    rw [eq _ _ ‹_›]
    exact mem j
  choose g valid get using fun q ↦ fractionalPackingOfWords_aux_offer rules i ε X Y q (a q) (good q)
  refine ⟨ε,X,Y,g,s,total,eq,fun Z up q ↦ valid q Z up,fun j ↦ ?_⟩
  simp_rw [get]
  by_cases use : ∃ q, r (fractionalPackingOfWords_aux_point j) q ≠ 0
  · obtain ⟨q,nq⟩ := use
    rw [sum_eq_single_of_mem q (mem_univ _)]
    · exact ite_eq_right nq
    intro k _ ne
    exact ite_eq_left (Classical.byContradiction fun h ↦ ne (unique j k q h nq))
  push Not at use
  have zero : t j = 0 := (sum j).symm.trans (sum_eq_zero fun q _ ↦ use q)
  have hc : c j ∈ P.menu i (t j) := mem j
  rw [zero,rules.zero,Set.mem_singleton_iff] at hc
  simp [a,hc]

open Shared.Packing

private theorem fractionalPackingOfWords_aux_crossing {w u : J → ℝ} {B : ℝ}
    (nn : ∀ j, 0 ≤ w j) (box : ∀ j, w j / 2 ≤ u j ∧ u j ≤ w j)
    (X Y : Finset J) (L : J → Prop) (load : ∑ j with L j, w j ≤ B)
    (active : ∀ j, Y ∈ fractionalPackingOfWords_aux_point j → X ∉ fractionalPackingOfWords_aux_point j → L j) :
    cutHeight fractionalPackingOfWords_aux_point u Y - cutHeight fractionalPackingOfWords_aux_point u X ≤ B := by
  unfold cutHeight
  rw [← sum_sub_distrib]
  rw [sum_filter] at load
  refine le_trans (sum_le_sum fun j _ ↦ ?_) load
  have hw := nn j
  have hu := box j
  by_cases y : Y ∈ fractionalPackingOfWords_aux_point j <;> by_cases x : X ∈ fractionalPackingOfWords_aux_point j
  · simp [x,y]; split <;> linarith
  · simp [x,y,active j y x,hu.2]
  · simp [x,y]; split <;> linarith
  simp [x,y]; split <;> linarith

omit [Fintype I] [AddCommGroup G] in
private theorem fractionalPackingOfWords_aux_near {w u : J → ℝ} {B : ℝ} (pos : 0 ≤ B)
    (nn : ∀ j, 0 ≤ w j) (box : ∀ j, w j / 2 ≤ u j ∧ u j ≤ w j)
    (i : I) (ε : ℤ) (X : Finset J) (Y : Fin (P.d i) → Finset J)
    {Z : Finset (Finset J)} {l r : ℝ}
    (clip : fractionalPackingOfWords_aux_clip (cutHeight fractionalPackingOfWords_aux_point u) Z l r)
    (q : Fin (P.d i)) (low : fractionalPackingOfWords_aux_low P i (fractionalPackingOfWords_aux_request ε X Y Z q))
    (load : ∑ j with fractionalPackingOfWords_aux_low P i (fractionalPackingOfWords_aux_request ε X Y (fractionalPackingOfWords_aux_point j) q), w j ≤ B) :
    l - B ≤ cutHeight fractionalPackingOfWords_aux_point u X ∧ cutHeight fractionalPackingOfWords_aux_point u X ≤ r + B := by
  have diff : ¬(Y q ∈ Z ↔ X ∈ Z) := by
    intro e
    apply low.1
    have eq : fractionalPackingOfWords_aux_bit Z (Y q) = fractionalPackingOfWords_aux_bit Z X := by
      by_cases h : X ∈ Z
      · simp only [fractionalPackingOfWords_aux_bit, ite_eq_left h, ite_eq_left (e.mpr h)]
      · simp only [fractionalPackingOfWords_aux_bit, ite_eq_right h, ite_eq_right (mt e.mp h)]
    rw [fractionalPackingOfWords_aux_request,eq,sub_self,fractionalPackingOfWords_aux_legZero]
  have out (a) (h : a ∉ Z) : cutHeight fractionalPackingOfWords_aux_point u a ≤ r :=
    le_of_not_gt fun gt ↦ h (clip.2.2 (fractionalPackingOfWords_aux_above_mem.mpr gt))
  let L := fun j ↦ fractionalPackingOfWords_aux_low P i (fractionalPackingOfWords_aux_request ε X Y (fractionalPackingOfWords_aux_point j) q)
  by_cases x : X ∈ Z
  · have y : Y q ∉ Z := fun h ↦ diff (iff_of_true h x)
    have gap := fractionalPackingOfWords_aux_crossing nn box (Y q) X L load (by
      intro j hx hy
      unfold L
      simpa only [fractionalPackingOfWords_aux_request,fractionalPackingOfWords_aux_bit,ite_eq_left hx,ite_eq_right hy,
        ite_eq_left x,ite_eq_right y] using low)
    constructor <;> linarith [clip.2.1 _ x,out _ y]
  have y : Y q ∈ Z := Classical.byContradiction fun h ↦ diff (iff_of_false h x)
  have gap := fractionalPackingOfWords_aux_crossing nn box X (Y q) L load (by
    intro j hy hx
    unfold L
    simpa only [fractionalPackingOfWords_aux_request,fractionalPackingOfWords_aux_bit,ite_eq_left hy,ite_eq_right hx,
      ite_eq_left y,ite_eq_right x] using low)
  constructor <;> linarith [clip.2.1 _ y,out _ x]

variable [Fintype G] {m₀ : ℕ}

omit [Fintype J] in
/-- Separated intervals use a low direction at only one common center.
All low legs of this cut, taken together, still request at most one root. -/
private theorem fractionalPackingOfWords_aux_starMix (rules : fractionalPackingOfWords_aux_rules P K (requestBound (Fintype.card G) m₀) D)
    (i : I) {ε : ℤ} (sign : ε = 1 ∨ ε = -1) (X : Finset J)
    (Y : Fin (P.d i) → Finset J) (g : Fin (P.d i) → Finset J → G)
    {E : Type} (S : Finset E) (Z : E → Finset (Finset J)) (le : S.card ≤ Fintype.card G)
    (mem : ∀ j ∈ S, ∀ q, ∑ v ∈ Z j, g q v ∈ P.menu i (fractionalPackingOfWords_aux_request ε X Y (Z j) q))
    (sep : ∀ j ∈ S, ∀ k ∈ S, ∀ q r,
      fractionalPackingOfWords_aux_low P i (fractionalPackingOfWords_aux_request ε X Y (Z j) q) → fractionalPackingOfWords_aux_low P i (fractionalPackingOfWords_aux_request ε X Y (Z k) r) → j = k) :
    fractionalPackingOfWords_aux_bundle P (requestBound (Fintype.card G) m₀) i
      (∑ j ∈ S, ∑ q, fractionalPackingOfWords_aux_request ε X Y (Z j) q) (∑ j ∈ S, ∑ q, ∑ v ∈ Z j, g q v) := by
  let t := fun z : E × Fin (P.d i) ↦ fractionalPackingOfWords_aux_request ε X Y (Z z.1) z.2
  let a := fun z : E × Fin (P.d i) ↦ ∑ v ∈ Z z.1, g z.2 v
  let F := S ×ˢ (univ : Finset (Fin (P.d i)))
  have bound : F.card ≤ requestBound (Fintype.card G) m₀ := by
    unfold F
    rw [card_product,card_univ,Fintype.card_fin,mul_comm]
    exact (Nat.mul_le_mul (by have := P.arity i; omega : P.d i ≤ 3) le).trans (le_max_left _ _)
  change fractionalPackingOfWords_aux_bundle P _ i (∑ j ∈ S, ∑ q, t (j,q)) (∑ j ∈ S, ∑ q, a (j,q))
  rw [← sum_product,← sum_product]
  refine fractionalPackingOfWords_aux_collect rules i F t a (fun z hz ↦ mem _ (mem_product.mp hz).1 _)
    ?_ ((card_filter_le _ _).trans bound)
  let L := F.filter fun z ↦ ¬P.high i (t z)
  by_cases nz : ∃ z ∈ L, t z ≠ 0
  case neg =>
    exact Or.inl (sum_eq_zero fun z hz ↦ Classical.byContradiction fun h ↦ nz ⟨z,hz,h⟩)
  obtain ⟨⟨j,r⟩,h,nr⟩ := nz
  have js : j ∈ S := (mem_product.mp (mem_filter.mp h).1).1
  let Q := univ.filter fun q ↦ ¬P.high i (t (j,q))
  have eq : ∑ z ∈ L, t z = ∑ q ∈ Q, fractionalPackingOfWords_aux_request ε X Y (Z j) q := by
    unfold L F
    rw [sum_filter,sum_product,sum_eq_single_of_mem j js]
    · unfold Q
      rw [sum_filter]
    intro k hk ne
    refine sum_eq_zero fun q _ ↦ ?_
    split
    · rename_i nh
      exact Classical.byContradiction fun bad ↦ ne (sep k hk j js q r
        ⟨bad,nh⟩ ⟨nr,(mem_filter.mp h).2⟩)
    rfl
  change (∑ z ∈ L, t z) = 0 ∨ IsRoot (∑ z ∈ L, t z)
  rw [eq]
  exact fractionalPackingOfWords_aux_legSum (P.arity i) sign (fun q ↦ fractionalPackingOfWords_aux_bit (Z j) (Y q))
    (fun q ↦ by dsimp only; unfold fractionalPackingOfWords_aux_bit; split <;> simp) (b := fractionalPackingOfWords_aux_bit (Z j) X)
    (by unfold fractionalPackingOfWords_aux_bit; split <;> simp) Q

/-- Index a bit by the set of packed cuts containing it. Inclusion
records all implications between the bits. Along a one-way menu insert
the intermediate sets of the monotone path; the packed cuts themselves
are the principal upsets generated by singletons. -/
private theorem fractionalPackingOfWords_aux_cographic {r : ℕ} {M : Matrix (Fin r) (Fin a) ℤ}
    (rules : fractionalPackingOfWords_aux_rules P (fun y ↦ M *ᵥ y = 0) (requestBound (Fintype.card G) m₀) D)
    (base : Fin v) (ker : ∀ x, M *ᵥ x = 0 ↔
      ∃ p : Fin v → ℤ, ∀ e, x e = p (U.head e) - p (U.tail e))
    (tri : ∀ D, fractionalPackingOfWords_aux_triangle P D → DirectedStar U D)
    {x : J → Fin a → ℤ} {c : J → I → G} {w : J → ℝ} {B : ℝ} (nn : 0 ≤ B)
    (fam : fractionalPackingOfWords_aux_family P (fun y ↦ M *ᵥ y = 0) A x c w B) :
    ∃ g : Finset J → G, (∀ j : J, ∑ v ∈ fractionalPackingOfWords_aux_point j, g v ∉ A) ∧
      ∀ u, (∀ j, w j / 2 ≤ u j ∧ u j ≤ w j) →
        fractionalPackingOfWords_aux_intervals g D (cutHeight fractionalPackingOfWords_aux_point u) (2*B) := by
  choose p hp using fun j ↦ (ker _).mp (fam.ker j)
  have orig (j) : x j = fractionalPackingOfWords_aux_tension U (p j) := funext (hp j)
  choose y b bits mem mark keep using fun j ↦
    fractionalPackingOfWords_aux_selectCut rules base tri (p := p j) (c := c j)
      (fun i ↦ by rw [← orig]; exact fam.mem j i) (fam.mark j)
  choose ε X Y g sign total active valid label using fun i ↦
    fractionalPackingOfWords_aux_encode rules base tri y bits i (fun j ↦ b j i) (fun j ↦ mem j i)
  let value (v : Finset J) := ∑ i, ∑ q, g i q v
  have read (Z : Finset (Finset J)) : ∑ v ∈ Z, value v =
      ∑ i, ∑ q, ∑ v ∈ Z, g i q v := by
    unfold value
    rw [sum_comm]
    exact sum_congr rfl fun i _ ↦ sum_comm
  refine ⟨value,fun j ↦ ?_,?_⟩
  · rw [read]
    simp_rw [label]
    exact mark j
  have load (i q) : ∑ j with fractionalPackingOfWords_aux_low P i (fractionalPackingOfWords_aux_request (ε i) (X i) (Y i) (fractionalPackingOfWords_aux_point j) q),
      w j ≤ B := by
    refine (sum_le_sum_of_subset_of_nonneg ?_ (fun j _ _ ↦ fam.nonneg j)).trans (fam.load i)
    intro j hj
    obtain ⟨_,low⟩ := mem_filter.mp hj
    have e := active i j q low.1
    have nz := e.symm.trans_ne low.1
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rw [orig,← keep j i nz,← e]
    exact low
  intro u box E S Z l t le clip sep
  let z (j : E) := fractionalPackingOfWords_aux_tension U (fractionalPackingOfWords_aux_potential y (Z j))
  have kz : M *ᵥ (∑ j ∈ S, z j) = 0 := by
    rw [mulVec_sum]
    exact sum_eq_zero fun j _ ↦ (ker _).mpr ⟨fractionalPackingOfWords_aux_potential y (Z j),fun _ ↦ rfl⟩
  simp_rw [read]
  rw [sum_comm]
  apply rules.lift _ kz
  intro i
  rw [map_sum]
  have mixed := fractionalPackingOfWords_aux_starMix rules i (sign i) (X i) (Y i) (g i) S Z le
    (fun j hj ↦ valid i (Z j) (clip j hj).2.1) (by
      intro j hj k hk q r low low'
      by_contra diff
      have h₁ := fractionalPackingOfWords_aux_near nn fam.nonneg box i (ε i) (X i) (Y i)
        (clip j hj).2 q low (load i q)
      have h₂ := fractionalPackingOfWords_aux_near nn fam.nonneg box i (ε i) (X i) (Y i)
        (clip k hk).2 r low' (load i r)
      rcases sep j hj k hk diff with e|e <;> linarith)
  simp_rw [total] at mixed
  exact mixed

private theorem fractionalPackingOfWords_aux_cases
    (closed : ∀ H : AddSubgroup G, (H : Set G) ⊆ D → H ≤ A)
    (del : PackingDeletionBound (Fintype.card G) m₀)
    (B : ℝ) (nn : 0 ≤ B) : fractionalPackingOfWords_aux_bagBound G A D m₀ B := by
  obtain ⟨L,bound⟩ := fractionalPackingOfWords_aux_upsetBound A D closed (2*B) (by positivity)
  refine ⟨max (m₀ * B) (max L (((Fintype.card G * Fintype.card G * 6 : ℕ) : ℝ) * B)),?_⟩
  intro I _ a r P M model tu shape rules J _ x c w fam
  cases model with
  | graphic v U =>
    exact le_max_of_le_left (fractionalPackingOfWords_aux_graphic (U := U) rules shape.2.1 shape.2.2 del closed nn fam)
  | cographic v U =>
    obtain ⟨base⟩ := shape.1.nonempty
    obtain ⟨g,mark,add⟩ := fractionalPackingOfWords_aux_cographic (U := U) rules base shape.2.2.1 shape.2.2.2 nn fam
    refine le_max_of_le_right (le_max_of_le_left ?_)
    refine bound g fractionalPackingOfWords_aux_point w fractionalPackingOfWords_aux_point_up fam.nonneg mark ?_
    intro u box
    have he : (fun a b : Finset J ↦ Classical.propDecidable (a = b)) =
        (inferInstance : DecidableEq (Finset J)) := Subsingleton.elim _ _
    rw [he]
    intro E S
    exact add u box S
  | rTen f =>
    have short (i) : P.d i ≠ 3 := fun h ↦ shape.1 _ ⟨i,h,rfl⟩
    have rank := fractionalPackingOfWords_aux_rank tu (f := f) shape.2.2
    have le : Fintype.card G ≤ requestBound (Fintype.card G) m₀ := by
      unfold requestBound
      omega
    exact le_max_of_le_right (le_max_of_le_right (fractionalPackingOfWords_aux_matrix tu rank short rules le closed nn fam))

end StarCuts

private theorem fractionalPackingOfWords_aux_coprime [AddCommGroup G] [Fintype G] (p : ℕ)
    (cop : Nat.Coprime p (Fintype.card G))
    (c : ℝ) (bound : ∀ {n m : ℕ} (T : Matrix (Fin m) (Fin n) ℤ)
      (γ : Fin n → G × ZMod p) (G₁ : AddSubgroup (G × ZMod p)), TU T →
        (∀ H : AddSubgroup (G × ZMod p), (H : Set (G × ZMod p)) ⊆ wordLabels T γ → H ≤ G₁) →
        PackingBound (fun x ↦ Word T x ∧ IP.evaluate γ x ∉ G₁) c)
    (T : Matrix (Fin m) (Fin n) ℤ) (γ : Fin n → G) (a : Fin n → ℤ) (tu : TU T)
    (null : ∀ x, Word T x → IP.evaluate γ x = 0 → (p : ℤ) ∣ a ⬝ᵥ x) :
    PackingBound (fun x ↦ Word T x ∧ ¬ (p : ℤ) ∣ a ⬝ᵥ x) c := by
  let f := fun i ↦ (γ i, (a i : ZMod p))
  let A := (AddMonoidHom.snd G (ZMod p)).ker
  have ev (x) : IP.evaluate f x = (IP.evaluate γ x, ((a ⬝ᵥ x : ℤ) : ZMod p)) := by
    ext
    · simp [IP.evaluate, f, Prod.fst_sum]
    · simp [IP.evaluate, f, Prod.snd_sum, dotProduct, zsmul_eq_mul, mul_comm]
  have sub : ∀ H : AddSubgroup (G × ZMod p),
      (H : Set (G × ZMod p)) ⊆ wordLabels T f → H ≤ A := by
    intro H h z hz
    have kill : (Fintype.card G • z).2 = 0 := by
      rcases h (H.nsmul_mem hz (Fintype.card G)) with zero | ⟨x, hx, eq⟩
      · rw [zero]; rfl
      rw [ev] at eq
      have h0 : IP.evaluate γ x = 0 := by
        simpa only [Prod.smul_fst, card_nsmul_eq_zero] using congrArg Prod.fst eq
      rw [← eq]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (null _ hx h0)
    rw [Prod.smul_snd, nsmul_eq_mul] at kill
    rw [← ZMod.coe_unitOfCoprime _ cop.symm, Units.mul_right_eq_zero] at kill
    exact kill
  intro I _ x w hx hw load
  refine bound T f A tu sub x w (fun i ↦ ⟨(hx i).1, ?_⟩) hw load
  rw [ev]
  exact mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (hx i).2

/-- Theorem 17.3 (Fractional packing of words with labels outside a subgroup).
If G₁ contains every subgroup in Σ(T), the fractional packing weight of words
with labels outside G₁ is bounded in terms of G. For p ≥ 2 coprime to |G|, suppose
every zero-label word has value divisible by p. Then the fractional packing weight
of words of nonzero value modulo p is bounded in terms of G and p.
These words include the positive circuits of such value. -/
theorem fractionalPackingOfWords (G : Type) [AddCommGroup G] [Fintype G] :
    (∃ c : ℝ, ∀ {n m : ℕ} (T : Matrix (Fin m) (Fin n) ℤ) (γ : Fin n → G)
      (G₁ : AddSubgroup G), TU T →
      (∀ H : AddSubgroup G, (H : Set G) ⊆ wordLabels T γ → H ≤ G₁) →
      PackingBound (fun x ↦ Word T x ∧ IP.evaluate γ x ∉ G₁) c) ∧
    ∀ p : ℕ, 2 ≤ p → Nat.Coprime p (Fintype.card G) → ∃ c : ℝ,
      ∀ {n m : ℕ} (T : Matrix (Fin m) (Fin n) ℤ) (γ : Fin n → G) (a : Fin n → ℤ), TU T →
        (∀ x, Word T x → IP.evaluate γ x = 0 → (p : ℤ) ∣ a ⬝ᵥ x) →
        PackingBound (fun x ↦ Word T x ∧ ¬ (p : ℤ) ∣ a ⬝ᵥ x) c := by
  have main (K : Type) [AddCommGroup K] [Fintype K] :
      ∃ c : ℝ, ∀ {n m : ℕ} (T : Matrix (Fin m) (Fin n) ℤ) (γ : Fin n → K)
        (K₁ : AddSubgroup K), TU T →
        (∀ H : AddSubgroup K, (H : Set K) ⊆ wordLabels T γ → H ≤ K₁) →
        PackingBound (fun x ↦ Word T x ∧ IP.evaluate γ x ∉ K₁) c := by
    suffices step : ∀ (L : Type) [AddCommGroup L] [Fintype L] (A : AddSubgroup L) (D : Set L),
        0 ∈ D → (∃ a ∈ D, a ∉ A) →
        (∀ H : AddSubgroup L, (H : Set L) ⊆ D → H ≤ A) →
        (∀ z ∈ Positive.Local.periods D.toFinset, z = 0) →
        (∀ k < D.ncard, fractionalPackingOfWords_aux_bounded L k) →
        fractionalPackingOfWords_aux_core L A D by
      obtain ⟨c,bound⟩ := fractionalPackingOfWords_aux_minimal step (Fintype.card K) K
      refine ⟨c,?_⟩
      intro n m T γ A tu closed
      exact bound T γ A tu closed (by
        simpa using Set.ncard_le_ncard (Set.subset_univ (wordLabels T γ)))
    intro L _ _ A D zero marked closed aper smaller
    obtain ⟨W,orient⟩ := fractionalPackingOfWords_aux_edge zero closed aper smaller
    obtain ⟨a,_,ha⟩ := marked
    have order : 2 ≤ Fintype.card L := by
      let _ : Nontrivial L := ⟨a,0,fun h ↦ ha (h.symm ▸ A.zero_mem)⟩
      exact Fintype.one_lt_card
    obtain ⟨m₀,del⟩ := labelsOfWordsAfterBoundedDeletion 0 (Fintype.card L) order
    have deletion : StableBoxApp.PackingDeletionBound (Fintype.card L) m₀ := by
      intro H _ _ card
      exact (del card).2
    exact fractionalPackingOfWords_aux_viaBag (W := W) orient order deletion (fractionalPackingOfWords_aux_cases closed deletion)
  refine ⟨main G, ?_⟩
  intro p hp cop
  let _ : NeZero p := ⟨by omega⟩
  obtain ⟨c, bound⟩ := main (G × ZMod p)
  refine ⟨c, ?_⟩
  intro n m T γ a tu null
  exact fractionalPackingOfWords_aux_coprime p cop c bound T γ a tu null

end GroupOptimization.DeltaModularIP.StableBox
end
