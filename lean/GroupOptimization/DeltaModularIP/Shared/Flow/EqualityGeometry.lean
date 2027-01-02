import GroupOptimization.DeltaModularIP.Shared.Flow.EqualityFence
import GroupOptimization.EP.CharacterCut

/-! # Wedges after projection to a quotient -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Equality

open Matrix Finset Module
open scoped Classical

variable {U K : Type} [Field K] [Fintype U]
  {W Q : Submodule K (U → K)} {x y a b : U → K}

omit [Fintype U] in
theorem Independent.out (h : Independent W x y) : x ∉ W ⊔ Submodule.span K {y} := by
  intro m
  obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp m
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hv
  exact one_ne_zero (h 1 (-c) (by simpa)).1

theorem Independent.dim (h : Independent W x y) :
    finrank K (W ⊔ plane K x y : Submodule K (U → K)) = finrank K W + 2 := by
  have d := Submodule.finrank_sup_span_singleton h.swap.out
  rw [plane,← Set.singleton_union,Submodule.span_union,← sup_assoc,d,
    Submodule.finrank_sup_span_singleton h.left]

theorem separates (out : x ∉ W) : ∃ u, Kills W u ∧ x ⬝ᵥ u ≠ 0 := by
  obtain ⟨g,live,ker⟩ := Submodule.exists_le_ker_of_notMem out
  let u := fun i ↦ g (Pi.single i 1)
  have value (v) : v ⬝ᵥ u = g v := by
    have eq : v = ∑ i, v i • Pi.single i (1 : K) := by
      ext
      simp [Finset.sum_apply,Pi.single_apply]
    exact Eq.trans (show v ⬝ᵥ u = g (∑ i, v i • Pi.single i (1 : K)) by
      simp [map_sum,dotProduct,u]) (congrArg g eq.symm)
  exact ⟨u,fun v hv ↦ (value v).trans (LinearMap.mem_ker.mp (ker hv)),by rwa [value]⟩

theorem Independent.dual (h : Independent W x y) :
    ∃ u, Kills W u ∧ x ⬝ᵥ u ≠ 0 ∧ y ⬝ᵥ u = 0 := by
  obtain ⟨u,k,l⟩ := separates h.out
  exact ⟨u,fun _ m ↦ k _ (Submodule.mem_sup_left m),l,
    k _ (Submodule.mem_sup_right (Submodule.subset_span (by simp)))⟩

theorem wedge_action (x y u : U → K) :
    wedge x y *ᵥ u = (y ⬝ᵥ u) • x - (x ⬝ᵥ u) • y := by
  rw [wedge,sub_mulVec]
  ext i
  simp only [Pi.sub_apply,mulVec,dotProduct,vecMulVec_apply,
    Pi.smul_apply,smul_eq_mul,Finset.sum_mul]
  rw [← sum_sub_distrib,← sum_sub_distrib]
  exact sum_congr rfl fun _ _ ↦ by ring

theorem wedge_in (x y u : U → K) : wedge x y *ᵥ u ∈ plane K x y := by
  rw [wedge_action]
  exact Submodule.sub_mem _ (Submodule.smul_mem _ _ plane_left)
    (Submodule.smul_mem _ _ plane_right)

omit [Fintype U] in
theorem smul_out {c : K} (nc : c ≠ 0) (h : c • x ∈ W) : x ∈ W := by
  simpa [smul_smul,nc] using W.smul_mem c⁻¹ h

theorem wedgePlane :
    ∀ {K U : Type} [Field K] [Fintype U] (W : Submodule K (U → K)) (s : K)
      (x y a b : U → K), s ≠ 0 → Rule W s x y a b → Independent W x y →
      W ⊔ plane K x y = W ⊔ plane K a b := by
  intro K U _ _ W s x y a b ns rule h
  let Q := W ⊔ plane K a b
  have ok (u) (hu : Kills W u) : wedge x y *ᵥ u ∈ Q := by
    have hit := rule u hu
    rw [sub_mulVec,smul_mulVec] at hit
    exact smul_out ns ((Submodule.sub_mem_iff_left _
      (Submodule.mem_sup_right (wedge_in a b u))).mp (Submodule.mem_sup_left hit))
  obtain ⟨u,k,m,n⟩ := h.dual
  obtain ⟨v,l,r,t⟩ := h.swap.dual
  have left := ok v l
  have right := ok u k
  rw [wedge_action,t,zero_smul,sub_zero] at left
  rw [wedge_action,n,zero_smul,zero_sub] at right
  apply Submodule.eq_of_le_of_finrank_le
  · exact sup_le le_sup_left (plane_le (smul_out r left)
      (smul_out m (Q.neg_mem_iff.mp right)))
  rw [h.dim]
  exact (dim_sum _ _).trans (Nat.add_le_add_left (dim_plane _ _) _)

theorem wedgeProduct :
    ∀ {K U : Type} [Field K] [Fintype U] (W : Submodule K (U → K)) (s : K)
      (x y a b : U → K), Rule W s x y a b → Independent W x y →
      ∀ c d : K, a - c • x ∈ W → b - d • y ∈ W → c*d = s := by
  intro K U _ _ W s x y a b rule h c d ha hb
  obtain ⟨u,k,m,n⟩ := h.swap.dual
  have ax := k _ ha
  have by' := k _ hb
  simp only [sub_dotProduct,smul_dotProduct,smul_eq_mul,n,mul_zero,sub_zero,
    sub_eq_zero] at ax by'
  have val := rule u k
  rw [sub_mulVec,smul_mulVec,wedge_action,wedge_action,n,ax,by',zero_smul,sub_zero,
    zero_smul,sub_zero] at val
  have res := W.add_mem val (W.smul_mem (d * (y ⬝ᵥ u)) ha)
  rw [smul_sub,sub_add_sub_cancel,smul_smul,smul_smul,← sub_smul] at res
  have eq := (h _ 0 (by simpa using res)).1
  apply mul_right_cancel₀ m
  linear_combination -eq

end GroupOptimization.DeltaModularIP.Shared.Flow.Equality

end

/-! # Derivatives and low-rank matrices -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Equality

open Matrix Finset Module GainGraphs
open scoped Classical
open private matrix_deriv_mul rank_factor from GroupOptimization.EP.CharacterCut

variable {I U J K : Type} [Field K] [Algebra ℂ K]
  [Fintype U] [Fintype I] [Fintype J] (d : Derivation ℂ K K)

omit [Fintype U] [Fintype J] in
theorem derive_mul (A : Matrix U I K) (B : Matrix I J K) :
    (A * B).map d = A.map d * B + A * B.map d :=
  matrix_deriv_mul _ _ _

omit [Fintype U] in
theorem derive_vec (A : Matrix U I K) (x : I → K) :
    d ∘ (A *ᵥ x) = A.map d *ᵥ x + A *ᵥ (d ∘ x) := by
  ext i
  simp [mulVec,dotProduct,map_sum,Derivation.leibniz,Finset.sum_add_distrib,
    smul_eq_mul,mul_comm,add_comm]

theorem derive_inv [DecidableEq U] (A : Matrix U U K) (unit : IsUnit A.det) :
    A⁻¹.map d = -(A⁻¹ * A.map d * A⁻¹) := by
  have hder := derive_mul d A A⁻¹
  have hone : (1 : Matrix U U K).map d = 0 := by
    ext i j
    by_cases eq : i = j <;> simp [eq]
  rw [A.mul_nonsing_inv unit,hone] at hder
  have hneg := eq_neg_of_add_eq_zero_right hder.symm
  have hm := congrArg (fun M ↦ A⁻¹ * M) hneg
  simpa [← Matrix.mul_assoc,A.nonsing_inv_mul unit] using hm

theorem derive_rank (A : Matrix U I K) : (A.map d).rank ≤ 2*A.rank := by
  obtain ⟨P,Q,eq⟩ := rank_factor A
  conv_lhs => rw [eq,derive_mul]
  rw [two_mul]
  refine (rank_add _ _).trans (Nat.add_le_add ?_ ?_)
  · exact (rank_mul_le_right _ _).trans ((rank_le_card_height Q).trans_eq (Fintype.card_fin _))
  exact (rank_mul_le_left _ _).trans ((rank_le_card_width P).trans_eq (Fintype.card_fin _))

theorem derive_project (Z : Matrix U U K) (sk : Zᵀ = -Z)
    (u : U → K) (h : Kills (space Z) u) : Z.map d *ᵥ u ∈ space Z := by
  have van : Zᵀ *ᵥ u = 0 := funext fun i ↦ h _ (col_mem Z i)
  rw [sk,neg_mulVec,neg_eq_zero] at van
  have rel := derive_vec d Z u
  rw [van,show d ∘ (0 : U → K) = 0 from funext fun _ ↦ map_zero d] at rel
  exact ⟨-(d ∘ u),by rw [mulVecLin_apply,mulVec_neg]; exact
    (eq_neg_of_add_eq_zero_left rel.symm).symm⟩

omit [Fintype U] [Fintype I] in
theorem derive_scale (A : Matrix U I K) (s : K) :
    (s • A).map d = d s • A + s • A.map d := by
  ext
  simp [Derivation.leibniz,add_comm,mul_comm]

omit [Fintype U] [Fintype I] in
theorem derive_sub (A B : Matrix U I K) :
    (A-B).map d = A.map d - B.map d := by ext; simp

end GroupOptimization.DeltaModularIP.Shared.Flow.Equality

end

/-! # Obstruction arms and the first uncharged contact -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Equality

open DirectedPaths Finset
open scoped Classical

variable {V I : Type} {f : I → Dart V} {X : Finset V} {S W : Finset (State V)}
  {w x y : State V}

def regions (f : I → Dart V) (S : Finset (State V)) (X : Finset V) (w : State V) :=
  Dom (directed f) S (both X) w

def meetsOpposite (f : I → Dart V) (S : Finset (State V)) (X : Finset V)
    (A : Finset (State V)) (b : State V) :=
  ∃ u ∈ A, regions f S X b (mate u)

structure Arm (f : I → Dart V) (S : Finset (State V)) (X : Finset V)
    (W : Finset (State V)) (w x : State V) (A : Finset (State V)) : Prop where
  dom : ∀ u ∈ A, regions f S X w u
  path : ∃ k, (lift (Set.range f)).Walk A k x w
  blocked : ∀ b, mate b ∉ A → meetsOpposite f S X A b →
    ¬ Access (directed f) S (insert b (both X)) (mate x)
  unique : ∀ b ∈ topDom (directed f) S (both X) W,
    ∀ c ∈ topDom (directed f) S (both X) W, mate b ∉ A → mate c ∉ A →
    meetsOpposite f S X A b → meetsOpposite f S X A c → b = c

private theorem base_arm (h : regions f S X w w) :
    Arm f S X W w w {w} := by
  refine ⟨fun u m ↦ (mem_singleton.mp m).symm ▸ h,
    ⟨0,.here (mem_singleton_self _)⟩,?_,?_⟩
  · rintro b _ ⟨u,m,r⟩
    rw [mem_singleton.mp m] at r
    exact r.2
  rintro b mb c mc _ _ ⟨u,m,r⟩ ⟨v,n,t⟩
  rw [mem_singleton.mp m] at r
  rw [mem_singleton.mp n] at t
  exact topDom_unique mb mc r t

private theorem extend_arm {A} (h : Arm f S X W w x A)
    (hy : regions f S X w y) (e : (directed f).Adj x y) :
    Arm f S X W w y (insert y A) := by
  obtain ⟨k,p⟩ := h.path
  have backward (b) (no : mate b ∉ A)
      (contact : meetsOpposite f S X A b) :
      ¬Access (directed f) S (insert b (both X)) (mate y) := by
    intro a
    apply h.blocked b no contact
    refine .step a ((shows f).2 e) ?_
    intro m
    rcases mem_insert.mp m with eq|hit
    · exact no (by rw [← eq,mate_twice]; exact p.left)
    exact (h.dom _ p.left).1.out (in_both.mpr ((in_both (x := mate x)).mp hit))
  refine ⟨?_,⟨k+1,.step (mem_insert_self ..) ((lift _).symm (lift_edge e))
    (p.mono (subset_insert ..))⟩,?_,?_⟩
  · intro u m
    rcases mem_insert.mp m with rfl|m
    · exact hy
    exact h.dom _ m
  · rintro b no ⟨u,m,r⟩
    rcases mem_insert.mp m with rfl|m
    · exact r.2
    exact backward b (mt mem_insert_of_mem no) ⟨u,m,r⟩
  rintro b mb c mc nb nc ⟨u,m,r⟩ ⟨v,n,t⟩
  have no : mate b ∉ A := mt mem_insert_of_mem nb
  have none : mate c ∉ A := mt mem_insert_of_mem nc
  rcases mem_insert.mp m with rfl|mu <;> rcases mem_insert.mp n with rfl|nv
  · exact topDom_unique mb mc r t
  · exact topDom_unique mb mc r ⟨r.1,backward c none ⟨_,nv,t⟩⟩
  · exact topDom_unique mb mc ⟨t.1,backward b no ⟨_,mu,r⟩⟩ t
  exact h.unique _ mb _ mc no none ⟨u,mu,r⟩ ⟨v,nv,t⟩

theorem arm (W : Finset (State V)) (h : regions f S X w x) :
    ∃ A, Arm f S X W w x A := by
  have p := h.1
  induction p with
  | @start x s out =>
    by_cases eq : x = w
    · subst x; exact ⟨_,base_arm h⟩
    exact (h.2 (.start s (by simp [eq,out]))).elim
  | @step x y p e _ ih =>
    by_cases eq : y = w
    · subst y; exact ⟨_,base_arm h⟩
    obtain ⟨A,hA⟩ := ih (Dom.prev h p e eq)
    exact ⟨_,extend_arm hA h e⟩

theorem obstruction {A B} (a : Arm f S X W w x A) (b : Arm f S X W w y B)
    (edge : Edge (directed f) x y) : Negative f (sites (A ∪ B)) := by
  let R := sites (A ∪ B)
  obtain ⟨_,p⟩ := a.path
  obtain ⟨_,q⟩ := b.path
  have left := p.mono (subset_union_left.trans (both_sites (A ∪ B)))
  have right := (q.mono (subset_union_right.trans (both_sites (A ∪ B)))).flip
    (both_stable f R)
  change (lift (Set.range f)).Walk (both R) _ (mate y) (mate w) at right
  rcases edge with rfl|edge
  · rw [mate_twice] at right
    exact ⟨_,w,mate_distinct _,_,le_rfl,left.symm.trans right⟩
  exact ⟨_,w,mate_distinct _,_,le_rfl,left.symm.trans (.step left.left (lift_edge edge) right)⟩

end GroupOptimization.DeltaModularIP.Shared.Flow.Equality

end

/-! # Counting maximal regions with an internal edge -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Equality

open Finset
open scoped Classical

variable {V I U : Type} {p d : ℕ} {f : I → Dart V}

theorem sparse_pack [Fintype V] (pack : (lift (Set.range f)).Pack univ p)
    (A : Finset U) (R : U → Finset V) (F : U → Finset U)
    (lim : ∀ i ∈ A, (F i).card ≤ d) (bad : ∀ i ∈ A, Negative f (R i))
    (dis : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → i ∉ F j → j ∉ F i → Disjoint (R i) (R j)) :
    A.card ≤ (p+1)*(2*d+1) := by
  by_contra! lt
  let e : Fin A.card ↪ U :=
    (A.equivFinOfCardEq rfl).symm.toEmbedding.trans (Function.Embedding.subtype _)
  have ok (i) : e i ∈ A := ((A.equivFinOfCardEq rfl).symm i).property
  let T := fun i ↦ univ.filter fun j ↦ e j ∈ F (e i)
  have bound (i) : (T i).card ≤ d := by
    rw [← card_image_of_injective _ e.injective]
    exact (card_le_card (image_subset_iff.mpr fun j hj ↦ (mem_filter.mp hj).2)).trans
      (lim _ (ok i))
  obtain ⟨L,_,size,good⟩ := IndependentSet.select bound (p+1) univ (by simpa using lt.le)
  let l := (L.equivFinOfCardEq size).symm
  have miss (i j) (ne : i ≠ j) : e (l j) ∉ F (e (l i)) := fun t ↦
    good _ (l i).property _ (l j).property (fun h ↦ ne (l.injective (Subtype.ext h)))
      (mem_filter.mpr ⟨mem_univ _,t⟩)
  have no := negative_limit pack (p+1) (fun i ↦ R (e (l i))) (fun _ ↦ bad _ (ok _))
    (fun i j ne ↦ dis _ (ok _) _ (ok _)
      (fun h ↦ ne (l.injective (Subtype.ext (e.injective h)))) (miss _ _ ne.symm) (miss _ _ ne))
  omega

variable {X : Finset V} {S W : Finset (State V)}

private theorem count [Fintype V] (pack : (lift (Set.range f)).Pack univ p)
    (existsEdge : ∀ w ∈ W, ∃ x y, Edge (directed f) x y ∧
      regions f S X w x ∧ regions f S X w y) :
    (topDom (directed f) S (both X) W).card ≤ 7*(p+1) := by
  let T := topDom (directed f) S (both X) W
  have chooseArms (w) (m : w ∈ T) :
      ∃ A B, Negative f (sites (A ∪ B)) ∧
        (∃ x, Arm f S X W w x A) ∧ (∃ y, Arm f S X W w y B) := by
    obtain ⟨x,y,e,a,b⟩ := existsEdge w (mem_topDom.mp m).1
    obtain ⟨A,u⟩ := arm W a
    obtain ⟨B,v⟩ := arm W b
    exact ⟨A,B,obstruction u v e,⟨x,u⟩,⟨y,v⟩⟩
  choose! A B bad left right using chooseArms
  let hit := fun R ↦ T.filter fun j ↦ mate j ∉ R ∧ meetsOpposite f S X R j
  let root := fun i ↦ T.filter fun j ↦ regions f S X j (mate i)
  let F := fun i ↦ root i ∪ (hit (A i) ∪ hit (B i))
  have light {w x R} (a : Arm f S X W w x R) : (hit R).card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    obtain ⟨mi,ni,ti⟩ := mem_filter.mp hi
    obtain ⟨mj,nj,tj⟩ := mem_filter.mp hj
    exact a.unique i mi j mj ni nj ti tj
  have small (i) (m : i ∈ T) : (F i).card ≤ 3 := by
    have single : (root i).card ≤ 1 := by
      apply card_le_one.mpr
      intro u hu v hv
      obtain ⟨a,b⟩ := mem_filter.mp hu
      obtain ⟨c,d⟩ := mem_filter.mp hv
      exact topDom_unique a c b d
    obtain ⟨_,l⟩ := left i m
    obtain ⟨_,r⟩ := right i m
    exact (card_union_le _ _).trans (Nat.add_le_add single
      ((card_union_le _ _).trans (Nat.add_le_add (light l) (light r))))
  have dom (i) (m : i ∈ T) (x) (hx : x ∈ A i ∪ B i) : regions f S X i x := by
    obtain ⟨_,l⟩ := left i m
    obtain ⟨_,r⟩ := right i m
    exact (mem_union.mp hx).elim (l.dom x) (r.dom x)
  rw [Nat.mul_comm]
  refine sparse_pack pack T (fun i ↦ sites (A i ∪ B i)) F small bad ?_
  intro i mi j mj ne ni nj
  apply disjoint_left.mpr
  intro v hi hj
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
  obtain ⟨y,hy,e⟩ := mem_image.mp hj
  have diff : y ≠ x := fun eq ↦ ne (topDom_unique mi mj (dom i mi x hx) (eq ▸ dom j mj y hy))
  have mateEq : y = mate x := by
    obtain ⟨u,b⟩ := x
    obtain ⟨v,c⟩ := y
    change v = u at e
    subst v
    cases b <;> cases c <;> first | rfl | exact (diff rfl).elim
  have no : mate j ∉ A i ∪ B i :=
    fun h ↦ ni (mem_union_left _ (mem_filter.mpr ⟨mi,dom i mi _ h⟩))
  have opp : regions f S X j (mate x) := mateEq ▸ dom j mj y hy
  apply nj
  refine mem_union_right _ ?_
  rcases mem_union.mp hx with hx|hx
  · exact mem_union_left _ (mem_filter.mpr ⟨mj,mt (mem_union_left _) no,_,hx,opp⟩)
  exact mem_union_right _ (mem_filter.mpr ⟨mj,mt (mem_union_right _) no,_,hx,opp⟩)

theorem dominatorGuard :
    open DirectedPaths in
    ∀ {V I : Type} [Fintype V] (f : I → Dart V) (S : Finset (State V))
      (X : Finset V) (p : ℕ), (lift (Set.range f)).Pack univ p →
      ∃ Y : Finset V, Y.card ≤ 7*(p+1) ∧
        ∀ (w x y : State V), Edge (directed f) x y →
          Dom (directed f) S (both X) w x → Dom (directed f) S (both X) w y →
          Access (directed f) S (both (X ∪ Y)) x → False := by
  intro V I _ f S X p pack
  let W := univ.filter fun w ↦ ∃ x y, Edge (directed f) x y ∧
    regions f S X w x ∧ regions f S X w y
  let T := topDom (directed f) S (both X) W
  have size : T.card ≤ 7*(p+1) := count pack (fun _ m ↦ (mem_filter.mp m).2)
  refine ⟨sites T,card_image_le.trans size,?_⟩
  intro w x y edge hx hy access
  have mem : w ∈ W := mem_filter.mpr ⟨mem_univ _,x,y,edge,hx,hy⟩
  obtain ⟨b,hb,h⟩ := topDom_covers mem hx.root
  apply (h.trans hx).2
  apply access.shrink
  intro z hz
  rcases mem_insert.mp hz with rfl|a
  · exact in_both.mpr (mem_union_right _ (mem_image_of_mem _ hb))
  exact in_both.mpr (mem_union_left _ (in_both.mp a))

end GroupOptimization.DeltaModularIP.Shared.Flow.Equality

end

/-! # Bounded deletion blocking all accessible bad edges -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Equality

open Finset DirectedPaths
open scoped Classical

variable {U V I : Type} [DecidableEq U] {D : Digraph U} {S T X Z C : Finset U}
  {k : ℕ} {x y : U}

private theorem minimal (cut : Cuts D S T C) :
    ∃ W ⊆ C, Essential D S T W := by
  let F := C.powerset.filter (Cuts D S T)
  have non : F.Nonempty := ⟨C,mem_filter.mpr ⟨mem_powerset.mpr le_rfl,cut⟩⟩
  obtain ⟨W,m,min⟩ := exists_min_image F card non
  obtain ⟨sub,c⟩ := mem_filter.mp m
  rw [mem_powerset] at sub
  refine ⟨W,sub,c,?_⟩
  intro v hv co
  exact (card_erase_lt_of_mem hv).not_ge (min _ (mem_filter.mpr
    ⟨mem_powerset.mpr ((erase_subset _ _).trans sub),co⟩))

private theorem forced (lower : ∀ X, Cuts D S T X → k ≤ X.card)
    (cover : ∀ W, Essential D S T W → W.card ≤ k+1 → ∀ x ∈ W, ¬Access D S Z x)
    (sub : Z ⊆ X) (ax : Access D S X x) (ay : Access D S X y)
    (cut : Cuts D S (insert x (insert y T)) C) (lim : C.card ≤ k+1) :
    ∃ w, Dom D S X w x ∧ Dom D S X w y := by
  obtain ⟨W,le,ess⟩ := minimal (T := T) (C := C) (D := D) (S := S)
    (fun v hv ↦ cut v (mem_insert_of_mem (mem_insert_of_mem hv)))
  have safe := cover W ess ((card_le_card le).trans lim)
  have one : (C \ W).card ≤ 1 := by
    rw [card_sdiff_of_subset le]
    have := lower W ess.1
    omega
  have out : (C \ W).Nonempty := by
    by_contra empty
    have inc : C ⊆ W := fun i hi ↦ by_contra fun no ↦ empty ⟨i,mem_sdiff.mpr ⟨hi,no⟩⟩
    exact cut x (mem_insert_self ..) ((ax.shrink sub).avoid safe |>.shrink
      (inc.trans subset_union_right))
  obtain ⟨w,m⟩ := out
  have elim (v) (hv : v ∈ insert x (insert y T)) (reach : Access D S (insert w X) v) :
      False := by
    have a : Access D S (insert w X ∪ W) v :=
      reach.avoid (fun u hu acc ↦ safe u hu (acc.shrink (sub.trans (subset_insert ..))))
    apply cut v hv
    apply a.shrink
    intro i hi
    by_cases inside : i ∈ W
    · exact mem_union_right _ inside
    exact mem_union_left _ (mem_insert.mpr
      (Or.inl (card_le_one.mp one _ (mem_sdiff.mpr ⟨hi,inside⟩) _ m)))
  exact ⟨w,⟨ax,elim _ (mem_insert_self ..)⟩,ay,elim _ (mem_insert_of_mem (mem_insert_self ..))⟩

theorem ends_edge (f : I → Dart V) (e : I ⊕ V) :
    Edge (directed f) (leftEnd f e) (rightEnd f e) := by
  cases e with
  | inr v => exact Or.inl rfl
  | inl i =>
    refine Or.inr ⟨i,Or.inl ⟨rfl,?_⟩⟩
    exact mate_twice _

theorem guard :
    ∀ {V I : Type} [Fintype V] [Fintype I] (f : I → Dart V) (S : Finset (State V))
      (bad : I ⊕ V → Prop) (p d : ℕ),
      (lift (Set.range f)).Pack univ p →
      (∀ A, (∀ e ∈ A, bad e) → (ends f A).card = 2*A.card →
        Joins (directed f) S (ends f A) (2*A.card) → A.card ≤ d) →
      ∃ X : Finset V, X.card ≤ guardCost d p ∧
        ∀ e, bad e → Access (directed f) S (both X) (leftEnd f e) →
          Access (directed f) S (both X) (rightEnd f e) → False := by
  intro V I _ _ f S bad p d pack bound
  let F := univ.filter fun A ↦ (∀ e ∈ A, bad e) ∧ (ends f A).card = 2*A.card ∧
      Joins (directed f) S (ends f A) (2*A.card)
  have non : F.Nonempty := by
    refine ⟨∅,mem_filter.mpr ⟨mem_univ _,by simp,by simp [ends],?_⟩⟩
    rw [accessMenger]
    simp
  obtain ⟨A,m,max⟩ := exists_max_image F card non
  obtain ⟨_,wrong,count,joins⟩ := mem_filter.mp m
  have small := bound _ wrong count joins
  have lower := accessMenger.mp joins
  obtain ⟨Z,size,cover⟩ := nearCuts _ _ _ _ lower
  let X := sites (ends f A ∪ Z)
  have yz : ends f A ∪ Z ⊆ both X := both_sites _
  obtain ⟨Y,sy,block⟩ := dominatorGuard f S X p pack
  refine ⟨X ∪ Y,?_,?_⟩
  · have sx : X.card ≤ (ends f A).card + Z.card := card_image_le.trans (card_union_le _ _)
    have hmul := Nat.mul_le_mul (show 2*A.card ≤ 2*d by omega)
      (show 2*A.card+1 ≤ 2*d+1 by omega)
    apply (card_union_le _ _).trans
    unfold guardCost
    omega
  intro e badE l r
  let x := leftEnd f e
  let y := rightEnd f e
  have sub : both X ⊆ both (X ∪ Y) := fun i hi ↦ in_both.mpr (mem_union_left _ (in_both.mp hi))
  have a := l.shrink sub
  have b := r.shrink sub
  have xout : x ∉ ends f A := fun hit ↦ a.out (yz (mem_union_left _ hit))
  have yout : y ∉ ends f A := fun hit ↦ b.out (yz (mem_union_left _ hit))
  have diff : x ≠ y := edge_distinct f (ends_edge f e)
  have fresh : e ∉ A := fun he ↦ xout (mem_union_left _ (mem_image_of_mem _ he))
  have eq : ends f (insert e A) = insert x (insert y (ends f A)) := by
    rw [ends,image_insert,image_insert,insert_union,union_insert]
    rfl
  have lim : ¬Joins (directed f) S (ends f (insert e A)) (2*(insert e A).card) := by
    intro j
    have c : (ends f (insert e A)).card = 2*(insert e A).card := by
      rw [eq,card_insert_of_notMem (by simp [xout,diff]),card_insert_of_notMem yout,
        count,card_insert_of_notMem fresh]
      omega
    have le := max _ (mem_filter.mpr ⟨mem_univ _,fun i hi ↦ (mem_insert.mp hi).elim (fun t ↦ t ▸ badE) (wrong i),c,j⟩)
    rw [card_insert_of_notMem fresh] at le
    omega
  rw [accessMenger,eq,card_insert_of_notMem fresh] at lim
  push Not at lim
  obtain ⟨C,cut,lt⟩ := lim
  obtain ⟨w,da,db⟩ := forced lower cover (subset_union_right.trans yz) a b cut (by omega)
  exact block w _ _ (ends_edge f e) da db l

end GroupOptimization.DeltaModularIP.Shared.Flow.Equality

end

/-! # The cut lemma for projected transfer columns -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Equality

open Matrix Finset Module
open scoped Classical

variable {V I K U : Type} [Field K] [Fintype U]

private theorem cover (W : Submodule K (U → K)) (f : I → Dart V)
    (P : Matrix U (State V) K) (A : Finset (I ⊕ V))
    (bad : ∀ e ∈ A, ¬Independent W (P.col (leftEnd f e)) (P.col (rightEnd f e))) :
    ∃ Q : Submodule K (U → K), W ≤ Q ∧ (∀ x ∈ ends f A, P.col x ∈ Q) ∧
      finrank K Q ≤ finrank K W + A.card := by
  induction A using Finset.induction_on with
  | empty => exact ⟨W,le_rfl,by simp [ends],by simp⟩
  | @insert e A fresh ih =>
    obtain ⟨Q,sub,incl,size⟩ := ih (fun i m ↦ bad i (mem_insert_of_mem m))
    have dep : ¬ Independent Q (P.col (leftEnd f e)) (P.col (rightEnd f e)) :=
      fun h ↦ bad _ (mem_insert_self ..) (h.mono sub)
    obtain ⟨R,le,left,right,u,eq⟩ := dependent dep
    refine ⟨R,sub.trans le,?_,?_⟩
    · rw [ends,image_insert,image_insert,insert_union,union_insert]
      intro x hx
      rcases mem_insert.mp hx with rfl|m
      · exact left
      rcases mem_insert.mp m with rfl|m
      · exact right
      exact le (incl _ m)
    rw [card_insert_of_notMem fresh,eq,← add_assoc]
    exact (dim_sum _ _).trans (Nat.add_le_add size (finrank_span_singleton_le _))

theorem planeCut :
    ∀ {V I U : Type} [Fintype V] [Fintype I] [Fintype U] (f : I → Dart V)
      (p d : ℕ) (s : U → State V) (W : Submodule (Fn V I) (U → Fn V I)),
      (lift (Set.range f)).Pack univ p → finrank (Fn V I) W ≤ d →
      ∃ X : Finset V, X.card ≤ guardCost (d+p) p ∧
        Clears f s ((generic f (fun _ ↦ 1))⁻¹.submatrix (mate ∘ s) id) W X := by
  intro V I U _ _ _ f p d s W pack dim
  let P := (generic f (fun _ ↦ 1))⁻¹.submatrix (mate ∘ s) id
  let bad := fun e ↦ ¬Independent W (P.col (leftEnd f e)) (P.col (rightEnd f e))
  have small (A) (wrong : ∀ e ∈ A, bad e) (_ : (ends f A).card = 2*A.card)
      (joined : Joins (directed f) (univ.image s) (ends f A) (2*A.card)) :
      A.card ≤ d+p := by
    let T := ends f A
    let t : T → State V := Subtype.val
    have eq : univ.image t = ends f A := by
      ext x
      simp [t,T]
    rw [← eq] at joined
    have lower := linkRank f p _ (fun _ ↦ 1) s t pack (fun _ ↦ one_ne_zero) (fun _ ↦ rfl) joined
    obtain ⟨Q,_,inc,size⟩ := cover W f P A wrong
    have le : ((generic f (fun _ ↦ 1))⁻¹.submatrix (mate ∘ s) t).rank ≤ finrank _ Q :=
      Submodule.finrank_mono (space_le _ (fun i ↦ inc _ i.property))
    omega
  obtain ⟨X,lim,cut⟩ := guard f (univ.image s) bad p (d+p) pack small
  exact ⟨X,lim,fun e a b ↦ by_contra (fun h ↦ cut e h a b)⟩

end GroupOptimization.DeltaModularIP.Shared.Flow.Equality

end

/-! # Routing with physical vertex and edge restrictions -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Equality.Geometry

open PackingTransversals WallAccess Critical BrambleWall Packing Finset GainGraphs DirectedPaths
open scoped Classical

variable {V I G : Type} [AddCommGroup G] {f : I → Dart V} {γ : I → G}
    {R X : Finset V} {x y z : State V} {a b : G} {A B : Set V} {E F : Set I}
    {w h p l t n : ℕ}

inductive Trip (f : I → Dart V) (γ : I → G) (A : Set V) (E : Set I) :
    State V → State V → G → Prop
  | nil {x : State V} (mem : x.1 ∈ A) : Trip f γ A E x x 0
  | head {x y z : State V} {g : G} (mem : x.1 ∈ A) {i : I} (edge : i ∈ E) (go : (f i).Goes x y)
      (rest : Trip f γ A E y z g) : Trip f γ A E x z (γ i + g)

namespace Trip

theorem first (h : Trip f γ A E x y a) : x.1 ∈ A := by
  cases h <;> assumption

theorem last (h : Trip f γ A E x y a) : y.1 ∈ A := by
  induction h <;> assumption

theorem mono (h : Trip f γ A E x y a) (sub : A ⊆ B) (inc : E ⊆ F) : Trip f γ B F x y a := by
  induction h with
  | nil hx => exact .nil (sub hx)
  | head hx hi go _ ih => exact .head (sub hx) (inc hi) go ih

theorem single {i : I} (hx : x.1 ∈ A) (hy : y.1 ∈ A)
    (hi : i ∈ E) (go : (f i).Goes x y) : Trip f γ A E x y (γ i) := by
  simpa using Trip.head (γ := γ) hx hi go (.nil hy)

theorem trans (h : Trip f γ A E x y a) (k : Trip f γ A E y z b) :
    Trip f γ A E x z (a+b) := by
  induction h with
  | nil => simpa
  | head hx hi go _ ih => rw [add_assoc]; exact Trip.head hx hi go (ih k)

theorem flip (h : Trip f γ A E x y a) : Trip f γ A E (mate y) (mate x) a := by
  induction h with
  | nil hx => exact .nil hx
  | @head x y z g hx i hi go rest ih =>
    have back : (f i).Goes (mate y) (mate x) := by
      rcases go with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact Or.inr ⟨rfl,rfl⟩
      exact Or.inl ⟨mate_twice _,mate_twice _⟩
    rw [add_comm]
    exact ih.trans (.single rest.first hx hi back)

theorem connect (h : Trip f γ A E x y a) : Connect f A x y := by
  induction h with
  | nil hx => exact .refl _ hx
  | @head _ _ _ _ hx i _ go _ ih => exact ⟨hx,ih.2.head ⟨⟨i,go⟩,ih.1⟩⟩

theorem exists_gain (γ : I → G) (h : Connect f A x y) :
    ∃ g, Trip f γ A Set.univ x y g := by
  obtain ⟨hx,p⟩ := h
  induction p with
  | refl => exact ⟨_,.nil hx⟩
  | tail _ h ih =>
    obtain ⟨⟨i,e⟩,hy⟩ := h
    obtain ⟨g,t⟩ := ih
    exact ⟨_,t.trans (.single t.last hy (Set.mem_univ _) e)⟩

theorem walk (h : Trip f γ A E x y a) :
    ∃ W : Walk (gainLift f γ), W.start = x ∧ W.finish = y ∧ W.gain = a ∧
      ∀ u ∈ W.verts, u.1 ∈ A := by
  induction h with
  | nil hx => exact ⟨⟨_,_,[],rfl⟩,rfl,rfl,by simp [Walk.gain],by simpa [Walk.verts]⟩
  | @head x y z g hx i _ go _ ih =>
    obtain ⟨W,rfl,rfl,rfl,mem⟩ := ih
    obtain ⟨d,tail,head⟩ : ∃ d, (gainLift f γ).tail (i,d) = x ∧
        (gainLift f γ).head (i,d) = W.start := by
      rcases go with ⟨e,h⟩|⟨e,h⟩
      · exact ⟨true,e.symm,h.symm⟩
      exact ⟨false,e.symm,h.symm⟩
    refine ⟨⟨_,_,(i,d)::W.arcs,tail,head.symm ▸ W.follows⟩,rfl,rfl,rfl,?_⟩
    simpa only [Walk.verts,List.map_cons,head,List.forall_mem_cons] using
      (show x.1 ∈ A ∧ ∀ u ∈ W.verts, u.1 ∈ A from ⟨hx,mem⟩)

theorem hub {S : Finset (State V)} (T : Hub f R S) (γ : I → G) (hx : x ∈ S) (hy : y ∈ S) :
    ∃ g, Trip f γ (↑R) Set.univ x y g := by
  obtain ⟨P,hx',hy',m⟩ := T.strong.2 x hx y hy
  rw [← hx',← hy']
  exact exists_gain γ (connect_of_walk P.toDirWalk fun u hu ↦ T.sub (mem_image_of_mem _ (m u hu)))

theorem cycle (C : SimpleCycle (gainLift f γ)) (h : sites C.verts ⊆ R) :
    ∃ x : State V, x.1 ∈ sites C.verts ∧ Trip f γ (↑R) Set.univ x x C.gain := by
  have endMem : C.finish.1 ∈ sites C.verts :=
    mem_image_of_mem _ ((cycle_visit C).mp (finish_mem_verts C.toWalk))
  have aux {L : List (I × Bool)} {v} (walk : Follows (gainLift f γ) v L C.finish)
      (sub : ∀ e ∈ L, e ∈ C.arcs) :
      Trip f γ (↑R) Set.univ v C.finish (L.map (gainLift f γ).gain).sum := by
    induction L generalizing v with
    | nil =>
      obtain rfl : v = C.finish := walk
      exact .nil (h endMem)
    | cons e L ih =>
      obtain ⟨rfl,p⟩ := walk
      have he := sub e (List.mem_cons_self ..)
      have mem := h (mem_image_of_mem Prod.fst ((cycle_visit C).mp (tail_mem_verts C.toWalk he)))
      apply Trip.head (y := (gainLift f γ).head e) mem (i := e.1) (Set.mem_univ _)
      · rcases e with ⟨i,_|_⟩
        · exact Or.inr ⟨rfl,rfl⟩
        exact Or.inl ⟨rfl,rfl⟩
      exact ih p (fun e he ↦ sub e (List.mem_cons_of_mem _ he))
  exact ⟨C.finish,endMem,C.closed.symm ▸ (aux C.follows fun _ h ↦ h)⟩

end Trip

end GroupOptimization.DeltaModularIP.Shared.Flow.Equality.Geometry

end

/-! # Converting internal linkage sites into fresh leaves -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Equality.Geometry

open Finset GainGraphs DirectedPaths
open scoped Classical

variable {V I G : Type} [AddCommGroup G] {f : I → Dart V} {γ : I → G}
    {R X : Finset V} {x y z : State V} {a b : G} {A B : Set V} {E F : Set I}
    {w h p l t n : ℕ}

abbrev Port (w : ℕ) := Bool × Fin w

def outside (R : Finset V) (A : Set V) (X : Finset V) : Set V := ↑(R \ X) \ A

def Out (f : I → Dart V) (γ : I → G) (R : Finset V) (A : Set V) (u : Terminals V w)
    (X : Finset V) (d e : Bool) (g : G) : Prop :=
  ∃ i j, Trip f γ (outside R A X) Set.univ (u (d,i)) (mate (u (e,j))) g

def Pass (f : I → Dart V) (γ : I → G) (R : Finset V) (A : Set V) (u : Terminals V w)
    (h : ℕ) (H : AddSubgroup G) : Prop :=
  ∀ X : Finset V, X.card ≤ h →
    (∀ d, ∃ a, Out f γ R A u X d d a) ∧
    ∀ D : AddSubgroup G, (∀ a, Out f γ R A u X true false a → a ∈ D) →
      (∀ a b, Out f γ R A u X true true a → Out f γ R A u X false false b → a+b ∈ D) →
        H ≤ D

def Protected (f : I → Dart V) (γ : I → G) (R : Finset V) (A : Set V)
    (u : Terminals V w) (h : ℕ) : Prop :=
  ∀ P : Finset (Port w), (P.filter fun i ↦ i.1).card = (P.filter fun i ↦ !i.1).card →
    P.card ≤ 4*h → ∃ T : Finset I, (∑ i ∈ T, Values f i) = -(∑ j ∈ P, atom (u j)) ∧
      (∑ i ∈ T, γ i) = 0 ∧
      ∀ i ∈ T, (f i).tail.1 ∈ R ∧ (f i).head.1 ∈ R ∧ ((f i).tail.1 ∈ A ∨ (f i).head.1 ∈ A)

def Goal (f : I → Dart V) (γ : I → G) (R : Finset V) (H : AddSubgroup G) (p h b : ℕ) : Prop :=
  ∃ (V' I' : Type) (_ : Fintype V') (_ : Fintype I') (w : ℕ)
      (f' : I' → Dart V') (γ' : I' → G) (τ : Terminals V' w),
      (lift (Set.range f')).Pack univ p ∧ Separated τ ∧ Leaves f' τ ∧ Detects f' γ' τ b H ∧
      ∀ g, OpenWord f' γ' τ h g → Realized f γ R g

namespace Stub

variable (f R A) (u : Terminals V w)

abbrev Site (V : Type) (w : ℕ) := V ⊕ Port w
abbrev Main := {i : I // (f i).tail.1 ∈ R ∧ (f i).head.1 ∈ R ∧
    (f i).tail.1 ∉ A ∧ (f i).head.1 ∉ A}
abbrev Edge (w : ℕ) := Main f R A ⊕ Port w

def old (x : State V) : State (Site V w) := (.inl x.1,x.2)
def leaves (V : Type) (w : ℕ) : Terminals (Site V w) w := fun i ↦ (.inr i,true)

def arc : Edge f R A w → Dart (Site V w)
  | .inl i => ⟨old (f i).tail,old (f i).head,fun eq ↦ (f i).diff (Sum.inl.inj eq)⟩
  | .inr j => ⟨leaves V w j,old (u j),by simp [leaves,old]⟩

def label (γ : I → G) : Edge f R A w → G
  | .inl i => γ i
  | .inr _ => 0

theorem law : Leaves (arc f R A u) (leaves V w) := by
  rintro z x y ⟨i,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ <;> cases i <;> simp [arc,leaves,mate,old]

def retract : State (Site V w) → State V
  | (.inl i,d) => (i,d)
  | (.inr j,d) => if d then u j else mate (u j)

theorem flip (x : State (Site V w)) : retract u (mate x) = mate (retract u x) := by
  rcases x with ⟨i|j,_|_⟩ <;> simp [retract,mate]

variable {f R A u} [Fintype V]

def base (S : Finset (State (Site V w))) := univ.filter fun x : State V ↦ old x ∈ S

private theorem projection {S : Finset (State (Site V w))}
    {x y : State (Site V w)} (hx : x ∈ S) (hy : y ∈ S)
    (edge : (lift (Set.range (arc f R A u))).adj x y) :
    retract u x ∈ base S ∧ retract u y ∈ base S ∧
    (retract u x = retract u y ∨ (lift (Set.range f)).adj (retract u x) (retract u y)) := by
  have mem {x : State V} (h : old x ∈ S) : x ∈ base S := mem_filter.mpr ⟨mem_univ _,h⟩
  obtain ⟨e,⟨i,rfl⟩,go⟩ := edge
  cases i with
  | inl i =>
    rcases go with (⟨rfl,rfl⟩|⟨rfl,rfl⟩)|(⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact ⟨mem hx,mem hy,.inr ⟨_,⟨i,rfl⟩,.inl (.inl ⟨rfl,rfl⟩)⟩⟩
    · exact ⟨mem hx,mem hy,.inr ⟨_,⟨i,rfl⟩,.inl (.inr ⟨rfl,rfl⟩)⟩⟩
    · exact ⟨mem hx,mem hy,.inr ⟨_,⟨i,rfl⟩,.inr (.inl ⟨rfl,rfl⟩)⟩⟩
    exact ⟨mem hx,mem hy,.inr ⟨_,⟨i,rfl⟩,.inr (.inr ⟨rfl,rfl⟩)⟩⟩
  | inr j =>
    rcases go with (⟨rfl,rfl⟩|⟨rfl,rfl⟩)|(⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact ⟨mem hy,mem hy,.inl rfl⟩
    · exact ⟨mem hx,mem hx,.inl rfl⟩
    · exact ⟨mem hx,mem hx,.inl rfl⟩
    exact ⟨mem hy,mem hy,.inl rfl⟩

private theorem negative {S : Finset (State (Site V w))}
    (_stable : (lift (Set.range (arc f R A u))).Stable S)
    (bad : (lift (Set.range (arc f R A u))).Bad S) :
    (lift (Set.range f)).Bad (base S) := by
  obtain ⟨_,x,ne,k,_,path⟩ := bad
  have aux {x y n} (p : (lift (Set.range (arc f R A u))).Walk S n x y) :
      x = y ∨ ∃ m, (lift (Set.range f)).Walk (base S) m (retract u x) (retract u y) := by
    induction p with
    | here => exact Or.inl rfl
    | step hx edge path ih =>
      obtain ⟨a,b,c⟩ := projection hx path.left edge
      right
      rcases ih with rfl | ⟨m,path⟩
      · rcases c with eq|edge
        · rw [eq]; exact ⟨_,.here b⟩
        exact ⟨_,.step a edge (.here b)⟩
      rcases c with eq|edge
      · rw [eq]; exact ⟨_,path⟩
      exact ⟨_,.step a edge path⟩
  obtain ⟨m,p⟩ := (aux path).resolve_left (Ne.symm ne)
  change (lift (Set.range f)).Walk _ _ _ (retract u (mate x)) at p
  rw [flip] at p
  exact ⟨m,_,mate_distinct _,m,le_rfl,p⟩

theorem packing (u : Terminals V w) (R : Finset V) (A : Set V)
    (pack : (lift (Set.range f)).Pack univ p) :
    (lift (Set.range (arc f R A u))).Pack univ p := by
  intro T good sep
  have valid (s) (hs : s ∈ T) := negative (good s hs).2.1 (good s hs).2.2
  have apart {s z} (hs : s ∈ T) (hz : z ∈ T) (ne : s ≠ z) : Disjoint (base s) (base z) :=
    disjoint_left.mpr fun _ ha hb ↦ disjoint_left.mp (sep s hs z hz ne)
      (mem_filter.mp ha).2 (mem_filter.mp hb).2
  have inj : Set.InjOn (base (V := V) (w := w)) (↑T) := by
    intro s hs z hz eq
    by_contra ne
    obtain ⟨_,_,_,_,_,path⟩ := valid s hs
    exact disjoint_left.mp (apart hs hz ne) path.left (eq ▸ path.left)
  rw [← card_image_of_injOn inj]
  apply pack
  · intro s hs
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hs
    exact ⟨subset_univ _,fun _ h ↦ mem_filter.mpr ⟨mem_univ _,
      (good _ hz).2.1 _ (mem_filter.mp h).2⟩,valid _ hz⟩
  intro s hs z hz ne
  obtain ⟨s,hs₁,rfl⟩ := mem_image.mp hs
  obtain ⟨z,hz₁,rfl⟩ := mem_image.mp hz
  exact apart hs₁ hz₁ (fun eq ↦ ne (congrArg _ eq))

end Stub

end GroupOptimization.DeltaModularIP.Shared.Flow.Equality.Geometry

end

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Equality.Geometry

open Finset GainGraphs DirectedPaths
open scoped Classical

variable {V I G : Type} [AddCommGroup G] {f : I → Dart V} {γ : I → G}
    {R X : Finset V} {x y z : State V} {a b : G} {A B : Set V} {E F : Set I}
    {w h p l t n : ℕ}

/-- A nonempty trip whose physical edges may be used once each. The restriction
on sites concerns only vertices after the start. -/
structure Track (f : I → Dart V) (γ : I → G) (A : Set V)
    (x y : State V) (g : G) : Prop where
  last : y.1 ∈ A
  trip : Trip f γ (insert x.1 A) Set.univ x y g
  word : ∃ T : Finset I, (∑ i ∈ T,Values f i) = atom x - atom y ∧ (∑ i ∈ T,γ i) = g ∧
    ∀ i ∈ T, ∃ u v a b, (f i).Goes u v ∧ v.1 ∈ A ∧
      Trip f γ (insert x.1 A) Set.univ x u a ∧
      Trip f γ (insert x.1 A) Set.univ v y b ∧ a + γ i + b = g

namespace Track

variable {C : Set V}

theorem single (γ : I → G) {i} (e : (f i).Goes x y) (hy : y.1 ∈ A) :
    Track f γ A x y (γ i) := by
  refine ⟨hy,.single (.inl rfl) (.inr hy) (Set.mem_univ _) e,{i},?_,by simp,?_⟩
  · simpa [Values] using e.value
  intro j hj
  obtain rfl := mem_singleton.mp hj
  exact ⟨x,y,0,0,e,hy,.nil (.inl rfl),.nil (.inr hy),by simp⟩

theorem mono (t : Track f γ A x y a) (sub : A ⊆ B) : Track f γ B x y a := by
  have le : insert x.1 A ⊆ insert x.1 B := Set.insert_subset_insert sub
  obtain ⟨T,w,g,h⟩ := t.word
  refine ⟨sub t.last,t.trip.mono le le_rfl,T,w,g,fun i hi ↦ ?_⟩
  obtain ⟨u,v,c,d,e,mem,l,r,eq⟩ := h i hi
  exact ⟨u,v,c,d,e,sub mem,l.mono le le_rfl,r.mono le le_rfl,eq⟩

theorem within (t : Track f γ A x y a) (hx : x.1 ∈ B) (sub : A ⊆ B) :
    Trip f γ B Set.univ x y a := t.trip.mono (Set.insert_subset hx sub) le_rfl

theorem trans (s : Track f γ A x y a) (t : Track f γ B y z b)
    (dis : ∀ u ∈ insert x.1 A, u ∉ B) (left : A ⊆ C) (right : B ⊆ C) :
    Track f γ C x z (a+b) := by
  have le : insert x.1 A ⊆ insert x.1 C := Set.insert_subset_insert left
  have ge : insert y.1 B ⊆ insert x.1 C :=
    Set.insert_subset (.inr (left s.last)) (fun _ h ↦ .inr (right h))
  have l := s.trip.mono le le_rfl
  have r := t.trip.mono ge le_rfl
  obtain ⟨T,w,g,h⟩ := s.word
  obtain ⟨U,w',g',h'⟩ := t.word
  have apart : Disjoint T U := by
    apply disjoint_left.mpr
    intro i hi hi'
    obtain ⟨u,v,_,_,e,mem,p,_⟩ := h i hi
    obtain ⟨u',v',_,_,e',mem',_⟩ := h' i hi'
    apply dis v'.1 _ mem'
    have a := p.last
    rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases e' with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact .inr mem
    · exact a
    · exact a
    exact .inr mem
  refine ⟨right t.last,l.trans r,T ∪ U,?_,by rw [sum_union apart,g,g'],fun i hi ↦ ?_⟩
  · rw [sum_union apart,w,w']; abel
  rcases mem_union.mp hi with hi|hi
  · obtain ⟨u,v,c,d,e,mem,p,q,eq⟩ := h i hi
    exact ⟨u,v,c,_,e,left mem,p.mono le le_rfl,(q.mono le le_rfl).trans r,
      by rw [← add_assoc,eq]⟩
  obtain ⟨u,v,c,d,e,mem,p,q,eq⟩ := h' i hi
  exact ⟨u,v,_,d,e,right mem,l.trans (p.mono ge le_rfl),q.mono ge le_rfl,
    by rw [← eq]; abel⟩

open Relation

abbrev Direct (f : I → Dart V) (S : Set (State V)) :=
  ReflTransGen (fun x y ↦ (directed f).Adj x y ∧ y ∈ S)

private theorem erase {S : Set (State V)} (p : Direct f S x y) :
    Direct f (S \ {x}) x y := by
  induction p with
  | refl => exact .refl
  | @tail u v _ e ih =>
    by_cases eq : v = x
    · subst v; exact .refl
    exact ih.tail ⟨e.1,e.2,eq⟩

theorem of_direct {x : State V} (γ : I → G) {S : Set (State V)}
    (fin : S.Finite) (inj : Set.InjOn Prod.fst S) (start : x.1 ∉ Prod.fst '' S) (finish : y ∈ S)
    (p : Direct f S x y) : ∃ a, Track f γ (Prod.fst '' S) x y a := by
  rcases p.cases_head with eq|⟨u,⟨⟨i,e⟩,hu⟩,rest⟩
  · exact (start ⟨_,finish,congrArg Prod.fst eq.symm⟩).elim
  by_cases eq : u = y
  · subst u; exact ⟨_,single γ e ⟨_,hu,rfl⟩⟩
  have sub : S \ {u} ⊆ S := Set.sdiff_subset
  have safe : u.1 ∉ Prod.fst '' (S \ {u}) := by
    rintro ⟨v,hv,same⟩
    exact hv.2 (inj hv.1 hu same)
  obtain ⟨b,q⟩ := of_direct γ (fin.subset sub) (inj.mono sub) safe ⟨finish,Ne.symm eq⟩ (erase rest)
  have step := single γ e (Set.mem_singleton u.1)
  exact ⟨_,step.trans q (by
    rintro v (rfl|hv) hit
    · exact start (Set.image_mono sub hit)
    obtain rfl := Set.mem_singleton_iff.mp hv
    exact safe hit) (Set.singleton_subset_iff.mpr ⟨_,hu,rfl⟩) (Set.image_mono sub)⟩
termination_by S.ncard
decreasing_by
  exact Set.ncard_lt_ncard (s := S \ {u}) (t := S) ⟨sub,fun h ↦ (h hu).2 rfl⟩ fin

end Track

end GroupOptimization.DeltaModularIP.Shared.Flow.Equality.Geometry

end

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Equality.Geometry

open Finset GainGraphs DirectedPaths
open scoped Classical

variable {V I G : Type} [AddCommGroup G] {f : I → Dart V} {γ : I → G}
    {R X : Finset V} {x y z : State V} {a b : G} {A B : Set V} {E F : Set I}
    {w h p l t n : ℕ}

namespace Stub

variable {u : Terminals V w} {H : AddSubgroup G}

private theorem splitSum {D J B : Type} [AddCommMonoid B] (S : Finset (D ⊕ J))
    (f : D ⊕ J → B) :
    ∑ a ∈ S, f a = (∑ a ∈ S.toLeft, f (.inl a)) + ∑ c ∈ S.toRight, f (.inr c) := by
  have eq : S.toLeft.disjSum S.toRight = S := by
    ext x
    cases x <;> simp
  exact (congrArg (fun T ↦ ∑ a ∈ T, f a) eq.symm).trans (sum_disjSum _ _ _)

theorem realize (link : Protected f γ R A u h)
    (word : OpenWord (arc f R A u) (label f R A γ) (leaves V w) h a) :
    Realized f γ R a := by
  obtain ⟨S,P,eq,size,bal,cost⟩ := word
  rw [splitSum] at bal cost
  have same : S.toRight = P := by
    ext j
    have q := congrFun bal (Sum.inr j)
    simp [Values,Dart.val,atom,arc,old,leaves,sgn] at q
    simp only [mem_toRight]
    split_ifs at q <;> simp_all only [zero_ne_one,one_ne_zero]
  rw [same] at bal
  obtain ⟨T,net,zero,under⟩ := link P eq size
  have dis : Disjoint (S.toLeft.image Subtype.val) T := by
    apply disjoint_left.mpr
    intro i hi ht
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    exact (under j ht).2.2.elim j.property.2.2.1 j.property.2.2.2
  refine ⟨S.toLeft.image Subtype.val ∪ T,?_,?_,?_⟩
  · rw [sum_union dis,sum_image (fun _ _ _ _ eq ↦ Subtype.ext eq),net]
    funext v
    have q := congrFun bal (Sum.inl v)
    simpa [sum_apply,Values,Dart.val,atom,arc,old,leaves,sub_eq_add_neg] using q
  · rw [sum_union dis,sum_image (fun _ _ _ _ eq ↦ Subtype.ext eq),zero,add_zero]
    simpa [label] using cost
  intro i hi
  rcases mem_union.mp hi with hi|hi
  · obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    exact ⟨j.property.1,j.property.2.1⟩
  exact ⟨(under i hi).1,(under i hi).2.1⟩

def lower (u : Terminals V w) : Site V w → V := Sum.elim id (fun i ↦ (u i).1)

variable {Z : Finset (Site V w)}

private theorem liftTrip [Fintype V]
    (t : Trip f γ (outside R A (Z.image (lower u))) Set.univ x y a) :
    Trip (arc f R A u) (label f R A γ) (↑Zᶜ) Set.univ (old x) (old y) a := by
  have safe {x : State V} (hx : x.1 ∈ outside R A (Z.image (lower u))) :
      (old (w := w) x).1 ∈ (↑Zᶜ : Set _) :=
    mem_compl.mpr fun h ↦ (mem_sdiff.mp hx.1).2 (mem_image_of_mem (lower u) h)
  induction t with
  | nil hx => exact .nil (safe hx)
  | @head x y z g hx i _ e t ih =>
    have hy := t.first
    have valid : (f i).tail.1 ∈ R ∧ (f i).head.1 ∈ R ∧ (f i).tail.1 ∉ A ∧ (f i).head.1 ∉ A := by
      rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact ⟨(mem_sdiff.mp hx.1).1,(mem_sdiff.mp hy.1).1,hx.2,hy.2⟩
      exact ⟨(mem_sdiff.mp hy.1).1,(mem_sdiff.mp hx.1).1,hy.2,hx.2⟩
    apply Trip.head (safe hx) (i := .inl ⟨i,valid⟩) (Set.mem_univ _) _ ih
    exact e.imp (fun z ↦ ⟨congrArg old z.1,congrArg old z.2⟩)
      (fun z ↦ ⟨congrArg old z.1,congrArg old z.2⟩)

theorem passage [Fintype V] {d e : Bool}
    (out : Out f γ R A u (Z.image (lower u)) d e a) :
    Passage (arc f R A u) (label f R A γ) (leaves V w) Z d e a := by
  obtain ⟨i,j,t⟩ := out
  have safe (z : Port w) (hz : (u z).1 ∈ outside R A (Z.image (lower u))) :
      (leaves V w z).1 ∈ (↑Zᶜ : Set _) :=
    mem_compl.mpr fun h ↦ (mem_sdiff.mp hz.1).2 (mem_image_of_mem (lower u) h)
  have around : Trip (arc f R A u) (label f R A γ) (↑Zᶜ) Set.univ
      (leaves V w (d,i)) (mate (leaves V w (e,j))) a := by
    have h := liftTrip t
    have p := h.trans (Trip.single (y := mate (leaves V w (e,j))) (i := .inr (e,j)) h.last (safe _ t.last)
      (Set.mem_univ _) (Or.inr ⟨rfl,rfl⟩))
    have q := Trip.head (f := arc f R A u) (γ := label f R A γ) (i := .inr (d,i)) (safe _ t.first) (Set.mem_univ _)
      (Or.inl ⟨rfl,rfl⟩) p
    simpa [label] using q
  obtain ⟨W,start,stop,price,avoid⟩ := around.walk
  exact ⟨i,j,W,start,stop,fun v hv h ↦ mem_compl.mp (avoid v hv) (in_both.mp h),price⟩

theorem finish [Fintype V] [Fintype I] {b : ℕ}
    (pack : (lift (Set.range f)).Pack univ p)
    (link : Protected f γ R A u h) (proof : Pass f γ R A u b H) : Goal f γ R H p h b := by
  refine ⟨_,_,inferInstance,inferInstance,_,arc f R A u,label f R A γ,leaves V w,
    packing _ _ _ pack,fun _ _ h ↦ Sum.inr.inj h,law _ _ _ _,?_,fun _ ↦ realize link⟩
  intro Z sz
  obtain ⟨allD,det⟩ := proof (Z.image (lower u)) (card_image_le.trans sz)
  refine ⟨fun d ↦ ?_,det _ (fun a h ↦ AddSubgroup.subset_closure (.inl (passage h)))
    (fun a b h k ↦ AddSubgroup.subset_closure (.inr ⟨a,b,passage h,passage k,rfl⟩))⟩
  obtain ⟨a,h⟩ := allD d
  exact ⟨a,passage h⟩

end Stub

end GroupOptimization.DeltaModularIP.Shared.Flow.Equality.Geometry

end

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Equality.Geometry

open Finset GainGraphs DirectedPaths
open scoped Classical

variable {V I G : Type} [AddCommGroup G] {f : I → Dart V} {γ : I → G}
    {R X : Finset V} {x y z : State V} {a b : G} {A B : Set V} {E F : Set I}
    {w h p l t n : ℕ}

open FenceClosure

variable {s : ℕ} {wrap : Bool}

abbrev Grid (s : ℕ) (wrap : Bool) := FenceClosure.Board (2*s) s (fun _ ↦ True) (fun j k ↦ wrap ∧ j = k)

abbrev Loc (s : ℕ) := Fin (2*s) × Fin s

def Anchors (f : I → Dart V) (R : Finset V) (l : ℕ) (root : Loc s → State V) :=
  ∀ X : Finset V, X.card ≤ l → ∀ T, Hub f (R \ X) T →
    (univ.filter fun j ↦ ∃ i, root (i,j) ∉ T).card ≤ 78*X.card

def Picture (f : I → Dart V) (R : Finset V) (l s : ℕ) (wrap : Bool) : Prop :=
  ∃ D ≤ inside f R, ∃ N : InModel D (Grid s wrap),
    Anchors f R l N.root ∧ ∀ i j, ∀ x ∈ N.bag i, ∀ y ∈ N.bag j, x.1 = y.1 → x = y

structure Deck (f : I → Dart V) (γ : I → G) (R : Finset V) (l s : ℕ) (wrap : Bool) where
  root : Loc s → State V
  row : V → ℕ
  col : V → ℕ
  mem : ∀ i, (root i).1 ∈ R
  row_root : ∀ i, row (root i).1 = i.1.val
  col_root : ∀ i, col (root i).1 = i.2.val
  anchor : Anchors f R l root
  step : ∀ i j, (Grid s wrap).Adj i j →
    ∃ g, Track f γ {v | v ∈ R ∧ row v = j.1.val ∧ col v = j.2.val} (root i) (root j) g

theorem deck [Fintype V] (γ : I → G) (pos : 2 ≤ s) (pic : Picture f R l s wrap) :
    Nonempty (Deck f γ R l s wrap) := by
  obtain ⟨D,sub,N,anchor,sheet⟩ := pic
  have le {i j} (e : (Grid s wrap).Adj i j) :
      i ≠ j ∧ Track.Direct f (N.bag j) (N.root i) (N.root j) := by
    constructor
    · rintro rfl
      rcases e with ⟨_,e⟩ | ⟨_,_,⟨_,e⟩|⟨_,e⟩⟩ | ⟨e,k,_⟩ <;> omega
    have lift {x y} (p : Route D (N.bag j) x y) : Track.Direct f (N.bag j) x y := by
      induction p with
      | refl => exact .refl
      | tail _ h ih => exact ih.tail ⟨(sub h.1).2.2,h.2⟩
    exact lift (N.route e)
  have mem (i : Loc s) : (N.root i).1 ∈ R := by
    have ends {x y} {A : Set (State V)} (p : Route D A x y) (ne : x ≠ y) : x.1 ∈ R ∧ y.1 ∈ R := by
      constructor
      · rcases p.cases_head with eq|⟨_,a,_⟩
        · contradiction
        exact (sub a.1).1
      cases p with
      | refl => contradiction
      | tail _ h => exact (sub h.1).2.1
    by_cases h : i.1.val + 1 < 2*s
    · let j : Loc s := (⟨_,h⟩,i.2)
      have e : (Grid s wrap).Adj i j := .inl ⟨rfl,rfl⟩
      exact (ends (N.route e) (N.root_injective.ne (le e).1)).1
    let j : Loc s := (⟨i.1.val-1,by omega⟩,i.2)
    have e : (Grid s wrap).Adj j i := .inl ⟨rfl,by dsimp [j]; omega⟩
    exact (ends (N.route e) (N.root_injective.ne (le e).1)).2
  let tag (v : V) : Loc s := if h : ∃ j, v ∈ Prod.fst '' N.bag j then h.choose
    else (⟨0,by omega⟩,⟨0,by omega⟩)
  have key {i} {v} (hit : v ∈ Prod.fst '' N.bag i) : tag v = i := by
    have yes : ∃ j, v ∈ Prod.fst '' N.bag j := ⟨i,hit⟩
    rw [show tag v = yes.choose by simp only [tag,dite_eq_left yes]]
    obtain ⟨x,hx,a⟩ := yes.choose_spec
    obtain ⟨y,hy,b⟩ := hit
    exact N.unique hx ((sheet _ _ x hx y hy (a.trans b.symm)).symm ▸ hy)
  have atRoot (i) : tag (N.root i).1 = i := key ⟨_,N.mem i,rfl⟩
  refine ⟨N.root,fun v ↦ (tag v).1.val,fun v ↦ (tag v).2.val,mem,
    fun i ↦ by rw [atRoot],fun i ↦ by rw [atRoot],anchor,fun i j e ↦ ?_⟩
  obtain ⟨ne,_⟩ := le e
  have safe : (N.root i).1 ∉ Prod.fst '' N.bag j :=
    fun h ↦ ne ((atRoot i).symm.trans (key h))
  have shrink {x y} (p : Route D (N.bag j) x y) :
      Track.Direct f {v | v ∈ N.bag j ∧ v.1 ∈ R} x y := by
    induction p with
    | refl => exact .refl
    | tail _ h ih => exact ih.tail ⟨(sub h.1).2.2,h.2,(sub h.1).2.1⟩
  obtain ⟨g,t⟩ := Track.of_direct (S := {v | v ∈ N.bag j ∧ v.1 ∈ R}) (x := N.root i) (y := N.root j) γ (Set.toFinite _)
    (fun x hx y hy h ↦ sheet _ _ x hx.1 y hy.1 h)
    (fun h ↦ safe (Set.image_mono (show {v | v ∈ N.bag j ∧ v.1 ∈ R} ⊆ N.bag j from fun _ k ↦ k.1) h)) ⟨N.mem j,mem j⟩ (shrink (N.route e))
  refine ⟨g,t.mono ?_⟩
  rintro _ ⟨v,hv,rfl⟩
  have eq : tag v.1 = j := key ⟨v,hv.1,rfl⟩
  exact ⟨hv.2,by rw [eq],by rw [eq]⟩

theorem picture (hs : 2 ≤ s) (p : HubBoard f R l 78 s) : Picture f R l s false := by
  obtain ⟨D,sub,⟨A,free,sheet⟩,F,anc⟩ := p
  obtain ⟨N,root,cover⟩ := meshModel F
  let M : InModel D (Grid s false) :=
    ⟨N.bag,N.root,N.mem,N.unique,by
      intro i j h
      apply N.route
      rcases h with a|b|⟨_,_,absurd,_⟩
      · exact .inl a
      · exact .inr (.inl b)
      contradiction⟩
  refine ⟨D,sub,M,?_,?_⟩
  · intro X sz T hub
    apply le_trans (card_le_card _) (anc _ sz T hub)
    intro j hj
    obtain ⟨i,ne⟩ := (mem_filter.mp hj).2
    have mem : N.root (i,j) ∈ (F.cols.paths j).verts := by
      rw [root]
      exact (F.onCol i j).sublist.subset (List.getLast_mem _)
    exact mem_filter.mpr ⟨mem_univ _,_,mem,ne⟩
  intro i j x hx y hy eq
  have a := Mesh.on_sheet sheet hs F x (cover i x hx)
  have b := Mesh.on_sheet sheet hs F y (cover j y hy)
  exact (mate_cases eq).resolve_right (fun e ↦ free _ b (e ▸ a))

end GroupOptimization.DeltaModularIP.Shared.Flow.Equality.Geometry

end

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Equality.Geometry

open Finset GainGraphs DirectedPaths
open scoped Classical

variable {V I G : Type} [AddCommGroup G] {f : I → Dart V} {γ : I → G}
    {R X : Finset V} {x y z : State V} {a b : G} {A B : Set V} {E F : Set I}
    {w h p l t n : ℕ}

/-- A site on a zero-gain trip from the upper to the lower buffer. -/
def Access (f : I → Dart V) (γ : I → G) (A : Set V) (pole : Bool → State V)
    (x : State V) (a : G) : Prop :=
  Trip f γ A Set.univ (mate (pole false)) x a ∧ Trip f γ A Set.univ x (pole true) (-a)

/-- Common geometry of a rectangular fence and the sector of a cylinder.
The roots are significantly more numerous than the allowed deletions.
On each side a tip is farther out than the corresponding pole. -/
structure Rack (f : I → Dart V) (γ : I → G) (R : Finset V) (h l t : ℕ) where
  n : ℕ
  many : 400*l < n
  w : ℕ
  port : Fin t → Terminals V w
  bulk : Fin t → Set V
  pole : Fin n → Bool → State V
  tip : Fin n → Bool → State V
  mid : Fin n → State V
  dirty : Finset V → Finset (Fin t)
  hit : ∀ X, (dirty X).card ≤ X.card
  miss : Finset V → Finset (Fin n)
  loss : ∀ X, X.card ≤ l → (miss X).card ≤ 100*X.card
  mono : ∀ ⦃X Y : Finset V⦄, X ⊆ Y → miss X ⊆ miss Y
  hub : ∀ X, X.card ≤ l → ∀ T, Hub f (R \ X) T → ∀ j, j ∉ miss X →
    mid j ∈ T ∧ ∀ d, pole j d ∈ T ∧ tip j d ∈ T
  apart : Pairwise (fun i j ↦ Disjoint (bulk i) (bulk j))
  link : ∀ i, Protected f γ R (bulk i) (port i) h
  center : ∀ i X, X.card ≤ l → ∀ j, j ∉ miss X → ∀ k, k ∉ miss X →
    Access f γ (outside R (bulk i) X) (pole k) (mid j) 0
  outer : ∀ i X, X.card ≤ l → ∀ j, j ∉ miss X → ∀ k, k ∉ miss X → ∀ d,
    Connect f (outside R (bulk i) X) (pole j d) (tip k d) ∧
    Connect f (outside R (bulk i) X) (mate (tip k (!d))) (pole j d)
  exit : ∀ i X, X.card ≤ l → ∀ k, k ∉ miss X → ∀ d, ∃ z,
    Trip f γ (outside R (bulk i) X) Set.univ (port i (d,z)) (pole k d) 0
  contact : ∀ i, ∀ v ∈ bulk i, ∃ (x : State V) (a : G), x.1 = v ∧
    ∀ j, j ≠ i → ∀ X, X.card ≤ l → i ∉ dirty X → ∀ k, k ∉ miss X →
      Access f γ (outside R (bulk j) X) (pole k) x a

namespace Rack

variable (M : Rack f γ R h l t)

def around (i : Fin t) (X : Finset V) := outside R (M.bulk i) X

def Wrap : Prop := ∀ i X, X.card ≤ l → ∀ k, k ∉ M.miss X → ∀ d,
  Connect f (M.around i X) (M.pole k d) (mate (M.pole k (!d)))

def Turns (i : Fin t) (X : Finset V) (d : Bool) : Prop :=
  ∃ j, j ∉ M.miss X ∧ ∃ k, k ∉ M.miss X ∧
    Connect f (M.around i X) (M.pole j d) (mate (M.pole k d))

theorem clean (X : Finset V) (sz : X.card ≤ l) : ∃ k, k ∉ M.miss X := by
  by_contra! fail
  have big := card_le_card (s := univ) (t := M.miss X) (fun i _ ↦ fail i)
  rw [card_univ,Fintype.card_fin] at big
  have h := M.loss X sz
  have hn := M.many
  omega

variable {M} {i : Fin t} {d : Bool}

theorem turn_trip (sz : X.card ≤ l) (turn : M.Turns i X d) :
    ∃ a, Out f γ R (M.bulk i) (M.port i) X d d a := by
  obtain ⟨j,hj,k,hk,path⟩ := turn
  obtain ⟨g,u⟩ := Trip.exists_gain γ path
  obtain ⟨s,hs⟩ := M.exit i X sz j hj d
  obtain ⟨t,ht⟩ := M.exit i X sz k hk d
  exact ⟨_,s,t,(hs.trans u).trans ht.flip⟩

end Rack

end GroupOptimization.DeltaModularIP.Shared.Flow.Equality.Geometry

end

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Equality.Geometry

open Finset GainGraphs DirectedPaths
open scoped Classical

variable {V I G : Type} [AddCommGroup G] {f : I → Dart V} {γ : I → G}
    {R X : Finset V} {x y z : State V} {a b : G} {A B : Set V} {E F : Set I}
    {w h p l t n : ℕ}

private theorem line (u : Fin n → State V) (cell : Fin n → Set V)
    (uniq : ∀ ⦃i j v⦄, v ∈ cell i → v ∈ cell j → i = j)
    (atRoot : ∀ i, (u i).1 ∈ cell i)
    (step : ∀ i j : Fin n, i.val + 1 = j.val → ∃ g, Track f γ (cell j) (u i) (u j) g) :
    ∃ F : Fin n → G, ∀ i j, i < j → ∀ A : Set V,
      (∀ k, i < k → k ≤ j → cell k ⊆ A) → Track f γ A (u i) (u j) (F j-F i) := by
  choose! g ok using step
  let cost (i : ℕ) : G := if h : i+1 < n then g ⟨i,by omega⟩ ⟨i+1,h⟩ else 0
  let F (i : Fin n) := ∑ j ∈ range i.val, cost j
  have next (i j : Fin n) (eq : i.val + 1 = j.val) :
      Track f γ (cell j) (u i) (u j) (F j - F i) := by
    have he : cost i.val = g i j := by
      have h : i.val+1 < n := by omega
      dsimp only [cost]
      rw [dite_eq_left h,show (⟨i.val+1,h⟩ : Fin n) = j from Fin.ext eq]
    have price : F j - F i = g i j := by
      unfold F
      rw [← eq,sum_range_succ,he,add_sub_cancel_left]
    rw [price]; exact ok i j eq
  refine ⟨F,fun i j hij ↦ ?_⟩
  obtain ⟨j,hj⟩ := j
  induction j with
  | zero => change i.val < 0 at hij; omega
  | succ j ih =>
    intro A inside
    let k : Fin n := ⟨j,by omega⟩
    let r : Fin n := ⟨j+1,hj⟩
    have endStep := next k r rfl
    have le : i ≤ k := by change i.val < j+1 at hij; exact Nat.le_of_lt_succ hij
    rcases le.eq_or_lt with eq|lt
    · have h := endStep.mono (inside r hij le_rfl)
      rwa [← eq] at h
    let B := {v | ∃ z, i < z ∧ z ≤ k ∧ v ∈ cell z}
    have first : Track f γ B (u i) (u k) (F k - F i) :=
      ih k.isLt lt B (fun z hz h _ hv ↦ ⟨z,hz,h,hv⟩)
    have cost : F r - F i = F k - F i + (F r - F k) := by abel
    rw [cost]
    refine first.trans endStep ?_ ?_ (inside r hij le_rfl)
    · rintro v (eq|⟨z,_,hle,hz⟩) h
      · have := uniq (atRoot i) (eq ▸ h)
        exact (ne_of_lt hij) this
      have := uniq hz h
      exact (ne_of_lt (hle.trans_lt (show k < r by exact Nat.lt_succ_self _))) this
    rintro v ⟨z,h₁,h₂,hz⟩
    exact inside z h₁ (h₂.trans (by exact Nat.le_succ _)) hz

variable {s : ℕ} {wrap : Bool}
namespace Deck

variable (M : Deck f γ R l s wrap)

def cell (i : Fin (2*s)) (j : Fin s) := {v | v ∈ R ∧ M.row v = i.val ∧ M.col v = j.val}

theorem cell_mem (i j) : (M.root (i,j)).1 ∈ M.cell i j :=
  ⟨M.mem _,M.row_root _,M.col_root _⟩

theorem vertical (j : Fin s) :
    ∃ F : Fin (2*s) → G, ∀ i k, i < k →
      Track f γ {v | v ∈ R ∧ i.val < M.row v ∧ M.row v ≤ k.val ∧ M.col v = j.val}
        (M.root (i,j)) (M.root (k,j)) (F k-F i) := by
  obtain ⟨F,path⟩ := line (fun i ↦ M.root (i,j)) (fun i ↦ M.cell i j)
    (fun _ _ _ a b ↦ Fin.ext (a.2.1.symm.trans b.2.1)) (fun i ↦ M.cell_mem i j)
    (fun i k h ↦ M.step (i,j) (k,j) (.inl ⟨rfl,h⟩))
  refine ⟨F,fun i k h ↦ path i k h _ ?_⟩
  intro z hl hu v hv
  exact ⟨hv.1,by rw [hv.2.1];exact hl,by rw [hv.2.1];exact hu,hv.2.2⟩

theorem right (i : Fin (2*s)) (even : i.val % 2 = 0) :
    ∃ F : Fin s → G, ∀ j k, j < k →
      Track f γ {v | v ∈ R ∧ M.row v = i.val ∧ j.val < M.col v ∧ M.col v ≤ k.val}
        (M.root (i,j)) (M.root (i,k)) (F k-F j) := by
  obtain ⟨F,path⟩ := line (fun j ↦ M.root (i,j)) (M.cell i)
    (fun _ _ _ a b ↦ Fin.ext (a.2.2.symm.trans b.2.2)) (fun j ↦ M.cell_mem i j)
    (fun j k h ↦ M.step (i,j) (i,k) (.inr (.inl ⟨rfl,trivial,.inl ⟨even,h⟩⟩)))
  refine ⟨F,fun j k h ↦ path j k h _ ?_⟩
  intro z hl hu v hv
  exact ⟨hv.1,hv.2.1,by rw [hv.2.2];exact hl,by rw [hv.2.2];exact hu⟩

theorem left (i : Fin (2*s)) (odd : i.val % 2 = 1) :
    ∃ F : Fin s → G, ∀ j k, k < j →
      Track f γ {v | v ∈ R ∧ M.row v = i.val ∧ k.val ≤ M.col v ∧ M.col v < j.val}
        (M.root (i,j)) (M.root (i,k)) (F k-F j) := by
  obtain ⟨F,path⟩ := line (fun j : Fin s ↦ M.root (i,j.rev)) (fun j ↦ M.cell i j.rev)
    (fun _ _ _ a b ↦ Fin.rev_injective (Fin.ext (a.2.2.symm.trans b.2.2))) (fun j ↦ M.cell_mem i j.rev)
    (fun j k h ↦ M.step (i,j.rev) (i,k.rev) (.inr (.inl ⟨rfl,trivial,
      .inr ⟨odd,by simp only [Fin.val_rev];omega⟩⟩)))
  refine ⟨fun j ↦ F j.rev,fun j k h ↦ ?_⟩
  have lt : j.rev < k.rev := by simpa
  have step := path j.rev k.rev lt
  rw [Fin.rev_rev,Fin.rev_rev] at step
  apply step
  intro z hl hu v hv
  exact ⟨hv.1,hv.2.1,by rw [hv.2.2,Fin.val_rev];simp only [Fin.lt_def,Fin.le_def,Fin.val_rev] at *;omega,
    by rw [hv.2.2,Fin.val_rev];simp only [Fin.lt_def,Fin.le_def,Fin.val_rev] at *;omega⟩

end Deck

end GroupOptimization.DeltaModularIP.Shared.Flow.Equality.Geometry

end

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Equality.Geometry

open Finset GainGraphs DirectedPaths
open scoped Classical

variable {V I G : Type} [AddCommGroup G] {f : I → Dart V} {γ : I → G}
    {R X : Finset V} {x y z : State V} {a b : G} {A B : Set V} {E F : Set I}
    {w h p l t n : ℕ}

def read (d : Bool) (x : State V) := if d then x else mate x

@[simp] theorem read_true (x : State V) : read true x = x := rfl
@[simp] theorem read_false (x : State V) : read false x = mate x := rfl
@[simp] theorem read_not (d : Bool) (x : State V) : read (!d) (mate x) = read d x := by
  cases d <;> simp [mate_twice]

def value (g : G) (d : Bool) (a : G) := if d then a else g - a

namespace Rack

variable (M : Rack f γ R h l t) (i : Fin t) (X : Finset V)

/-- Information on one surviving switch, retaining its far endpoint for extensions. -/
def Entry (d : Bool) (g : G) : Prop :=
  ∃ j k, k ∉ M.miss X ∧
    Trip f γ (M.around i X) Set.univ (M.port i (d,j)) (mate (M.pole k d)) g

def Exposed (d : Bool) (x : State V) (a : G) : Prop :=
  ∀ k, k ∉ M.miss X → Access f γ (M.around i X) (M.pole k) (read d x) a

structure Test (H D : AddSubgroup G) (g k : G) : Prop where
  proper : ¬ H ≤ D
  aa : M.Entry i X true g
  bb : M.Entry i X false k
  ab : ∀ a, Out f γ R (M.bulk i) (M.port i) X true false a → a ∈ D
  pair : ∀ a b, Out f γ R (M.bulk i) (M.port i) X true true a →
    Out f γ R (M.bulk i) (M.port i) X false false b → a+b ∈ D

variable {M i X} {d e : Bool} {g k c : G} {H D : AddSubgroup G}

theorem entry (sz : X.card ≤ l) (turn : M.Turns i X d) : ∃ a, M.Entry i X d a := by
  obtain ⟨j,hj,k,hk,path⟩ := turn
  obtain ⟨g,u⟩ := Trip.exists_gain γ path
  obtain ⟨s,hs⟩ := M.exit i X sz j hj d
  exact ⟨_,s,k,hk,hs.trans u⟩

theorem Entry.out (u : M.Entry i X d g) (sz : X.card ≤ l) :
    Out f γ R (M.bulk i) (M.port i) X d d g := by
  obtain ⟨s,k,hk,p⟩ := u
  obtain ⟨j,h⟩ := M.exit i X sz k hk d
  exact ⟨s,j,by simpa [around] using p.trans h.flip⟩

private theorem through (u : M.Entry i X d g) (v : M.Entry i X e k)
    (left : ∀ j, j ∉ M.miss X → Trip f γ (M.around i X) Set.univ (mate (M.pole j d)) x a)
    (right : ∀ j, j ∉ M.miss X → Trip f γ (M.around i X) Set.univ y (M.pole j e) b)
    (middle : Trip f γ (M.around i X) Set.univ x y c) :
    Out f γ R (M.bulk i) (M.port i) X d e (g+a+c+(b+k)) := by
  obtain ⟨s,j,hj,p⟩ := u
  obtain ⟨t,l,hl,q⟩ := v
  have r := q.flip
  rw [mate_twice] at r
  exact ⟨s,t,((p.trans (left _ hj)).trans middle).trans ((right _ hl).trans r)⟩

private theorem Exposed.flip (h : M.Exposed i X d x a) :
    M.Exposed i X (!d) (mate x) a := by
  intro j hj
  rw [read_not]
  exact h j hj

theorem score (u : M.Test i X H D g k) (sz : X.card ≤ l)
    (hx : M.Exposed i X d x a) (hy : M.Exposed i X e y b)
    (path : Trip f γ (M.around i X) Set.univ x y c) :
    value g d a + c - value g e b ∈ D := by
  have aa := u.aa.out sz
  have bb := u.bb.out sz
  have eq := u.pair g k aa bb
  cases d <;> cases e <;> simp only [value, Bool.false_eq_true, ite_false, ite_true]
  · have h := through u.aa u.bb (fun j hj ↦ by simpa only [read_false,mate_twice] using (hx j hj).2.flip)
      (fun j hj ↦ by simpa only [read_false,mate_twice] using (hy j hj).1.flip) path
    convert D.sub_mem (u.ab _ h) eq using 1
    abel
  · have h := through u.aa u.aa (fun j hj ↦ by simpa only [read_false,mate_twice] using (hx j hj).2.flip)
      (fun j hj ↦ (hy j hj).2) path
    convert D.sub_mem (u.pair _ _ h bb) eq using 1
    abel
  · have h := through u.bb u.bb (fun j hj ↦ (hx j hj).1)
      (fun j hj ↦ by simpa only [read_false,mate_twice] using (hy j hj).1.flip) path
    convert D.sub_mem (D.sub_mem (u.pair _ _ aa h) eq) eq using 1
    abel
  · have h := through u.aa u.bb (fun j hj ↦ (hy j hj).2.flip)
      (fun j hj ↦ by simpa only [mate_twice,read_true] using (hx j hj).1.flip) path.flip
    convert D.sub_mem (u.ab _ h) eq using 1
    abel

private theorem climb (wrap : M.Wrap) (sz : X.card ≤ l)
    {n' : Fin M.n} (u : M.Exposed i X d x a) (hk : n' ∉ M.miss X) :
    Connect f (M.around i X) (M.pole n' d) x := by
  apply (wrap i X sz n' hk d).trans
  cases d
  · simpa only [read_false,mate_twice,Bool.not_false] using (u n' hk).2.connect.flip
  exact (u n' hk).1.connect

theorem rigid (wrap : M.Wrap) (sz : X.card ≤ l) (fail : ¬ M.Turns i X d)
    (hx : M.Exposed i X d x a) (hy : M.Exposed i X e y b)
    (path : Trip f γ (M.around i X) Set.univ x y c) : e = d := by
  by_contra ne
  have eq : (!e) = d := by cases e <;> cases d <;> simp_all
  have ry := hy.flip
  rw [eq] at ry
  obtain ⟨j,hj⟩ := M.clean X sz
  apply fail
  have rev := (climb wrap sz ry hj).flip
  rw [mate_twice] at rev
  exact ⟨j,hj,j,hj,((climb wrap sz hx hj).trans path.connect).trans rev⟩

end Rack

end GroupOptimization.DeltaModularIP.Shared.Flow.Equality.Geometry

end

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Equality.Geometry

open Finset GainGraphs DirectedPaths
open scoped Classical

variable {V I G : Type} [AddCommGroup G] {f : I → Dart V} {γ : I → G}
    {R X : Finset V} {x y z : State V} {a b : G} {A B : Set V} {E F : Set I}
    {w h p l t n : ℕ}

variable {s r c : ℕ} {wrap : Bool}

theorem fiber {C : Type} [Fintype C] (f : Fin s → C) (sz : Fintype.card C * n < s) :
    ∃ e : Fin n ↪o Fin s, ∀ i j, f (e i) = f (e j) := by
  obtain ⟨z,_,many⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to (f := f)
    (s := univ) (t := univ) (fun _ _ ↦ mem_univ _) (n := n)
    (by simpa using sz)
  obtain ⟨S,sub,card⟩ := exists_subset_card_eq many.le
  exact ⟨S.orderEmbOfFin card,fun i j ↦
    (mem_filter.mp (sub (S.orderEmbOfFin_mem card i))).2.trans
      (mem_filter.mp (sub (S.orderEmbOfFin_mem card j))).2.symm⟩

def span (h r c : ℕ) := let u := h*r+1; u+(h*(h*(h*h)))^u*c+1

def pre (i : Fin s) : Fin (2*s) := ⟨2*i.val,by omega⟩
def post (i : Fin s) : Fin (2*s) := ⟨2*i.val+1,by omega⟩

abbrev Ink (G : Type) := G × G × G × G

omit [AddCommGroup G] in
theorem rectangle [Fintype G] (bound : Fintype.card G ≤ h) (size : span h r c ≤ s)
    (rc : 0 < c) (color : Fin s → Fin s → Ink G) :
    ∃ (a : Fin r ↪o Fin s) (b : Fin c ↪o Fin s),
      (∀ i j k, color (a i) (b j) = color (a i) (b k)) ∧
      (∀ i k j, (color (a i) (b j)).1 = (color (a k) (b j)).1) := by
  let u := h*r+1
  have sz : u+(h*(h*(h*h)))^u*c+1 ≤ s := size
  have us : u ≤ s := by omega
  let t := Fin.castLEOrderEmb us
  let col (j : Fin s) (i : Fin u) := color (t i) j
  have ncol : Fintype.card (Fin u → Ink G)*c < s := by
    rw [Fintype.card_fun,Fintype.card_fin]
    have less : Fintype.card (Ink G) ≤ h*(h*(h*h)) := by
      simp only [Ink,Fintype.card_prod]
      exact Nat.mul_le_mul bound (Nat.mul_le_mul bound (Nat.mul_le_mul bound bound))
    exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left less u)).trans_lt (by omega)
  obtain ⟨b,same⟩ := fiber col ncol
  let j₀ := b ⟨0,rc⟩
  obtain ⟨a,eq⟩ := fiber (fun i ↦ (color (t i) j₀).1)
    (show Fintype.card G*r < u from Nat.lt_succ_of_le (Nat.mul_le_mul_right _ bound))
  refine ⟨a.trans t,b,fun i j k ↦ congrFun (same j k) (a i),fun i k j ↦ ?_⟩
  exact (congrArg Prod.fst (congrFun (same j ⟨0,rc⟩) (a i))).trans
    ((eq i k).trans (congrArg Prod.fst (congrFun (same ⟨0,rc⟩ j) (a k))))

def slice (R : Finset V) (row col : V → ℕ) (a b j k : ℕ) :=
  {v | v ∈ R ∧ a < row v ∧ row v ≤ b ∧ min j k ≤ col v ∧ col v ≤ max j k}

namespace Deck

variable (M : Deck f γ R l s wrap)

theorem shade [Fintype G] (bound : Fintype.card G ≤ h) (size : span h r c ≤ s)
    (rc : 0 < c) :
    ∃ (a : Fin r ↪o Fin s) (b : Fin c ↪o Fin s),
      ∀ i u : Fin r, i < u → ∀ j k : Fin c,
      Track f γ (slice R M.row M.col (post (a i)).val (post (a u)).val (b j).val (b k).val)
        (M.root (post (a i),b j)) (M.root (post (a u),b k)) 0 := by
  choose z vertical using M.vertical
  choose x right using fun i ↦ M.right (pre i) (by simp [pre])
  choose y left using fun i ↦ M.left (post i) (by simp [post])
  let ink i j : Ink G := (z j (post i),z j (pre i),x i j,y i j)
  obtain ⟨a,b,cols,rows⟩ := rectangle bound size rc ink
  refine ⟨a,b,fun i u lt j k ↦ ?_⟩
  have small : post (a i) < pre (a u) := by
    have := a.strictMono lt
    simp only [Fin.lt_def,post,pre] at *; omega
  have before : pre (a u) < post (a u) := by exact Nat.lt_succ_self _
  have up := small.trans before
  have low : (post (a i)).val < (pre (a u)).val := small
  have hi : (pre (a u)).val < (post (a u)).val := before
  have root : M.row (M.root (post (a i),b j)).1 = (post (a i)).val := M.row_root _
  have sx : M.col (M.root (post (a i),b j)).1 = (b j).val := M.col_root _
  have row : z (b j) (post (a i)) = z (b j) (post (a u)) := rows i u j
  have col := cols u j k
  simp only [ink,Prod.mk.injEq] at col
  rcases lt_trichotomy j k with lt|eq|gt
  · have smaller : (b j).val < (b k).val := b.strictMono lt
    have t := vertical (b j) _ _ small
    have q := right (a u) _ _ (b.strictMono lt)
    have z₁ := vertical (b k) _ _ before
    have join := t.trans q (C := {v | v ∈ R ∧ (post (a i)).val < M.row v ∧
        M.row v ≤ (pre (a u)).val ∧ (b j).val ≤ M.col v ∧ M.col v ≤ (b k).val}) (by
      rintro v (rfl|⟨_,_,_,eq⟩) ⟨_,_,h,_⟩ <;> omega)
      (by rintro v ⟨r,l,h,t⟩; exact ⟨r,l,h,by omega,by omega⟩)
      (by rintro v ⟨r,m,l,h⟩; exact ⟨r,by omega,by omega,l.le,h⟩)
    have eq : z (b j) (pre (a u)) - z (b j) (post (a i)) +
        (x (a u) (b k)-x (a u) (b j)) + (z (b k) (post (a u))-z (b k) (pre (a u))) = 0 := by
      rw [row,col.1,col.2.1,col.2.2.1]; abel
    rw [← eq]
    refine join.trans z₁ ?_ ?_ ?_
    · rintro v (rfl|⟨_,_,_,_⟩) ⟨_,_,_⟩ <;> omega
    · rintro v ⟨r,l,h,t,g⟩; exact ⟨r,l,by omega,by omega,by omega⟩
    rintro v ⟨r,l,h,t⟩; exact ⟨r,by omega,h,by omega,by omega⟩
  · subst k
    have t := vertical (b j) _ _ up
    rw [row,sub_self] at t
    exact t.mono (by rintro v ⟨r,l,h,t⟩; exact ⟨r,l,h,by omega,by omega⟩)
  · have t := vertical (b j) _ _ up
    have q := left (a u) _ _ (b.strictMono gt)
    have eq : z (b j) (post (a u))-z (b j) (post (a i)) +
        (y (a u) (b k)-y (a u) (b j)) = 0 := by rw [row,col.2.2.2]; abel
    rw [← eq]
    refine t.trans q ?_ ?_ ?_
    · rintro v (rfl|⟨_,_,_,eq⟩) ⟨_,_,_,h⟩ <;> omega
    · rintro v ⟨r,l,h,t⟩; exact ⟨r,l,h,by omega,by omega⟩
    rintro v ⟨r,m,l,h⟩; exact ⟨r,by omega,by omega,by omega,by omega⟩

end Deck

end GroupOptimization.DeltaModularIP.Shared.Flow.Equality.Geometry

end

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Equality.Geometry

open Finset GainGraphs DirectedPaths
open scoped Classical

variable {V I G : Type} [AddCommGroup G] {f : I → Dart V} {γ : I → G}
    {R X : Finset V} {x y z : State V} {a b : G} {A B : Set V} {E F : Set I}
    {w h p l t n : ℕ}

/-- Three disjoint candidates, each missed by the deletions made for the others. -/
structure Batch (M : Rack f γ R h l t) where
  idx : Fin 3 ↪ Fin t
  X : Fin 3 → Finset V
  Y : Finset V
  sub : ∀ j, X j ⊆ Y
  size : Y.card ≤ l
  good : ∀ i j, i ≠ j → idx j ∉ M.dirty (X i)

namespace Batch

variable {M : Rack f γ R h l t} (B : Batch M)

def free (j : Fin 3) (x : State V) := x.1 ∉ M.bulk (B.idx j)

def Mark (x : State V) (d : Bool) (a : G) : Prop :=
  ∀ j, B.free j x → M.Exposed (B.idx j) (B.X j) d x a

theorem small (j) : (B.X j).card ≤ l := (card_le_card (B.sub j)).trans B.size

theorem usable {j : Fin 3} (hx : B.free j x) (hy : x.1 ∈ (↑(R \ B.Y) : Set V)) :
    x.1 ∈ M.around (B.idx j) (B.X j) :=
  ⟨sdiff_subset_sdiff (Subset.refl _) (B.sub j) hy,hx⟩

theorem one {i j : Fin 3} (hx : ¬ B.free i x) (hy : ¬ B.free j x) : i = j := by
  by_contra ne
  exact Set.disjoint_left.mp (M.apart (B.idx.injective.ne ne))
    (not_not.mp hx) (not_not.mp hy)

theorem third (x y : State V) : ∃ j, B.free j x ∧ B.free j y := by
  by_contra! h
  have hx : ∀ i j : Fin 3, i ≠ j → ¬ B.free i x → B.free j x :=
    fun _ _ ne hi hj ↦ ne (B.one hi (fun h ↦ h hj))
  by_cases a : B.free 0 x
  · have b := h 0 a
    have c : ¬ B.free 1 x := fun c ↦ (by decide : (0 : Fin 3) ≠ 1) (B.one b (h 1 c))
    exact (by decide : (0 : Fin 3) ≠ 2) (B.one b (h 2 (hx 1 2 (by decide) c)))
  exact (by decide : (1 : Fin 3) ≠ 2) (B.one (h 1 (hx 0 1 (by decide) a))
    (h 2 (hx 0 2 (by decide) a)))

theorem mark {i} (hx : ¬ B.free i x) : ∃ d a, B.Mark x d a := by
  obtain ⟨u,a,eq,access⟩ := M.contact (B.idx i) x.1 (not_not.mp hx)
  obtain ⟨d,hd⟩ : ∃ d, read d x = u := by
    rcases mate_cases eq with rfl|e
    · exact ⟨true,rfl⟩
    exact ⟨false,e.symm⟩
  refine ⟨d,a,fun j hj ↦ ?_⟩
  have ne : j ≠ i := fun h ↦ hx (h ▸ hj)
  exact fun k hk ↦ hd.symm ▸ access (B.idx j) (B.idx.injective.ne ne)
    (B.X j) (B.small j) (B.good j i ne) k hk

theorem center {k : Fin M.n} (hk : k ∉ M.miss B.Y) : B.Mark (M.mid k) true 0 :=
  fun j _ ↦ M.center (B.idx j) _ (B.small j) k (fun h ↦ hk (M.mono (B.sub j) h))

theorem flip {d} (hx : B.Mark x d a) : B.Mark (mate x) (!d) a := by
  intro j hj k hk
  rw [read_not]
  exact hx j hj k hk

/-- Propagate a law on trips between consecutive marked positions.
An endpoint may itself be on the boundary of a protected region. -/
theorem bridge
    (Q : Bool → G → Bool → G → G → Prop)
    (trans : ∀ d a e b z g m n, Q d a e b m → Q e b z g n → Q d a z g (m+n))
    (step : ∀ j x y d e a b c, M.Exposed (B.idx j) (B.X j) d x a →
      M.Exposed (B.idx j) (B.X j) e y b →
      Trip f γ (M.around (B.idx j) (B.X j)) Set.univ x y c → Q d a e b c)
    {d e c} (hx : B.Mark x d a) (hy : B.Mark y e b)
    (p : Trip f γ (↑(R \ B.Y)) Set.univ x y c) : Q d a e b c := by
  let sectionPath (x z : State V) (g : G) :=
    ∀ j, B.free j x → B.free j z →
      Trip f γ (M.around (B.idx j) (B.X j)) Set.univ x z g
  have close {u v i j s t r} (hu : B.Mark u i s) (hv : B.Mark v j t)
      (p : sectionPath u v r) : Q i s j t r := by
    obtain ⟨l,hl,hk⟩ := B.third u v
    exact step l _ _ _ _ _ _ _ (hu l hl) (hv l hk) (p l hl hk)
  suffices ∀ {z y c}, Trip f γ (↑(R \ B.Y)) Set.univ z y c →
      ∀ {d x a e b g}, B.Mark x d a → B.Mark y e b →
        sectionPath x z g → Q d a e b (g+c) by
    simpa using this p hx hy (g := 0) (fun _ h _ ↦ .nil (B.usable h p.first))
  intro z y c p
  induction p with
  | nil =>
    intro d x a e b g hx hy sec
    rw [add_zero]
    exact close hx hy sec
  | @head z v y c hz i _ go rest ih =>
    intro d x a e b g hx hy sec
    have edge : sectionPath z v (γ i) := fun _ h k ↦
      .single (B.usable h hz) (B.usable k rest.first) (Set.mem_univ _) go
    by_cases empty : ∀ j, B.free j z
    · rw [← add_assoc]
      exact ih hx hy (fun j h k ↦ (sec j h (empty j)).trans (edge j (empty j) k))
    obtain ⟨j,hj⟩ := not_forall.mp empty
    obtain ⟨s,r,mark⟩ := B.mark hj
    exact trans _ _ _ _ _ _ _ _ (close hx mark sec) (ih mark hy edge)

end Batch

end GroupOptimization.DeltaModularIP.Shared.Flow.Equality.Geometry

end

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Equality.Geometry

open Finset GainGraphs DirectedPaths
open scoped Classical

variable {V I G : Type} [AddCommGroup G] {f : I → Dart V} {γ : I → G}
    {R X : Finset V} {x y z : State V} {a b : G} {A B : Set V} {E F : Set I}
    {w h p l t n : ℕ}

variable {s r c : ℕ} {wrap : Bool}

structure Stage (f : I → Dart V) (γ : I → G) (R : Finset V) (l r c : ℕ) (wrap : Bool) where
  root : ℕ → ℕ → State V
  row : V → ℕ
  col : V → ℕ
  mem : ∀ i j, i < r → j < c → (root i j).1 ∈ R
  row_root : ∀ i j, i < r → j < c → row (root i j).1 = i
  col_root : ∀ i j, i < r → j < c → col (root i j).1 = j
  anchor : ∀ X : Finset V, X.card ≤ l → ∀ T, Hub f (R \ X) T →
    (univ.filter fun j : Fin c ↦ ∃ i, i < r ∧ root i j ∉ T).card ≤ 78*X.card
  path : ∀ i u j k, i < u → u < r → j < c → k < c →
    Track f γ (slice R row col i u j k) (root i j) (root u k) 0
  back : wrap → ∀ i u j, i < r → u < r → j < c →
    Connect f {v | v ∈ R ∧ col v = j} (root i j) (root u j)

def level (e : Fin r → ℕ) (v : ℕ) := (univ.filter fun k ↦ e k < v).card

theorem count (e : Fin r → ℕ) (he : StrictMono e) (i : Fin r) : level e (e i) = i.val := by
  have eq : (univ.filter fun k ↦ e k < e i) = Iio i := by ext; simp [he.lt_iff_lt]
  rw [level,eq,Fin.card_Iio]

theorem level_le (e : Fin r → ℕ) (he : StrictMono e) {i : Fin r} {v : ℕ} :
    level e v ≤ i.val ↔ v ≤ e i := by
  rw [← count e he i]
  constructor
  · intro h
    by_contra! bad
    refine (not_lt_of_ge h) (card_lt_card ⟨?_,?_⟩)
    · exact fun _ k ↦ mem_filter.mpr ⟨mem_univ _,(mem_filter.mp k).2.trans bad⟩
    intro sub
    have hit := sub (mem_filter.mpr ⟨mem_univ i,bad⟩)
    exact (lt_irrefl _) (mem_filter.mp hit).2
  exact fun h ↦ card_le_card (fun _ k ↦ mem_filter.mpr ⟨mem_univ _,(mem_filter.mp k).2.trans_le h⟩)

theorem level_mono (e : Fin r → ℕ) : Monotone (level e) := fun _ _ h ↦
  card_le_card (fun _ k ↦ mem_filter.mpr ⟨mem_univ _,(mem_filter.mp k).2.trans_le h⟩)

theorem Deck.back (M : Deck f γ R l s wrap) (closed : wrap) (i u : Fin (2*s)) (j : Fin s) :
    Connect f {v | v ∈ R ∧ M.col v = j.val} (M.root (i,j)) (M.root (u,j)) := by
  let A := {v | v ∈ R ∧ M.col v = j.val}
  have start (z : Fin (2*s)) : (M.root (z,j)).1 ∈ A := ⟨M.mem _,M.col_root _⟩
  have follow (a b : Fin (2*s)) (ab : a ≤ b) :
      Connect f A (M.root (a,j)) (M.root (b,j)) := by
    rcases ab.eq_or_lt with rfl|lt
    · exact .refl _ (start a)
    obtain ⟨_,path⟩ := M.vertical j
    exact ((path a b lt).within (start a) (fun _ h ↦ ⟨h.1,h.2.2.2⟩)).connect
  have := i.isLt
  let z : Fin (2*s) := ⟨2*s-1,by omega⟩
  let a : Fin (2*s) := ⟨0,by omega⟩
  obtain ⟨g,q⟩ := M.step (z,j) (a,j) (.inr (.inr ⟨by dsimp [z];omega,rfl,closed,rfl⟩))
  exact ((follow i z (by change i.val ≤ 2*s-1;omega)).trans
    (q.within (start z) (fun _ h ↦ ⟨h.1,h.2.2⟩)).connect).trans (follow a u (Nat.zero_le _))

theorem stage [Fintype G] (M : Deck f γ R l s wrap) (bound : Fintype.card G ≤ h)
    (big : span h r c ≤ s) (rr : 0 < r) (rc : 0 < c) :
    Nonempty (Stage f γ R l r c wrap) := by
  obtain ⟨a,b,path⟩ := M.shade bound big rc
  let _ : NeZero r := ⟨rr.ne'⟩
  let _ : NeZero c := ⟨rc.ne'⟩
  let root := fun (i : ℕ) (j : ℕ) ↦ M.root (post (a (Fin.ofNat r i)),b (Fin.ofNat c j))
  have atRoot (i : Fin r) (j : Fin c) : root i j = M.root (post (a i),b j) := by
    simp [root, Fin.ofNat, Nat.mod_eq_of_lt]
  let y (i) := (post (a i)).val
  let x (j) := (b j).val
  have my : StrictMono y := fun i j h ↦ by
    have := a.strictMono h
    simp only [y,post,Fin.lt_def] at *; omega
  have mx : StrictMono x := fun _ _ h ↦ b.strictMono h
  refine ⟨root,level y ∘ M.row,level x ∘ M.col,?_,?_,?_,?_,?_,?_⟩
  · intro i j hi hj
    rw [atRoot ⟨i,hi⟩ ⟨j,hj⟩]; exact M.mem _
  · intro i j hi hj
    rw [atRoot ⟨i,hi⟩ ⟨j,hj⟩,Function.comp_apply,M.row_root]
    exact count _ my _
  · intro i j hi hj
    rw [atRoot ⟨i,hi⟩ ⟨j,hj⟩,Function.comp_apply,M.col_root]
    exact count _ mx _
  · intro X sz T hub
    apply le_trans _ (M.anchor _ sz T hub)
    refine card_le_card_of_injOn b ?_ b.injective.injOn
    intro j hj
    obtain ⟨i,hi,miss⟩ := (mem_filter.mp hj).2
    rw [atRoot ⟨i,hi⟩ j] at miss
    exact mem_filter.mpr ⟨mem_univ _,_,miss⟩
  · intro i u j k iu hu hj hk
    let I : Fin r := ⟨i,iu.trans hu⟩
    let U : Fin r := ⟨u,hu⟩
    let J : Fin c := ⟨j,hj⟩
    let K : Fin c := ⟨k,hk⟩
    rw [atRoot I J,atRoot U K]
    apply (path I U iu J K).mono
    intro v hv
    obtain ⟨mem,lo,up,q,t⟩ := hv
    simp only [slice,Set.mem_ofPred_eq,Function.comp_apply]
    refine ⟨mem,lt_of_not_ge (fun h ↦ lo.not_ge ((level_le y my (i := I)).mp h)),
      (level_le y my (i := U)).mpr up,?_,?_⟩
    · have lm := level_mono x q
      rw [Monotone.map_min (level_mono x),count _ mx J,count _ mx K] at lm
      exact lm
    have lm := level_mono x t
    rw [Monotone.map_max (level_mono x),count _ mx J,count _ mx K] at lm
    exact lm
  intro closed i u j hi hu hj
  let J : Fin c := ⟨j,hj⟩
  rw [atRoot ⟨i,hi⟩ J,atRoot ⟨u,hu⟩ J]
  exact (M.back closed _ _ _).mono (fun _ h ↦ ⟨h.1,by
    rw [Function.comp_apply,h.2];exact count _ mx J⟩)

end GroupOptimization.DeltaModularIP.Shared.Flow.Equality.Geometry

end

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Equality.Geometry

open Finset GainGraphs DirectedPaths
open scoped Classical

variable {V I G : Type} [AddCommGroup G] {f : I → Dart V} {γ : I → G}
    {R X : Finset V} {x y z : State V} {a b : G} {A B : Set V} {E F : Set I}
    {w h p l t n : ℕ}

def Stays (f : I → Dart V) (γ : I → G) (R : Finset V) (H : AddSubgroup G) (l : ℕ) : Prop :=
  ∀ X : Finset V, X.card ≤ l → ∃ T, Hub f (R \ X) T ∧ H ≤ gains f γ (sites T)

theorem Stays.shrink {H : AddSubgroup G} (persist : Stays f γ R H l) {m : ℕ} (le : m ≤ l) :
    Stays f γ R H m := fun X sz ↦ persist X (sz.trans le)

namespace Batch

variable {M : Rack f γ R h l t} {H D : AddSubgroup G} (B : Batch M)

theorem obstruction (keep : Stays f γ R H l)
    (tests : ∀ j, M.Test (B.idx j) (B.X j) H D a b) : False := by
  obtain ⟨T,hub,big⟩ := keep B.Y B.size
  obtain ⟨k,hk⟩ := M.clean _ B.size
  have center := (M.hub _ B.size _ hub k hk).1
  have invariant {g} (p : Trip f γ (↑(R \ B.Y)) Set.univ (M.mid k) (M.mid k) g) : g ∈ D := by
    suffices value a true 0 + g - value a true 0 ∈ D by simpa [value]
    apply B.bridge (fun d u e v z ↦ value a d u + z - value a e v ∈ D)
      _ _ (B.center hk) (B.center hk) p
    · intro d u e v z g m n s₁ s₂
      convert D.add_mem s₁ s₂ using 1
      abel
    exact fun j _ _ _ _ _ _ _ ↦ Rack.score (tests j) (B.small j)
  apply (tests 0).proper
  apply big.trans
  rw [gains,AddSubgroup.closure_le]
  rintro _ ⟨C,sub,rfl⟩
  obtain ⟨x,hx,cycle⟩ := Trip.cycle C (sub.trans hub.sub)
  have mem : x ∈ T := by
    obtain ⟨z,hz,e⟩ := mem_image.mp (sub hx)
    rcases mate_cases e with h|h
    · exact h ▸ hz
    have eq := congrArg mate h
    rw [mate_twice] at eq
    exact eq ▸ hub.stable _ hz
  obtain ⟨u,first⟩ := Trip.hub hub γ center mem
  obtain ⟨v,last⟩ := Trip.hub hub γ mem center
  change C.gain ∈ D
  convert D.sub_mem (invariant ((first.trans cycle).trans last))
    (invariant (first.trans last)) using 1
  abel

theorem wrapped (keep : Stays f γ R H l) (wrap : M.Wrap) (d : Bool)
    (fail : ∀ j, ¬ M.Turns (B.idx j) (B.X j) d) : False := by
  obtain ⟨T,hub,_⟩ := keep B.Y B.size
  obtain ⟨k,hk⟩ := M.clean _ B.size
  have center := (M.hub _ B.size _ hub k hk).1
  obtain ⟨x,hx,mark⟩ : ∃ x ∈ T, B.Mark x d 0 := by
    cases d
    · exact ⟨_,hub.stable _ center,B.flip (B.center hk)⟩
    exact ⟨_,center,B.center hk⟩
  obtain ⟨g,path⟩ := Trip.hub hub γ hx (hub.stable _ hx)
  have ne : d = d → (!d) = d := by
    refine B.bridge (fun a _ b _ _ ↦ a = d → b = d)
      (fun _ _ _ _ _ _ _ _ h₁ h₂ ↦ h₂ ∘ h₁) ?_ mark (B.flip mark) path
    rintro j _ _ _ _ _ _ _ h₁ h₂ p rfl
    exact Rack.rigid wrap (B.small j) (fail j) h₁ h₂ p
  cases d <;> exact Bool.noConfusion (ne rfl)

end Batch

def enough (t L c : ℕ) : Prop :=
  ∀ F : Fin t → Finset (Fin t), (∀ i, (F i).card ≤ L) →
    ∃ e : Fin (c*2+1) ↪ Fin t, ∀ i j, i ≠ j → e j ∉ F (e i)

def colors (h : ℕ) := 2 + 2^h * (h*h)

theorem enough_exists (L c : ℕ) : ∃ t, enough t L c := by
  obtain ⟨t,_,proof⟩ := independentSet (c*2+1) L
  exact ⟨t,proof⟩

theorem triple {M : Rack f γ R h l t} {L c : ℕ} {C : Type} [Fintype C]
    (rich : enough t L c) (bound : Fintype.card C ≤ c) (small : 3*L ≤ l)
    (P : Fin t → Finset V → C → Prop)
    (each : ∀ i, ∃ X : Finset V, X.card ≤ L ∧ ∃ d, P i X d) :
    ∃ (B : Batch M) (d : C), ∀ j, P (B.idx j) (B.X j) d := by
  choose X size d prop using each
  obtain ⟨e,inD⟩ := rich (fun i ↦ M.dirty (X i)) fun i ↦ (M.hit _).trans (size i)
  have large : (univ : Finset C).card * 2 < (univ : Finset (Fin (c*2+1))).card := by
    rw [card_univ,card_univ,Fintype.card_fin]
    omega
  obtain ⟨z,_,many⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (f := d ∘ e) (fun _ _ ↦ mem_univ _) large
  obtain ⟨S,sub,card⟩ := exists_subset_card_eq (show 3 ≤ _ from many)
  let a := ((S.equivFinOfCardEq card).symm.toEmbedding.trans (Function.Embedding.subtype _))
  let b := a.trans e
  let Y := fun j ↦ X (b j)
  let B : Batch M := {
    idx := b
    X := Y
    Y := univ.biUnion Y
    sub := fun j ↦ subset_biUnion_of_mem Y (mem_univ j)
    size := by
      refine (card_biUnion_le).trans ((sum_le_sum (g := fun _ ↦ L)
        (fun j _ ↦ size _)).trans ?_)
      simpa using small
    good := fun i j ne ↦ inD _ _ (a.injective.ne ne) }
  refine ⟨B,z,fun j ↦ ?_⟩
  have eq : d (b j) = z := (mem_filter.mp (sub ((S.equivFinOfCardEq card).symm j).property)).2
  exact eq ▸ prop (b j)

end GroupOptimization.DeltaModularIP.Shared.Flow.Equality.Geometry

end

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Equality.Geometry

open Finset GainGraphs DirectedPaths
open scoped Classical

variable {V I G : Type} [AddCommGroup G] {f : I → Dart V} {γ : I → G}
    {R X : Finset V} {x y z : State V} {a b : G} {A B : Set V} {E F : Set I}
    {w h p l t n : ℕ}

def Packet (f : I → Dart V) (γ : I → G) (x : V → ℤ) (P : I → Prop) :=
  ∃ T : Finset I, (∑ i ∈ T, Values f i) = x ∧ (∑ i ∈ T, γ i) = 0 ∧ ∀ i ∈ T, P i

namespace Packet

variable {P Q U : I → Prop} {s t : V → ℤ}

theorem mono (p : Packet f γ s P) (h : ∀ i, P i → Q i) : Packet f γ s Q := by
  obtain ⟨T,a,b,c⟩ := p
  exact ⟨T,a,b,fun i hi ↦ h i (c i hi)⟩

theorem add (p : Packet f γ s P) (q : Packet f γ t Q) (dis : ∀ i, P i → Q i → False)
    (le : ∀ i, P i → U i) (ge : ∀ i, Q i → U i) : Packet f γ (s+t) U := by
  obtain ⟨T,a,b,c⟩ := p
  obtain ⟨Z,d,e,m⟩ := q
  have sep : Disjoint T Z := disjoint_left.mpr fun i hi hj ↦ dis i (c _ hi) (m _ hj)
  exact ⟨T ∪ Z,by rw [sum_union sep,a,d],by rw [sum_union sep,b,e,zero_add],
    fun i hi ↦ (mem_union.mp hi).elim (fun h ↦ le _ (c _ h)) (fun h ↦ ge _ (m _ h))⟩

theorem none : Packet f γ 0 P := ⟨∅,by simp⟩

end Packet

variable {r c top bot z : ℕ} {wrap : Bool}

structure Window (M : Stage f γ R l r c wrap) (top bot z w : ℕ) : Prop where
  height : top + 1 < bot
  rows : bot < r
  cols : z+w ≤ c

namespace Window

variable {M : Stage f γ R l r c wrap} (W : Window M top bot z w)

def key (_ : Window M top bot z w) (i : ℕ) (j : Fin w) := M.root i (z+j.val)
def zone (_ : Window M top bot z w) :=
  {v | v ∈ R ∧ top ≤ M.row v ∧ M.row v ≤ bot ∧ z ≤ M.col v ∧ M.col v < z+w}
def bulk (W : Window M top bot z w) : Set V := {v |
  v ∈ W.zone ∧ top < M.row v ∧ (∀ j, v ≠ (W.key bot j).1) ∧
    ∃ (j k : Fin w) (x : State V) (a : G), x.1 = v ∧
      Trip f γ W.zone Set.univ (W.key top j) x a ∧
      Trip f γ W.zone Set.univ x (W.key bot k) (-a)}

def port (W : Window M top bot z w) : Terminals V w :=
  fun t ↦ if t.1 then W.key bot t.2 else mate (W.key top t.2)

def allowed (W : Window M top bot z w) (d : I) : Prop :=
  (f d).tail.1 ∈ R ∧ (f d).head.1 ∈ R ∧ ((f d).tail.1 ∈ W.bulk ∨ (f d).head.1 ∈ W.bulk)

def date (_ : Window M top bot z w) (d : I) := max (M.row (f d).tail.1) (M.row (f d).head.1)
def channel (_ : Window M top bot z w) (d : I) := M.col (f d).tail.1

theorem row {i : ℕ} (hi : i ≤ bot) (j : Fin w) : M.row (W.key i j).1 = i :=
  M.row_root _ _ (hi.trans_lt W.rows) ((Nat.add_lt_add_left j.isLt _).trans_le W.cols)
theorem col {i : ℕ} (hi : i ≤ bot) (j : Fin w) : M.col (W.key i j).1 = z+j.val :=
  M.col_root _ _ (hi.trans_lt W.rows) ((Nat.add_lt_add_left j.isLt _).trans_le W.cols)
theorem mem {i : ℕ} (lo : top ≤ i) (hi : i ≤ bot) (j : Fin w) : (W.key i j).1 ∈ W.zone :=
  ⟨M.mem _ _ (hi.trans_lt W.rows) ((Nat.add_lt_add_left j.isLt _).trans_le W.cols),
    by rw [W.row hi]; exact lo,by rw [W.row hi];exact hi,
    by rw [W.col hi];omega,by rw [W.col hi];omega⟩

theorem descend {i u : ℕ} (start : top ≤ i) (step : i ≤ u) (finish : u ≤ bot) (j : Fin w) :
    Trip f γ W.zone Set.univ (W.key i j) (W.key u j) 0 := by
  rcases step.eq_or_lt with rfl|h
  · exact .nil (W.mem start finish j)
  have hj := (Nat.add_lt_add_left j.isLt z).trans_le W.cols
  apply (M.path _ _ _ _ h (finish.trans_lt W.rows) hj hj).within
    (W.mem start (h.le.trans finish) j)
  rintro v ⟨mem,a,b,c,d⟩
  exact ⟨mem,by omega,by omega,by omega,by omega⟩

def channelUse (W : Window M top bot z w) (i : ℕ) (j k : Fin w) (d : I) : Prop :=
  W.allowed d ∧ W.date d = i+1 ∧ z+min j.val k.val ≤ W.channel d ∧ W.channel d ≤ z+max j.val k.val

theorem one {i : ℕ} (lo : top ≤ i) (hi : i < bot) (j k : Fin w)
    (last : i+1 = bot → j = k) :
    Packet f γ (atom (W.key i j) - atom (W.key (i+1) k)) (W.channelUse i j k) := by
  let A := slice R M.row M.col i (i+1) (z+j.val) (z+k.val)
  let B := insert (W.key i j).1 A
  have range {v : V} (hv : v ∈ B) :
      v ∈ W.zone ∧ i ≤ M.row v ∧ M.row v ≤ i+1 ∧
        z+min j.val k.val ≤ M.col v ∧ M.col v ≤ z+max j.val k.val := by
    rcases hv with eq|⟨a,b,c,d,e⟩
    · rw [eq]
      refine ⟨W.mem lo hi.le _,?_⟩
      rw [W.row hi.le,W.col hi.le];omega
    exact ⟨⟨a,by omega,by omega,by omega,by omega⟩,by omega⟩
  have sub : B ⊆ W.zone := fun _ hv ↦ (range hv).1
  have path : Track f γ A (W.key i j) (W.key (i+1) k) 0 :=
    M.path i (i+1) _ _ (by omega) (Nat.lt_of_le_of_lt hi W.rows)
      ((Nat.add_lt_add_left j.isLt _).trans_le W.cols)
      ((Nat.add_lt_add_left k.isLt _).trans_le W.cols)
  obtain ⟨T,sum,gain,prop⟩ := path.word
  refine ⟨T,sum,gain,fun d hd ↦ ?_⟩
  obtain ⟨u,v,a,b,go,used,p,q,price⟩ := prop _ hd
  have pu := (W.descend le_rfl lo hi.le j).trans (p.mono sub le_rfl)
  have qv := (q.mono sub le_rfl).trans (W.descend (by omega) (by omega : i+1 ≤ bot) le_rfl k)
  have st := Trip.single (γ := γ) (x := u) (y := v) pu.last qv.first (Set.mem_univ _) go
  obtain ⟨hu,ru,su,lu,cu⟩ := range p.last
  obtain ⟨hv,rv,sv,lv,cv⟩ := range q.first
  have rv' : M.row v.1 = i+1 := Nat.le_antisymm sv used.2.1
  have touched : u.1 ∈ W.bulk ∨ v.1 ∈ W.bulk := by
    by_cases exit : ∃ d, v.1 = (W.key bot d).1
    · obtain ⟨d,eq⟩ := exit
      have endRow : i+1 = bot := rv'.symm.trans ((congrArg M.row eq).trans (W.row le_rfl _))
      have same := last endRow
      subst k
      have diff : u.1 ≠ v.1 := by
        rcases go with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · exact (f _).diff
        exact (f _).diff.symm
      left
      refine ⟨hu,by have := W.height;omega,?_,j,j,u,_,rfl,pu,?_⟩
      · intro e h
        have r := (congrArg M.col h).trans (W.col le_rfl e)
        have s := (congrArg M.col eq).trans (W.col le_rfl d)
        have ne : e = d := Fin.ext (by omega)
        exact diff (h.trans (ne.symm ▸ eq.symm))
      convert st.trans qv using 1
      rw [zero_add,add_zero]
      exact (eq_neg_of_add_eq_zero_right (by rw [← add_assoc]; exact price)).symm
    right
    refine ⟨hv,by omega,fun d h ↦ exit ⟨d,h⟩,j,k,v,_,rfl,pu.trans st,?_⟩
    convert qv using 1
    rw [zero_add,add_zero]
    exact (eq_neg_of_add_eq_zero_right price).symm
  unfold channelUse allowed date channel
  rcases go with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨⟨hu.1,hv.1,touched⟩,max_eq_right (by omega) |>.trans rv',lu,cu⟩
  exact ⟨⟨hv.1,hu.1,touched.symm⟩,max_eq_left (su.trans rv'.ge) |>.trans rv',lv,cv⟩

end Window

end GroupOptimization.DeltaModularIP.Shared.Flow.Equality.Geometry

end

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Equality.Geometry

open Finset GainGraphs DirectedPaths
open scoped Classical

variable {V I G : Type} [AddCommGroup G] {f : I → Dart V} {γ : I → G}
    {R X : Finset V} {x y z : State V} {a b : G} {A B : Set V} {E F : Set I}
    {w h p l t n : ℕ}

abbrev Paint (G : Type) [AddCommGroup G] := Bool ⊕ AddSubgroup G × G × G

variable [Fintype G] [Fintype I] [Fintype V] {M : Rack f γ R h l t}
    {H : AddSubgroup G} {b L : ℕ}

omit [Fintype V] [Fintype I] in
private theorem card (bound : Fintype.card G ≤ h) : Fintype.card (Paint G) ≤ colors h := by
  have sub : Fintype.card (AddSubgroup G) ≤ 2^h := by
    apply (Fintype.card_le_of_injective (fun D : AddSubgroup G ↦ (D : Set G))
      SetLike.coe_injective).trans
    rw [Fintype.card_set]
    exact Nat.pow_le_pow_right (by decide) bound
  simp only [Paint,colors,Fintype.card_sum,Fintype.card_bool,Fintype.card_prod]
  exact Nat.add_le_add_left (Nat.mul_le_mul sub (Nat.mul_le_mul bound bound)) _

/-- Either a detection test fails simultaneously on three candidates, or a single
kind of switch fails on three. The latter failure may charge further deletions. -/
theorem select
    (pack : (lift (Set.range f)).Pack univ p) (bound : Fintype.card G ≤ h)
    (keep : Stays f γ R H l) (rich : enough t L (colors h))
    (lb : b ≤ L) (small : 3*L ≤ l) (neg : ¬ Goal f γ R H p h b)
    (Stop : Fin t → Finset V → Bool → Prop)
    (amplify : ∀ i (X : Finset V), X.card ≤ b → ∀ d, ¬ M.Turns i X d →
      ∃ Y : Finset V, Y.card ≤ L ∧ Stop i Y d) :
    ∃ (B : Batch M) (d : Bool), ∀ j, Stop (B.idx j) (B.X j) d := by
  let P : Fin t → Finset V → Paint G → Prop := fun i X ↦ Sum.elim
    (Stop i X) (fun q ↦ M.Test i X H q.1 q.2.1 q.2.2)
  have each (i) : ∃ X : Finset V, X.card ≤ L ∧ ∃ d, P i X d := by
    have notgood : ¬ Pass f γ R (M.bulk i) (M.port i) b H :=
      fun ok ↦ neg (Stub.finish pack (M.link i) ok)
    obtain ⟨X,hX⟩ := not_forall.mp notgood
    obtain ⟨sz,failure⟩ := not_imp.mp hX
    by_cases no : ∃ d, ¬ M.Turns i X d
    · obtain ⟨d,hd⟩ := no
      obtain ⟨Y,sy,h⟩ := amplify i X sz d hd
      exact ⟨Y,sy,.inl d,h⟩
    push Not at no
    have sz' : X.card ≤ l := by omega
    obtain ⟨a,left⟩ := Rack.entry sz' (no true)
    obtain ⟨c,right⟩ := Rack.entry sz' (no false)
    have miss := fun h ↦ failure ⟨fun d ↦ Rack.turn_trip sz' (no d),h⟩
    obtain ⟨D,bad⟩ := not_forall.mp miss
    obtain ⟨one,bad⟩ := not_imp.mp bad
    obtain ⟨two,neg⟩ := not_imp.mp bad
    exact ⟨X,sz.trans lb,.inr (D,a,c),show M.Test i X H D a c from
      ⟨neg,left,right,one,two⟩⟩
  obtain ⟨B,d,h⟩ := triple (M := M) rich (card bound) small P each
  rcases d with d|⟨D,a,c⟩
  · exact ⟨B,d,h⟩
  exact (B.obstruction (D := D) (a := a) (b := c) keep h).elim

theorem wrapGoal (pack : (lift (Set.range f)).Pack univ p)
    (bound : Fintype.card G ≤ h) (keep : Stays f γ R H l)
    (rich : enough t b (colors h)) (small : 3*b ≤ l) (wrap : M.Wrap) :
    Goal f γ R H p h b := by
  by_contra neg
  obtain ⟨B,d,h⟩ := select (M := M) pack bound keep rich le_rfl small neg
    (fun i X d ↦ ¬ M.Turns i X d) (fun _ X sz _ h ↦ ⟨X,sz,h⟩)
  exact B.wrapped keep wrap d h

end GroupOptimization.DeltaModularIP.Shared.Flow.Equality.Geometry

end

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Equality.Geometry

open Finset GainGraphs DirectedPaths
open scoped Classical

variable {V I G : Type} [AddCommGroup G] {f : I → Dart V} {γ : I → G}
    {R X : Finset V} {x y z : State V} {a b : G} {A B : Set V} {E F : Set I}
    {w h p l t n : ℕ}

namespace Rack

variable (M : Rack f γ R h l t)

def Advance (i : Fin t) (X : Finset V) (d e : Bool) : Prop :=
  ∀ j, j ∉ M.miss X → ∀ k, k ∉ M.miss X →
    Connect f (M.around i X) (M.pole j d) (M.pole k e)

def Move (i : Fin t) (X : Finset V) : Prop := ∀ d, ∃ e, M.Advance i X d e

variable {M} {i : Fin t} {d e : Bool}

theorem Advance.trans {z} (u : M.Advance i X d e) (v : M.Advance i X e z) :
    M.Advance i X d z := fun j hj k hk ↦ (u j hj j hj).trans (v j hj k hk)

theorem Move.loop (u : M.Move i X) (d : Bool) :
    ∃ e, M.Advance i X d e ∧ M.Advance i X e e := by
  obtain ⟨e,v⟩ := u d
  obtain ⟨z,w⟩ := u e
  by_cases same : e = d
  · subst e; exact ⟨_,v,v⟩
  by_cases eq : z = d
  · subst z; exact ⟨_,v,w.trans v⟩
  have : z = e := by cases z <;> cases d <;> cases e <;> simp_all
  subst z
  exact ⟨_,v,w⟩

end Rack

namespace Batch

variable {M : Rack f γ R h l t} (B : Batch M)

private theorem first (p : Trip f γ (↑(R \ B.Y)) Set.univ x y a) :
    ∃ v, (v = y ∨ ∃ j, ¬ B.free j v) ∧
      ∀ j, B.free j v → Connect f (M.around (B.idx j) (B.X j)) x v := by
  induction p with
  | nil hx => exact ⟨_,.inl rfl,fun j h ↦ .refl _ (B.usable h hx)⟩
  | @head x u v _ hx i _ e rest ih =>
    by_cases hit : ∃ j, ¬ B.free j x
    · exact ⟨x,.inr hit,fun j h ↦ .refl _ (B.usable h hx)⟩
    obtain ⟨z,caseZ,reach⟩ := ih
    push Not at hit
    refine ⟨z,caseZ,fun j h ↦ ?_⟩
    have t := reach j h
    exact ⟨B.usable (hit j) hx,t.2.head ⟨⟨_,e⟩,t.1⟩⟩

private theorem finish {j} {d : Bool} {k : Fin M.n} (hk : k ∉ M.miss B.Y)
    (stop : y = mate (M.tip k (!d)) ∨ ∃ i, ¬ B.free i y)
    (free : B.free j y) :
    ∃ e, ∀ l, l ∉ M.miss (B.X j) →
      Connect f (M.around (B.idx j) (B.X j)) y (M.pole l e) := by
  rcases stop with rfl | ⟨i,hit⟩
  · exact ⟨d,fun l h ↦ (M.outer _ _ (B.small j) l h k
      (fun m ↦ hk (M.mono (B.sub j) m)) d).2⟩
  obtain ⟨e,a,mark⟩ := B.mark hit
  refine ⟨e,fun l h ↦ ?_⟩
  obtain ⟨enter,exit⟩ := mark _ free l h
  cases e
  · simpa [read_false,mate_twice, Rack.around] using enter.connect.flip
  exact exit.connect

theorem advance {H : AddSubgroup G} (keep : Stays f γ R H l) :
    ∃ j, M.Move (B.idx j) (B.X j) := by
  obtain ⟨T,hub,_⟩ := keep B.Y B.size
  obtain ⟨k,hk⟩ := M.clean _ B.size
  have inT := (M.hub _ B.size _ hub k hk).2
  have trips (d : Bool) : ∃ v, (v = mate (M.tip k (!d)) ∨ ∃ j, ¬ B.free j v) ∧
      ∀ j, B.free j v → Connect f (M.around (B.idx j) (B.X j)) (M.tip k d) v := by
    obtain ⟨_,p⟩ := Trip.hub hub γ (inT d).2 (hub.stable _ (inT (!d)).2)
    exact B.first p
  choose z stop go using trips
  obtain ⟨j,h0,h1⟩ := B.third (z false) (z true)
  refine ⟨j,fun d ↦ ?_⟩
  have clear : B.free j (z d) := by cases d <;> assumption
  obtain ⟨e,ret⟩ := B.finish hk (stop d) clear
  exact ⟨e,fun a ha b hb ↦ ((M.outer _ _ (B.small j) a ha k
    (fun m ↦ hk (M.mono (B.sub j) m)) d).1.trans (go d j clear)).trans (ret b hb)⟩

end Batch

end GroupOptimization.DeltaModularIP.Shared.Flow.Equality.Geometry

end

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Equality.Geometry

open Finset GainGraphs DirectedPaths
open scoped Classical

variable {V I G : Type} [AddCommGroup G] {f : I → Dart V} {γ : I → G}
    {R X : Finset V} {x y z : State V} {a b : G} {A B : Set V} {E F : Set I}
    {w h p l t n : ℕ}

variable {r c i u j k : ℕ} {wrap : Bool}

theorem fresh (o : V → ℕ) (X : Finset V) (j : ℕ) {w} (size : X.card < w) :
    ∃ a : Fin w, j + a.val ∉ X.image o := by
  by_contra! all
  have bad := card_le_card_of_injOn (s := univ) (t := X.image o) (fun a : Fin w ↦ j + a.val)
    (fun a _ ↦ all a) (fun a _ b _ eq ↦ Fin.ext (Nat.add_left_cancel eq))
  have false := bad.trans card_image_le
  rw [card_univ,Fintype.card_fin] at false
  omega

namespace Stage

variable (M : Stage f γ R l r c wrap)

theorem shaft (le : i ≤ u) (endU : u < r) (col : j < c)
    (safe : ∀ v, v ∈ R → i ≤ M.row v → M.row v ≤ u → M.col v = j → v ∈ A) :
    Trip f γ A Set.univ (M.root i j) (M.root u j) 0 := by
  have start := safe _ (M.mem i j (le.trans_lt endU) col)
    (M.row_root i j (le.trans_lt endU) col).ge
    ((M.row_root i j (le.trans_lt endU) col).le.trans le) (M.col_root _ _ (le.trans_lt endU) col)
  rcases le.eq_or_lt with eq|lt
  · subst u;exact .nil start
  apply (M.path _ _ _ _ lt endU col col).within start
  rintro v ⟨h,l,u,a,b⟩
  exact safe _ h l.le u (by omega)

theorem entry {v : V} (col : M.col v = j) (ok : j ∉ X.image M.col) : v ∉ X :=
  fun h ↦ ok (mem_image.mpr ⟨v,h,col⟩)

theorem transfer (sz : X.card ≤ l) (room : i+l < u) (endU : u < r) (cj : j < c) (ck : k < c)
    (cleanJ : j ∉ X.image M.col) (cleanK : k ∉ X.image M.col)
    (start : (M.root i j).1 ∉ A)
    (free : ∀ v ∈ A, ¬ (i < M.row v ∧ M.row v ≤ u)) :
    Trip f γ (outside R A X) Set.univ (M.root i j) (M.root u k) 0 := by
  obtain ⟨a,clear⟩ := fresh M.row X (i+1) (Nat.lt_succ_of_le sz)
  let b := i+a.val
  have lo : i ≤ b := Nat.le_add_right _ _
  have hi : b+1 ≤ u := by dsimp [b]; omega
  have stop : b+1 < r := hi.trans_lt endU
  have good : (M.root i j).1 ∈ outside R A X :=
    ⟨mem_sdiff.mpr ⟨M.mem _ _ (by omega) cj,
      M.entry (M.col_root _ _ (by omega) cj) cleanJ⟩,start⟩
  have p : Trip f γ (outside R A X) Set.univ (M.root i j) (M.root b j) 0 := by
    rcases lo.eq_or_lt with eq|lt
    · rw [← eq]; exact .nil good
    apply (M.path _ _ _ _ lt (by omega) cj cj).within good
    rintro v ⟨mem,t,g,h₁,h₂⟩
    exact ⟨mem_sdiff.mpr ⟨mem,M.entry (by omega) cleanJ⟩,
      fun h ↦ free v h ⟨t,by omega⟩⟩
  have q : Trip f γ (outside R A X) Set.univ (M.root b j) (M.root (b+1) k) 0 := by
    apply (M.path _ _ _ _ (Nat.lt_succ_self _) stop cj ck).within p.last
    rintro v ⟨mem,t,g,_⟩
    have skip : v ∉ X := fun h ↦ clear (mem_image.mpr ⟨v,h,by dsimp [b] at *;omega⟩)
    exact ⟨mem_sdiff.mpr ⟨mem,skip⟩,fun h ↦ free v h ⟨by omega,by omega⟩⟩
  have endPath : Trip f γ (outside R A X) Set.univ (M.root (b+1) k) (M.root u k) 0 :=
    M.shaft hi endU ck fun v mem t g eq ↦ ⟨mem_sdiff.mpr ⟨mem,M.entry eq cleanK⟩,
      fun h ↦ free v h ⟨by omega,g⟩⟩
  simpa using (p.trans q).trans endPath

def loss (M : Stage f γ R l r c wrap) (n : ℕ) (X : Finset V) :=
  univ.filter fun j : Fin n ↦ j.val ∈ X.image M.col ∨
    ∃ Y ⊆ X, ∃ T, Hub f (R \ Y) T ∧ ∃ i, i < r ∧ M.root i j ∉ T

theorem loss_mono {Y : Finset V} (sub : X ⊆ Y) : M.loss n X ⊆ M.loss n Y := by
  intro j h
  apply mem_filter.mpr
  refine ⟨mem_univ _,?_⟩
  rcases (mem_filter.mp h).2 with hit|⟨U,s,u⟩
  · exact .inl (image_mono _ sub hit)
  exact .inr ⟨U,s.trans sub,u⟩

theorem loss_col {j : Fin n} (ok : j ∉ M.loss n X) : j.val ∉ X.image M.col :=
  fun hit ↦ ok (mem_filter.mpr ⟨mem_univ _,.inl hit⟩)

theorem loss_hub {j : Fin n} {T} (hub : Hub f (R \ X) T)
    (ok : j ∉ M.loss n X) (hi : i < r) : M.root i j ∈ T := by
  by_contra fail
  exact ok (mem_filter.mpr ⟨mem_univ _,.inr ⟨X,le_rfl,T,hub,i,hi,fail⟩⟩)

theorem loss_card (persistent : HubPersistent f R l) (sz : X.card ≤ l) (hn : n ≤ c) :
    (M.loss n X).card ≤ 100*X.card := by
  obtain ⟨T,hub⟩ := persistent X sz
  let U := univ.filter fun j : Fin n ↦ j.val ∈ X.image M.col
  have first : U.card ≤ X.card :=
    (card_le_card_of_injOn Fin.val (fun j hj ↦ (mem_filter.mp hj).2)
      Fin.val_injective.injOn).trans card_image_le
  have second : (M.loss n X \ U).card ≤ 78*X.card := by
    apply le_trans _ (M.anchor _ sz T hub)
    apply card_le_card_of_injOn (Fin.castLE hn) _ (Fin.castLE_injective _).injOn
    intro j hj
    obtain ⟨hit,ne⟩ := mem_sdiff.mp hj
    rcases (mem_filter.mp hit).2 with h|⟨Y,sy,C,inside,i,hi,fail⟩
    · exact (ne (mem_filter.mpr ⟨mem_univ _,h⟩)).elim
    have le := inside.cover T (hub.sub.trans (sdiff_subset_sdiff (Subset.refl _) sy))
      hub.strong hub.stable
    exact mem_filter.mpr ⟨mem_univ _,i,hi,fun h ↦ fail (le h)⟩
  have bound := card_le_card_sdiff_add_card.trans (Nat.add_le_add second first)
  omega

end Stage

end GroupOptimization.DeltaModularIP.Shared.Flow.Equality.Geometry

end

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Equality.Geometry

open Finset GainGraphs DirectedPaths
open scoped Classical

variable {V I G : Type} [AddCommGroup G] {f : I → Dart V} {γ : I → G}
    {R X : Finset V} {x y z : State V} {a b : G} {A B : Set V} {E F : Set I}
    {w h p l t n : ℕ}

/-- One level transition permits one token to move through an empty interval.
A transition may also keep all occupied columns. -/
inductive Jump : Finset (Fin w) → Finset (Fin w) → Prop
  | stay (S) : Jump S S
  | cross (S : Finset (Fin w)) (j k : Fin w)
      (clear : ∀ i ∈ S, i.val < min j.val k.val ∨ max j.val k.val < i.val) :
      Jump (insert j S) (insert k S)

inductive Plan : ℕ → Finset (Fin w) → Finset (Fin w) → Prop
  | empty (S) : Plan 0 S S
  | single {S T : Finset (Fin w)} (step : Jump S T) : Plan 1 S T
  | seq {i j : ℕ} {S T U : Finset (Fin w)} (p : Plan i S T) (q : Plan j T U) :
      Plan (i+j) S U

namespace Plan

theorem rev {S T : Finset (Fin w)} (p : Plan n S T) : Plan n T S := by
  induction p with
  | empty => exact .empty _
  | single p =>
    apply single
    cases p with
    | stay => exact .stay _
    | cross S j k h => exact .cross _ _ _ (by simpa only [min_comm k.val,max_comm k.val] using h)
  | seq _ _ a b => rw [add_comm]; exact b.seq a

def first (w n : ℕ) := univ.filter fun j : Fin w ↦ j.val < n

@[simp] theorem in_first {i : Fin w} : i ∈ first w n ↔ i.val < n := by simp [first]

theorem size (h : n ≤ w) : (first w n).card = n := by
  rcases h.eq_or_lt with rfl|h
  · rw [show first n n = univ by ext; simp,card_univ,Fintype.card_fin]
  let j : Fin w := ⟨n,h⟩
  have eq : first w n = Iio j := by ext; simp [Fin.lt_def,j]
  rw [eq,Fin.card_Iio]

private theorem packTo (S : Finset (Fin w)) (n : ℕ) (bound : n ≤ w) :
    ∃ T, Plan n S T ∧ T.card = S.card ∧ first w (min n S.card) ⊆ T := by
  induction n with
  | zero => exact ⟨S,empty _,rfl,by simp [first]⟩
  | succ n ih =>
    obtain ⟨T,p,eq,sub⟩ := ih (by omega)
    by_cases done : S.card ≤ n
    · exact ⟨T,p.seq (.single (.stay T)),eq,by
        rwa [min_eq_right (by omega : S.card ≤ n+1),← min_eq_right done]⟩
    rw [min_eq_left (by omega : n ≤ S.card)] at sub
    rw [min_eq_left (by omega : n+1 ≤ S.card)]
    let j : Fin w := ⟨n,by omega⟩
    have need : first w (n+1) ⊆ insert j (first w n) := by
      intro i hi
      have := in_first.mp hi
      apply mem_insert.mpr
      by_cases h : i.val = n
      · exact .inl (Fin.ext h)
      exact .inr (in_first.mpr (by omega))
    by_cases hj : j ∈ T
    · exact ⟨_,p.seq (.single (.stay T)),eq,need.trans (insert_subset hj sub)⟩
    have ne : (T \ first w n).Nonempty := by
      apply card_pos.mp
      rw [card_sdiff_of_subset sub,size (by omega : n ≤ w)]
      omega
    let k := (T \ first w n).min' ne
    have hk : k ∈ T ∧ k ∉ first w n := mem_sdiff.mp (min'_mem _ ne)
    have kn : n ≤ k.val := le_of_not_gt (fun h ↦ hk.2 (in_first.mpr h))
    have clear : ∀ i ∈ T.erase k, i.val < min k.val j.val ∨ max k.val j.val < i.val := by
      intro i hi
      obtain ⟨ne',mem⟩ := mem_erase.mp hi
      have jj : j.val = n := rfl
      by_cases h : i.val < n
      · left;omega
      have le : k ≤ i := min'_le _ _ (mem_sdiff.mpr ⟨mem,fun h' ↦ h (in_first.mp h')⟩)
      have lt : k.val < i.val := show k < i from lt_of_le_of_ne le (Ne.symm ne')
      right;omega
    have move := Jump.cross _ _ _ clear
    rw [insert_erase hk.1] at move
    refine ⟨_,p.seq (.single move),?_,need.trans (insert_subset_insert _ ?_)⟩
    · rw [card_insert_of_notMem (fun h ↦ hj (mem_of_mem_erase h)),
        card_erase_add_one hk.1,eq]
    exact fun _ hi ↦ mem_erase.mpr ⟨fun e ↦ hk.2 (e ▸ hi),sub hi⟩

theorem sorted (S : Finset (Fin w)) : Plan w S (first w S.card) := by
  obtain ⟨T,p,eq,sub⟩ := packTo S w le_rfl
  have le : S.card ≤ w := by simpa using card_le_univ S
  rw [min_eq_right le] at sub
  rwa [eq_of_subset_of_card_le sub (by rw [eq,size le])]

theorem link {S T : Finset (Fin w)} (h : S.card = T.card) : Plan (w+w) S T := by
  have p := sorted S
  rw [h] at p
  exact p.seq (sorted T).rev

end Plan

end GroupOptimization.DeltaModularIP.Shared.Flow.Equality.Geometry

end

/-! # Variations of the transfer columns and the obstruction matrix -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Equality

open Matrix Finset
open scoped Classical

variable {V I G : Type} [AddCommGroup G] {w : ℕ}

abbrev Var (V I : Type) := Derivation ℂ (Fn V I) (Fn V I)

def variableAt (e : I ⊕ V) : Fn V I :=
  algebraMap (Pol V I) (Fn V I) (MvPolynomial.X e)

def Basis (δ : I ⊕ V → Var V I) :=
  ∀ e j, δ e (variableAt j) = if e = j then 1 else 0

variable [Fintype V] [Fintype I]

def inv (f : I → Dart V) (c : I ⊕ V → ℂ) := (generic f c)⁻¹

def expose {K : Type} [Field K] (τ : Terminals V w) (A : Matrix (State V) (State V) K)
    (s : K) : Matrix (Port w) (State V) K :=
  of fun i j ↦ scale s i.1 * A (hole τ i) j

def plain (f : I → Dart V) (τ : Terminals V w) :=
  expose τ (inv f (fun _ ↦ 1)) 1

def colored (f : I → Dart V) (γ : I → G) (τ : Terminals V w) (j : AddChar G ℂ)
    (s : Fn V I) :=
  expose τ (inv f (twist γ j)) s

def defect (f : I → Dart V) (γ : I → G) (τ : Terminals V w) (j : AddChar G ℂ)
    (s : Fn V I) :=
  residual (response f γ τ 1) (response f γ τ j) s

end GroupOptimization.DeltaModularIP.Shared.Flow.Equality

end
