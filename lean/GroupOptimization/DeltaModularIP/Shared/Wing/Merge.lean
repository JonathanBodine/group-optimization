import GroupOptimization.DeltaModularIP.Shared.Block.Replace
import GroupOptimization.DeltaModularIP.Shared.Wing.Cost

/-! # Writing a binary reading in private coordinates

Choose coordinate slots for the entire projected space and lift the
unit vectors on these slots back to the original space. A linear form
determined by the projection is the sum of those slots whose unit lift
is read as one.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Wing

open Block Binary Module Finset
open scoped Classical

variable {ι : Type} [Fintype ι] {U : Submodule (ZMod 2) (ι → ZMod 2)}
    {D : Set ι} {g : (ι → ZMod 2) →ₗ[ZMod 2] ZMod 2}

theorem Reads.sparse (h : Reads U D g) :
    ∃ S : Finset D, S.card ≤ finrank (ZMod 2) (project U D) ∧
      ∀ x ∈ U, g x = ∑ i ∈ S, x i := by
  obtain ⟨J,_,hp⟩ := choose_eq (project U D) Set.univ
  have size : J.toFinset.card ≤ finrank (ZMod 2) (project U D) := by
    have eq := hp.card
    rw [Set.univ_inter,Nat.card_eq_fintype_card,← Set.toFinset_card] at eq
    exact eq.trans_le ((Submodule.finrank_mono (sectionSpace_le_project _ _)).trans
      (finrank_project_le _ _))
  have units (i : D) : ∃ x ∈ U, ∀ j ∈ J, x j = if j = i then 1 else 0 := by
    obtain ⟨v,⟨x,hx,rfl⟩,_,eq⟩ := (hp (fun j ↦ if j = i then 1 else 0)).exists
    exact ⟨x,hx,fun j hj ↦ eq j ⟨Set.mem_univ _,hj⟩⟩
  choose f hf unit using units
  refine ⟨J.toFinset.filter (fun i ↦ g (f i) ≠ 0),(card_filter_le ..).trans size,?_⟩
  intro x hx
  let y := ∑ i ∈ J.toFinset, x i • f i
  have hy : y ∈ U := U.sum_mem fun i _ ↦ U.smul_mem _ (hf i)
  have agree (j : D) (hj : j ∈ J) : y j = x j := by
    simp only [y,Finset.sum_apply,Pi.smul_apply,unit _ j hj,smul_eq_mul]
    simp [hj]
  have eq : restrictCoords (ZMod 2) D y = restrictCoords (ZMod 2) D x :=
    (hp (restrictCoords (ZMod 2) D x)).unique
      ⟨mem_project.mpr ⟨y,hy,rfl⟩,Set.subset_univ _,fun j hj ↦ agree j hj.2⟩
      ⟨mem_project.mpr ⟨x,hx,rfl⟩,Set.subset_univ _,fun _ _ ↦ rfl⟩
  have same := h (x - y) (U.sub_mem hx hy)
    (fun i hi ↦ sub_eq_zero.mpr (congrFun eq ⟨i,hi⟩).symm)
  rw [map_sub,sub_eq_zero] at same
  rw [same,show g y = ∑ i ∈ J.toFinset, x i * g (f i) by simp [y],sum_filter]
  refine sum_congr rfl fun i _ ↦ ?_
  by_cases zero : g (f i) = 0
  · simp [zero]
  have one : g (f i) = 1 := (by decide : ∀ t : ZMod 2, t ≠ 0 → t = 1) _ zero
  simp [one]

end GroupOptimization.DeltaModularIP.Shared.Wing

/-! # Pair sums and assignment of wings

In rank at most two, the only readings left to check beyond the
coordinates are sums of two distinct directions. A represented sum
cannot straddle a cut of the simplified labels when each summand is
witnessed on just one side.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Wing

open Binary Block Finset
open scoped Classical

variable {ι : Type} {U : Submodule (ZMod 2) (ι → ZMod 2)} {D A R : Set ι}

theorem Shows.sums (h : Shows U D A) : Sums U D A := by
  rintro i hi j hj ⟨x,hx,ne⟩
  let q : ι → ((ι → ZMod 2) →ₗ[ZMod 2] ZMod 2) := LinearMap.proj
  let g := q i + q j
  have reads : Reads U D g := by
    intro y _ zero
    change y i + y j = 0
    rw [zero _ hi,zero _ hj,zero_add]
  exact h g reads ⟨x,hx,(by decide : ∀ a b : ZMod 2, a ≠ b → a + b ≠ 0) _ _ ne⟩

theorem pairTest :
    open Matrix Module Function in
    ∀ {ι : Type} [Fintype ι] (B : Submodule (ZMod 2) (ι → ZMod 2)) (D A : Set ι),
      D ⊆ A → finrank (ZMod 2) (project B D) ≤ 2 → (Shows B D A ↔ Sums B D A) := by
  intro ι _ B D A sub bound
  refine ⟨Shows.sums,?_⟩
  rintro sums g reads ⟨x,hx,ne⟩
  obtain ⟨S,size,eq⟩ := reads.sparse
  have le := size.trans bound
  have pos : 0 < S.card := by
    apply card_pos.mpr
    by_contra! empty
    exact ne (by simp [eq x hx,empty])
  rcases (show S.card = 1 ∨ S.card = 2 by omega) with one | two
  · obtain ⟨i,rfl⟩ := card_eq_one.mp one
    exact ⟨i,sub i.property,fun y hy ↦ by simpa using (eq y hy).symm⟩
  obtain ⟨i,j,ij,rfl⟩ := card_eq_two.mp two
  have add (y) (hy : y ∈ B) : g y = y i + y j := by simpa [ij] using eq y hy
  have diff : x i ≠ x j := by
    intro same
    exact ne ((add x hx).trans ((by decide : ∀ a b : ZMod 2, a = b → a + b = 0) _ _ same))
  obtain ⟨k,hk,h⟩ := sums i i.property j j.property ⟨x,hx,diff⟩
  exact ⟨k,hk,fun y hy ↦ (h y hy).trans (add y hy).symm⟩

/-- Every live coordinate is represented on one of the two shores. -/
private theorem opposite_zero (hr : Simplifies U R) {T : Set R} {x y : ι → ZMod 2}
    (hx : x ∈ U) (hy : y ∈ U) (left : ∀ i ∈ T, x i.val = 0)
    (right : ∀ i ∈ Tᶜ, y i.val = 0) (k : ι) (ne : x k ≠ 0) : y k = 0 := by
  obtain ⟨j,hj,eq⟩ := (hr.cover k).resolve_left (fun h ↦ ne (h x hx))
  exact (eq y hy).trans (right ⟨j,hj⟩ (fun mem ↦ ne ((eq x hx).trans (left _ mem))))

theorem majority :
    open Matrix Module Function in
    ∀ {ι C : Type} [Fintype ι] (B : Submodule (ZMod 2) (ι → ZMod 2)) (P : Set ι → Prop)
      (p : ι → C) (I R : Set ι), System B P p I → Simplifies (center B I) R →
      ∀ A : Set R, Assigns (center B I) p A := by
  intro ι C _ B P p I R sys hr A c
  by_contra bad
  unfold Determines at bad
  push Not at bad
  obtain ⟨⟨x,hx,left,i,hi,ni⟩,⟨y,hy,right,j,hj,nj⟩⟩ := bad
  have yi := opposite_zero hr hx hy left right i ni
  have xj := opposite_zero hr hy hx right (by simpa using left) j nj
  have ne : i ≠ j := fun eq ↦ ni (eq.symm ▸ xj)
  have two : 2 ≤ Nat.card (fiber p c) := by
    rw [Nat.card_coe_set_eq]
    have sub : ({i,j} : Set ι) ⊆ fiber p c := Set.insert_subset hi (Set.singleton_subset_iff.mpr hj)
    simpa [ne] using Set.ncard_le_ncard sub
  have sums := (sys.wings c two).2.1.sums
  obtain ⟨k,_,eq⟩ := sums i hi j hj ⟨x,hx,fun he ↦ ni (he.trans xj)⟩
  have xk : x k ≠ 0 := by rwa [eq x hx,xj,add_zero]
  have yk := opposite_zero hr hx hy left right k xk
  rw [eq y hy,yi,zero_add] at yk
  exact nj yk

end GroupOptimization.DeltaModularIP.Shared.Wing

/-! # Two live classes on an unexposed wing

A missing sum in rank two supplies two independent coordinate readings.
The remaining coordinates are zero or copies of these two, since their sum
is missing. Exchanging a pivot that separates one class and hits the other
would produce all three nonzero readings.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Wing

open Binary Block Function Module
open scoped Classical

variable {ι : Type} {U : Submodule (ZMod 2) (ι → ZMod 2)} {D I J : Set ι}
    {P : Chart U D}

theorem Chart.rank [Fintype ι] (P : Chart U D) :
    finrank (ZMod 2) (project P.space D) = cutOrder U D := by
  let f := Pivots.slots D P.slots
  have top : (project U D).map f = ⊤ := by
    refine eq_top_iff.mpr fun y _ ↦ ?_
    obtain ⟨x,_,hx⟩ := exists_zero_extension (D ∩ P.slots) y
    obtain ⟨z,hz,_,eq⟩ := (P.basis x).exists
    exact ⟨_,mem_project.mpr ⟨z,hz,rfl⟩,funext fun i ↦
      (eq _ i.property).trans (congrFun hx i)⟩
  have ker : project P.space D = project U D ⊓ LinearMap.ker f := by
    ext y
    constructor
    · rintro ⟨x,⟨hx,hk⟩,rfl⟩
      exact ⟨mem_project.mpr ⟨x,hx,rfl⟩,LinearMap.mem_ker.mpr
        (funext fun i ↦ congrFun (LinearMap.mem_ker.mp hk) ⟨i,i.property.2⟩)⟩
    rintro ⟨⟨x,hx,rfl⟩,hk⟩
    exact ⟨x,⟨hx,LinearMap.mem_ker.mpr (funext fun i ↦
      congrFun (LinearMap.mem_ker.mp hk) ⟨i,P.inside i.property,i.property⟩)⟩,rfl⟩
  have loss := finrank_map_add_finrank_inf_ker (project U D) f
  rw [top,finrank_top,finrank_pi,← Nat.card_eq_fintype_card,P.basis.card,← ker] at loss
  have := cutOrder_add_finrank_sectionSpace U D
  omega

theorem Classes.rev (h : Classes P I J) : Classes P J I := by
  refine ⟨h.right,h.left,h.disjoint.symm,h.second,h.first,?_,?_⟩
  · intro x hx
    obtain ⟨a,b,eq⟩ := h.values x hx
    refine ⟨b,a,fun i hi ↦ ?_⟩
    rw [eq i hi]
    by_cases mem : i ∈ I
    · simp [mem,Set.disjoint_left.mp h.disjoint mem]
    simp [mem]
  intro a b
  obtain ⟨x,hx,hb,ha⟩ := h.attain b a
  exact ⟨x,hx,ha,hb⟩

theorem Classes.live_iff (h : Classes P I J) {e : ι} (he : e ∈ D) :
    P.Live e ↔ e ∈ I ∨ e ∈ J := by
  constructor
  · rintro ⟨x,hx,ne⟩
    obtain ⟨a,b,eq⟩ := h.values x hx
    by_contra! off
    exact ne (by simp [eq e he,off])
  obtain ⟨x,hx,first,second⟩ := h.attain 1 1
  rintro (hi | hj)
  · exact ⟨x,hx,by rw [first _ hi]; exact one_ne_zero⟩
  exact ⟨x,hx,by rw [second _ hj]; exact one_ne_zero⟩

namespace Pattern

theorem unit {i j : ι} (live : P.Live i)
    (diff : ∃ x ∈ P.space, x i ≠ x j) :
    ∃ x ∈ P.space, x i = 1 ∧ x j = 0 := by
  obtain ⟨x,hx,ne⟩ := diff
  by_cases h : x i = 1
  · exact ⟨x,hx,h,(by decide : ∀ a b : ZMod 2, a ≠ b → a = 1 → b = 0) _ _ ne h⟩
  obtain ⟨y,hy,ny⟩ := live
  have yi := (by decide : ∀ a : ZMod 2, a ≠ 0 → a = 1) _ ny
  by_cases zero : y j = 0
  · exact ⟨y,hy,yi,zero⟩
  exact ⟨x+y,P.space.add_mem hx hy,
    (by decide : ∀ a b : ZMod 2, a ≠ 1 → b = 1 → a+b = 1) _ _ h yi,
    (by decide : ∀ a b c : ZMod 2, a ≠ b → a ≠ 1 → c ≠ 0 → b+c = 0) _ _ _ ne h zero⟩

theorem coordinates [Fintype ι] {i j : ι} (rank : cutOrder U D = 2)
    (hi : i ∈ D) (hj : j ∈ D) {x y : ι → ZMod 2}
    (hx : x ∈ P.space) (hy : y ∈ P.space)
    (xi : x i = 1) (xj : x j = 0) (yi : y i = 0) (yj : y j = 1) :
    ∀ w ∈ P.space, ∀ e ∈ D, w e = w i * x e + w j * y e := by
  let V := project P.space D
  let c : D → ((D → ZMod 2) →ₗ[ZMod 2] ZMod 2) := LinearMap.proj
  let f := ((c ⟨i,hi⟩).prod (c ⟨j,hj⟩)).comp V.subtype
  have surj : Surjective f := by
    rintro ⟨a,b⟩
    have mem := P.space.add_mem (P.space.smul_mem a hx) (P.space.smul_mem b hy)
    refine ⟨⟨_,mem_project.mpr ⟨_,mem,rfl⟩⟩,?_⟩
    change ((a • x + b • y) i,(a • x + b • y) j) = (a,b)
    simp [xi,xj,yi,yj]
  have inj : Injective f := by
    apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := f) ?_).mpr surj
    simp [V,P.rank,rank,finrank_prod]
  intro w hw e he
  have mem := P.space.add_mem (P.space.smul_mem (w i) hx) (P.space.smul_mem (w j) hy)
  have eq : (⟨_,mem_project.mpr ⟨_,hw,rfl⟩⟩ : V) = ⟨_,mem_project.mpr ⟨_,mem,rfl⟩⟩ := by
    apply inj
    change (w i,w j) = ((w i • x + w j • y) i,(w i • x + w j • y) j)
    simp [xi,xj,yi,yj]
  exact congrFun (congrArg Subtype.val eq) ⟨e,he⟩

end Pattern

theorem hasClasses :
    open Finset Matrix in
    ∀ {ι : Type} [Fintype ι] (B : Submodule (ZMod 2) (ι → ZMod 2)) (X : Set ι)
      (P : Chart B X), cutOrder B X = 2 → ¬ Shows P.space X X →
        ∃ I J, Classes P I J := by
  intro ι _ U D P rank fail
  have missing : ¬ Sums P.space D D := mt
    (pairTest P.space D D (Set.Subset.refl _) (P.rank.trans rank).le).mpr fail
  unfold Sums at missing
  push Not at missing
  obtain ⟨i,hi,j,hj,diff,miss⟩ := missing
  have li : P.Live i := by
    obtain ⟨x,hx,ne⟩ := miss j hj
    exact ⟨x,hx,fun h ↦ ne (by rw [h,zero_add])⟩
  have lj : P.Live j := by
    obtain ⟨x,hx,ne⟩ := miss i hi
    exact ⟨x,hx,fun h ↦ ne (by rw [h,add_zero])⟩
  obtain ⟨x,hx,xi,xj⟩ := Pattern.unit li diff
  obtain ⟨w,hw,ne⟩ := diff
  obtain ⟨y,hy,yj,yi⟩ := Pattern.unit lj ⟨w,hw,ne.symm⟩
  have read := Pattern.coordinates rank hi hj hx hy xi xj yi yj
  let I := {e ∈ D | x e = 1}
  let J := {e ∈ D | y e = 1}
  have dis : Disjoint I J := by
    refine Set.disjoint_left.mpr fun e he hf ↦ ?_
    obtain ⟨z,hz,ne⟩ := miss e he.1
    exact ne (by rw [read z hz e he.1,he.2,hf.2,mul_one,mul_one])
  have zX (e : ι) (he : e ∈ D) (h : e ∉ I) : x e = 0 :=
    (by decide : ∀ a : ZMod 2, a ≠ 1 → a = 0) _ fun v ↦ h ⟨he,v⟩
  have zY (e : ι) (he : e ∈ D) (h : e ∉ J) : y e = 0 :=
    (by decide : ∀ a : ZMod 2, a ≠ 1 → a = 0) _ fun v ↦ h ⟨he,v⟩
  refine ⟨I,J,fun _ h ↦ h.1,fun _ h ↦ h.1,dis,⟨i,hi,xi⟩,⟨j,hj,yj⟩,?_,?_⟩
  · intro z hz
    refine ⟨z i,z j,fun e he ↦ ?_⟩
    rw [read z hz e he]
    by_cases mem : e ∈ I
    · simp [mem,mem.2,zY e he (Set.disjoint_left.mp dis mem)]
    rw [ite_eq_right mem,zX e he mem]
    by_cases other : e ∈ J
    · simp [other,other.2]
    simp [other,zY e he other]
  intro a b
  refine ⟨a • x + b • y,P.space.add_mem (P.space.smul_mem _ hx) (P.space.smul_mem _ hy),?_,?_⟩
  · intro e he
    simp [he.2,zY e he.1 (Set.disjoint_left.mp dis he)]
  intro e he
  simp [he.2,zX e he.1 (Set.disjoint_left.mp dis.symm he)]

namespace Pattern

/-- Two live labels with different values on a word belong to opposite
classes, so any third label matching the first on that word, if live,
must agree with it throughout the space. -/
theorem same {p q r : ι} (h : Classes P I J)
    (hp : p ∈ D) (hq : q ∈ D) (hr : r ∈ D)
    {x y : ι → ZMod 2} (hx : x ∈ P.space) (hy : y ∈ P.space)
    (xp : x p = 1) (xq : x q = 1) (xr : x r = 0) (yr : y r = 1) :
    y p = y q := by
  have live : P.Live r := ⟨y,hy,by rw [yr]; exact one_ne_zero⟩
  obtain ⟨a,b,f⟩ := h.values x hx
  obtain ⟨c,d,g⟩ := h.values y hy
  rw [f p hp] at xp
  rw [f q hq] at xq
  rw [f r hr] at xr
  rw [g p hp,g q hq]
  rcases (h.live_iff hr).mp live with left | right
  · simp [left] at xr
    simp [xr] at xp xq
    grind
  simp [right,Set.disjoint_left.mp h.disjoint.symm right] at xr
  simp [xr] at xp xq
  grind

end Pattern

theorem noMixed_of_exchange (ex : (
    open Finset Matrix in
    ∀ {ι : Type} (B : Submodule (ZMod 2) (ι → ZMod 2)) (S : Set ι) (P : Chart B S)
      (i e : ι), i ∈ P.slots → e ∈ S → e ∉ P.slots → P.row i e = 1 →
      ∃ Q, P.Swap Q i e)) :
    open Finset Matrix in
    ∀ {ι : Type} [Fintype ι] (B : Submodule (ZMod 2) (ι → ZMod 2)) (X : Set ι)
      (P : Chart B X) (I J : Set ι), cutOrder B X = 2 → Unexposed B X →
        Classes P I J → ∀ i ∈ P.slots, Mixed P i I → ¬ Hits P i J := by
  rintro ι _ U D P I J rank unexp h i hi ⟨p,hp,q,hq,diff⟩ ⟨e,he,hit⟩
  obtain ⟨x,hx,xI,xJ⟩ := h.attain 1 0
  obtain ⟨y,hy,yI,yJ⟩ := h.attain 0 1
  have pin {z : ι → ZMod 2} (hz : z ∈ P.space) (j : ι) (hj : j ∈ P.slots) : z j = 0 :=
    congrFun (LinearMap.mem_ker.mp hz.2) ⟨j,hj⟩
  have off : e ∉ P.slots := fun hl ↦ one_ne_zero ((yJ e he).symm.trans (pin hy e hl))
  obtain ⟨Q,swap⟩ := ex U D P i e hi (h.right he) off hit
  obtain ⟨L,R,g⟩ := hasClasses U D Q rank (unexp Q)
  have xx := swap.2.2.2.1 x hx
  have yy := swap.2.2.2.1 y hy
  simp only [xJ e he,zero_smul,add_zero] at xx
  simp only [yJ e he,one_smul] at yy
  have atI : (y + P.row i) i = 1 := by simp [pin hy i hi,P.entry i hi i hi]
  have eq := Pattern.same g (h.left hp) (h.left hq) (P.inside hi) xx yy
    (xI p hp) (xI q hq) (pin hx i hi) atI
  exact diff (by simpa [yI p hp,yI q hq] using eq)

end GroupOptimization.DeltaModularIP.Shared.Wing

/-! # Private charts and clearing a word

Each row is the private word for a unit input. Subtracting the private
rows with their prescribed coefficients leaves a word in the center.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Wing

open Binary Block Finset
open scoped Classical

variable {ι : Type} {U : Submodule (ZMod 2) (ι → ZMod 2)} {D : Set ι}

theorem Chart.of_private {J : Set ι} (inside : J ⊆ D) (h : Private U D J) :
    ∃ P : Chart U D, P.slots = J := by
  choose row words using fun i : ι ↦ (h (fun j ↦ if i = j then 1 else 0)).exists
  exact ⟨⟨J,inside,h,row,fun i _ ↦ (words i).1,fun i _ ↦ (words i).2.1,
    fun i _ j hj ↦ (words i).2.2 j ⟨inside hj,hj⟩⟩,rfl⟩

theorem chart_exists [Fintype ι] (U : Submodule (ZMod 2) (ι → ZMod 2)) (D : Set ι) :
    Nonempty (Chart U D) := by
  obtain ⟨J,inside,h⟩ := choose_eq U D
  obtain ⟨P,_⟩ := Chart.of_private inside h
  exact ⟨P⟩

theorem Chart.decompose [Fintype ι] (P : Chart U D) (x : ι → ZMod 2) (hx : x ∈ U) :
    ∃ y ∈ P.space, x = y + ∑ i ∈ P.slots.toFinset, x i • P.row i := by
  let z := ∑ i ∈ P.slots.toFinset, x i • P.row i
  have hz : z ∈ U := U.sum_mem fun i hi ↦ U.smul_mem _ (P.mem i (Set.mem_toFinset.mp hi))
  refine ⟨x - z,⟨U.sub_mem hx hz,LinearMap.mem_ker.mpr ?_⟩,(sub_add_cancel x z).symm⟩
  funext j
  change x j - z j = 0
  apply sub_eq_zero.mpr
  simp only [z,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [sum_eq_single_of_mem j.val (Set.mem_toFinset.mpr j.property)]
  · simp [P.entry _ j.property _ j.property]
  intro i hi ne
  simp [P.entry i (Set.mem_toFinset.mp hi) _ j.property,ne]

end GroupOptimization.DeltaModularIP.Shared.Wing

/-! # Exchanging a private coordinate

The old pivot row adjusts the new coordinate without changing any
other retained slot. A private word vanishing on those retained slots
is a multiple of that row, hence is detected by the new coordinate.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Wing.Exchange

open Function Block
open scoped Classical

variable {ι : Type} {U : Submodule (ZMod 2) (ι → ZMod 2)} {D : Set ι}
    {P : Chart U D} {i e : ι}

theorem away {j : ι} (hi : i ∈ P.slots) (hj : j ∈ P.slots \ {i}) :
    P.row i j = 0 := by
  rw [P.entry i hi j hj.1,ite_eq_right (Ne.symm hj.2)]

theorem add_support {x y : ι → ZMod 2} (hx : support x ⊆ D) (hy : support y ⊆ D)
    (a : ZMod 2) : support (x + a • y) ⊆ D := by
  intro j ne
  by_contra out
  have xj : x j = 0 := by_contra fun hn ↦ out (hx hn)
  have yj : y j = 0 := by_contra fun hn ↦ out (hy hn)
  exact ne (by simp [xj,yj])

private theorem detect (hi : i ∈ P.slots) (hit : P.row i e = 1)
    {x : ι → ZMod 2} (hx : x ∈ U) (sub : support x ⊆ D)
    (zero : ∀ j ∈ P.slots \ {i}, x j = 0) (he : x e = 0) : x = 0 := by
  have eq : x = x i • P.row i := by
    refine (P.basis x).unique ⟨hx,sub,fun _ _ ↦ rfl⟩
      ⟨U.smul_mem _ (P.mem i hi),?_,?_⟩
    · intro j ne
      exact P.supp i hi (show P.row i j ≠ 0 from fun hz ↦ ne (by simp [hz]))
    intro j hj
    by_cases same : j = i
    · subst j
      simp [P.entry i hi i hi]
    have mem : j ∈ P.slots \ {i} := ⟨hj.2,same⟩
    simp [away hi mem,zero _ mem]
  have xi : x i = 0 := by simpa [he,hit] using (congrFun eq e).symm
  exact eq.trans (by rw [xi,zero_smul])

theorem basis (hi : i ∈ P.slots) (he : e ∈ D) (hit : P.row i e = 1) :
    Private U D (insert e (P.slots \ {i})) := by
  intro x
  obtain ⟨z,⟨hz,sub,eq⟩,_⟩ := P.basis x
  let y := z + (x e - z e) • P.row i
  have mem : y ∈ U := U.add_mem hz (U.smul_mem _ (P.mem i hi))
  have supp : support y ⊆ D := add_support sub (P.supp i hi) _
  have read (j) (hj : j ∈ D ∩ insert e (P.slots \ {i})) : y j = x j := by
    rcases hj.2 with rfl | old
    · simp [y,hit]
    simp [y,away hi old,eq j ⟨hj.1,old.1⟩]
  refine ⟨y,⟨mem,supp,read⟩,?_⟩
  rintro w ⟨hw,sw,ew⟩
  have agree (j) (hj : j ∈ D ∩ insert e (P.slots \ {i})) : (w - y) j = 0 :=
    sub_eq_zero.mpr ((ew j hj).trans (read j hj).symm)
  refine sub_eq_zero.mp (detect hi hit (U.sub_mem hw mem) ?_ (fun j hj ↦
    agree j ⟨P.inside hj.1,Or.inr hj⟩) (agree e ⟨he,Or.inl rfl⟩))
  simpa only [neg_one_smul,sub_eq_add_neg] using add_support sw supp (-1)

end GroupOptimization.DeltaModularIP.Shared.Wing.Exchange

/-! # Pivoting a private chart inside a wing

On the retained slots the pivot row vanishes. Adding it to each row
that meets the new coordinate therefore restores the identity chart.
The same operation on cleared words is inverted by clearing the old
coordinate.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Wing

open Function Binary Block Exchange
open scoped Classical

private theorem row_unique {ι : Type} {U : Submodule (ZMod 2) (ι → ZMod 2)}
    {D : Set ι} {Q : Chart U D} {j : ι} (hj : j ∈ Q.slots)
    {x : ι → ZMod 2} (hx : x ∈ U) (sub : support x ⊆ D)
    (entry : ∀ k ∈ Q.slots, x k = if j = k then 1 else 0) : Q.row j = x :=
  (Q.basis x).unique ⟨Q.mem j hj,Q.supp j hj,
    fun k hk ↦ (Q.entry j hj k hk.2).trans (entry k hk.2).symm⟩
    ⟨hx,sub,fun _ _ ↦ rfl⟩

private theorem twice (a : ZMod 2) : a + a = 0 := by revert a; decide

theorem exchange :
    open Finset Matrix Module in
    ∀ {ι : Type} (B : Submodule (ZMod 2) (ι → ZMod 2)) (S : Set ι) (P : Chart B S)
      (i e : ι), i ∈ P.slots → e ∈ S → e ∉ P.slots → P.row i e = 1 →
      ∃ Q, P.Swap Q i e := by
  intro ι B S P i e hi he fresh hit
  have inside : insert e (P.slots \ {i}) ⊆ S :=
    Set.insert_subset he (Set.sdiff_subset.trans P.inside)
  obtain ⟨Q,slots⟩ := Chart.of_private inside (basis hi he hit)
  have new : e ∈ Q.slots := by rw [slots]; exact Or.inl rfl
  have old (k) (hk : k ∈ P.slots \ {i}) : k ∈ Q.slots := by
    rw [slots]
    exact Or.inr hk
  refine ⟨Q,slots,?_,?_,?_,?_⟩
  · apply row_unique new (P.mem i hi) (P.supp i hi)
    intro k hk
    rw [slots] at hk
    rcases hk with rfl | hk
    · simp [hit]
    have ne : e ≠ k := fun eq ↦ fresh (eq.symm ▸ hk.1)
    simp [ne,away hi hk]
  · intro j hj ne
    apply row_unique (old j ⟨hj,ne⟩) (B.add_mem (P.mem j hj) (B.smul_mem _ (P.mem i hi)))
      (add_support (P.supp j hj) (P.supp i hi) _)
    intro k hk
    rw [slots] at hk
    rcases hk with rfl | hk
    · have je : j ≠ k := fun eq ↦ fresh (eq ▸ hj)
      simp [hit,je,twice]
    simp [away hi hk,P.entry j hj k hk.1]
  · intro x hx
    refine ⟨B.add_mem hx.1 (B.smul_mem _ (P.mem i hi)),LinearMap.mem_ker.mpr ?_⟩
    funext k
    have hk := slots.le k.property
    change x k + x e * P.row i k = 0
    rcases hk with eq | ok
    · rw [show k.val = e from eq,hit,mul_one,twice]
    have zero : x k = 0 := congrFun (LinearMap.mem_ker.mp hx.2) ⟨k,ok.1⟩
    rw [away hi ok,zero,mul_zero,add_zero]
  intro y hy
  have zero (k) (hk : k ∈ Q.slots) : y k = 0 := congrFun (LinearMap.mem_ker.mp hy.2) ⟨k,hk⟩
  refine ⟨y + y i • P.row i,⟨B.add_mem hy.1 (B.smul_mem _ (P.mem i hi)),
    LinearMap.mem_ker.mpr ?_⟩,?_⟩
  · funext k
    change y k + y i * P.row i k = 0
    by_cases eq : k.val = i
    · simp [eq,P.entry i hi i hi,twice]
    have ok : k.val ∈ P.slots \ {i} := ⟨k.property,eq⟩
    rw [zero _ (old _ ok),away hi ok,mul_zero,add_zero]
  funext j
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,zero e new,hit,mul_one,zero_add,
    add_assoc,twice,add_zero]

end GroupOptimization.DeltaModularIP.Shared.Wing

/-! # The region of the mixed private rows

Adjoin to the first class all labels touched by a private row
reachable from a mixed row. In the absence of a path to the second
class, the region remains disjoint from that class. Every other
row is constant on the first class and zero elsewhere in the region.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Wing.Singleton

open Binary Module
open scoped Classical

variable {ι : Type} {B : Submodule (ZMod 2) (ι → ZMod 2)} {D I J : Set ι}
    {P : Chart B D}

def region (P : Chart B D) (I J : Set ι) : Set ι :=
  I ∪ {e | ∃ i ∈ P.slots, Source P I J i ∧ P.row i e = 1}

theorem inside (h : Classes P I J) : region P I J ⊆ D := by
  rintro e (hi | ⟨i,hi,_,one⟩)
  · exact h.left hi
  exact P.supp i hi (show P.row i e ≠ 0 by rw [one]; exact one_ne_zero)

theorem outside (h : Classes P I J) (stop : ∀ i ∈ P.slots, Source P I J i → ¬ Hits P i J)
    {e : ι} (he : e ∈ region P I J) : e ∉ J := by
  rcases he with hi | ⟨i,hi,src,one⟩
  · exact Set.disjoint_left.mp h.disjoint hi
  exact fun hj ↦ stop i hi src ⟨e,hj,one⟩

private theorem binary_one {a : ZMod 2} (h : a ≠ 0) : a = 1 :=
  (by decide : ∀ b : ZMod 2, b ≠ 0 → b = 1) _ h

theorem source_section {i : ι} (hi : i ∈ P.slots) (src : Source P I J i) :
    restrictCoords (ZMod 2) (region P I J) (P.row i) ∈ sectionSpace B (region P I J) := by
  refine mem_sectionSpace.mpr ⟨_,P.mem i hi,?_,rfl⟩
  funext e
  by_contra ne
  exact e.property (Or.inr ⟨i,hi,src,binary_one ne⟩)

theorem other_row (h : Classes P I J)
    (stop : ∀ i ∈ P.slots, Source P I J i → ¬ Hits P i J)
    {i : ι} (hi : i ∈ P.slots) (other : ¬ Source P I J i) :
    ∃ a, ∀ e ∈ region P I J, P.row i e = if e ∈ I then a else 0 := by
  obtain ⟨j,hj⟩ := h.first
  refine ⟨P.row i j,?_⟩
  intro e he
  split
  · next mem =>
    exact by_contra fun ne ↦ other ⟨i,hi,⟨e,mem,j,hj,ne⟩,.refl⟩
  next miss =>
    by_contra ne
    have stepD := inside h he
    have missJ := outside h stop he
    obtain ⟨k,hk,⟨s,hs,mix,path⟩,one⟩ := he.resolve_left miss
    exact other ⟨s,hs,mix,path.tail ⟨hk,hi,e,stepD,miss,missJ,one,binary_one ne⟩⟩

end GroupOptimization.DeltaModularIP.Shared.Wing.Singleton

/-! # Three-connectivity forces the first live class to be a singleton

Modulo the supported section, all readings on the reachable region
are multiples of the first class indicator. The complementary shore
has at least two labels since it includes the complement of an
order-two block. This gives the order-one cut.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Wing

open Binary Module
open scoped Classical

namespace Singleton

variable {ι : Type} [Fintype ι] {B : Submodule (ZMod 2) (ι → ZMod 2)} {D I J : Set ι}
    {P : Chart B D}

theorem order_le (h : Classes P I J)
    (stop : ∀ i ∈ P.slots, Source P I J i → ¬ Hits P i J) :
    cutOrder B (region P I J) ≤ 1 := by
  let X := region P I J
  let v := fun e : X ↦ if e.val ∈ I then (1 : ZMod 2) else 0
  let L := Submodule.span (ZMod 2) {v}
  let W := sectionSpace B X ⊔ L
  let r := restrictCoords (ZMod 2) X
  have line {y : ι → ZMod 2} (a : ZMod 2)
      (hy : ∀ e ∈ X, y e = if e ∈ I then a else 0) : r y ∈ W := by
    refine Submodule.mem_sup_right (Submodule.mem_span_singleton.mpr ⟨a,?_⟩)
    funext e
    change a * v e = y e
    rw [hy _ e.property]
    simp [v]
  have le : project B X ≤ W := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨y,hy,eq⟩ := P.decompose x hx
    obtain ⟨a,_,values⟩ := h.values y hy
    have cy : r y ∈ W := by
      apply line a
      intro e he
      simpa only [ite_eq_right (outside h stop he)] using values e (inside h he)
    change r x ∈ W
    rw [eq,map_add,map_sum]
    apply W.add_mem cy
    refine W.sum_mem fun i hi ↦ ?_
    rw [map_smul]
    apply W.smul_mem
    have mem := Set.mem_toFinset.mp hi
    by_cases src : Source P I J i
    · exact Submodule.mem_sup_left (source_section mem src)
    obtain ⟨b,other⟩ := other_row h stop mem src
    exact line b other
  have dim : finrank (ZMod 2) L ≤ 1 := by
    by_cases zero : v = 0
    · unfold L
      rw [Submodule.span_singleton_eq_bot.mpr zero,finrank_bot]
      exact Nat.zero_le _
    exact (finrank_span_singleton zero).le
  have rank := Submodule.finrank_mono le
  unfold W at rank
  have := Submodule.finrank_sup_add_finrank_inf_eq (sectionSpace B X) L
  have := cutOrder_add_finrank_sectionSpace B X
  change cutOrder B X ≤ 1
  omega

end Singleton

theorem singleton_of_noPath (np : (
    open Finset Matrix Function Block in
    ∀ {ι : Type} [Fintype ι] (B : Submodule (ZMod 2) (ι → ZMod 2)) (X : Set ι)
      (P : Chart B X) (I J : Set ι), cutOrder B X = 2 → Unexposed B X →
        Classes P I J → ∀ i ∈ P.slots, Source P I J i → ¬ Hits P i J)) :
    open Finset Matrix Function Block in
    ∀ {ι : Type} [Fintype ι] (B : Submodule (ZMod 2) (ι → ZMod 2)) (X : Set ι)
      (P : Chart B X) (I J : Set ι), ThreeConnected B → cutOrder B X = 2 →
        Unexposed B X → Classes P I J → Nat.card I ≤ 1 := by
  intro ι _ B D P I J conn two hidden h
  let X := Singleton.region P I J
  have low : cutOrder B X ≤ 1 := Singleton.order_le h (np B D P I J two hidden h)
  have left : Nat.card I ≤ Nat.card X :=
    Nat.card_le_card_of_injective (Set.inclusion (show I ⊆ X from Set.subset_union_left))
      (Set.inclusion_injective _)
  have right : 2 ≤ Nat.card ↥(Xᶜ : Set ι) := by
    rw [Nat.card_eq_fintype_card,← two,← cutOrder_compl B D]
    exact (cutOrder_le_card B Dᶜ).trans (Fintype.card_le_of_injective
      (Set.inclusion (Set.compl_subset_compl.mpr (Singleton.inside h))) (Set.inclusion_injective _))
  have := conn.2 X
  omega

end GroupOptimization.DeltaModularIP.Shared.Wing

/-! # A live pivot cannot activate an extra coordinate

On an unexposed wing whose two live classes are singletons, exchanging
a slot for a live coordinate gives the departing slot a nonzero reading.
The opposite class survives, leaving no room for a third live label.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Wing

open Binary
open scoped Classical

variable {ι : Type} [Fintype ι] {U : Submodule (ZMod 2) (ι → ZMod 2)} {D : Set ι}

theorem live_count (small : (
    open Finset Matrix Module Function Block in
    ∀ {ι : Type} [Fintype ι] (B : Submodule (ZMod 2) (ι → ZMod 2)) (X : Set ι)
      (P : Chart B X) (I J : Set ι), ThreeConnected B → cutOrder B X = 2 →
        Unexposed B X → Classes P I J → Nat.card I ≤ 1)) (hc : ThreeConnected U) (hd : cutOrder U D = 2)
    (hn : Unexposed U D) (P : Chart U D) :
    Nat.card ↥{i | i ∈ D ∧ P.Live i} ≤ 2 := by
  obtain ⟨I,J,h⟩ := hasClasses U D P hd (hn P)
  have first := small U D P I J hc hd hn h
  have second := small U D P J I hc hd hn h.rev
  have sub : {i | i ∈ D ∧ P.Live i} ⊆ I ∪ J := fun _ hi ↦ (h.live_iff hi.1).mp hi.2
  rw [Nat.card_coe_set_eq] at first second ⊢
  exact (Set.ncard_le_ncard sub).trans ((Set.ncard_union_le I J).trans (by omega))

theorem no_new (small : (
    open Finset Matrix Module Function Block in
    ∀ {ι : Type} [Fintype ι] (B : Submodule (ZMod 2) (ι → ZMod 2)) (X : Set ι)
      (P : Chart B X) (I J : Set ι), ThreeConnected B → cutOrder B X = 2 →
        Unexposed B X → Classes P I J → Nat.card I ≤ 1)) (hc : ThreeConnected U) (hd : cutOrder U D = 2)
    (hn : Unexposed U D) (P : Chart U D) {i e z : ι}
    (hi : i ∈ P.slots) (he : e ∈ D) (live : P.Live e) (hit : P.row i e = 1)
    (hz : z ∈ D) (out : z ∉ P.slots) (zero : ¬ P.Live z) : P.row i z = 0 := by
  by_contra nonzero
  obtain ⟨I,J,h⟩ := hasClasses U D P hd (hn P)
  obtain ⟨j,hj,x,hx,xe,xj⟩ : ∃ j ∈ D, ∃ x ∈ P.space, x e = 0 ∧ x j = 1 := by
    rcases (h.live_iff he).mp live with left | right
    · obtain ⟨j,hj⟩ := h.second
      obtain ⟨x,hx,a,b⟩ := h.attain 0 1
      exact ⟨j,h.right hj,x,hx,a _ left,b _ hj⟩
    obtain ⟨j,hj⟩ := h.first
    obtain ⟨x,hx,a,b⟩ := h.attain 1 0
    exact ⟨j,h.left hj,x,hx,b _ right,a _ hj⟩
  obtain ⟨y,hy,ne⟩ := live
  have pin {w : ι → ZMod 2} (hw : w ∈ P.space) (k : ι) (hk : k ∈ P.slots) : w k = 0 :=
    congrFun (LinearMap.mem_ker.mp hw.2) ⟨k,hk⟩
  have fresh : e ∉ P.slots := fun h ↦ ne (pin hy _ h)
  obtain ⟨Q,swap⟩ := exchange U D P i e hi he fresh hit
  have keep := swap.2.2.2.1 x hx
  rw [xe,zero_smul,add_zero] at keep
  have add := swap.2.2.2.1 y hy
  have yz : y z = 0 := by_contra fun h ↦ zero ⟨y,hy,h⟩
  have li : Q.Live i := ⟨_,add,by simpa [pin hy _ hi,P.entry i hi i hi] using ne⟩
  have lz : Q.Live z := ⟨_,add,by simpa [yz] using mul_ne_zero ne nonzero⟩
  have nj : x j ≠ 0 := by rw [xj]; exact one_ne_zero
  have lj : Q.Live j := ⟨x,keep,nj⟩
  have ij : i ≠ j := fun eq ↦ nj (eq ▸ pin hx _ hi)
  have iz : i ≠ z := fun eq ↦ out (eq ▸ hi)
  have jz : j ≠ z := fun eq ↦ zero ⟨x,hx,eq ▸ nj⟩
  have sub : ({i,j,z} : Set ι) ⊆ {k | k ∈ D ∧ Q.Live k} :=
    Set.insert_subset ⟨P.inside hi,li⟩ (Set.insert_subset ⟨hj,lj⟩
      (Set.singleton_subset_iff.mpr ⟨hz,lz⟩))
  have bound := live_count small hc hd hn Q
  rw [Nat.card_coe_set_eq] at bound
  have bad := (Set.ncard_le_ncard sub).trans bound
  simp [ij,iz,jz] at bad

end GroupOptimization.DeltaModularIP.Shared.Wing

/-! # From pivot exchange to singleton live classes -/

namespace GroupOptimization.DeltaModularIP.Shared.Wing

theorem noMixed :
    open Finset Matrix Module Binary Function Block in
    open scoped Classical in
    ∀ {ι : Type} [Fintype ι] (B : Submodule (ZMod 2) (ι → ZMod 2)) (X : Set ι)
      (P : Chart B X) (I J : Set ι), cutOrder B X = 2 → Unexposed B X →
        Classes P I J → ∀ i ∈ P.slots, Mixed P i I → ¬ Hits P i J := noMixed_of_exchange exchange

theorem noPath :
    open Finset Matrix Module Binary Function Block in
    open scoped Classical in
    ∀ {ι : Type} [Fintype ι] (B : Submodule (ZMod 2) (ι → ZMod 2)) (X : Set ι)
      (P : Chart B X) (I J : Set ι), cutOrder B X = 2 → Unexposed B X →
        Classes P I J → ∀ i ∈ P.slots, Source P I J i → ¬ Hits P i J := noPath_of_exchange exchange noMixed

theorem singleton :
    open Finset Matrix Module Binary Function Block in
    open scoped Classical in
    ∀ {ι : Type} [Fintype ι] (B : Submodule (ZMod 2) (ι → ZMod 2)) (X : Set ι)
      (P : Chart B X) (I J : Set ι), ThreeConnected B → cutOrder B X = 2 →
        Unexposed B X → Classes P I J → Nat.card I ≤ 1 := singleton_of_noPath noPath

end GroupOptimization.DeltaModularIP.Shared.Wing

/-! # Replacing a lost supplier in a merged wing -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Wing

open Finset Matrix Module Binary Function Block
open scoped Classical

variable {ι C : Type} {U V : Submodule (ZMod 2) (ι → ZMod 2)}
  {p : ι → C} {P : Set ι → Prop} {D I R X K : Set ι}

theorem exterior_word (he : project V Xᶜ = project U Xᶜ) {x : ι → ZMod 2} (hx : x ∈ V) :
    ∃ y ∈ U, ∀ i ∈ Xᶜ, y i = x i := by
  have hm : restrictCoords (ZMod 2) Xᶜ x ∈ project U Xᶜ :=
    he ▸ mem_project.mpr ⟨x,hx,rfl⟩
  obtain ⟨y,hy,ha⟩ := mem_project.mp hm
  exact ⟨y,hy,fun i hi ↦ congrFun ha ⟨i,hi⟩⟩

/-- An old internal representative stays internal because the exterior
projection does not change. -/
theorem sums_external (hd : D ⊆ Xᶜ) (he : project V Xᶜ = project U Xᶜ)
    (hs : Sums U D D) : Sums V D D := by
  rintro i hi j hj ⟨x,hx,hn⟩
  obtain ⟨y,hy,he'⟩ := exterior_word he hx
  obtain ⟨k,hk,h⟩ := hs i hi j hj ⟨y,hy,by rwa [he' i (hd hi),he' j (hd hj)]⟩
  refine ⟨k,hk,?_⟩
  intro z hz
  obtain ⟨t,ht,ht'⟩ := exterior_word he hz
  rw [← ht' k (hd hk),← ht' i (hd hi),← ht' j (hd hj)]
  exact h t ht

/-- A supplier lost inside X is now a form on X. A large wing
represents it afresh. In the triple case the old private word prevents
any loss in the first place. -/
theorem sums_replace (hd : D ⊆ Xᶜ) (he : project V Xᶜ = project U Xᶜ)
    (hkeep : ∀ x ∈ V, (∀ i ∈ X, x i = 0) → x ∈ U)
    (hnew : Shows V X X ∨ X.indicator (1 : ι → ZMod 2) ∈ U)
    (hs : Sums U D Set.univ) : Sums V D Set.univ := by
  rintro i hi j hj ⟨x,hx,hn⟩
  obtain ⟨y,hy,he'⟩ := exterior_word he hx
  obtain ⟨k,_,h⟩ := hs i hi j hj ⟨y,hy,by rwa [he' i (hd hi),he' j (hd hj)]⟩
  by_cases hk : k ∈ X
  · rcases hnew with showX | triple
    · let g : (ι → ZMod 2) →ₗ[ZMod 2] (ZMod 2) := (LinearMap.proj i : (ι → ZMod 2) →ₗ[ZMod 2] (ZMod 2)) + LinearMap.proj j
      have hg : Reads V X g := fun z hz hz' ↦
        (h z (hkeep z hz hz')).symm.trans (hz' k hk)
      have hn' : g x ≠ 0 := (by decide :
        ∀ a b : ZMod 2, a ≠ b → a + b ≠ 0) _ _ hn
      obtain ⟨l,_,hl⟩ := showX g hg ⟨x,hx,hn'⟩
      exact ⟨l,Set.mem_univ _,hl⟩
    have he'' := h _ triple
    rw [Set.indicator_of_mem hk,Set.indicator_of_notMem (hd hi),
      Set.indicator_of_notMem (hd hj),zero_add,Pi.one_apply] at he''
    exact (one_ne_zero he'').elim
  refine ⟨k,Set.mem_univ _,?_⟩
  intro z hz
  obtain ⟨t,ht,ht'⟩ := exterior_word he hz
  rw [← ht' k hk,← ht' i (hd hi),← ht' j (hd hj)]
  exact h t ht

theorem merge_member (hs : ∀ i ∈ X, i ∉ I) :
    center U (mergePins I X K) ≤ center U I := by
  intro x hx
  refine ⟨hx.1,LinearMap.mem_ker.mpr (funext fun i ↦ ?_)⟩
  exact congrFun (LinearMap.mem_ker.mp hx.2) ⟨i,Or.inr ⟨i.property,fun h ↦ hs _ h i.property⟩⟩

theorem merge_keeps (x : ι → ZMod 2) (hx : x ∈ center U (mergePins I X K))
    (hz : ∀ i ∈ X, x i = 0) : x ∈ center U I := by
  refine ⟨hx.1,LinearMap.mem_ker.mpr (funext fun i ↦ ?_)⟩
  by_cases h : i.val ∈ X
  · exact hz i h
  exact congrFun (LinearMap.mem_ker.mp hx.2) ⟨i,Or.inr ⟨i.property,h⟩⟩

end GroupOptimization.DeltaModularIP.Shared.Wing

end

/-! # Merging an admissible family of wings -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Wing

open Finset Matrix Module Binary Function Block
open scoped Classical

variable {ι C : Type} {U V : Submodule (ZMod 2) (ι → ZMod 2)}
  {p : ι → C} {P : Set ι → Prop} {D I R X K : Set ι}

variable [Fintype ι] [Fintype C]

omit [Fintype ι] in
/-- Pair sums among the original labels inside a set persist upon
further restricting the space. -/
theorem Sums.subspace {A : Set ι} (h : Sums U D A) (hle : V ≤ U) : Sums V D A := by
  rintro i hi j hj ⟨x,hx,hne⟩
  obtain ⟨k,hk,he⟩ := h i hi j hj ⟨x,hle hx,hne⟩
  exact ⟨k,hk,fun y hy ↦ he _ (hle hy)⟩

omit [Fintype ι] in
theorem Sums.anywhere (h : Sums U D D) : Sums U D Set.univ := by
  intro i hi j hj ne
  obtain ⟨k,_,he⟩ := h i hi j hj ne
  exact ⟨k,Set.mem_univ _,he⟩

theorem System.merge (sys : System U P p I) (h0 : P ∅) (hx : P X)
    (hs : Whole p X) (ha : Active U X) (hk : Private U X K)
    (showX : Sums (center U (mergePins I X K)) X Set.univ)
    (keep : Sums (center U (mergePins I X K)) X X ∨
        (Nat.card X = 3 ∧ X.indicator (1 : ι → ZMod 2) ∈ center U I))
    {i : ι} (hi : i ∈ X) :
    System U P (mergeTag p X i) (mergePins I X K) := by
  have newp := merge_pivots sys.pins hs hi hk
  have hb := merge_partition sys.parts hs hi ha.2.1.le hx h0
  have rank (c : C) :
      finrank (ZMod 2) (project (center U (mergePins I X K)) (fiber (mergeTag p X i) c))
        ≤ 2 := (newp.fiber_rank c).trans_le (hb c).1
  have rankX := rank (p i)
  rw [mergeTag_fiber hs hi] at rankX
  have hx' := pairTest _ X X le_rfl rankX
  refine ⟨hb,newp,?_⟩
  intro c
  dsimp only
  by_cases ne : c = p i
  · rw [ne,mergeTag_fiber hs hi]
    intro _
    refine ⟨ha,(pairTest _ _ _ (Set.subset_univ _) rankX).mpr showX,fun h ↦ ?_⟩
    exact hx'.mpr (keep.resolve_right fun h' ↦ by omega)
  rcases mergeTag_other hs ne with empty | ⟨same,out⟩
  · rw [empty]
    simp
  have hc := rank c
  rw [same] at hc ⊢
  intro hn
  obtain ⟨old,hfull,hlarge⟩ := sys.wings c hn
  have he := merge_project sys.pins hs hi hk
  have keep' : Shows (center U (mergePins I X K)) X X ∨
      X.indicator (1 : ι → ZMod 2) ∈ center U I :=
    keep.imp hx'.mpr And.right
  exact ⟨old,(pairTest _ _ _ (Set.subset_univ _) hc).mpr
    (sums_replace out he merge_keeps keep' hfull.sums),
    fun h ↦ (pairTest _ _ _ le_rfl hc).mpr (sums_external out he (hlarge h).sums)⟩

end GroupOptimization.DeltaModularIP.Shared.Wing

end

/-! # A fourth label supplies the missing direction of a triple -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Wing

open Finset Matrix Module Binary Function Block
open scoped Classical

variable {ι C : Type} {U V : Submodule (ZMod 2) (ι → ZMod 2)}
  {p : ι → C} {P : Set ι → Prop} {D I R X K : Set ι}

theorem third_sum {i j l k : ι} (shape : X = {i,j,l}) (hi : ∀ x ∈ U, x i = 0)
    (hk : ∀ x ∈ U, x k = x j + x l) : Sums U X Set.univ := by
  rintro m hm n hn ⟨x,_,ne⟩
  rw [shape] at hm hn
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hm hn
  rcases hm with hm | hm | hm <;> rcases hn with hn | hn | hn <;>
    rw [hm,hn] at ne ⊢
  · exact (ne rfl).elim
  · exact ⟨j,Set.mem_univ _,fun y hy ↦ by rw [hi y hy,zero_add]⟩
  · exact ⟨l,Set.mem_univ _,fun y hy ↦ by rw [hi y hy,zero_add]⟩
  · exact ⟨j,Set.mem_univ _,fun y hy ↦ by rw [hi y hy,add_zero]⟩
  · exact (ne rfl).elim
  · exact ⟨k,Set.mem_univ _,hk⟩
  · exact ⟨l,Set.mem_univ _,fun y hy ↦ by rw [hi y hy,add_zero]⟩
  · exact ⟨k,Set.mem_univ _,fun y hy ↦ (hk y hy).trans (add_comm _ _)⟩
  exact (ne rfl).elim

variable [Fintype ι]

theorem spare {A : Set R} (hn : Nat.card X = 3) (hm : 4 ≤ Nat.card A) :
    ∃ j ∈ A, j.val ∉ X := by
  by_contra! h
  let f : A → X := fun j ↦ ⟨j.val.val,h _ j.property⟩
  have hi : Injective f := fun _ _ he ↦ Subtype.ext (Subtype.ext (congrArg (Subtype.val : X → ι) he))
  have := Nat.card_le_card_of_injective f hi
  omega

theorem triple_base (h3 : ThreeConnected U) (ha : Active U X)
    (hn : Nat.card X = 3) (hg : PrivateGain U I X) :
    (∀ i ∈ X, i ∉ I) ∧ X.indicator (1 : ι → ZMod 2) ∈ center U I := by
  have hoff : ∀ i ∈ X, i ∉ I := by
    intro i hi hi'
    have hcard := (Triple.ranks ha hn).2
    have hpos : 0 < Nat.card ↥(X ∩ I) := by
      rw [Nat.card_coe_set_eq]
      exact (Set.ncard_pos (X ∩ I).toFinite).mpr ⟨i,hi,hi'⟩
    unfold PrivateGain at hg
    omega
  have hm : (1 : X → ZMod 2) ∈ sectionSpace U X := by
    rw [(triple_section h3 ha hn).2]
    exact Submodule.mem_span_singleton_self _
  obtain ⟨x,hx,hzero,hone⟩ := mem_sectionSpace.mp hm
  have he : X.indicator (1 : ι → ZMod 2) = x := by
    funext i
    by_cases hi : i ∈ X
    · rw [Set.indicator_of_mem hi]
      exact (congrFun hone ⟨i,hi⟩).symm
    rw [Set.indicator_of_notMem hi]
    exact (congrFun hzero ⟨i,hi⟩).symm
  rw [he]
  exact ⟨hoff,hx,LinearMap.mem_ker.mpr (funext fun i ↦
    congrFun hzero ⟨i,fun hi ↦ hoff i hi i.property⟩)⟩

theorem triple_supply {A : Set R} (h3 : ThreeConnected U) (ha : Active U X)
    (hn : Nat.card X = 3) (hg : PrivateGain U I X)
    (hr : Simplifies (center U I) R) (hm : 4 ≤ Nat.card A)
    (hl : ∀ k ∈ A, Reads (center U I) X (LinearMap.proj k.val)) :
    ∃ i ∈ X, Private U X {i} ∧ Sums (center U (mergePins I X {i})) X Set.univ ∧
      X.indicator (1 : ι → ZMod 2) ∈ center U I := by
  obtain ⟨hoff,h1⟩ := triple_base h3 ha hn hg
  obtain ⟨k,hk,ho⟩ := spare hn hm
  obtain ⟨i,j,l,shape,_,_,_,he⟩ :=
    pair_reading hn h1 k ho (hl k hk) (hr.live k k.property)
  have hi : i ∈ X := shape.symm ▸ Set.mem_insert _ _
  refine ⟨i,hi,triple_pin h3 ha hn i hi,third_sum shape (k := k.val) ?_
    (fun x hx ↦ he x (merge_member hoff hx)),h1⟩
  exact fun x hx ↦ congrFun (LinearMap.mem_ker.mp hx.2) ⟨i,Or.inl ⟨hi,rfl⟩⟩

end GroupOptimization.DeltaModularIP.Shared.Wing

end

/-! # Improving either small lifted shore -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Wing

open Finset Matrix Module Binary Function Block
open scoped Classical

variable {ι C : Type} {U V : Submodule (ZMod 2) (ι → ZMod 2)}
  {p : ι → C} {P : Set ι → Prop} {D I R X K : Set ι}

variable [Fintype ι] [Fintype C]

theorem System.enlarge {A : Set R} (ex : Exposure)
    (h3 : ThreeConnected U) (sys : System U P p I)
    (h0 : P ∅) (hx : P X) (hs : Whole p X) (ha : Active U X)
    (hg : PrivateGain U I X) (hr : Simplifies (center U I) R)
    (hm : 4 ≤ Nat.card A) (hl : ∀ k ∈ A, Reads (center U I) X (LinearMap.proj k.val)) :
    ∃ q : ι → C, ∃ J, System U P q J ∧ Nat.card I < Nat.card J := by
  rcases lt_or_ge (Nat.card X) 4 with hn | hn
  · have he : Nat.card X = 3 := by have := ha.1; omega
    obtain ⟨i,hi,hk,showX,h1⟩ := triple_supply h3 ha he hg hr hm hl
    exact ⟨_,_,sys.merge h0 hx hs ha hk showX (Or.inr ⟨he,h1⟩) hi,merge_gain hg hk⟩
  obtain ⟨J,hj,hk,hfull⟩ := ex U X h3 ha hn
  have hle : center U (mergePins I X J) ≤ center U J := fun _ hy ↦
    ⟨hy.1,LinearMap.mem_ker.mpr (funext fun j ↦ congrFun (LinearMap.mem_ker.mp hy.2)
      ⟨j,Or.inl ⟨hj j.property,j.property⟩⟩)⟩
  have hsum := hfull.sums.subspace hle
  have hne : 0 < X.ncard := by rw [← Nat.card_coe_set_eq]; omega
  obtain ⟨i,hi⟩ := (Set.ncard_pos X.toFinite).mp hne
  exact ⟨_,_,sys.merge h0 hx hs ha hk hsum.anywhere (Or.inl hsum) hi,merge_gain hg hk⟩

theorem System.improve {A : Set R} (ex : Exposure) (h3 : ThreeConnected U)
    (t : Flag.Tangle U 2 P) (sys : System U P p I)
    (hr : Simplifies (center U I) R)
    (hs : Whole p X) (hg : PrivateGain U I X) (hg' : PrivateGain U I Xᶜ)
    (hd : Determines (center U I) A X) (he : Determines (center U I) Aᶜ Xᶜ)
    (ht : cutOrder (project (center U I) R) A ≤ 2)
    (hl : 2 ^ cutOrder (project (center U I) R) A ≤ Nat.card A)
    (hm : 2 ^ cutOrder (project (center U I) R) A ≤ Nat.card ↥(Aᶜ : Set R)) :
    ∃ q : ι → C, ∃ J, System U P q J ∧ Nat.card I < Nat.card J := by
  obtain ⟨hx,hy,hord,reads⟩ := strict_lift h3 sys.pins hr hs hg hg' hd he ht
  rw [hord] at hl hm
  by_cases hs' : P X
  · exact sys.enlarge ex h3 t.empty hs' hs hx hg hr hl reads
  have hc : P Xᶜ := by_contra fun h ↦ hs' ((t.orient X hx.2.1.le).mpr h)
  have other := strict_lift h3 sys.pins hr hs.compl hg' (by rwa [compl_compl])
    he (by simpa only [compl_compl] using hd) (by rwa [cutOrder_compl])
  exact sys.enlarge ex h3 t.empty hc hs.compl hy hg' hr hm other.2.2.2

end GroupOptimization.DeltaModularIP.Shared.Wing

end

/-! # A maximal system has an internally four-connected simplification -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Wing

open Finset Matrix Module Binary Function Block
open scoped Classical

variable {ι : Type} [Fintype ι] {U : Submodule (ZMod 2) (ι → ZMod 2)}
  {P : Set ι → Prop}

theorem maximize (t : Flag.Tangle U 2 P) :
    ∃ p : ι → ι, ∃ I, System U P p I ∧
      ∀ q : ι → ι, ∀ J, System U P q J → Nat.card J ≤ Nat.card I := by
  obtain ⟨J,hj⟩ := pivots_exists U (id : ι → ι)
  have start : System U P (id : ι → ι) J := by
    refine ⟨?_,hj,?_⟩
    · intro i
      change cutOrder U {i} ≤ 2 ∧ P {i}
      exact ⟨(cutOrder_le_card U {i}).trans (by simp),t.single i⟩
    intro c
    change 2 ≤ Nat.card ↥({c} : Set ι) → _
    simp
  let s := univ.filter fun I : Set ι ↦ ∃ p : ι → ι, System U P p I
  have hn : s.Nonempty := ⟨J,mem_filter.mpr ⟨mem_univ _,id,start⟩⟩
  obtain ⟨I,hi,hmax⟩ := s.exists_max_image (fun I ↦ Nat.card I) hn
  obtain ⟨p,hp⟩ := (mem_filter.mp hi).2
  exact ⟨p,I,hp,fun q K hk ↦ hmax K (mem_filter.mpr ⟨mem_univ _,q,hk⟩)⟩

theorem twoStep :
    Exposure → OrderTwo := by
  intro ex ι _ U P h3 t
  obtain ⟨p,I,sys,hmax⟩ := maximize t
  refine ⟨p,I,sys,?_⟩
  intro R hr h4
  by_contra bad
  obtain ⟨A,ht,hl,hm⟩ := violating bad h4
  have left := hr.simple.rank_gap hl
  have right := hr.simple.rank_gap (X := Aᶜ) (by rw [cutOrder_compl]; exact hm)
  rw [cutOrder_compl] at right
  obtain ⟨X,hs,_,hx,hy,hd,he⟩ := lift_eq U p I R A sys.pins hr
    (majority U P p I R sys hr A) left right
  obtain ⟨q,J,hq,hg⟩ := sys.improve ex h3 t hr hs hx hy hd he ht hl hm
  exact hg.not_ge (hmax q J hq)

end GroupOptimization.DeltaModularIP.Shared.Wing

end

/-! # Small shores in a three-connected binary space

Projections onto one or two labels have full rank. In the dual this
forces at least three independent readings on any set of four or more
labels. Their number is the number of slots left after private clearing.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Wing

open Binary Block Module
open scoped Classical

variable {ι : Type} [Fintype ι] {U : Submodule (ZMod 2) (ι → ZMod 2)}

private theorem full_small (h : ThreeConnected U) (S : Set ι) (size : Nat.card S ≤ 2) :
    project U S = ⊤ := by
  have total := Set.ncard_add_ncard_compl S
  rw [← Nat.card_coe_set_eq,← Nat.card_coe_set_eq,Nat.card_eq_fintype_card (α := ι)] at total
  have := h.1
  have := h.2 S
  have := cutOrder_le_finrank_project U S
  have upper := (project U S).finrank_le
  rw [finrank_pi,← Nat.card_eq_fintype_card] at upper
  apply Submodule.eq_top_of_finrank_eq
  rw [finrank_pi,← Nat.card_eq_fintype_card]
  omega

theorem simple_connected (h : ThreeConnected U) : Block.Simple U := by
  refine ⟨fun i _ ↦ ?_,fun i _ j _ same ↦ ?_,fun i ↦ .inr ⟨i,Set.mem_univ _,fun _ _ ↦ rfl⟩⟩
  · have one : 1 ∈ project U {i} := by
      rw [full_small h _ (by rw [Nat.card_coe_set_eq,Set.ncard_singleton]; decide)]
      exact Submodule.mem_top
    obtain ⟨x,hx,eq⟩ := mem_project.mp one
    have hi : x i = 1 := congrFun eq ⟨i,rfl⟩
    exact ⟨x,hx,by rw [hi]; exact one_ne_zero⟩
  by_contra ne
  let S : Set ι := {i,j}
  have size : Nat.card S = 2 := by
    rw [Nat.card_coe_set_eq]
    exact Set.ncard_eq_two.mpr ⟨i,j,ne,rfl⟩
  have sep : (fun a : S ↦ if a.val = i then 1 else 0) ∈ project U S := by
    rw [full_small h S size.le]
    exact Submodule.mem_top
  obtain ⟨x,hx,eq⟩ := mem_project.mp sep
  have hi : x i = 1 := by simpa using congrFun eq ⟨i,Or.inl rfl⟩
  have hj : x j = 0 := by simpa [Ne.symm ne] using congrFun eq ⟨j,Or.inr rfl⟩
  exact one_ne_zero (hi.symm.trans ((same x hx).trans hj))

theorem residual_three {D : Set ι} (h : ThreeConnected U) (hn : 4 ≤ Nat.card D)
    (P : Chart U D) : 3 ≤ Nat.card ↥(D \ P.slots) := by
  have hd : ThreeConnected (dual U) := ⟨h.1,fun S ↦ by rw [cutOrder_dual]; exact h.2 S⟩
  have bound := simpleBound _ (simple_connected hd) D
  have rank : 3 ≤ finrank (ZMod 2) (project (dual U) D) := by
    by_contra! small
    have pow := Nat.pow_le_pow_right (n := 2) (by decide)
      (show finrank (ZMod 2) (project (dual U) D) ≤ 2 by omega)
    exact (hn.trans_lt bound).not_ge pow
  rw [← dual_sectionSpace] at rank
  have dim := finrank_add_finrank_dual (sectionSpace U D)
  rw [← Nat.card_eq_fintype_card] at dim
  have total := Set.ncard_inter_add_ncard_sdiff_eq_ncard D P.slots
  rw [← Nat.card_coe_set_eq,← Nat.card_coe_set_eq,← Nat.card_coe_set_eq,P.basis.card] at total
  omega

theorem no_detached {X : Set ι} (h : ThreeConnected U) (hn : X.Nonempty)
    (hc : Xᶜ.Nonempty) (hx : ∀ x ∈ U, X.indicator x ∈ U) : False := by
  have zero : cutOrder U X = 0 := by
    apply (cutOrder_eq_zero_iff U X).mpr
    apply le_antisymm (sectionSpace_le_project _ _)
    intro y hy
    obtain ⟨x,mem,rfl⟩ := mem_project.mp hy
    exact mem_sectionSpace.mpr ⟨_,hx x mem,
      funext fun i ↦ Set.indicator_of_notMem i.property x,
      funext fun i ↦ Set.indicator_of_mem i.property x⟩
  have low := h.2 X
  rw [zero,Nat.card_coe_set_eq,Nat.card_coe_set_eq] at low
  have := (Set.ncard_pos X.toFinite).mpr hn
  have := (Set.ncard_pos Xᶜ.toFinite).mpr hc
  omega

end GroupOptimization.DeltaModularIP.Shared.Wing

/-! # Separating the nonlive remainder

Keep the nonlive residual labels and the slots of private rows avoiding
all live labels. Every private row is supported entirely on one side,
and the cleared words vanish on the kept side.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Wing.Exposure

open Binary
open scoped Classical

variable {ι : Type} {U : Submodule (ZMod 2) (ι → ZMod 2)} {D : Set ι}

def remainder (P : Chart U D) : Set ι :=
  {z | z ∈ D ∧ ¬ P.Live z ∧ (z ∈ P.slots → ∀ e ∈ D, P.Live e → P.row z e = 0)}

private noncomputable def mask (X : Set ι) : (ι → ZMod 2) →ₗ[ZMod 2] (ι → ZMod 2) where
  toFun x := X.indicator x
  map_add' x y := by
    funext i
    by_cases hi : i ∈ X <;> simp [hi]
  map_smul' a x := by
    funext i
    by_cases hi : i ∈ X <;> simp [hi]

variable [Fintype ι] (hc : ThreeConnected U) (hd : cutOrder U D = 2)
    (hn : Unexposed U D) (P : Chart U D)

include hc hd hn

private theorem row_mask (i) (hi : i ∈ P.slots) : mask (remainder P) (P.row i) ∈ U := by
  by_cases miss : ∀ e ∈ D, P.Live e → P.row i e = 0
  · have sub : Function.support (P.row i) ⊆ remainder P := by
      intro z nz
      have hz := P.supp i hi nz
      refine ⟨hz,fun live ↦ nz (miss z hz live),?_⟩
      intro slot
      have eq : i = z := by_contra fun ne ↦ nz (by simp [P.entry i hi z slot,ne])
      exact eq ▸ miss
    have eq : mask (remainder P) (P.row i) = P.row i := by
      funext z
      by_cases hz : z ∈ remainder P
      · exact Set.indicator_of_mem hz _
      exact (Set.indicator_of_notMem hz _).trans (by_contra fun ne ↦ hz (sub (Ne.symm ne)))
    exact eq.symm ▸ P.mem i hi
  push Not at miss
  obtain ⟨e,he,live,ne⟩ := miss
  have one : P.row i e = 1 := (by decide : ∀ a : ZMod 2, a ≠ 0 → a = 1) _ ne
  have eq : mask (remainder P) (P.row i) = 0 := by
    funext z
    by_cases hz : z ∈ remainder P
    · refine (Set.indicator_of_mem hz _).trans ?_
      by_cases slot : z ∈ P.slots
      · have diff : i ≠ z := fun same ↦ ne (same.symm ▸ hz.2.2 slot e he live)
        exact (P.entry i hi z slot).trans (ite_eq_right diff)
      exact no_new singleton hc hd hn P hi he live one hz.1 slot hz.2.1
    exact Set.indicator_of_notMem hz _
  rw [eq]
  exact U.zero_mem

theorem detached (x : ι → ZMod 2) (hx : x ∈ U) : (remainder P).indicator x ∈ U := by
  obtain ⟨y,hy,eq⟩ := P.decompose x hx
  have zero : mask (remainder P) y = 0 := by
    funext z
    by_cases hz : z ∈ remainder P
    · exact (Set.indicator_of_mem hz _).trans (by_contra fun ne ↦ hz.2.1 ⟨y,hy,ne⟩)
    exact Set.indicator_of_notMem hz _
  change mask (remainder P) x ∈ U
  rw [eq,map_add,zero,zero_add,map_sum]
  refine U.sum_mem fun i hi ↦ ?_
  rw [map_smul]
  exact U.smul_mem _ (row_mask hc hd hn P i (Set.mem_toFinset.mp hi))

end GroupOptimization.DeltaModularIP.Shared.Wing.Exposure

/-! # Exposing the directions of a large order-two wing

An unexposed chart would have at most two live labels but at least
three nonslots. The resulting nonempty detached remainder contradicts
three-connectivity.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Wing

open Binary Exposure
open scoped Classical

theorem exposure : Exposure := by
  intro ι _ U D hc active size
  have hd := active.2.1
  by_contra none
  have hn : Unexposed U D := fun P shown ↦ none ⟨P.slots,P.inside,P.basis,shown⟩
  obtain ⟨P⟩ := chart_exists U D
  have kept : (remainder P).Nonempty := by
    by_contra empty
    have sub : D \ P.slots ⊆ {i | i ∈ D ∧ P.Live i} := by
      intro i hi
      exact ⟨hi.1,by_contra fun dead ↦ empty ⟨i,hi.1,dead,fun slot ↦ (hi.2 slot).elim⟩⟩
    have few := live_count singleton hc hd hn P
    have many := residual_three hc size P
    have le := Nat.card_le_card_of_injective (Set.inclusion sub) (Set.inclusion_injective _)
    omega
  have outside : (remainder P)ᶜ.Nonempty := by
    have large := cutOrder_le_card U Dᶜ
    rw [cutOrder_compl,hd,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq] at large
    obtain ⟨i,hi⟩ := (Set.ncard_pos Dᶜ.toFinite).mp (by omega)
    exact ⟨i,fun h ↦ hi h.1⟩
  exact no_detached hc kept outside (detached hc hd hn P)

end GroupOptimization.DeltaModularIP.Shared.Wing

/-! # The center of a partition into wings -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Wing

open Finset Matrix Module Binary Function Block
open scoped Classical

theorem orderTwo : OrderTwo := twoStep exposure

theorem centerTwo :
    ∀ {ι : Type} [Fintype ι] (B : Submodule (ZMod 2) (ι → ZMod 2)) (P : Set ι → Prop)
      (a : ℕ), ThreeConnected B → Flag.Tangle B 2 P → Flag.InternalTest B a →
      ∃ (p : ι → ι) (I : Set ι), System B P p I ∧ regularDistance (center B I) ≤ max 1 a := by
  intro ι _ U P a hc ht hm
  obtain ⟨p,I,sys,h⟩ := orderTwo U P hc ht
  obtain ⟨⟨R,hr⟩,hs⟩ := simplify_eq U I
  obtain ⟨he,hy⟩ := hs R hr
  refine ⟨p,I,sys,?_⟩
  rw [← he]
  by_cases ht : 4 ≤ Nat.card R
  · exact (internalTest_hasMinor hm hy (h R hr ht)).trans (le_max_right ..)
  rw [Nat.card_eq_fintype_card] at ht
  have := regularDistance_le_finrank (project (center U I) R)
  have := regularDistance_le_corank (project (center U I) R)
  omega

end GroupOptimization.DeltaModularIP.Shared.Wing

end

/-! # Rank and flags after pinning and deleting coordinates -/

namespace GroupOptimization.DeltaModularIP.Shared.Wing

open Module Binary Block Replication
open scoped Classical

variable {ι : Type} {U : Submodule (ZMod 2) (ι → ZMod 2)} {X Y : Set ι} {x : ι → ZMod 2}

private theorem mem_pinned :
    x ∈ center U Y ↔ x ∈ U ∧ ∀ i ∈ Y, x i = 0 := by
  rw [center,Submodule.mem_inf,LinearMap.mem_ker]
  exact and_congr_right fun _ ↦ ⟨fun h i hi ↦ congrFun h ⟨i,hi⟩,
    fun h ↦ funext fun i ↦ h i i.property⟩

theorem mem_chop :
    x ∈ chop U X Y ↔ ∃ y ∈ U, (∀ i ∈ Y, y i = 0) ∧ Xᶜ.indicator y = x := by
  rw [chop,keep,mem_cutSum,mem_project,Submodule.mem_bot]
  constructor
  · rintro ⟨⟨y,hy,he⟩,hz⟩
    obtain ⟨hu,hY⟩ := mem_pinned.mp hy
    refine ⟨y,hu,hY,?_⟩
    funext i
    by_cases hi : i ∈ Xᶜ
    · rw [Set.indicator_of_mem hi]
      exact congrFun he ⟨i,hi⟩
    rw [Set.indicator_of_notMem hi]
    exact (congrFun hz ⟨i,hi⟩).symm
  rintro ⟨y,hy,hY,rfl⟩
  refine ⟨⟨y,mem_pinned.mpr ⟨hy,hY⟩,?_⟩,?_⟩
  · exact funext fun i ↦ (Set.indicator_of_mem i.property y).symm
  exact funext fun i ↦ Set.indicator_of_notMem i.property y

/-- A masked reading on D loses exactly the words already pinned on Z
which also vanish on the surviving part of D. -/
theorem chopRank :
    open Finset Matrix Function in
    ∀ {ι : Type} [Fintype ι] (B : Submodule (ZMod 2) (ι → ZMod 2)) (Y Z D : Set ι),
      finrank (ZMod 2) (project (chop B Y Z) D) + finrank (ZMod 2) (project B Z) =
        finrank (ZMod 2) (project B ((D \ Y) ∪ Z)) := by
  intro ι _ B Y Z D
  let f : (ι → ZMod 2) →ₗ[ZMod 2] (D → ZMod 2) :=
    { toFun := fun y i ↦ Yᶜ.indicator y i
      map_add' := by
        intro x y
        funext i
        by_cases hi : i.val ∈ Y <;> simp [hi]
      map_smul' := by
        intro a x
        funext i
        by_cases hi : i.val ∈ Y <;> simp [hi] }
  have image : project (chop B Y Z) D = (center B Z).map f := by
    ext x
    rw [mem_project,Submodule.mem_map]
    constructor
    · rintro ⟨y,hy,rfl⟩
      obtain ⟨z,hz,hZ,rfl⟩ := mem_chop.mp hy
      exact ⟨z,mem_pinned.mpr ⟨hz,hZ⟩,rfl⟩
    rintro ⟨z,hz,rfl⟩
    obtain ⟨hb,hZ⟩ := mem_pinned.mp hz
    exact ⟨_,mem_chop.mpr ⟨z,hb,hZ,rfl⟩,rfl⟩
  have kernel : center B Z ⊓ LinearMap.ker f = center B ((D \ Y) ∪ Z) := by
    ext x
    rw [Submodule.mem_inf,mem_pinned,LinearMap.mem_ker,mem_pinned]
    constructor
    · rintro ⟨⟨hb,hZ⟩,hx⟩
      refine ⟨hb,?_⟩
      rintro i (⟨hd,hy⟩|hz)
      · exact (Set.indicator_of_mem (show i ∈ Yᶜ from hy) x).symm.trans
          (congrFun hx ⟨i,hd⟩)
      exact hZ i hz
    rintro ⟨hb,h⟩
    refine ⟨⟨hb,fun i hi ↦ h i (.inr hi)⟩,?_⟩
    funext i
    change Yᶜ.indicator x i.val = 0
    by_cases hi : i.val ∈ Yᶜ
    · rw [Set.indicator_of_mem hi,h i (.inl ⟨i.property,hi⟩)]
    exact Set.indicator_of_notMem hi _
  have h := finrank_map_add_finrank_inf_ker (center B Z) f
  rw [kernel,← image] at h
  have pin (S : Set ι) : finrank (ZMod 2) (project B S) +
      finrank (ZMod 2) (center B S) = finrank (ZMod 2) B :=
    finrank_map_add_finrank_inf_ker B (restrictCoords (ZMod 2) S)
  have := pin Z
  have := pin ((D \ Y) ∪ Z)
  omega

/-- A grade after chopping is obtained by adding zero labels to the
corresponding grade with the pinned set included in both endpoints. -/
private theorem regular_grade_chop {P Q : Set ι}
    (h : Regular (Flag.grade U ((P \ X) ∪ Y) ((Q \ X) ∪ Y))) :
    Regular (Flag.grade (chop U X Y) P Q) := by
  let A := (P \ X) ∪ Y
  let B := (Q \ X) ∪ Y
  let j : ↥(Q \ P) → ↥(B \ A) ⊕ Unit :=
    fun i ↦ if hi : i.val ∈ B \ A then .inl ⟨i,hi⟩ else .inr ()
  have decode (z : ι → ZMod 2) (hz : ∀ i ∈ A, z i = 0)
      (v : ↥(B \ A) ⊕ Unit → ZMod 2) (hv : ∀ i : ↥(B \ A), z i = v (.inl i))
      (h0 : v (.inr ()) = 0) (i : ↥(Q \ P)) :
      v (j i) = Xᶜ.indicator z i.val := by
    dsimp only [j]
    split_ifs with hi
    · have live : i.val ∈ Xᶜ :=
        hi.1.elim (fun h ↦ h.2) (fun h ↦ (hi.2 (.inr h)).elim)
      rw [Set.indicator_of_mem live]
      exact (hv ⟨i,hi⟩).symm
    rw [h0]
    by_cases live : i.val ∈ Xᶜ
    · have ha : i.val ∈ A := by
        by_contra ha
        exact hi ⟨.inl ⟨i.property.1,live⟩,ha⟩
      rw [Set.indicator_of_mem live,hz _ ha]
    exact (Set.indicator_of_notMem live _).symm
  have eq : Flag.grade (chop U X Y) P Q =
      copies (directSum (Flag.grade U A B) (⊥ : Submodule (ZMod 2) (Unit → ZMod 2))) j := by
    ext y
    constructor
    · intro hy
      obtain ⟨x,hx,hP,hQ⟩ := Flag.mem_grade.mp hy
      obtain ⟨z,hu,hY,rfl⟩ := mem_chop.mp hx
      have hz : ∀ i ∈ A, z i = 0 := by
        rintro i (⟨hp,live⟩|hy)
        · exact (Set.indicator_of_mem (show i ∈ Xᶜ from live) z).symm.trans (hP i hp)
        exact hY i hy
      let v := Sum.elim (restrictCoords (ZMod 2) (B \ A) z) (0 : Unit → ZMod 2)
      refine mem_copies.mpr ⟨v,mem_directSum.mpr ⟨Flag.mem_grade.mpr
        ⟨z,hu,hz,fun _ ↦ rfl⟩,by rw [Submodule.mem_bot]; rfl⟩,?_⟩
      exact funext fun i ↦ (decode z hz v (fun _ ↦ rfl) rfl i).trans (hQ i)
    intro hy
    obtain ⟨v,hv,rfl⟩ := mem_copies.mp hy
    obtain ⟨hw,h0⟩ := mem_directSum.mp hv
    obtain ⟨z,hu,hz,hv⟩ := Flag.mem_grade.mp hw
    refine Flag.mem_grade.mpr ⟨_,mem_chop.mpr ⟨z,hu,fun i hi ↦ hz i (.inr hi),rfl⟩,?_,?_⟩
    · intro i hi
      by_cases live : i ∈ Xᶜ
      · rw [Set.indicator_of_mem live,hz i (.inl ⟨hi,live⟩)]
      exact Set.indicator_of_notMem live _
    rw [Submodule.mem_bot] at h0
    exact fun i ↦ (decode z hz v hv (congrFun h0 ()) i).symm
  rw [eq]
  exact regular j (h.directSum regular_bot)

theorem chopFlags :
    open Finset Matrix Function in
    ∀ {ι : Type} [Fintype ι] (B : Submodule (ZMod 2) (ι → ZMod 2)) (Y Z : Set ι),
      Flag.nonregularity (chop B Y Z) ≤ Flag.nonregularity B := by
  intro ι _ B Y Z
  refine Flag.bound_of_chains _ ?_ _ (Flag.nonregularity_mem (chop B Y Z))
  intro G k mono bad
  refine Flag.chain_le B (fun i ↦ (G i \ Y) ∪ Z) k ?_ ?_
  · intro i j hij
    exact Set.union_subset_union (Set.sdiff_subset_sdiff_left (mono hij)) Set.Subset.rfl
  exact fun i hi h ↦ bad i hi (regular_grade_chop h)

end GroupOptimization.DeltaModularIP.Shared.Wing

/-! # Surviving shores after deleting and pinning

On a disjoint shore the projection can only shrink, and every supported
word survives without change.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Wing

open Binary Function

variable {ι : Type}

theorem supported_chop {B : Submodule (ZMod 2) (ι → ZMod 2)} {Y Z D : Set ι}
    (h : Disjoint D (Y ∪ Z)) {x : ι → ZMod 2} (hx : x ∈ B) (sub : support x ⊆ D) :
    x ∈ chop B Y Z := by
  have zero (i : ι) (hi : i ∈ Y ∪ Z) : x i = 0 :=
    by_contra fun ne ↦ Set.disjoint_left.mp h (sub ne) hi
  refine mem_chop.mpr ⟨x,hx,fun i hi ↦ zero i (.inr hi),?_⟩
  funext i
  by_cases hi : i ∈ Y
  · simp [hi,zero i (.inl hi)]
  exact Set.indicator_of_mem hi x

theorem between_chop (B : Submodule (ZMod 2) (ι → ZMod 2)) (Y Z D : Set ι)
    (h : Disjoint D (Y ∪ Z)) : Between B (chop B Y Z) D := by
  constructor
  · intro w hw
    obtain ⟨x,hx,rfl⟩ := mem_project.mp hw
    obtain ⟨y,hy,_,rfl⟩ := mem_chop.mp hx
    refine mem_project.mpr ⟨y,hy,?_⟩
    funext i
    have live : i.val ∈ Yᶜ := fun hi ↦ Set.disjoint_left.mp h i.property (.inl hi)
    exact (Set.indicator_of_mem live y).symm
  intro w hw
  obtain ⟨x,hx,pin,rfl⟩ := mem_sectionSpace.mp hw
  have sub : support x ⊆ D := fun i ne ↦ by_contra fun out ↦ ne (congrFun pin ⟨i,out⟩)
  exact mem_sectionSpace.mpr ⟨x,supported_chop h hx sub,pin,rfl⟩

end GroupOptimization.DeltaModularIP.Shared.Wing

/-! # Clearing the private coordinates of deleted blocks

A singleton fiber has no private slot in a three-connected space.
Consequently every original slot off the deleted and pinned shores
can be accounted for by the surviving groups and wings.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Wing.Retain

open Binary Block Module
open scoped Classical

variable {ι C : Type} {B : Submodule (ZMod 2) (ι → ZMod 2)}
    {p : ι → C} {I J Y Z R : Set ι}

theorem size_of_pin [Fintype ι] (hc : ThreeConnected B) (hp : Pivots B p I)
    {i : ι} (hi : i ∈ I) : 2 ≤ Nat.card (fiber p (p i)) := by
  let D := fiber p (p i)
  have pos : 0 < Nat.card ↥(D ∩ I) := by
    rw [Nat.card_coe_set_eq]
    exact (Set.ncard_pos (D ∩ I).toFinite).mpr ⟨i,rfl,hi⟩
  rw [(hp (p i)).card] at pos
  change 0 < finrank (ZMod 2) (sectionSpace B D) at pos
  have total := Set.ncard_add_ncard_compl D
  rw [← Nat.card_coe_set_eq,← Nat.card_coe_set_eq,Nat.card_eq_fintype_card (α := ι)] at total
  have upper := (project B D).finrank_le
  rw [finrank_pi,← Nat.card_eq_fintype_card] at upper
  have := cutOrder_add_finrank_sectionSpace B D
  have := hc.1
  have := hc.2 D
  change 2 ≤ Nat.card D
  omega

theorem cleared [Fintype C] (hp : Pivots B p I) (whole : Whole p Y)
    (yz : Disjoint Y Z) (yj : Disjoint Y J)
    (cover : ∀ i ∈ I, i ∉ Y → i ∉ Z → i ∉ J → i ∈ R) :
    center (chop B Y Z) (J ∪ (I ∩ R)) =
      keep (center (center B I) (Z ∪ J)) Yᶜ := by
  ext x
  rw [mem_center_iff,mem_keep_iff]
  constructor
  · rintro ⟨hx,pins⟩
    obtain ⟨y,hy,hz,rfl⟩ := mem_chop.mp hx
    obtain ⟨z,hzB,supp,eq⟩ := hp.clear_on whole y
    have out (i) (hi : i ∉ Y) : z i = 0 := by_contra fun ne ↦ hi (supp ne)
    have fixed (i) (hi : i ∉ Y) (hm : i ∈ J ∪ (I ∩ R)) : y i = 0 :=
      (Set.indicator_of_mem hi y).symm.trans (pins i hm)
    have both (i) (hi : i ∈ Z ∪ J) : (y - z) i = 0 := by
      rcases hi with hz' | hj
      · exact sub_eq_zero.mpr ((hz i hz').trans
          (out i (fun h ↦ Set.disjoint_left.mp yz h hz')).symm)
      have h : i ∉ Y := fun h ↦ Set.disjoint_left.mp yj h hj
      exact sub_eq_zero.mpr ((fixed i h (.inl hj)).trans (out i h).symm)
    refine ⟨y - z,mem_center_iff.mpr ⟨mem_center_iff.mpr ⟨B.sub_mem hy hzB,?_⟩,both⟩,?_⟩
    · intro i hi
      by_cases inside : i ∈ Y
      · exact sub_eq_zero.mpr (eq i ⟨inside,hi⟩).symm
      by_cases hit : i ∈ Z ∪ J
      · exact both i hit
      have mem := cover i hi inside (fun h ↦ hit (.inl h)) (fun h ↦ hit (.inr h))
      exact sub_eq_zero.mpr ((fixed i inside (.inr ⟨hi,mem⟩)).trans (out i inside).symm)
    funext i
    by_cases inside : i ∈ Y
    · simp [inside]
    simp [inside,out i inside]
  rintro ⟨y,hy,rfl⟩
  obtain ⟨hc,fixed⟩ := mem_center_iff.mp hy
  obtain ⟨hb,slots⟩ := mem_center_iff.mp hc
  refine ⟨mem_chop.mpr ⟨y,hb,fun i hi ↦ fixed i (.inl hi),rfl⟩,?_⟩
  intro i hi
  have zero : y i = 0 := hi.elim (fun h ↦ fixed i (.inr h)) (fun h ↦ slots i h.1)
  simp [Set.indicator,zero]

end GroupOptimization.DeltaModularIP.Shared.Wing.Retain

/-! # Copying the markers before suppressing the deleted labels

The coordinate map reads original labels in the deleted shore from
a dummy zero. Marker copies use the actual supplier coordinate even
when that supplier lies in the deleted shore. Locality on each retained
block justifies keeping that reading.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Wing.Retain

open Binary Replication Block
open scoped Classical

variable {ι C : Type} [Fintype ι] {V : Submodule (ZMod 2) (ι → ZMod 2)}
    {p : ι → C} {Y : Set ι} {T : Finset C} {g : ↥T → Ports ι}

theorem markers (locality : ∀ c : ↥T, Local (fiber p c.val) (g c))
    (apart : ∀ c : ↥T, Disjoint (fiber p c.val) Y)
    (r : ↥T × Fin 3 → ι) (reps : ∀ x ∈ V, ∀ c j, x (r (c,j)) = g c j x) :
    Expansion V (packet (keep V Yᶜ) g) := by
  let Z : Submodule (ZMod 2) (Unit → ZMod 2) := ⊥
  let pick : ι ⊕ ↥T × Fin 3 → Unit ⊕ ι :=
    Sum.elim (fun i ↦ if i ∈ Y then .inl () else .inr i) (fun cj ↦ .inr (r cj))
  have eq (x) (hx : x ∈ V) :
      read (ZMod 2) pick (Sum.elim (0 : Unit → ZMod 2) x) =
        packetMap g (Yᶜ.indicator x) := by
    funext i
    rcases i with i | ⟨c,j⟩
    · by_cases hi : i ∈ Y <;> simp [pick,packetMap,hi]
    exact (reps x hx c j).trans (locality c x _ (fun i hi ↦
      (Set.indicator_of_mem (show i ∈ Yᶜ from Set.disjoint_left.mp (apart c) hi) x).symm) j)
  suffices same : packet (keep V Yᶜ) g = copies (directSum Z V) pick by
    rw [same]
    exact (Expansion.refl.independent (show Regular Z from regular_bot)).read pick
  ext y
  constructor
  · rintro ⟨z,hz,rfl⟩
    obtain ⟨x,hx,rfl⟩ := mem_keep_iff.mp hz
    exact mem_copies.mpr ⟨Sum.elim (0 : Unit → ZMod 2) x,mem_directSum.mpr ⟨Z.zero_mem,hx⟩,eq x hx⟩
  intro hy
  obtain ⟨z,hz,rfl⟩ := mem_copies.mp hy
  obtain ⟨zero,hx⟩ := mem_directSum.mp hz
  have split : z = Sum.elim (0 : Unit → ZMod 2) (z ∘ Sum.inr) := by
    funext i
    cases i with
    | inl u => exact congrFun (show z ∘ Sum.inl = 0 from zero) u
    | inr => rfl
  exact ⟨_,mem_keep_iff.mpr ⟨_,hx,rfl⟩,
    (eq _ hx).symm.trans (congrArg (read (ZMod 2) pick) split.symm)⟩

end GroupOptimization.DeltaModularIP.Shared.Wing.Retain

/-! # The tangle and the cut function on the block labels -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Wing

open Finset Matrix Module Binary Function Block
open scoped Classical

variable {ι C : Type} (p : ι → C)

theorem region_empty : region p ∅ = ∅ := by ext; simp [region]

theorem region_single (c : C) : region p {c} = fiber p c := by
  ext; simp [region,fiber]

theorem region_union (S T : Finset C) :
    region p (S ∪ T) = region p S ∪ region p T := by ext; simp [region]

theorem region_inter (S T : Finset C) :
    region p (S ∩ T) = region p S ∩ region p T := by ext; simp [region]

theorem region_diff (S T : Finset C) :
    region p (S \ T) = region p S \ region p T := by ext; simp [region]

theorem region_compl [Fintype C] (S : Finset C) : region p Sᶜ = (region p S)ᶜ := by
  ext; simp [region]

theorem region_mono {S T : Finset C} (h : S ⊆ T) : region p S ⊆ region p T :=
  fun _ hi ↦ h hi

theorem region_whole (S : Finset C) : Whole p (region p S) := by
  intro i j he
  change p i ∈ S → p j ∈ S
  rw [he]
  exact id

theorem familyOfBlocks :
    ∀ {ι C : Type} [Fintype ι] [Fintype C] (B : Submodule (ZMod 2) (ι → ZMod 2))
      (P : Set ι → Prop) (p : ι → C) (L : ℕ),
      Flag.Tangle B L P → Partition B P 2 p →
      Family (order B p) (fun S ↦ P (region p S)) L := by
  intro ι C _ _ B P p L t part
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simp [order,region_empty]
  · intro S
    rw [order,region_compl,cutOrder_compl]
    rfl
  · intro S T
    simp only [order,region_union,region_inter]
    exact cutOrder_submodular _ _ _
  · intro S hs
    rw [region_compl]
    exact t.orient _ hs
  · rw [region_empty]
    exact t.empty
  · intro c
    rw [order,region_single]
    exact part c
  · intro S T hs hp h ht
    exact t.subset hs hp (region_mono p h) ht
  intro S T hs hp ht hq hu
  rw [order,region_union] at hu
  rw [region_union]
  exact t.union hs ht hp hq hu

end GroupOptimization.DeltaModularIP.Shared.Wing

end

/-! # Selecting the groups to pin

Each selected group is charged one dimension of the rank overlap of the
selected union with Y. This overlap is bounded by the order of Y. A failure
of absorption would raise the overlap by at least one, so it cannot occur
for a largest selection satisfying the charge bound.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Wing

open Finset Binary Block Module
open scoped Classical

namespace Pinning

variable {ι C : Type} [Fintype ι] (B : Submodule (ZMod 2) (ι → ZMod 2)) (p : ι → C)

def rankAt (D : Set ι) := finrank (ZMod 2) (project B D)

theorem submod (S T : Finset C) :
    rankOn B p (S ∪ T) + rankOn B p (S ∩ T) ≤ rankOn B p S + rankOn B p T := by
  change rankAt B (region p (S ∪ T)) + rankAt B (region p (S ∩ T)) ≤ _
  rw [region_union, region_inter]
  exact finrank_project_submodular B _ _

theorem mono {S T : Finset C} (h : S ⊆ T) : rankOn B p S ≤ rankOn B p T := by
  let f := fun A : Finset C ↦ restrictCoords (ZMod 2) (region p A)
  have ker : LinearMap.ker (f T) ≤ LinearMap.ker (f S) := by
    intro x hx
    exact LinearMap.mem_ker.mpr (funext fun i ↦
      congrFun (LinearMap.mem_ker.mp hx) ⟨i,region_mono p h i.property⟩)
  have := Submodule.finrank_mono (inf_le_inf_left B ker)
  have := finrank_map_add_finrank_inf_ker B (f S)
  have := finrank_map_add_finrank_inf_ker B (f T)
  change finrank (ZMod 2) (B.map (f S)) ≤ finrank (ZMod 2) (B.map (f T))
  omega

theorem bound [Fintype C] {Y Z : Finset C} (dis : Disjoint Y Z) :
    rankOn B p Y + rankOn B p Z ≤ order B p Y + rankOn B p (Y ∪ Z) := by
  have sub := submod B p (Y ∪ Z) Yᶜ
  have join : Y ∪ Z ∪ Yᶜ = univ := by ext; simp; tauto
  have meet : (Y ∪ Z) ∩ Yᶜ = Z := by
    ext i
    have : i ∈ Y → i ∈ Z → False := fun a b ↦ disjoint_left.mp dis a b
    simp; tauto
  rw [join,meet] at sub
  have total : rankOn B p univ = finrank (ZMod 2) B := by
    have a := finrank_sectionSpace_add_finrank_project B ∅
    have zero : sectionSpace B ∅ = ⊥ := by
      ext x
      have eq : x = 0 := funext fun i ↦ i.property.elim
      simp [eq]
    rw [zero,finrank_bot,zero_add] at a
    change rankAt B (region p univ) = _
    rw [show region p univ = (∅ : Set ι)ᶜ by ext; simp [region]]
    exact a
  have cut : order B p Y + finrank (ZMod 2) B = rankOn B p Y + rankOn B p Yᶜ := by
    change _ = _ + rankAt B (region p Yᶜ)
    rw [region_compl]
    exact cutOrder_add_finrank B _
  omega

theorem gain (Y Z A : Finset C)
    (fail : rankOn B p (A ∪ Y) + rankOn B p Z < rankOn B p (A ∪ Z) + rankOn B p Y) :
    rankOn B p (Y ∪ (A ∪ Z)) + rankOn B p Z < rankOn B p (Y ∪ Z) + rankOn B p (A ∪ Z) := by
  have sm := submod B p (A ∪ Y) (Y ∪ Z)
  have lower := mono B p (show Y ⊆ (A ∪ Y) ∩ (Y ∪ Z) from
    subset_inter subset_union_right subset_union_left)
  rw [show A ∪ Y ∪ (Y ∪ Z) = Y ∪ (A ∪ Z) by ext; simp; tauto] at sm
  omega

end Pinning

theorem pinGroups :
    open Matrix Function in
    ∀ {ι C : Type} [Fintype ι] [Fintype C] (B : Submodule (ZMod 2) (ι → ZMod 2))
      (p : ι → C) (Y : Finset C) (F : Finset (Finset C)),
      (∀ A ∈ F, Disjoint Y A) →
      ∃ N : Finset (Finset C), N ⊆ F ∧ N.card ≤ order B p Y ∧
        Absorbs (rankOn B p) Y (packed N) (F \ N) := by
  intro ι C _ _ B p Y F sep
  let r := rankOn B p
  let good (N : Finset (Finset C)) := N.card + r (Y ∪ packed N) ≤ r Y + r (packed N)
  let candidates := F.powerset.filter good
  have empty : ∅ ∈ candidates :=
    mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simp [good,packed]⟩
  obtain ⟨N,hn,best⟩ := candidates.exists_max_image card ⟨_,empty⟩
  obtain ⟨ns,le⟩ := mem_filter.mp hn
  have sub := mem_powerset.mp ns
  have dis : Disjoint Y (packed N) := by
    refine disjoint_left.mpr fun c cy cn ↦ ?_
    obtain ⟨A,ha,ca⟩ := mem_biUnion.mp cn
    exact disjoint_left.mp (sep A (sub ha)) cy ca
  unfold good r at le
  refine ⟨N,sub,?_,?_⟩
  · have := Pinning.bound B p dis
    omega
  intro A ha
  obtain ⟨af,an⟩ := mem_sdiff.mp ha
  by_contra! fail
  have step := Pinning.gain B p Y (packed N) A fail
  have more : insert A N ∈ candidates := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset af sub),?_⟩
    have eq : packed (insert A N) = A ∪ packed N := by simp [packed]
    unfold good r
    rw [eq,card_insert_of_notMem an]
    omega
  have := best _ more
  rw [card_insert_of_notMem an] at this
  omega

end GroupOptimization.DeltaModularIP.Shared.Wing

end

/-! # Comparing the order of a group before and after pruning -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Wing

open Finset Matrix Module Binary Function Block
open scoped Classical

variable {ι C : Type} [Fintype ι]

private theorem project_all (B : Submodule (ZMod 2) (ι → ZMod 2)) :
    finrank (ZMod 2) (project B Set.univ) = finrank (ZMod 2) B := by
  have h : finrank (ZMod 2) (project B ∅) = 0 :=
    Nat.eq_zero_of_le_zero (by simpa using (project B ∅).finrank_le)
  have eq := cutOrder_add_finrank B ∅
  rw [Set.compl_empty] at eq
  simpa [h] using eq.symm

omit [Fintype ι] in
private theorem regions (p : ι → C) {Y Z : Finset C} (h : Disjoint Y Z) :
    Disjoint (region p Y) (region p Z) :=
  Set.disjoint_left.mpr fun _ hy hz ↦ Finset.disjoint_left.mp h hy hz

theorem orderDrop :
    ∀ {ι C : Type} [Fintype ι] [Fintype C] (B : Submodule (ZMod 2) (ι → ZMod 2))
      (p : ι → C) (Y Z A : Finset C),
      Disjoint Y Z → Disjoint A (Y ∪ Z) →
      rankOn B p (A ∪ Z) + rankOn B p Y ≤ rankOn B p (A ∪ Y) + rankOn B p Z →
      order B p (Y ∪ A) ≤ order B p Y + 1 →
        cutOrder (chop B (region p Y) (region p Z)) (region p A) ≤ 1 := by
  intro ι C _ _ B p Y Z A hy hd abs tight
  have yz := regions p hy
  have da := regions p hd
  rw [region_union] at da
  have h₁ := chopRank B (region p Y) (region p Z) (region p A)
  have h₂ := chopRank B (region p Y) (region p Z) (region p A)ᶜ
  have h₃ := chopRank B (region p Y) (region p Z) Set.univ
  have h₄ := cutOrder_add_finrank (chop B (region p Y) (region p Z)) (region p A)
  have h₅ := cutOrder_add_finrank B (region p Y)
  have h₆ := cutOrder_add_finrank B (region p Y ∪ region p A)
  simp only [order, region_union] at tight
  have eq {S T : Set ι} (h : S = T) :
      finrank (ZMod 2) (project B S) = finrank (ZMod 2) (project B T) :=
    congrArg (fun X ↦ finrank (ZMod 2) (project B X)) h
  have e₁ := eq (region_union p A Z)
  have e₂ := eq ((region_union p A Y).trans (Set.union_comm _ _))
  have e₃ := eq (show (region p A \ region p Y) ∪ region p Z =
      region p A ∪ region p Z by
    ext i
    have g : i ∈ region p A → i ∉ region p Y ∪ region p Z := fun h ↦ Set.disjoint_left.mp da h
    simp only [Set.mem_sdiff, Set.mem_union] at g ⊢
    tauto)
  have e₄ := eq (show ((region p A)ᶜ \ region p Y) ∪ region p Z =
      (region p Y ∪ region p A)ᶜ by
    ext i
    have h : i ∈ region p Y → i ∉ region p Z := fun h ↦ Set.disjoint_left.mp yz h
    have g : i ∈ region p A → i ∉ region p Y ∪ region p Z := fun h ↦ Set.disjoint_left.mp da h
    simp only [Set.mem_sdiff, Set.mem_union, Set.mem_compl_iff] at g ⊢
    tauto)
  have e₅ := eq (show (Set.univ \ region p Y) ∪ region p Z = (region p Y)ᶜ by
    ext i
    have h : i ∈ region p Y → i ∉ region p Z := fun h ↦ Set.disjoint_left.mp yz h
    simp only [Set.mem_sdiff, Set.mem_union, Set.mem_compl_iff, Set.mem_univ]
    tauto)
  have e₆ := project_all (chop B (region p Y) (region p Z))
  unfold rankOn at abs
  omega

end GroupOptimization.DeltaModularIP.Shared.Wing

end

/-! # Bounding the order of all pinned groups together -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Wing

open Finset Matrix Module Binary Function Block
open scoped Classical

variable {ι C : Type} [Fintype ι] {B : Submodule (ZMod 2) (ι → ZMod 2)}
  {P : Set ι → Prop} {p : ι → C} {M Y : Finset C} {F : Finset (Finset C)} {n : ℕ}

theorem budget_le {s n : ℕ} (hs : s < 2 * n) :
    s + (s + 1) * (2 * s + 1) ≤ smallBudget n := by
  have h : s + (s + 1) * (2 * s + 1) ≤ 2 * (s + 1) ^ 2 := by nlinarith
  exact h.trans (by unfold smallBudget; gcongr <;> omega)

theorem packed_iff {A : Finset (Finset C)} {c : C} :
    c ∈ packed A ↔ ∃ S ∈ A, c ∈ S := Finset.mem_biUnion

theorem order_union (B : Submodule (ZMod 2) (ι → ZMod 2)) (p : ι → C) (S T : Finset C) :
    order B p (S ∪ T) ≤ order B p S + order B p T := by
  rw [order, region_union]
  exact cutOrder_union_le _ _ _

variable (t : Flag.Tangle B (smallBudget n) P) (hy : order B p Y < 2 * n)
    (g : Groups (order B p) (fun S ↦ P (region p S)) M Y F)

include t hy g

theorem small_group {A : Finset C} (ha : A ∈ F) :
    order B p A ≤ 2 * order B p Y + 1 ∧ P (region p A) := by
  obtain ⟨hP,he⟩ := g.tight A ha
  have hl := budget_le hy
  rw [add_mul,one_mul] at hl
  have ord : order B p A ≤ 2 * order B p Y + 1 := by
    have e : (Y ∪ A) \ Y = A := by
      ext i
      have h : i ∈ Y → i ∉ A := fun hi ↦ Finset.disjoint_left.mp (g.separate _ ha) hi
      simp only [Finset.mem_sdiff,Finset.mem_union]
      tauto
    have r := cutOrder_diff_le B (region p (Y ∪ A)) (region p Y)
    rw [← region_diff, e] at r
    unfold order at he ⊢
    omega
  exact ⟨ord,t.subset (show order B p (Y ∪ A) ≤ smallBudget n by omega) hP
    (region_mono p Finset.subset_union_right) (ord.trans (by omega))⟩

theorem small_packed (N : Finset (Finset C)) (sub : N ⊆ F) (card : N.card ≤ order B p Y) :
    order B p (packed N) ≤ N.card * (2 * order B p Y + 1) ∧ P (region p (packed N)) := by
  induction N using Finset.induction_on with
  | empty =>
    simp [packed,order,region_empty,t.empty]
  | @insert A N ha ih =>
    obtain ⟨s,u⟩ := Finset.insert_subset_iff.mp sub
    rw [Finset.card_insert_of_notMem ha] at card
    obtain ⟨oA,pA⟩ := small_group t hy g s
    obtain ⟨oN,pN⟩ := ih u (by omega)
    have e : packed (insert A N) = A ∪ packed N := by simp [packed]
    rw [e,Finset.card_insert_of_notMem ha]
    have ord : order B p (A ∪ packed N) ≤ (N.card + 1) * (2 * order B p Y + 1) := by
      rw [add_mul,one_mul]
      exact (order_union B p _ _).trans (by omega)
    have hl := budget_le hy
    have h₁ := Nat.mul_le_mul_right (2 * order B p Y + 1)
      (show N.card + 1 ≤ order B p Y + 1 by omega)
    rw [add_mul,one_mul] at h₁
    rw [add_mul,one_mul] at ord
    refine ⟨by rw [add_mul,one_mul]; exact ord,?_⟩
    rw [region_union]
    exact t.union (oA.trans (by omega))
      (oN.trans (by omega)) pA pN (by rw [← region_union]; exact ord.trans (by omega))

end GroupOptimization.DeltaModularIP.Shared.Wing

end

/-! # Extending private slots over groups of surviving wings

First prescribe the old entries by a supported word of the original space.
Then prescribe the residual values on a private basis for the space with
the old entries pinned. Disjointness lets the local choices be united.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Wing

open Finset Binary Block Function
open scoped Classical

namespace SlotExtension

variable {ι : Type} [Fintype ι] {W : Submodule (ZMod 2) (ι → ZMod 2)} {D I : Set ι}

theorem extend (sub : I ⊆ D)
    (free : ∀ x : ι → ZMod 2, ∃ z ∈ W, support z ⊆ D ∧ ∀ i ∈ I, z i = x i) :
    ∃ J, J ⊆ D ∧ I ⊆ J ∧ Private W D J := by
  obtain ⟨K,inside,basis⟩ := choose_eq (center W I) D
  refine ⟨I ∪ K,Set.union_subset sub inside,Set.subset_union_left,fun x ↦ ?_⟩
  obtain ⟨z,hz,sz,eq⟩ := free x
  obtain ⟨v,⟨hv,sv,val⟩,unique⟩ := basis (x - z)
  refine ⟨v + z,⟨W.add_mem hv.1 hz,?_,?_⟩,?_⟩
  · intro i ne
    by_contra out
    have vi : v i = 0 := by_contra fun h ↦ out (sv h)
    have zi : z i = 0 := by_contra fun h ↦ out (sz h)
    exact ne (by simp [vi,zi])
  · rintro i ⟨hi,old | fresh⟩
    · have zero : v i = 0 := congrFun (LinearMap.mem_ker.mp hv.2) ⟨i,old⟩
      simp [zero,eq i old]
    simp [val i ⟨hi,fresh⟩]
  rintro w ⟨hw,sw,read⟩
  apply sub_eq_iff_eq_add.mp
  refine unique _ ⟨⟨W.sub_mem hw hz,LinearMap.mem_ker.mpr ?_⟩,?_,?_⟩
  · funext i
    exact sub_eq_zero.mpr ((read _ ⟨sub i.property,.inl i.property⟩).trans
      (eq _ i.property).symm)
  · intro i ne
    by_contra out
    have wi : w i = 0 := by_contra fun h ↦ out (sw h)
    have zi : z i = 0 := by_contra fun h ↦ out (sz h)
    exact ne (by simp [wi,zi])
  rintro i ⟨hi,hk⟩
  simp [read i ⟨hi,.inr hk⟩]

end SlotExtension

theorem extendGroups :
    open Matrix Module in
    ∀ {ι C : Type} [Fintype ι] [Fintype C] (B : Submodule (ZMod 2) (ι → ZMod 2))
      (p : ι → C) (I : Set ι) (Y Z : Finset C) (F : Finset (Finset C)),
      Pivots B p I → Pruned B p Y Z F →
        ∃ J, Slots (chop B (region p Y) (region p Z)) p I J F := by
  intro ι C _ _ B p I Y Z F hp pruned
  let W := chop B (region p Y) (region p Z)
  have localSlots (A : ↥F) :
      ∃ K, K ⊆ region p A.val ∧ region p A.val ∩ I ⊆ K ∧ Private W (region p A.val) K := by
    have dis : Disjoint (region p A.val) (region p Y ∪ region p Z) := by
      rw [← region_union]
      exact Set.disjoint_left.mpr fun _ a b ↦ disjoint_left.mp (pruned.separate _ A.property) a b
    apply SlotExtension.extend Set.inter_subset_left
    intro x
    obtain ⟨z,hz,sz,eq⟩ := hp.clear_on (region_whole p A.val) x
    exact ⟨z,supported_chop dis hz sz,sz,eq⟩
  choose K inside old basis using localSlots
  let J := ⋃ A : ↥F, K A
  refine ⟨J,?_,?_,?_⟩
  · intro i hi
    obtain ⟨A,ha⟩ := Set.mem_iUnion.mp hi
    exact mem_biUnion.mpr ⟨A.val,A.property,inside A ha⟩
  · rintro i ⟨hi,hf⟩
    obtain ⟨A,ha,ia⟩ := mem_biUnion.mp hf
    exact Set.mem_iUnion.mpr ⟨⟨A,ha⟩,old _ ⟨ia,hi⟩⟩
  intro A ha x
  have agree : region p A ∩ J = region p A ∩ K ⟨A,ha⟩ := by
    ext i
    constructor
    · rintro ⟨ia,ij⟩
      obtain ⟨T,it⟩ := Set.mem_iUnion.mp ij
      have eq : T = ⟨A,ha⟩ := Subtype.ext (by_contra fun ne ↦
        disjoint_left.mp (pruned.disjoint _ T.property _ ha ne) (inside T it) ia)
      exact ⟨ia,eq ▸ it⟩
    exact fun h ↦ ⟨h.1,Set.mem_iUnion.mpr ⟨_,h.2⟩⟩
  rw [agree]
  exact basis ⟨A,ha⟩ x

end GroupOptimization.DeltaModularIP.Shared.Wing

/-! # Restoring the wings outside the surviving groups

All retained nonsingletons outside the groups are good. Start at the
original center with the additional pins imposed, copy its markers and
restore the corresponding wings by triangle gluing. This keeps the same
initial distance bound.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Wing

open Binary Block Finset
open scoped Classical

theorem wingRestore :
    open Matrix Module Function in
    ∀ {ι C : Type} [Fintype ι] [Fintype C] (B : Submodule (ZMod 2) (ι → ZMod 2))
      (P : Set ι → Prop) (p : ι → C) (I J : Set ι) (Y Z : Finset C) (F : Finset (Finset C)),
      ThreeConnected B → System B P p I → Pruned B p Y Z F →
      let W := chop B (region p Y) (region p Z)
      Slots W p I J F →
        ∃ (κ : Type) (_ : Fintype κ) (A : Submodule (ZMod 2) (κ → ZMod 2)),
          Expansion A (center W J) ∧ regularDistance A ≤ regularDistance (center B I) := by
  intro ι C _ _ B P p I J Y Z F hc sys prune W slots
  let T := univ.filter fun c ↦ c ∉ Y ∪ Z ∧ c ∉ packed F ∧ 2 ≤ Nat.card (fiber p c)
  have spec (c : ↥T) : c.val ∉ Y ∪ Z ∧ c.val ∉ packed F ∧ 2 ≤ Nat.card (fiber p c.val) :=
    (mem_filter.mp c.property).2
  have large (c : ↥T) := (spec c).2.2
  have aug (c : ↥T) : Augments B (fiber p c.val) :=
    by_contra fun bad ↦ prune.good _ (spec c).1 (spec c).2.1
      ⟨(sys.wings _ (large c)).1.2.1,bad⟩
  choose g good using fun c : ↥T ↦ localize B _ (aug c)
  obtain ⟨r,reps⟩ := copyPorts B p P T I g sys large good
  have apart (c : ↥T) : Disjoint (fiber p c.val) (region p Y ∪ region p Z) := by
    rw [← region_union]
    exact Set.disjoint_left.mpr fun i hi mem ↦
      (spec c).1 ((show p i = c.val from hi) ▸ (show p i ∈ Y ∪ Z from mem))
  have jt : Disjoint J (region p T) :=
    Set.disjoint_left.mpr fun i hj ht ↦ (spec ⟨p i,ht⟩).2.1 (slots.1 hj)
  have yz : Disjoint (region p Y) (region p Z) :=
    Set.disjoint_left.mpr fun _ hy hz ↦ Finset.disjoint_left.mp prune.apart hy hz
  have yj : Disjoint (region p Y) J := by
    refine Set.disjoint_left.mpr fun i hy hj ↦ ?_
    obtain ⟨A,hA,mem⟩ := mem_biUnion.mp (show p i ∈ F.biUnion id from slots.1 hj)
    exact Finset.disjoint_left.mp (prune.separate A hA) mem (mem_union.mpr (Or.inl hy))
  have cover (i) (hi : i ∈ I) (ny : i ∉ region p Y) (nz : i ∉ region p Z)
      (nj : i ∉ J) : i ∈ region p T := by
    exact mem_filter.mpr ⟨mem_univ _,fun h ↦ (mem_union.mp h).elim ny nz,
      fun h ↦ nj (slots.2.1 ⟨hi,h⟩),Retain.size_of_pin hc sys.pins hi⟩
  let V := center (center B I) (region p Z ∪ J)
  refine ⟨ι,inferInstance,V,?_,center_distance _ _⟩
  have restore := openPorts B W p T I J g sys.pins jt good fun c ↦ between_chop B _ _ _ (apart c)
  have eq : center W (J ∪ (I ∩ region p T)) = keep V (region p Y)ᶜ :=
    Retain.cleared sys.pins (region_whole p Y) yz yj cover
  rw [eq] at restore
  exact (Retain.markers (V := V) (p := p) (g := g) (fun c ↦ (good c).2.1)
    (fun c ↦ (apart c).mono_right Set.subset_union_left) r
    (fun x hx ↦ reps x hx.1)).trans restore

end GroupOptimization.DeltaModularIP.Shared.Wing

/-! # The distance cost of deletion and pinning

First split the projections along Y, then split the remaining sections
along Z. Regularity removes one summand at each step. The surviving
shore of the second split is the chopped space up to zero padding.
This is the cost estimate.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Wing

open Binary Block
open scoped Classical

theorem chopSmall :
    open Finset Matrix Module Function in
    ∀ {ι : Type} [Fintype ι] (B : Submodule (ZMod 2) (ι → ZMod 2)) (Y Z D : Set ι),
      Disjoint Y Z → Disjoint D (Y ∪ Z) →
      Regular (project B (D ∪ Z)) → Regular (sectionSpace B (D ∪ Y)) →
      Flag.Small (chop B Y Z) D := by
  intro ι _ U Y Z D yz dis proj sect
  have dy : Disjoint D Y := dis.mono_right Set.subset_union_left
  have dz : Disjoint D Z := dis.mono_right Set.subset_union_right
  have sub : Z ⊆ Yᶜ := fun _ hz hy ↦ Set.disjoint_left.mp yz hy hz
  constructor
  · have reg : Regular (keep U (D ∪ Z)) := proj.cutSum regular_bot
    have pin : Regular (center (keep U (D ∪ Z)) Z) :=
      regularDistance_eq_zero_iff.mp
        (Nat.eq_zero_of_le_zero ((center_distance _ _).trans_eq reg.zero))
    rw [← Cost.commute U (show Z ⊆ D ∪ Z from Set.subset_union_right)] at pin
    have right := pin.project D
    rw [Cost.keep_project _ (show D ⊆ D ∪ Z from Set.subset_union_left)] at right
    rw [chop,Cost.keep_project _ (show D ⊆ Yᶜ from fun _ hd ↦ Set.disjoint_left.mp dy hd)]
    exact right
  rw [chop,Cost.commute U sub,Cost.section_center _ dz]
  exact Cost.section_regular U dy sect

theorem chopCost :
    open Finset Matrix Module Function in
    ∀ {ι : Type} [Fintype ι] (B : Submodule (ZMod 2) (ι → ZMod 2)) (Y Z : Set ι),
      Disjoint Y Z → Regular (project B Y) → Regular (sectionSpace B (Y ∪ Z)) →
      regularDistance B ≤ regularDistance (chop B Y Z) + cutOrder B Y + cutOrder B Z := by
  intro ι _ U Y Z dis proj sect
  let V := keep U Yᶜ
  have sub : Z ⊆ Yᶜ := fun _ hz hy ↦ Set.disjoint_left.mp dis hy hz
  have first := (Flag.split U Y).1
  rw [proj.zero,zero_add] at first
  have left : regularDistance (project U Yᶜ) ≤ regularDistance V := by
    have h := regularDistance_project_le V Yᶜ
    rw [Cost.keep_project U (show Yᶜ ⊆ Yᶜ from le_rfl)] at h
    exact h
  have reg : Regular (sectionSpace V Z) :=
    Cost.section_regular U dis.symm (by rw [Set.union_comm]; exact sect)
  have second := (Flag.split V Z).2
  rw [reg.zero,zero_add] at second
  have right : regularDistance (sectionSpace V Zᶜ) ≤ regularDistance (chop U Y Z) := by
    rw [chop,Cost.commute U sub]
    have h := regularDistance_project_le (center V Z) Zᶜ
    rw [sectionSpace,compl_compl]
    exact h
  have order : cutOrder V Z ≤ cutOrder U Z := Cost.order_keep U dis.symm
  omega

end GroupOptimization.DeltaModularIP.Shared.Wing

/-! # The order and distance lost by pruning -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Wing

open Finset Matrix Module Binary Function Block
open scoped Classical

variable {ι C : Type} [Fintype ι] {B : Submodule (ZMod 2) (ι → ZMod 2)}
  {P : Set ι → Prop} {p : ι → C} {M Y : Finset C} {F : Finset (Finset C)} {n : ℕ}

omit [Fintype ι] in
private theorem separated (p : ι → C) {Y Z : Finset C} (h : Disjoint Y Z) :
    Disjoint (region p Y) (region p Z) :=
  Set.disjoint_left.mpr fun _ hy hz ↦ Finset.disjoint_left.mp h hy hz

private theorem joined (t : Flag.Tangle B (smallBudget n) P)
    (small : ∀ S, cutOrder B S ≤ smallBudget n → P S → Flag.Small B S)
    {X Z : Finset C} (px : P (region p X)) (pz : P (region p Z))
    (h : order B p X + order B p Z ≤ smallBudget n) :
    Flag.Small B (region p X ∪ region p Z) := by
  have o := (cutOrder_union_le B (region p X) (region p Z)).trans h
  exact small _ o (t.union ((Nat.le_add_right ..).trans h) ((Nat.le_add_left ..).trans h) px pz o)

theorem pruning :
    ∀ {ι C : Type} [Fintype ι] [Fintype C] (B : Submodule (ZMod 2) (ι → ZMod 2))
      (P : Set ι → Prop) (p : ι → C) (M Y : Finset C) (F : Finset (Finset C)) (n : ℕ),
      Flag.Tangle B (smallBudget n) P →
      (∀ S, cutOrder B S ≤ smallBudget n → P S → Flag.Small B S) →
      (∀ c, BadWing B (fiber p c) → c ∈ M) → order B p Y < 2 * n →
      Groups (order B p) (fun S ↦ P (region p S)) M Y F →
        ∃ Z H, Pruned B p Y Z H ∧
          regularDistance B ≤ regularDistance (chop B (region p Y) (region p Z)) + smallBudget n := by
  intro ι C _ _ B P p M Y F n t small bad hy g
  obtain ⟨N,sub,card,abs⟩ := pinGroups B p Y F g.separate
  let Z := packed N
  have apart : Disjoint Y Z := by
    refine Finset.disjoint_left.mpr fun c hc hz ↦ ?_
    obtain ⟨A,hA,hcA⟩ := packed_iff.mp hz
    exact Finset.disjoint_left.mp (g.separate A (sub hA)) hc hcA
  have outside : ∀ A ∈ F \ N, Disjoint A (Y ∪ Z) := by
    intro A hA
    obtain ⟨ha,hn⟩ := Finset.mem_sdiff.mp hA
    refine Finset.disjoint_left.mpr fun c hc h ↦ ?_
    rcases Finset.mem_union.mp h with y|z
    · exact Finset.disjoint_left.mp (g.separate A ha) y hc
    obtain ⟨D,hD,hcD⟩ := packed_iff.mp z
    exact Finset.disjoint_left.mp (g.disjoint _ ha _ (sub hD) (by rintro rfl; contradiction)) hc hcD
  obtain ⟨oZ,pZ⟩ := small_packed t hy g N sub card
  have hL := budget_le hy
  rw [add_mul,one_mul] at hL
  have := Nat.mul_le_mul_right (2 * order B p Y + 1) card
  have hYZ : order B p Y + order B p Z ≤ smallBudget n := by unfold Z; omega
  refine ⟨Z,F \ N,⟨apart,outside,?_,?_,?_⟩,?_⟩
  · exact fun A ha D hd ↦ g.disjoint A (Finset.mem_sdiff.mp ha).1 D (Finset.mem_sdiff.mp hd).1
  · intro c hout nex hb
    obtain ⟨A,ha,hc⟩ := g.cover c (bad c hb) (fun hy ↦ hout (Finset.mem_union_left _ hy))
    have hn : A ∉ N := fun hn ↦ hout (Finset.mem_union_right _ (packed_iff.mpr ⟨A,hn,hc⟩))
    exact nex (packed_iff.mpr ⟨A,Finset.mem_sdiff.mpr ⟨ha,hn⟩,hc⟩)
  · intro A hA
    have ha := (Finset.mem_sdiff.mp hA).1
    obtain ⟨oA,pA⟩ := small_group t hy g ha
    have dis := separated p (outside A hA)
    rw [region_union] at dis
    refine ⟨orderDrop B p Y Z A apart (outside A hA) (abs A hA) (g.tight A ha).2.le,
      chopSmall B _ _ _ (separated p apart) dis ?_ ?_⟩
    · exact (joined t small pA pZ (by omega)).1
    exact (joined t small pA g.small (by omega)).2
  have rY := (small _ (show order B p Y ≤ smallBudget n by omega) g.small).1
  have rYZ := (joined t small g.small pZ hYZ).2
  apply (chopCost B _ _ (separated p apart) rY rYZ).trans
  rw [Nat.add_assoc]
  exact Nat.add_le_add_left hYZ _

end GroupOptimization.DeltaModularIP.Shared.Wing

end

/-! # Restoring an order-one family that covers only the private slots

The ungrouped coordinates remain in the expansion throughout. We release
the slots of good groups, then read the complement of the bad groups.
Clearing slots in those bad groups does not change this reading.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Wing.Regroup

open Finset Binary Block
open scoped Classical

variable {ι C κ : Type} {W : Submodule (ZMod 2) (ι → ZMod 2)}
  {p : ι → C} {J : Set ι}

private theorem split_slots {c : C} {T : Finset C} (hc : c ∉ T) :
    Disjoint (fiber p c) (region p T ∩ J) ∧
      region p (insert c T) ∩ J = (region p T ∩ J) ∪ (fiber p c ∩ J) := by
  constructor
  · refine Set.disjoint_left.mpr fun i hi h ↦ hc ?_
    exact (show p i = c from hi) ▸ (show p i ∈ T from h.1)
  ext i
  simp only [region,fiber,Set.mem_inter_iff,Set.mem_union,Set.mem_preimage,mem_coe,
    mem_insert,Set.mem_singleton_iff]
  tauto

private theorem clear (T : Finset C) (S : Set ι) (hs : S ⊆ (region p T)ᶜ)
    (pins : ∀ c ∈ T, Private W (fiber p c) J) :
    project W S = project (center W (region p T ∩ J)) S := by
  refine le_antisymm ?_ (project_mono inf_le_left S)
  induction T using Finset.induction_on with
  | empty =>
    rintro _ ⟨x,hx,rfl⟩
    exact mem_project.mpr ⟨x,⟨hx,LinearMap.mem_ker.mpr
      (funext fun i ↦ (notMem_empty _ i.property.1).elim)⟩,rfl⟩
  | @insert c T hc ih =>
    obtain ⟨dis,eq⟩ := split_slots (p := p) (J := J) hc
    rw [eq]
    have sub : S ⊆ (region p T)ᶜ := fun _ hi ht ↦ hs hi (mem_insert_of_mem ht)
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_project.mp (ih sub (fun d hd ↦ pins d (mem_insert_of_mem hd)) hx)
    obtain ⟨z,hz,out,_⟩ := GoodExpansion.prepare (pins c (mem_insert_self ..)) dis hy
    exact mem_project.mpr ⟨z,hz,funext fun i ↦
      out i fun h ↦ hs i.property (mem_insert.mpr (.inl h))⟩

variable [Fintype ι]

private theorem release (T G : Finset C) (dis : Disjoint G T)
    (good : ∀ c ∈ G, Private W (fiber p c) J ∧ Good W (fiber p c)) :
    Expansion (center W (region p (G ∪ T) ∩ J)) (center W (region p T ∩ J)) := by
  induction G using Finset.induction_on with
  | empty => rw [empty_union]; exact .refl
  | @insert c G hc ih =>
    obtain ⟨hn,hd⟩ := disjoint_insert_left.mp dis
    obtain ⟨hpin,hgood⟩ := good c (mem_insert_self ..)
    have miss : c ∉ G ∪ T := fun h ↦ (mem_union.mp h).elim hc hn
    obtain ⟨sep,eq⟩ := split_slots (p := p) (J := J) miss
    rw [insert_union,eq]
    exact (GoodExpansion.step hpin sep hgood .refl).trans
      (ih hd (fun d hd ↦ good d (mem_insert_of_mem hd)))

/-- Coordinates outside the selected family need no order or regularity
assumptions as long as they have no slots. -/
theorem restore [Fintype C] [Fintype κ] {A : Submodule (ZMod 2) (κ → ZMod 2)}
    (F : Finset C) (cover : J ⊆ region p F)
    (groups : ∀ c ∈ F, Private W (fiber p c) J ∧
      cutOrder W (fiber p c) ≤ 1 ∧ Flag.Small W (fiber p c))
    (prev : Expansion A (center W J)) :
    regularDistance W ≤ 2 * 2 ^ (Flag.nonregularity W + 1) + 4 * regularDistance A := by
  let T := F.filter fun c ↦ Bad W (fiber p c)
  have sub : T ⊆ F := filter_subset _ _
  obtain ⟨_,_,V,_,_,_,cost,bound⟩ := detach W p T fun c hc ↦
    ⟨(mem_filter.mp hc).2,(groups c (sub hc)).2.2⟩
  have good : ∀ c ∈ F \ T, Private W (fiber p c) J ∧ Good W (fiber p c) := by
    intro c hc
    obtain ⟨hf,ht⟩ := mem_sdiff.mp hc
    obtain ⟨hp,ho,hs⟩ := groups c hf
    exact ⟨hp,ho,hs.1,fun h ↦ ht (mem_filter.mpr ⟨hf,h⟩)⟩
  have expand := release T (F \ T) sdiff_disjoint good
  rw [sdiff_union_of_subset sub,Set.inter_eq_right.mpr cover] at expand
  refine (regularDistance_triangle W V).trans (Nat.add_le_add cost (bound.trans ?_))
  rw [clear T _ Set.Subset.rfl (fun c hc ↦ (groups c (sub hc)).1)]
  exact ((prev.trans expand).read (Subtype.val : ↥(region p T)ᶜ → ι)).bound

end GroupOptimization.DeltaModularIP.Shared.Wing.Regroup

/-! # Reading disjoint groups of wings as blocks

Give each grouped coordinate its unique group as a label. The extra
label collects all ungrouped coordinates and is excluded from restoration.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Wing

open Finset Binary Block
open scoped Classical

namespace Regroup

theorem labels {ι C : Type} (p : ι → C) (F : Finset (Finset C))
    (dis : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → Disjoint A B) :
    ∃ q : ι → Option (Finset C), (∀ A ∈ F, fiber q (some A) = region p A) ∧
      region p (packed F) ⊆ region q (F.image some) := by
  have exists_label (i : ι) :
      ∃ t : Option (Finset C), ∀ A ∈ F, t = some A ↔ p i ∈ A := by
    by_cases h : ∃ A ∈ F, p i ∈ A
    · obtain ⟨A,ha,hi⟩ := h
      refine ⟨some A,fun B hb ↦ ⟨fun eq ↦ Option.some.inj eq ▸ hi,fun hj ↦ ?_⟩⟩
      exact congrArg some (by_contra fun ne ↦ disjoint_left.mp (dis A ha B hb ne) hi hj)
    exact ⟨none,fun A ha ↦ ⟨by simp,fun hi ↦ (h ⟨A,ha,hi⟩).elim⟩⟩
  choose q hq using exists_label
  refine ⟨q,fun A ha ↦ Set.ext fun i ↦ hq i A ha,?_⟩
  intro i hi
  obtain ⟨A,ha,h⟩ := mem_biUnion.mp (show p i ∈ F.biUnion id from hi)
  exact mem_image.mpr ⟨A,ha,((hq i A ha).mpr h).symm⟩

end Regroup

theorem groupRestore :
    open Matrix Module Function in
    ∀ {ι C κ : Type} [Fintype ι] [Fintype C] [Fintype κ]
      (B : Submodule (ZMod 2) (ι → ZMod 2)) (p : ι → C) (I J : Set ι)
      (Y Z : Finset C) (F : Finset (Finset C)) (A : Submodule (ZMod 2) (κ → ZMod 2)),
      Pruned B p Y Z F →
      let W := chop B (region p Y) (region p Z)
      Slots W p I J F → Expansion A (center W J) →
        regularDistance W ≤ 2 * 2 ^ (Flag.nonregularity W + 1) + 4 * regularDistance A := by
  intro ι C κ _ _ _ B p I J Y Z F A pruned W slots prev
  obtain ⟨q,hq,cover⟩ := Regroup.labels p F pruned.disjoint
  refine Regroup.restore (F.image some) (slots.1.trans cover) ?_ prev
  intro t ht
  obtain ⟨D,hd,rfl⟩ := mem_image.mp ht
  rw [hq D hd]
  exact ⟨slots.2.2 D hd,pruned.groups D hd⟩

end GroupOptimization.DeltaModularIP.Shared.Wing

/-! # Order-two restoration from a bound on well-linked bad wings -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Wing

open Finset Matrix Module Binary Function Block
open scoped Classical

theorem rebuild :
    ∀ {ι C : Type} [Fintype ι] [Fintype C] (B : Submodule (ZMod 2) (ι → ZMod 2))
      (P : Set ι → Prop) (p : ι → C) (I : Set ι) (Y Z : Finset C) (F : Finset (Finset C)),
      ThreeConnected B → System B P p I → Pruned B p Y Z F →
        regularDistance (chop B (region p Y) (region p Z)) ≤
          2 * 2 ^ (Flag.nonregularity B + 1) + 4 * regularDistance (center B I) := by
  intro ι C _ _ B P p I Y Z F hc sys prune
  obtain ⟨J,slots⟩ := extendGroups B p I Y Z F sys.pins prune
  obtain ⟨κ,inst,A,openA,hA⟩ := wingRestore B P p I J Y Z F hc sys prune slots
  apply (groupRestore B p I J Y Z F A prune slots openA).trans
  exact Nat.add_le_add (Nat.mul_le_mul_left 2
    (Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ (chopFlags _ _ _))))
    (Nat.mul_le_mul_left 4 hA)

theorem viaMarks :
    MarkBound → Flag.RestoreTwo := by
  intro marks k a
  obtain ⟨m,hm⟩ := marks k (max 1 a)
  let n := m + 1
  have hL : 4 * n ≤ smallBudget n := by unfold smallBudget; nlinarith
  have lo : 2 ≤ smallBudget n := by omega
  refine ⟨smallBudget n,2 * 2 ^ (k + 1) + 4 * max 1 a + smallBudget n,lo,?_⟩
  intro ι _ B P count hc test t small
  have t₂ : Flag.Tangle B 2 P :=
    ⟨fun S h ↦ t.orient _ (h.trans lo),
      fun X Y Z x y z ↦ t.avoid _ _ _ (x.trans lo) (y.trans lo) (z.trans lo),t.single⟩
  obtain ⟨p,I,sys,cost⟩ := centerTwo B P a hc t₂ test
  let M := univ.filter fun c ↦ BadWing B (fiber p c)
  have part := familyOfBlocks B P p _ t sys.parts
  rcases concentrate _ _ M n _ (by omega) hL part with ⟨T,sub,size,h⟩ | ⟨Y,F,hy,g⟩
  · have := hm B P p I T hc count sys cost (fun c hc ↦ (mem_filter.mp (sub hc)).2) h
    omega
  obtain ⟨Z,H,prune,hδ⟩ := pruning B P p M Y F n t small
    (fun c hc ↦ mem_filter.mpr ⟨mem_univ _,hc⟩) hy g
  exact hδ.trans (Nat.add_le_add_right ((rebuild B P p I Y Z H hc sys prune).trans
    (Nat.add_le_add (Nat.mul_le_mul_left 2
      (Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ count))) (Nat.mul_le_mul_left 4 cost))) _)

end GroupOptimization.DeltaModularIP.Shared.Wing

end
