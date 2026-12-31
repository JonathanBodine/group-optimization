import GeneralDeltaChallenges.WingClasses
import GeneralDeltaIP.BlockClear.Pins
import GeneralDeltaIP.WingPairs.Results

/-! # Two live classes on an unexposed wing

A missing sum in rank two supplies two independent coordinate readings.
The remaining coordinates are zero or copies of these two, since their sum
is missing. Exchanging a pivot that separates one class and hits the other
would produce all three nonzero readings.
-/

namespace GroupOptimization.GeneralDeltaIP.Wing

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

theorem hasClasses : HasClasses := by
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

theorem noMixed_of_exchange (ex : Exchange) : NoMixed := by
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

end GroupOptimization.GeneralDeltaIP.Wing
