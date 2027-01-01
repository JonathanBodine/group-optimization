import GeneralDeltaIP.AstraRegular.Directions
import GeneralDeltaIP.CellRoute.Results
import GeneralDeltaIP.Paper3.CliqueCenter

/-! # Selected bad blocks in an arbitrary partition of order at most two -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Regular.Blocks

open Binary Block Wing Finset Function
open scoped Classical

open Mark Module

open Replication

/-! Lift the projected exterior as in Mark.Lifting. It suffices that
a retained coordinate in a selected block is one of its own three labels.
The third label need not lie in the block. -/

section
variable {ι C : Type} {n : ℕ} {p : ι → C} {M : Finset C} {X : Set ι}
  {e : ↥M → Fin 3 → ι} {r : ↥M → Fin 3 → ↥X} {τ : Fin n → ↥M}
  {f : Fin n → Fin 3 → ↥X}

theorem retained (comp : Compression p M X e r) (inside : ∀ c d j, e c j ∈ fiber p d.val → c = d)
    (c : ↥M) (x : ↥X) (hx : x.val ∈ fiber p c.val) : ∃ j, x = r c j := by
  change p x.val = c.val at hx
  rcases (comp.2 _).mp x.property with miss | ⟨d,j,eq⟩
  · exact (miss (hx.symm ▸ c.property)).elim
  have same : d = c := inside d c j ((congrArg p eq.symm).trans hx)
  subst d
  exact ⟨j,Subtype.ext (eq.trans (comp.1 c j).symm)⟩

theorem layout (comp : Compression p M X e r) (inside : ∀ c d j, e c j ∈ fiber p d.val → c = d)
    (distinct : Injective τ) (inj : Injective (labels (r ∘ τ) f)) :
    Layout (fun i ↦ fiber p (τ i).val) (fun i j ↦ (f i j).val) := by
  have unique (i j) (a b) (eq : (f i a).val = (f j b).val) :
      ((i, Sum.inr a) : Mark.Panel n) = (j, Sum.inr b) :=
    inj (Subtype.ext eq)
  have outside (i j) (a) : (f i a).val ∉ fiber p (τ j).val := by
    intro h
    obtain ⟨b,hb⟩ := retained comp inside (τ j) (f i a) h
    have eq : ((i, Sum.inr a) : Mark.Panel n) = (j, Sum.inl b) := inj hb
    cases eq
  constructor
  · intro i a b eq
    exact Sum.inr.inj (congrArg Prod.snd (unique i i a b eq))
  · intro i
    apply Set.disjoint_left.mpr
    rintro _ hi ⟨a,rfl⟩
    exact outside i i a hi
  intro i j ne
  apply Set.disjoint_left.mpr
  rintro x (hi|⟨a,rfl⟩) (hj|⟨b,he⟩)
  · exact ne (distinct (Subtype.ext ((show p x = (τ i).val from hi).symm.trans hj)))
  · subst x
    exact outside j i b hi
  · exact outside i j a hj
  exact ne (congrArg Prod.fst (unique i j a b he.symm))

end

theorem lift :
  ∀ {ι C : Type} [Fintype ι] {n : ℕ} (A : Submodule (ZMod 2) (ι → ZMod 2))
    (p : ι → C) (M : Finset C) (X : Set ι) (e : ↥M → Fin 3 → ι) (r : ↥M → Fin 3 → ↥X)
    (V : Submodule (ZMod 2) (↥X → ZMod 2)) (L : Finset ↥M),
    Compression p M X e r → (∀ c d j, e c j ∈ fiber p d.val → c = d) → Exhibits V r L n →
    ∃ (τ : Fin n → ↥M) (f : Fin n → Fin 3 → ι) (H : Set ι) (b : Fin n → Bool),
      Layout (fun i ↦ fiber p (τ i).val) f ∧ (∀ i, Disjoint H (fiber p (τ i).val)) ∧
        distance (panel A H (e ∘ τ) f) (shape b) ≤ distance (project A X) V := by
  intro ι C _ n A p M X e r V L comp inside exhibit
  obtain ⟨τ,f,H,b,distinct,_,inj,miss,eq⟩ := exhibit
  refine ⟨τ,fun i j ↦ (f i j).val,Subtype.val '' H,b,
    layout comp inside distinct inj,?_,?_⟩
  · intro i
    apply Set.disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ hi
    obtain ⟨j,rfl⟩ := retained comp inside (τ i) x hi
    exact miss (i,.inl j) hx
  rw [Lifting.panel_eq comp,← eq]
  exact (distance_map_le (center (project A X) H) (center V H)
    (read (ZMod 2) (labels (r ∘ τ) f))).trans
      (distance_inf_le (project A X) V (LinearMap.ker (restrictCoords (ZMod 2) H)))

theorem compress :
  ∀ {ι C : Type} [Fintype ι] (V : Submodule (ZMod 2) (ι → ZMod 2))
    (p : ι → C) (M : Finset C) (e : ↥M → Fin 3 → ι),
    Separated e univ → (∀ c : ↥M, Directions V (fiber p c.val) (e c)) → Links V e univ 0 →
    ∃ (X : Set ι) (r : ↥M → Fin 3 → ↥X), Compression p M X e r ∧
      Separated r univ ∧ (∀ c, Triangle (project V X) (r c)) ∧ Links (project V X) r univ 0 := by
  intro ι C _ V p M e sep reads links
  let X := {i | p i ∉ M ∨ ∃ c j, i = e c j}
  let r : ↥M → Fin 3 → ↥X := fun c j ↦ ⟨e c j,Or.inr ⟨c,j,rfl⟩⟩
  have eq : ∀ c j, (r c j).val = e c j := fun _ _ ↦ rfl
  refine ⟨X,r,⟨eq,fun _ ↦ Iff.rfl⟩,?_,fun c ↦
    Compression.triangle (reads c).tri (eq c),?_⟩
  · intro c _ d _ ne i j same
    exact sep c (mem_univ _) d (mem_univ _) ne i j (congrArg Subtype.val same)
  have cover (i : ι) (hi : i ∉ X) :
      (∀ x ∈ V, x i = 0) ∨ ∃ j : X, ∀ x ∈ V, x i = x j.val := by
    let c : ↥M := ⟨p i,by_contra fun h ↦ hi (Or.inl h)⟩
    rcases (reads c).formulas i rfl with dead | ⟨j,hj⟩
    · exact Or.inl dead
    exact Or.inr ⟨r c j,hj⟩
  intro S
  obtain ⟨T,keep,le⟩ := Compression.lift_cut cover S
  have bound := links T
  have other : ∀ j : X, j.val ∈ Tᶜ ↔ j ∈ Sᶜ := fun j ↦ not_congr (keep j)
  rw [Compression.sides eq _ keep,Compression.sides eq _ other] at bound
  exact bound.trans (Nat.add_le_add_right le _)


/-- Read the first two corrected coordinates locally. Their sum supplies the
third reading even when the chosen representative lies outside the block. -/
theorem build {ι C : Type} {B : Submodule (ZMod 2) (ι → ZMod 2)}
    {D I : Set ι} {e : Fin 3 → ι} {p : ι → C} [Fintype C] (hp : Pivots B p I) (hd : Whole p D) (priv : Private B D I)
    (reads : Directions (center B I) D e) : ∃ g, Adapts B D I e g := by
  obtain ⟨f,spec⟩ := Adaptation.completion priv
  let t : Ports ι := fun j ↦ (LinearMap.proj (e j)).comp (LinearMap.id - f)
  have eval (x) (j) : t j x = x (e j) - f x (e j) := rfl
  let g : Ports ι := ![t 0,t 1,t 0 + t 1]
  have combine (x y) (hy : y ∈ center B I)
      (a : t 0 x = y (e 0)) (b : t 1 x = y (e 1)) (j) : g j x = y (e j) := by
    fin_cases j
    · exact a
    · exact b
    exact (congrArg₂ (· + ·) a b).trans (reads.sum _ hy).symm
  have agree (x) (hx : x ∈ center B I) (j) : g j x = x (e j) := by
    have zero : f x = 0 := by
      refine (priv x).unique (spec x) ⟨B.zero_mem,by simp,fun i hi ↦ ?_⟩
      exact (congrFun (LinearMap.mem_ker.mp hx.2) ⟨i,hi.2⟩).symm
    apply combine x x hx _ _ j <;> rw [eval,zero,Pi.zero_apply,sub_zero]
  have clear (x) (hx : x ∈ B) :
      ∃ y ∈ center B I, ∀ i ∈ D, x i - f x i = y i := by
    have mem : restrictCoords (ZMod 2) D (x - f x) ∈ project (center B I) D := by
      rw [hp.project_center hd]
      exact ⟨mem_project.mpr ⟨_,B.sub_mem hx (spec x).1,rfl⟩,LinearMap.mem_ker.mpr
        (funext fun i ↦ sub_eq_zero.mpr ((spec x).2.2 _ i.property).symm)⟩
    obtain ⟨y,hy,eq⟩ := mem_project.mp mem
    exact ⟨y,hy,fun i hi ↦ (congrFun eq ⟨i,hi⟩).symm⟩
  refine ⟨g,⟨?_,Adaptation.triangle reads.tri ?_ agree⟩,?_,agree⟩
  · intro x hx
    constructor
    · intro zero
      obtain ⟨y,hy,eq⟩ := clear x hx
      have vanish := reads.detect y hy
        ((eq _ reads.first).symm.trans (zero 0)) ((eq _ reads.second).symm.trans (zero 1))
      refine mem_sectionSpace.mpr ⟨f x,(spec x).1,?_,?_⟩
      · exact funext fun i ↦ show f x i = 0 from
          by_contra fun h ↦ i.property ((spec x).2.1 h)
      exact funext fun i ↦ (sub_eq_zero.mp ((eq i i.property).trans (vanish i i.property))).symm
    intro mem j
    obtain ⟨z,hz,pin,eq⟩ := mem_sectionSpace.mp mem
    have same : f x = z := by
      refine (priv x).unique (spec x) ⟨hz,?_,fun i hi ↦ congrFun eq ⟨i,hi.1⟩⟩
      exact fun i ne ↦ by_contra fun out ↦ ne (congrFun pin ⟨i,out⟩)
    have h (l) (hl : e l ∈ D) : t l x = 0 := by
      rw [eval,same]
      exact sub_eq_zero.mpr (congrFun eq ⟨_,hl⟩).symm
    fin_cases j
    · exact h 0 reads.first
    · exact h 1 reads.second
    exact (congrArg₂ (· + ·) (h 0 reads.first) (h 1 reads.second)).trans (add_zero _)
  · intro x hx
    obtain ⟨y,hy,eq⟩ := clear x hx
    exact ⟨y,hy,combine x y hy (eq _ reads.first) (eq _ reads.second)⟩
  intro x y eq j
  have same : f x = f y := (priv y).unique
    ⟨(spec x).1,(spec x).2.1,fun i hi ↦ ((spec x).2.2 i hi).trans (eq i hi.1)⟩ (spec y)
  have h (l) (hl : e l ∈ D) : t l x = t l y := by rw [eval,eval,same,eq _ hl]
  fin_cases j
  · exact h 0 reads.first
  · exact h 1 reads.second
  exact congrArg₂ (· + ·) (h 0 reads.first) (h 1 reads.second)


theorem count :
  ∀ {ι C : Type} [Fintype ι] [Fintype C] {n : ℕ}
    (B : Submodule (ZMod 2) (ι → ZMod 2)) (p : ι → C) (I : Set ι) (M : Finset C)
    (X : Set ι) (e : ↥M → Fin 3 → ι) (r : ↥M → Fin 3 → ↥X)
    (V : Submodule (ZMod 2) (↥X → ZMod 2)) (L : Finset ↥M),
    Pivots B p I → (∀ c ∈ M, BadWing B (fiber p c)) →
    (∀ c : ↥M, Directions (center B I) (fiber p c.val) (e c)) →
    (∀ c d j, e c j ∈ fiber p d.val → c = d) → Compression p M X e r →
    Exhibits V r L n → n ≤ Flag.nonregularity B + 2 * distance (project (center B I) X) V := by
  intro ι C _ _ n B p I M X e r V L hp bad reads inside comp exhibit
  obtain ⟨τ,f,H,b,layout,apart,cost⟩ := lift (center B I) p M X e r V L comp
    inside exhibit
  let c := fun i ↦ (τ i).val
  let D := fun i ↦ fiber p (c i)
  choose g hg using fun i ↦ build hp
    (show Whole p (D i) from fun _ _ eq hi ↦ eq.symm.trans hi) (hp (c i)) (reads (τ i))
  let T := panel (center B I) H (e ∘ τ) f
  let W := assembly B D f g T
  let U := assembly B D f g (shape b)
  have high : n ≤ Flag.nonregularity U := manyFlags B D f g b layout
    (fun i ↦ bad _ (τ i).property) (fun i ↦ ⟨(hg i).1,(hg i).2.1⟩)
  have low : Flag.nonregularity W ≤ Flag.nonregularity B := by
    unfold W T D
    rw [original B p I c (e ∘ τ) f g H hp layout hg apart]
    exact chopFlags _ _ _
  have close : distance W U ≤ distance (project (center B I) X) V :=
    (assemblyCost B D f g T (shape b)).trans cost
  have h₁ := Flag.lipschitz U W
  have h₂ := codimSum_le_twice_distance U W
  rw [distance_comm] at h₂
  omega

theorem selected : Selected := by
  intro k a
  obtain ⟨r,limit⟩ := Flag.internalBound k a
  let n := k + 2 * (4 * r + 12) + 1
  obtain ⟨l,hl⟩ := Mark.exteriors n (by omega)
  obtain ⟨b,hb⟩ := thin (8*r) l
  refine ⟨max 4 b,?_⟩
  intro ι C _ _ B p I M hk hp low test shown bad link
  by_contra! big
  have large : 4 ≤ M.card := by omega
  have cost := limit _ ((Paper.S3.center_flag B I).trans hk) test
  have sys (c) := supplies hp (low c) (shown c)
  choose e reads using fun c : ↥M ↦
    directions ((hp.fiber_rank c.val).trans (bad _ c.property).1) (sys c.val)
  obtain ⟨sep0,inside⟩ := separate hp link large reads
  have full := transfer hp sys link reads
  obtain ⟨X,t,comp,sep,tri,h⟩ := compress (center B I) p M e sep0 reads full
  have hr := (regularDistance_project_le (center B I) X).trans cost
  obtain ⟨R,hR,d,eq,loss⟩ := repair _ _ _ r hr (fun c _ _ hx ↦ (tri c).relation hx) h
  have m : b ≤ (univ : Finset ↥M).card := by simpa using (show b ≤ M.card by omega)
  obtain ⟨L,sub,size,recovered⟩ := hb R t univ m sep eq loss
  obtain ⟨V,near,ex⟩ := hl R t L hR size
    (fun c hc d hd ↦ sep c (sub hc) d (sub hd)) (fun c _ ↦ (tri c).1)
    (fun c hc ↦ eq c (sub hc)) recovered
  have := count B p I M X e t V L hp bad reads inside comp ex
  have := distance_triangle (project (center B I) X) R V
  omega


end GroupOptimization.GeneralDeltaIP.Astra.Regular.Blocks
