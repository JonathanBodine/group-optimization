import GeneralDeltaIP.AstraRegular.Cut

/-! # Disjoint supports from pair generation at every pinning -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Regular.Expose

open Binary Relations PairRepair Block Module Mark Wing
open scoped Classical

variable {E : Type} [Fintype E] {U : Space E} {L R P H : Set E} {m : ℕ}

variable {x y : Bits E}

theorem active (l : sees U L) (mem : x ∈ U) (ne : x ≠ 0) : 1 ≤ size L x := by
  apply Nat.one_le_iff_ne_zero.mpr
  intro zero
  apply ne (l _ mem ?_)
  intro i hi
  by_contra nz
  exact ((Set.ncard_pos (Function.support x ∩ L).toFinite).mpr ⟨i,nz,hi⟩).ne' zero

theorem unit (dis : Disjoint L R) (l : sees U L) (r : sees U R)
    (h : x ∈ short U (L ∪ R)) : size L x = 1 ∧ size R x = 1 := by
  obtain ⟨hx,ne,le⟩ := h
  have a := active l hx ne
  have b := active r hx ne
  have eq : size (L ∪ R) x = size L x + size R x := by
    unfold size
    rw [Set.inter_union_distrib_left,Set.ncard_union_eq (dis.mono Set.inter_subset_right
      Set.inter_subset_right)]
  omega

omit [Fintype E] in
theorem common (l : sees U L) (mx : x ∈ U) (my : y ∈ U)
    (sx : size L x = 1) (sy : size L y = 1) {i : E} (hi : i ∈ L) (hx : x i ≠ 0)
    (hy : y i ≠ 0) : x = y := by
  have one {z : Bits E} (sz : size L z = 1) (hz : z i ≠ 0) :
      Function.support z ∩ L = {i} := by
    obtain ⟨j,e⟩ := Set.ncard_eq_one.mp sz
    have eq : i = j := Set.mem_singleton_iff.mp (e ▸
      (show i ∈ Function.support z ∩ L from ⟨hz,hi⟩))
    rwa [eq]
  apply sub_eq_zero.mp
  apply l _ (U.sub_mem mx my)
  intro j hj
  rw [Pi.sub_apply,sub_eq_zero]
  by_cases e : j = i
  · subst j
    exact (by decide : ∀ a b : ZMod 2, a ≠ 0 → b ≠ 0 → a = b) _ _ hx hy
  have zero {z : Bits E} (u : Function.support z ∩ L = {i}) : z j = 0 := by
    by_contra h
    exact e (Set.mem_singleton_iff.mp (u ▸ (show j ∈ Function.support z ∩ L from ⟨h,hj⟩)))
  rw [zero (one sx hx),zero (one sy hy)]

omit [Fintype E] in
theorem span_short (l : sees U L) (g : generated U (L ∪ R)) :
    Submodule.span (ZMod 2) (short U (L ∪ R)) = U := by
  let W := Submodule.span (ZMod 2) (short U (L ∪ R))
  have inc : W ≤ U := Submodule.span_le.mpr (fun _ h ↦ h.1)
  apply le_antisymm inc
  intro x hx
  have h : restrictCoords (ZMod 2) (L ∪ R) x ∈ project U (L ∪ R) := mem_project.mpr ⟨x,hx,rfl⟩
  rw [g,← Submodule.map_span] at h
  obtain ⟨y,hy,e⟩ := h
  have eq : y = x := sub_eq_zero.mp (l _ (U.sub_mem (inc hy) hx)
    fun i hi ↦ sub_eq_zero.mpr (congrFun e ⟨i,.inl hi⟩))
  exact eq ▸ hy

theorem separated (dis : Disjoint L R)
    (g : ∀ D ⊆ (L ∪ R)ᶜ, generated (center U D) (L ∪ R)) (sub : H ⊆ (L ∪ R)ᶜ)
    (l : sees (center U H) L) (r : sees (center U H) R)
    (mx : x ∈ short (center U H) (L ∪ R)) (my : y ∈ short (center U H) (L ∪ R))
    (ne : x ≠ y) : Disjoint (Function.support x) (Function.support y) := by
  obtain ⟨xl,xr⟩ := unit dis l r mx
  obtain ⟨yl,yr⟩ := unit dis l r my
  refine Set.disjoint_left.mpr ?_
  intro e xe ye
  have off : e ∈ (L ∪ R)ᶜ := fun h ↦ h.elim
    (fun he ↦ ne (common l mx.1 my.1 xl yl he xe ye))
    (fun he ↦ ne (common r mx.1 my.1 xr yr he xe ye))
  obtain ⟨i,eq⟩ := Set.ncard_eq_one.mp xl
  have hit : x i ≠ 0 ∧ i ∈ L := (show i ∈ Function.support x ∩ L by simp [eq])
  have yi : y i = 0 := not_ne_iff.mp (fun h ↦ ne (common l mx.1 my.1 xl yl hit.2 hit.1 h))
  let W := center U (insert e H)
  have incl : W ≤ center U H := by
    intro z hz
    obtain ⟨m,h⟩ := mem_center_iff.mp hz
    exact mem_center_iff.mpr ⟨m,fun j hj ↦ h j (Set.mem_insert_of_mem _ hj)⟩
  have vanish : W ≤ LinearMap.ker (LinearMap.proj i) := by
    rw [← span_short (L := L) (R := R) (U := W)
      (fun z hz ↦ l _ (incl hz)) (g _ (Set.insert_subset off sub))]
    apply Submodule.span_le.mpr
    intro z hz
    change z i = 0
    by_contra nz
    have mem : z ∈ short (center U H) (L ∪ R) := ⟨incl hz.1,hz.2⟩
    have same := common l mx.1 mem.1 xl (unit dis l r mem).1 hit.2 hit.1 nz
    exact xe ((congrFun same e).trans ((mem_center_iff.mp hz.1).2 e (Set.mem_insert _ _)))
  have pair : x-y ∈ W := by
    obtain ⟨mem,zero⟩ := mem_center_iff.mp ((center U H).sub_mem mx.1 my.1)
    apply mem_center_iff.mpr
    refine ⟨mem,?_⟩
    rintro j (rfl|hj)
    · rw [Pi.sub_apply,sub_eq_zero]
      exact (by decide : ∀ a b : ZMod 2, a ≠ 0 → b ≠ 0 → a = b) _ _ xe ye
    exact zero j hj
  have h : (x-y) i = 0 := vanish pair
  exact hit.1 ((sub_eq_zero.mp h).trans yi)

theorem minimumCut : MinimumCut := by
  intro E _ U L R P l r lp pr order Y Z
  refine ⟨isolate l r lp pr order,?_⟩
  intro g D sub left right
  have dis : Disjoint L R := Set.disjoint_left.mpr fun _ h ↦ pr (lp h)
  let S := short (center U D) (L ∪ R)
  have apart {x y} (h : x ∈ S) (k : y ∈ S) := separated dis g sub left right h k
  refine ⟨S,span_short left (g D sub),?_,fun _ h ↦ unit dis left right h,fun _ h _ k ↦ apart h k⟩
  apply Fintype.linearIndependent_iff.mpr
  intro c zero x
  obtain ⟨i,hi⟩ := Function.ne_iff.mp x.property.2.1
  have e := congrFun zero i
  rw [Finset.sum_apply,Finset.sum_eq_single x] at e
  · exact (mul_eq_zero.mp e).resolve_right hi
  · intro y _ ne
    have non : y.val i = 0 := not_ne_iff.mp fun hz ↦
      Set.disjoint_left.mp (apart y.property x.property (fun h ↦ ne (Subtype.ext h))) hz hi
    rw [Pi.smul_apply,non,smul_zero]
  simp

end GroupOptimization.GeneralDeltaIP.Astra.Regular.Expose
