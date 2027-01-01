import GeneralDeltaIP.Paper3.KpChargeTriple

/-!
# Finding and lifting a clean private star with three visible contacts
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

namespace Kp.Charge

open Matrix Binary Relations Block Clique Function
open Module (finrank)
open scoped Classical


variable {E M : Type} [Fintype E] [Fintype M] {k : ℕ} {X Z : Space E} {D : Set E} {t : E → E}
    {f : Bits E →ₗ[ZMod 2] Bits M} {g : Bits E →ₗ[ZMod 2] Bits (Fin k)}
    {R T Y : Set M} {i : E} {x y w : Bits E} {a b c : M}

theorem plane_slots [Nonempty E] (d : Frame (center Z Dᶜ) D f g R T)
    (rank : finrank (ZMod 2) (center Z Dᶜ) = 2)
    (elem : ∀ z ∈ center Z Dᶜ, z ≠ 0 → Pair.Elementary Z z)
    (dist : ∀ u ∈ T, ∀ v ∈ T, (∀ z ∈ center Z Dᶜ, f z u = f z v) → u = v) :
    ∃ j, Slots (center Z Dᶜ) D f T j := by
  have each (u) (hu : u ∈ T) : ∃ e ∈ D, ∀ z ∈ center Z Dᶜ, z e = f z u := by
    obtain ⟨v,hv,ne⟩ := d.many.exists_ne u
    obtain ⟨z,hz,fz,_⟩ := d.through u hu v hv ne.symm
    exact Section.slot rank.le elem ((LinearMap.proj u).comp f) ⟨z,hz,
      show f z u ≠ 0 by simp [fz,pair,ne.symm]⟩
  choose! j inside read using each
  refine ⟨j,inside,?_,read⟩
  intro u hu v hv eq
  exact dist _ hu _ hv fun z hz ↦ by rw [← read u hu z hz,← read v hv z hz,eq]

theorem plane_frame (vis : Visible X t f g R Y)
    (eq : sees X t f R i = {a,b,c}) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (rank : finrank (ZMod 2) (center (privateSpace X t i) Dᶜ) = 2)
    (elem : ∀ z ∈ center (privateSpace X t i) Dᶜ, z ≠ 0 → Pair.Elementary (privateSpace X t i) z)
    (hx : x ∈ center (privateSpace X t i) Dᶜ) (hy : y ∈ center (privateSpace X t i) Dᶜ)
    (fx : f x = pair a b) (fy : f y = pair a c) (cover : D ⊆ support x ∪ support y) :
    Equipped (center (privateSpace X t i) Dᶜ) D f g R (sees X t f R i) := by
  let Z := center (privateSpace X t i) Dᶜ
  have size : (sees X t f R i).ncard = 3 := Set.ncard_eq_three.mpr ⟨a,b,c,ab,ac,bc,eq⟩
  have clean (z) (hz : z ∈ Z) := vis.three i size.ge z (Section.mem.mp hz).1
  have base : Frame Z D f g R (sees X t f R i) := by
    refine ⟨Set.one_lt_ncard_iff_nontrivial.mp (by omega),Set.inter_subset_right,
      fun _ h ↦ (Section.mem.mp h).2,?_,?_,?_⟩
    · intro z hz u h
      exact ⟨⟨_,⟨_,(Section.mem.mp hz).1,rfl⟩,h⟩,(clean _ hz).1 h⟩
    · exact fun _ h ↦ vis.even _ (Section.mem.mp (Section.mem.mp h).1).1
    rw [eq]
    exact triple_links hx hy fx fy (clean x hx).2 (clean y hy).2
  let _ : Nonempty E := ⟨i⟩
  refine ⟨base,plane_slots base rank elem ?_,?_⟩
  · rw [eq]
    exact triple_distinct hx hy fx fy ab ac bc
  rw [eq]
  exact triple_cover rank hx hy fx fy ab ac bc cover

theorem find_plane (vis : Visible X t f g R Y) (size : (sees X t f R i).ncard = 3) :
    ∃ D ⊆ t ⁻¹' {i}, Equipped (center (privateSpace X t i) Dᶜ) D f g R (sees X t f R i) := by
  obtain ⟨a,b,c,ab,ac,bc,eq⟩ := Set.ncard_eq_three.mp size
  have ha : a ∈ sees X t f R i := by simp [eq]
  have hb : b ∈ sees X t f R i := by simp [eq]
  have hc : c ∈ sees X t f R i := by simp [eq]
  obtain ⟨x,ex,fx,_⟩ := allTraversals _ _ _ _ _ _ vis i a ha b hb ab
  obtain ⟨_,⟨z,hz,rfl⟩,cz⟩ := hc.1
  have xc : f x c = 0 := by simp [fx,pair,ac.symm,bc.symm]
  have xa : f x a = 1 := by simp [fx,pair,ab]
  obtain ⟨y,cross,cy⟩ := growWord _ _ (Spokes.component vis ha) x ex
    ((LinearMap.proj c).comp f) xc ⟨z,hz,cz⟩
  change f y c ≠ 0 at cy
  let D := support x ∪ support y
  let Z := center (privateSpace X t i) Dᶜ
  have hx : x ∈ Z := Section.mem.mpr ⟨ex.1,Set.subset_union_left⟩
  have hy : y ∈ Z := Section.mem.mpr ⟨cross.1,Set.subset_union_right⟩
  obtain ⟨rank,elem⟩ := wordPlane _ _ _ ex cross
  refine ⟨D,Set.union_subset (Section.mem.mp ex.1).2 (Section.mem.mp cross.1).2,?_⟩
  by_cases ya : f y a ≠ 0
  · have ey := elem _ hy (fun e ↦ cy (by simp [e]))
    have fy := (vis.pair i _ ey a ha.2 c hc.2 ac ya cy).1
    exact plane_frame vis eq ab ac bc rank elem hx hy fx fy Set.Subset.rfl
  have hxy := Z.add_mem hx hy
  have xya : f (x+y) a ≠ 0 := by rw [map_add,Pi.add_apply,xa,not_ne_iff.mp ya,add_zero]; exact one_ne_zero
  have xyc : f (x+y) c ≠ 0 := by rwa [map_add,Pi.add_apply,xc,zero_add]
  have exy := elem _ hxy (fun e ↦ xya (by simp [e]))
  have fxy := (vis.pair i _ exy a ha.2 c hc.2 ac xya xyc).1
  refine plane_frame vis eq ab ac bc rank elem hx hxy fx fxy ?_
  intro e he
  by_cases xe : x e ≠ 0
  · exact .inl xe
  exact .inr (show (x+y) e ≠ 0 by
    rw [Pi.add_apply,not_ne_iff.mp xe,zero_add]
    exact he.resolve_left xe)

theorem three (vis : Visible X t f g R Y) (size : (sees X t f R i).ncard = 3)
    (sub : support w ⊆ t ⁻¹' {i}) :
    ∃ c : Choice X t f g R Y i, w ∉ privateSpace X t i → c.resp w (.inr i) = 1 := by
  obtain ⟨D,part,d⟩ := find_plane vis size
  exact armed vis part d sub

end Kp.Charge

end GroupOptimization.GeneralDeltaIP.Paper.S3
