import GeneralDeltaIP.MarkFan.Build
import GeneralDeltaIP.MarkHub.Results
import GeneralDeltaIP.MarkOuter.Results
import GeneralDeltaIP.MarkPool.Results

/-! # Constructing the fan

Index a sampled family by Fin s. Each piece exposes its exits on the
sample boundary, and all remaining arms meet a common hub. Sort each
piece by the line positions of its routes, with the hub last.
-/

namespace GroupOptimization.GeneralDeltaIP.Mark

open Finset Function
open scoped Classical

theorem findFan : FindFan := by
  intro s hs
  obtain ⟨N,select⟩ := choosePool s hs
  refine ⟨max N (plenty s),?_⟩
  intro ι C V _ _ _ G cog e a big net
  obtain ⟨large,ample⟩ := max_le_iff.mp big
  have many : 2 * (allowance s + s) ≤ Fintype.card C := by unfold plenty at ample; omega
  obtain ⟨d,Y,F,L,pool⟩ := select G cog e a large net
  obtain ⟨T,sub,ex⟩ := selectExits G e s d Y F L hs many pool
  obtain ⟨A,sel,size,W,y,P,hub⟩ := chooseHub G cog e a s d Y F T L hs many net pool ex sub
  obtain ⟨m,l,f,J,paths⟩ := outerArms G cog e a s d Y F T A L hs ample net pool ex sub sel size
  let D := sample Y L A
  let r := (Fintype.equivFinOfCardEq (show Fintype.card ↥A = s by simpa)).symm
  let q : Fin s → C := fun i ↦ (r i).val
  have inj : Injective q := Subtype.val_injective.comp r.injective
  have mem (i) : q i ∈ A := (r i).property
  have chosen (i) : q i ∈ F := sub (sel (mem i))
  have inc (i) : L (q i) ⊆ D :=
    fun _ h ↦ .inr (Set.mem_iUnion.mpr ⟨_,Set.mem_iUnion.mpr ⟨mem i,h⟩⟩)
  have marked (i j) : e (q i) j ∈ L (q i) := by
    obtain ⟨clean,single,_⟩ := pool.pieces _ (chosen i)
    have h : q i ∈ side e univ (L (q i)) := by rw [single]; simp
    exact (clean _ (mem_univ _) j).mpr (mem_filter.mp h).2
  have ext : Dᶜ ⊆ off e q := fun _ h i j eq ↦ h (eq.symm ▸ inc i (marked i j))
  have inside (i) : interior (L (q i)) (e (q i)) ⊆ off e q := by
    rintro _ ⟨hx,off⟩ k j rfl
    by_cases eq : i = k
    · subst k
      exact off (Set.mem_range_self _)
    exact Set.disjoint_left.mp (pool.separate _ (chosen i) _ (chosen k)
      (fun h ↦ eq (inj h))) hx (marked k j)
  have emit (i) : exits G Y (L (q i)) ⊆ doors G Y D :=
    fun _ h ↦ ⟨ex.free A sel size.le _ (mem i) h,h.2⟩
  have old : border G Y ⊆ touches G D :=
    fun _ h ↦ RoundingEdges.touches_mono G (ExitSelection.subset_sample Y L A) h.1
  have avoid : Disjoint W (doors G Y D) :=
    Set.disjoint_left.mpr fun _ h z ↦ z.2 (hub.old h)
  have order (i) := Fans.arrange paths.inj (hub.arms _ (mem i)).inj (hub.ends _ (mem i))
    (ex.count _ (sel (mem i))) (emit i) hub.small avoid pool.degree
  choose π ord live using order
  exact ⟨d,m,q,π,l,W,Fans.build hub paths inj mem pool.degree old inc ext inside emit π ord live⟩

end GroupOptimization.GeneralDeltaIP.Mark
