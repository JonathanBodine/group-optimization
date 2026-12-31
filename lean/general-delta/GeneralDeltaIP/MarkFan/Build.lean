import GeneralDeltaIP.MarkFan.Append

/-! # Reading a fan from ordered endpoints on the exterior path -/

namespace GroupOptimization.GeneralDeltaIP.Mark.Fans

open Finset Function
open scoped Classical

variable {ι V C : Type} {G : Ends ι V} {Y D : Set ι} {L : C → Set ι}
    {m d s : ℕ} {l : Fin m → V} {f : ↥(doors G Y D) → Fin m} {J : ↥(doors G Y D) → Set V}
    {W : Set V} {P : C → Fin 3 → Set V} {y a : C → Fin 3 → V} {e : C → Fin 3 → ι}
    {A : Finset C} {q : Fin s → C}

theorem build (hub : Hub G e a Y A L W y P) (paths : Routes G Y D l f J)
    (inj : Injective q) (mem : ∀ i, q i ∈ A) (deg : d = 2 ∨ d = 3)
    (old : border G Y ⊆ touches G D) (inc : ∀ i, L (q i) ⊆ D)
    (ext : Dᶜ ⊆ off e q) (inside : ∀ i, interior (L (q i)) (e (q i)) ⊆ off e q)
    (emit : ∀ i, exits G Y (L (q i)) ⊆ doors G Y D)
    (π : Fin s → Equiv.Perm (Fin 3))
    (ord : ∀ i, StrictMono (fun j ↦ foot f (y (q i) (π i j))))
    (live : ∀ i j, j.val < d ↔ y (q i) (π i j) ∈ doors G Y D) :
    ∃ K t, Fan G e a s d m q π l W K t := by
  let z i j := y (q i) (π i j)
  let U i j := P (q i) (π i j)
  let t i j := foot f (z i j)
  have arms (i) := hub.arms (q i) (mem i)
  have reach (i j) : z i j ∈ U i j := ((arms i).each _).finish
  have touch (i j) : U i j ⊆ touches G D := by
    intro x hx
    obtain ⟨b,hb,h⟩ := (arms i).inside (π i j) hx
    exact ⟨b,inc i hb,h⟩
  have avoid : Disjoint W (doors G Y D) := Set.disjoint_left.mpr fun _ h k ↦ k.2 (hub.old h)
  have sep (i j k r) (ne : (i,j) ≠ (k,r)) : U i j ∩ U k r ⊆ W := by
    apply hub.apart _ (mem i) _ (mem k)
    intro same
    have eq := inj (congrArg Prod.fst same)
    subst k
    exact ne (Prod.ext rfl ((π i).injective (congrArg Prod.snd same)))
  have pos : Positions s d m t := by
    refine ⟨deg,ord,fun i j h ↦ foot_lt.mpr ((live i j).mp h),?_,?_⟩
    · intro i j h
      exact le_antisymm (foot_le _ _) (not_lt.mp (fun lt ↦
        (not_lt.mpr h) ((live i j).mpr (foot_lt.mp lt))))
    intro i j k r lt eq
    have hit : z i j ∈ doors G Y D := foot_lt.mp lt
    have same : z i j = z k r := equal paths.inj hit eq
    by_contra ne
    exact Set.disjoint_left.mp avoid (sep i j k r ne ⟨reach i j,same.symm ▸ reach k r⟩) hit
  refine ⟨fun i j ↦ append J (U i j) (z i j),t,inj,pos,paths.line.mono ext,hub.small,
    (paths.avoid.mono_right (hub.old.trans old)).symm,?_,?_,?_,?_,?_,?_,?_⟩
  · exact fun i j ↦ connected paths ext (((arms i).each _).full.mono (inside i)) (reach i j)
  · exact fun i j ↦ .inl ((arms i).each _).start
  · exact fun i j ↦ free paths (touch i j) _
  · exact fun i j k r ne ↦ separate paths (touch i j) (touch k r)
      (reach i j) (reach k r) avoid (sep i j k r ne)
  · intro i j lt
    apply Set.disjoint_left.mpr
    intro x hx hw
    have h := back paths (reach i j) hx (old (hub.old hw))
    have eq : x = z i j := (arms i).stop (π i j) x h (.inr (hub.old hw))
    exact Set.disjoint_left.mp avoid hw (eq.symm ▸ (show z i j ∈ doors G Y D from (live i j).mp lt))
  · intro i j ge
    have endpt : z i j ∈ exits G Y (L (q i)) ∪ W := by
      rw [← hub.ends _ (mem i)]
      exact ⟨π i j,rfl⟩
    have w : z i j ∈ W := endpt.resolve_left fun h ↦
      (not_lt.mpr ge) ((live i j).mpr (emit i h))
    exact ⟨⟨_,w⟩,fun x hx ↦ .inl ((hub.small hx w).symm ▸ reach i j)⟩
  exact fun i j h ↦ endEdge paths ext (U i j) (z i j) (pos.onLine i j h)

end GroupOptimization.GeneralDeltaIP.Mark.Fans
