import GeneralDeltaChallenges.RingsDeep
import GeneralDeltaIP.RingsTails.Results
import GeneralDeltaIP.RingsNest.Results
import GeneralDeltaIP.SurfaceDisk.Results

/-! # The disk rooted at the new boundary of the annulus -/

namespace GroupOptimization.GeneralDeltaIP.Rings

open WallGraph

theorem rooted : Rooted := by
  rintro E V _ _ d m n l w t a b H f u p deep D K i j h q lo gap hi size
    ⟨bar,low,edge,_,connect⟩ landing L
  obtain ⟨k,y,eq,caps⟩ := deep.caps j (by omega) hi
  let X := outerEdges a b H f j
  let C := seams a b H f (i+1) j
  have keep : Surface.Band a b X u y C := by
    obtain ⟨F,inst,c,d,q,r,data,all⟩ := caps
    refine ⟨F,inst,c,d,q,r,data,?_⟩
    rintro S ⟨s,lower,upper,rfl⟩
    exact all _ ⟨s,by omega,upper,rfl⟩
  have away : Disjoint (vertices a b L) D := by
    apply Set.disjoint_left.mpr
    rintro _ (⟨e,he,rfl⟩ | ⟨e,he,rfl⟩)
    · exact he.2.1
    exact he.2.2
  have clear : Disjoint (Set.range y) (D ∪ K) := by
    rw [eq]
    apply Set.disjoint_left.mpr
    rintro x (hit : f x = 2*j) (hd|hk)
    · have := low x hd
      omega
    have := edge x hk
    omega
  have support (S) (hs : S ∈ C) : S ∩ X ⊆ L := by
    obtain ⟨s,lower,upper,rfl⟩ := hs
    exact Set.inter_subset_left.trans (inner a b H f D i j s low (by omega) upper).1
  have band := landing.shift y X L C Set.Subset.rfl (fun _ he ↦ he.1) away clear keep support
  apply Surface.disk band (list (t := pad w t) f i)
  · rw [eq]
    apply nest a b L f q (ring f j) i j (pad w t) _ gap
    · exact fun x ↦ edge _ (landing.exact ▸ Set.mem_range_self x)
    · exact fun _ hx ↦ le_of_eq (Eq.symm hx)
    · intro s is sj
      exact (inner a b H f D i j s low is.le sj).2 (deep.rings s (by omega) (by omega))
    exact fun e he ↦ deep.graded e he.1.1
  · intro z
    refine ⟨belt a b H f (i+z.val+1),⟨_,by omega,by omega,rfl⟩,?_⟩
    rintro _ (⟨e,he,rfl⟩ | ⟨e,he,rfl⟩)
    · exact he.1.2.1
    exact he.1.2.2
  · rw [eq]
    exact tails a b H f D K q j deep.graded (fun x hx ↦ by have := edge x hx; omega)
      bar.apart landing.inj landing.exact connect
  exact Nat.mul_le_mul_right _ (Nat.add_le_add_right size 3)

end GroupOptimization.GeneralDeltaIP.Rings
