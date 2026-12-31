import GeneralDeltaChallenges.Fabric
import GeneralDeltaIP.FabricBasic.Results
import GeneralDeltaIP.GridDual.Faces
import GeneralDeltaIP.Binary.Duality
import GeneralDeltaIP.Replication.Read

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Fabric

open Finset Matrix Function
open Binary Replication
open GroupConstrainedIP Assembly StarRefinement Packing
open PortChart (Bin)

private theorem scatter_dot {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]
    (f : I → J) (x : I → Bin) (y : J → Bin) :
    y ⬝ᵥ Grid.Faces.scatter f x = read Bin f y ⬝ᵥ x := by
  rw [Grid.Faces.dot, dotProduct_comm (read Bin f y)]
  rfl

private theorem dual_read {I J : Type} [Fintype I] [Fintype J] (f : I → J) (inj : Injective f)
    (U T : Submodule Bin (J → Bin)) (td : dual T = T ⊓ LinearMap.ker (read Bin f)) :
    dual (copies (U ⊓ T) f) = copies (dual U ⊓ T) f := by
  classical
  have lift (x : I → Bin) : Grid.Faces.scatter f x ∈ T := by
    rw [← dual_dual T]
    refine mem_dual.mpr fun y hy ↦ ?_
    rw [td] at hy
    rw [scatter_dot, LinearMap.mem_ker.mp hy.2, zero_dotProduct]
  have retr (x : I → Bin) : read Bin f (Grid.Faces.scatter f x) = x :=
    funext fun i ↦ Grid.Faces.at_image inj x i
  apply le_antisymm
  · intro x hx
    have mem : Grid.Faces.scatter f x ∈ dual (U ⊓ T) := mem_dual.mpr fun y hy ↦ by
      rw [scatter_dot]
      exact mem_dual.mp hx _ ⟨y,hy,rfl⟩
    rw [dual_inf] at mem
    obtain ⟨a,ha,b,hb,eq⟩ := Submodule.mem_sup.mp mem
    rw [td] at hb
    have he : a = Grid.Faces.scatter f x - b := eq_sub_iff_add_eq.mpr eq
    refine ⟨a,⟨ha,?_⟩,?_⟩
    · rw [he]
      exact T.sub_mem (lift _) hb.1
    rw [he,map_sub,retr,LinearMap.mem_ker.mp hb.2,sub_zero]
  rintro _ ⟨y,⟨hy,ht⟩,rfl⟩
  have mem : Grid.Faces.scatter f (read Bin f y) - y ∈ dual T := by
    rw [td]
    exact ⟨T.sub_mem (lift _) ht,LinearMap.mem_ker.mpr (by rw [map_sub,retr,sub_self])⟩
  apply mem_dual.mpr
  rintro _ ⟨w,⟨hw,hw'⟩,rfl⟩
  have h := mem_dual.mp mem w hw'
  rw [dotProduct_sub,scatter_dot,mem_dual.mp hy _ hw,sub_zero] at h
  exact h

theorem dual_bags {n b k : ℕ} (S : SignedTree n b k) (p : Bool) :
    dual (allBags S p) = allBags S (!p) := by
  classical
  have d (u) : bag S (!p) u = dual (bag S p u) := by cases p <;> simp [bag]
  ext x
  rw [mem_bags]
  constructor
  · intro h u
    rw [d]
    refine mem_dual.mpr fun z hz ↦ ?_
    let f := fun i : Fin (S.cols u) ↦ (⟨u,i⟩ : Site S)
    have inj : Injective f := by intro i j e; simpa [f] using e
    have lifted : Grid.Faces.scatter f z ∈ allBags S p := by
      rw [mem_bags]
      intro v
      by_cases e : u = v
      · subst v
        have eq : atNode S u (Grid.Faces.scatter f z) = z :=
          funext fun i ↦ Grid.Faces.at_image inj z i
        rw [eq]
        exact hz
      have zero : atNode S v (Grid.Faces.scatter f z) = 0 := by
        funext i
        exact Grid.Faces.off_image (f := f) (j := (⟨v,i⟩ : Site S))
          (fun j h ↦ e (congrArg Sigma.fst h)) z
      rw [zero]
      exact Submodule.zero_mem _
    have eq := mem_dual.mp h _ lifted
    rw [dotProduct_comm,scatter_dot,dotProduct_comm] at eq
    exact eq
  intro h
  refine mem_dual.mpr fun y hy ↦ ?_
  rw [dotProduct,Fintype.sum_sigma]
  refine Finset.sum_eq_zero fun u _ ↦ ?_
  have hx := h u
  rw [d] at hx
  exact mem_dual.mp hx _ ((mem_bags.mp hy) u)

theorem projectDualOf (td : TiedDual) : ProjectDual := by
  intro n b k S h p
  unfold joined lanes
  rw [dual_read (location h) (location_injective h) _ _ (td h),dual_bags]

end GroupOptimization.GeneralDeltaIP.Fabric
