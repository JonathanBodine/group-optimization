import GeneralDeltaChallenges.Paper3WallReduction
import GeneralDeltaIP.Paper3.WallCatalog
import GeneralDeltaIP.Paper3.WallRoute
import GeneralDeltaIP.Paper3.WallPanel

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

open Binary Relations Device DeviceClique Function
open scoped Classical

namespace WallReduction

variable {E I J : Type} [Fintype E] [Fintype I] [Fintype J]
    {U : Space E} {T : Space I} {W : Space J} {h m : ℕ}

open Clique Replication

theorem minor {p q : ℕ} (le : p ≤ q) : HasMinor (gradient q) (gradient p) := by
  let v := Fin.castLE le
  have iv : Injective v := fun _ _ eq ↦ Fin.ext (congrArg (Fin.val (n := q)) eq)
  let f : Edge p → Edge q := fun i ↦ ⟨(v i.val.1,v i.val.2),i.property⟩
  have inj : Injective f := fun _ _ eq ↦ Subtype.ext
    ((iv.prodMap iv) (congrArg Subtype.val eq))
  have edge (x : Bits (Fin q)) :
      read (ZMod 2) f (difference q x) = difference p (x ∘ v) := rfl
  have eq : copies (gradient q) f = gradient p := by
    ext z
    constructor
    · rintro ⟨_,⟨x,rfl⟩,rfl⟩
      exact ⟨_,(edge x).symm⟩
    rintro ⟨x,rfl⟩
    have ext : extend v x 0 ∘ v = x := funext (iv.extend_apply x 0)
    exact ⟨_,⟨extend v x 0,rfl⟩,by rw [edge,ext]⟩
  rw [← eq]
  exact (Minor.refl (U := gradient q)).has.read_inj inj

theorem outputs (raw : Compression U T) : branchWidth T ≤ 3 + 3*branchWidth U := by
  obtain ⟨C,_,t,s,Y,f,fr,real,rfl⟩ := normalize _ _ raw
  exact WallWidth.imageWidth fr real

theorem makeRound {Z : Space E} (cost : distance U Z ≤ h)
    (raw : Compression Z T) (wide : 6 + 3*m < branchWidth T) : WideRound U T h m := by
  obtain ⟨I',C,finI,finC,t,u,R,s,g,hs⟩ := raw
  have comp : CompressionOn t Z T := ⟨I',finI,u,R,s,g,hs⟩
  refine ⟨C,finC,t,Z,cost,comp,?_⟩
  intro c
  have := WallWidth.deviceWidth comp c
  omega

def demand (h m : ℕ) := 3 + 3*(6 + 3*m + 2*h)

theorem rounds {V : Space I} {S : Set J} {disk : Bool} {n : ℕ} (first : Step U T h)
    (edit : distance T V ≤ h) (last : Compression V W) (big : m ≤ n)
    (good : Configured disk n W S) (inn : demand h m < branchWidth (project W S))
    (out : demand h m < branchWidth (project W Sᶜ)) :
    ∃ flip, Chosen U flip disk h m := by
  obtain ⟨X,Z,pol,cost,raw⟩ := WallInputs.stepCompress first
  have lower := inn.trans_le (branchWidth_project_le W S)
  have bound := outputs last
  have near := Grid.nearbyWidth V T
  rw [distance_comm] at near
  unfold demand at inn out lower
  have r1 : WideRound X T h m := makeRound cost raw (by omega)
  have r2 : WideRound T W h m := makeRound edit last (by omega)
  obtain ⟨flip,eq⟩ : ∃ flip : Bool, (if flip then dual U else U) = X := by
    rcases pol with rfl|rfl
    · exact ⟨false,rfl⟩
    exact ⟨true,rfl⟩
  refine ⟨flip,I,J,inferInstance,inferInstance,T,W,n,S,?_,r2,big,good,by omega,by omega⟩
  rwa [eq]

theorem uniform : UniformWallReduction := by
  intro p a b
  obtain ⟨h,find⟩ := WallArrange.find (max p 3) a b (le_max_right _ _)
  refine ⟨h,?_⟩
  intro m
  obtain ⟨r,finish⟩ := WallRim.second m (demand h m)
  obtain ⟨n₀,get⟩ := find r
  refine ⟨n₀,?_⟩
  intro n hn E _ U lack given
  have avoid : Lacks (max p 3) U :=
    ⟨fun has ↦ lack.1 (has.trans (minor (le_max_left _ _))),
     fun has ↦ lack.2 (has.trans (minor (le_max_left _ _)))⟩
  obtain ⟨I,_,T,V,first,edit,shown⟩ :=
    Compass.realize (@WallGraph.Spokes) U h r (get n hn U avoid given)
  obtain ⟨J,_,W,S,last,inn,out,disk,k,big,good⟩ := finish V shown
  obtain ⟨flip,ok⟩ := rounds first edit last big good inn out
  exact ⟨flip,disk,ok⟩

end WallReduction
end GroupOptimization.GeneralDeltaIP.Paper.S3
