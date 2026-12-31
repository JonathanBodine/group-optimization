import GeneralDeltaChallenges.FabricView
import GeneralDeltaIP.FabricBasic.Results
import GeneralDeltaIP.Binary.Metric

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Fabric

open Binary Replication DisplayTree
open GroupConstrainedIP Assembly
open PortChart (Bin)

private theorem graphicOf {n b k : ℕ} {S : SignedTree n b k} {u : Fin b}
    {L : Rational n} {p : Bool} {P : Shore.Family n} {h : S.Placement}
    (cap : captures L S p u h P) {U : Submodule Bin (Words S)} (sub : U ≤ joined S p)
    {V : Type} [Fintype V] [Nonempty V] (g : (V → Bin) → Local S u)
    (covers : ∀ y, (∃ w ∈ U, atNode S u w = y) ↔ ∃ x, g x = y)
    (entry : ∀ a, edge fun x ↦ g x a)
    (ports : ∀ j i, edge fun x ↦ sensor (S.slot u j) p (g x) i) :
    Shore.graphic L (copies U (location h)) P := by
  let R (w : Fin n → Bin) (x : V → Bin) :=
    ∃ y ∈ U, y ∘ location h = w ∧ g x = atNode S u y
  refine ⟨V,inferInstance,R,⟨?_,?_,?_⟩⟩
  · intro w
    constructor
    · rintro ⟨y,hy,rfl⟩
      obtain ⟨x,eq⟩ := (covers _).mp ⟨y,hy,rfl⟩
      exact ⟨x,y,hy,rfl,eq⟩
    rintro ⟨x,y,hy,eq,_⟩
    exact ⟨y,hy,eq⟩
  · intro x
    obtain ⟨y,hy,eq⟩ := (covers _).mpr ⟨x,rfl⟩
    exact ⟨_,y,hy,rfl,eq.symm⟩
  intro i f zero
  rcases cap i f zero with kill | ⟨a,point⟩ | ⟨j,l,link⟩
  · obtain ⟨a⟩ := ‹Nonempty V›
    refine ⟨a,a,?_⟩
    rintro _ x ⟨y,hy,rfl,_⟩
    rw [sub_self]
    exact kill y (sub hy)
  · obtain ⟨v,z,diff⟩ := entry a
    refine ⟨v,z,?_⟩
    rintro _ x ⟨y,hy,rfl,eq⟩
    exact (point y (sub hy)).trans ((congrFun eq a).symm.trans (diff x))
  obtain ⟨a,z,diff⟩ := ports j l
  refine ⟨a,z,?_⟩
  rintro _ x ⟨y,hy,rfl,eq⟩
  exact (link y (sub hy)).trans ((congrFun (congrArg (sensor _ p) eq) l).symm.trans (diff x))

theorem graphic : Graphic := by
  rintro n b k S u L p W P h showW cap ⟨V,_,_,g,covers,entry,ports⟩
  rw [← showW h]
  exact graphicOf cap le_rfl g covers entry ports

theorem lowCost : LowCost := by
  intro n b k S u L W P h showW cap small
  let U := joined S false ⊓ LinearMap.ker (atNode S u)
  refine ⟨copies U (location h),?_,?_⟩
  · rw [← showW h, distance_comm]
    apply (distance_map_le U (joined S false) (read Bin (location h))).trans
    rw [distance_of_le (show U ≤ joined S false from inf_le_left)]
    have sub : (joined S false).map (atNode S u) ≤ bag S false u := by
      rintro _ ⟨y,hy,rfl⟩
      exact (mem_joined.mp hy).1 u
    have bound := (Submodule.finrank_mono sub).trans small
    have eq := finrank_map_add_finrank_inf_ker (joined S false) (atNode S u)
    unfold U
    omega
  refine graphicOf cap (show U ≤ joined S false from inf_le_left)
    (fun _ : Unit → Bin ↦ 0) ?_ ?_ ?_
  · intro y
    constructor
    · rintro ⟨w,hw,rfl⟩
      exact ⟨0,(LinearMap.mem_ker.mp hw.2).symm⟩
    rintro ⟨x,rfl⟩
    exact ⟨0,U.zero_mem,map_zero _⟩
  · exact fun a ↦ ⟨(),(),fun x ↦ (sub_self _).symm⟩
  exact fun j i ↦ ⟨(),(),fun x ↦ by simp⟩

end GroupOptimization.GeneralDeltaIP.Fabric
