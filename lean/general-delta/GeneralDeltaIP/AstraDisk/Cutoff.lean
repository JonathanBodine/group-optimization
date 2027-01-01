import GeneralDeltaIP.AstraDisk.Extra

/-! # A common convex neighborhood trims every moving end -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Metric Function
open scoped Classical

variable {E : Type} {a b : E → Plane} {J K T : E → Set Plane} {W P : Set Plane}
    {x y z d : Plane} {S B : Set E} {U V N : Set Sphere} {s : E → Plane}

structure Cutoff (a b : E → Plane) (J : E → Set Plane) (W P : Set Plane) (x y : Plane)
    (U N : Set Sphere) (s : E → Plane) (T : E → Set Plane) : Prop where
  source : Extra a b J W P x y
  dom : PDomain U
  localBox : closure U ⊆ N
  center : (x : Sphere) ∈ U
  empty : shade U ∩ W ⊆ {x}
  edge : ∃ z B, Trim U P x y z B
  moved : ∀ i, a i = x → Trim U (J i) x (b i) (s i) (T i)
  fixed : ∀ i, a i ≠ x → Disjoint (J i) (shade U) ∧ s i = a i ∧ T i = J i

open Topology Filter

lemma Extra.cutoff [Finite E] (g : Extra a b J W P x y)
    (openN : IsOpen N) (sub : OnePoint.some '' P ⊆ N) :
    ∃ U s T, Cutoff a b J W P x y U N s T := by
  let Z := W \ {x}
  have closed : IsClosed Z := g.graph.finite.sdiff.isClosed
  have off : x ∈ Zᶜ := fun h ↦ h.2 rfl
  let A := {z ∈ finitePart N \ Z | (z ∈ P → seg x z ⊆ P) ∧
    ∀ i, z ∈ J i → a i = x ∧ seg x z ⊆ J i}
  have good : A ∈ 𝓝 x := by
    have all : ∀ᶠ z in 𝓝 x, ∀ i, z ∈ J i → a i = x ∧ seg x z ⊆ J i := by
      rw [Filter.eventually_all]
      intro i
      have p : PolySet (J i) := (g.graph.edge i).1
      by_cases e : a i = x
      · filter_upwards [p.germ x] with z hz h
        exact ⟨e,hz h⟩
      filter_upwards [p.compact.isClosed.isOpen_compl.mem_nhds (mt (g.atX i).mp e)] with z h m
      exact (h m).elim
    have xn : x ∈ finitePart N := sub ⟨_,Arm.left g.arc,rfl⟩
    filter_upwards [(finitePart_open openN).mem_nhds xn,closed.isOpen_compl.mem_nhds off,
      g.poly.germ x,all] with z n k p h
    exact ⟨⟨n,k⟩,p,h⟩
  obtain ⟨U,h,c,inc,conv⟩ := smallConvex good
  have loc : shade U ⊆ A := fun _ m ↦ OnePoint.coe_injective.mem_set_image.mp (inc m)
  have empty : shade U ∩ W ⊆ {x} :=
    fun _ m ↦ by_contra fun no ↦ (loc m.1).1.2 ⟨m.2,no⟩
  have edge := g.arc.trim g.poly h conv c (fun m ↦ g.ne.symm (empty ⟨m,g.right⟩))
    (fun z hz ↦ (loc hz.2).2.1 hz.1)
  have each : ∀ i, ∃ z B, (a i = x → Trim U (J i) x (b i) z B) ∧
      (a i ≠ x → Disjoint (J i) (shade U) ∧ z = a i ∧ B = J i) := by
    intro i
    by_cases eq : a i = x
    · obtain ⟨p,arc⟩ := g.graph.edge i
      rw [eq] at arc
      obtain ⟨z,B,b⟩ := Arm.trim arc p h conv c
        (fun m ↦ (g.fixed i).1 (empty ⟨m,g.graph.last i⟩))
        (fun _ m ↦ ((loc m.2).2.2 i m.1).2)
      exact ⟨z,B,fun _ ↦ b,fun n ↦ (n eq).elim⟩
    exact ⟨a i,J i,fun e ↦ (eq e).elim,fun _ ↦ ⟨Set.disjoint_left.mpr
      (fun z m u ↦ eq (((loc u).2.2 i m).1)),rfl,rfl⟩⟩
  choose s T k using each
  refine ⟨U,s,T,g,h,?_,c,empty,edge,fun i ↦ (k i).1,fun i ↦ (k i).2⟩
  rintro z hz
  obtain ⟨w,m,rfl⟩ := inc hz
  exact m.1.1

end GroupOptimization.GeneralDeltaIP.Astra.Disk
