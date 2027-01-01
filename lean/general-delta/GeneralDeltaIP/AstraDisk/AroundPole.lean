import GeneralDeltaIP.AstraDisk.GapSides

/-! # Reading off the dual face of each gap from the two adjacent spokes -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Function
open scoped Classical

namespace Rings

variable {E V I B : Type} {n m k : ℕ} {a b : E → V}
    {v : V → Plane} {p : I → V} {t : I → B} {c : B → Plane}
    {u : E → Plane} {J : E × Bool → Set Plane} {A : Set Plane}
    {U W C : Set Sphere} {x : Fin (n+1) → Plane}
    {w : Plane} {Y : Fin (n+1) → Set Plane} {G : Set Sphere → Set Sphere}
    {F : Sphere → Set Sphere} {X : Set Sphere}
    {S : Fin (n+1) → Set Sphere} {L R : Fin (n+1) → Set Plane}

def CycleSides (U : Set Sphere) (L R q : Fin (n+1) → Set Plane) :=
  ∀ i, ({L i,R i} : Set (Set Plane)) = {q i,q ((finRotate _).symm i)} ∧
    ∃ z ∈ finitePart U, z ∈ q i

lemma Wheel.read (h : Wheel U x w Y)
    (meet : ∀ z ∈ finitePart U, z ∈ A ↔ ∃ i, z ∈ Y i)
    (s : ∀ i, ∀ z ∈ Y i \ {w,x i}, sides A z = {L i,R i})
    (bal : ∀ f : Set Plane → ZMod 2, ∑ i, (f (L i) + f (R i)) = 0) :
    ∃ q, CycleSides U L R q := by
  have mid (i) : ∃ y ∈ finitePart U, y ∈ Y i ∧ y ≠ w ∧ sides A y = {L i,R i} := by
    obtain ⟨y,m⟩ := (Arm.openTrace (h.arc i).2).1
    exact ⟨y,h.inside i ⟨m.1,fun a ↦ m.2 (Or.inr a)⟩,m.1,fun e ↦ m.2 (.inl e),s i y m⟩
  by_cases hn : 0 < n
  case neg =>
    obtain rfl : n = 0 := by omega
    have eq : L 0 = R 0 := by
      by_contra ne
      have k := bal (fun S ↦ if S = L 0 then 1 else 0)
      simp [Ne.symm ne] at k
    refine ⟨L,?_⟩
    intro i
    obtain rfl : i = 0 := by omega
    obtain ⟨z,m,_,_,e⟩ := mid 0
    have side : L 0 ∈ sides A z := e.ge (mem_insert ..)
    have op := (h.contacts.circle.isOpen h.contacts.side).preimage OnePoint.continuous_coe
    have k : z ∈ closure (finitePart U ∩ L 0) := op.inter_closure ⟨m,side.2⟩
    obtain ⟨y,_,a,b⟩ := _root_.mem_closure_iff.mp k _ isOpen_univ (mem_univ _)
    exact ⟨by rw [show (finRotate _).symm 0 = (0 : Fin (0+1)) from by omega,eq],y,a,b⟩
  obtain ⟨S,g⟩ := h.gaps hn
  obtain ⟨q,k⟩ := g.faces meet
  refine ⟨q,fun i ↦ ⟨?_,(k i).2.2⟩⟩
  obtain ⟨z,hz,m,ne,e⟩ := mid i
  rw [← e]
  have char (j) : (z : Sphere) ∈ closure (S j) ↔ i = j ∨ i = finRotate _ j := by
    rw [g.rule j _ hz]
    have iff (l) : z ∈ Y l ↔ i = l := by
      refine ⟨fun p ↦ ?_,by rintro rfl; exact m⟩
      by_contra a
      exact ne ((h.sep _ _ a).le ⟨m,p⟩)
    simp [iff,show z ∉ finitePart (S j) from fun t ↦ disjoint_left.mp (g.avoid j i) t m]
  have member (j) (l : i = j ∨ i = finRotate _ j) : q j ∈ sides A z :=
    ⟨(k j).1,closure_mono (k j).2.1
      (OnePoint.isOpenEmbedding_coe.isOpenMap.preimage_closure_subset_closure_preimage
        ((char j).mpr l))⟩
  refine Subset.antisymm ?_ (insert_subset (member _ (.inl rfl))
    (singleton_subset_iff.mpr (member _ (.inr ((finRotate _).apply_symm_apply i).symm))))
  rintro H ⟨⟨p,hp,rfl⟩,c⟩
  let T := {j | faceAt A p = q j}
  have cl : IsClosed (⋃ j ∈ T, closure (finitePart (S j))) :=
    T.toFinite.isClosed_biUnion fun _ _ ↦ isClosed_closure
  have sub : finitePart U ∩ faceAt A p ⊆ ⋃ j ∈ T, closure (finitePart (S j)) := by
    rintro y ⟨hy,r⟩
    obtain ⟨j,b⟩ := mem_iUnion.mp (g.cover hy)
    have ny (l) (a : y ∈ Y l) : False :=
      connectedComponentIn_subset _ _ r ((meet y hy).mpr ⟨l,a⟩)
    have a : y ∈ finitePart (S j) := ((g.rule _ _ hy).mp b).resolve_right (by
      rintro (d|d) <;> exact ny _ d)
    have f := (k j).2.1 a
    obtain ⟨u,_,t⟩ := (k j).1
    rw [t] at f
    exact mem_iUnion₂.mpr ⟨j,(connectedComponentIn_eq r).trans
      ((connectedComponentIn_eq f).symm.trans t.symm),subset_closure a⟩
  have op := (h.contacts.circle.isOpen h.contacts.side).preimage OnePoint.continuous_coe
  obtain ⟨j,t,pj⟩ := mem_iUnion₂.mp (closure_minimal sub cl (op.inter_closure ⟨hz,c⟩))
  have a : (z : Sphere) ∈ closure (S j) := closure_minimal (preimage_mono subset_closure)
    (isClosed_closure.preimage OnePoint.continuous_coe) pj
  rcases (char j).mp a with rfl|d
  · exact .inl t
  exact .inr ((show faceAt A p = q j from t).trans (congrArg q
    ((finRotate _).eq_symm_apply.mpr d.symm)))

end Rings

end GroupOptimization.GeneralDeltaIP.Astra.Disk
