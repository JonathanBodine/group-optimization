import GeneralDeltaChallenges.CliquePinClasses
import GeneralDeltaIP.GroupFresh.Basic

/-! # Paths of identified contacts and the collapse kernel -/

namespace GroupOptimization.GeneralDeltaIP.Clique.Pins

open Relations Block Function Relation
open scoped Classical

variable {E M C : Type} {A : Space E} {P : Set E} {tag : E → C}
    {f : Bits E →ₗ[ZMod 2] Bits M} {i j : M}

theorem reverse (h : ReflTransGen (Identifies A P tag f) i j) :
    ReflTransGen (Identifies A P tag f) j i := by
  induction h with
  | refl => exact .refl
  | tail _ link ih =>
    obtain ⟨c,x,hx,sub,eq⟩ := link
    exact (ReflTransGen.single ⟨c,x,hx,sub,eq.trans (add_comm ..)⟩).trans ih

theorem representatives (A : Space E) (P : Set E) (tag : E → C)
    (f : Bits E →ₗ[ZMod 2] Bits M) :
    ∃ p : M → M, (∀ i, ReflTransGen (Identifies A P tag f) i (p i)) ∧
      ∀ i j, p i = p j ↔ ReflTransGen (Identifies A P tag f) i j := by
  let R := ReflTransGen (Identifies A P tag f)
  let s : Setoid M := ⟨R,⟨fun _ ↦ .refl,reverse,fun h k ↦ h.trans k⟩⟩
  let q : M → Quotient s := Quotient.mk s
  let p := fun a ↦ (q a).out
  have mem (a) : R a (p a) := Quotient.exact (show q a = q (p a) from (q a).out_eq.symm)
  refine ⟨p,mem,fun a b ↦ ⟨fun eq ↦ ?_,fun h ↦ ?_⟩⟩
  · exact (mem a).trans (eq.symm ▸ reverse (mem b))
  exact congrArg Quotient.out (show q a = q b from Quotient.sound h)

theorem loop (a : M) : pair a a = 0 := by
  funext i
  exact CharTwo.add_self_eq_zero ((Pi.single a 1 : Bits M) i)

theorem chain (a b c : M) : pair a b + pair b c = pair a c := by
  have twice : (Pi.single b 1 : Bits M) + Pi.single b 1 = 0 := loop b
  unfold pair
  rw [← add_assoc,add_assoc _ (Pi.single b 1 : Bits M) (Pi.single b 1),twice,add_zero]

theorem trace (h : ReflTransGen (Identifies A P tag f) i j) : pair i j ∈ pinTrace A P f := by
  induction h with
  | refl => rw [loop]; exact Submodule.zero_mem _
  | @tail a b _ link ih =>
    obtain ⟨c,x,hx,sub,eq⟩ := link
    have step : pair a b ∈ pinTrace A P f := by
      refine ⟨x,Wing.mem_center_iff.mpr ⟨hx,?_⟩,eq⟩
      intro e he
      exact by_contra fun nz ↦ he (sub (show e ∈ support x from nz)).1
    rw [← chain i a b]
    exact Submodule.add_mem _ ih step

variable [Fintype M]

/-- A zero collapse is a sum of pairs joining each label to its representative. -/
theorem kernel (p : M → M) (mem : ∀ i, ReflTransGen (Identifies A P tag f) i (p i)) :
    LinearMap.ker (collapse p) ≤ pinTrace A P f := by
  intro x hx
  have zero := LinearMap.mem_ker.mp hx
  have sum : (∑ i, x i • (Pi.single i 1 : Bits M)) = x := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply]
  have total : (∑ i, x i • pair i (p i)) = x := by
    have other := congrArg (collapse p) sum
    simp only [map_sum,map_smul,collapse_single,zero] at other
    simp only [pair,smul_add,Finset.sum_add_distrib,sum,other,add_zero]
  rw [← total]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (trace (mem i))

end GroupOptimization.GeneralDeltaIP.Clique.Pins
