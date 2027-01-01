import GeneralDeltaIP.AstraWalks.ShrinkPort

/-! # Sums before and after contracting all pairs -/
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Returns
open GeneralDeltaIP.Flow GainGraphs Finset Marks DirectedPaths FenceClosure Orbits
open scoped Classical

variable {V I G : Type} {f : I → Dart V} {γ δ : I → G} {X R : Finset V} {S : Finset I}
  {x y z : State V} {T : Finset (State V)} {i : I} {φ : State V → G}
  {Ω : Finset V → Finset (State V)} {D : Digraph (State V)} {r w n m b p : ℕ}


open Atoms
variable {a d e j : Cell r w} {h : a.Next d} {k : e.Next j} {F : Mosaic D r w}
  {s l q : ℕ} {A B : Set V} {C : Set (Cell r w)}

namespace Cuts
open Trails
variable {P : Type} {o : P} {t : Bool}

namespace Split
variable [Fintype P] {J : Split f P} {S T : Finset (Edge I P)} {d : Edge I P}

omit [Fintype P] in
theorem port_eval (J : Split f P) (p : P) (d : Edge I P) :
    (J.dart d).val (.inr p) =
      (if d = .inr (p,false) then 1 else 0) - (if d = .inr (p,true) then 1 else 0) := by
  rcases d with i | ⟨p',_|_⟩ <;> simp [dart,Dart.val,old,pin,atom,sgn,eq_comm] <;> split <;> simp

omit [Fintype P] in
theorem word_paired (h : Word J.dart S) : paired S := by
  intro p
  have e := congrFun h.2 (.inr p)
  simp only [Finset.sum_apply,port_eval,sum_sub_distrib,sum_ite_eq',Pi.zero_apply] at e
  split at e <;> split at e <;> simp_all

theorem sum_contract {H : Type} [AddCommMonoid H] (h : J.legal S) (p : paired S)
    (g : I → H) (z : Edge I P → H)
    (a : ∀ i, z (.inl i) = g i)
    (b : ∀ o, z (.inr (o,false)) + z (.inr (o,true)) = g (J.pick o)) :
    ∑ d ∈ S, z d = ∑ i ∈ J.shrink S, g i := by
  let R := univ.filter (fun o ↦ Sum.inr (o,false) ∈ S ∧ Sum.inr (o,true) ∈ S)
  let u : I → Edge I P := Sum.inl
  let v (o : P) : Edge I P := .inr (o,false)
  let w (o : P) : Edge I P := .inr (o,true)
  let Q := R.image v ∪ R.image w
  have mem (o : P) : o ∈ R ↔ Sum.inr (o,false) ∈ S := by simp [R,p o]
  have eq : S = S.toLeft.image u ∪ Q := by
    ext d
    rcases d with i | ⟨o,_|_⟩ <;> simp [Q,u,v,w,mem]
    exact (p _).symm
  have sep : Disjoint (S.toLeft.image u) Q := by
    simp [disjoint_left,Q,u,v,w]
  have sep' : Disjoint (R.image v) (R.image w) := by simp [disjoint_left,v,w]
  have sep'' : Disjoint S.toLeft (R.image J.pick) := by
    apply disjoint_left.mpr
    intro i k m
    obtain ⟨o,_,rfl⟩ := mem_image.mp m
    exact h o (by simpa using k)
  change _ = ∑ i ∈ S.toLeft ∪ R.image J.pick, g i
  conv_lhs => rw [eq,sum_union sep,sum_union sep']
  rw [sum_union sep'',sum_image (show Function.Injective u from Sum.inl_injective).injOn,
    sum_image J.pick.injective.injOn,
    sum_image (show Function.Injective v by intro a b h; simpa [v] using h).injOn,
    sum_image (show Function.Injective w by intro a b h; simpa [w] using h).injOn,
    ← sum_add_distrib]
  simp only [u,v,w,a,b]

end Split
end Cuts
end GroupOptimization.GeneralDeltaIP.AstraWalks.Returns
