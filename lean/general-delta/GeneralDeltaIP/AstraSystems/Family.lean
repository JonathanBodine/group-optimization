import GeneralDeltaChallenges.AstraInterface
import GeneralDeltaIP.Sum.Basic

/-! # Lemma 3.3. Factor partition and inherited packing allowance. -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Systems

open Matrix Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open Finset Module Function Binary DisplayTree Shore Terminals Circuits
open Approx
open Replication

variable {n : ℕ}

namespace Bundle

variable {S T : Bundle n} {P Q : Factor n} {out : Fin n → Value}


theorem in_carrier {i : Fin n} : i ∈ P.carrier ↔ ∃ j, P.labels j = i := by
  simp [Factor.carrier]

theorem in_support {i : Fin n} : i ∈ S.support ↔ ∃ P ∈ S, i ∈ P.carrier := mem_biUnion

theorem subset (h : P ∈ S) : P.carrier ⊆ S.support :=
  fun _ hi ↦ in_support.mpr ⟨P,h,hi⟩

structure Good (out : Fin n → Value) (S : Bundle n) : Prop where
  legal : ∀ P ∈ S, P.legal
  disj : ∀ P ∈ S, ∀ Q ∈ S, ∀ i ∈ P.carrier, i ∈ Q.carrier → P = Q
  record : ∀ P ∈ S, ∀ i ∈ P.carrier, out i = P.data

theorem Good.merge (l : Good out S) (r : Good out T) (d : Disjoint S.support T.support) :
    Good out (S ∪ T) ∧ Disjoint S T := by
  have sep {P Q} (a : P ∈ S) (b : Q ∈ T) {i} (u : i ∈ P.carrier) (v : i ∈ Q.carrier) :
      False := disjoint_left.mp d (subset a u) (subset b v)
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro P hp
    exact (mem_union.mp hp).elim (l.legal P) (r.legal P)
  · intro P hp Q hq i u v
    rcases mem_union.mp hp with a | a <;> rcases mem_union.mp hq with b | b
    · exact l.disj _ a _ b _ u v
    · exact (sep a b u v).elim
    · exact (sep b a v u).elim
    exact r.disj _ a _ b _ u v
  · intro P hp
    exact (mem_union.mp hp).elim (l.record P) (r.record P)
  refine disjoint_left.mpr fun P a b ↦ ?_
  have h : P.labels ⟨0,(l.legal P a).1⟩ ∈ P.carrier := in_carrier.mpr ⟨_,rfl⟩
  exact sep a b h h

variable {m : ℕ} {e : Fin m → Fin n}

theorem indices (X : Finset (Fin m)) :
    univ.image (e ∘ X.orderEmbOfFin rfl) = X.image e := by
  ext i
  simp only [mem_image,mem_univ,true_and,Function.comp_apply]
  exact ⟨fun ⟨j,h⟩ ↦ ⟨_,orderEmbOfFin_mem X _ j,h⟩,by
    rintro ⟨j,h,rfl⟩
    exact ⟨(X.orderIsoOfFin rfl).symm ⟨j,h⟩,congrArg e
      (congrArg Subtype.val ((X.orderIsoOfFin rfl).apply_symm_apply _))⟩⟩

theorem copied {I J : Type} (v : I ≃ J) (R : Submodule ℚ (I → ℚ)) (y : J → ℚ) :
    y ∈ copies R v.symm ↔ y ∘ v ∈ R := by
  constructor
  · rintro ⟨x,h,rfl⟩
    change (x ∘ v.symm) ∘ v ∈ R
    simpa [comp_assoc] using h
  intro h
  refine ⟨y ∘ v,h,?_⟩
  change (y ∘ v) ∘ v.symm = y
  simp [comp_assoc]

theorem joined (X : Finset (Fin m)) (U : Rational X.card) (V : Rational Xᶜ.card) (x : Fin n → ℚ) :
    x ∘ e ∈ DisplayTree.assemble X U V ↔
    x ∘ (e ∘ X.orderEmbOfFin rfl) ∈ U ∧ x ∘ (e ∘ Xᶜ.orderEmbOfFin rfl) ∈ V := by
  rw [DisplayTree.assemble,mem_cutSum]
  exact and_congr (copied (X.orderIsoOfFin rfl).toEquiv U (restrictCoords ℚ (↑X) (x ∘ e)))
    (copied (outside X) V (restrictCoords ℚ (↑X : Set (Fin m))ᶜ (x ∘ e)))

theorem gather {R : Rational m} {q : ℕ} (f : Factors out e q R) (ord : StrictMono e) :
    ∃ S : Bundle n, Good out S ∧ S.support = univ.image e ∧ (∑ P ∈ S, P.q) ≤ q ∧
      ∀ x : Fin n → ℚ, x ∘ e ∈ R ↔ ∀ P ∈ S, x ∘ P.labels ∈ polar P.p P.F.space := by
  have void {d : ℕ} (a : Fin d → Fin n) (h : d = 0) (V : Rational d) :
      ∀ x : Fin n → ℚ, x ∘ a ∈ V := by
    subst d
    intro x
    rw [show x ∘ a = 0 from funext fun i ↦ Fin.elim0 i]
    exact zero_mem _
  induction f with
  | @empty e R =>
    refine ⟨∅,by constructor <;> simp,by simp [support],by simp,fun x ↦ by simp [void e rfl R]⟩
  | @one m q e p F _ v _ _ enc =>
    rcases Nat.eq_zero_or_pos m with z | pos
    · refine ⟨∅,by constructor <;> simp,by simp [support,z],by simp,?_⟩
      exact fun x ↦ by simp [void e z _ x]
    let P : Factor n := ⟨m,e,p,F,q⟩
    have h : P.legal := ⟨pos,ord,⟨v.partition,v.privateRows,v.tu,v.exports⟩,v.independent,v.bound⟩
    refine ⟨{P},⟨?_,?_,?_⟩,by simp [support,Factor.carrier,P],by simp [P],?_⟩
    · simpa using h
    · simp
    · intro Q hQ i hi
      obtain rfl := mem_singleton.mp hQ
      obtain ⟨j,rfl⟩ := in_carrier.mp hi
      exact enc j
    simp [P]
  | @sum m a b e X U V _ _ iu iv =>
    obtain ⟨L,l,lx,la,ul⟩ := iu (ord.comp (X.orderEmbOfFin rfl).strictMono)
    obtain ⟨T,r,rx,rb,vr⟩ := iv (ord.comp (Xᶜ.orderEmbOfFin rfl).strictMono)
    rw [indices] at lx rx
    have d : Disjoint L.support T.support := by
      rw [lx,rx]
      refine disjoint_left.mpr fun i hi hj ↦ ?_
      obtain ⟨j,a,rfl⟩ := mem_image.mp hi
      obtain ⟨k,b,e⟩ := mem_image.mp hj
      exact mem_compl.mp b (ord.injective e ▸ a)
    obtain ⟨ok,ds⟩ := l.merge r d
    refine ⟨L ∪ T, ok, ?_, by rw [sum_union ds];exact Nat.add_le_add la rb,?_⟩
    · change (L ∪ T).biUnion _ = _
      rw [union_biUnion,← support,← support,lx,rx,← image_union,sup_compl_eq_top]
      rfl
    intro x
    rw [joined,ul,vr]
    exact ⟨fun h P hP ↦ (mem_union.mp hP).elim (h.1 P) (h.2 P),
      fun h ↦ ⟨fun P a ↦ h P (mem_union_left _ a),fun P a ↦ h P (mem_union_right _ a)⟩⟩

end Bundle

end GroupOptimization.GeneralDeltaIP.Astra.Systems
