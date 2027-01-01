import GeneralDeltaIP.Paper6.PotentialCover
import GeneralDeltaIP.Paper6.StableStrong

/-! # Simultaneously covering every query in one rounding cube -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Potential

open Finset Matrix Stable Stable.Box
open Stable.Clause (Literal)
open GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

open Clause
open private lift_set from GeneralDeltaIP.ClausePricing.Correct

variable {n g d : ℕ} {H : Type} [AddCommGroup H]
  {w t x : Fin n → ℤ} {C : Stable.Box.System (Fin n)}

abbrev Candidates (n : ℕ) := List (Stable.Box.Result n)

def read (t : Fin n → ℤ) (S : Finset (Fin (points n).n)) : Stable.Box.Result n :=
  let Y := pushSet (points n) S
  ⟨Complete Y,Stable.Box.choose t (Clause.read Y)⟩

def Includes (g d : ℕ) (C : Stable.Box.System (Fin n)) (w t : Fin n → ℤ)
    (X : Candidates n) : Prop :=
  (∀ a ∈ X, a.ok → holds C a.x) ∧
    ∀ {H : Type} [AddCommGroup H] [Fintype H] (f : (Fin n → ℤ) → H),
      Fintype.card H ≤ g → Local d f →
      ∀ x, holds C x → (∀ i, |t i - 2 * x i| ≤ 1) →
        ∃ a ∈ X, a.ok ∧ f a.x = f x ∧ w ⬝ᵥ x ≤ w ⬝ᵥ a.x

theorem readDegree {f : (Fin n → ℤ) → H} (h : Local d f) (t : Fin n → ℤ) :
    PolyHit.Degree d (fun S ↦ f (read t S).x) := by
  let u := fun S : Finset (Fin (points n).n) ↦
    univ.filter fun i ↦ Sum.inl i ∈ pushSet (points n) S
  have unary : PolyHit.UnaryMap u := by
    intro i
    let e := (points n).e.symm (Sum.inl i)
    refine ⟨{e},by simp,fun X Y he ↦ ?_⟩
    have eq (Z : Finset (Fin (points n).n)) : i ∈ u Z ↔ e ∈ Z := by
      simp only [u,mem_filter,mem_univ,true_and]
      simpa [e] using in_pushSet (L := points n) (x := e) (S := Z)
    exact (eq X).trans ((he e (mem_singleton_self _)).trans (eq Y).symm)
  have eq : (fun S ↦ f (read t S).x) =
      fun S ↦ f (patch (Stable.Box.floor t) (Stable.Box.floor t + 1) (u S)) := by
    funext S
    apply congrArg f
    ext i
    by_cases h : Sum.inl i ∈ pushSet (points n) S <;>
      simp [read,Stable.Box.choose,Clause.read,option,patch,u,h]
  rw [eq]
  exact PolyHit.substitution (h _ _) unary

theorem translated {S : Finset (Fin (points n).n)}
    (inc : S ⊆ domain (rounding C t)) (ind : Stable.Independent (numbered (rounding C t)) S) :
    pushSet (points n) S ⊆ active (rounding C t) ∧
      Stable.Independent (Clause.graph (rounding C t)) (pushSet (points n) S) := by
  refine ⟨?_,pushIndependent.mpr ind⟩
  intro y hy
  obtain ⟨j,hj,rfl⟩ := mem_map.mp hy
  exact mem_indexSet.mp (inc hj)

theorem round {X : Shelf.Sets (points n).n}
    (hit : Shelf.Includes g d (numbered (rounding C t)) (domain (rounding C t))
      (prices w) (fun _ ↦ True) X)
    (valid : ∀ S ∈ X, S ⊆ domain (rounding C t) ∧ Stable.Independent (numbered (rounding C t)) S) :
    Includes g d C w t (X.map (read t)) := by
  constructor
  · intro a ha ok
    obtain ⟨S,m,rfl⟩ := List.mem_map.mp ha
    obtain ⟨inc,ind⟩ := translated (valid S m).1 (valid S m).2
    obtain ⟨_,all,_⟩ := bonus _ w w _ ind
    apply ((roundingExact C t _).mp _).1
    apply (equivalence _ _).mpr
    rw [← all ok]
    exact ⟨inc,ind⟩
  intro H add fin f small loc x hx nearx
  obtain ⟨b,rfl,hb⟩ := Stable.Box.near x t nearx
  let A := rounding C t
  let G := numbered A
  let U := domain A
  let W := prices w
  let l := fun S ↦ f (read t S).x
  let T := indexSet (points n) (select b)
  let R := U.powerset.filter fun S ↦ Stable.Independent G S ∧ l S = l T
  have mem (S) : S ∈ R ↔ S ⊆ U ∧ Stable.Independent G S ∧ l S = l T := by
    simp only [R,mem_filter,mem_powerset]
  have feasible := (equivalence A b).mp ((roundingExact C t b).mpr ⟨hx,hb⟩)
  have good : T ∈ R := by
    refine (mem T).mpr ⟨fun j hj ↦ mem_indexSet.mpr (feasible.1 (mem_indexSet.mp hj)),?_,rfl⟩
    have p : Stable.Independent (Clause.graph A) (pushSet (points n) T) := by
      rw [lift_set]
      exact feasible.2
    exact pushIndependent.mp p
  obtain ⟨S,hS,best⟩ := exists_max_image R (fun S ↦ ∑ j ∈ S, Stable.tilt W j) ⟨T,good⟩
  obtain ⟨inc,ind,eq⟩ := (mem S).mp hS
  have win : Stable.Polynomial.wins G U (Stable.tilt W) l S :=
    ⟨inc,ind,fun Y ys yi ye ↦ best Y ((mem Y).mpr ⟨ys,yi,ye.trans eq⟩)⟩
  have out := hit l S small (readDegree loc t) win trivial
  have cmp : ∑ i ∈ T, W i ≤ ∑ i ∈ S, W i :=
    le_of_not_gt fun gt ↦ (best T good).not_gt ((perturbWeights W S T).2 gt)
  have le : ∑ u ∈ select b, reward w u ≤ ∑ u ∈ pushSet (points n) S, reward w u := by
    have e := pushSum (L := points n) (reward w) T
    rw [lift_set] at e
    rw [e,pushSum]
    exact cmp
  obtain ⟨full,better⟩ := (bonus A w w _ (translated inc ind).2).2.2 b le
  refine ⟨read t S,List.mem_map.mpr ⟨S,out,rfl⟩,full,eq.trans ?_,?_⟩
  · simp only [l,T,read,lift_set,read_select]
  change w ⬝ᵥ Stable.Box.choose t b ≤ w ⬝ᵥ Stable.Box.choose t _
  rw [profit_choose,profit_choose]
  exact add_le_add_right better _

end GroupOptimization.GeneralDeltaIP.Paper.S6.Potential
