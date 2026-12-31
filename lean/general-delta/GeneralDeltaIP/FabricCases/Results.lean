import GeneralDeltaChallenges.FabricGraph
import GeneralDeltaIP.FabricLocal.Results
import GeneralDeltaIP.Regularity.Distance

namespace GroupOptimization.GeneralDeltaIP.Fabric

open Finset Matrix Module Binary Replication DisplayTree
open GroupConstrainedIP Assembly StarRefinement Packing
open PortChart (Bin Triple)
open scoped Classical

variable {n b k v : ℕ} {S : SignedTree n b k} {u : Fin b} {p : Bool}

private theorem from_graph (G : StarRefinement.Graph v (S.cols u))
    (span : bag S p u = Subdivision.tension Bin G.tail G.head)
    (inward : p = true → ∀ j f, S.slot u j = .triple f → Signed.Inward G (Set.range f)) :
    network S p u := by
  let V := Option (Fin v)
  let g : (V → Bin) → Local S u :=
    fun x ↦ Subdivision.diff Bin G.tail G.head (x ∘ some)
  have basic (a) : edge fun x ↦ g x a :=
    ⟨some (G.tail a),some (G.head a),fun _ ↦ rfl⟩
  have loop : edge fun _ : V → Bin ↦ 0 := ⟨none,none,fun x ↦ (sub_self _).symm⟩
  refine ⟨V,inferInstance,inferInstance,g,?_,basic,?_⟩
  · intro y
    rw [span]
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨fun i ↦ i.elim 0 x,rfl⟩
    rintro ⟨x,rfl⟩
    exact ⟨x ∘ some,rfl⟩
  intro j i
  cases eq : S.slot u j with
  | empty => exact loop
  | single a =>
    fin_cases i
    · exact basic a
    · exact basic a
    exact loop
  | triple f =>
    cases p with
    | false => exact basic (f i)
    | true =>
      obtain ⟨_,c,_,toCenter,_⟩ := inward rfl j f eq
      have pair (a b : Fin 3) : edge fun x ↦ g x (f a) + g x (f b) := by
        refine ⟨some (G.tail (f a)),some (G.tail (f b)),fun x ↦ ?_⟩
        change x (some (G.head (f a))) - x (some (G.tail (f a))) +
          (x (some (G.head (f b))) - x (some (G.tail (f b)))) = _
        rw [(toCenter _ ⟨a,rfl⟩).1,(toCenter _ ⟨b,rfl⟩).1]
        exact (by decide : ∀ x y z : Bin, x - y + (x - z) = z - y) _ _ _
      fin_cases i
      · exact pair 0 1
      · exact pair 0 2
      exact pair 1 2

theorem casesOfNode : Cases := by
  intro n b k S valid u
  have shape := valid.shape u
  cases d : S.display u with
  | graphic v G =>
    left
    refine from_graph G ?_ (by simp)
    simp [bag,d,cycles,PathTest.incidence_tension]
  | cographic v G =>
    rw [d] at shape
    right
    left
    refine from_graph G ?_ (fun _ ↦ shape.2.2)
    simp [bag,d,cycles]
  | matrix r A =>
    rw [d] at shape
    right
    right
    have space : bag S false u = Binary.rowSpace A := by simp [bag,d,cycles]
    rw [low,space,← (tu_lift shape.1).2,Saturation.finrank_modTwo]
    exact (rank_eq_finrank_span_row (overQ A)).symm.le.trans shape.2.1

end GroupOptimization.GeneralDeltaIP.Fabric
