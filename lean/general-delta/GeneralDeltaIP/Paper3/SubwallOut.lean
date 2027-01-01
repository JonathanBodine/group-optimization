import GeneralDeltaIP.Paper3.SubwallIn
import GeneralDeltaChallenges.Paper3RationalSubwall
import GeneralDeltaIP.SignLift.Results
import GeneralDeltaIP.TraceLocal.Relabel

/-!
# Reading the final physical wall on the original edge set
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

namespace Subwall

open Binary Relations Function Saturation Cap Replication
open Module (finrank)
open scoped Classical

variable {E V I J : Type} {U W : Space E} {L : Submodule ℚ (E → ℚ)}
    {S T : Set E} {a b : E → V} {m n r : ℕ}

open WallGraph Interior

open Wall Subdivision

private theorem gain_projection [Fintype E] (L : Submodule ℚ (E → ℚ)) (S : Set E) :
    ∀ i : Fintype S, codimSum (modTwo (project L S)) (project (modTwo L) S) +
      @rho _ i (project L S) ≤ rho L := by
  let j : Fintype S := inferInstance
  intro i
  rw [show i = j from Subsingleton.elim _ _]
  exact gain L S

theorem read [Fintype E] [Fintype I] (L : Submodule ℚ (E → ℚ))
    {f : I → E} (inj : Injective f) :
    codimSum (modTwo (copies L f)) (copies (modTwo L) f) + rho (copies L f) ≤ rho L := by
  let e := Equiv.ofInjective f inj
  have factor {K : Type} [Field K] (H : Submodule K (E → K)) :
      copies H f = copies (project H (Set.range f)) e := by
    rw [copies,copies,project,← Submodule.map_comp]
    rfl
  rw [factor L,factor (modTwo L),rho_copies e.surjective,modTwo_copies e.surjective,
    codimSum_equiv]
  exact gain_projection L (Set.range f) _

theorem read_cost [Fintype E] [Fintype I] {L : Submodule ℚ (E → ℚ)} {f : I → E}
    {W : Space I} {d B : ℕ} (cap : rho L ≤ d) (inj : Injective f)
    (near : distance (copies (modTwo L) f) W ≤ B) : cost (copies L f) W ≤ 2*d+2*B := by
  have := codimSum_triangle (modTwo (copies L f)) (copies (modTwo L) f) W
  have := codimSum_le_twice_distance (copies (modTwo L) f) W
  have := read L inj
  unfold cost
  omega

theorem read_one [Fintype E] [Fintype I] (cap : rho L ≤ 1) {f : I → E} (inj : Injective f) :
    modTwo (copies L f) = copies (modTwo L) f := by
  have := read L inj
  have := rho_pos (copies L f)
  have zero : codimSum (modTwo (copies L f)) (copies (modTwo L) f) = 0 := by omega
  exact (distance_eq_zero_iff _ _).mp (Nat.eq_zero_of_le_zero ((distance_le_codimSum _ _).trans_eq zero))

theorem mapping [Fintype E] [Fintype V]
    (minor : HasMinor (graph a b) (Grid.gradient (2*r+4))) :
    Nonempty (Mapping a b Set.univ (lo r) (hi r)) := by
  obtain ⟨R,G⟩ := grid_model minor
  have sub : Model a b Set.univ (lo r) (hi r) (R ∘ Subtype.val) :=
    ⟨fun i ↦ G.live i.val,fun _ _ v hi hj ↦ Subtype.ext (G.apart _ _ v hi hj),
      fun i ↦ G.tied i.val,fun e ↦ G.crosses e.val⟩
  obtain ⟨simple,thin⟩ := simpleWall r
  obtain ⟨o,C,chosen⟩ := corridors a b Set.univ _ _ _ thin sub
  exact realize a b Set.univ _ _ o C simple chosen

theorem reads_graph (M : Mapping a b Set.univ (lo r) (hi r)) :
    copies (graph a b) M.steps =
      graph (source (lo r) M.d) (target (hi r) M.d) := by
  have value (p : Bits V) :
      Clique.cuts a b p ∘ M.steps =
        Clique.cuts (source (lo r) M.d) (target (hi r) M.d) (p ∘ M.nodes) := by
    funext e
    change p (a (M.steps e)) + p (b (M.steps e)) =
      p (M.nodes (source (lo r) M.d e)) + p (M.nodes (target (hi r) M.d e))
    rcases M.reads e with ⟨l,t⟩|⟨l,t⟩
    · rw [l,t]
    rw [l,t,add_comm]
  ext x
  constructor
  · rintro ⟨_,⟨p,rfl⟩,rfl⟩
    exact ⟨_,(value p).symm⟩
  rintro ⟨q,rfl⟩
  let p := Function.extend M.nodes q 0
  have eq : p ∘ M.nodes = q := funext fun i ↦ M.vertices.extend_apply q 0 i
  exact ⟨_,⟨p,rfl⟩,(value p).trans (by rw [eq])⟩

theorem finish [Fintype E] [Fintype V] (cap : rho L ≤ 1) (exact' : modTwo L = graph a b)
    (M : Mapping a b Set.univ (lo r) (hi r)) :
    ∃ s, copies L M.steps = RationalWall.signed M.d s := by
  apply SignLift.graphic
  · exact (copies_le L M.edges).1.trans cap
  rw [read_one cap M.edges,exact',reads_graph,graph_tension]

theorem lift (full : Extracts (a ∘ (Subtype.val : S → E)) (b ∘ Subtype.val)
    (project L S) r) : Extracts a b L r := by
  obtain ⟨M,s,eq⟩ := full
  let N : Mapping a b Set.univ (lo r) (hi r) :=
    ⟨M.d,M.nodes,Subtype.val ∘ M.steps,M.vertices,Subtype.val_injective.comp M.edges,
      fun _ ↦ Set.mem_univ _,M.reads⟩
  refine ⟨N,s,?_⟩
  rw [copies,project,← Submodule.map_comp] at eq
  exact eq

end Subwall

end GroupOptimization.GeneralDeltaIP.Paper.S3
