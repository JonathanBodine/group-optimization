import GeneralDeltaChallenges.CliqueSample
import GeneralDeltaIP.GridBase.Basic
import GeneralDeltaIP.GridPoints.Basic
import GeneralDeltaIP.CliqueReadPair.Results

/-! # Sampling independent terminals while keeping all physical coordinates -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Clique.Sampling

open Relations Module Binary Replication
open scoped Classical

variable {E M : Type} {a : Set M} {B H : Relations.Rel E M} {q : Arc M → E}

def trim (E : Type) {M : Type} (a : Set M) : Bits (E ⊕ M) →ₗ[ZMod 2] Bits (E ⊕ a) :=
  read (ZMod 2) (Sum.map id Subtype.val)

theorem trim_constant (E : Type) (a : Set M) :
    trim E a (Sum.elim (0 : Bits E) (1 : Bits M)) = Sum.elim (0 : Bits E) (1 : Bits a) := by
  funext i
  cases i <;> rfl

theorem trimmed_marks (B : Relations.Rel E M) (a : Set M) :
    (B.map (trim E a)).map (marks E a) = B.map (sample E a) := by
  rw [← Submodule.map_comp]
  rfl

theorem potentials {U : Space E} (pot : Potentials U B q) (a : Set M) :
    ∃ q' : Arc a → E, Potentials U (B.map (trim E a)) q' := by
  let arc (e : Arc a) : Arc M :=
    ⟨(e.val.1.val,e.val.2.val),fun eq ↦ e.property (Subtype.ext eq)⟩
  refine ⟨q ∘ arc,?_,⟨_,pot.constant,trim_constant E a⟩,?_⟩
  · rw [← Submodule.map_comp]
    exact pot.columns
  rintro _ ⟨x,hx,rfl⟩ e
  exact pot.edges x hx (arc e)

theorem basis [Fintype M] (B : Relations.Rel E M) :
    ∃ a : Set M, B.map (sample E a) = ⊤ ∧
      finrank (ZMod 2) (B.map (marks E M)) = a.ncard ∧
      ∀ x ∈ B, sample E a x = 0 → marks E M x = 0 := by
  let V := B.map (marks E M)
  obtain ⟨a,_,rank,ind⟩ := Grid.Maximum.basis V ∅ Set.univ
  rw [Set.empty_union,Set.empty_union,Grid.rank_univ] at rank
  rw [Set.empty_union,Grid.rank_empty,zero_add] at ind
  refine ⟨a,?_,rank.symm.trans ind,?_⟩
  · rw [sample,Submodule.map_comp]
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_pi,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
    exact ind
  have zero : V ⊓ LinearMap.ker (restrictCoords (ZMod 2) a) = ⊥ := by
    have eq := finrank_map_add_finrank_inf_ker V (restrictCoords (ZMod 2) a)
    change finrank (ZMod 2) (V.map (restrictCoords (ZMod 2) a)) = _ at rank
    rw [rank] at eq
    exact Submodule.finrank_eq_zero.mp (Nat.add_eq_left.mp eq)
  intro x hx eq
  exact zero.le ⟨⟨x,hx,rfl⟩,LinearMap.mem_ker.mpr eq⟩

theorem pairs [Fintype E] [Fintype M]
    (det : ∀ x ∈ H, sample E a x = 0 → marks E M x = 0)
    (simple : SimpleWords (H.map (trim E a))) : SamplePairs H a := by
  have eq : insideWords H = insideWords (H.map (trim E a)) := by
    ext w
    rw [mem_insideWords,mem_insideWords]
    constructor
    · rintro cap _ ⟨x,hx,rfl⟩ zero
      exact cap x hx (det x hx zero)
    intro cap x hx zero
    have restrict : sample E a x = 0 := by rw [sample,LinearMap.comp_apply,zero,map_zero]
    exact cap _ ⟨x,hx,rfl⟩ restrict
  intro w elem
  rw [eq] at elem
  obtain ⟨i,j,val⟩ := simple w elem
  exact ⟨i,j,fun x hx ↦ val _ ⟨x,hx,rfl⟩⟩

end GroupOptimization.GeneralDeltaIP.Clique.Sampling
