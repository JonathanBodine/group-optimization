import GeneralDeltaChallenges.CliqueScalar
import GeneralDeltaIP.GroupLaws.Bump

/-! # Representing one exceptional contact pair

When a bit is missing at one nonzero trace, every other nonzero trace
allows both bits. The exceptional pair is read by a potential and all
remaining contacts permit an arbitrary bit.
-/

namespace GroupOptimization.GeneralDeltaIP.Clique.ScalarChoices

open Matrix Function Relations
open scoped Classical

variable {E M : Type} {X : Space E} {f : Bits E →ₗ[ZMod 2] Bits M}
    {g : Bits E →ₗ[ZMod 2] ZMod 2} {i j p q : M}

theorem pair_dot [Fintype M] (i j : M) (σ : Bits M) :
    pair i j ⬝ᵥ σ = σ i + σ j := by
  rw [pair,add_dotProduct,single_dotProduct,single_dotProduct,one_mul,one_mul]

theorem nonzero (ne : i ≠ j) : pair i j ≠ 0 := by
  have live : i ∈ support (pair i j) := mem_pair.mpr (.inl ⟨rfl,ne⟩)
  exact fun zero ↦ live (congrFun zero i)

theorem outside (ne : i ≠ j) (different : pair i j ≠ pair p q) :
    i ∉ ({p,q} : Set M) ∨ j ∉ ({p,q} : Set M) := by
  by_contra! both
  rcases both with ⟨(rfl|hi),(rfl|hj)⟩
  · exact ne rfl
  · exact different (by rw [show j = q from hj])
  · exact different (by rw [show i = q from hi,pair,pair,add_comm])
  exact ne ((show i = q from hi).trans (show j = q from hj).symm)

theorem ends (ne : i ≠ j) (same : pair i j = pair p q) :
    i ∈ ({p,q} : Set M) ∧ j ∈ ({p,q} : Set M) := by
  have sub : support (pair i j) ⊆ ({p,q} : Set M) := by
    rw [same]
    intro a ha
    exact (mem_pair.mp ha).imp And.left And.left
  exact ⟨sub (mem_pair.mpr (.inl ⟨rfl,ne⟩)),sub (mem_pair.mpr (.inr ⟨rfl,ne⟩))⟩

theorem unique_bit {b c d : ZMod 2}
    (missing : ¬ Carries X f g p q b) (one : Carries X f g p q c)
    (two : Carries X f g p q d) : c = d := by
  have hc : c ≠ b := fun eq ↦ missing (eq ▸ one)
  have hd : d ≠ b := fun eq ↦ missing (eq ▸ two)
  exact (by decide : ∀ a b c : ZMod 2, a ≠ c → b ≠ c → a = b) c d b hc hd

theorem exceptional [Fintype M] {b : ZMod 2}
    (ne : p ≠ q) (missing : ¬ Carries X f g p q b)
    (witness : ∃ x, Pair.Elementary X x ∧ f x = pair p q)
    (other : ∀ i ∈ contacts X f, ∀ j ∈ contacts X f, i ≠ j → pair i j ≠ pair p q →
      ∀ c, Carries X f g i j c) :
    ∃ σ : Bits M, ∀ i ∈ contacts X f, ∀ j ∈ contacts X f, i ≠ j → ∀ c,
      Carries X f g i j c ↔ c = σ i + σ j ∨
        i ∈ contacts X f \ {p,q} ∨ j ∈ contacts X f \ {p,q} := by
  obtain ⟨x,hx,read⟩ := witness
  let σ : Bits M := Pi.single p (g x)
  have cost : σ p + σ q = g x := by simp [σ,Ne.symm ne]
  have known : Carries X f g p q (g x) := ⟨x,hx,read,rfl⟩
  refine ⟨σ,?_⟩
  intro i hi j hj diff c
  by_cases same : pair i j = pair p q
  · have val : σ i + σ j = g x := by rw [← pair_dot,same,pair_dot,cost]
    have hit := ends diff same
    rw [val]
    unfold Carries
    rw [same]
    refine ⟨fun h ↦ .inl (unique_bit missing h known),?_⟩
    rintro (rfl|left|right)
    · exact known
    · exact (left.2 hit.1).elim
    exact (right.2 hit.2).elim
  exact iff_of_true (other i hi j hj diff same c) (.inr
    ((outside diff same).imp (fun out ↦ ⟨hi,out⟩) (fun out ↦ ⟨hj,out⟩)))

end GroupOptimization.GeneralDeltaIP.Clique.ScalarChoices
