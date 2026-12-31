import GeneralDeltaChallenges.CliqueSpanning
import GeneralDeltaIP.GroupLiteral.Basic
import GeneralDeltaIP.PairGeneration.Results
import GeneralDeltaIP.Replication.Read

/-! # Reading the physical coordinates as pairs of free potentials

Determination makes the physical projection of the dual surjective.
After pinning all physical positions except one, an elementary dual
word through that position reads a pair of marks. On the mark space
itself, pair equations identify exactly the coordinates with identical
evaluations.
-/

namespace GroupOptimization.GeneralDeltaIP.Clique

open Matrix Binary Relations Block Wing Function Replication
open scoped Classical

namespace Vertices

variable {E M : Type} [Fintype E] [Fintype M] {B : Relations.Rel E M}

theorem physical (det : Determined B) (u : Bits E) : u ∈ (dual B).map (phys E M) := by
  rw [← dual_dual ((dual B).map (phys E M))]
  refine mem_dual.mpr fun x hx ↦ ?_
  have mem : Sum.elim x (0 : Bits M) ∈ B := by
    rw [← dual_dual B]
    apply mem_dual.mpr
    intro y hy
    have eq := mem_dual.mp hx _ (show phys E M y ∈ (dual B).map (phys E M) from
      ⟨y,hy,rfl⟩)
    simpa [dotProduct,Fintype.sum_sum_type,phys] using eq
  have zero := det _ mem rfl
  have xz : x = 0 := funext fun i ↦ congrFun zero (.inl i)
  rw [xz,zero_dotProduct]

theorem through (det : Determined B) (e : E) :
    ∃ y, Pair.Elementary (dual B) y ∧ phys E M y = Pi.single e 1 := by
  let S : Set (E ⊕ M) := Sum.inl '' ({e}ᶜ : Set E)
  let U := center (dual B) S
  obtain ⟨z,hz,eq⟩ := physical det (Pi.single e 1)
  have mem : z ∈ U := by
    refine mem_center_iff.mpr ⟨hz,?_⟩
    rintro _ ⟨i,hi,rfl⟩
    exact (congrFun eq i).trans (Pi.single_eq_of_ne hi _)
  have hit : ∃ y, Pair.Elementary U y ∧ y (.inl e) ≠ 0 := by
    by_contra! miss
    have sub : U ≤ LinearMap.ker
        (LinearMap.proj (.inl e) : Bits (E ⊕ M) →ₗ[ZMod 2] ZMod 2) :=
      (span_elementary U).trans (Submodule.span_le.mpr fun y hy ↦
        LinearMap.mem_ker.mpr (miss y hy))
    have zero : z (.inl e) = 0 := LinearMap.mem_ker.mp (sub mem)
    have h := (congrFun eq e).symm.trans zero
    simp at h
  obtain ⟨y,hy,nz⟩ := hit
  refine ⟨y,Generation.unpin hy,?_⟩
  funext i
  by_cases ie : i = e
  · subst i
    rw [Pi.single_eq_same]
    exact nz_one nz
  rw [Pi.single_eq_of_ne ie]
  exact (mem_center_iff.mp hy.1).2 _ ⟨i,ie,rfl⟩

theorem split (x y : Bits (E ⊕ M)) :
    x ⬝ᵥ y = phys E M x ⬝ᵥ phys E M y + marks E M x ⬝ᵥ marks E M y := by
  rw [dotProduct,Fintype.sum_sum_type]
  rfl

theorem as_pair [Nonempty M] {z : Bits M} (even : ∑ i, z i = 0) (small : wt z ≤ 2) :
    ∃ a b, z = pair a b := by
  by_cases zero : z = 0
  · obtain ⟨a⟩ := ‹Nonempty M›
    exact ⟨a,a,zero.trans (self_pair _).symm⟩
  obtain ⟨b,hb⟩ := ne_iff.mp zero
  obtain ⟨a,_,eq⟩ := light_pair even small hb
  exact ⟨a,b,eq⟩

end Vertices

theorem allPairs : AllPairs := by
  intro E M _ _ _ B det const gen e
  obtain ⟨y,elem,hy⟩ := Vertices.through det e
  have even : ∑ i, marks E M y i = 0 := by
    have h := mem_dual.mp elem.1 _ const
    simpa [dotProduct,Fintype.sum_sum_type,marks] using h
  obtain ⟨a,b,ab⟩ := Vertices.as_pair even ((pairCriterion _).mp gen _ elem)
  refine ⟨a,b,fun x hx ↦ ?_⟩
  have eq := mem_dual.mp elem.1 x hx
  rw [Vertices.split,hy,ab,pair,dotProduct_add,dotProduct_single,dotProduct_single,
    dotProduct_single,mul_one,mul_one,mul_one] at eq
  exact sum_zero.mp eq

theorem freeVertices : FreeVertices := by
  intro M _ V const gen
  let eval (i : M) (x : V) := x.val i
  choose rep eq using fun f : Set.range eval ↦ f.property
  let p (i : M) := rep ⟨eval i,i,rfl⟩
  refine ⟨p,le_antisymm ?_ ?_⟩
  · intro x hx
    exact mem_copies.mpr ⟨x,Submodule.mem_top,funext fun i ↦
      congrFun (eq ⟨eval i,i,rfl⟩) ⟨x,hx⟩⟩
  rintro _ ⟨x,_,rfl⟩
  rw [← dual_dual V]
  have sub : dual V ≤ LinearMap.ker (dotProductBilin (ZMod 2) (ZMod 2)
      (read (ZMod 2) p x)) := by
    refine gen.trans (Submodule.span_le.mpr ?_)
    rintro y ⟨hy,small⟩
    apply LinearMap.mem_ker.mpr
    change read (ZMod 2) p x ⬝ᵥ y = 0
    by_cases zero : y = 0
    · rw [zero,dotProduct_zero]
    obtain ⟨b,hb⟩ := ne_iff.mp zero
    have even : ∑ i, y i = 0 := by simpa [dotProduct] using mem_dual.mp hy _ const
    obtain ⟨a,_,rfl⟩ := light_pair even small hb
    have same : eval a = eval b := by
      funext z
      have h := mem_dual.mp hy _ z.property
      rw [pair,dotProduct_add,dotProduct_single,dotProduct_single,mul_one,mul_one] at h
      exact sum_zero.mp h
    have ab : p a = p b := congrArg rep (Subtype.ext same)
    rw [pair,dotProduct_add,dotProduct_single,dotProduct_single,read_apply,read_apply,
      ab,double_zero]
  exact mem_dual.mpr fun y hy ↦ (dotProduct_comm _ _).trans (LinearMap.mem_ker.mp (sub hy))

end GroupOptimization.GeneralDeltaIP.Clique
