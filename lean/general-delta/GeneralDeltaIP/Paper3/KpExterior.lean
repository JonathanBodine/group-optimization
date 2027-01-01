import GeneralDeltaIP.Paper3.KpVertices
import GeneralDeltaIP.Paper3.KpCollapse
import GeneralDeltaIP.PairPresent.Results
import GeneralDeltaIP.CliqueSeamRelation.Words

/-! # Exterior scores on the independent terminal and free vertex coordinates -/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3.Kp

open Matrix Binary Relations Block Clique Function GroupOptimization.GeneralDeltaIP.Flag
open Module (finrank)
open scoped Classical

variable {E T V M C : Type} [Fintype E] [Fintype T] [Fintype V] [Fintype M] [Fintype C]
  {B : Relations.Rel E T} {q : Arc T → E} {L X U : Space E}
  {I J : Set E} {k h r : ℕ}

open PairRepair

variable {t : Fin r → T} {p : Bits E →ₗ[ZMod 2] Bits (Fin r)} {u : T → Bits (Fin r)}

open Terminal

variable {a c : Bits E → T ⊕ V}

def named (V : Type) (u : T → Bits (Fin r)) : T ⊕ V → Bits (Fin r ⊕ V) :=
  Sum.elim ((terminal _ _ ) ∘ u) (fun v ↦ Pi.single (.inr v) 1)

theorem named_read (sc : Scores B t p u) (w : Bits (Fin r ⊕ V)) (z : Bits (E ⊕ T))
    (hz : z ∈ B) (hit : readTerm E t z = phys (Fin r) V w) (i : T ⊕ V) :
    Sum.elim (marks E T z) (marks (Fin r) V w) i = named V u i ⬝ᵥ w := by
  cases i with
  | inl a =>
    change marks E T z a = terminal (Fin r) V (u a) ⬝ᵥ w
    rw [sc.vertex a z hz,hit,Vertices.split]
    change _ = u a ⬝ᵥ phys (Fin r) V w + (0 : Bits V) ⬝ᵥ _
    rw [zero_dotProduct,add_zero]
  | inr v =>
    change w (.inr v) = Pi.single (.inr v) 1 ⬝ᵥ w
    rw [single_dotProduct,one_mul]

theorem exterior_map (sc : Scores B t p u) (seam : Seam U I X a c B) :
    ∃ f : Bits E →ₗ[ZMod 2] Bits (Fin r ⊕ V),
      (∀ y, Pair.Elementary X y → f y = named V u (a y) + named V u (c y)) ∧
      ∀ x z v, z ∈ B → Fits I X a c x z v →
        ∀ y ∈ X, y ⬝ᵥ x = f y ⬝ᵥ Sum.elim (readTerm E t z) v := by
  have lift (w : Bits (Fin r ⊕ V)) : ∃ x : Bits E, ∀ y, Pair.Elementary X y →
      y ⬝ᵥ x = (named V u (a y) + named V u (c y)) ⬝ᵥ w := by
    obtain ⟨z,hz,hit⟩ := sc.basis.onto (phys _ _ w)
    obtain ⟨x,_,test⟩ := seam.extend z hz (marks _ _ w)
    exact ⟨x,fun y hy ↦ by
      rw [test _ hy,named_read sc w z hz hit,named_read sc w z hz hit,add_dotProduct]⟩
  choose x val using fun i ↦ lift (Pi.single i 1)
  let f := traces x
  have eq (y) (hy : Pair.Elementary X y) : f y = named V u (a y) + named V u (c y) := by
    funext i
    exact (val i y hy).trans (dotProduct_single_one _ _)
  refine ⟨f,eq,?_⟩
  intro y z v hz test
  let w := Sum.elim (readTerm E t z) v
  let L := LinearMap.ker (dotLeft y - (dotLeft w).comp f)
  have sub : X ≤ L := by
    apply (span_elementary X).trans (Submodule.span_le.mpr ?_)
    intro s hs
    apply LinearMap.mem_ker.mpr
    change y ⬝ᵥ s - w ⬝ᵥ f s = 0
    rw [sub_eq_zero,dotProduct_comm y,dotProduct_comm w,eq s hs,test.2 s hs,add_dotProduct]
    exact congrArg₂ (· + ·) (named_read sc w z hz rfl (a s)) (named_read sc w z hz rfl (c s))
  intro s hs
  have h : y ⬝ᵥ s - w ⬝ᵥ f s = 0 := LinearMap.mem_ker.mp (sub hs)
  rw [dotProduct_comm,dotProduct_comm (f s)]
  exact sub_eq_zero.mp h

omit [Fintype T] [Fintype V] in
theorem named_bound {W : Space (Fin r)} (j : T → Fin r)
    (good : ∀ a, u a - Pi.single (j a) 1 ∈ W) (i : T ⊕ V) :
    named V u i - Pi.single (Sum.map j id i) 1 ∈ W.map (terminal _ V) := by
  cases i with
  | inl a =>
    refine ⟨_,good a,?_⟩
    rw [map_sub]
    congr 1
    ext (k|v) <;> simp [terminal,Pi.single_apply]
  | inr v =>
    change Pi.single (.inr v) (1 : ZMod 2) - Pi.single (.inr v) 1 ∈ W.map (terminal _ V)
    rw [sub_self]
    exact Submodule.zero_mem _

theorem exterior_repair (pot : Potentials L B q) (sc : Scores B t p u)
    (flag : nonregularity L ≤ k) (size : 2^cliqueBound k*3 < r)
    (seam : Seam U I X a c B) :
    ∃ f g : Bits E →ₗ[ZMod 2] Bits (Fin r ⊕ V),
      Pair.Mapping X g ∧ finrank (ZMod 2) (X.map (f-g)) ≤ 7*cliqueBound k ∧
      ∀ x z v, z ∈ B → Fits I X a c x z v →
        ∀ y ∈ X, y ⬝ᵥ x = f y ⬝ᵥ Sum.elim (readTerm E t z) v := by
  obtain ⟨f,eq,read⟩ := exterior_map sc seam
  obtain ⟨W,j,dim,good⟩ := representatives pot sc flag size
  let s := Sum.map j (id : V → V)
  have : Nonempty (Fin r ⊕ V) := ⟨.inl ⟨0,by omega⟩⟩
  obtain ⟨g,mapping,bound⟩ := correct_pairs (X := X) f (s ∘ a) (s ∘ c)
    (W.map (terminal _ V)) ((Submodule.finrank_map_le _ _).trans dim)
    (fun y hy ↦ by
      rw [eq y hy,pair,add_sub_add_comm]
      convert Submodule.add_mem _ (named_bound j good (a y)) (named_bound j good (c y)) using 1
      ext i
      by_cases h : i = s (a y) <;> by_cases h' : i = s (c y) <;>
        simp only [Function.comp_apply,Pi.add_apply,Pi.sub_apply,Pi.single_apply] <;> split_ifs <;> rfl)
  exact ⟨f,g,mapping,bound,read⟩

end GroupOptimization.GeneralDeltaIP.Paper.S3.Kp
