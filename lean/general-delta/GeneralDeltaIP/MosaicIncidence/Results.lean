import GeneralDeltaChallenges.MosaicEdges
import GeneralDeltaIP.CliqueScalar.Basic
import GeneralDeltaIP.GroupLiteral.Basic

/-! # Reading a binary edge kernel by vertex potentials -/

namespace GroupOptimization.GeneralDeltaIP.Mosaic

open Relations Binary Matrix Function
open scoped Classical

/-- Grounding at the extra vertex gives both ends of a singleton column
and allows the zero column to be a loop. -/
private theorem endpoints {V : Type} [Fintype V] (x : Bits V)
    (small : Nat.card (support x) ≤ 2) :
    ∃ a b : Option V, ∀ y : Bits (Option V),
      x ⬝ᵥ (fun i ↦ y (some i) + y none) = y a + y b := by
  rw [Nat.card_coe_set_eq] at small
  interval_cases size : (support x).ncard
  · have eq : x = 0 := bits_equal (by rw [(Set.ncard_eq_zero).mp size]; simp)
    exact ⟨none,none,fun y ↦ by rw [eq,zero_dotProduct,double_zero]⟩
  · obtain ⟨i,hi⟩ := Set.ncard_eq_one.mp size
    have eq : x = Pi.single i 1 := by
      apply bits_equal
      rw [hi]
      ext j
      by_cases h : j = i <;> simp [h]
    exact ⟨some i,none,fun y ↦ by rw [eq,single_dotProduct,one_mul]⟩
  obtain ⟨i,j,ne,supp⟩ := Set.ncard_eq_two.mp size
  have eq : x = pair i j := bits_equal (supp.trans (support_pair ne).symm)
  refine ⟨some i,some j,fun y ↦ ?_⟩
  rw [eq,pair,add_dotProduct,single_dotProduct,single_dotProduct,one_mul,one_mul,
    add_add_add_comm,double_zero,add_zero]

theorem graphOfIncidence : GraphOfIncidence := by
  rintro E _ U ⟨V,_,g,edges,rfl⟩
  choose a b read using fun e ↦ endpoints _ (edges e)
  refine ⟨Option V,inferInstance,a,b,le_antisymm ?_ ?_⟩
  · intro x hx
    let l := dotProductBilin (ZMod 2) (ZMod 2) x
    have kill (z) (_ : z ∈ (⊤ : Space E)) (zero : g z = 0) : l z = 0 :=
      (dotProduct_comm x z).trans (mem_dual.mp hx z (LinearMap.mem_ker.mpr zero))
    obtain ⟨y,hy⟩ := Clique.Scalar.potential kill
    let p : Bits (Option V) := fun i ↦ i.elim 0 y
    refine ⟨p,?_⟩
    funext e
    change p (a e) + p (b e) = x e
    have eq : x ⬝ᵥ Pi.single e 1 = g (Pi.single e 1) ⬝ᵥ y := hy _ Submodule.mem_top
    rw [dotProduct_single,mul_one] at eq
    rw [← read e p,eq]
    simp [p]
  rintro _ ⟨y,rfl⟩
  let p : Bits V := fun i ↦ y (some i) + y none
  let l := (dotProductBilin (ZMod 2) (ZMod 2) p).comp g
  have kill (z) (_ : z ∈ (⊤ : Space E)) (zero : (LinearMap.id : Bits E →ₗ[ZMod 2] Bits E) z = 0) :
      l z = 0 := by
    change z = 0 at zero
    rw [zero,map_zero]
  obtain ⟨x,hx⟩ := Clique.Scalar.potential kill
  have eq (z) : z ⬝ᵥ x = g z ⬝ᵥ p := (hx z Submodule.mem_top).symm.trans (dotProduct_comm _ _)
  have same : Clique.cuts a b y = x := by
    funext e
    have h := (eq (Pi.single e 1)).trans (read e y)
    rw [single_dotProduct,one_mul] at h
    exact h.symm
  rw [same]
  exact mem_dual.mpr fun z hz ↦ by rw [eq z,LinearMap.mem_ker.mp hz,zero_dotProduct]

end GroupOptimization.GeneralDeltaIP.Mosaic
