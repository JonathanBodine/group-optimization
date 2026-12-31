import GeneralDeltaIP.FlowEquality.Leaf

/-! # The column ratios are a multiplicative potential off the deletion -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Equality

open Matrix Finset
open scoped Classical

variable {V I U K : Type} [Fintype U] [Field K] {P Q : Matrix U (State V) K}
  {Z : Matrix U U K} {x : State V} {s : K}

private theorem unmixed (ns : s ≠ 0)
    (rule : Rule (space Z) s (P.col x) (P.col (mate x)) (Q.col x) (Q.col (mate x)))
    (free : Independent (space Z) (P.col x) (P.col (mate x))) (no : ¬Mixed P Q Z x) :
    ∃ a : K, Q.col x - a • P.col x ∈ space Z := by
  have inc : Q.col x ∈ space Z ⊔ plane K (P.col x) (P.col (mate x)) := by
    rw [wedgePlane _ _ _ _ _ _ ns rule free]
    exact Submodule.mem_sup_right plane_left
  obtain ⟨u,⟨c,rfl⟩,v,hv,eq⟩ := Submodule.mem_sup.mp inc
  obtain ⟨a,b,rfl⟩ := plane_mem.mp hv
  rw [add_comm,mulVecLin_apply] at eq
  have rep : Representation P Q Z x a b c := ⟨free,eq.symm⟩
  have z : b = 0 := by_contra fun e ↦ no ⟨_,_,_,rep,e⟩
  refine ⟨a,c,?_⟩
  simp [eq.symm,z]

theorem transmission : Transmission := by
  intro V I G _ _ _ w n p f γ τ j s δ basis ns fixed pack sep leaf low
  let P := plain f τ
  let Q := colored f γ τ j s
  let Z := defect f γ τ j s
  obtain ⟨W,sub,dim,mix⟩ := removesMixing f γ τ j s δ basis ns fixed pack low
  obtain ⟨X,size,cut⟩ := planeCut f p _ τ W pack dim
  rw [← plain_eq] at cut
  have sk := defect_skew f γ τ j s
  have laws := edgeSwing f γ τ j s δ basis fixed
  have matchLaw (x : State V) :
      Rule (space Z) s (P.col x) (P.col (mate x)) (Q.col x) (Q.col (mate x)) := by
    obtain ⟨v,d⟩ := x
    have h := laws (.inr v)
    simp only [charge,char_zero,one_smul] at h
    cases d
    · exact h.2.rule sk
    exact h.1.rule sk
  have potential (x : State V) (a : LiveAt f τ X x) (b : LiveAt f τ X (mate x)) :
      ∃ r : Fn V I, Q.col x - r • P.col x ∈ space Z := by
    have h := cut.base a b (z := x) rfl
    exact unmixed ns (matchLaw x) (h.mono sub) (mix x h)
  choose! m ratio using potential
  refine ⟨X,size,m,?_,?_,?_⟩
  · intro x a b
    have h := cut.base a b (z := x) rfl
    exact wedgeProduct _ _ _ _ _ _ (matchLaw x) (h.mono sub)
      _ _ (ratio x a b) (ratio _ b (by rw [mate_twice]; exact a))
  · intro i a b
    have u : LiveAt f τ X (mate (f i).tail) :=
      .step b ⟨i,Or.inr ⟨rfl,rfl⟩⟩ (fun h ↦ a.out (by simpa [mate] using h))
    have v : LiveAt f τ X (f i).head :=
      .step a ⟨i,Or.inl ⟨rfl,rfl⟩⟩ (fun h ↦ b.out (by simpa [mate] using h))
    have pair := (cut (.inl i) a b).mono sub
    refine wedgeProduct _ _ _ _ _ _ ((laws (.inl i)).1.rule sk) pair _ _
      (ratio _ a u) ?_
    have mem := (space Z).smul_mem (char V I j (γ i))
      (ratio _ b (by rw [mate_twice]; exact v))
    rw [smul_sub,smul_smul] at mem
    exact mem
  intro i a b
  have free := (cut.base a b (z := τ i) rfl).mono sub
  have e := ratio _ a b
  have eq : Q.col (τ i) = scale s i.1 • P.col (τ i) := leaf_scale leaf sep γ j s i
  rw [eq,← sub_smul] at e
  exact (sub_eq_zero.mp (by_contra (fun nz ↦ free.left (smul_out nz e)))).symm

end GroupOptimization.GeneralDeltaIP.Flow.Equality
