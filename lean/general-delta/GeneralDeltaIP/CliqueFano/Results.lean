import GeneralDeltaIP.CliqueFano.Bridge
import GeneralDeltaIP.RankError.Chart
import GeneralDeltaIP.Replication.Read

/-! # Seven readings that force the Fano obstruction -/

namespace GroupOptimization.GeneralDeltaIP.Clique

open Matrix Binary

theorem fano : Fano := by
  intro ι _ U a b c p q r x surj sums reg
  let π : Fin 3 ⊕ Fin 4 → ι := Sum.elim ![a,b,c] ![p,q,r,x]
  let R := Replication.copies U π
  have spec (y : Fin 3 ⊕ Fin 4 → ZMod 2) (hy : y ∈ R) :
      y (.inr 0) = y (.inl 0) + y (.inl 1) ∧
      y (.inr 1) = y (.inl 1) + y (.inl 2) ∧
      y (.inr 2) = y (.inl 0) + y (.inl 2) ∧
      y (.inr 3) = y (.inl 0) + y (.inl 1) + y (.inl 2) := by
    obtain ⟨z,hz,rfl⟩ := Replication.mem_copies.mp hy
    exact sums z hz
  have basis : Function.Bijective (fun y : R ↦ y.val ∘ Sum.inl) := by
    constructor
    · intro y z h
      have eq (i : Fin 3) : y.val (.inl i) = z.val (.inl i) := congrFun h i
      obtain ⟨y1,y2,y3,y4⟩ := spec _ y.property
      obtain ⟨z1,z2,z3,z4⟩ := spec _ z.property
      apply Subtype.ext
      funext i
      rcases i with i|i
      · exact eq i
      fin_cases i <;> simp [y1,y2,y3,y4,z1,z2,z3,z4,eq]
    · intro y
      obtain ⟨z,hz,ha,hb,hc⟩ := surj (y 0) (y 1) (y 2)
      refine ⟨⟨_,Replication.mem_copies.mpr ⟨z,hz,rfl⟩⟩,?_⟩
      funext i
      fin_cases i
      · exact ha
      · exact hb
      · exact hc
  obtain ⟨T,tu,one,rows⟩ := RankError.regular_chart Sum.inl (Replication.regular π reg) basis
  refine no_fano_lift (T.submatrix id Sum.inr) (tu.submatrix _ _) ?_
  have pivot (i j : Fin 3) : (T i (.inl j) : ZMod 2) = if i = j then 1 else 0 := by
    have h : T i (.inl j) = if i = j then 1 else 0 := by
      simpa [Matrix.one_apply] using congrFun (congrFun one i) j
    simp [h]
  ext i j
  have mem : (fun t ↦ (T i t : ZMod 2)) ∈ R := by
    change _ ∈ Replication.copies U π
    rw [← rows]
    exact Submodule.subset_span ⟨i,rfl⟩
  obtain ⟨hp,hq,hr,hx⟩ := spec _ mem
  change (T i (.inr j) : ZMod 2) = _
  fin_cases j <;> simp only [Fin.zero_eta, Fin.reduceFinMk, hp,hq,hr,hx,pivot] <;>
    fin_cases i <;> decide

end GroupOptimization.GeneralDeltaIP.Clique
