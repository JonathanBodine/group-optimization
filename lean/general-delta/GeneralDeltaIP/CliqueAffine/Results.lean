import GeneralDeltaChallenges.CliqueAffine
import GeneralDeltaIP.WingChart.Basic

/-! # Affine coordinates for a separating space of vertex potentials -/

namespace GroupOptimization.GeneralDeltaIP.Clique

open Matrix
open scoped Classical

theorem presentPoints : PresentPoints := by
  intro T _ _ V one sep nonempty
  obtain ⟨o⟩ := nonempty
  -- Choose the vertex o as origin, then take coordinate slots for the kernel.
  let W := V ⊓ LinearMap.ker (LinearMap.proj o)
  obtain ⟨P⟩ := Wing.chart_exists W Set.univ
  let p (i : T) (j : P.slots) := P.row j.val i
  have unit (j : P.slots) : p j.val = Pi.single j 1 := by
    funext k
    simp only [p,P.entry k.val k.property j.val j.property,Pi.single_apply,Subtype.ext_iff]
    split_ifs <;> rfl
  have eval_mem (u : P.slots → ZMod 2) : (fun i ↦ u ⬝ᵥ p i) ∈ W := by
    have h : (fun i ↦ u ⬝ᵥ p i) = ∑ j : P.slots, u j • P.row j.val := by
      funext i
      simp [dotProduct,p,Finset.sum_apply]
    rw [h]
    exact W.sum_mem fun j _ ↦ W.smul_mem _ (P.mem j.val j.property)
  have span (x : T → ZMod 2) (hx : x ∈ W) :
      ∃ u : P.slots → ZMod 2, x = fun i ↦ u ⬝ᵥ p i := by
    let u := fun j : P.slots ↦ x j.val
    refine ⟨u,(P.basis x).unique ⟨hx,Set.subset_univ _,fun _ _ ↦ rfl⟩
      ⟨eval_mem u,Set.subset_univ _,?_⟩⟩
    intro i hi
    let j : P.slots := ⟨i,hi.2⟩
    change u ⬝ᵥ p j.val = x i
    rw [unit,dotProduct_single,mul_one]
  -- The constant removed to normalize the potential is exactly its affine offset.
  have affine (x : T → ZMod 2) :
      x ∈ V ↔ ∃ (u : P.slots → ZMod 2) (a : ZMod 2), ∀ i, u ⬝ᵥ p i + a = x i := by
    constructor
    · intro hx
      have h : x - x o • (1 : T → ZMod 2) ∈ W := by
        refine ⟨V.sub_mem hx (V.smul_mem _ one),LinearMap.mem_ker.mpr ?_⟩
        change x o - x o * 1 = 0
        simp
      obtain ⟨u,hu⟩ := span _ h
      refine ⟨u,x o,fun i ↦ ?_⟩
      rw [← congrFun hu i]
      simp
    rintro ⟨u,a,ha⟩
    have he : x = (fun i ↦ u ⬝ᵥ p i) + a • (1 : T → ZMod 2) := by
      funext i
      simp [ha]
    rw [he]
    exact V.add_mem (eval_mem u).1 (V.smul_mem _ one)
  let A : Matrix P.slots (Arc T) (ZMod 2) :=
    of fun j e ↦ p e.val.1 j + p e.val.2 j
  have col (e : Arc T) : A.col e = p e.val.1 + p e.val.2 := rfl
  refine ⟨P.slots,inferInstance,inferInstance,A,p,?_,⟨?_,⟨o,?_⟩,?_,?_⟩,?_⟩
  · intro z
    constructor
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨u,a,ha⟩ := (affine x).mp hx
      refine ⟨u,fun e ↦ ?_⟩
      change x e.val.1 + x e.val.2 = _
      rw [← ha,← ha,col,dotProduct_add,add_add_add_comm,CharTwo.add_self_eq_zero,add_zero]
    rintro ⟨u,hu⟩
    refine ⟨_,(eval_mem u).1,?_⟩
    funext e
    rw [hu,col,dotProduct_add]
    rfl
  · intro i j he
    by_contra ne
    obtain ⟨x,hx,hn⟩ := sep i j ne
    obtain ⟨u,a,ha⟩ := (affine x).mp hx
    exact hn (by rw [← ha,← ha,he])
  · funext j
    exact LinearMap.mem_ker.mp (P.mem j.val j.property).2
  · exact fun j ↦ ⟨j.val,unit j⟩
  · exact fun i k ne ↦ ⟨⟨(i,k),ne⟩,rfl⟩
  · ext t
    simp only [involved,Active,Set.mem_ofPred_eq,affine,Pi.single_apply]

end GroupOptimization.GeneralDeltaIP.Clique
