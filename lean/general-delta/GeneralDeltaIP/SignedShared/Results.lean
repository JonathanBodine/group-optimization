import GeneralDeltaChallenges.SignedCommon
import GeneralDeltaIP.SignedAlt.Results
import GeneralDeltaIP.SignedParallel.Results
import GeneralDeltaIP.SignedNormalize.Results

/-! # A common balanced part of all scalar networks -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Signed

open Finset Function
open scoped Classical

variable {V I : Type} {G H : Net V} {A B S T L R U : Set V}
    {x y z u v : V} {a b c : ZMod 2} {w : Cost V} {d e k n : ℕ}

theorem union_cost [Fintype V] [Fintype I] (X : I → Set V) (d : ℕ)
    (small : ∀ i, (X i).ncard ≤ d) : (⋃ i, X i).ncard ≤ Fintype.card I * d := by
  have count (J : Set I) : (⋃ i ∈ J, X i).ncard ≤ J.ncard * d := by
    induction J, Set.toFinite J using Set.Finite.induction_on with
    | empty => simp
    | @insert i J fresh _ ih =>
      rw [Set.biUnion_insert,Set.ncard_insert_of_notMem fresh,Nat.succ_mul,add_comm (J.ncard * _)]
      exact (Set.ncard_union_le _ _).trans (Nat.add_le_add (small i) ih)
  simpa [Set.ncard_univ,Nat.card_eq_fintype_card] using count Set.univ

theorem shared : Shared := by
  intro a k m ha
  let s := 10*k + 2 + (m + a*(8*k))
  obtain ⟨n,norm⟩ := normalize a s
  refine ⟨n,?_⟩
  intro V _ G H C par full no
  obtain ⟨D,r,p,h,rep⟩ := norm G H C par full
  choose X size B inside q clos bal roots using fun β ↦
    (alternative _ _ _ k (h β) (by rw [Fintype.card_fin]; unfold s; omega)).resolve_left
      (fun e ↦ no β e.unshift)
  let Y := ⋃ β, X β
  let J := ⋂ β, B β
  have cost : Y.ncard ≤ a * (8*k) := by
    simpa using union_cost X (8*k) fun β ↦ (size β).le
  have sub (β) : J ⊆ B β := Set.iInter_subset B β
  have outside : J ⊆ Yᶜ := by
    intro v hv hit
    obtain ⟨β,t⟩ := Set.mem_iUnion.mp hit
    exact inside β (sub β hv) t
  refine ⟨Y,cost,J,outside,?_,?_,?_⟩
  · intro x hx y hy b S path avoid
    apply Set.subset_iInter
    intro β
    have pa := (par β).trans ((H β).parallel_shift (p β))
    exact parallelClosure _ _ pa.symm _ _ (clos β) x (sub β hx) y (sub β hy) _ _ path
      (fun _ mem u ↦ avoid mem (Set.mem_iUnion.mpr ⟨β,u⟩))
  · exact fun β ↦ ⟨_,fun _ u _ v ↦ (bal β).unshift _ (sub β u) _ (sub β v)⟩
  choose i mem part using rep
  have inj : Injective i := by
    intro j l eq
    by_contra ne
    exact Set.disjoint_left.mp ((h ⟨0,ha⟩).apart ne) (part j (mem j)) (part l (eq ▸ mem j))
  have off : (r ⁻¹' Y).ncard ≤ Y.ncard :=
    Set.ncard_le_ncard_of_injOn r (fun _ t ↦ t) (h ⟨0,ha⟩).inj.injOn
  have num := Set.ncard_add_ncard_compl (r ⁻¹' Y)
  rw [Nat.card_fin] at num
  have many : m ≤ (r ⁻¹' Y)ᶜ.ncard := by unfold s at num; omega
  refine many.trans (Set.ncard_le_ncard_of_injOn i ?_ inj.injOn)
  intro j hj
  exact ⟨r j,mem j,Set.mem_iInter.mpr (fun β ↦ roots β _ (fun t ↦ hj (Set.mem_iUnion.mpr ⟨β,t⟩)))⟩

end GroupOptimization.GeneralDeltaIP.Signed
