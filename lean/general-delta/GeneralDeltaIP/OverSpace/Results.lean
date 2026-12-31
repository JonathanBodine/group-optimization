import GeneralDeltaChallenges.OverSpace
import GeneralDeltaIP.DisplayTransfer.Build
import GeneralDeltaIP.DisplayFactor.Results
import GeneralDeltaIP.RegularPricing.Uniform
import GeneralDeltaIP.BranchCode.Results

/-! # Pricing by branching up to an encoded superspace

After complementing the input rows, the joint space is already the comparison
space. The panel therefore has no gain equations. Its branch calls preserve
the original group and use the same bound on group order.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Gain

open Matrix GroupSFM.Machine GroupConstrainedIP Certificates Cap TrimodularIP.Margin Comparison
open scoped Classical

namespace OverSpace

theorem optimal {J : Task} (hr : J.r = 0) (I : Box J.n) (c : Fin J.n → ℤ) (out : Value) :
    (DisplayFactor.base J J.L).optimal I c out ↔ J.optimal I c out := by
  have feasible (x : Fin J.n → ℤ) :
      (DisplayFactor.base J J.L).feasible I x ↔ J.fiber.Exact I x := by
    have empty : J.W *ᵥ x = J.t := by
      funext i
      exact Fin.elim0 (i.cast hr)
    exact and_congr_right fun _ ↦ and_congr_right fun _ ↦
      ⟨fun h ↦ ⟨h, empty⟩, And.left⟩
  simp only [Base.optimal, Task.optimal, ← feasible]
  exact Iff.rfl

theorem emptyExact {E : Encoding} {C g : ℕ} (price : BasePricingAt E C g) :
    UniformExact (fun J ↦ J.r = 0 ∧ Displayed E C g J) := by
  apply uniformExact_of_families
  intro Ω J h
  let Ξ := Σ i, Box (J i).n × (Fin (J i).n → ℤ)
  let K := fun i : Ξ ↦ J i.1
  let I := fun i : Ξ ↦ i.2.1
  let c := fun i : Ξ ↦ i.2.2
  let A := fun i ↦ DisplayFactor.base (K i) (K i).L
  let src := fun i ↦ (K i).query (I i) (c i)
  have arg : Binary src src := Binary.arg _ _
  have code := DisplayFactor.encode (J := K) (I := I) (c := c) (L := fun i ↦ (K i).L)
    arg arg.fst.snd.snd.snd.fst
  obtain ⟨q,d,e,run⟩ := price
  have ready (i : Ξ) : (A i).Ready E C g :=
    ⟨(h i.1).2.full, (h i.1).2.cap, (h i.1).2.order, (h i.1).2.display⟩
  have solve : Procedure (fun i ↦ (A i).input (I i) (c i))
      (fun i ↦ (A i).optimal (I i) (c i)) :=
    ⟨q,d,e,fun i ↦ run _ (ready i) (I i) (c i)⟩
  have exactCall : Procedure src (fun i ↦ (K i).optimal (I i) (c i)) :=
    (solve.pre code).mono fun i out ↦ (optimal (h i.1).1 (I i) (c i) out).mp
  obtain ⟨p,s,t,answer⟩ := exactCall
  exact ⟨p,s,t,fun i B v ↦ answer ⟨i,B,v⟩⟩

theorem emptyAdditional {n h : ℕ} (T : Matrix (Fin h) (Fin n) ℤ)
    (full : LinearIndependent ℚ (overQ T).row) :
    Additional T T (0 : Matrix (Fin 0) (Fin n) ℤ) := by
  have eq : stack T (0 : Matrix (Fin 0) (Fin n) ℤ) = T := by
    ext i j
    exact congrFun (Fin.append_left T (0 : Matrix (Fin 0) (Fin n) ℤ) i) j
  refine ⟨⟨Fin.elim0, by ext i; exact Fin.elim0 i⟩, ?_, ?_⟩
  · rwa [eq]
  · rw [eq,sup_idem]

end OverSpace

theorem overTransfer : OverTransfer := by
  intro E C D g k _ _ base
  obtain ⟨q,d,e,run⟩ := panelTransfer _ k (maxEntry D) 0 (OverSpace.emptyExact base)
  by_contra bad
  let A := ICode × ℕ × ℕ
  have failure (u : A) : ∃ (F : Comparison) (z : Value),
      F.Close (fun n X z ↦ rho X ≤ C ∧ E n X z) D g k z ∧ rowSpace F.H ≤ rowSpace F.T ∧
      ∃ (I : Box F.n) (c : Fin F.n → ℤ),
        ¬ Runs u.1 u.2.1 u.2.2 (cost (F.encoded z I c)) (F.encoded z I c) (F.optimal I c) := by
    by_contra h
    exact bad ⟨u.1,u.2.1,u.2.2,fun F z hf le I c ↦ not_not.mp fun hv ↦ h ⟨F,z,hf,le,I,c,hv⟩⟩
  choose F z h le I c hn using failure
  let src := fun i ↦ (F i).encoded (z i) (I i) (c i)
  have arg : Binary src src := Binary.arg _ _
  have seed := arg.fst.fst
  have H := arg.fst.snd.fst.fst
  have T := arg.fst.snd.snd.fst
  have dim := Act.len arg.fst.snd.snd.snd.snd.snd
  obtain ⟨U,uc,hU⟩ := chartCode D seed dim T (fun i ↦ (h i).basis) (fun i ↦ (h i).small)
  obtain ⟨j,P,pc,hp⟩ := complementCode seed H uc (fun i ↦ (h i).full)
  let W := fun i ↦ (0 : Matrix (Fin 0) (Fin (F i).n) ℤ)
  have wc : Binary src (fun i ↦ .integerMatrix (W i)) := by
    refine Binary.map seed dim fun env n ↦ (Run.zero env).vec fun _ l _ ↦ ?_
    exact (n.pull l).vector fun d _ _ ↦ (Run.zero d).castQ
  have code := packDisplay (F := F) (z := z) (I := I) (c := c) (P := P) (W := W) arg pc wc
  have valid (i) : ((F i).package (z i) (P i) (W i)).Valid k (maxEntry D) :=
    (h i).valid (hU i).1 (hU i).2.1 (hp i) (sup_eq_right.mpr (le i)).symm
      (OverSpace.emptyAdditional _ (h i).basis)
  have call : Procedure (fun i ↦ ((F i).package (z i) (P i) (W i)).input (I i) (c i))
      (fun i ↦ (F i).optimal (I i) (c i)) := by
    refine ⟨q,d,e,fun i ↦ run _ ⟨valid i, fun a ↦ Fin.elim0 a, fun _ _ _ ↦ ?_⟩ (I i) (c i)⟩
    exact ⟨rfl,(h i).basis,(h i).display.1,(h i).order,(h i).display.2⟩
  obtain ⟨p,s,t,answer⟩ := call.pre code
  exact hn (p,s,t) (answer (p,s,t))

end GroupOptimization.GeneralDeltaIP.Gain
