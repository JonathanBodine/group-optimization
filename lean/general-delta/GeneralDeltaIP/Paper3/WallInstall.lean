import GeneralDeltaChallenges.Paper3WallPlacement
import GeneralDeltaIP.Paper3.WallRimCycle
import GeneralDeltaIP.Paper3.WallRimSizes
import GeneralDeltaIP.Paper3.Configurations

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S3.WallRim

open Relations WallGraph Angular Carve Rooms Sectors Rectangle Scenery
open scoped Classical

open Faces Tiers Function

/-- Choose the input disk, keeping the two square witnesses on opposite sides. -/
theorem installFull {E V F : Type} [Fintype E] [Fintype F] [Fintype V] {m l k : ℕ}
    {G K : Scene E V} {p : Fin (m+1) → V} {c d : E → F} {q : Fin (m+1) → F}
    {R A : ℕ → Set V} (same : total K = total G) (aeq : K.a = G.a) (beq : K.b = G.b)
    (sub : K.graph ⊆ G.graph) (rim' : K.rim ⊆ Set.range p) (inj : Injective p)
    (wit : Witness K.a K.b K.graph p c d q) (stack : Stack K.a K.b K.graph p c d q R A l)
    (inn : Square K.a K.b K.graph (A (l+1)) k)
    (outside : Square K.a K.b K.graph (A (l+1) ∪ R (l+1))ᶜ k) :
    WithRim K p → (∀ i, 0 < i → i ≤ l+1 → 2 ≤ (R i).ncard) →
    ∃ S, Torso.WideCut G S k ∧ Configured true l (total G) S := by
  rintro ⟨J,g,eqK,ja,jb,rim,len,loop,conn,jg,apart⟩ lengths
  obtain ⟨n,y,e,t,eq,pg⟩ := stack.pages (l+1) (by omega) le_rfl
  let S := inside c d K.graph t e
  have sp : split K.a K.b K.graph S (A (l+1)) (R (l+1)) := by
    rw [← eq]
    exact (divide pg).1
  refine ⟨S,?_,⟨V,F,inferInstance,inferInstance,m,n,K,p,c,d,q,R,A,y,e,t,
    same.symm,rim',inj,wit,stack,eq,pg,rfl⟩,?_⟩
  · rw [aeq,beq] at sp inn outside
    exact Tiers.width sub sp inn outside
  refine ⟨V,F,inferInstance,inferInstance,m,n,J,p,g,K.graph,c,d,q,R,A,y,e,t,
    (eqK.trans same).symm,rim,len,loop,conn,jg,apart,?_,?_,lengths,eq,?_,rfl⟩
  · rwa [ja,jb]
  · rwa [ja,jb]
  rwa [ja,jb]

end GroupOptimization.GeneralDeltaIP.Paper.S3.WallRim
