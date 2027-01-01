import GeneralDeltaChallenges.Paper3Configurations
import GeneralDeltaIP.TiersInstall.Results
import GeneralDeltaIP.TerraceJoins.Results
import GeneralDeltaIP.RingsJoins.Results

/-!
# Theorem 3.25 — the common thresholds for disks and levels
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

open Binary Relations Block Clique Function GroupOptimization.GeneralDeltaIP.Flag
open Module (finrank)
open scoped Classical


open Scenery Faces Carve Tiers

/-- Choose the input disk, keeping the two square witnesses on opposite sides. -/
theorem install {E V F : Type} [Fintype E] [Fintype F] [Fintype V] {m l k : ℕ}
    {G K : Scene E V} {p : Fin (m+1) → V} {c d : E → F} {q : Fin (m+1) → F}
    {R A : ℕ → Set V} (same : total K = total G) (aeq : K.a = G.a) (beq : K.b = G.b)
    (sub : K.graph ⊆ G.graph) (rim' : K.rim ⊆ Set.range p) (inj : Injective p)
    (wit : Witness K.a K.b K.graph p c d q) (stack : Stack K.a K.b K.graph p c d q R A l)
    (inn : Square K.a K.b K.graph (A (l+1)) k)
    (outside : Square K.a K.b K.graph (A (l+1) ∪ R (l+1))ᶜ k) :
    ∃ S, Torso.WideCut G S k ∧ Plane l (total G) S := by
  obtain ⟨n,y,e,t,eq,pg⟩ := stack.pages (l+1) (by omega) le_rfl
  let S := inside c d K.graph t e
  have sp : split K.a K.b K.graph S (A (l+1)) (R (l+1)) := by
    rw [← eq]
    exact (divide pg).1
  refine ⟨S,?_,V,F,inferInstance,inferInstance,m,n,K,p,c,d,q,R,A,y,e,t,
    same.symm,rim',inj,wit,stack,eq,pg,rfl⟩
  rw [aeq,beq] at sp inn outside
  exact Tiers.width sub sp inn outside

theorem Plane.placed {E : Type} [Fintype E] {W : Relations.Space E} {S : Set E}
    {l N : ℕ} (plane : Plane l W S) (size : 2*N < l) : Rings.Placed W S N := by
  obtain ⟨V,F,_,_,m,n,K,p,c,d,q,R,A,y,e,t,rfl,rim',inj,wit,stack,eq,pg,rfl⟩ := plane
  obtain ⟨f,hf⟩ := assign stack.chain
  obtain ⟨deep,low⟩ := layers wit inj stack hf eq pg (N+1) (by omega) (by omega)
  exact ⟨V,inferInstance,m,n,N+1,l,K,y,p,(closed y (A (l+1)))ᶜ,f,
    rfl,border pg rim',Carve.order wit pg.row pg.col pg.sep 1,⟨rim',low,deep⟩,by omega,by omega⟩

theorem planeOrLayered : PlaneOrLayered := by
  intro k
  obtain ⟨N,b,disk⟩ := Rings.joins k
  obtain ⟨M,c,levels⟩ := Terrace.joins k
  refine ⟨2*N+M+2,b+c,by omega,?_⟩
  rintro n hn E _ W S (plane|⟨m,rfl,placed⟩) flags
  · obtain ⟨Z,join,h⟩ := disk W S (plane.placed (by omega)) flags
    exact ⟨Z,join,h.imp (fun _ ↦ by omega) (fun _ ↦ by omega)⟩
  obtain ⟨Z,join,h⟩ := levels W S placed (by omega) flags
  exact ⟨Z,join,.inl (by omega)⟩

end GroupOptimization.GeneralDeltaIP.Paper.S3
