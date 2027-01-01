import GeneralDeltaIP.AstraDisk.Annular
import GeneralDeltaIP.AstraDisk.OneCap
import GeneralDeltaIP.CarveRestrict.Results
import GeneralDeltaIP.CarveOutside.Results
import GeneralDeltaIP.TerraceJoins.Results

/-! # The two polarities of transport, directly from the embedding -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Binary Relations Block PairRepair Interpolation Exterior CyclicTest Paper.S3
open GroupOptimization.GeneralDeltaIP.Astra.Disk.Rings WallGraph
open scoped Classical

lemma OnDisk.witness {E V : Type} [Fintype E] {n : ℕ} {a b : E → V} {p : Fin (n+1) → V}
    {S : Set E} (h : OnDisk a b S p) : Faces.Disk a b S p := by
  obtain ⟨v,u,J,U,g,h,off⟩ := h
  have k : Caps (a ∘ Subtype.val : S → V) (b ∘ Subtype.val) v u J
      (fun _ ↦ U) (single p) := by
    refine ⟨g,fun _ ↦ h,?_,fun _ ↦ off⟩
    exact fun _ _ ne ↦ (ne (Subsingleton.elim ..)).elim
  obtain ⟨F,ft,l,r,q,f,A,d⟩ := k.survey
  have disk : Faces.Disk (a ∘ Subtype.val : S → V) (b ∘ Subtype.val) univ p :=
    ⟨F,ft,⟨q ⟨(),0⟩⟩,l,r,_,d.witness⟩
  exact Carve.relabel disk (fun e m ↦ .inr ⟨⟨e,m⟩,trivial,.inl ⟨rfl,rfl⟩⟩)

theorem embeddedJoin : EmbeddedJoin := by
  intro E I _ _ a b S n p R k disk adjacent support
  obtain ⟨F,_,_,l,r,q,w⟩ := disk.witness
  have order : DiskOrder a b S p := ⟨adjacent,fun A B ↦
    Carve.outside w A (subset_univ _) B (subset_univ _)⟩
  exact ⟨diskJoin a b S n p R k order support,fun h ↦
    vertexJoin a b p S R k support (Terrace.pin _ _ _ h)⟩

theorem embeddedTransport : EmbeddedTransport := by
  refine ⟨boundaryTransport.1,?_,Transport.minorBounds,embeddedJoin⟩
  intro E F I _ _ _ m n T a b p y k shift h
  exact Transport.annularTransfer T a b _ k shift h.finite

end GroupOptimization.GeneralDeltaIP.Astra.Disk
