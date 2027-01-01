import GeneralDeltaIP.AstraDisk.Wire
import GeneralDeltaChallenges.AstraDiskRural

/-! # A finite rural division carries a genuine ordered disk drawing -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Function Relations WallGraph Paper.S3
open scoped Classical

namespace Village

variable {E V : Type} {a b : E → V} {H : Set E} {p : Fin 4 → V} {t : E → Set V}
    {C U : Set Sphere} {v : Flap.Node V → Sphere} {J : Flag H t → Set Sphere}
    {X Y : Set V} {i j : Flag H t}
open Book
open _root_.GroupOptimization.GeneralDeltaIP.Astra.Disk.Rings

lemma picture [Fintype V] (d : Divides a b H (range p) t)
    (inj : Injective p) (k : Flap.Disk p (t '' H)) :
    ∃ C U v J, Net H t p C U v J := by
  obtain ⟨F,ft,ne,c,l,q,w⟩ := restrict_flags k
  have conn := connected_flags d
  rw [joined_flags d] at conn
  obtain ⟨L,x,h,f⟩ := drawDisk w conn
  obtain ⟨U,s⟩ := cap (m := 3) h f (Sum.inl_injective.comp inj) (by decide)
  exact ⟨_,_,_,_,wire d f s⟩

lemma Field.draw [Fintype V] {A : Set V} (f : Field a b A p)
    (inj : Injective p) (k : Flap.Division a b (insideEdges a b A) p) :
    ∃ t, RuralDivision a b (insideEdges a b A) p t := by
  obtain ⟨t,g,m,n⟩ := k
  exact ⟨t,picture (f.divides t m) inj g,m,n⟩

end Village

end GroupOptimization.GeneralDeltaIP.Astra.Disk
