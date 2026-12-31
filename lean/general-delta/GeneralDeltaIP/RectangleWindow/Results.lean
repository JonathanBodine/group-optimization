import GeneralDeltaChallenges.RectangleWindow
import GeneralDeltaIP.RectangleAnchor.Results
import GeneralDeltaIP.RectangleNarrow.Results
import GeneralDeltaIP.RectangleSides.Results
import GeneralDeltaIP.RectangleOpposite.Results
import GeneralDeltaIP.RectangleOutside.Results
import GeneralDeltaIP.SectorsSplit.Results
import GeneralDeltaIP.CarveConnected.Results
import GeneralDeltaIP.CarvePage.Results

/-! # The side containing the original rim is the exterior of each rectangle -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Rectangle

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Angular Carve Rooms Sectors

variable {E V F I : Type} {h n m k r i j x y u v : ℕ} {a b : E → V} {H : Set E}
  {A B C D S T Z : Set V} {P : ℕ → ℕ → Set V} {Q : Fin 4 → Set V}
  {c d : E → F} {p : Fin (m+1) → V} {q : Fin (m+1) → F}
  {z : Fin (n+1) → V} {e : Fin (n+1) → E} {t : Bits F}

theorem narrow : Narrow := narrow_of first move

theorem opposite : Opposite := opposite_of outside sides_ok

theorem Fits.inner (fit : Fits k x y u v) (P : ℕ → ℕ → Set V) :
    rect P x y u v ⊆ middle P 0 0 k k := by
  obtain ⟨_,_,_,_,_,_⟩ := fit
  rintro w ⟨i,j,_,_,_,_,h⟩
  exact ⟨i,j,by omega,by omega,by omega,by omega,h⟩

theorem Fits.sub (fit : Fits k x y u v) (P : ℕ → ℕ → Set V) :
    rect P x y u v ⊆ area P k := by
  obtain ⟨_,_,_,_,_,_⟩ := fit
  rintro w ⟨i,j,_,_,_,_,h⟩
  exact ⟨i,j,by omega,by omega,by omega,by omega,h⟩

theorem find : Find := by
  intro E V F _ m k a b H p c d q Z P tab x y u v fit
  obtain ⟨fr,hQ⟩ := sides_ok tab.layout fit
  obtain ⟨n,z,e,circ⟩ := draw fr
  have body := circ.sub.trans (le_of_eq hQ)
  have sub : Set.range z ⊆ rect P x y u v := fun _ h ↦ (body h).1
  have sep := tab.dis.symm.mono_right (sub.trans (fit.sub P))
  obtain ⟨t,A,pg,inZ⟩ := Carve.choose tab.disk tab.ends circ.loop sep
  have split := separate tab.disk pg fr circ (opposite tab.layout fit)
  rcases split with ⟨inside,ext⟩ | ⟨inv,_⟩
  · exact ⟨_,_,fit,body,inside,ext,inZ,⟨n,z,e,t,rfl,pg⟩,Carve.connected pg inZ tab.feeds⟩
  obtain ⟨S,tied,⟨w,hw,hp⟩,⟨v',hv,ha⟩,miss⟩ := tab.anchor
  have small := miss.mono_right (fit.inner P)
  have meet : v' ∈ A := inv ⟨ha,Set.disjoint_left.mp small hv⟩
  have all := (attach pg.row pg.col pg.reg).2.2.1 S tied (small.mono_right sub) ⟨v',hv,meet⟩
  exact (Set.disjoint_left.mp pg.base hp (all hw)).elim

end GroupOptimization.GeneralDeltaIP.Rectangle
