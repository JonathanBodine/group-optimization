import GeneralDeltaIP.TiersInstall.Results
import GeneralDeltaIP.CarveRestrict.Results
import GeneralDeltaIP.RectangleLocate.Results
import GeneralDeltaIP.RectangleSupply.Results
import GeneralDeltaIP.RectangleTransport.Results
import GeneralDeltaIP.RectangleBelow.Results

/-! # A clean rectangle supplies the disk for every permitted compression -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Rectangle

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Angular Carve Rooms Sectors

variable {E V F I : Type} {h n m k r i j x y u v : ℕ} {a b : E → V} {H : Set E}
  {A B C D S T Z : Set V} {P : ℕ → ℕ → Set V} {Q : Fin 4 → Set V}
  {c d : E → F} {p : Fin (m+1) → V} {q : Fin (m+1) → F}
  {z : Fin (n+1) → V} {e : Fin (n+1) → E} {t : Bits F}

theorem clean_of (tr : Transport) (reach : Enter) (get : Supply) : Clean := by
  intro E V F _ _ _ _ m k N r a b H p c d q Z P U R A x y u v tab win sub bigX bigY I _ G dis same
  obtain ⟨n,z,e,t,rfl,pg⟩ := win.page
  obtain ⟨K,tot,ka,kb,kc,kg,F',fin,live,l,r',o,wit⟩ :=
    Carve.restrict tab.disk pg.row pg.col pg.sep pg.reg sub G dis same
  have inside : K.graph ⊆ G.graph := by
    rw [kg]
    exact fun _ h ↦ h.1
  have sg : fringe a b H A ⊆ complete a b H (closed z A) := by
    obtain ⟨hs,ht,_⟩ := attach pg.row pg.col pg.reg
    exact hs.trans ht
  have endOld (w s : V) (h : w ∈ A) (edge : Adj a b H w s) : s ∈ closed z A := by
    obtain ⟨i,hi,⟨a',b'⟩|⟨a',b'⟩⟩ := edge
    · rw [← b']
      exact (sg ⟨hi,.inl (a'.symm ▸ h)⟩).2.2
    rw [← a']
    exact (sg ⟨hi,.inr (b'.symm ▸ h)⟩).2.1
  have endNew (w s : V) (h : w ∈ A) (edge : Adj G.a G.b G.graph w s) : s ∈ closed z A := by
    by_cases diff : w = s
    · exact .inl (diff ▸ h)
    exact endOld w s h ((same w (sub h) s diff).mp edge)
  have endpoints : vertices K.a K.b K.graph ⊆ closed z A := by
    rw [kb,kc,kg]
    rintro w (⟨i,⟨hi,h|h⟩,rfl⟩|⟨i,⟨hi,h|h⟩,rfl⟩)
    · exact .inl h
    · exact endNew _ _ h ⟨i,hi,.inr ⟨rfl,rfl⟩⟩
    · exact endNew _ _ h ⟨i,hi,.inl ⟨rfl,rfl⟩⟩
    exact .inl h
  have access : Rural.Feeds K.a K.b K.graph (closed z A) (Set.range z) := by
    rw [kb,kc,kg]
    exact reach sub same win.tied (Set.range_nonempty z)
  obtain ⟨_,_,_,_,hu,hv⟩ := win.fits
  obtain ⟨grid,eq⟩ := move tab.layout (x+1) (y+1) (roomSize N k) (by omega) (by omega)
  have zone : area (shift P (x+1) (y+1)) (roomSize N k) ⊆ A := by
    rw [eq]
    rintro w ⟨i,j,hi,hi',hj,hj',hw⟩
    exact win.inner ⟨i,j,hi,by omega,hj,by omega,hw⟩
  have model : Layout K.a K.b K.graph (shift P (x+1) (y+1)) (roomSize N k) := by
    rw [kb,kc,kg]
    exact tr grid zone sub same
  obtain ⟨i,_,field⟩ := locate (k := size N k) model endpoints access
    (zone.trans Set.subset_union_left) (pg.reg.dis.mono_left zone) wit le_rfl
  obtain ⟨R',A',tower,inn,out⟩ := get (N := N) (k := k) field
  exact Tiers.install tot kb kc inside (le_of_eq ka) pg.row.points wit tower (by omega) inn out

theorem supply : Supply := supply_of below

theorem clean : Clean := clean_of transport enter supply

end GroupOptimization.GeneralDeltaIP.Rectangle
