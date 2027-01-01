import GeneralDeltaChallenges.Paper3WallPlacement
import GeneralDeltaIP.Paper3.WallInstall
import GeneralDeltaIP.Paper3.WallLevels

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S3.WallRim

open Relations WallGraph Angular Carve Rooms Sectors Rectangle Scenery
open scoped Classical

variable {E V : Type}

def Disk (a b : E → V) (H : Set E) (U : Set V) (N k : ℕ) :=
  ∀ {I : Type} [Fintype I] (F : Scene I V), Disjoint U F.rim →
    Torso.Agrees F.a F.b F.graph U a b H →
    ∃ S, Torso.WideCut F S k ∧ ∃ n ≥ N, Configured true n (total F) S

def Either [Fintype E] (G : Scene E V) (o : V) (Z : Set V) (N k : ℕ) :=
  WallLevels.Layers G N k ∨
    ∃ U ⊆ Z, Torso.Clean G (Torso.ordinary G o) {o}ᶜ Z U ∧
      Disk Prod.fst Prod.snd (Torso.roads G.a G.b (Torso.ordinary G o) {o}ᶜ Z) U N k

def Clean : Prop :=
  ∀ {E V F : Type} [Fintype E] [Fintype V] [Fintype F] [Nonempty F] {m k N r : ℕ} {a b : E → V} {H : Set E}
    {p : Fin (m+1) → V} {c d : E → F} {q : Fin (m+1) → F} {Z : Set V} {P : ℕ → ℕ → Set V}
    {U R A : Set V} {x y u v : ℕ},
    ArrayData a b H p c d q Z P r →
    Window a b H p c d q Z P r x y u v R A → R ∪ A ⊆ U → 4 ≤ R.ncard →
    x + roomSize N k + 2 ≤ u → y + roomSize N k + 2 ≤ v → WallRim.Disk a b H U N k

theorem cleanFull : Clean := by
  intro E V F _ _ _ _ m k N r a b H p c d q Z P U R A x y u v tab win both large bigX bigY I _ G dis same
  obtain ⟨n,z,e,t,rfl,pg⟩ := win.page
  have sub : A ⊆ U := Set.subset_union_right.trans both
  have len : 2 ≤ n := by
    rw [Set.ncard_range_of_injective pg.row.points,Nat.card_fin] at large
    omega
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
    exact enter sub same win.tied (Set.range_nonempty z)
  obtain ⟨_,_,_,_,hu,hv⟩ := win.fits
  obtain ⟨grid,eq⟩ := move tab.layout (x+1) (y+1) (roomSize N k) (by omega) (by omega)
  have zone : area (shift P (x+1) (y+1)) (roomSize N k) ⊆ A := by
    rw [eq]
    rintro w ⟨i,j,hi,hi',hj,hj',hw⟩
    exact win.inner ⟨i,j,hi,by omega,hj,by omega,hw⟩
  have model : Layout K.a K.b K.graph (shift P (x+1) (y+1)) (roomSize N k) := by
    rw [kb,kc,kg]
    exact transport grid zone sub same
  obtain ⟨i,_,field⟩ := locate (k := size N k) model endpoints access
    (zone.trans Set.subset_union_left) (pg.reg.dis.mono_left zone) wit le_rfl
  have actualRim := actual pg.row len (by rw [closed,Set.union_comm]; exact both)
    pg.reg.dis dis same kb kc tot kg endpoints access
  obtain ⟨R',A',tower,lengths,inn,out⟩ := supplyLarge (N := N) (k := k) field
  obtain ⟨S,wide,placed⟩ :=
    installFull tot kb kc inside (le_of_eq ka) pg.row.points wit tower inn out actualRim lengths
  exact ⟨S,wide,_,by omega,placed⟩

end GroupOptimization.GeneralDeltaIP.Paper.S3.WallRim
