import GeneralDeltaChallenges.Paper3WallPlacement
import GeneralDeltaIP.Paper3.WallClean
import GeneralDeltaIP.TorsoRoute.Results

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S3.WallRim

open Relations WallGraph Angular Carve Rooms Sectors Rectangle Scenery
open scoped Classical

open LiftGrid Torso

def pitchFull (N k : ℕ) := roomSize N k + 6

def Marked : Prop :=
  ∀ {E V F : Type} [Fintype E] [Fintype V] [Fintype F] [Nonempty F] {G : Scene E V} {o : V} {L Z : Set V} {p : Fin 4 → V}
    {c d : V × V → F} {q : Fin 4 → F} {P : ℕ → ℕ → Set V} {n N k : ℕ},
    Sheet G o L Z p c d q P n → ¬ WallRim.Either G o Z N k → Ground G o L P n (pitchFull N k)

def Config : Prop :=
  ∀ N k : ℕ, ∃ r : ℕ, ∀ {E V : Type} [Fintype E] [Fintype V] [Nontrivial V]
    {G : Scene E V} {o : V} {h : ℕ} {W : Drawing G.a G.b (ordinary G o) h} {p : Fin 4 → V},
    r < h → CompassData G o h W p → ∀ Z, Core G o p Z → WallRim.Either G o Z N k

def Deliver : Prop :=
  ∀ {E V : Type} [Fintype E] [Fintype V] [Nontrivial V]
    (G : Scene E V) (o : V) (p : Fin 4 → V) (Z : Set V) (N k : ℕ), Core G o p Z →
    WallRim.Either G o Z N k →
    ∃ (I : Type) (_ : Fintype I) (F : Scene I V) (S : Set I),
      Device.Compression (total G) (total F) ∧ WideCut F S k ∧
      ∃ (disk : Bool) (n : ℕ), N ≤ n ∧ Configured disk n (total F) S

theorem marked : Marked := by
  intro E V F _ _ _ _ G o L Z p c d q P n N k sh no
  refine ⟨sh.pair.old,sh.rim.low,sh.rim.rim,sh.pair.inside,sh.rim.off,?_,?_⟩
  · intro x y u v fit
    obtain ⟨R,A,w⟩ := Rectangle.find sh.tab fit
    exact stop sh w
  intro x y u v fit hx hy
  obtain ⟨R,A,outer⟩ := Rectangle.find sh.tab fit
  unfold pitchFull at hx hy
  have good : Fits n (x+1) (y+1) (u-1) (v-1) := by
    obtain ⟨_,_,_,_,_,_⟩ := fit
    unfold Fits
    omega
  obtain ⟨T,B,inner⟩ := Rectangle.find sh.tab good
  apply mark sh outer inner
  intro clear
  have good' : Fits n (x+2) (y+2) (u-2) (v-2) := by
    obtain ⟨_,_,_,_,_,_⟩ := fit
    unfold Fits
    omega
  obtain ⟨R',A',len,deep⟩ := findLarge sh.tab good'
  have sub := below sh.tab.layout inner deep (by unfold beneath; omega)
  exact no (Or.inr ⟨B,inner.sub,clear,cleanFull sh.tab deep sub len
    (by omega) (by omega)⟩)

theorem configure : Config := by
  intro N k
  obtain ⟨n,run⟩ := WallLevels.dense N k (pitchFull N k)
  refine ⟨4*n+8,?_⟩
  intro E V _ _ _ G o h W p high data Z core
  obtain ⟨F,fin,live,L,c,d,q,P,sh⟩ := LiftGrid.start data core n high.le
  by_contra no
  exact no (Or.inl (run (marked sh no)))

theorem deliver : Deliver := by
  intro E V finE _ _ G o p Z N k core config
  rcases config with ⟨S,wide,n,big,levels⟩ | ⟨U,sub,clean,disk⟩
  · exact ⟨E,finE,G,S,Device.ordinary (total G),wide,false,n,big,levels⟩
  have inside : vertices G.a G.b (ordinary G o) ⊆ {o}ᶜ := by
    rintro _ (⟨e,he,rfl⟩ | ⟨e,he,rfl⟩)
    · exact he.2.1
    exact he.2.2
  obtain ⟨I,finI,F,comp,rim,agrees⟩ := patch G (ordinary G o) {o}ᶜ Z U
    Set.inter_subset_left inside sub core.small clean
  have dis : Disjoint U F.rim := by
    rw [rim]
    exact clean.1.mono_right Set.subset_union_left
  obtain ⟨S,wide,n,big,placed⟩ := disk F dis agrees
  exact ⟨I,finI,F,S,comp,wide,true,n,big,placed⟩

theorem second (N h : ℕ) :
    ∃ r, ∀ {E : Type} [Fintype E] (U : Relations.Space E), Compass.Displayed (@Spokes) U r →
      ∃ (I : Type) (_ : Fintype I) (W : Relations.Space I) (S : Set I),
        Device.Compression U W ∧ h < Binary.branchWidth (Binary.project W S) ∧
        h < Binary.branchWidth (Binary.project W Sᶜ) ∧
        ∃ (disk : Bool) (n : ℕ), N ≤ n ∧ Configured disk n W S := by
  obtain ⟨r,find⟩ := configure N (6 * h + 1)
  refine ⟨r,?_⟩
  intro E _ U display
  obtain ⟨V,finV,nontriv,G,o,d,W,p,rfl,tall,data⟩ := obtainCompass U r display
  obtain ⟨Z,core⟩ := extract data
  obtain ⟨I,finI,F,S,comp,⟨⟨L,left⟩,⟨R,right⟩⟩,placed⟩ :=
    deliver G o p Z N (6 * h + 1) core (find tall data Z core)
  refine ⟨I,finI,total F,S,comp,?_,?_,placed⟩
  · have := gridWide F S L left
    omega
  have := gridWide F Sᶜ R right
  omega


end GroupOptimization.GeneralDeltaIP.Paper.S3.WallRim
