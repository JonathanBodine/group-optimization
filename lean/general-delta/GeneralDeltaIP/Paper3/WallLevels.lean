import GeneralDeltaChallenges.Paper3WallPlacement
import GeneralDeltaIP.Paper3.WallFence
import GeneralDeltaIP.BlocksSetup.Results

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S3.WallLevels

open WallGraph Scenery Rooms Terrace Fences
open scoped Classical

variable {E V : Type} {G : Scene E V} {o : V} {f : V → ℕ} {l : ℕ}

theorem interface {B : Set V} (top : f o = l)
    (enter : ∀ x y, f x < l → l ≤ f y → y ∈ ({o}ᶜ : Set V) →
      Adj G.a G.b (Torso.ordinary G o) x y → y ∈ B) :
    common G (high G f l) o ⊆ B := by
  rintro y ⟨⟨inside,outside⟩,ne⟩
  have up : l ≤ f y := by
    rcases inside with ⟨e,h,rfl⟩|⟨e,h,rfl⟩
    · exact h.2.1
    exact h.2.2
  have avoid (x) (low : f x < l) : x ∈ ({o}ᶜ : Set V) := by
    rintro rfl
    omega
  rcases outside with ⟨e,⟨h,lo⟩,rfl⟩|⟨e,⟨h,lo⟩,rfl⟩
  · have low : f (G.b e) < l := lt_of_not_ge (fun bad ↦ lo ⟨h,up,bad⟩)
    exact enter _ _ low up ne ⟨e,⟨h,ne,avoid _ low⟩,.inr ⟨rfl,rfl⟩⟩
  have low : f (G.a e) < l := lt_of_not_ge (fun bad ↦ lo ⟨h,bad,up⟩)
  exact enter _ _ low up ne ⟨e,⟨h,avoid _ low,ne⟩,.inl ⟨rfl,rfl⟩⟩

def Layers [Fintype E] (G : Scene E V) (N k : ℕ) :=
  ∃ S, Torso.WideCut G S k ∧ ∃ n ≥ N, Configured false n (total G) S

theorem place [Fintype E] [Fintype V] {n k N : ℕ}
    {P : ℕ → ℕ → Set V} {X : Set V} {R : ℕ → Set V}
    (cfg : Setup G o X R P n k) (big : N ≤ n) : Layers G N k := by
  have ends : vertices G.a G.b (Torso.ordinary G o) ⊆ {o}ᶜ := by
    rintro _ (⟨i,hi,rfl⟩|⟨i,hi,rfl⟩)
    · exact hi.2.1
    exact hi.2.2
  obtain ⟨f,lev,bounded,atR,enter⟩ := assignFull cfg.chain (by omega) ends
  have grid : Tiers.Square G.a G.b (Torso.ordinary G o) (area P n) k := by
    apply Tiers.transfer (Rooms.square cfg.grid 0 0 k (by simpa using cfg.size) (by simpa using cfg.size))
    · rintro v ⟨i,j,_,hi,_,hj,hv⟩
      have sz := cfg.size
      exact ⟨i,j,by omega,by omega,by omega,by omega,hv⟩
    exact fun _ _ _ _ _ ↦ id
  obtain ⟨j,p,cut,roots⟩ := shore lev
  obtain ⟨model,sub⟩ := pin cfg.grid cfg.chain.high cfg.top
  obtain ⟨t,D,paths,top⟩ := cfg.routes
  obtain ⟨route,rows,outer,touch⟩ := openPart lev (Set.range t)
  let H := avoid G.a G.b (Torso.ordinary G o) (area P n) (Set.range t)
  let S := high G f (3*(n+1))
  have layer : Terrace.Layered G S p H {o}ᶜ f o t (pinned P o) := by
    refine ⟨fun e he ↦ he.1.1,by simp,route,rows,⟨?_,roots,fun i hi ↦ outer i hi.1⟩,
      fun e he ↦ he.2,model,rfl,top,?_,?_,last lev cfg.chain.high paths⟩
    · intro w hw
      rcases cfg.rim hw with ho|h
      · exact Or.inl ho
      exact Or.inr ⟨cfg.chain.low h,lev.start w h⟩
    · intro i w hw
      rcases sub (Set.mem_iUnion.mpr ⟨i,hw⟩) with eq|h
      · subst w
        exact le_of_eq (lev.off _ (by simp)).symm
      exact le_of_eq (lev.endAt w h).symm
    exact fun w hw ↦ touch ⟨hw.1,sub hw.2⟩


  let B := R (3*(n+1))
  obtain ⟨ordinary,_,tied⟩ := cfg.chain.body _ (by omega) le_rfl
  have connected : Tied G.a G.b S B := keepTied tied
    (fun _ he ha hb ↦ ⟨he.1,(atR _ ha).ge,(atR _ hb).ge⟩)
  refine ⟨S,wide lev (by omega) cfg.width grid,n+1,by omega,
    ⟨n,rfl,V,inferInstance,j,G,p,_,H,_,f,o,t,pinned P o,rfl,cut,layer⟩,
    n,V,inferInstance,j,G,p,_,H,f,o,t,pinned P o,B,rfl,rfl,cut,layer,bounded,rfl,
    outsideRows layer.rows layer.edges,interface (lev.off o (by simp)) enter,
    ordinary,atR,connected,insideModel model layer.inside,rfl,?_⟩
  intro i
  exact Set.disjoint_left.mpr fun w hw mem ↦
    Set.disjoint_left.mp (cfg.chain.right _ (by omega) le_rfl)
      (.inl ⟨i.1.val,i.2.val,by omega,by omega,by omega,by omega,mem⟩) hw

theorem dense (N k w : ℕ) :
    ∃ n, ∀ {E V : Type} [Fintype E] [Fintype V] {G : Scene E V} {o : V}
    {L : Set V} {P : ℕ → ℕ → Set V}, LiftGrid.Ground G o L P n w → Layers G N k := by
  refine ⟨Blocks.length (max N k) k w,?_⟩
  intro E V _ _ G o L P ground
  obtain ⟨Q,prepared⟩ := Blocks.setup ground (le_max_right N k) le_rfl
  exact place prepared (le_max_left N k)

end GroupOptimization.GeneralDeltaIP.Paper.S3.WallLevels
