import GroupOptimization.DeltaModularIP.Shared.WallGraph.Halve
import GroupOptimization.DeltaModularIP.Shared.WallRegion.Bands
import GroupOptimization.DeltaModularIP.Shared.WallRegion.Route
import GroupOptimization.DeltaModularIP.Shared.Compass.Route2
import GroupOptimization.DeltaModularIP.Shared.RationalWall.Start2

/-! # Reducing compass selection to two regions in the marked graph -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.WallGraph

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallRegion Clique Compass

variable {M V : Type} {a b : M → V} {X Y B I O J : Set M} {A P D : Set V}

theorem avoid :
    ∀ {M V : Type} (a b : M → V) (X B J : Set M) (D A P : Set V),
      Live (graph a b) → Together (graph a b) Set.univ Set.univ →
      Zone a b X D A P → Separates (graph a b) X B J → Disjoint A (vertices a b B) →
        Disjoint A (vertices a b J) := avoid_of_crossing crossing

theorem bypass :
    ∀ {M V : Type} [Fintype M] [Fintype V] (a b : M → V) (J : Set M) (n w : ℕ)
      (R : Bands (graph a b) J n w) (D : Set V) (A P : Fin 2 → Set V),
      D.ncard * D.ncard < n → (∀ i, Zone a b R.disk D (A i) (P i)) →
      Disjoint (A 0) (A 1) → ∃ i, Disjoint (A i) (vertices a b J) := bypass_of_miss miss avoid

theorem choose :
    ∀ Q : Geometry, Flat (@Q) → WallRegion.Search (@Q) := by
  intro Q flat a m b p
  obtain ⟨h,assign⟩ := flat p
  refine ⟨h,?_⟩
  intro r
  obtain ⟨w,candidates⟩ := assign r
  obtain ⟨t₀,arrange⟩ := WallRegion.surround a m b (h*h+1) w
  refine ⟨t₀,?_⟩
  intro t high P M _ L z s f model lack _ width
  obtain ⟨G,gi,u,v,eq⟩ := model.graphic
  change L.map f = graph u v at eq
  refine ⟨Brick.free z P.B,Set.Subset.rfl,?_⟩
  have witness := arrange t high P L z s f model width
  rw [eq] at witness lack ⊢
  obtain ⟨R⟩ := witness
  obtain ⟨D,A,W,small,dis,config⟩ := candidates u v R.disk R.live lack R.wide
  obtain ⟨i,clear⟩ := bypass u v _ _ _ R D A W
    (Nat.lt_succ_of_le (Nat.mul_le_mul small small)) (fun i ↦ (config i).1) dis
  exact select (@Q) u v _ _ _ _ _ h r (config i).1 (config i).2 small clear

end GroupOptimization.DeltaModularIP.Shared.WallGraph

end

/-! # From subwalls to the first compression -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.WallGraph

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Compass

theorem fromWall :
    open Relations WallRegion Clique in
    open Interior Subdivision Grid Wall in
    ∀ Q : Geometry, WithWall (@Q) → Flat (@Q) := by
  intro Q given p
  obtain ⟨h,get⟩ := given p
  refine ⟨h,?_⟩
  intro r
  obtain ⟨s,seek⟩ := get r
  obtain ⟨w,find⟩ := extract (2*s+1)
  refine ⟨w,?_⟩
  intro M V _ _ a b X live miss wide
  exact seek _ (by omega) (by omega) a b X live miss (find a b X wide).some

end GroupOptimization.DeltaModularIP.Shared.WallGraph

end

/-! # Transport of the compass and the four specified corner vertices -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.WallGraph

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallRegion Clique Compass

variable {M V : Type} {a b : M → V} {X Y B I O J : Set M} {A P D : Set V}

open Interior Subdivision Grid GroupOptimization.DeltaModularIP.Shared.Wall

variable {E H U : Type} {l r : E → H} {u v x y : V} {S T : Set V}
open Tracks

variable {h g : ℕ} {X₁ X₂ : Set M} {W : Drawing a b X h}

theorem copyCompass_of_transport (carry : (
    ∀ {M V K U : Type} (a b : M → V) (A : Set V) (c d : K → U) (B' : Set U)
      (i : V → U) (j : K → M), Copy a b A c d B' i j →
      ∀ S ⊆ A, Tied a b Set.univ S ↔ Tied c d Set.univ (i '' S))) (drawing : (
    ∀ {M V K U : Type} (a b : M → V) (A : Set V) (c d : K → U) (B' : Set U)
      (i : V → U) (j : K → M), Copy a b A c d B' i j →
      ∀ h, 2 ≤ h → ∀ W : Drawing a b (insideEdges a b A) h,
      ∃ R : Drawing c d (insideEdges c d B') h, outline R = i '' outline W ∧
        ∀ k w, endPoint R k w ↔ ∃ v, endPoint W k v ∧ i v = w)) (ends : (
    ∀ {M V : Type} (a b : M → V) (X : Set M) (h : ℕ) (W : Drawing a b X h),
      2 ≤ h → Set.range W.nodes ⊆ vertices a b X)) :
    ∀ {M V K U : Type} (a b : M → V) (A : Set V) (c d : K → U) (B' : Set U)
      (i : V → U) (j : K → M), Copy a b A c d B' i j →
      ∀ P n, FlatCompass a b A P n → FlatCompass c d B' (i '' P) n := by
  intro M V K U a b A c d B i j copy P n flat
  obtain ⟨sub,tie,h,high,tall,odd,W,rimW,no⟩ := flat
  have map := copy.bij.1
  have inj := copy.bij.2.1
  have onto := copy.bij.2.2
  have image : i '' (A \ P) = B \ (i '' P) := by
    ext u
    constructor
    · rintro ⟨v,⟨hv,hp⟩,rfl⟩
      refine ⟨map hv,?_⟩
      rintro ⟨w,hw,eq⟩
      exact hp ((inj (sub hw) hv eq) ▸ hw)
    rintro ⟨hb,miss⟩
    obtain ⟨v,hv,rfl⟩ := onto hb
    exact ⟨v,⟨hv,fun h ↦ miss ⟨v,h,rfl⟩⟩,rfl⟩
  obtain ⟨R,eq,corners⟩ := drawing a b A c d B i j copy h (by omega) W
  refine ⟨Set.image_subset_iff.mpr (fun _ hv ↦ map (sub hv)),?_,h,high,tall,odd,R,?_,?_⟩
  · rw [← image]
    exact (carry a b A c d B i j copy _ Set.sdiff_subset).mp tie
  · rw [eq,rimW]
  have atA {k v} (hv : endPoint W k v) : v ∈ A := by
    obtain ⟨q,_,rfl⟩ := hv
    rcases ends a b _ _ W (by omega) (Set.mem_range_self (.inl q)) with
      ⟨e,he,hs⟩|⟨e,he,hs⟩
    · exact hs ▸ he.1
    exact hs ▸ he.2
  have link {S : Set U} (inc : S ⊆ B) {k l} (join : joinsCorners R S k l) :
      joinsCorners W (A ∩ i ⁻¹' S) k l := by
    have same : i '' (A ∩ i ⁻¹' S) = S := by
      refine Set.Subset.antisymm (Set.image_subset_iff.mpr Set.inter_subset_right) ?_
      intro u hu
      obtain ⟨v,hv,rfl⟩ := onto (inc hu)
      exact ⟨v,⟨hv,hu⟩,rfl⟩
    obtain ⟨connect,⟨v,hv,hk⟩,w,hw,hl⟩ := join
    obtain ⟨x,hx,rfl⟩ := (corners _ _).mp hk
    obtain ⟨y,hy,rfl⟩ := (corners _ _).mp hl
    refine ⟨(carry a b A c d B i j copy _ Set.inter_subset_left).mpr ?_,
      ⟨x,⟨atA hx,hv⟩,hx⟩,y,⟨atA hy,hw⟩,hy⟩
    rwa [same]
  rintro ⟨S,hs,T,ht,dis,p,q⟩
  exact no ⟨_,Set.inter_subset_left,_,Set.inter_subset_left,
    Set.disjoint_left.mpr (fun _ h k ↦ Set.disjoint_left.mp dis h.2 k.2),link hs p,link ht q⟩

end GroupOptimization.DeltaModularIP.Shared.WallGraph

end

/-! # Grounding the exterior endpoints of compass edges -/

namespace GroupOptimization.DeltaModularIP.Shared.WallGraph

open Compass
open scoped Classical

variable {V : Type} {A P : Set V}

private theorem vertex_inside (A : Set V) (v : V) :
    vertex A v ∈ ({none} : Set (Option A))ᶜ ↔ v ∈ A := by
  by_cases hv : v ∈ A <;> simp [vertex,hv]

private theorem vertex_bij (A : Set V) : Set.BijOn (vertex A) A {none}ᶜ := by
  refine ⟨fun v hv ↦ (vertex_inside A v).mpr hv,?_,?_⟩
  · intro v hv w hw eq
    simp [vertex,hv,hw] at eq
    exact eq
  rintro (_|v) hv
  · exact (hv rfl).elim
  exact ⟨v.val,v.property,by simp [vertex,v.property]⟩

private theorem vertex_image (sub : P ⊆ A) :
    vertex A '' P = some '' ((Subtype.val : A → V) ⁻¹' P) := by
  ext w
  constructor
  · rintro ⟨v,hv,rfl⟩
    exact ⟨⟨v,sub hv⟩,hv,by simp [vertex,sub hv]⟩
  rintro ⟨v,hv,rfl⟩
  exact ⟨v.val,hv,by simp [vertex,v.property]⟩

theorem addSpokes_of_copy (transfer : (
    open Finset Matrix Module Binary Function Cap Saturation in
    open Relations WallRegion Clique in
    open Interior Subdivision Grid GroupOptimization.DeltaModularIP.Shared.Wall in
    open Tracks in
    ∀ {M V K U : Type} (a b : M → V) (A : Set V) (c d : K → U) (B' : Set U)
      (i : V → U) (j : K → M), Copy a b A c d B' i j →
      ∀ P n, FlatCompass a b A P n → FlatCompass c d B' (i '' P) n)) :
    open Finset Matrix Module Binary Function Cap Saturation in
    open Relations WallRegion Clique in
    open Interior Subdivision Grid GroupOptimization.DeltaModularIP.Shared.Wall in
    open Tracks in
    ∀ {M V : Type} [Fintype M] [Fintype V] (a b : M → V) (X : Set M)
      (D A P : Set V) (n : ℕ),
      Zone a b X D A P → FlatCompass a b A P n → Carries (@Spokes) a b D A P n := by
  intro M V _ _ a b X D A P n zone flat
  let J := {e | hit a b A e ∧ a e ∈ A ∪ D ∧ b e ∈ A ∪ D}
  let j : J → M := Subtype.val
  let c := vertex A ∘ a ∘ j
  let d := vertex A ∘ b ∘ j
  have copy : Copy a b A c d {none}ᶜ (vertex A) j := by
    refine ⟨vertex_bij A,?_,?_,fun _ _ ↦ rfl,fun _ _ ↦ rfl⟩
    · intro e he
      have keep : e ∈ J := ⟨.inl he.1,.inl he.1,.inl he.2⟩
      exact ⟨⟨e,keep⟩,⟨(vertex_inside A _).mpr he.1,(vertex_inside A _).mpr he.2⟩,rfl⟩
    intro k hk
    exact ⟨(vertex_inside A _).mp hk.1,(vertex_inside A _).mp hk.2⟩
  refine ⟨J,inferInstance,j,Subtype.val_injective,fun k ↦ k.property,?_,?_⟩
  · intro e he
    have touch : hit a b A e := he.imp (fun h ↦ h.1) (fun h ↦ h.1)
    exact ⟨⟨e,touch,zone.exit e he⟩,rfl⟩
  have moved := transfer a b A c d _ _ _ copy P n flat
  rw [vertex_image zone.boundary] at moved
  exact moved

end GroupOptimization.DeltaModularIP.Shared.WallGraph

/-! # Sliding a square past the finitely many path ends -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.WallGraph

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallRegion Clique Compass

variable {M V : Type} {a b : M → V} {X Y B I O J : Set M} {A P D : Set V}

open Interior Subdivision Grid GroupOptimization.DeltaModularIP.Shared.Wall

variable {E H U : Type} {l r : E → H} {u v x y : V} {S T : Set V}
open Tracks

variable {h g : ℕ} {X₁ X₂ : Set M} {W : Drawing a b X h}

theorem clearFrame :
    ∀ p g, ∃ h₀, ∀ {M V : Type} (a b : M → V) (X : Set M) (h : ℕ) (W : Drawing a b X h)
      (C : Reserve W p), h₀ ≤ h → ∃ t, 4 ≤ t ∧ t + g + 4 ≤ h ∧
        ∀ z, W.nodes z ∉ shell W t g → admissible W C.tip (spacing p) z := by
  intro p g
  let d := spacing p
  let gap := g + d + d + 4
  refine ⟨d + 4 + (p*p*2)*gap + g + d + 4,?_⟩
  intro M V a b X h W C big
  let t := fun i : Fin (p*p*2+1) ↦ d + 4 + i.val*gap
  let level := fun i ↦ row (owner W.d (C.tip i))
  have free : ∃ i, ∀ z, ¬(t i ≤ level z + d ∧ level z ≤ t i + g + d) := by
    by_contra! bad
    choose f hf using bad
    have order (i j) (ij : i < j) : level (f i) < level (f j) := by
      have mul := Nat.mul_le_mul_right gap (show i.val+1 ≤ j.val from ij)
      rw [Nat.succ_mul] at mul
      have first := hf i
      have last := hf j
      unfold t at first last
      unfold gap at *
      omega
    have inj : Injective f := by
      intro i j eq
      rcases lt_trichotomy i j with lt | mid | gt
      · exact ((order i j lt).ne (congrArg level eq)).elim
      · exact mid
      exact ((order j i gt).ne (congrArg level eq.symm)).elim
    have size := Fintype.card_le_of_injective f inj
    simp only [Fintype.card_fin,Fintype.card_prod,Fintype.card_bool] at size
    have := C.count
    omega
  obtain ⟨i,no⟩ := free
  have bound : t i + g + d + 4 ≤ h := by
    have mul := Nat.mul_le_mul_right gap (show i.val ≤ p*p*2 by omega)
    unfold t
    omega
  have left : d + 4 ≤ t i := Nat.le_add_right _ _
  refine ⟨t i,by omega,by omega,?_⟩
  intro z outside
  have off : owner W.d z ∉ frame h (t i) g := fun mem ↦ outside ⟨_,mem,rfl⟩
  simp only [frame,Set.mem_ofPred_eq] at off
  change admissible W C.tip d z
  constructor
  · unfold Tracks.inside
    omega
  intro j near
  apply no j
  unfold level
  unfold far within close at near
  omega

end GroupOptimization.DeltaModularIP.Shared.WallGraph

end

/-! # Connectivity under relabelling an induced subgraph -/

namespace GroupOptimization.DeltaModularIP.Shared.WallGraph

open Interior
open scoped Classical

/-- Pull back potentials along the copy, or extend them from the source vertices. -/
theorem copyTied :
    open Finset Matrix Module Binary Function Cap Saturation in
    open Relations WallRegion Clique Compass in
    open Subdivision Grid GroupOptimization.DeltaModularIP.Shared.Wall in
    open Tracks in
    ∀ {M V K U : Type} (a b : M → V) (A : Set V) (c d : K → U) (B' : Set U)
      (i : V → U) (j : K → M), Copy a b A c d B' i j →
      ∀ S ⊆ A, Tied a b Set.univ S ↔ Tied c d Set.univ (i '' S) := by
  intro M V K U a b A c d B i j copy S sub
  have adj (u : V) (hu : u ∈ A) (v : V) (hv : v ∈ A) :
      Adj a b Set.univ u v ↔ Adj c d Set.univ (i u) (i v) := by
    constructor
    · rintro ⟨e, _, edge⟩
      have he : e ∈ insideEdges a b A := by
        rcases edge with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨hu, hv⟩
        exact ⟨hv, hu⟩
      obtain ⟨k, hk, rfl⟩ := copy.covered e he
      refine ⟨k, Set.mem_univ _, ?_⟩
      rw [join, copy.left k hk, copy.right k hk]
      exact edge.imp (fun h ↦ ⟨congrArg i h.1, congrArg i h.2⟩)
        (fun h ↦ ⟨congrArg i h.1, congrArg i h.2⟩)
    rintro ⟨k, _, edge⟩
    have hk : k ∈ insideEdges c d B := by
      rcases edge with ⟨l, r⟩ | ⟨l, r⟩
      · exact ⟨l.symm ▸ copy.bij.mapsTo hu, r.symm ▸ copy.bij.mapsTo hv⟩
      exact ⟨l.symm ▸ copy.bij.mapsTo hv, r.symm ▸ copy.bij.mapsTo hu⟩
    obtain ⟨ha, hb⟩ := copy.sub k hk
    rw [join, copy.left k hk, copy.right k hk] at edge
    exact ⟨j k, Set.mem_univ _, edge.imp
      (fun h ↦ ⟨copy.bij.injOn ha hu h.1, copy.bij.injOn hb hv h.2⟩)
      (fun h ↦ ⟨copy.bij.injOn ha hv h.1, copy.bij.injOn hb hu h.2⟩)⟩
  constructor
  · rintro tied w step _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
    exact tied (w ∘ i) (fun x hx y hy h ↦ step _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      ((adj x (sub hx) y (sub hy)).mp h)) _ hu _ hv
  intro tied w step u hu v hv
  let f : A → U := fun x ↦ i x
  have inj : Function.Injective f := fun x y h ↦ Subtype.ext (copy.bij.injOn x.property y.property h)
  let p := Function.extend f (fun x ↦ w x.val) 0
  have same (x : V) (hx : x ∈ S) : p (i x) = w x := inj.extend_apply _ _ ⟨x, sub hx⟩
  rw [← same u hu, ← same v hv]
  refine tied p ?_ _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ h
  rw [same x hx, same y hy]
  exact step x hx y hy ((adj x (sub hx) y (sub hy)).mpr h)

end GroupOptimization.DeltaModularIP.Shared.WallGraph

/-! # Transporting wall drawings along a copy of an induced graph -/

namespace GroupOptimization.DeltaModularIP.Shared.WallGraph

open Interior Subdivision Function

theorem copyWall_of_ends (ends : (
    open Finset Matrix Module Binary Cap Saturation in
    open scoped Classical in
    open Relations WallRegion Clique Compass in
    open Grid GroupOptimization.DeltaModularIP.Shared.Wall in
    open Tracks in
    ∀ {M V : Type} (a b : M → V) (X : Set M) (h : ℕ) (W : Drawing a b X h),
      2 ≤ h → Set.range W.nodes ⊆ vertices a b X)) :
    open Finset Matrix Module Binary Cap Saturation in
    open scoped Classical in
    open Relations WallRegion Clique Compass in
    open Grid GroupOptimization.DeltaModularIP.Shared.Wall in
    open Tracks in
    ∀ {M V K U : Type} (a b : M → V) (A : Set V) (c d : K → U) (B' : Set U)
      (i : V → U) (j : K → M), Copy a b A c d B' i j →
      ∀ h, 2 ≤ h → ∀ W : Drawing a b (insideEdges a b A) h,
      ∃ R : Drawing c d (insideEdges c d B') h, outline R = i '' outline W ∧
        ∀ k w, endPoint R k w ↔ ∃ v, endPoint W k v ∧ i v = w := by
  intro M V K U a b A c d B i j copy h large W
  have inside (v) : W.nodes v ∈ A := by
    rcases ends a b _ h W large (Set.mem_range_self v) with
      ⟨e,he,eq⟩ | ⟨e,he,eq⟩
    · exact eq ▸ he.1
    exact eq ▸ he.2
  choose k sub back using fun e ↦ copy.covered (W.steps e) (W.sub e)
  have vertices : Injective (i ∘ W.nodes) :=
    fun u v eq ↦ W.vertices (copy.bij.injOn (inside u) (inside v) eq)
  have edges : Injective k := by
    intro e f eq
    exact W.edges ((back e).symm.trans ((congrArg j eq).trans (back f)))
  refine ⟨⟨W.d,i ∘ W.nodes,k,vertices,edges,sub,?_⟩,?_,?_⟩
  · intro e
    unfold join
    rw [copy.left _ (sub e),copy.right _ (sub e),back]
    rcases W.reads e with ⟨l,r⟩ | ⟨l,r⟩
    · exact .inl ⟨congrArg i l,congrArg i r⟩
    exact .inr ⟨congrArg i l,congrArg i r⟩
  · exact (Set.image_image i W.nodes (rim W.d)).symm
  intro n w
  constructor
  · rintro ⟨v,corner,eq⟩
    exact ⟨_,⟨v,corner,rfl⟩,eq⟩
  rintro ⟨_,⟨v,corner,rfl⟩,rfl⟩
  exact ⟨v,corner,rfl⟩

end GroupOptimization.DeltaModularIP.Shared.WallGraph

/-! # The two geometric steps as separate inputs to the algorithm -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.WallGraph

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Compass

theorem copyWall :
    open Relations WallRegion Clique in
    open Interior Subdivision Grid GroupOptimization.DeltaModularIP.Shared.Wall in
    open Tracks in
    ∀ {M V K U : Type} (a b : M → V) (A : Set V) (c d : K → U) (B' : Set U)
      (i : V → U) (j : K → M), Copy a b A c d B' i j →
      ∀ h, 2 ≤ h → ∀ W : Drawing a b (insideEdges a b A) h,
      ∃ R : Drawing c d (insideEdges c d B') h, outline R = i '' outline W ∧
        ∀ k w, endPoint R k w ↔ ∃ v, endPoint W k v ∧ i v = w := copyWall_of_ends endsInside

theorem copyCompass :
    open Relations WallRegion Clique in
    open Interior Subdivision Grid GroupOptimization.DeltaModularIP.Shared.Wall in
    open Tracks in
    ∀ {M V K U : Type} (a b : M → V) (A : Set V) (c d : K → U) (B' : Set U)
      (i : V → U) (j : K → M), Copy a b A c d B' i j →
      ∀ P n, FlatCompass a b A P n → FlatCompass c d B' (i '' P) n := copyCompass_of_transport copyTied copyWall endsInside

theorem addSpokes :
    open Relations WallRegion Clique in
    open Interior Subdivision Grid GroupOptimization.DeltaModularIP.Shared.Wall in
    open Tracks in
    ∀ {M V : Type} [Fintype M] [Fintype V] (a b : M → V) (X : Set M)
      (D A P : Set V) (n : ℕ),
      Zone a b X D A P → FlatCompass a b A P n → Carries (@Spokes) a b D A P n := addSpokes_of_copy copyCompass

theorem firstCompression :
    open Relations WallRegion Clique in
    open Interior Subdivision Grid GroupOptimization.DeltaModularIP.Shared.Wall in
    open Tracks in
    Twin → WithWall (@Spokes) := by
  intro get p
  obtain ⟨h,seek⟩ := get p
  refine ⟨h,?_⟩
  intro r
  obtain ⟨s₀,pick⟩ := seek r
  refine ⟨s₀,?_⟩
  intro s high odd M V _ _ a b X live lack W
  obtain ⟨D,A,P,small,sep,zone⟩ := pick s high odd a b X live lack W
  exact ⟨D,A,P,small,sep,fun i ↦
    ⟨(zone i).1,addSpokes a b X D _ _ r (zone i).1 (zone i).2⟩⟩

end GroupOptimization.DeltaModularIP.Shared.WallGraph

end

/-! # Locality of bridge attachments behind an exterior separator -/

namespace GroupOptimization.DeltaModularIP.Shared.WallGraph

open Tracks
open scoped Classical

/-- Retain the first endpoint and all off-wall vertices, with one final
adjacency to the other endpoint. This includes the single-edge case. -/
private theorem approach {M V : Type} {a b : M → V} {X : Set M} {h : ℕ}
    {W : Drawing a b X h} {D : Set V} {u v : V} (link : bridge W D u v) :
    ∃ L ⊆ insert u (offWall W D), u ∈ L ∧ Tied a b Set.univ L ∧ linkedTo a b L v := by
  rcases link with ⟨e, _, edge⟩ | ⟨S, sub, tied, ⟨x, hx, first⟩, y, hy, last⟩
  · refine ⟨{u}, Set.singleton_subset_iff.mpr (Set.mem_insert _ _), rfl, ?_,
      u, rfl, e, Set.mem_univ _, edge.symm⟩
    intro w _ x hx y hy
    rw [Set.mem_singleton_iff.mp hx, Set.mem_singleton_iff.mp hy]
  exact ⟨insert u S, Set.insert_subset_insert sub, Set.mem_insert _ _,
    tied.adjoin hx first.flip, y, Or.inr hy, last⟩

/-- The separator keeps the bridge away from the exterior, so a distant
attachment would extend the reserve. -/
theorem sealPatch :
    open Finset Matrix Module Binary Function Cap Saturation in
    open Relations WallRegion Clique Compass in
    open Interior Subdivision Grid GroupOptimization.DeltaModularIP.Shared.Wall in
    ∀ {M V : Type} (a b : M → V) (X : Set M) (h : ℕ) (W : Drawing a b X h)
      (p : ℕ) (C : Reserve W p) (t g : ℕ) (B D K : Set V),
      (∀ z, W.nodes z ∉ shell W t g → admissible W C.tip (spacing p) z) →
      B ⊆ Set.range W.nodes → Disjoint B D →
      Blocked a b B (Set.range W.nodes ∪ exterior W C t g)ᶜ (exterior W C t g) D K →
      Secure W B D (spacing p) := by
  intro M V a b X h W p C t g B D K allow _ dis block
  refine ⟨dis, ?_⟩
  intro x hx y hy link
  obtain ⟨L, sub, start, tied, endpt, he, last⟩ := approach link
  have held : L ⊆ K := by
    apply tied.closed K start (block.start hx)
    intro u _ hu v hv adj
    rcases sub hv with rfl | off
    · exact block.start hx
    apply block.carry u hu v _ adj
    refine ⟨?_, fun mem ↦ off (Or.inr mem)⟩
    by_cases mem : v ∈ exterior W C t g
    · exact Or.inr mem
    exact Or.inl (fun hit ↦ hit.elim (fun h ↦ off (Or.inl h)) mem)
  have away : W.nodes y ∉ exterior W C t g := by
    intro hit
    exact Set.disjoint_left.mp block.miss
      (block.carry endpt (held he) _ ⟨Or.inr hit, hy⟩ last.flip) hit
  have miss : Disjoint (insert (W.nodes y) L) (exterior W C t g) := by
    apply Set.disjoint_left.mpr
    rintro v (rfl | hv)
    · exact away
    exact Set.disjoint_left.mp block.miss (held hv)
  refine C.maximal x y (allow x (fun hit ↦ Set.disjoint_left.mp block.miss
    (held start) (Or.inl hit))) (allow y (fun hit ↦ away (Or.inl hit))) _
    ⟨Or.inr start, Set.mem_insert _ _, tied.adjoin he last.flip, ?_⟩
    (fun i ↦ miss.mono_right (fun _ hv ↦ Or.inr (Set.mem_iUnion.mpr ⟨i, hv⟩)))
  rintro z (eq | hz)
  · exact Or.inr (W.vertices eq)
  rcases sub hz with eq | off
  · exact Or.inl (W.vertices eq)
  exact (off (Or.inl ⟨z, rfl⟩)).elim

end GroupOptimization.DeltaModularIP.Shared.WallGraph

/-! # A large protected patch with only short bridges -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.WallGraph

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem quiet_of_plot (slots : (
    open Relations WallRegion Clique Compass in
    open Interior Subdivision Grid GroupOptimization.DeltaModularIP.Shared.Wall in
    open Tracks in
    ∀ n r l : ℕ, ∃ g₀, ∀ {M V : Type} (a b : M → V) (X : Set M) (h g t : ℕ)
      (W : Drawing a b X h) (R : Drawing a b X g), g₀ ≤ g → t + g < h → Aligned W R t t →
        ∃ i : Fin n → ℕ, Blocks R (fun k ↦ patch W (i k) (i k) l) r ∧
          ∀ k, 1 ≤ i k ∧ i k + l < h)) :
    open Relations WallRegion Clique Compass in
    open Interior Subdivision Grid GroupOptimization.DeltaModularIP.Shared.Wall in
    open Tracks in
    ∀ p l, ∃ h₀, ∀ h : ℕ, h₀ ≤ h → ∀ {M V : Type} [Fintype M] [Fintype V]
      (a b : M → V) (X : Set M), DeviceClique.Lacks p (graph a b) → ∀ W : Drawing a b X h,
      ∃ (D : Set V) (t : ℕ), D.ncard < exteriorSize p ∧ 1 ≤ t ∧ t+l < h ∧
        Secure W (patch W t t l) D (spacing p) := by
  intro p l
  obtain ⟨g₀,pack⟩ := slots (exteriorSize p) (spacing p) l
  let g := 2*(g₀ + spacing p + 2) + 1
  obtain ⟨h₀,find⟩ := clearFrame p g
  refine ⟨h₀ + 2*spacing p,?_⟩
  intro h high M V _ _ a b X miss W
  obtain ⟨C⟩ := saturate a b X h W p miss (by omega)
  obtain ⟨t,first,last,ok⟩ := find a b X h W C (by omega)
  obtain ⟨R,copy⟩ := translate a b X h W g t t (by unfold g; omega) (by unfold g; omega)
    (by omega) (by omega) (by omega) (by omega) (by omega)
  obtain ⟨avoid,Y,thin,joined⟩ := exteriorSupport a b X h W p C t g R copy first last ok
  obtain ⟨i,blocks,bounds⟩ :=
    pack a b X h g t W R (by unfold g; omega) (by omega) copy
  let T := exterior W C t g
  let A := (Set.range W.nodes ∪ T)ᶜ
  have apart : Disjoint A T := Set.disjoint_left.mpr fun _ ha ht ↦ ha (.inr ht)
  have safe : Disjoint (Set.range R.nodes) (A ∪ T) := by
    apply Set.disjoint_left.mpr
    rintro v hv (ha | ht)
    · exact ha (.inl (copy.sub hv))
    exact Set.disjoint_left.mp avoid hv ht
  obtain ⟨k,D,K,sub,size,blocked⟩ := arrest a b X g R _ A T Y _ p miss
    (by unfold g; omega) blocks safe apart thin joined (by rw [Fintype.card_fin]; exact le_rfl)
  rw [Fintype.card_fin] at size
  exact ⟨D,i k,size,(bounds k).1,(bounds k).2,
    sealPatch a b X h W p C t g _ D K ok ((blocks.1 k).trans copy.sub)
      (safe.mono (blocks.1 k) sub) blocked⟩

end GroupOptimization.DeltaModularIP.Shared.WallGraph

end

/-! # Constructing a compass by vertex deletion -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.WallGraph

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallRegion Clique Compass

variable {M V : Type} {a b : M → V} {X Y B I O J : Set M} {A P D : Set V}

open Interior Subdivision Grid GroupOptimization.DeltaModularIP.Shared.Wall

variable {E H U : Type} {l r : E → H} {u v x y : V} {S T : Set V}
open Tracks

variable {h g : ℕ} {X₁ X₂ : Set M} {W : Drawing a b X h}

theorem onWall (W : Drawing a b X h) : outline W ⊆ Set.range W.nodes := by
  rintro _ ⟨t,_,rfl⟩
  exact ⟨t,rfl⟩

theorem ground :
    ∀ {M V : Type} (a b : M → V) (X : Set M) (h : ℕ) (W : Drawing a b X h)
      (D : Set V), 5 ≤ h → h%2 = 1 → Disjoint (Set.range W.nodes) D → Grounded W D := by
  intro M V a b X h W D high odd clear
  have sub : core W ⊆ (D ∪ outline W)ᶜ := by
    rintro v ⟨hv,no⟩ (del | out)
    · exact Set.disjoint_left.mp clear hv del
    exact no out
  have comp : Component a b Set.univ (D ∪ outline W)ᶜ (core W) (room W D) :=
    makeComponent a b _ _ _ sub ((coreTied a b X h W high odd).2.more (Set.subset_univ _))
  have wall : Set.range W.nodes ⊆ yard W D := by
    intro v hv
    by_cases onRim : v ∈ outline W
    · exact .inl onRim
    exact .inr (comp.contains ⟨hv,onRim⟩)
  have diff : yard W D \ outline W = room W D := by
    ext u
    exact ⟨fun h ↦ h.1.resolve_left h.2,fun h ↦ ⟨.inr h,fun o ↦ comp.within h (.inr o)⟩⟩
  refine ⟨comp,wall,diff,?_,fun _ hu ↦ .inl hu,
    (onWall W).trans (endsInside a b X h W (by omega)),?_,?_⟩
  · apply Set.disjoint_left.mpr
    rintro v (rim | inside) vd
    · exact Set.disjoint_left.mp clear (onWall W rim) vd
    exact comp.within inside (.inl vd)
  · rw [diff]
    have step (u) (hu : u ∈ room W D) (v) (edge : Adj a b Set.univ u v) :
        v ∈ yard W D ∪ D := by
      by_cases mem : v ∈ D ∪ outline W
      · exact mem.elim Or.inr (fun h ↦ .inl (.inl h))
      exact .inl (.inr (comp.extend u hu v mem edge))
    intro e touch
    have next : Adj a b Set.univ (a e) (b e) := ⟨e,trivial,.inl ⟨rfl,rfl⟩⟩
    exact touch.elim (fun h ↦ ⟨.inl (.inr h),step _ h _ next⟩)
      (fun h ↦ ⟨step _ h _ next.flip,.inl (.inr h)⟩)
  intro K boundary closed
  have carry (u) (hu : u ∈ yard W D) (hk : u ∈ K) (v) (hv : v ∈ yard W D)
      (edge : Adj a b Set.univ u v) : v ∈ K := by
    rcases edge with ⟨e,_,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
    · exact (closed e hu hv).mp hk
    exact (closed e hv hu).mpr hk
  obtain ⟨⟨corner,hc⟩,joined⟩ := drawingTied a b X h W high odd
  have inK := (joined.more (Set.subset_univ _)).closed K (onWall W hc) (boundary hc)
    (fun u hu hk v hv ↦ carry u (wall hu) hk v (wall hv))
  obtain ⟨z,hz⟩ := (coreTied a b X h W high odd).1
  exact Set.union_subset boundary (comp.tied.closed K (comp.contains hz) (inK hz.1)
    (fun u hu hk v hv ↦ carry u (.inr hu) hk v (.inr hv)))

theorem enclose :
    ∀ {M V : Type} (a b : M → V) (X : Set M) (h : ℕ) (W : Drawing a b X h)
      (D : Set V) (n : ℕ), 5 ≤ h → h%2 = 1 → n < h → Disjoint (Set.range W.nodes) D →
      ¬ Cross W (yard W D) → FlatCompass a b (yard W D) (outline W) n := by
  intro M V a b X h W D n high odd big clear no
  have prop := ground a b X h W D high odd clear
  have incl (i) : W.steps i ∈ insideEdges a b (yard W D) := by
    rcases W.reads i with ⟨e,f⟩ | ⟨e,f⟩ <;>
      exact ⟨prop.sub ⟨_,e.symm⟩,prop.sub ⟨_,f.symm⟩⟩
  let R : Drawing a b (insideEdges a b (yard W D)) h :=
    ⟨W.d,W.nodes,W.steps,W.vertices,W.edges,incl,W.reads⟩
  exact ⟨prop.zone.boundary,prop.diff.symm ▸ prop.comp.tied,h,high,big,odd,R,rfl,no⟩

end GroupOptimization.DeltaModularIP.Shared.WallGraph

end

/-! # Separated rectangles along a translated wall's diagonal -/

namespace GroupOptimization.DeltaModularIP.Shared.WallGraph

open Tracks

theorem plot_of_coordinates (read : (
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations WallRegion Clique Compass in
    open Interior Subdivision Grid GroupOptimization.DeltaModularIP.Shared.Wall in
    ∀ {M V : Type} (a b : M → V) (X : Set M) (h : ℕ) (W : Drawing a b X h)
      (i j g : ℕ) (z : Tracks.Mark W.d), W.nodes z ∈ patch W i j g ↔
      i < col (owner W.d z) ∧ col (owner W.d z) ≤ i+2*g ∧
      j < row (owner W.d z) ∧ row (owner W.d z) ≤ j+g)) (chart : (
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations WallRegion Clique Compass in
    open Interior Subdivision Grid GroupOptimization.DeltaModularIP.Shared.Wall in
    ∀ {M V : Type} (a b : M → V) (X : Set M) (h g i j : ℕ) (W : Drawing a b X h)
      (R : Drawing a b X g), Aligned W R i j →
        (∀ x y, R.nodes x = W.nodes y →
          col (owner W.d y) = i + col (owner R.d x) ∧
          row (owner W.d y) = j + row (owner R.d x)) ∧
        Set.range R.nodes ⊆ patch W i j g ∧
        (∀ z, i+2 ≤ col (owner W.d z) → col (owner W.d z)+1 < i+2*g →
          j+2 ≤ row (owner W.d z) → row (owner W.d z)+1 < j+g →
            W.nodes z ∈ Set.range R.nodes))) :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations WallRegion Clique Compass in
    open Interior Subdivision Grid GroupOptimization.DeltaModularIP.Shared.Wall in
    ∀ n r l : ℕ, ∃ g₀, ∀ {M V : Type} (a b : M → V) (X : Set M) (h g t : ℕ)
      (W : Drawing a b X h) (R : Drawing a b X g), g₀ ≤ g → t + g < h → Aligned W R t t →
        ∃ i : Fin n → ℕ, Blocks R (fun k ↦ patch W (i k) (i k) l) r ∧
          ∀ k, 1 ≤ i k ∧ i k + l < h := by
  intro n r l
  let step := l + r + 4
  refine ⟨r + 4 + n*step + 2*l + r + 4, ?_⟩
  intro M V a b X h g t W R large high aligned
  let i (k : Fin n) := t + r + 4 + k.val * step
  have room (k : Fin n) : t + r + 4 ≤ i k ∧ i k + 2*l + r + 4 ≤ t + g := by
    have bound := Nat.mul_le_mul_right step k.isLt.le
    unfold i
    omega
  have gap (k j : Fin n) (lt : k < j) : i k + l + r < i j := by
    have bound := Nat.mul_le_mul_right step (show k.val + 1 ≤ j.val from lt)
    rw [Nat.succ_mul] at bound
    unfold i
    unfold step at *
    omega
  obtain ⟨values, _, contains⟩ := chart a b X h g t t W R aligned
  have bounds (k : Fin n) (x : Tracks.Mark R.d)
      (hit : R.nodes x ∈ patch W (i k) (i k) l) :
      i k < t + col (owner R.d x) ∧ t + col (owner R.d x) ≤ i k + 2*l ∧
      i k < t + row (owner R.d x) ∧ t + row (owner R.d x) ≤ i k + l := by
    obtain ⟨z, hz⟩ := aligned.sub (Set.mem_range_self x)
    rw [← hz, read] at hit
    obtain ⟨cx, cy⟩ := values x z hz.symm
    rwa [cx, cy] at hit
  refine ⟨i, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro k v hv
    obtain ⟨z, rfl⟩ := Set.image_subset_range _ _ hv
    have hit := (read a b X h W (i k) (i k) l z).mp hv
    have margin := room k
    apply contains <;> omega
  · intro k x hit
    have pos := bounds k x hit
    have margin := room k
    unfold inside
    omega
  · intro k j x y hx hy near
    have first := bounds k x hx
    have second := bounds j y hy
    unfold far within close at near
    rcases lt_trichotomy k j with lt | eq | lt
    · have apart := gap k j lt
      omega
    · exact eq
    have apart := gap j k lt
    omega
  intro k
  have margin := room k
  omega

end GroupOptimization.DeltaModularIP.Shared.WallGraph

/-! # Locality inside a rectangle of any prescribed size -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.WallGraph

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem plot :
    open Relations WallRegion Clique Compass in
    open Interior Subdivision Grid GroupOptimization.DeltaModularIP.Shared.Wall in
    open Tracks in
    ∀ n r l : ℕ, ∃ g₀, ∀ {M V : Type} (a b : M → V) (X : Set M) (h g t : ℕ)
      (W : Drawing a b X h) (R : Drawing a b X g), g₀ ≤ g → t + g < h → Aligned W R t t →
        ∃ i : Fin n → ℕ, Blocks R (fun k ↦ patch W (i k) (i k) l) r ∧
          ∀ k, 1 ≤ i k ∧ i k + l < h := plot_of_coordinates patchRead coordinates

theorem quiet :
    open Relations WallRegion Clique Compass in
    open Interior Subdivision Grid GroupOptimization.DeltaModularIP.Shared.Wall in
    open Tracks in
    ∀ p l, ∃ h₀, ∀ h : ℕ, h₀ ≤ h → ∀ {M V : Type} [Fintype M] [Fintype V]
      (a b : M → V) (X : Set M), DeviceClique.Lacks p (graph a b) → ∀ W : Drawing a b X h,
      ∃ (D : Set V) (t : ℕ), D.ncard < exteriorSize p ∧ 1 ≤ t ∧ t+l < h ∧
        Secure W (patch W t t l) D (spacing p) := quiet_of_plot plot

end GroupOptimization.DeltaModularIP.Shared.WallGraph

end

/-! # Confining a compass by its bridge attachments -/

namespace GroupOptimization.DeltaModularIP.Shared.WallGraph

theorem confine :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations WallRegion Clique Compass in
    open Interior Subdivision Grid GroupOptimization.DeltaModularIP.Shared.Wall in
    open Tracks in
    ∀ {M V : Type} (a b : M → V) (X : Set M) (h g : ℕ) (W : Drawing a b X h)
      (R : Drawing a b X g) (D : Set V), Grounded R D → Set.range R.nodes ⊆ Set.range W.nodes →
      Stays W R → Divides W R D → Confined W R D := by
  intro M V a b X h g W R D ground _ stays divides
  let K : Set V := core R ∪ {u | ∃ S ⊆ offWall W D, Tied a b Set.univ S ∧
    u ∈ S ∧ ∃ x ∈ core R, linkedTo a b S x}
  have bound : room R D ⊆ K := by
    apply ground.comp.least K Set.subset_union_left
    intro u hu v hv edge
    have clear : v ∉ D := fun mem ↦ hv (.inl mem)
    have interior : v ∉ outline R := fun mem ↦ hv (.inr mem)
    by_cases wall : v ∈ Set.range W.nodes
    · refine Or.inl ⟨?_, interior⟩
      rcases hu with hu | ⟨S, off, tied, mem, x, hx, link⟩
      · obtain ⟨e, _, join⟩ := edge
        by_cases used : e ∈ Set.range W.steps
        · rcases join with ⟨l, r⟩ | ⟨l, r⟩
          · exact r ▸ (stays e used (.inl (l.symm ▸ hu))).2
          exact l ▸ (stays e used (.inr (r.symm ▸ hu))).1
        exact divides u hu v ⟨wall, clear⟩ (.inl ⟨e, used, join⟩)
      exact divides x hx v ⟨wall, clear⟩ (.inr ⟨S, off, tied, link, u, mem, edge.flip⟩)
    have outside : v ∈ offWall W D := fun mem ↦ mem.elim wall clear
    right
    rcases hu with hu | ⟨S, off, tied, mem, x, hx, y, hy, link⟩
    · have single : Tied a b Set.univ {v} := by
        intro w _ i hi j hj
        rw [Set.mem_singleton_iff.mp hi, Set.mem_singleton_iff.mp hj]
      exact ⟨{v}, Set.singleton_subset_iff.mpr outside, single, rfl, u, hu, v, rfl, edge⟩
    exact ⟨insert v S, Set.insert_subset outside off, tied.adjoin mem edge,
      Set.mem_insert _ _, x, hx, y, Or.inr hy, link⟩
  rintro v ⟨rim | inside, wall⟩
  · exact Set.image_subset_range _ _ rim
  rcases bound inside with hv | ⟨S, off, _, mem, _⟩
  · exact hv.1
  exact (off mem (Or.inl wall)).elim

end GroupOptimization.DeltaModularIP.Shared.WallGraph

/-! # A test that fails either condition gives a tile crossing -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.WallGraph

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem barriers :
    open Relations WallRegion Clique Compass in
    open Interior Subdivision Grid GroupOptimization.DeltaModularIP.Shared.Wall in
    open Tracks in
    ∀ h x y w i j g d, Fit h x y w i j g d → ∀ v z : Site h,
      v ∈ centerBox h i j g → middle x y w z → z ∉ test h i j g →
        AcrossH x y w v z ∨ AcrossV x y w v z := barriers_of_cases straight turned

theorem escaping :
    open Relations WallRegion Clique Compass in
    open Interior Subdivision Grid GroupOptimization.DeltaModularIP.Shared.Wall in
    open Tracks in
    ∀ {M V : Type} (a b : M → V) (X : Set M) (h g : ℕ) (W : Drawing a b X h)
      (R : Drawing a b X g) (B D : Set V) (d x y w i j : ℕ),
      Fit h x y w i j g d → Aligned W R i j → Secure W B D d → Set.range R.nodes ⊆ B →
      ¬ Divides W R D → Tile W (vents W D (Set.range R.nodes)) x y w := escaping_of_barriers barriers carryAcross

theorem crossed :
    open Relations WallRegion Clique Compass in
    open Interior Subdivision Grid GroupOptimization.DeltaModularIP.Shared.Wall in
    open Tracks in
    ∀ {M V : Type} (a b : M → V) (X : Set M) (h g : ℕ) (W : Drawing a b X h)
      (R : Drawing a b X g) (D : Set V) (d x y w i j : ℕ),
      Fit h x y w i j g d → Aligned W R i j → Grounded R D → Confined W R D →
      Cross R (yard R D) → Tile W (vents W D (Set.range R.nodes)) x y w := crossed_of_rays rays

theorem badTile :
    open Relations WallRegion Clique Compass in
    open Interior Subdivision Grid GroupOptimization.DeltaModularIP.Shared.Wall in
    open Tracks in
    ∀ {M V : Type} (a b : M → V) (X : Set M) (h g : ℕ) (W : Drawing a b X h)
      (R : Drawing a b X g) (B D : Set V) (d x y w i j : ℕ),
      Fit h x y w i j g d → Aligned W R i j → Secure W B D d → Set.range R.nodes ⊆ B →
      ¬ Good W R D → Tile W (vents W D (Set.range R.nodes)) x y w := by
  intro M V a b X h g W R B D d x y w i j fit placed safe sub bad
  by_cases sep : Divides W R D
  · have clear := safe.1.mono_left sub
    have base := ground a b X g R D fit.high fit.odd clear
    have confined := confine a b X h g W R D base placed.sub placed.stays sep
    exact crossed a b X h g W R D d x y w i j fit placed base confined
      (by_contra fun no ↦ bad ⟨clear,sep,no⟩)
  exact escaping a b X h g W R B D d x y w i j fit placed safe sub sep

end GroupOptimization.DeltaModularIP.Shared.WallGraph

end

/-! # Separation of confined subwall components -/

namespace GroupOptimization.DeltaModularIP.Shared.WallGraph

theorem separate :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations WallRegion Clique Compass in
    open Interior Subdivision Grid GroupOptimization.DeltaModularIP.Shared.Wall in
    open Tracks in
    ∀ {M V : Type} (a b : M → V) (X : Set M) (h g k : ℕ) (W : Drawing a b X h)
      (R : Drawing a b X g) (T : Drawing a b X k) (D : Set V), Grounded R D → Grounded T D →
      Set.range R.nodes ⊆ Set.range W.nodes → Set.range T.nodes ⊆ Set.range W.nodes →
      Confined W R D → Confined W T D → Disjoint (Set.range R.nodes) (Set.range T.nodes) →
        Disjoint (yard R D) (yard T D) := by
  intro M V a b X h g k W R T D gr gt subR subT confR confT dis
  have missR : Disjoint (Set.range R.nodes) (yard T D) :=
    Set.disjoint_left.mpr fun _ hr ht ↦ Set.disjoint_left.mp dis hr (confT ⟨ht,subR hr⟩)
  have missT : Disjoint (yard R D) (Set.range T.nodes) :=
    Set.disjoint_left.mpr fun _ hr ht ↦ Set.disjoint_left.mp dis (confR ⟨hr,subT ht⟩) ht
  apply Set.disjoint_left.mpr
  intro v hr ht
  have inR : v ∈ room R D := by
    rw [← gr.diff]
    exact ⟨hr,fun ⟨u,_,eq⟩ ↦ Set.disjoint_left.mp missR ⟨u,eq⟩ ht⟩
  have inT : v ∈ room T D := by
    rw [← gt.diff]
    exact ⟨ht,fun ⟨u,_,eq⟩ ↦ Set.disjoint_left.mp missT hr ⟨u,eq⟩⟩
  have sub : room T D ⊆ room R D := by
    apply gt.comp.tied.closed _ inT inR
    intro x _ hx y hy edge
    apply gr.comp.extend x hx y _ edge
    rintro (del|⟨u,_,eq⟩)
    · exact gt.comp.within hy (.inl del)
    exact Set.disjoint_left.mp missR ⟨u,eq⟩ (.inr hy)
  obtain ⟨_,_,_,⟨u,_,coreT⟩,_⟩ := inT
  exact Set.disjoint_left.mp missT (.inr (sub (gt.comp.contains coreT))) coreT.1

end GroupOptimization.DeltaModularIP.Shared.WallGraph

/-! # Passing from two dividing subwalls to two separate compasses -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.WallGraph

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem fromPair :
    open Relations WallRegion Clique Compass in
    open Interior Subdivision Grid GroupOptimization.DeltaModularIP.Shared.Wall in
    open Tracks in
    DividingPair → Twin := by
  intro pair p
  obtain ⟨k,get⟩ := pair p
  refine ⟨k,?_⟩
  intro r
  obtain ⟨s₀,find⟩ := get r
  refine ⟨s₀,?_⟩
  intro s big odd M V _ _ a b X live lacks W
  obtain ⟨D,g,R,bound,high,large,parity,apart,info⟩ := find s big odd a b X live lacks W
  have inD (i) := ground a b X g (R i) D high parity (info i).2.2.1
  have cut (i) := confine a b X s g W (R i) D (inD i) (info i).1 (info i).2.1
    (info i).2.2.2.1
  refine ⟨D,fun i ↦ yard (R i) D,fun i ↦ outline (R i),bound,?_,?_⟩
  · exact separate a b X s g g W _ _ D (inD 0) (inD 1) (info 0).1 (info 1).1
      (cut 0) (cut 1) apart
  exact fun i ↦ ⟨(inD i).zone,enclose a b X g (R i) D r high parity large
    (info i).2.2.1 (info i).2.2.2.2⟩

end GroupOptimization.DeltaModularIP.Shared.WallGraph

end

/-! # Two consecutive arrays of test walls with a common horizontal spacing -/

namespace GroupOptimization.DeltaModularIP.Shared.WallGraph

/-- Even stride keeps every translation parity-preserving. The second array
uses the next block of row positions in the same progression. -/
theorem twoArrays :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations WallRegion Clique Compass in
    open Interior Subdivision Grid GroupOptimization.DeltaModularIP.Shared.Wall in
    open Tracks in
    ∀ p g d : ℕ, 5 ≤ g → g%2 = 1 → ∃ l, ∀ h t, 1 ≤ t → t+l < h →
      ∃ (w : ℕ) (x : Fin p → ℕ) (y : Fin 2 → Fin p → ℕ),
        (∀ k, TestArray h g d t l w x (y k)) ∧ ∀ i j, y 0 i + w < y 1 j := by
  intro p g d high odd
  let s := g+d+14
  let w := 2*(g+d+12)
  let l := 2+2*(s*(2*p))
  refine ⟨l, ?_⟩
  intro h t pos space
  let axis (k : Fin 2) (i : Fin p) := t+2+2*(s*(k.val*p+i.val))
  have lineup (k : Fin 2) : Lineup (axis k) w := by
    constructor
    · intro i j lt
      have le := Nat.mul_le_mul_left s
        (show k.val*p+i.val+1 ≤ k.val*p+j.val by omega)
      rw [Nat.mul_succ] at le
      unfold axis w
      dsimp [s] at le ⊢
      omega
    intro i j next
    unfold axis w
    rw [← next, ← Nat.add_assoc (k.val*p) i.val, Nat.mul_succ]
    dsimp [s]
    omega
  have cover (k : Fin 2) (i : Fin p) :
      t+2 ≤ axis k i ∧ axis k i + w + 4 ≤ t + l := by
    have offset : k.val*p ≤ p := by
      have le := Nat.mul_le_mul_right p (show k.val ≤ 1 by omega)
      simpa only [one_mul] using le
    have le := Nat.mul_le_mul_left s (show k.val*p+i.val+1 ≤ 2*p by omega)
    rw [Nat.mul_succ] at le
    unfold axis w l
    dsimp [s] at le ⊢
    omega
  refine ⟨w, axis 0, axis, ?_, ?_⟩
  · intro k
    refine ⟨lineup 0, lineup k, ?_, ?_, ?_⟩
    · intro r c
      obtain ⟨xl, xr⟩ := cover 0 c
      obtain ⟨yt, yb⟩ := cover k r
      refine ⟨⟨by omega, by omega, by omega, by omega, by unfold w; omega⟩,
        le_rfl, le_rfl, ?_, ?_, ?_, high, odd⟩
      · unfold w
        omega
      · unfold w
        omega
      unfold axis
      omega
    · intro c
      have := cover 0 c
      omega
    intro r
    have := cover k r
    omega
  intro i j
  have le := Nat.mul_le_mul_left s (show i.val + 1 ≤ p+j.val by omega)
  rw [Nat.mul_succ] at le
  simp only [axis, Fin.val_zero, Fin.val_one, zero_mul, one_mul, zero_add, w]
  dsimp [s] at le ⊢
  omega

end GroupOptimization.DeltaModularIP.Shared.WallGraph

/-! # Two disjoint tests after a bounded deletion -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.WallGraph

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem tiledClique :
    open Relations WallRegion Clique Compass in
    open Interior Subdivision Grid GroupOptimization.DeltaModularIP.Shared.Wall in
    open Tracks in
    ∀ {M V : Type} (a b : M → V) (X : Set M) (h : ℕ) (W : Drawing a b X h)
      (p w : ℕ) (x y : Fin p → ℕ) (E : Requests p → Set V),
      Lineup x w → Lineup y w → Pairwise (fun i j ↦ Disjoint (E i) (E j)) →
      (∀ i : Requests p, Square h (x i.2) (y i.1) w ∧ x i.2+w+4 < 2*h ∧
        y i.1+w+4 < h ∧ Tile W (E i) (x i.2) (y i.1) w) →
          HasMinor (graph a b) (Clique.gradient p) := tiledClique_of_cells extendTile neighbors chain crissCross

theorem findTest :
    open Relations WallRegion Clique Compass in
    open Interior Subdivision Grid GroupOptimization.DeltaModularIP.Shared.Wall in
    open Tracks in
    ∀ {M V : Type} [Fintype M] (a b : M → V) (X : Set M) (h g : ℕ)
      (W : Drawing a b X h) (D : Set V) (p d t l w : ℕ) (x y : Fin p → ℕ),
      DeviceClique.Lacks p (graph a b) → Secure W (patch W t t l) D d →
      t+l < h → TestArray h g d t l w x y →
        ∃ (i : Fin p) (R : Drawing a b X g), Good W R D ∧ Stays W R ∧
          Set.range R.nodes ⊆ Set.range W.nodes ∧
          ∀ z, W.nodes z ∈ Set.range R.nodes → y i < row (owner W.d z) ∧
            row (owner W.d z) ≤ y i + w := findTest_of_array badTile tiledClique

theorem dividingPair : DividingPair := by
  intro p
  refine ⟨exteriorSize p,?_⟩
  intro r
  let g := 2*r+5
  obtain ⟨l,pack⟩ := twoArrays p g (spacing p) (by omega) (by omega)
  obtain ⟨h₀,clear⟩ := quiet p l
  refine ⟨h₀,?_⟩
  intro h big _ M V _ _ a b X _ miss W
  obtain ⟨D,t,small,left,room,safe⟩ := clear h big a b X miss W
  obtain ⟨w,x,y,layout,gap⟩ := pack h t left room
  choose i R good stays sub located using fun k ↦
    findTest a b X h g W D p _ t l w x (y k) miss safe room (layout k)
  refine ⟨D,g,R,small.le,by omega,by omega,by omega,?_,fun k ↦ ⟨sub k,stays k,good k⟩⟩
  apply Set.disjoint_left.mpr
  intro v first second
  obtain ⟨z,rfl⟩ := sub 0 first
  exact (not_lt_of_ge (located 0 z first).2)
    ((gap (i 0) (i 1)).trans (located 1 z second).1)

theorem twin : Twin := fromPair dividingPair

end GroupOptimization.DeltaModularIP.Shared.WallGraph

end

/-! # The first compression with an uncrossed compass -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.WallGraph

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Compass

theorem flatSelection :
    Flat (@Spokes) := fromWall (@Spokes) (firstCompression twin)

theorem regionSelection :
    WallRegion.Search (@Spokes) := WallGraph.choose (@Spokes) flatSelection

theorem displaySelection :
    Draw (@Spokes) := WallRegion.first (@Spokes) regionSelection

theorem compressed :
    RationalWall.First (@Displayed (@Spokes)) := beginFromGraph (@Spokes) displaySelection

theorem firstStep :
    Wall.Start (@Displayed (@Spokes)) := RationalWall.firstStep _ compressed

theorem toCrossing :
    SecondCompression → Wall.Crossing := Wall.combine _ firstStep

end GroupOptimization.DeltaModularIP.Shared.WallGraph

end
