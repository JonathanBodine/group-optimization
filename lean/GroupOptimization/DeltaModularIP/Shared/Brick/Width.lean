import GroupOptimization.DeltaModularIP.Shared.Brick.Model
import GroupOptimization.DeltaModularIP.Shared.Device.StarSlots
import GroupOptimization.DeltaModularIP.Shared.PartialDevice.Append
import GroupOptimization.DeltaModularIP.Shared.Subdivision.PathSum

/-! # Lower bounds from a tangle and from retained labels -/

namespace GroupOptimization.DeltaModularIP.Shared.Brick

open Binary Module Relations
open scoped Classical

theorem tangleWidth :
    open Finset Matrix Function Cap Saturation in
    open Replication Block in
    ∀ {E : Type} [Fintype E] (U : Space E) (w : ℕ) (P : Set E → Prop),
      Flag.Tangle U w P → w < branchWidth U := by
  intro E _ U w P tangle
  have small (S : Set E) (tree : Layout U w S) : P S := by
    induction tree with
    | @leaf S size _ =>
      rcases S.eq_empty_or_nonempty with eq | ⟨i,hi⟩
      · rw [eq]
        exact tangle.empty
      rw [Nat.card_coe_set_eq,Set.ncard_le_one_iff_subsingleton] at size
      rw [size.eq_singleton_of_mem hi]
      exact tangle.single i
    | fork _ left right cut ih it =>
      exact tangle.union left.cut_le right.cut_le ih it cut
  exact lt_of_not_ge fun low ↦ tangle.not_univ (small _ ((branchWidth_le_iff U w).mp low))


end GroupOptimization.DeltaModularIP.Shared.Brick

/-! # Independent boundary tests in each colour class -/

namespace GroupOptimization.DeltaModularIP.Shared.Brick

open Binary Relations PartialDevice Finset
open scoped Classical

variable {E J C : Type} [Fintype E] [Fintype J] {U : Space E} {b : J → Set E} {c : J → C}

omit [Fintype E] in
private theorem embed_read (S : Set E) (x : Bits E) :
    embed S (restrictCoords (ZMod 2) S x) = S.indicator x := by
  funext i
  by_cases hi : i ∈ S <;> simp [embed,restrictCoords,Set.indicator,hi]

/-- On one colour the witnesses give a coordinate system of tests
annihilating all words supported entirely on the chosen shore. -/
private theorem one_colour (detect : Detects U b c) (S : Set E) (a : C) :
    Nat.card ↥{i ∈ mixed b S | c i = a} ≤ cutOrder U S := by
  let A := {i ∈ mixed b S | c i = a}
  choose z hz sub x hx one off using fun i : A ↦ detect S i.val i.property.1
  let test (i : A) : Bits S →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun y ↦ z i ⬝ᵥ embed S y
      map_add' := fun y w ↦ by rw [map_add,dotProduct_add]
      map_smul' := fun r y ↦ by rw [map_smul,dotProduct_smul]; rfl }
  apply card_le_cutOrder_of_forms U S test
  · intro y hy i
    obtain ⟨v,hv,zero,rfl⟩ := mem_sectionSpace.mp hy
    have eq : S.indicator v = v := by
      funext e
      by_cases he : e ∈ S
      · exact Set.indicator_of_mem he v
      exact (Set.indicator_of_notMem he v).trans (congrFun zero ⟨e,he⟩).symm
    change z i ⬝ᵥ embed S (restrictCoords (ZMod 2) S v) = 0
    rw [embed_read,eq,dotProduct_comm]
    exact mem_dual.mp (hz i) v hv
  intro i
  refine ⟨x i,hx i,fun j ↦ ?_⟩
  change z j ⬝ᵥ embed S (restrictCoords (ZMod 2) S (x i)) = _
  rw [embed_read]
  split
  · next eq => subst j; exact one i
  next ne =>
    have zero := off i j.val (j.property.2.trans i.property.2.symm)
      (fun eq ↦ ne (Subtype.ext eq.symm))
    apply sum_eq_zero
    intro e _
    by_cases he : z j e = 0
    · rw [he,zero_mul]
    simp [Set.indicator,zero e (sub j he)]

theorem bound :
    open Matrix Module Function Cap Saturation in
    open Replication Block in
    ∀ {E J C : Type} [Fintype E] [Fintype J] [Fintype C]
      (U : Space E) (b : J → Set E) (c : J → C), Detects U b c →
      ∀ S, (mixed b S).ncard ≤ Nat.card C * cutOrder U S := by
  intro E J C _ _ _ U b c detect S
  calc
    _ = ∑ _i ∈ (mixed b S).toFinset, (1 : ℕ) := by
      rw [sum_const,smul_eq_mul,mul_one,Set.toFinset_card,← Nat.card_eq_fintype_card,
        Nat.card_coe_set_eq]
    _ ≤ ∑ _a : C, cutOrder U S := by
      rw [← sum_fiberwise (mixed b S).toFinset c]
      refine sum_le_sum fun a _ ↦ ?_
      have eq : (mixed b S).toFinset.filter (fun i ↦ c i = a) =
          {i ∈ mixed b S | c i = a}.toFinset := by ext; simp
      rw [sum_const,smul_eq_mul,mul_one,eq,Set.toFinset_card,← Nat.card_eq_fintype_card]
      exact one_colour detect S a
    _ = _ := by rw [sum_const,smul_eq_mul,card_univ,Nat.card_eq_fintype_card]

end GroupOptimization.DeltaModularIP.Shared.Brick

/-! # A common tangle on a rectangular array of bricks -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Brick

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication Block

variable {E I J V C : Type} {U : Space E} {X Y S : Set E} {m n k d w : ℕ}
    {p : I → Set E} {b : Fin m × Fin n → Set E}

theorem tangled :
    ∀ {E I C : Type} [Fintype E] [Fintype I] [Fintype C]
      (U : Space E) (m n d w : ℕ) (p : I → Set E) (b : Fin m × Fin n → Set E)
      (c : Fin m × Fin n → C), ArrayOn b → Paths p b d → Detects U b c →
      Nat.card C*w < m → Nat.card C*w < n →
      1 ≤ limit w (Nat.card C) d → 3 * limit w (Nat.card C) d < Nat.card I →
        Flag.Tangle U w (Small p (limit w (Nat.card C) d)) ∧ w < branchWidth U := by
  intro E I C _ _ _ U m n d w p b c shape paths det hm hn pos large
  have orient : Flag.Tangle U w (Small p (limit w (Nat.card C) d)) := by
    apply tangle _ _ _ _ paths.live paths.separate pos large
    intro S ord
    have few := (bound U b c det S).trans (Nat.mul_le_mul_left _ ord)
    exact (majority _ _ _ shape S _ few hm hn).imp
      (fewHits _ _ _ _ _ paths S _) (fewHits _ _ _ _ _ paths Sᶜ _)
  exact ⟨orient,tangleWidth _ _ _ orient⟩

end GroupOptimization.DeltaModularIP.Shared.Brick

end

/-! # Brick cycles under coordinate projection and series extension -/

namespace GroupOptimization.DeltaModularIP.Shared.Brick

open Binary Relations Replication Block Function

theorem lift :
    open Finset Matrix Module Cap Saturation in
    open scoped Classical in
    ∀ {E I J C : Type} [Fintype E] [Fintype I] (U : Space E) (b : J → Set I) (c : J → C)
      (f : I → E), Injective f → Cycles (copies U f) b c → Cycles U (fun j ↦ f '' b j) c := by
  intro E I J C _ _ U b c f inj h
  have empty : center U ∅ = U := by
    ext x
    simp [Wing.mem_center_iff]
  have duality := Mark.PanelDuality.dual_copies (V := U) (H := ∅) inj (by simp)
  rw [empty,Set.empty_union] at duality
  constructor
  · intro j
    have mem := h.sum j
    rw [duality] at mem
    obtain ⟨z,hz,eq⟩ := mem
    obtain ⟨live,off⟩ := Wing.mem_center_iff.mp hz
    suffices z = (f '' b j).indicator (1 : Bits E) by rwa [← this]
    funext e
    by_cases hit : e ∈ Set.range f
    · obtain ⟨i,rfl⟩ := hit
      have same : f i ∈ f '' b j ↔ i ∈ b j := inj.mem_set_image
      refine (congrFun eq i).trans ?_
      by_cases hi : i ∈ b j
      · rw [Set.indicator_of_mem hi,Set.indicator_of_mem (same.mpr hi)]
        rfl
      rw [Set.indicator_of_notMem hi,Set.indicator_of_notMem (mt same.mp hi)]
    rw [off e hit,Set.indicator_of_notMem (fun he ↦ hit (Set.image_subset_range _ _ he))]
  · intro i j ne same
    apply Set.disjoint_left.mpr
    rintro _ ⟨u,hu,rfl⟩ ⟨v,hv,eq⟩
    exact Set.disjoint_left.mp (h.apart i j ne same) hu (inj eq ▸ hv)
  intro j z hz sub
  have mem : read (ZMod 2) f z ∈ dual (copies U f) := by
    rw [duality]
    refine ⟨z,Wing.mem_center_iff.mpr ⟨hz,?_⟩,rfl⟩
    intro e he
    by_contra nz
    obtain ⟨_,_,i,_,eq⟩ := sub (show e ∈ support z from nz)
    exact he ⟨i,eq⟩
  have small : support (read (ZMod 2) f z) ⊆ zone b c (c j) := by
    intro i hi
    obtain ⟨l,hl,v,hv,eq⟩ := sub (show f i ∈ support z from hi)
    exact ⟨l,hl,inj eq ▸ hv⟩
  rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩
  exact h.flat j _ mem small u hu v hv

theorem series :
    open Finset Matrix Module Cap Saturation in
    open scoped Classical in
    ∀ {E I J C : Type} [Fintype E] [Fintype I] (U : Space E) (W : Space I)
      (b : J → Set I) (c : J → C) (f : E → I), Surjective f → dual U = copies (dual W) f →
        Cycles W b c → Cycles U (fun j ↦ f ⁻¹' b j) c := by
  intro E I J C _ _ U W b c f onto eq h
  constructor
  · intro j
    rw [eq]
    refine ⟨_,h.sum j,?_⟩
    funext e
    by_cases he : f e ∈ b j <;> simp [Set.indicator,he]
  · intro i j ne same
    exact (h.apart i j ne same).preimage f
  intro j z hz sub e he d hd
  rw [eq] at hz
  obtain ⟨x,hx,rfl⟩ := hz
  have small : support x ⊆ zone b c (c j) := by
    intro i hi
    obtain ⟨u,rfl⟩ := onto i
    obtain ⟨l,hl,hu⟩ := sub (show u ∈ support (read (ZMod 2) f x) from hi)
    exact ⟨l,hl,hu⟩
  exact h.flat j _ hx small (f e) he (f d) hd

end GroupOptimization.DeltaModularIP.Shared.Brick

/-! # Detecting a mixed brick while vanishing on the others of its color -/

namespace GroupOptimization.DeltaModularIP.Shared.Brick

open Binary Block Relations Function
open scoped Classical

theorem detect :
    open Finset Matrix Module Cap Saturation in
    open Replication in
    ∀ {E J C : Type} [Fintype E] (U : Space E) (b : J → Set E) (c : J → C),
      Cycles U b c → Detects U b c := by
  intro E J C _ U b c cycles S j mixedJ
  let z := (b j).indicator (1 : Bits E)
  let H := zone b c (c j) \ b j
  have sub : support z ⊆ b j := by
    intro e he
    exact not_not.mp fun out ↦ he (Set.indicator_of_notMem out _)
  have missing : S.indicator z ∉ dual (center U H) := by
    intro mem
    obtain ⟨y,hy,same⟩ := Mark.PanelDuality.dual_center.mp mem
    have confined : support y ⊆ zone b c (c j) := by
      intro e he
      by_contra out
      have off : e ∉ b j := fun h ↦ out ⟨j,rfl,h⟩
      apply he
      rw [same e (fun h ↦ out h.1)]
      by_cases hs : e ∈ S <;> simp [hs,z,off]
    obtain ⟨e,he,out⟩ := Set.not_subset.mp mixedJ.1
    obtain ⟨f,hf,inside⟩ := Set.not_subset.mp mixedJ.2
    have eq := cycles.flat j y hy confined e he f hf
    rw [same e (fun h ↦ h.2 he),same f (fun h ↦ h.2 hf)] at eq
    simp [out,show f ∈ S from not_not.mp inside,z,hf] at eq
  rw [mem_dual] at missing
  push Not at missing
  obtain ⟨x,hx,ne⟩ := missing
  obtain ⟨mem,zero⟩ := Wing.mem_center_iff.mp hx
  refine ⟨z,cycles.sum j,sub,x,mem,?_,?_⟩
  · rw [Device.Words.dot,dotProduct_comm]
    exact (by decide : ∀ u : ZMod 2, u ≠ 0 → u = 1) _ ne
  intro l same diff e he
  exact zero e ⟨⟨l,same,he⟩,Set.disjoint_left.mp (cycles.apart l j diff same) he⟩

end GroupOptimization.DeltaModularIP.Shared.Brick

/-! # Reading a tangle from subdivided brick boundaries -/

namespace GroupOptimization.DeltaModularIP.Shared.Brick

open Binary Relations Replication Subdivision

theorem expand :
    open Finset Matrix Module Function Cap Saturation in
    open scoped Classical in
    open Block in
    ∀ {E I : Type} [Fintype I] (m n h : ℕ) (b : Fin m × Fin n → Set I)
      (d : I → ℕ) (f : Steps d → E), Injective f → ArrayOn b →
      (∀ j, (b j).ncard ≤ h) → (∀ i, ∃ j, i ∈ b j) →
        ArrayOn (expanded f b) ∧ Paths (strands f) (expanded f b) h := by
  intro E I _ m n h b d f inj shape size cover
  have meet (j k : Fin m × Fin n) (hit : (b j ∩ b k).Nonempty) :
      (expanded f b j ∩ expanded f b k).Nonempty := by
    obtain ⟨i,hj,hk⟩ := hit
    exact ⟨f ⟨i,0⟩,⟨⟨i,0⟩,hj,rfl⟩,⟨⟨i,0⟩,hk,rfl⟩⟩
  constructor
  · refine ⟨?_,fun i j l eq ↦ meet _ _ (shape.across i j l eq),
      fun i k j eq ↦ meet _ _ (shape.down i k j eq)⟩
    intro j
    obtain ⟨i,hi⟩ := shape.live j
    exact ⟨_,⟨i,0⟩,hi,rfl⟩
  refine ⟨fun i ↦ ⟨_,⟨i,0⟩,rfl,rfl⟩,?_,?_,?_⟩
  · intro i j ne
    apply Set.disjoint_left.mpr
    rintro _ ⟨u,hu,rfl⟩ ⟨v,hv,eq⟩
    obtain rfl := inj eq
    exact ne ((show v.1 = i from hu).symm.trans hv)
  · intro i
    obtain ⟨j,hj⟩ := cover i
    exact ⟨j,Set.image_mono (Set.preimage_mono (Set.singleton_subset_iff.mpr hj))⟩
  intro j
  refine (Set.ncard_le_ncard ?_).trans (size j)
  rintro i ⟨_,⟨u,hu,rfl⟩,v,hv,eq⟩
  obtain rfl := inj eq
  exact (show v.1 = i from hu) ▸ (show v.1 ∈ b j from hv)

theorem subdivide :
    open Finset Matrix Module Function Cap Saturation in
    open scoped Classical in
    open Block in
    ∀ {E I V C : Type} [Fintype E] [Fintype I] [Fintype C]
      (U : Space E) (a z : I → V) (d : I → ℕ) (f : Steps d → E)
      (m n h w : ℕ) (b : Fin m × Fin n → Set I) (c : Fin m × Fin n → C),
      Injective f → copies U f = paths (ZMod 2) a z d →
      ArrayOn b → (∀ j, (b j).ncard ≤ h) → (∀ i, ∃ j, i ∈ b j) →
      Cycles (tension (ZMod 2) a z) b c →
      Nat.card C*w < m → Nat.card C*w < n →
      1 ≤ limit w (Nat.card C) h → 3 * limit w (Nat.card C) h < Nat.card I →
        Flag.Tangle U w (Small (strands f) (limit w (Nat.card C) h)) ∧ w < branchWidth U := by
  intro E I V C _ _ _ U a z d f m n h w b c inj eq shape size cover cycles hm hn pos large
  obtain ⟨arr,parts⟩ := expand m n h b d f inj shape size cover
  apply tangled U m n h w (strands f) (expanded f b) c arr parts _ hm hn pos large
  apply detect
  apply lift U (fun j ↦ Sigma.fst ⁻¹' b j) c f inj
  rw [eq]
  exact series _ _ b c Sigma.fst (fun i ↦ ⟨⟨i,0⟩,rfl⟩) (pathDual a z d) cycles

end GroupOptimization.DeltaModularIP.Shared.Brick

/-! # Width from a subdivided wall, with an allowance for deleted labels -/

namespace GroupOptimization.DeltaModularIP.Shared.Brick

open Binary Relations Wall
open scoped Classical

theorem wallTangle :
    open Finset Matrix Module Function Cap Saturation in
    open Replication Block in
    open Subdivision Tracks in
    ∀ {E : Type} [Fintype E] (U : Space E) (r w : ℕ) (d : Link r → ℕ) (f : Steps d → E),
      1 ≤ w → height w ≤ r → Injective f → copies U f = paths (ZMod 2) (lo r) (hi r) d →
      Flag.Tangle U w (Small (strands f) (allowance w)) ∧ w < branchWidth U := by
  intro E _ U r w d f pos high inj eq
  obtain ⟨v,e,placed,drawn⟩ := place r
  have colours : Nat.card (Fin 2 × Fin 2) = 4 := by rw [Nat.card_prod,Nat.card_fin]
  unfold height at high
  have room : Nat.card (Fin 2 × Fin 2) * w < r-1 := by rw [colours]; omega
  have size (j : Tile r) : (Set.range (e j)).ncard ≤ 6 := by
    rw [← Set.image_univ]
    exact le_trans Set.ncard_image_le (by rw [Set.ncard_univ,Nat.card_fin])
  have large : 3 * allowance w < Nat.card (Link r) := by
    apply lt_of_lt_of_le _ (many r v e placed drawn)
    have margin : 20*w < r-1 := by omega
    unfold allowance limit
    nlinarith [Nat.mul_self_lt_mul_self margin]
  unfold allowance at large ⊢
  rw [← colours] at large ⊢
  refine subdivide U (lo r) (hi r) d f (r-1) (r-1) 6 w _ shade inj eq
    (meet r v e placed drawn) size (cover r (by omega) v e placed drawn)
    (hex _ _ e v shade (colour r v e placed drawn)) room room ?_ large
  rw [colours]
  unfold limit
  exact Nat.succ_le_of_lt (by positivity)

theorem interiorWidth :
    open Finset Matrix Module Function Cap Saturation in
    open Replication Block in
    open Subdivision Tracks in
    ∀ {E : Type} [Fintype E] (U : Space E) (r w : ℕ), 1 ≤ w → height w ≤ r →
      WallOn U r ∨ WallOn (dual U) r → w < branchWidth U := by
  intro E _ U r w pos high onWall
  rcases onWall with ⟨d,f,inj,eq⟩ | ⟨d,f,inj,eq⟩
  · exact (wallTangle U r w d f pos high inj eq).2
  rw [← branchWidth_dual U]
  exact (wallTangle (dual U) r w d f pos high inj eq).2

end GroupOptimization.DeltaModularIP.Shared.Brick

/-! # Size bounds for free blocks of a wall model -/

namespace GroupOptimization.DeltaModularIP.Shared.Brick

open Binary Block Wall
open scoped Classical

theorem complement :
    open Finset Matrix Module Function Cap Saturation in
    open Relations Replication in
    open Subdivision Tracks in
    open PartialDevice Device in
    ∀ {E : Type} [Fintype E] (r : ℕ) (d : Link r → ℕ) (j : Steps d → E)
      (S : Set E) (b : ℕ), Injective j → Small (strands j) (allowance 10) S →
        allowance 10 + b < (r-1)*(r-1) → b < Sᶜ.ncard := by
  intro E _ r d j S b inj small large
  obtain ⟨v,e,pos,draw⟩ := place r
  have count := many r v e pos draw
  -- Every missed strand contributes a distinct first step to the complement.
  let first := fun l : Link r ↦ j ⟨l,0⟩
  have distinct : Function.Injective first := fun _ _ eq ↦ congrArg Sigma.fst (inj eq)
  have outside : Set.MapsTo first (hit (strands j) S)ᶜ Sᶜ := by
    intro l miss inside
    exact miss ⟨first l,⟨⟨l,0⟩,rfl,rfl⟩,inside⟩
  have bound := Set.ncard_le_ncard_of_injOn first outside distinct.injOn
  have total := Set.ncard_add_ncard_compl (hit (strands j) S)
  unfold Small at small
  omega

theorem sizes :
    open Finset Matrix Module Function Cap Saturation in
    open Relations Replication in
    open Subdivision Tracks in
    open PartialDevice Device in
    ∀ {I E M : Type} [Fintype I] [Fintype E] [Fintype M]
      (U : Space I) (R L : Space E) (i : E → I) (B : Set E) (h : ℕ)
      (r : ℕ) (d : Link r → ℕ) (j : Steps d → E)
      (t : E → E) (s : M → E) (f : Bits E →ₗ[ZMod 2] Bits M) (g : ℕ → ℕ),
      Covered U R i B h → Model R L d j t s f → Injective j →
      Monotone g → Minimum.Controlled U g →
      allowance 10 + g (2+2*h) < (r-1)*(r-1) →
        ∀ c ∈ free t B, (fiber t c).ncard ≤ g (2+2*h) := by
  intro I E M _ _ _ U R L i B h r d j t s f g covered model inj mono control large c free
  obtain ⟨W,Z,pol,near,keep⟩ := covered.inside (fiber t c) free
  obtain ⟨order,small⟩ := model.small c
  have low : cutOrder R (fiber t c) ≤ 2 := by
    rcases model.polarity with rfl | rfl
    · exact order
    rwa [cutOrder_dual] at order
  exact PartialDevice.size R U W Z i (fiber t c) g h 2 covered.embedding keep pol near
    mono control _ Set.Subset.rfl low (complement r d j _ _ inj small large)

end GroupOptimization.DeltaModularIP.Shared.Brick
