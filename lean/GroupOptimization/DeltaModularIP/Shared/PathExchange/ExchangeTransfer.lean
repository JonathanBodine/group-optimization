import GroupOptimization.DeltaModularIP.Shared.Detour.Deletion
import GroupOptimization.DeltaModularIP.Shared.PathExchange.ExchangeFlux
import GroupOptimization.DeltaModularIP.Shared.PortCut.Refine

/-! # Comparing the two reductions of a pinned flux image -/

namespace GroupOptimization.DeltaModularIP.Shared.PathExchange

open Binary Module Cap Saturation Replication
open scoped Classical

theorem compare :
    open Finset Matrix Function in
    open Relations Subdivision Detour in
    open PotentialTable TableCut Mark Switch in
    ∀ {F E V : Type} [Fintype F] [Fintype E] [Fintype V] (a z : E → V)
      (L : Submodule ℚ (F ⊕ E → ℚ)) (T : Relations.Rel F V) (H : Set F) (b : ℕ),
      Balanced a z T → distance (modTwo L) (display a z T) ≤ b →
      distance (live a z (dual L) H) (Block.center T (Sum.inl '' H)) ≤ b + Nat.log 2 (rho L) := by
  intro F E V _ _ _ a z L T H b balanced near
  have drop := (offCap (dual L) H).2.2
  rw [rho_dual] at drop
  have base : distance (modTwo (dual L)) (dual (PotentialTable.display a z T)) ≤ b := by
    rw [modTwo_dual,distance_dual]
    exact near
  rw [← canonical a z T H balanced,live,readings]
  apply (distance_map_le _ _ _).trans
  rw [add_comm]
  exact (distance_triangle _ (off F E (ZMod 2) (modTwo (dual L)) H) _).trans
    (Nat.add_le_add drop ((distance_inf_le _ _ _).trans base))

/-- The physical coordinates determine the entire rational flux image. -/
private theorem rankGraph {F E V : Type} [Fintype F] [Fintype E] [Fintype V]
    (a z : E → V) (L : Submodule ℚ (F ⊕ E → ℚ)) (H : Set F)
    (proj : copies L Sum.inr = Subdivision.tension ℚ a z) :
    finrank ℚ (readings a z (dual L) H) = finrank ℚ (copies (off F E ℚ (dual L) H) Sum.inl) := by
  let R := readings a z (dual L) H
  have zero : R ⊓ LinearMap.ker (side F V ℚ) = ⊥ := by
    apply eq_bot_iff.mpr
    rintro x ⟨hx,hk⟩
    exact graph a z L H proj hx R.zero_mem ((LinearMap.mem_ker.mp hk).trans (map_zero _).symm)
  have h := finrank_map_add_finrank_inf_ker R (side F V ℚ)
  rw [zero,finrank_bot,add_zero] at h
  refine h.symm.trans ?_
  unfold R readings
  rw [← Submodule.map_comp]
  rfl

theorem rankControl :
    open Finset Matrix Function in
    open Relations Subdivision Detour in
    open PotentialTable TableCut Mark Switch in
    ∀ {F E V : Type} [Fintype F] [Fintype E] [Fintype V] (a z : E → V)
      (L : Submodule ℚ (F ⊕ E → ℚ)) (H : Set F), copies L Sum.inr = tension ℚ a z →
      let R := readings a z (dual L) H
      let W := live a z (dual L) H
      (finrank ℚ R ≤ finrank (ZMod 2) W + Nat.log 2 (rho L)) ∧
      (∀ S, Mark.rk W S ≤ finrank ℚ (project R S)) := by
  intro F E V _ _ _ a z L H proj
  let Y := off F E ℚ (dual L) H
  constructor
  · have bound : rho Y ≤ rho L := ((offCap (dual L) H).1).trans_eq (rho_dual L)
    obtain ⟨le,loss⟩ := RationalWall.projectionLoss Y (Sum.inl : F → F ⊕ E) Sum.inl_injective
    rw [distance_of_le le,finrank_modTwo] at loss
    have cost := Nat.sub_le_iff_le_add'.mp (loss.trans (Nat.log_mono_right bound))
    refine (rankGraph a z L H proj).trans_le (cost.trans (Nat.add_le_add_right ?_ _))
    have small := Submodule.finrank_map_le (side F V (ZMod 2)) (live a z (dual L) H)
    rw [live,← Submodule.map_comp] at small
    exact small
  intro S
  have sub : live a z (dual L) H ≤ modTwo (readings a z (dual L) H) := parity a z Y
  exact (Submodule.finrank_mono (project_mono sub S)).trans (finrank_project_modTwo_le _ S)

end GroupOptimization.DeltaModularIP.Shared.PathExchange

/-! # Finding enough odd charges after removing the kernel of one list -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PathExchange

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication Subdivision Detour

variable {F E V X I J W : Type} {a z : E → V} {f : E} {C : I → V → ℚ}
    {n k d m b p h : ℕ} {K : Type} [Field K]

open PotentialTable TableCut Mark Switch

variable {T : Relations.Rel F V} {A B : Set V} {Y : Set W} {own : V → W}

variable {L : Submodule ℚ (F ⊕ E → ℚ)} {U : Relations.Rel F E} {H : Set F}

variable [Fintype F] [Fintype E] [Fintype V]

private theorem rank_on_live (A : Set V) (U : Relations.Rel F V) :
    Mark.rk U (Sum.inr '' A) ≤ {v ∈ A | ∃ w ∈ U, w (.inr v) ≠ 0}.ncard := by
  let B := {v ∈ A | ∃ w ∈ U, w (.inr v) ≠ 0}
  let sel := Sum.inr (α := F) (β := V)
  have small : U ⊓ LinearMap.ker (restrictCoords (ZMod 2) (sel '' B)) ≤
      U ⊓ LinearMap.ker (restrictCoords (ZMod 2) (sel '' A)) := by
    rintro w ⟨hw,miss⟩
    refine ⟨hw,LinearMap.mem_ker.mpr ?_⟩
    funext j
    obtain ⟨_,⟨v,hv,rfl⟩⟩ := j
    change w (.inr v) = 0
    by_contra live
    exact live (congrFun (LinearMap.mem_ker.mp miss) ⟨_,v,⟨hv,w,hw,live⟩,rfl⟩)
  have le := Submodule.finrank_mono small
  have big := finrank_map_add_finrank_inf_ker U (restrictCoords (ZMod 2) (sel '' A))
  have few := finrank_map_add_finrank_inf_ker U (restrictCoords (ZMod 2) (sel '' B))
  refine le_trans (b := Mark.rk U (sel '' B)) ?_
    ((Grid.Capacity.card U _).trans Set.ncard_image_le)
  change finrank (ZMod 2) (U.map (restrictCoords (ZMod 2) (sel '' A))) ≤
    finrank (ZMod 2) (U.map (restrictCoords (ZMod 2) (sel '' B)))
  omega

omit [Fintype F] [Fintype V] in
private theorem more (a z : E → V) (L : Submodule ℚ (F ⊕ E → ℚ)) (H J : Set F) :
    readings a z L (H ∪ J) ≤ off F V ℚ (readings a z L H) J := by
  rintro _ ⟨w,⟨hw,zero⟩,rfl⟩
  have atZero (i) (hi : i ∈ H ∪ J) : w (.inl i) = 0 :=
    congrFun (LinearMap.mem_ker.mp zero) ⟨_,i,hi,rfl⟩
  constructor
  · refine ⟨w,⟨hw,LinearMap.mem_ker.mpr ?_⟩,rfl⟩
    funext i
    obtain ⟨_,⟨i,hi,rfl⟩⟩ := i
    exact atZero i (.inl hi)
  apply LinearMap.mem_ker.mpr
  funext i
  obtain ⟨_,⟨i,hi,rfl⟩⟩ := i
  exact atZero i (.inr hi)

private theorem projected {X Y : Relations.Rel F V}
    (dist : distance X Y ≤ k) (Z : Set (F ⊕ V)) :
    Mark.rk Y Z ≤ Mark.rk X Z + k := by
  rw [distance_comm] at dist
  exact (finrank_le_finrank_add_distance (project Y Z) (project X Z)).trans
    (Nat.add_le_add_left ((distance_project_le Y X Z).trans dist) _)

theorem transfer :
    ∀ {F E V : Type} [Fintype F] [Fintype E] [Fintype V] (a z : E → V)
      (L : Submodule ℚ (F ⊕ E → ℚ)) (T : Relations.Rel F V) (A B : Set V) (d b : ℕ),
      rho L ≤ d → copies L Sum.inr = tension ℚ a z → Balanced a z T →
      distance (modTwo L) (display a z T) ≤ b → trial T A B →
        ∃ H : Set F,
          finrank ℚ (readings a z (dual L) H) ≤ A.ncard + reserve b d ∧
          (∀ w ∈ readings a z (dual L) H, (∀ v ∈ B, w (.inr v) = 0) → w = 0) ∧
          A.ncard ≤ {v ∈ A | oddAt a z (dual L) H v}.ncard + reserve b d := by
  intro F E V _ _ _ a z L T A B d b cap exactSteps bal close tr
  obtain ⟨H,dim,left,right⟩ := tr
  let W := live a z (dual L) H
  let R := readings a z (dual L) H
  let Q := Block.center T (Sum.inl '' H)
  let c := Nat.log 2 d
  have near : distance W Q ≤ b + c :=
    (PathExchange.compare a z L T H b bal close).trans (Nat.add_le_add_left (Nat.log_mono_right cap) _)
  obtain ⟨lim,rank⟩ := rankControl a z L H exactSteps
  have upper : finrank ℚ R ≤ A.ncard + b + 2*c := by
    have cap' : Nat.log 2 (rho L) ≤ c := Nat.log_mono_right cap
    have le := finrank_le_finrank_add_distance W Q
    change finrank (ZMod 2) Q = A.ncard at dim
    change finrank ℚ R ≤ finrank (ZMod 2) W + _ at lim
    omega
  have enough : A.ncard ≤ finrank ℚ (project R (Sum.inr '' B)) + (b + c) := by
    rw [← dim,← show Mark.rk Q (Sum.inr '' B) = _ from right]
    exact (projected near _).trans (Nat.add_le_add_right (rank _) _)
  obtain ⟨J,small,faith⟩ := extraPins R B (graph a z L H exactSteps)
  have size : J.ncard ≤ 2*b + 3*c := by omega
  have sub := more a z (dual L) H J
  refine ⟨H ∪ J,?_,fun w hw ↦ faith w (sub hw),?_⟩
  · refine (Submodule.finrank_mono (sub.trans inf_le_left)).trans (upper.trans ?_)
    change A.ncard + b + 2*c ≤ A.ncard + (3*b + 4*c)
    omega
  let W' := live a z (dual L) (H ∪ J)
  have change : distance W' W ≤ J.ncard :=
    (distance_map_le _ _ (flux F (ZMod 2) a z)).trans (nested (dual L) H J).2
  have total : distance W' Q ≤ reserve b d := by
    have sum := distance_triangle W' W Q
    change distance W' Q ≤ 3*b + 4*c
    omega
  change A.ncard ≤ {v ∈ A | ∃ w ∈ W', w (.inr v) ≠ 0}.ncard + reserve b d
  calc
    _ = Mark.rk Q (Sum.inr '' A) := dim.symm.trans (Eq.symm left)
    _ ≤ _ := (projected total _).trans (Nat.add_le_add_right (rank_on_live A W') _)

end GroupOptimization.DeltaModularIP.Shared.PathExchange

end

/-! # Counting tested vertices independently of the exchanged path length -/

namespace GroupOptimization.DeltaModularIP.Shared.PathExchange

open Binary Function Subdivision Detour Switch
open scoped Classical

theorem pathCount :
    open Finset Matrix Module Cap Saturation in
    open Relations Replication in
    open PotentialTable in
    ∀ d p b : ℕ, ∃ h k : ℕ, ∀ {F E V : Type} [Fintype F] [Fintype E] [Fintype V]
      (a z : E → V) (D : E → ℕ) (f : E) (L : Submodule ℚ (F ⊕ Steps D → ℚ))
      (T : Relations.Rel F (Nodes V D)) (S : Set (Survive V D f)),
      rho L ≤ d → copies L Sum.inr = paths ℚ a z D →
      ¬ HasMinor (modTwo L) (Clique.gradient p) → Bypass a z f →
      Balanced (source a D) (target z D) T →
      distance (modTwo L) (display (source a D) (target z D) T) ≤ b →
      Sum.inl (a f) ∉ S → Sum.inl (z f) ∉ S →
      Mobile (source a (shorten D f)) (target z (shorten D f)) S h →
      trial T (nodes V D f '' S) (Set.range (internal V D f)) → S.ncard ≤ k := by
  intro d p b
  obtain ⟨h,c,count⟩ := Detour.onMinor d p
  refine ⟨h,3 * reserve b d + 1 + c,?_⟩
  intro F E V _ _ _ a z D f L T S cap proj ban bypass balanced near ha hz mobile test
  obtain ⟨H,rank,detect,large⟩ := transfer (source a D) (target z D) L T
    (nodes V D f '' S) (Set.range (internal V D f)) d b cap proj balanced near test
  have path : AtPath D f (readings (source a D) (target z D) (dual L) H) := by
    intro w hw zero
    apply detect w hw
    rintro _ ⟨j,rfl⟩
    exact zero j
  obtain ⟨J,inst,C,size,neutral,minor,odd⟩ := run a z D f L H proj bypass path
  let Y := {v ∈ S | oddAt (source a D) (target z D) (dual L) H (nodes V D f v)}
  have move : Mobile (source a (shorten D f)) (target z (shorten D f)) Y h := by
    intro R I _ _ budget x g inj sub
    exact mobile budget x g inj (fun _ hx ↦ (sub hx).1)
  have directBypass : Bypass (source a (shorten D f)) (target z (shorten D f))
      (direct D f) := subdivided a z (shorten D f) f (by simp [shorten]) bypass
  have bound := count _ _ _ C Y (.inl (a f)) L (fun hv ↦ ha hv.1) cap ban
    directBypass neutral minor move (fun v hv ↦ odd v
      (fun eq ↦ ha (eq ▸ hv.1)) (fun eq ↦ hz (eq ▸ hv.1)) hv.2)
  have inj : Injective (nodes V D f) := fun _ _ eq ↦
    Sum.inl.inj ((labels (V := V) D f).1.1 (a₁ := .inl _) (a₂ := .inl _) eq)
  have eq : {v ∈ nodes V D f '' S | oddAt (source a D) (target z D) (dual L) H v} =
      nodes V D f '' Y := by
    ext v
    constructor
    · rintro ⟨⟨u,hu,rfl⟩,live⟩
      exact ⟨u,⟨hu,live⟩,rfl⟩
    rintro ⟨u,hu,rfl⟩
    exact ⟨⟨u,hu.1,rfl⟩,hu.2⟩
  rw [eq] at large
  simp only [Set.ncard_image_of_injective _ inj] at rank large
  omega

end GroupOptimization.DeltaModularIP.Shared.PathExchange

/-! # Retaining a sublist of a pinned trial and splitting it by colors -/

namespace GroupOptimization.DeltaModularIP.Shared.PathExchange

open Module Binary Mark TableCut PotentialTable Switch Relations
open scoped Classical

/-- Removing demands from a tight left list loses exactly their count
in the minimum order. Assigning all physical labels to the right is tight. -/
private theorem thin_minimum {E : Type} [Fintype E] {U : Space E} {P A C : Set E}
    (lower : Lower U P A C A.ncard) (Y : Set E) (sub : Y ⊆ A) :
    MinimumOrder U P Y C Y.ncard := by
  have low : Lower U P Y C Y.ncard := by
    intro D hd
    have cover : A ∪ D ⊆ (Y ∪ D) ∪ (A \ Y) := by
      rintro e (ha|h)
      · by_cases hit : e ∈ Y
        · exact .inl (.inl hit)
        exact .inr ⟨ha,hit⟩
      exact .inl (.inr h)
    have rank := (Linking.mono U cover).trans
      ((Grid.Capacity.subadd U _ _).trans (Nat.add_le_add_left (Grid.Capacity.card U _) _))
    have bound := lower D hd
    have size := Set.ncard_inter_add_ncard_sdiff_eq_ncard A Y
    rw [Set.inter_eq_self_of_subset_right sub] at size
    unfold cost at bound ⊢
    omega
  refine ⟨low,∅,Set.empty_subset _,le_antisymm ?_ (low ∅ (Set.empty_subset _))⟩
  rw [cost,Set.union_empty,add_comm]
  exact Nat.add_le_add (finrank_project_le U _) (Grid.Capacity.card U _)

theorem thinTrial :
    open Finset Matrix Function Cap Saturation in
    open Replication Subdivision Detour in
    ∀ {F V : Type} [Fintype F] [Fintype V] (T : Relations.Rel F V)
      (A C H : Set (F ⊕ V)) (B : Set V) (m : ℕ),
      Faithful T → A.ncard = m → C ⊆ Sum.inr '' B → Shows T (physical F V) A C m H →
        ∀ Y : Set V, Sum.inr '' Y ⊆ A → trial T Y B := by
  intro F V _ _ T A C H B m faith size right pins Y sub
  have full (S : Set (F ⊕ V)) : Spans T (physical F V ∪ S) :=
    le_antisymm (finrank_project_le T _) ((PortCut.spans faith).ge.trans
      (Linking.mono T Set.subset_union_left))
  have lower := converse T _ _ _ H m pins
  rw [← size] at lower
  have opt := thin_minimum lower _ sub
  rw [Set.ncard_image_of_injective _ Sum.inr_injective] at opt
  obtain ⟨Q,showing⟩ := TableCut.expose T _ _ C _ (full _) (full _) opt
  obtain ⟨rank,span,other⟩ := kernel T _ _ _ _ _ showing
  refine ⟨Sum.inl ⁻¹' Q,?_⟩
  have back : Sum.inl '' (Sum.inl ⁻¹' Q) = Q :=
    Set.image_preimage_eq_of_subset showing.1
  rw [back]
  exact ⟨rank,span,le_antisymm (finrank_project_le _ _)
    (other.ge.trans (Linking.mono _ right))⟩

private theorem count_union {V J : Type} [Fintype V] [Fintype J] {m : ℕ}
    (Y : J → Set V) (bound : ∀ j, (Y j).ncard ≤ m) (D : Set J) :
    (⋃ j ∈ D, Y j).ncard ≤ D.ncard * m := by
  induction D,Set.toFinite D using Set.Finite.induction_on with
  | empty => simp
  | @insert j D fresh _ ih =>
    rw [Set.biUnion_insert,Set.ncard_insert_of_notMem fresh,Nat.succ_mul,add_comm]
    exact (Set.ncard_union_le _ _).trans (Nat.add_le_add (bound j) ih)

theorem colorTrials :
    open Finset Matrix Function Cap Saturation in
    open Replication Subdivision Detour in
    ∀ {F V W J : Type} [Fintype F] [Fintype V] [Fintype J] (T : Relations.Rel F V)
      (own : V → W) (X : Set W) (B : Set V) (near : W → W → Prop) (c : W → J) (m : ℕ),
      Faithful T → (∀ P Q, near P Q → c P = c Q → P = Q) →
      (∀ Y : Set V, Y ⊆ own ⁻¹' X → Apart own near Y → trial T Y B → Y.ncard ≤ m) →
        PortCut.RankTest T own X B (Fintype.card J * m) := by
  intro F V W J _ _ _ T own X B near c m faith color test A C H k allowed size _ pins
  let Y (j : J) := {v : V | Sum.inr v ∈ A ∧ c (own v) = j}
  have small (j : J) : (Y j).ncard ≤ m := by
    refine test (Y j) ?_ ?_ (thinTrial T A C H B k faith size allowed.2 pins _ ?_)
    · intro v hv
      obtain ⟨w,hw,eq⟩ := allowed.1.1 hv.1
      exact Sum.inr.inj eq ▸ hw
    · intro v hv w hw close
      exact allowed.1.2 v w hv.1 hw.1 (color _ _ close (hv.2.trans hw.2.symm))
    rintro _ ⟨v,hv,rfl⟩
    exact hv.1
  have cover : A ⊆ Sum.inr '' (⋃ j ∈ Set.univ, Y j) := by
    intro e he
    obtain ⟨v,_,rfl⟩ := allowed.1.1 he
    exact ⟨v,Set.mem_biUnion (Set.mem_univ (c (own v))) ⟨he,rfl⟩,rfl⟩
  have high := Set.ncard_le_ncard cover
  rw [size,Set.ncard_image_of_injective _ Sum.inr_injective] at high
  have bound := count_union Y small Set.univ
  rw [Set.ncard_univ,Nat.card_eq_fintype_card] at bound
  exact high.trans bound

end GroupOptimization.DeltaModularIP.Shared.PathExchange

/-! # Uniform control on a path of arbitrary length -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PathExchange

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication Subdivision Detour

variable {F E V X I J W : Type} {a z : E → V} {f : E} {C : I → V → ℚ}
    {n k d m b p h : ℕ} {K : Type} [Field K]

open Tracks Wall Perimeter PortCut

variable {r : ℕ} {D : Link r → ℕ} {l : Link r} {P Q : Site r}

open Switch PotentialTable

variable {T : Relations.Rel F (Mark D)} {Y X : Set (Site r)} {A : Set (Mark D)}

theorem windowTest :
    ∀ d p b, ∃ k, ∀ {F : Type} [Fintype F] (r : ℕ) (D : Link r → ℕ)
      (L : Submodule ℚ (F ⊕ Steps D → ℚ)) (T : Relations.Rel F (Mark D)),
      10 ≤ r → RationalWall.Input d p D L → Faithful T → EvenMarks T →
      distance (modTwo L) (wallSpace D T) ≤ b →
      ∀ (X : Set (Site r)) (l : Link r), X ⊆ window r → lo r l ∉ X → hi r l ∉ X →
        RankTest T (owner D) X (internalMarks D l) k := by
  intro d p b
  obtain ⟨h,k,bound⟩ := pathCount d p b
  refine ⟨Fintype.card (Shade (radius h)) * (k+1),?_⟩
  intro F _ r D L T tall hyp faith ev dist X l middle loff hoff
  have proper := colors r (radius h)
  refine colorTrials T (owner D) X (internalMarks D l) (far (radius h)) (shade (radius h))
    (k+1) faith (fun P _ near ↦ proper.unique (proper.self P) near) ?_
  intro A sub apart tr
  by_cases small : A.ncard ≤ 1
  · omega
  obtain ⟨S,eq,hl,hr,moves⟩ := reposition r h D l A (by
    intro v hv
    have mem : owner D v ∈ X := sub hv
    exact ⟨middle mem,fun e ↦ loff (e ▸ mem),fun e ↦ hoff (e ▸ mem)⟩) apart (by omega)
  rw [← eq] at tr ⊢
  exact le_trans Set.ncard_image_le (Nat.le_succ_of_le
    (bound (lo r) (hi r) D l L T S hyp.1 hyp.2.1 hyp.2.2
      (wallBypass r l tall) (wallBalance r D l T tall ev) dist hl hr moves tr))

end GroupOptimization.DeltaModularIP.Shared.PathExchange

end
