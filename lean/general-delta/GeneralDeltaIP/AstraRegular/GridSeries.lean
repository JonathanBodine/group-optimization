import Mathlib.Combinatorics.Pigeonhole
import GeneralDeltaIP.AstraRegular.GridLong

/-! # Repeated coordinates and trimmed nullity -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Regular.FiniteGrid

open Binary Function Module
open Grid (Edge Vertex)
open scoped Classical

open Finset Matrix
open Grid (FullyLinked)

variable {𝕜 : Type} [Field 𝕜]

section

variable {E : Type}

def copies (V : Space 𝕜 E) (e : E) := {i : E | ∀ x ∈ V, x i = x e}

def thick (V : Space 𝕜 E) (h : ℕ) := {e : E | h ≤ (copies V e).ncard}

/-- The long classes in the dual of every restriction have bounded joint
rank. Including copies of the zero column makes no contribution to rank. -/
def Thin [Fintype E] (U : Space 𝕜 E) (d h : ℕ) : Prop :=
  ∀ D, rk (center (dual U) D) (thick (center (dual U) D) h) ≤ d

def Trim [Fintype 𝕜] (U : Space 𝕜 E) (d h : ℕ) : Prop :=
  ∀ A S : Set E, Disjoint A S →
    ∃ Y ⊆ S, Y.ncard ≤ h * Fintype.card 𝕜 ^ nullity (center U A) S ∧
      nullity (center U A) S ≤ nullity (center U A) Y + d

def CoordinateCount (𝕜 : Type) [Field 𝕜] [Fintype 𝕜] : Prop :=
  ∀ {E : Type} [Fintype E] (V : Space 𝕜 E) (S : Set E) (h : ℕ),
    (S \ thick V h).ncard ≤ h * Fintype.card 𝕜 ^ rk V S

def ProjectedNullity (𝕜 : Type) [Field 𝕜] : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (A S : Set E), Disjoint A S →
    nullity (center U A) S = rk (center (dual U) (A ∪ S)ᶜ) S

def Trimming (𝕜 : Type) [Field 𝕜] [Fintype 𝕜] : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (d h : ℕ), Thin U d h → Trim U d h

def LongBundle (𝕜 : Type) [Field 𝕜] [Fintype 𝕜] : Prop :=
  ∀ n l : ℕ, 4 ≤ n → 1 ≤ l → ∃ d : ℕ, 1 ≤ d ∧
    ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (h : ℕ), 1 ≤ h →
      OmitBoth n U → ¬ Thin U d h →
      ∃ P : Set (Set E), P.ncard = l ∧ Bundle U P ∧ ∀ C ∈ P, h ≤ C.ncard

end

section

namespace Series


variable {E : Type} [Fintype E] {U V : Space 𝕜 E} {P : Set (Set E)}
    {C D S : Set E} {i : E}

theorem partners (many : 3 ≤ P.ncard) (C : Set E) :
    ∃ A ∈ P, ∃ B ∈ P, C ≠ A ∧ C ≠ B ∧ A ≠ B := by
  have one : ¬ P ⊆ {C} := by
    intro sub
    have := Set.ncard_le_ncard sub
    rw [Set.ncard_singleton] at this
    omega
  obtain ⟨A,a,out⟩ := Set.not_subset.mp one
  have ca : C ≠ A := Ne.symm out
  have two : ¬ P ⊆ {C,A} := by
    intro sub
    have := Set.ncard_le_ncard sub
    rw [Set.ncard_pair ca] at this
    omega
  obtain ⟨B,b,off⟩ := Set.not_subset.mp two
  refine ⟨A,a,B,b,ca,?_,?_⟩
  · exact fun eq ↦ off (Set.mem_insert_iff.mpr (.inl eq.symm))
  exact fun eq ↦ off (Set.mem_insert_iff.mpr (.inr eq.symm))

theorem avoid (p : Bundle (free U D) P) (many : 3 ≤ P.ncard) : Disjoint (⋃₀ P) D := by
  apply Set.disjoint_left.mpr
  rintro i ⟨C,c,hi⟩ hd
  obtain ⟨A,a,_,_,ne,_⟩ := partners many C
  obtain ⟨x,hx,supp⟩ := p.pair C c A a ne
  rw [free,dual_dual] at hx
  exact (supp.symm.subset (.inl hi)).2 ((mem_center_iff.mp hx).2 i hd)

theorem same (sub : dual U ≤ V) (dep : Dep U S) (hi : i ∈ S) : copies V i ⊆ S := by
  obtain ⟨x,hx,rfl⟩ := dep
  intro j hj
  exact ⟨Set.mem_univ _,(hj x (sub hx)).trans_ne hi.2⟩

theorem contains (sub : dual U ≤ V) (p : Bundle U P) (many : 3 ≤ P.ncard)
    (c : C ∈ P) (hi : i ∈ C) : copies V i ⊆ C := by
  obtain ⟨A,a,B,b,ca,cb,ab⟩ := partners many C
  have left := same sub (p.pair C c A a ca) (show i ∈ C ∪ A from .inl hi)
  have right := same sub (p.pair C c B b cb) (show i ∈ C ∪ B from .inl hi)
  intro j hj
  exact (left hj).resolve_right fun ja ↦ (right hj).elim
    (Set.disjoint_left.mp (p.apart A a C c ca.symm) ja)
    (Set.disjoint_left.mp (p.apart A a B b ab) ja)

theorem meets (detect : center (dual U) S = ⊥) (dep : Dep U C) (ne : C.Nonempty) :
    ∃ i ∈ C, i ∈ S := by
  obtain ⟨x,hx,rfl⟩ := dep
  by_contra! miss
  have pin : x ∈ center (dual U) S := by
    refine mem_center_iff.mpr ⟨hx,fun i his ↦ ?_⟩
    by_contra nz
    exact miss i ⟨Set.mem_univ _,nz⟩ his
  rw [detect,Submodule.mem_bot] at pin
  obtain ⟨i,_,nz⟩ := ne
  exact nz (congrFun pin i)

end Series

end

section

namespace Series

variable {E : Type} [Fintype E] {U V : Space 𝕜 E} {P : Set (Set E)} {h l : ℕ}

theorem select (sub : dual U ≤ V) (p : Bundle U P) (many : 3 ≤ P.ncard)
    (size : P.ncard = l+2) (detect : center (dual U) (thick V h) = ⊥) :
    ∃ Q ⊆ P, Q.ncard = l ∧ ∀ C ∈ Q, h ≤ C.ncard := by
  let short := {C : Set E | C.ncard < h}
  have one : (P ∩ short).Subsingleton := by
    rintro C ⟨c,sc⟩ D ⟨d,sd⟩
    by_contra ne
    obtain ⟨i,hit,hi⟩ := meets detect (p.pair C c D d ne)
      ((p.nonempty C c).mono Set.subset_union_left)
    rcases hit with ic | id
    · exact (not_lt.mpr (le_trans hi (Set.ncard_le_ncard (contains sub p many c ic)))) sc
    exact (not_lt.mpr (le_trans hi (Set.ncard_le_ncard (contains sub p many d id)))) sd
  have := Set.ncard_le_one_iff_subsingleton.mpr one
  have := Set.ncard_inter_add_ncard_sdiff_eq_ncard P short
  obtain ⟨Q,inc,num⟩ := Set.exists_subset_card_eq (show l ≤ (P \ short).ncard by omega)
  exact ⟨Q,inc.trans Set.sdiff_subset,num,fun _ m ↦ not_lt.mp (inc m).2⟩

theorem pin (V : Space 𝕜 E) (T : Set E) :
    ∃ I, rk V T ≤ rk (center V I) Set.univ ∧ center (center V I) T = ⊥ := by
  obtain ⟨I,_,_,full,add⟩ := rank_extend V T Set.univ
  rw [Set.union_univ,rank_univ] at full
  have dim := Padded.dimension V I
  have := Capacity.card V I
  have total := Padded.dimension V (T ∪ I)
  refine ⟨I,?_,Submodule.finrank_eq_zero.mp ?_⟩
  · rw [← rank_univ V] at dim full
    rw [← rank_univ (center V I)] at dim
    omega
  rw [← center_union,Set.union_comm]
  omega

theorem lift {D : Set E} (p : Bundle (free U D) P) (many : 3 ≤ P.ncard) : Bundle U P := by
  have dis := avoid p many
  refine ⟨p.toPieces, fun S sub dep ↦ p.whole S sub ((Dep.free_iff (dis.mono_left sub)).mpr dep),
    fun C c B b ne ↦ ?_⟩
  have sub := Set.union_subset (Set.subset_sUnion_of_mem c) (Set.subset_sUnion_of_mem b)
  exact (Dep.free_iff (dis.mono_left sub)).mp (p.pair C c B b ne)

end Series

theorem longBundle [Fintype 𝕜] : LongBundle 𝕜 := by
  intro n l hn hl
  obtain ⟨d,hd,extract⟩ := bundleExtraction (𝕜 := 𝕜) n (l+2) hn (by omega)
  refine ⟨d,hd,?_⟩
  intro E _ U h _ exc fail
  obtain ⟨D,big⟩ := not_forall.mp fail
  let V := center (dual U) D
  obtain ⟨I,keep,detect⟩ := Series.pin V (thick V h)
  let W := free U (D ∪ I)
  have eq : dual W = center V I := by
    unfold W V
    rw [free,dual_dual,center_union]
  have high : d ≤ nullity W Set.univ := by
    rw [nullity_univ,eq]
    exact (lt_of_not_ge big).le.trans keep
  obtain ⟨P,size,p⟩ := extract W (paddedExclusion n U (D ∪ I) exc).2 high
  have many : 3 ≤ P.ncard := by omega
  have sub : dual W ≤ V := eq.trans_le inf_le_left
  rw [← eq] at detect
  obtain ⟨Q,inc,num,long⟩ := Series.select sub p many size detect
  have lifted := Series.lift p many
  exact ⟨Q,num,lifted.subset inc,long⟩

end

section

/-- Each surviving coordinate labels a linear functional on the projection.
No functional labels more than the allowed number of coordinates. -/
theorem coordinateCount [Fintype 𝕜] : CoordinateCount 𝕜 := by
  intro E _ V S h
  let W := project V S
  let col (i : E) : W →ₗ[𝕜] 𝕜 :=
    if hi : i ∈ S then (LinearMap.proj (⟨i,hi⟩ : S)).comp W.subtype else 0
  let _ := Fintype.ofInjective (fun f : W →ₗ[𝕜] 𝕜 ↦ (f : W → 𝕜))
    DFunLike.coe_injective
  let Y := S \ thick V h
  by_contra! bad
  have size : (univ : Finset (W →ₗ[𝕜] 𝕜)).card * h < Y.toFinset.card := by
    rw [card_univ,Module.card_eq_pow_finrank (K := 𝕜) (V := W →ₗ[𝕜] 𝕜),
      Module.finrank_linearMap,Module.finrank_self,mul_one,mul_comm,
      Set.toFinset_card,← Nat.card_eq_fintype_card (α := Y),Nat.card_coe_set_eq]
    exact bad
  obtain ⟨f,_,many⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (f := col) (fun _ _ ↦ mem_univ _) size
  obtain ⟨e,he⟩ := card_pos.mp ((Nat.zero_le _).trans_lt many)
  obtain ⟨ey,eq⟩ := mem_filter.mp he
  have live : e ∈ Y := Set.mem_toFinset.mp ey
  apply live.2
  change h ≤ (copies V e).ncard
  rw [← Nat.card_coe_set_eq,Nat.card_eq_fintype_card,← Set.toFinset_card]
  refine many.le.trans (card_le_card ?_)
  intro i hi
  obtain ⟨iy,same⟩ := mem_filter.mp hi
  have inside : i ∈ Y := Set.mem_toFinset.mp iy
  have agree := same.trans eq.symm
  simp only [col,dite_eq_left inside.1,dite_eq_left live.1] at agree
  apply Set.mem_toFinset.mpr
  intro x hx
  exact DFunLike.congr_fun agree ⟨_,mem_project.mpr ⟨x,hx,rfl⟩⟩

/-- The nullity added by the free labels equals their dual rank after
pinning everything outside the two sets. -/
theorem projectedNullity : ProjectedNullity 𝕜 := by
  intro E _ U A S dis
  have full := nullity_add_dual_rank U (A ∪ S)
  have base := nullity_add_dual_rank U A
  have pin := Outside.pin_rank U A S
  rw [Set.union_comm] at pin
  have dualPin := Outside.pin_rank (dual U) (A ∪ S)ᶜ S
  have eq : S ∪ (A ∪ S)ᶜ = Aᶜ := by
    ext i
    have : i ∈ A → i ∈ S → False := fun a s ↦ Set.disjoint_left.mp dis a s
    simp only [Set.mem_union,Set.mem_compl_iff]
    tauto
  rw [eq] at dualPin
  have := Capacity.card U A
  have := Capacity.card U (A ∪ S)
  unfold nullity at base full ⊢
  rw [Set.ncard_union_eq dis] at full
  omega

theorem nullity_loss {E : Type} [Fintype E] (U : Space 𝕜 E) {A S Y : Set E}
    (dis : Disjoint A S) (sub : Y ⊆ S) :
    nullity (center U A) S = nullity (center U A) Y +
      rk (center (dual U) (A ∪ S)ᶜ) (S \ Y) := by
  rw [projectedNullity U A S dis,projectedNullity U A Y (dis.mono_right sub)]
  have outside : (A ∪ Y)ᶜ = (A ∪ S)ᶜ ∪ (S \ Y) := by
    ext i
    have : i ∈ A → i ∈ S → False := fun a s ↦ Set.disjoint_left.mp dis a s
    have le : i ∈ Y → i ∈ S := fun iy ↦ sub iy
    simp only [Set.mem_union,Set.mem_compl_iff,Set.mem_sdiff]
    tauto
  rw [outside,center_union,Outside.pin_rank _ (S \ Y) Y,Set.union_sdiff_cancel sub]

theorem trimming [Fintype 𝕜] : Trimming 𝕜 := by
  intro E _ U d h thin A S dis
  let V := center (dual U) (A ∪ S)ᶜ
  let Y := S \ thick V h
  have sub : Y ⊆ S := Set.sdiff_subset
  refine ⟨Y,sub,?_,?_⟩
  · rw [projectedNullity U A S dis]
    exact coordinateCount V S h
  rw [nullity_loss U dis sub]
  have small : S \ Y ⊆ thick V h := by
    rintro i ⟨hi,off⟩
    by_contra short
    exact off ⟨hi,short⟩
  exact Nat.add_le_add_left ((Linking.mono V small).trans (thin _)) _

end

section

variable {E : Type}

def ShortLink (𝕜 : Type) [Field 𝕜] [Fintype 𝕜] : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (S T : Set E) (p d h : ℕ),
    Trim U d h → S.ncard = p → Disjoint S T → Connects U S T p →
    ∃ J : Set E, J.ncard ≤ h * Fintype.card 𝕜^p ∧
      ∀ D, Disjoint (S ∪ T ∪ J) D → Connects (free U D) S T (p-d)

def SmallSample (𝕜 : Type) [Field 𝕜] [Fintype 𝕜] : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (T W : Set E) (p d h : ℕ),
    Trim U d h → FullyLinked U T → W ⊆ T → W.ncard = 3*p →
    ∃ X : Set E, X.ncard ≤ 3*p + 2^(6*p) * (h * Fintype.card 𝕜^p) ∧ W ⊆ X ∧
      Balanced (free U Xᶜ) W p (p-d)

def FreshCircuit (𝕜 : Type) [Field 𝕜] [Fintype 𝕜] : Prop :=
  ∀ d h a m : ℕ, ∃ b : ℕ,
    ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (T H : Set E),
      Trim U d h → FullyLinked U T → b ≤ T.ncard → H.ncard ≤ a →
      ∃ C : Set E, Circuit U C ∧ Disjoint H C ∧ m < C.ncard ∧ C.ncard ≤ b

def Seal (𝕜 : Type) [Field 𝕜] [Fintype 𝕜] : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (D Y : Set E) (d h : ℕ),
    Trim (dual U) d h → Disjoint D Y →
    ∃ B : Set E, Disjoint (D ∪ Y) B ∧ B.ncard ≤ h * Fintype.card 𝕜 ^ Y.ncard ∧
      cutOrder (free U (D ∪ B)) Y ≤ d

end

section

variable {E : Type}

structure Reserved [Fintype E] (U : Space 𝕜 E) (P : Set (Set E)) (D : Set E) (m d : ℕ) : Prop
    extends Pieces P where
  off : Disjoint D (⋃₀ P)
  circuit : ∀ C ∈ P, Circuit U C
  big : ∀ C ∈ P, m < C.ncard
  joint : cutOrder (free U D) (⋃₀ P) ≤ d
  localCut : ∀ C ∈ P, cutOrder (free U D) C ≤ 2*d

def ReserveMany (𝕜 : Type) [Field 𝕜] [Fintype 𝕜] : Prop :=
  ∀ d h m l : ℕ, ∃ b : ℕ, ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (T : Set E),
    Trim U d h → Trim (dual U) d h → FullyLinked U T → b ≤ T.ncard →
    ∃ P : Set (Set E), ∃ D : Set E, P.ncard = l ∧ Reserved U P D m d ∧
      (D ∪ ⋃₀ P).ncard ≤ b

def CountReserved (𝕜 : Type) [Field 𝕜] [Fintype 𝕜] : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (P : Set (Set E)) (D : Set E) (d h : ℕ),
    Thin U d h → Reserved U P D (h * Fintype.card 𝕜^(2*d+1)) d → P.ncard ≤ d

def ForceBundle (𝕜 : Type) [Field 𝕜] [Fintype 𝕜] : Prop :=
  ∀ n l h : ℕ, 4 ≤ n → 1 ≤ l → 1 ≤ h → ∃ b : ℕ,
    ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (T : Set E),
      OmitBoth n U → FullyLinked U T → b ≤ T.ncard →
      ∃ V : Space 𝕜 E, (V = U ∨ V = dual U) ∧
      ∃ P : Set (Set E), P.ncard = l ∧ Bundle V P ∧ ∀ C ∈ P, h ≤ C.ncard

end

end GroupOptimization.GeneralDeltaIP.Astra.Regular.FiniteGrid
