import GroupOptimization.DeltaModularIP.Shared.Grid.Count
import GroupOptimization.DeltaModularIP.Shared.OddChart.Properties
import GroupOptimization.DeltaModularIP.Shared.PathExchange.ExchangeLabels
import GroupOptimization.DeltaModularIP.Shared.Subdivision.PathSum
import GroupOptimization.DeltaModularIP.Shared.Tracks.TrackMobile

/-! # Reading charges on the vertices from a word on step labels -/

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

def off (F E : Type) (K : Type) [Field K] (Y : Submodule K (F ⊕ E → K)) (H : Set F) :=
  Y ⊓ LinearMap.ker (restrictCoords K ((Sum.inl : F → F ⊕ E) '' H))

def side (F V K : Type) [Field K] := read K (Sum.inl : F → F ⊕ V)

variable [Fintype E]

def flux (F K : Type) [Field K] (a z : E → V) : (F ⊕ E → K) →ₗ[K] (F ⊕ V → K) where
  toFun w := Sum.elim (fun i ↦ w (.inl i))
    (fun v ↦ ∑ e, w (.inr e) * ((if z e = v then 1 else 0) - (if a e = v then 1 else 0)))
  map_add' u v := by ext (i|i) <;> simp [add_mul,sum_add_distrib]
  map_smul' c u := by ext (i|i) <;> simp [mul_sum,mul_assoc]

def readings (a z : E → V) (L : Submodule K (F ⊕ E → K)) (H : Set F) :=
  (off F E K L H).map (flux F K a z)

end GroupOptimization.DeltaModularIP.Shared.PathExchange

end

/-! # Transposing the edge difference map and reducing integral flux -/

namespace GroupOptimization.DeltaModularIP.Shared.PathExchange

open Binary Subdivision Matrix Finset Saturation
open scoped Classical

theorem transpose :
    open Module Function Cap in
    open Relations Replication Detour in
    open PotentialTable TableCut Mark Switch in
    ∀ {E V F K : Type} [Field K] [Fintype E] [Fintype V] [Fintype F]
      (a z : E → V) (w : F ⊕ E → K) (q : F → K) (u : V → K),
      flux F K a z w ⬝ᵥ Sum.elim q u = w ⬝ᵥ Sum.elim q (diff K a z u) := by
  intro E V F K _ _ _ _ a z w q u
  rw [dotProduct,dotProduct,Fintype.sum_sum_type,Fintype.sum_sum_type]
  apply congrArg (_ + ·)
  change (∑ v, (∑ e, w (.inr e) * ((if z e = v then 1 else 0) -
    (if a e = v then 1 else 0))) * u v) =
      ∑ e, w (.inr e) * (u (z e) - u (a e))
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun e _ ↦ ?_
  simp [mul_sub,sub_mul,sum_sub_distrib,ite_mul,mul_ite]

/-- Lifting a binary word integrally commutes with the signed sums at
the vertices, without a denominator. -/
theorem parity :
    open Module Function Cap in
    open Relations Replication Detour in
    open PotentialTable TableCut Mark Switch in
    ∀ {E V F : Type} [Fintype E] [Fintype V] [Fintype F]
      (a z : E → V) (Y : Submodule ℚ (F ⊕ E → ℚ)),
      (modTwo Y).map (flux F (ZMod 2) a z) ≤ modTwo (Y.map (flux F ℚ a z)) := by
  rintro E V F _ _ _ a z Y _ ⟨w,hw,rfl⟩
  obtain ⟨x,hx,rfl⟩ := mem_modTwo.mp hw
  let y : F ⊕ V → ℤ := Sum.elim (fun i ↦ x (.inl i))
    (fun v ↦ ∑ e, x (.inr e) * ((if z e = v then 1 else 0) - (if a e = v then 1 else 0)))
  refine mem_modTwo.mpr ⟨y,⟨_,hx,?_⟩,?_⟩
  all_goals
    funext i
    cases i <;> simp [y,flux,apply_ite Int.cast]

end GroupOptimization.DeltaModularIP.Shared.PathExchange

/-! # Characterizing the physical and canonical images under flux -/

namespace GroupOptimization.DeltaModularIP.Shared.PathExchange

open Matrix Binary Relations Subdivision PotentialTable Replication
open scoped Classical

variable {E V F : Type} [Fintype E] [Fintype V] [Fintype F]

/-- A zero physical part makes the flux pairing independent of the
physical coordinates of the test word. -/
private theorem no_charge (a z : E → V) (L : Submodule ℚ (F ⊕ E → ℚ))
    (proj : copies L Sum.inr = tension ℚ a z) (w : F ⊕ E → ℚ)
    (hw : w ∈ dual L) (zero : side F V ℚ (flux F ℚ a z w) = 0) :
    flux F ℚ a z w = 0 := by
  apply dotProduct_eq_zero
  intro t
  let u := fun v ↦ t (.inr v)
  have hit : diff ℚ a z u ∈ copies L (Sum.inr : E → F ⊕ E) := by
    rw [proj]
    exact ⟨u,rfl⟩
  obtain ⟨y,hy,eq⟩ := hit
  let q := fun i ↦ y (.inl i)
  have test : Sum.elim q (diff ℚ a z u) = y := by
    funext i
    cases i with
    | inl j => rfl
    | inr e => exact (congrFun eq e).symm
  calc
    _ = flux F ℚ a z w ⬝ᵥ Sum.elim q u := by
      apply Finset.sum_congr rfl
      rintro (i|v) _
      · rw [show flux F ℚ a z w (.inl i) = 0 from congrFun zero i,zero_mul,zero_mul]
      · rfl
    _ = 0 := by
      rw [transpose a z w q u,test,dotProduct_comm]
      exact mem_dual.mp hw _ hy

theorem graph :
    open Finset Module Function Cap Saturation in
    open Detour in
    open TableCut Mark Switch in
    ∀ {E V F : Type} [Fintype E] [Fintype V] [Fintype F]
      (a z : E → V) (L : Submodule ℚ (F ⊕ E → ℚ)) (H : Set F),
      copies L Sum.inr = tension ℚ a z →
      Set.InjOn (side F V ℚ) ↑(readings a z (dual L) H) := by
  intro E V F _ _ _ a z L H proj
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ eq
  apply sub_eq_zero.mp
  rw [← map_sub]
  apply no_charge a z L proj _ ((dual L).sub_mem hx.1 hy.1)
  rw [map_sub,map_sub,sub_eq_zero]
  exact eq

/-- The unconstrained flux image is the orthogonal of the preimage
under the potential display. -/
private theorem unpinned (a z : E → V) (U : Relations.Rel F E) :
    (dual U).map (flux F (ZMod 2) a z) = PotentialTable.canonical a z U := by
  have adj (w : Bits (F ⊕ E)) (t : Bits (F ⊕ V)) :
      flux F (ZMod 2) a z w ⬝ᵥ t = w ⬝ᵥ emit F a z t := by
    have eta : Sum.elim (phys F V t) (marks F V t) = t := by
      funext i
      cases i <;> rfl
    exact (congrArg (fun x ↦ flux F (ZMod 2) a z w ⬝ᵥ x) eta.symm).trans
      (transpose a z w (phys F V t) (marks F V t))
  rw [PotentialTable.canonical,← dual_dual ((dual U).map (flux F (ZMod 2) a z))]
  apply congrArg dual
  ext t
  constructor
  · intro h
    change emit F a z t ∈ U
    rw [← dual_dual U]
    exact mem_dual.mpr fun w hw ↦ (adj w t).symm.trans (mem_dual.mp h _ ⟨w,hw,rfl⟩)
  intro h
  apply mem_dual.mpr
  rintro _ ⟨w,hw,rfl⟩
  rw [adj,dotProduct_comm]
  exact mem_dual.mp hw _ h

theorem canonical :
    open Finset Module Function Cap Saturation in
    open Detour in
    open TableCut Mark Switch in
    ∀ {E V F : Type} [Fintype E] [Fintype V] [Fintype F]
      (a z : E → V) (T : Relations.Rel F V) (H : Set F), Balanced a z T →
        readings a z (dual (display a z T)) H = Block.center T (Sum.inl '' H) := by
  intro E V F _ _ _ a z T H balanced
  have image := (unpinned a z (display a z T)).trans ((uniqueness a z T).mpr balanced)
  ext x
  constructor
  · rintro ⟨w,⟨hw,zero⟩,rfl⟩
    refine ⟨image ▸ (show flux F (ZMod 2) a z w ∈
      (dual (display a z T)).map (flux F (ZMod 2) a z) from ⟨w,hw,rfl⟩),?_⟩
    apply LinearMap.mem_ker.mpr
    funext j
    obtain ⟨_,i,hi,rfl⟩ := j
    exact congrFun (LinearMap.mem_ker.mp zero) ⟨.inl i,Set.mem_image_of_mem _ hi⟩
  rintro ⟨hx,zero⟩
  rw [← image] at hx
  obtain ⟨w,hw,rfl⟩ := hx
  refine ⟨w,⟨hw,?_⟩,rfl⟩
  apply LinearMap.mem_ker.mpr
  funext j
  obtain ⟨_,i,hi,rfl⟩ := j
  exact congrFun (LinearMap.mem_ker.mp zero) ⟨.inl i,Set.mem_image_of_mem _ hi⟩

end GroupOptimization.DeltaModularIP.Shared.PathExchange

/-! # Transferring the two tested lists to rational charges -/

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

def live [Fintype E] (a z : E → V) (L : Submodule ℚ (F ⊕ E → ℚ)) (H : Set F) :=
  (modTwo (off F E ℚ L H)).map (flux F (ZMod 2) a z)

def reserve (b d : ℕ) := 3*b + 4*Nat.log 2 d

def oddAt [Fintype E] (a z : E → V) (L : Submodule ℚ (F ⊕ E → ℚ)) (H : Set F) (v : V) :=
  ∃ y ∈ live a z L H, y (.inr v) ≠ 0

end GroupOptimization.DeltaModularIP.Shared.PathExchange

end

/-! # Step coordinates and the remaining incidence equations -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PathExchange

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication Subdivision Detour

variable {F E V X I J W : Type} {a z : E → V} {f : E} {C : I → V → ℚ}
    {n k d m b p h : ℕ} {K : Type} [Field K]

variable {D : E → ℕ}

abbrev Survive (V : Type) (D : E → ℕ) (f : E) := Nodes V (shorten D f)
abbrev Kept (D : E → ℕ) (f : E) := Others (direct D f)

def first (a : E → V) (D : E → ℕ) (f : E) :=
  rest (direct D f) (source a (shorten D f))

def last (z : E → V) (D : E → ℕ) (f : E) :=
  rest (direct D f) (target z (shorten D f))

def along (F K : Type) [Field K] (D : E → ℕ) (f : E) :=
  read K (Sum.inr (α := F) ∘ onPath D f)

def outside (F K : Type) [Field K] (D : E → ℕ) (f : E) :=
  read K (Sum.inr (α := F) ∘ other D f)

variable [Fintype E]

def rhs (F K : Type) [Field K] (a z : E → V) (D : E → ℕ) (f : E) :
    (F ⊕ Steps D → K) →ₗ[K] (Survive V D f → K) :=
  - (read K Sum.inr).comp ((flux F K (first a D f) (last z D f)).comp
    (read K (Sum.map id (other D f))))

def original (F K : Type) [Field K] (a z : E → V) (D : E → ℕ) :=
  flux F K (source a D) (target z D)

end GroupOptimization.DeltaModularIP.Shared.PathExchange

end

/-! # Incidence contributions at surviving and internal vertices -/

namespace GroupOptimization.DeltaModularIP.Shared.PathExchange

open Finset Subdivision Replication Detour
open scoped Classical

namespace Incidence

variable {E V F K : Type} [Field K]
    (a z : E → V) (D : E → ℕ) (f : E) (w : F ⊕ Steps D → K)

private theorem apart (v : Survive V D f) (i : Fin (D f)) :
    nodes V D f v ≠ internal V D f i := by
  intro eq
  have bad : Sum.inl v = Sum.inr i := (labels (V := V) D f).1.1 eq
  cases bad

private theorem nodes_eq (v u : Survive V D f) :
    nodes V D f v = nodes V D f u ↔ v = u :=
  ⟨fun eq ↦ Sum.inl.inj ((labels (V := V) D f).1.1
    (a₁ := .inl v) (a₂ := .inl u) eq),congrArg _⟩

private theorem internal_eq (V : Type) (i j : Fin (D f)) :
    internal V D f i = internal V D f j ↔ i = j :=
  ⟨fun eq ↦ eq_of_heq (Sigma.mk.inj (Sum.inr.inj eq)).2,congrArg _⟩

private noncomputable def contribution {X : Type} (c : K) (dst src v : X) : K :=
  c * ((if dst = v then 1 else 0) - (if src = v then 1 else 0))

private noncomputable def term (v : Nodes V D) (j : Steps D) : K :=
  contribution (w (.inr j)) (target z D j) (source a D j) v

private theorem split [Fintype E] (v : Nodes V D) :
    original F K a z D w (.inr v) =
      (∑ j, term a z D w v (other D f j)) + ∑ j, term a z D w v (onPath D f j) := by
  let e := Equiv.ofBijective _ (labels (V := V) D f).2
  change ∑ j, term a z D w v j = _
  rw [← Equiv.sum_comp e,Fintype.sum_sum_type]
  rfl

private theorem path_zero (v : Survive V D f)
    (h : along F K D f w = 0 ∨ (v ≠ .inl (a f) ∧ v ≠ .inl (z f)))
    (j : Fin (D f + 1)) : term a z D w (nodes V D f v) (onPath D f j) = 0 := by
  unfold term contribution
  rcases h with zero|⟨ha,hz⟩
  · exact mul_eq_zero_of_left (congrFun zero j) _
  have src : source a D (onPath D f j) ≠ nodes V D f v := by
    cases j using Fin.cases with
    | zero => exact fun eq ↦ ha ((nodes_eq D f v (.inl (a f))).mp eq.symm)
    | succ i => exact (apart D f v i).symm
  have dst : target z D (onPath D f j) ≠ nodes V D f v := by
    cases j using Fin.lastCases with
    | last =>
      simp only [onPath,target,Fin.lastCases_last]
      exact fun eq ↦ hz ((nodes_eq D f v (.inl (z f))).mp eq.symm)
    | cast i =>
      simp only [onPath,target,Fin.lastCases_castSucc]
      exact (apart D f v i).symm
  simp [src,dst]

private theorem path_value (i : Fin (D f)) :
    (∑ j, term a z D w (internal V D f i) (onPath D f j)) =
      along F K D f w i.castSucc - along F K D f w i.succ := by
  simp only [term,contribution,mul_sub,sum_sub_distrib]
  congr 1
  · rw [Fin.sum_univ_castSucc]
    have hit (j : Fin (D f)) : target z D (onPath D f j.castSucc) = internal V D f i ↔
        j = i := by
      simp only [onPath,target,Fin.lastCases_castSucc]
      exact internal_eq D f V j i
    have miss : target z D (onPath D f (Fin.last _)) ≠ internal V D f i := by
      simp [target,onPath,internal]
    simp [hit,miss,mul_ite,along,Replication.read]
  rw [Fin.sum_univ_succ]
  have hit (j : Fin (D f)) : source a D (onPath D f j.succ) = internal V D f i ↔
      j = i := internal_eq D f V j i
  have miss : source a D (onPath D f 0) ≠ internal V D f i := by
    simp [source,onPath,internal]
  simp [hit,miss,mul_ite,along,Replication.read]

end Incidence

open Incidence

theorem rhsAt :
    open Matrix Module Binary Function Cap Saturation in
    open Relations in
    ∀ {E V F K : Type} [Field K] [Fintype E] [Fintype V] [Fintype F]
      (a z : E → V) (D : E → ℕ) (f : E) (w : F ⊕ Steps D → K) (v : Survive V D f),
      (along F K D f w = 0 ∨ (v ≠ .inl (a f) ∧ v ≠ .inl (z f))) →
      rhs F K a z D f w v = - original F K a z D w (.inr (nodes V D f v)) := by
  intro E V F K _ _ _ _ a z D f w v h
  rw [Incidence.split a z D f,sum_eq_zero (fun j _ ↦ path_zero a z D f w v h j),add_zero]
  change - (∑ j : Kept D f, contribution (w (.inr (other D f j)))
    (last z D f j) (first a D f j) v) = _
  apply congrArg Neg.neg
  refine sum_congr rfl fun j _ ↦ ?_
  obtain ⟨src,dst⟩ := (ends a z D f).2.2 j
  simp only [term,contribution,src,dst,nodes_eq,first,last,rest,Function.comp_apply]
  congr 3

theorem internalAt :
    open Matrix Module Binary Function Cap Saturation in
    open Relations in
    ∀ {E V F K : Type} [Field K] [Fintype E] [Fintype V] [Fintype F]
      (a z : E → V) (D : E → ℕ) (f : E) (w : F ⊕ Steps D → K) (i : Fin (D f)),
      original F K a z D w (.inr (internal V D f i)) =
        along F K D f w i.castSucc - along F K D f w i.succ := by
  intro E V F K _ _ _ _ a z D f w i
  rw [Incidence.split a z D f,path_value,add_eq_right]
  refine sum_eq_zero fun j _ ↦ ?_
  obtain ⟨src,dst⟩ := (ends a z D f).2.2 j
  simp [term,contribution,src,dst,apart]

end GroupOptimization.DeltaModularIP.Shared.PathExchange

/-! # Rational pinning, reduction, and the cost of additional pins -/

namespace GroupOptimization.DeltaModularIP.Shared.PathExchange

open Binary Cap Module Saturation
open scoped Classical

variable {E F : Type}

/-- Pinning with the original label set retained is a padded section. -/
private theorem pin_cap {X : Type} [Fintype X] (L : Submodule ℚ (X → ℚ)) (S : Set X) :
    rho (L ⊓ LinearMap.ker (restrictCoords ℚ S)) ≤ rho L := by
  have eq : L ⊓ LinearMap.ker (restrictCoords ℚ S) = padded Sᶜ (sectionSpace L Sᶜ) := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rintro x ⟨hx,hz⟩
      have zero := LinearMap.mem_ker.mp hz
      rw [padded,mem_cutSum,Submodule.mem_bot,compl_compl]
      exact ⟨mem_sectionSpace.mpr ⟨x,hx,by rw [compl_compl]; exact zero,rfl⟩,zero⟩
    rw [padded,finrank_cutSum,finrank_bot,add_zero,
      finrank_sectionSpace_eq_finrank_inf_ker,compl_compl]
  rw [eq,(padded_eq _ _).1]
  exact rho_section_le L _

private theorem pin_rank {K X : Type} [Field K] [Fintype X]
    (L : Submodule K (X → K)) (S : Set X) :
    finrank K (project L S) + finrank K ↥(L ⊓ LinearMap.ker (restrictCoords K S)) =
      finrank K L :=
  finrank_map_add_finrank_inf_ker L (restrictCoords K S)

theorem offCap :
    open Finset Matrix Function in
    open Relations Replication Subdivision Detour in
    open PotentialTable TableCut Mark Switch in
    ∀ {F E : Type} [Fintype F] [Fintype E] (L : Submodule ℚ (F ⊕ E → ℚ)) (H : Set F),
      rho (off F E ℚ L H) ≤ rho L ∧ modTwo (off F E ℚ L H) ≤ off F E (ZMod 2) (modTwo L) H ∧
        distance (modTwo (off F E ℚ L H)) (off F E (ZMod 2) (modTwo L) H) ≤ Nat.log 2 (rho L) := by
  intro F E _ _ L H
  let S := (Sum.inl : F → F ⊕ E) '' H
  have sub : modTwo (off F E ℚ L H) ≤ off F E (ZMod 2) (modTwo L) H := by
    intro x hx
    obtain ⟨z,⟨hz,zero⟩,rfl⟩ := mem_modTwo.mp hx
    refine ⟨mem_modTwo.mpr ⟨z,hz,rfl⟩,LinearMap.mem_ker.mpr ?_⟩
    funext i
    have van : (z i : ℚ) = 0 := congrFun (LinearMap.mem_ker.mp zero) i
    exact (congrArg (Int.cast : ℤ → ZMod 2) (Int.cast_eq_zero.mp van)).trans Int.cast_zero
  refine ⟨pin_cap L S,sub,?_⟩
  rw [distance_of_le sub,finrank_modTwo]
  have rat := pin_rank L S
  have red := pin_rank (modTwo L) S
  rw [finrank_modTwo] at red
  have := rank_loss_le_log_rho L S
  unfold off
  dsimp only [S] at rat red this
  omega

private theorem off_union (L : Submodule ℚ (F ⊕ E → ℚ)) (H J : Set F) :
    off F E ℚ L (H ∪ J) = off F E ℚ (off F E ℚ L H) J := by
  have mem (U : Submodule ℚ (F ⊕ E → ℚ)) (A : Set F) (x : F ⊕ E → ℚ) :
      x ∈ off F E ℚ U A ↔ x ∈ U ∧ ∀ i ∈ A, x (.inl i) = 0 := by
    rw [off,Submodule.mem_inf,LinearMap.mem_ker]
    refine and_congr_right fun _ ↦ ⟨fun h i hi ↦ congrFun h ⟨_,Set.mem_image_of_mem _ hi⟩,?_⟩
    intro h
    funext i
    obtain ⟨_,j,hj,rfl⟩ := i
    exact h j hj
  ext x
  rw [mem,mem,mem]
  simp only [Set.mem_union,or_imp,forall_and,and_assoc]

theorem nested :
    open Finset Matrix Function in
    open Relations Replication Subdivision Detour in
    open PotentialTable TableCut Mark Switch in
    ∀ {F E : Type} [Fintype F] [Fintype E] (L : Submodule ℚ (F ⊕ E → ℚ)) (H J : Set F),
      modTwo (off F E ℚ L (H ∪ J)) ≤ modTwo (off F E ℚ L H) ∧
        distance (modTwo (off F E ℚ L (H ∪ J))) (modTwo (off F E ℚ L H)) ≤ J.ncard := by
  intro F E _ _ L H J
  rw [off_union]
  have sub : modTwo (off F E ℚ (off F E ℚ L H) J) ≤ modTwo (off F E ℚ L H) :=
    modTwo_mono inf_le_left
  refine ⟨sub,?_⟩
  rw [distance_of_le sub,finrank_modTwo,finrank_modTwo]
  let S := (Sum.inl : F → F ⊕ E) '' J
  rw [← pin_rank (off F E ℚ L H) S]
  change _ + finrank ℚ (off F E ℚ (off F E ℚ L H) J) - _ ≤ _
  rw [Nat.add_sub_cancel]
  apply (Submodule.finrank_le _).trans
  rw [finrank_pi,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
  exact Set.ncard_image_le

end GroupOptimization.DeltaModularIP.Shared.PathExchange

/-! # The rational minor that keeps the independent steps -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PathExchange

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication Subdivision Detour

variable {F E V X I J W : Type} {a z : E → V} {f : E} {C : I → V → ℚ}
    {n k d m b p h : ℕ} {K : Type} [Field K]

variable {D : E → ℕ} {s : J → Fin (D f + 1)} {H : Set F}
    {L : Submodule ℚ (F ⊕ Steps D → ℚ)}

def select (D : E → ℕ) (f : E) (s : J → Fin (D f+1)) : Kept D f ⊕ J → Steps D :=
  Sum.elim (other D f) (onPath D f ∘ s)

variable [Fintype F] [Fintype E] [Fintype J]

def exchange (L : Submodule ℚ (F ⊕ Steps D → ℚ)) (H : Set F) (f : E) (s : J → Fin (D f+1)) :=
  dual (copies (off F (Steps D) ℚ (dual L) H) (Sum.inr ∘ select D f s))

end GroupOptimization.DeltaModularIP.Shared.PathExchange

end

/-! # Dual pinning and zero extension on a selected list of steps -/

namespace GroupOptimization.DeltaModularIP.Shared.PathExchange

open Binary Function Replication Subdivision
open scoped Classical

theorem select_injective {E J : Type} {D : E → ℕ} {f : E} {s : J → Fin (D f+1)}
    (inj : Injective s) : Injective (select D f s) := by
  have full := (labels (V := Unit) D f).2.1
  rintro (i|i) (j|j) h
  · exact congrArg Sum.inl (Sum.inl.inj (full (a₁ := .inl i) (a₂ := .inl j) h))
  · cases full (a₁ := .inl i) (a₂ := .inr (s j)) h
  · cases full (a₁ := .inr (s i)) (a₂ := .inl j) h
  exact congrArg Sum.inr (inj (Sum.inr.inj (full (a₁ := .inr (s i)) (a₂ := .inr (s j)) h)))

theorem minorStep :
    open Finset Matrix Module Cap Saturation in
    open Relations Detour in
    ∀ {F E J : Type} [Fintype F] [Fintype E] [Fintype J]
      (D : E → ℕ) (L : Submodule ℚ (F ⊕ Steps D → ℚ)) (H : Set F) (f : E) (s : J → Fin (D f+1)),
      Injective s → HasMinor L (exchange L H f s) := by
  intro F E J _ _ _ D L H f s inj
  have m : HasMinor (dual L)
      (copies (off F (Steps D) ℚ (dual L) H) (Sum.inr ∘ select D f s)) := by
    refine (Grid.readMinor _ _).mpr ⟨Sum.inl '' H,Sum.inr ∘ select D f s,
      Sum.inr_injective.comp (select_injective inj),?_,rfl⟩
    rintro i ⟨j,_,eq⟩
    cases eq
  simpa only [dual_dual,exchange] using m.dual

theorem stepWord :
    open Finset Matrix Module Cap Saturation in
    open Relations Detour in
    ∀ {F E J : Type} [Fintype F] [Fintype E] [Fintype J]
      (D : E → ℕ) (L : Submodule ℚ (F ⊕ Steps D → ℚ)) (H : Set F) (f : E) (s : J → Fin (D f+1)),
      Injective s → ∀ x ∈ exchange L H f s,
      ∃ y ∈ copies L (Sum.inr : Steps D → F ⊕ Steps D),
        y ∘ other D f = x ∘ Sum.inl ∧
        (∑ i, y (onPath D f i)) = ∑ j, x (.inr j) := by
  intro F E J _ _ _ D L H f s inj x hx
  let g := select D f s
  have gi : Injective g := select_injective inj
  let y : Steps D → ℚ := ∑ j, Pi.single (g j) (x j)
  have atLabel (i) : y (g i) = x i := by
    simp [y,Pi.single_apply,gi.eq_iff,-Fintype.sum_sum_type]
  have pair (w : Steps D → ℚ) : w ⬝ᵥ y = (w ∘ g) ⬝ᵥ x := by
    simp only [y,dotProduct,Finset.sum_apply,Finset.mul_sum]
    rw [Finset.sum_comm]
    simp [Pi.single_apply]
  have kept (i) : y (other D f i) = x (.inl i) := atLabel (.inl i)
  refine ⟨y,?_,funext kept,?_⟩
  · rw [← dual_dual (copies L Sum.inr)]
    apply mem_dual.mpr
    intro w hw
    let t : F ⊕ Steps D → ℚ := Sum.elim 0 w
    have lift : t ∈ off F (Steps D) ℚ (dual L) H := by
      refine ⟨mem_dual.mpr ?_,LinearMap.mem_ker.mpr ?_⟩
      · intro v hv
        have eq := mem_dual.mp hw _ (mem_copies.mpr ⟨v,hv,rfl⟩)
        simpa [dotProduct,Fintype.sum_sum_type,t,read_apply] using eq
      funext i
      obtain ⟨_,j,_,rfl⟩ := i
      rfl
    exact (pair w).trans (mem_dual.mp hx _ ⟨t,lift,rfl⟩)
  have total : (∑ i, y i) = ∑ j, x j := by
    simpa [dotProduct] using pair (fun _ ↦ 1)
  let e := Equiv.ofBijective _ (labels (V := Unit) D f).2
  have sums := (e.sum_comp y).trans total
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type] at sums
  change (∑ i, y (other D f i)) + (∑ i, y (onPath D f i)) = _ at sums
  simp only [kept] at sums
  exact add_left_cancel sums

end GroupOptimization.DeltaModularIP.Shared.PathExchange

/-! # Bounding the number of surviving step coordinates -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PathExchange

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication Subdivision Detour

variable {F E V X I J W : Type} {a z : E → V} {f : E} {C : I → V → ℚ}
    {n k d m b p h : ℕ} {K : Type} [Field K]

variable {D : E → ℕ} {s : J → Fin (D f + 1)} {H : Set F}
    {L : Submodule ℚ (F ⊕ Steps D → ℚ)}

def AtPath (D : E → ℕ) (f : E) (R : Submodule ℚ (F ⊕ Nodes V D → ℚ)) :=
  ∀ w ∈ R, (∀ j, w (.inr (internal V D f j)) = 0) → w = 0

end GroupOptimization.DeltaModularIP.Shared.PathExchange

end

/-! # Surviving steps are determined by the flux and the initial step -/

namespace GroupOptimization.DeltaModularIP.Shared.PathExchange

open Binary Module Subdivision

theorem stepRank :
    open Finset Matrix Function Cap Saturation in
    open scoped Classical in
    open Relations Replication Detour in
    ∀ {F E V : Type} [Fintype F] [Fintype E] [Fintype V]
      (a z : E → V) (D : E → ℕ) (f : E) (L : Submodule ℚ (F ⊕ Steps D → ℚ)) (H : Set F),
      finrank ℚ ((off F (Steps D) ℚ (dual L) H).map (along F ℚ D f)) ≤
        finrank ℚ (readings (source a D) (target z D) (dual L) H) + 1 := by
  intro F E V _ _ _ a z D f L H
  let U := off F (Steps D) ℚ (dual L) H
  let g := original F ℚ a z D
  let h := along F ℚ D f
  let first := (LinearMap.proj 0).comp h
  let W := U ⊓ LinearMap.ker g
  have sub : W ⊓ LinearMap.ker first ≤ U ⊓ LinearMap.ker h := by
    rintro w ⟨⟨hw,zero⟩,start⟩
    refine ⟨hw,LinearMap.mem_ker.mpr ?_⟩
    funext j
    change h w j = 0
    induction j using Fin.induction with
    | zero => exact LinearMap.mem_ker.mp start
    | succ i ih =>
      have eq : h w i.castSucc - h w i.succ = 0 :=
        (internalAt a z D f w i).symm.trans (congrFun (LinearMap.mem_ker.mp zero) _)
      exact (sub_eq_zero.mp eq).symm.trans ih
  have small : finrank ℚ (W.map first) ≤ 1 := by
    simpa only [finrank_self] using (W.map first).finrank_le
  have ker := Submodule.finrank_mono sub
  have steps := finrank_map_add_finrank_inf_ker U h
  have fluxRank : finrank ℚ (U.map g) + finrank ℚ W = finrank ℚ U :=
    finrank_map_add_finrank_inf_ker U g
  have init := finrank_map_add_finrank_inf_ker W first
  change finrank ℚ (U.map h) ≤ finrank ℚ (U.map g) + 1
  omega

theorem factors :
    open Finset Matrix Function Cap Saturation in
    open scoped Classical in
    open Relations Replication Detour in
    ∀ {F E V : Type} [Fintype F] [Fintype E] [Fintype V]
      (a z : E → V) (D : E → ℕ) (f : E) (L : Submodule ℚ (F ⊕ Steps D → ℚ)) (H : Set F),
      AtPath D f (readings (source a D) (target z D) (dual L) H) →
        ∀ w ∈ off F (Steps D) ℚ (dual L) H,
          along F ℚ D f w = 0 → rhs F ℚ a z D f w = 0 := by
  intro F E V _ _ _ a z D f L H detect w hw zero
  have vanish : original F ℚ a z D w = 0 := by
    refine detect _ ⟨w,hw,rfl⟩ ?_
    intro j
    rw [internalAt a z D f w j,zero]
    simp
  funext v
  rw [rhsAt a z D f w v (.inl zero),vanish]
  simp

end GroupOptimization.DeltaModularIP.Shared.PathExchange

/-! # Recognizing a spanning system after the path exchange -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PathExchange

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication Subdivision Detour

variable {F E V X I J W : Type} {a z : E → V} {f : E} {C : I → V → ℚ}
    {n k d m b p h : ℕ} {K : Type} [Field K]

variable {D : E → ℕ} {s : J → Fin (D f + 1)} {H : Set F}
    {L : Submodule ℚ (F ⊕ Steps D → ℚ)}

variable [Fintype F] [Fintype E] [Fintype J]

def IndependentSteps (L : Submodule ℚ (F ⊕ Steps D → ℚ)) (H : Set F) (f : E) (s : J → Fin (D f+1)) :=
  ∀ t : J → ℚ, ∃ w ∈ off F (Steps D) ℚ (dual L) H, along F ℚ D f w ∘ s = t

def Rows (a z : E → V) (L : Submodule ℚ (F ⊕ Steps D → ℚ)) (H : Set F) (f : E)
    (s : J → Fin (D f+1)) (C : J → Survive V D f → ℚ) :=
  ∀ w ∈ off F (Steps D) ℚ (dual L) H, ∀ v, rhs F ℚ a z D f w v = ∑ j, along F ℚ D f w (s j) * C j v

end GroupOptimization.DeltaModularIP.Shared.PathExchange

end

/-! # Lifting information coordinates and solving the resulting step equations -/

namespace GroupOptimization.DeltaModularIP.Shared.PathExchange

open Matrix Module Replication Finset
open scoped Classical

theorem coordinates :
    open Binary Function Cap Saturation in
    open Relations Subdivision Detour in
    ∀ {W I V : Type} [Fintype I] [Fintype V]
      (Y : Submodule ℚ (W → ℚ)) (D : (W → ℚ) →ₗ[ℚ] (I → ℚ)) (Q : (W → ℚ) →ₗ[ℚ] (V → ℚ)),
      (∀ w ∈ Y, D w = 0 → Q w = 0) →
      ∃ (J : Type) (_ : Fintype J) (s : J → I) (C : J → V → ℚ),
        Injective s ∧ Fintype.card J = finrank ℚ (Y.map D) ∧
        (∀ t : J → ℚ, ∃ w ∈ Y, D w ∘ s = t) ∧
        ∀ w ∈ Y, ∀ v, Q w v = ∑ j, D w (s j) * C j v := by
  intro W I V _ _ Y D Q kill
  let n := finrank ℚ (Y.map D)
  obtain ⟨s,A,one,space,_,inj,_⟩ := OddChart.choose (Y.map D) (n := n) rfl
  have lift (j : Fin n) : ∃ w ∈ Y, D w = A.row j := by
    change A.row j ∈ Y.map D
    rw [← space]
    exact Submodule.subset_span ⟨j,rfl⟩
  choose w mem eq using lift
  have unit (j k : Fin n) : D (w j) (s k) = if j = k then 1 else 0 := by
    rw [eq]
    change A.submatrix id s j k = _
    rw [one,Matrix.one_apply]
  let build := fun t : Fin n → ℚ ↦ ∑ j, t j • w j
  have valid (t) : build t ∈ Y := Y.sum_mem fun j _ ↦ Y.smul_mem _ (mem j)
  have prescribes (t) : D (build t) ∘ s = t := by
    funext k
    simp [build,map_sum,unit]
  refine ⟨Fin n,inferInstance,s,fun j ↦ Q (w j),?_,Fintype.card_fin n,
    fun t ↦ ⟨_,valid t,prescribes t⟩,?_⟩
  · intro j k same
    by_contra ne
    have h := unit j j
    rw [same,unit,ite_eq_right ne,ite_eq_left rfl] at h
    exact zero_ne_one h
  intro x hx v
  let t := D x ∘ s
  have same : D (build t) = D x :=
    inj (show D (build t) ∈ Y.map D from ⟨_,valid t,rfl⟩)
      (show D x ∈ Y.map D from ⟨_,hx,rfl⟩) (prescribes t)
  have h := kill _ (Y.sub_mem hx (valid t)) (by rw [map_sub,same,sub_self])
  rw [map_sub,sub_eq_zero] at h
  rw [h]
  simp [build,map_sum,t]

theorem solve :
    open Binary Function Cap Saturation in
    open Relations Subdivision Detour in
    ∀ {W I V J : Type} [Fintype J] [Fintype V]
      (Y : Submodule ℚ (W → ℚ)) (D : (W → ℚ) →ₗ[ℚ] (I → ℚ)) (Q : (W → ℚ) →ₗ[ℚ] (V → ℚ))
      (s : J → I) (C : J → V → ℚ),
      (∀ t : J → ℚ, ∃ w ∈ Y, D w ∘ s = t) →
      (∀ w ∈ Y, ∀ v, Q w v = ∑ j, D w (s j) * C j v) →
      ∀ (u : V → ℚ) (x : J → ℚ),
        (∀ w ∈ Y, (D w ∘ s) ⬝ᵥ x = Q w ⬝ᵥ u) ↔ x = fun i ↦ C i ⬝ᵥ u := by
  intro W I V J _ _ Y D Q s C onto form u x
  have eval (w) (hw : w ∈ Y) :
      Q w ⬝ᵥ u = (D w ∘ s) ⬝ᵥ (fun i ↦ C i ⬝ᵥ u) := by
    simp only [dotProduct,form w hw,Function.comp_apply,sum_mul,mul_sum,mul_assoc]
    rw [sum_comm]
  constructor
  · intro h
    funext j
    obtain ⟨w,hw,eq⟩ := onto (Pi.single j 1)
    have test := (h w hw).trans (eval w hw)
    rw [eq,single_dotProduct,single_dotProduct,one_mul,one_mul] at test
    exact test
  rintro rfl w hw
  exact (eval w hw).symm

end GroupOptimization.DeltaModularIP.Shared.PathExchange

/-! # Supplementing the tested marks by physical coordinates -/

namespace GroupOptimization.DeltaModularIP.Shared.PathExchange

open Module Binary

/-- As long as some word survives, pin one physical coordinate where it
is nonzero. The remaining subspace has strictly smaller dimension. -/
private theorem kill {F V : Type} [Fintype F] [Fintype V]
    (U : Submodule ℚ (F ⊕ V → ℚ)) (inj : Set.InjOn (side F V ℚ) ↑U) :
    ∃ J : Set F, J.ncard ≤ finrank ℚ U ∧
      ∀ w ∈ U, (∀ i ∈ J, w (.inl i) = 0) → w = 0 := by
  induction dim : finrank ℚ U using Nat.strong_induction_on generalizing U with
  | ind n ih =>
    by_cases live : ∃ w ∈ U, ∃ i, w (.inl i) ≠ 0
    · obtain ⟨w,hw,i,hi⟩ := live
      let W := U ⊓ LinearMap.ker (LinearMap.proj (Sum.inl i))
      have sub : W ≤ U := inf_le_left
      have drop : finrank ℚ W < n := by
        by_contra! le
        have eq := Submodule.eq_of_le_of_finrank_le sub (dim.trans_le le)
        have mem : w ∈ W := eq.symm ▸ hw
        exact hi (LinearMap.mem_ker.mp mem.2)
      obtain ⟨J,few,done⟩ := ih _ drop W (inj.mono sub) rfl
      refine ⟨insert i J, (Set.ncard_insert_le ..).trans (by omega), ?_⟩
      intro x hx zero
      exact done x ⟨hx,LinearMap.mem_ker.mpr (zero i (Set.mem_insert _ _))⟩
        (fun j hj ↦ zero j (Set.mem_insert_of_mem _ hj))
    refine ⟨∅,by simp,?_⟩
    intro w hw _
    apply inj hw U.zero_mem
    funext i
    exact not_not.mp fun ne ↦ live ⟨w,hw,i,ne⟩

theorem extraPins :
    open Finset Matrix Function Cap Saturation in
    open scoped Classical in
    open Relations Replication Subdivision Detour in
    open PotentialTable TableCut Mark Switch in
    ∀ {F V : Type} [Fintype F] [Fintype V] (R : Submodule ℚ (F ⊕ V → ℚ)) (B : Set V),
      Set.InjOn (side F V ℚ) ↑R →
      ∃ J : Set F, J.ncard ≤ finrank ℚ R - finrank ℚ (project R (Sum.inr '' B)) ∧
        ∀ w ∈ off F V ℚ R J, (∀ v ∈ B, w (.inr v) = 0) → w = 0 := by
  intro F V _ _ R B inj
  let f := restrictCoords ℚ ((Sum.inr : V → F ⊕ V) '' B)
  let K := R ⊓ LinearMap.ker f
  have rank : finrank ℚ (project R (Sum.inr '' B)) + finrank ℚ K = finrank ℚ R :=
    finrank_map_add_finrank_inf_ker R f
  obtain ⟨J,few,done⟩ := kill K (inj.mono (show K ≤ R from inf_le_left))
  refine ⟨J,by omega,?_⟩
  rintro w ⟨hw,pins⟩ marks
  refine done w ⟨hw,LinearMap.mem_ker.mpr ?_⟩ ?_
  · funext j
    rcases j with ⟨_,v,hv,rfl⟩
    exact marks v hv
  intro i hi
  exact congrFun (LinearMap.mem_ker.mp pins) ⟨_,i,hi,rfl⟩

end GroupOptimization.DeltaModularIP.Shared.PathExchange

/-! # Dual equations on the shortened graph -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PathExchange

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication Subdivision Detour

variable {F E V X I J W : Type} {a z : E → V} {f : E} {C : I → V → ℚ}
    {n k d m b p h : ℕ} {K : Type} [Field K]

variable {D : E → ℕ} {s : J → Fin (D f + 1)} {H : Set F}
    {L : Submodule ℚ (F ⊕ Steps D → ℚ)}

theorem rhsDot :
    ∀ {E V F K : Type} [Field K] [Fintype E] [Fintype V] [Fintype F]
      (a z : E → V) (D : E → ℕ) (f : E) (w : F ⊕ Steps D → K) (u : Survive V D f → K),
      rhs F K a z D f w ⬝ᵥ u =
        - (outside F K D f w ⬝ᵥ diff K (first a D f) (last z D f) u) := by
  intro E V F K _ _ _ _ a z D f w u
  let w' := read K (Sum.map id (other D f)) w
  have eq := PathExchange.transpose (first a D f) (last z D f) w' 0 u
  conv_lhs at eq => rw [dotProduct,Fintype.sum_sum_type]
  conv_rhs at eq => rw [dotProduct,Fintype.sum_sum_type]
  simp only [Sum.elim_inl,Sum.elim_inr,Pi.zero_apply,mul_zero,sum_const_zero,zero_add] at eq
  rw [rhs,LinearMap.neg_apply,neg_dotProduct]
  exact congrArg Neg.neg eq

theorem constraint :
    ∀ {F E V J : Type} [Fintype F] [Fintype E] [Fintype V] [Fintype J]
      (a z : E → V) (D : E → ℕ) (f : E) (L : Submodule ℚ (F ⊕ Steps D → ℚ)) (H : Set F)
      (s : J → Fin (D f+1))
      (u : Survive V D f → ℚ) (x : J → ℚ),
      Sum.elim (diff ℚ (first a D f) (last z D f) u) x ∈ exchange L H f s ↔
        ∀ w ∈ off F (Steps D) ℚ (dual L) H,
          (along F ℚ D f w ∘ s) ⬝ᵥ x = rhs F ℚ a z D f w ⬝ᵥ u := by
  intro F E V J _ _ _ _ a z D f L H s u x
  let g := Sum.inr (α := F) ∘ select D f s
  let A := diff ℚ (first a D f) (last z D f) u
  have iff (w : F ⊕ Steps D → ℚ) :
      read ℚ g w ⬝ᵥ Sum.elim A x = 0 ↔ (along F ℚ D f w ∘ s) ⬝ᵥ x = rhs F ℚ a z D f w ⬝ᵥ u := by
    rw [rhsDot,dotProduct,Fintype.sum_sum_type]
    change outside F ℚ D f w ⬝ᵥ A + (along F ℚ D f w ∘ s) ⬝ᵥ x = 0 ↔
      (along F ℚ D f w ∘ s) ⬝ᵥ x = - (outside F ℚ D f w ⬝ᵥ A)
    rw [add_comm,eq_neg_iff_add_eq_zero]
  constructor
  · intro hx w hw
    exact (iff w).mp (mem_dual.mp hx _ ⟨w,hw,rfl⟩)
  intro h
  apply mem_dual.mpr
  rintro _ ⟨w,hw,rfl⟩
  exact (iff w).mpr (h w hw)

end GroupOptimization.DeltaModularIP.Shared.PathExchange

end

/-! # The sum of the retained step readings is the endpoint difference -/

namespace GroupOptimization.DeltaModularIP.Shared.PathExchange

open Matrix Subdivision Detour
open scoped Classical

theorem telescopes :
    open Finset Module Binary Function Cap Saturation in
    open Relations Replication in
    ∀ {F E V J : Type} [Fintype F] [Fintype E] [Fintype V] [Fintype J]
      (a z : E → V) (D : E → ℕ) (f : E) (L : Submodule ℚ (F ⊕ Steps D → ℚ)) (H : Set F)
      (s : J → Fin (D f+1)), Injective s → copies L Sum.inr = paths ℚ a z D →
      ∀ y ∈ exchange L H f s,
      ∃ u : Survive V D f → ℚ, y ∘ Sum.inl = diff ℚ (first a D f) (last z D f) u ∧
        (∑ j, y (.inr j)) = u (.inl (z f)) - u (.inl (a f)) := by
  intro F E V J _ _ _ _ a z D f L H s inj pathsEq y hy
  obtain ⟨x,hx,kept,total⟩ := stepWord D L H f s inj y hy
  rw [pathsEq] at hx
  obtain ⟨w,rfl⟩ := hx
  refine ⟨w ∘ nodes V D f,?_,total.symm.trans (pathSum a z D w f)⟩
  rw [← kept]
  funext i
  change w (target z D (other D f i)) - w (source a D (other D f i)) = _
  rw [((ends a z D f).2.2 i).1,((ends a z D f).2.2 i).2]
  rfl

theorem sumRule :
    open Finset Module Binary Function Cap Saturation in
    open Relations Replication in
    ∀ {F E V J : Type} [Fintype F] [Fintype E] [Fintype V] [Fintype J]
      (a z : E → V) (D : E → ℕ) (f : E) (L : Submodule ℚ (F ⊕ Steps D → ℚ)) (H : Set F)
      (s : J → Fin (D f+1)) (C : J → Survive V D f → ℚ),
      Injective s → copies L Sum.inr = paths ℚ a z D → Bypass a z f →
      exchange L H f s = model (source a (shorten D f)) (target z (shorten D f)) (direct D f) C →
        ∀ v, v ≠ .inl (a f) → v ≠ .inl (z f) → ∑ j, C j v = 0 := by
  intro F E V J _ _ _ _ a z D f L H s C inj pathsEq bypass modelEq v ha hz
  let u : Survive V D f → ℚ := Pi.single v 1
  let y := obs (source a (shorten D f)) (target z (shorten D f)) (direct D f) C u
  have hy : y ∈ exchange L H f s := by
    rw [modelEq]
    exact ⟨u,rfl⟩
  obtain ⟨w,eq,total⟩ := telescopes a z D f L H s inj pathsEq y hy
  have flat : diff ℚ (first a D f) (last z D f) (u - w) = 0 := by
    rw [map_sub,sub_eq_zero]
    exact eq
  have bypass' := subdivided a z (shorten D f) f (by simp [shorten]) bypass
  have same := constant _ _ _ bypass' (u - w)
    (fun i hi ↦ (sub_eq_zero.mp (congrFun flat ⟨i,hi⟩)).symm) (.inl (z f)) (.inl (a f))
  simp [u,ha.symm,hz.symm] at same
  change (∑ j, C j ⬝ᵥ u) = _ at total
  simpa [u,dotProduct_single,same] using total

end GroupOptimization.DeltaModularIP.Shared.PathExchange

/-! # Identifying the rational minor on the original and exchanged labels -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PathExchange

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication Subdivision Detour

variable {F E V X I J W : Type} {a z : E → V} {f : E} {C : I → V → ℚ}
    {n k d m b p h : ℕ} {K : Type} [Field K]

variable {D : E → ℕ} {s : J → Fin (D f + 1)} {H : Set F}
    {L : Submodule ℚ (F ⊕ Steps D → ℚ)}

theorem toModel :
    ∀ {F E V J : Type} [Fintype F] [Fintype E] [Fintype V] [Fintype J]
      (a z : E → V) (D : E → ℕ) (f : E) (L : Submodule ℚ (F ⊕ Steps D → ℚ)) (H : Set F)
      (s : J → Fin (D f+1)) (C : J → Survive V D f → ℚ),
      Injective s → copies L Sum.inr = paths ℚ a z D → IndependentSteps L H f s →
      Rows a z L H f s C →
        Neutral C ∧ exchange L H f s =
          model (source a (shorten D f)) (target z (shorten D f)) (direct D f) C := by
  intro F E V J _ _ _ _ a z D f L H s C inj proj ind rows
  have iff (u : Survive V D f → ℚ) (x : J → ℚ) :
      Sum.elim (diff ℚ (first a D f) (last z D f) u) x ∈ exchange L H f s ↔
      x = fun i ↦ C i ⬝ᵥ u :=
    (constraint a z D f L H s u x).trans
      (solve (off F (Steps D) ℚ (dual L) H) (along F ℚ D f) (rhs F ℚ a z D f) s C ind rows u x)
  constructor
  · intro i
    have zero : Sum.elim (diff ℚ (first a D f) (last z D f) 1) (0 : J → ℚ) = 0 := by
      funext j
      cases j <;> simp [diff]
    have van := (iff 1 0).mp (by rw [zero]; exact Submodule.zero_mem _)
    simpa [dotProduct] using congrFun van.symm i
  apply le_antisymm
  · intro y hy
    obtain ⟨u,main,_⟩ := telescopes a z D f L H s inj proj y hy
    have form : Sum.elim (diff ℚ (first a D f) (last z D f) u) (y ∘ Sum.inr) = y := by
      funext j
      cases j with
      | inl e => exact congrFun main.symm e
      | inr i => rfl
    have readings := (iff u (y ∘ Sum.inr)).mp (by rwa [form])
    rw [readings] at form
    exact ⟨u,form⟩
  rintro _ ⟨u,rfl⟩
  exact (iff u _).mpr rfl

end GroupOptimization.DeltaModularIP.Shared.PathExchange

end

/-! # Integral witnesses for the detection of an odd vertex charge -/

namespace GroupOptimization.DeltaModularIP.Shared.PathExchange

open Subdivision Saturation
open scoped Classical

private theorem integral_flux {E V F : Type} [Fintype E]
    (a z : E → V) (x : F ⊕ E → ℤ) (v : V) :
    ∃ k : ℤ, ∀ (K : Type) [Field K],
      flux F K a z (fun i ↦ (x i : K)) (.inr v) = (k : K) := by
  refine ⟨∑ e, x (.inr e) * ((if z e = v then 1 else 0) - (if a e = v then 1 else 0)),?_⟩
  intro K _
  simp [flux,apply_ite Int.cast]

theorem witness :
    open Finset Matrix Module Binary Function Cap in
    open Relations Replication Detour in
    ∀ {F E V J : Type} [Fintype F] [Fintype E] [Fintype V] [Fintype J]
      (a z : E → V) (D : E → ℕ) (f : E) (L : Submodule ℚ (F ⊕ Steps D → ℚ)) (H : Set F)
      (s : J → Fin (D f+1)) (C : J → Survive V D f → ℚ),
      Rows a z L H f s C → ∀ v, v ≠ .inl (a f) → v ≠ .inl (z f) →
        oddAt (source a D) (target z D) (dual L) H (nodes V D f v) → detected C v := by
  rintro F E V J _ _ _ _ a z D f L H s C rows v ha hz ⟨_,⟨y,hy,rfl⟩,odd⟩
  obtain ⟨x,hx,rfl⟩ := mem_modTwo.mp hy
  obtain ⟨k,hk⟩ := integral_flux (source a D) (target z D) x (nodes V D f v)
  refine ⟨fun j ↦ x (.inr (onPath D f (s j))),-k,?_,?_⟩
  · rw [Int.cast_neg,neg_ne_zero,← hk]
    exact odd
  let w (i : F ⊕ Steps D) := (x i : ℚ)
  change (∑ j, along F ℚ D f w (s j) * C j v) = _
  rw [← rows w hx v,rhsAt a z D f w v (.inr ⟨ha,hz⟩),Int.cast_neg]
  exact congrArg Neg.neg (hk ℚ)

end GroupOptimization.DeltaModularIP.Shared.PathExchange

/-! # Using a tested path whose ends lie outside the observed sites -/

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

def radius (h : ℕ) := 8 * guarding h 0 + 1

end GroupOptimization.DeltaModularIP.Shared.PathExchange

end

/-! # Turning a tested path into independent reading positions -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PathExchange

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication Subdivision Detour

variable {F E V X I J W : Type} {a z : E → V} {f : E} {C : I → V → ℚ}
    {n k d m b p h : ℕ} {K : Type} [Field K]

variable {D : E → ℕ} {s : J → Fin (D f + 1)} {H : Set F}
    {L : Submodule ℚ (F ⊕ Steps D → ℚ)}

theorem run :
    open Switch PotentialTable in
    ∀ {F E V : Type} [Fintype F] [Fintype E] [Fintype V]
      (a z : E → V) (D : E → ℕ) (f : E) (L : Submodule ℚ (F ⊕ Steps D → ℚ)) (H : Set F),
      copies L Sum.inr = paths ℚ a z D → Bypass a z f →
      AtPath D f (readings (source a D) (target z D) (dual L) H) →
        ∃ (J : Type) (_ : Fintype J) (C : J → Survive V D f → ℚ),
          Fintype.card J ≤ finrank ℚ (readings (source a D) (target z D) (dual L) H) + 1 ∧
          Neutral C ∧ HasMinor L
            (model (source a (shorten D f)) (target z (shorten D f)) (direct D f) C) ∧
          ∀ v, v ≠ .inl (a f) → v ≠ .inl (z f) →
            oddAt (source a D) (target z D) (dual L) H (nodes V D f v) →
              detected C v ∧ (∑ j, C j v) = 0 := by
  intro F E V _ _ _ a z D f L H proj bypass tested
  obtain ⟨J,inst,s,C,inj,card,ind,rows⟩ :=
    coordinates (off F (Steps D) ℚ (dual L) H) (along F ℚ D f) (rhs F ℚ a z D f)
      (factors a z D f L H tested)
  obtain ⟨neutral,eq⟩ := toModel a z D f L H s C inj proj ind rows
  refine ⟨J,inst,C,card.trans_le (stepRank a z D f L H),neutral,?_,?_⟩
  · rw [← eq]
    exact minorStep D L H f s inj
  intro v ha hz odd
  exact ⟨witness a z D f L H s C rows v ha hz odd,
    sumRule a z D f L H s C inj proj bypass eq v ha hz⟩

end GroupOptimization.DeltaModularIP.Shared.PathExchange

end

/-! # Moving marks away from one link and balancing subdivided walls -/

namespace GroupOptimization.DeltaModularIP.Shared.PathExchange

open Tracks Wall Perimeter Relations Subdivision Detour Switch Finset
open scoped Classical

variable {r h : ℕ} {D : Link r → ℕ}

private theorem room {A : Set (Tracks.Mark D)} (win : ∀ v ∈ A, owner D v ∈ window r)
    (apart : Apart (owner D) (far (radius h)) A) (many : 1 < A.ncard) :
    4 * guarding h 0 ≤ r := by
  by_contra small
  apply many.not_ge
  apply Set.ncard_le_one_iff_subsingleton.mpr
  intro u hu v hv
  apply apart u hu v hv
  have one := win u hu
  have two := win v hv
  simp only [window,Set.mem_ofPred_eq,far,within,radius,close] at one two ⊢
  omega

theorem reposition :
    open Matrix Module Binary Function Cap Saturation in
    open Replication in
    open PortCut in
    open PotentialTable in
    ∀ r h (D : Link r → ℕ) (l : Link r) (A : Set (Mark D)),
      (∀ v ∈ A, owner D v ∈ window r ∧ owner D v ≠ lo r l ∧ owner D v ≠ hi r l) →
      Apart (owner D) (far (radius h)) A → 1 < A.ncard →
        ∃ S : Set (Mark (shorten D l)), nodes (Site r) D l '' S = A ∧
          Sum.inl (lo r l) ∉ S ∧ Sum.inl (hi r l) ∉ S ∧
          Mobile (source (lo r) (shorten D l)) (target (hi r) (shorten D l)) S h := by
  intro r h D l A pos apart many
  have size := room (fun v hv ↦ (pos v hv).1) apart many
  let S := nodes (Site r) D l ⁻¹' A
  have bij := (labels (V := Site r) D l).1
  have deep (v) (hv : v ∈ S) : inside (owner (shorten D l) v) (guarding h 0) := by
    rw [← owners r D l v]
    have win := (pos _ hv).1
    simp only [window,Set.mem_ofPred_eq,close,inside] at win ⊢
    omega
  have sep : Apart (owner (shorten D l)) (far (guarding h 0)) S := by
    intro u hu v hv near
    rw [← owners r D l u,← owners r D l v] at near
    have eq : nodes (Site r) D l u = nodes (Site r) D l v :=
      apart _ hu _ hv (by unfold far within close radius; unfold far within close at near; omega)
    exact Sum.inl.inj (bij.1 (a₁ := .inl u) (a₂ := .inl v) eq)
  refine ⟨S,?_,fun hv ↦ (pos _ hv).2.1 rfl,fun hv ↦ (pos _ hv).2.2 rfl,?_⟩
  · apply Set.Subset.antisymm (Set.image_preimage_subset _ _)
    intro x hx
    obtain ⟨v|i,rfl⟩ := bij.2 x
    · exact ⟨v,hx,rfl⟩
    exact ((pos _ hx).2.1 rfl).elim
  intro R J _ _ small x g inj sub
  obtain ⟨t,route⟩ := wallGuard r h 0 _ S (by omega) deep sep small x g inj sub
  refine ⟨t,fun b ↦ ?_⟩
  obtain ⟨t',star,_,hold,hit⟩ := route b
  exact ⟨t',star,hold,hit⟩

/-- A potential annihilated by every step difference is constant, first
along each subdivided link and then across the underlying wall. -/
private theorem wall_flat (l : Link r) (large : 10 ≤ r) (u : Bits (Tracks.Mark D))
    (zero : diff (ZMod 2) (source (lo r) D) (target (hi r) D) u = 0) :
    ∀ v, u v = u (.inl (lo r l)) := by
  have step (i : Link r) (j : Fin (D i+1)) :
      u (source (lo r) D ⟨i,j⟩) = u (target (hi r) D ⟨i,j⟩) :=
    (sub_eq_zero.mp (show u (target (hi r) D ⟨i,j⟩) - u (source (lo r) D ⟨i,j⟩) = 0
      from congrFun zero ⟨i,j⟩)).symm
  have path (i : Link r) (j : Fin (D i+1)) :
      u (.inl (lo r i)) = u (source (lo r) D ⟨i,j⟩) := by
    induction j using Fin.induction with
    | zero => rfl
    | succ j ih =>
      simpa only [source,target,Fin.lastCases_castSucc,Fin.cases_succ] using
        ih.trans (step i j.castSucc)
  have ends (i : Link r) (_ : i ≠ l) : u (.inl (lo r i)) = u (.inl (hi r i)) := by
    simpa only [target,Fin.lastCases_last] using (path i (Fin.last _)).trans (step i _)
  have sites := constant (lo r) (hi r) l (wallBypass r l large) (fun v ↦ u (.inl v)) ends
  rintro (v|⟨i,j⟩)
  · exact sites _ _
  exact (path i j.succ).symm.trans (sites _ _)

theorem wallBalance :
    open Matrix Module Binary Function Cap Saturation in
    open Replication in
    open PortCut in
    open PotentialTable in
    ∀ {F : Type} (r : ℕ) (D : Link r → ℕ) (_l : Link r) (T : Relations.Rel F (Mark D)),
      10 ≤ r → EvenMarks T → Balanced (source (lo r) D) (target (hi r) D) T := by
  intro F r D l T large even x hx u zero
  have flat := wall_flat l large u zero
  change (∑ v, x (.inr v) * u v) = 0
  simp only [flat,← sum_mul,even x hx,zero_mul]

end GroupOptimization.DeltaModularIP.Shared.PathExchange
