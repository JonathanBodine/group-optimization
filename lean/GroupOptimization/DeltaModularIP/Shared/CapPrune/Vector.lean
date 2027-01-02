import GroupOptimization.DeltaModularIP.Shared.CapPrune.Keep
import GroupOptimization.DeltaModularIP.Shared.Grid.Dual
import GroupOptimization.DeltaModularIP.Shared.OddChart.Properties
import GroupOptimization.DeltaModularIP.Shared.Prune.Correct

/-! # A nonintegral row in an information chart

We pivot on a minor whose normalized magnitude exceeds one. An integral
chart would make the pivot determinant divide every full determinant,
contradicting the choice of the minor.
-/

namespace GroupOptimization.DeltaModularIP.Shared.CapPrune

open Matrix Module Cap Saturation

variable {E : Type} [Fintype E] {r : ℕ} {A : Matrix (Fin r) E ℤ}
    {L : Submodule ℚ (E → ℚ)} {I : Fin r → E}

private theorem large_pivot (hA : Presents A L) (large : 1 < normalized A I)
    (T : Matrix (Fin r) E ℚ)
    (factor : ∀ J : Fin r → E, ((A.submatrix id J).det : ℚ) =
      (A.submatrix id I).det * (T.submatrix id J).det) :
    ¬ ∀ i e, ∃ n : ℤ, (n : ℚ) = T i e := by
  intro integral
  choose b hb using integral
  let B := Matrix.of b
  have map : B.map (Int.castRingHom ℚ) = T := by
    ext i e
    exact hb i e
  have divides : magnitude A I ∣ content A := by
    apply Finset.dvd_gcd
    intro J _
    have det : (A.submatrix id J).det = (A.submatrix id I).det * (B.submatrix id J).det := by
      apply Int.cast_injective (α := ℚ)
      rw [factor J,Int.cast_mul,Int.cast_det (B.submatrix id J),← map]
      rfl
    exact ⟨(B.submatrix id J).det.natAbs,by rw [magnitude,det,Int.natAbs_mul]; rfl⟩
  have eq := Nat.dvd_antisymm divides (content_dvd A I)
  rw [normalized,eq,Nat.div_self hA.content_pos] at large
  exact lt_irrefl _ large

theorem deviating_chart (hA : Presents A L) (large : 1 < normalized A I) :
    ∃ T : Matrix (Fin r) E ℚ, (∀ i, T.row i ∈ L) ∧
      (∀ i j, T.row i (I j) = if i = j then 1 else 0) ∧ ∃ i, Deviates (T.row i) := by
  let M := A.map (Int.castRingHom ℚ)
  let P := M.submatrix id I
  have hd (J : Fin r → E) : ((A.submatrix id J).det : ℚ) = (M.submatrix id J).det := by
    rw [Int.cast_det]
    rfl
  have hi := (normalized_ne_zero_iff A I).mp (Nat.ne_zero_of_lt large)
  have hp : IsUnit P.det := by
    rw [isUnit_iff_ne_zero,← hd I]
    exact Int.cast_ne_zero.mpr (Int.natAbs_ne_zero.mp hi)
  let T := P⁻¹ * M
  have one : T.submatrix id I = 1 := by
    unfold T
    rw [submatrix_mul _ _ _ id _ Function.bijective_id,submatrix_id_id]
    exact nonsing_inv_mul P hp
  have unit (i j) : T.row i (I j) = if i = j then 1 else 0 := by
    change T.submatrix id I i j = _
    rw [one,Matrix.one_apply]
  have factor (J : Fin r → E) : ((A.submatrix id J).det : ℚ) =
      (A.submatrix id I).det * (T.submatrix id J).det := by
    rw [hd J,hd I,← det_mul]
    have mul : P * T = M := by
      rw [show T = P⁻¹ * M from rfl,← Matrix.mul_assoc,mul_nonsing_inv P hp,Matrix.one_mul]
    have eq := congrArg (fun Z ↦ Z.submatrix id J) mul.symm
    simp only [submatrix_mul _ _ _ id _ Function.bijective_id,submatrix_id_id] at eq
    exact congrArg Matrix.det eq
  refine ⟨T,?_,unit,?_⟩
  · intro i
    rw [← hA.2,rowSpace_eq_range]
    exact ⟨P⁻¹ i,by rw [mulVecLin_apply,mulVec_transpose]; rfl⟩
  by_contra bad
  apply large_pivot hA large T factor
  intro i e
  have diag : T i (I i) = 1 := by simpa [Matrix.row] using unit i i
  by_cases zero : T i e = 0
  · exact ⟨0,by simp [zero]⟩
  by_cases pos : T i e = 1
  · exact ⟨1,by simp [pos]⟩
  by_cases neg : T i e = -1
  · exact ⟨-1,by simp [neg]⟩
  exact (bad ⟨i,e,I i,zero,by rw [Matrix.row,diag]; exact one_ne_zero,by rwa [Matrix.row,diag],
    by rwa [Matrix.row,diag]⟩).elim

end GroupOptimization.DeltaModularIP.Shared.CapPrune

/-! # Isolating a deviating row by pinning the remaining pivots -/

namespace GroupOptimization.DeltaModularIP.Shared.CapPrune

open Module Matrix Cap Detour Replication

private theorem isolate {E : Type} [Fintype E] {r : ℕ} {L : Submodule ℚ (E → ℚ)}
    (dim : finrank ℚ L = r) (I : Fin r → E) (T : Matrix (Fin r) E ℚ)
    (mem : ∀ i, T.row i ∈ L) (unit : ∀ i j, T.row i (I j) = if i = j then 1 else 0)
    (i : Fin r) :
    pinned L (I '' {j | j ≠ i}) = Submodule.span ℚ {T.row i} := by
  have inj := OddChart.read_injOn L dim I (OddChart.read_onto_of_rows L I
    (fun k ↦ ⟨T.row k,mem k,unit k⟩))
  apply le_antisymm
  · rintro x ⟨hx,hzero⟩
    refine Submodule.mem_span_singleton.mpr ⟨x (I i),?_⟩
    apply inj (L.smul_mem _ (mem i)) hx
    funext j
    change x (I i) * T.row i (I j) = x (I j)
    by_cases eq : i = j
    · subst j
      rw [unit,ite_eq_left (rfl : i = i),mul_one]
    rw [unit,ite_eq_right eq,mul_zero]
    exact (congrFun (LinearMap.mem_ker.mp hzero) ⟨_,j,Ne.symm eq,rfl⟩).symm
  apply Submodule.span_le.mpr
  apply Set.singleton_subset_iff.mpr
  refine ⟨mem i,LinearMap.mem_ker.mpr ?_⟩
  funext j
  obtain ⟨_,k,ne,rfl⟩ := j
  exact (unit i k).trans (ite_eq_right (Ne.symm ne))

theorem badVector :
    open Finset Binary Function Saturation in
    open scoped Classical in
    open Relations Prune Block in
    ∀ {E : Type} [Fintype E] (L : Submodule ℚ (E → ℚ)), 1 < rho L →
      ∃ D : Set E, finrank ℚ (pinned L D) = 1 ∧ ∃ x ∈ pinned L D, Deviates x := by
  intro E _ L large
  obtain ⟨A,hA⟩ := exists_presentation L
  have bad := large.not_ge
  rw [rho_le_iff,hA.atMost_iff] at bad
  obtain ⟨I,hI⟩ := not_forall.mp bad
  obtain ⟨T,mem,unit,i,dev⟩ := deviating_chart hA (lt_of_not_ge hI)
  have nz : T.row i ≠ 0 := fun h ↦ by
    have eq := unit i i
    rw [h,ite_eq_left (rfl : i = i)] at eq
    exact zero_ne_one eq
  refine ⟨I '' {j | j ≠ i},?_⟩
  rw [isolate hA.dim I T mem unit i,finrank_span_singleton nz]
  exact ⟨rfl,T.row i,Submodule.subset_span rfl,dev⟩

end GroupOptimization.DeltaModularIP.Shared.CapPrune

/-! # Pinning opposite a projection of full cap -/

namespace GroupOptimization.DeltaModularIP.Shared.CapPrune

open Binary Cap Module Saturation Detour
open scoped Classical

variable {E : Type}

theorem pin_reduces (L : Submodule ℚ (E → ℚ)) (S : Set E) :
    modTwo (pinned L S) ≤ Block.center (modTwo L) S := by
  intro x hx
  obtain ⟨z,⟨hz,zero⟩,rfl⟩ := mem_modTwo.mp hx
  refine ⟨mem_modTwo.mpr ⟨z,hz,rfl⟩,LinearMap.mem_ker.mpr ?_⟩
  funext i
  have eq : (z i : ℚ) = 0 := congrFun (LinearMap.mem_ker.mp zero) i
  exact (congrArg (Int.cast : ℤ → ZMod 2) (Int.cast_eq_zero.mp eq)).trans Int.cast_zero

private theorem pin_padded [Fintype E] (L : Submodule ℚ (E → ℚ)) (S : Set E) :
    pinned L S = padded Sᶜ (sectionSpace L Sᶜ) := by
  apply Submodule.eq_of_le_of_finrank_eq
  · rintro x ⟨hx,hz⟩
    have zero := LinearMap.mem_ker.mp hz
    rw [padded,mem_cutSum,Submodule.mem_bot,compl_compl]
    exact ⟨mem_sectionSpace.mpr ⟨x,hx,by rw [compl_compl]; exact zero,rfl⟩,zero⟩
  rw [padded,finrank_cutSum,finrank_bot,add_zero,
    finrank_sectionSpace_eq_finrank_inf_ker,compl_compl]
  rfl

theorem strict :
    open Finset Matrix Function in
    open Relations Replication Prune Block in
    ∀ {E : Type} [Fintype E] (L : Submodule ℚ (E → ℚ)) (S : Set E),
      rho L ≤ rho (project L S) →
        modTwo (project L S) = project (modTwo L) S ∧
        modTwo (pinned L S) = center (modTwo L) S ∧ rho (pinned L S) ≤ 1 := by
  intro E _ L S large
  have cap := le_antisymm (rho_project_le L S) large
  have proj := (project_of_rho_eq L S cap).1
  refine ⟨proj.symm,?_,?_⟩
  · apply Submodule.eq_of_le_of_finrank_eq (pin_reduces L S)
    have rational : finrank ℚ (project L S) + finrank ℚ (pinned L S) = finrank ℚ L :=
      finrank_map_add_finrank_inf_ker L (restrictCoords ℚ S)
    have binary : finrank (ZMod 2) (project (modTwo L) S) +
        finrank (ZMod 2) (Block.center (modTwo L) S) = finrank (ZMod 2) (modTwo L) :=
      finrank_map_add_finrank_inf_ker (modTwo L) (restrictCoords (ZMod 2) S)
    rw [proj,finrank_modTwo,finrank_modTwo] at binary
    rw [finrank_modTwo]
    exact Nat.add_left_cancel (rational.trans binary.symm)
  rw [pin_padded,(padded_eq _ _).1,rho_section_compl_eq_one_of_project_eq L S cap]

end GroupOptimization.DeltaModularIP.Shared.CapPrune

/-! # A surviving binary coordinate forces descent on a rational line -/

namespace GroupOptimization.DeltaModularIP.Shared.CapPrune

open Binary Block Cap Detour Module Saturation
open scoped Classical

private theorem ker_le {E : Type} (K : Type) [Field K] {D R : Set E} (sub : D ⊆ R) :
    LinearMap.ker (restrictCoords K R) ≤ LinearMap.ker (restrictCoords K D) := by
  intro x hx
  exact LinearMap.mem_ker.mpr (funext fun i ↦ congrFun (LinearMap.mem_ker.mp hx) ⟨i,sub i.property⟩)

theorem progress :
    open Finset Matrix Function in
    open Relations Replication Prune in
    ∀ {E : Type} [Fintype E] (L : Submodule ℚ (E → ℚ)) (W D R : Set E),
      Witness L W D → D ⊆ R →
      (∃ x ∈ center (modTwo L) R, restrictCoords (ZMod 2) W x ≠ 0) →
        rho (project L R) < rho L := by
  rintro E _ L W D R ⟨_,dim,big⟩ sub ⟨x,hx,live⟩
  by_contra! full
  obtain ⟨_,pin,small⟩ := strict L R full
  rw [← pin] at hx
  have pos : 1 ≤ finrank ℚ (project (pinned L R) W) := by
    apply le_trans _ (finrank_project_modTwo_le (pinned L R) W)
    apply Nat.one_le_iff_ne_zero.mpr
    intro zero
    have mem : restrictCoords (ZMod 2) W x ∈ project (modTwo (pinned L R)) W :=
      mem_project.mpr ⟨x,hx,rfl⟩
    rw [Submodule.finrank_eq_zero.mp zero,Submodule.mem_bot] at mem
    exact live mem
  have incl : pinned L R ≤ pinned L D := inf_le_inf_left _ (ker_le ℚ sub)
  have eq := Submodule.eq_of_le_of_finrank_le (project_mono incl W) (dim.trans_le pos)
  rw [← eq] at big
  exact big.not_ge ((rho_project_le (pinned L R) W).trans small)

theorem cost :
    open Finset Matrix Function in
    open Relations Replication Prune in
    ∀ {E : Type} [Fintype E] (L : Submodule ℚ (E → ℚ)) (W D : Set E),
      Witness L W D →
        distance (center (modTwo L) W) (center (modTwo L) D) ≤ 1 + Nat.log 2 (rho L) := by
  rintro E _ L W D ⟨sub,dim,_⟩
  have incl : center (modTwo L) W ≤ center (modTwo L) D :=
    inf_le_inf_left _ (ker_le (ZMod 2) sub)
  rw [distance_of_le incl]
  have pin : pinned L D ⊓ LinearMap.ker (restrictCoords ℚ W) = pinned L W := by
    rw [pinned,pinned,inf_assoc,inf_eq_right.mpr (ker_le ℚ sub)]
  have line := finrank_map_add_finrank_inf_ker (pinned L D) (restrictCoords ℚ W)
  rw [pin] at line
  change finrank ℚ (project (pinned L D) W) + _ = _ at line
  have rat : finrank ℚ (project L D) + finrank ℚ (pinned L D) = finrank ℚ L :=
    finrank_map_add_finrank_inf_ker L (restrictCoords ℚ D)
  have red : finrank (ZMod 2) (project (modTwo L) D) + finrank (ZMod 2) (center (modTwo L) D) =
      finrank (ZMod 2) (modTwo L) :=
    finrank_map_add_finrank_inf_ker (modTwo L) (restrictCoords (ZMod 2) D)
  have lower := Submodule.finrank_mono (pin_reduces L W)
  rw [finrank_modTwo] at red lower
  have loss := rank_loss_le_log_rho L D
  omega

end GroupOptimization.DeltaModularIP.Shared.CapPrune

/-! # Unequal nonzero magnitudes on a rational line force cap above one -/

namespace GroupOptimization.DeltaModularIP.Shared.CapPrune

open Cap Module Saturation Binary
open scoped Classical

theorem deviation {E : Type} [Fintype E] (L : Submodule ℚ (E → ℚ))
    (dim : finrank ℚ L = 1) (dev : ∃ x ∈ L, Deviates x) : 1 < rho L := by
  by_contra! bound
  obtain ⟨r,A,_,pres,tu,_⟩ := exists_tu_presentation_of_atMost_one (rho_le_iff.mp bound)
  have rank : r = 1 := pres.dim.symm.trans dim
  subst r
  obtain ⟨x,hx,i,j,hi,hj,ne,opp⟩ := dev
  rw [← pres.2,Cap.rowSpace,Submodule.mem_span_range_iff_exists_fun] at hx
  obtain ⟨c,hc⟩ := hx
  have entry (e : E) : x e = 0 ∨ x e = c 0 ∨ x e = -c 0 := by
    have eq : x e = c 0 * (A 0 e : ℚ) := by
      rw [← hc,Fin.sum_univ_one]
      rfl
    obtain ⟨s,hs⟩ := tu.apply 0 e
    have signs : A 0 e = 0 ∨ A 0 e = 1 ∨ A 0 e = -1 := by
      rw [← hs]
      cases s <;> decide
    rcases signs with h|h|h <;> simp [eq,h]
  rcases (entry i).resolve_left hi with h|h <;>
    rcases (entry j).resolve_left hj with k|k <;> simp [h,k] at ne opp

end GroupOptimization.DeltaModularIP.Shared.CapPrune

/-! # A large-cap line witnessed by a surviving binary word -/

namespace GroupOptimization.DeltaModularIP.Shared.CapPrune

open Binary Cap Module Detour Saturation Block
open scoped Classical

theorem badLine :
    open Finset Matrix Function in
    open Relations Replication Prune in
    ∀ {E : Type} [Fintype E] (L : Submodule ℚ (E → ℚ)), 1 < rho L →
      ∃ D : Set E, finrank ℚ (pinned L D) = 1 ∧ 1 < rho (pinned L D) := by
  intro E _ L large
  obtain ⟨D,dim,dev⟩ := badVector L large
  exact ⟨D,dim,deviation _ dim dev⟩

/-- Pins on retained coordinates commute with projection, over either field. -/
private theorem pin_project {K E : Type} [Field K] (L : Submodule K (E → K)) (W : Set E)
    (Z : Set W) :
    project (L ⊓ LinearMap.ker (restrictCoords K (Subtype.val '' Z))) W =
      project L W ⊓ LinearMap.ker (restrictCoords K Z) := by
  ext y
  constructor
  · rintro ⟨x,⟨hx,zero⟩,rfl⟩
    refine ⟨⟨x,hx,rfl⟩,LinearMap.mem_ker.mpr ?_⟩
    funext i
    exact congrFun (LinearMap.mem_ker.mp zero) ⟨_,Set.mem_image_of_mem _ i.property⟩
  rintro ⟨⟨x,hx,rfl⟩,zero⟩
  refine ⟨x,⟨hx,LinearMap.mem_ker.mpr ?_⟩,rfl⟩
  funext i
  obtain ⟨_,j,hj,rfl⟩ := i
  exact congrFun (LinearMap.mem_ker.mp zero) ⟨j,hj⟩

theorem pivot :
    open Finset Matrix Function in
    open Relations Replication Prune in
    ∀ {E : Type} [Fintype E] (L : Submodule ℚ (E → ℚ)) (W : Set E),
      1 < rho (project L W) → rho L ≤ rho (project L W) →
        ∃ (D : Set E) (x : Bits E), Witness L W D ∧ x ∈ center (modTwo L) D ∧
          restrictCoords (ZMod 2) W x ≠ 0 := by
  intro E _ L W large full
  obtain ⟨Z,dim,cap⟩ := badLine (project L W) large
  let D := Subtype.val '' Z
  have witness : Witness L W D := by
    refine ⟨by rintro _ ⟨j,_,rfl⟩; exact j.property,?_⟩
    rw [pinned,show D = Subtype.val '' Z from rfl,pin_project]
    exact ⟨dim,cap⟩
  have nz : modTwo (pinned (project L W) Z) ≠ ⊥ := by
    rw [Ne,← Submodule.finrank_eq_zero,finrank_modTwo,dim]
    exact one_ne_zero
  obtain ⟨y,hy,live⟩ := Submodule.exists_mem_ne_zero_of_ne_bot nz
  have read := pin_reduces (project L W) Z hy
  rw [(strict L W full).1,center,← pin_project] at read
  obtain ⟨x,hx,rfl⟩ := mem_project.mp read
  exact ⟨D,x,witness,hx,live⟩

end GroupOptimization.DeltaModularIP.Shared.CapPrune

/-! # Stability from three disjoint copies -/

namespace GroupOptimization.DeltaModularIP.Shared.CapPrune

open Binary Relations Prune Module Submodule

variable {F : ℕ → Type} [∀ n, Fintype (F n)] {B : ∀ n, Space (F n)} {g : ℕ → ℕ}

private theorem one (pack : ∀ m, HasMinor (B (g m)) (triples (B m)))
    {E : Type} [Fintype E] {U V : Space E} {m : ℕ} (dist : distance U V ≤ 1)
    (minor : HasMinor U (B (g m))) : HasMinor V (B m) := by
  have same : triples (B m) = Grid.repeated (B m) 3 := by
    ext x
    rw [Grid.repeated,Submodule.mem_iInf]
    rfl
  have big := minor.trans (pack m)
  rw [same] at big
  obtain ⟨Y,hy,near⟩ := Grid.transferMinor U V _ big
  exact hy.trans (Grid.goodBlock _ _ _ (by omega))

/-- Across an inclusion we can move either way, paying one iteration of
the packing function for each additional generator. -/
private theorem inclusion (pack : ∀ m, HasMinor (B (g m)) (triples (B m)))
    {E : Type} [Fintype E] (k m : ℕ) {U V : Space E} (sub : U ≤ V)
    (dim : finrank (ZMod 2) V ≤ finrank (ZMod 2) U + k) :
    (HasMinor U (B (g^[k] m)) → HasMinor V (B m)) ∧
    (HasMinor V (B (g^[k] m)) → HasMinor U (B m)) := by
  induction k generalizing U m with
  | zero =>
    rw [Nat.add_zero] at dim
    rw [Submodule.eq_of_le_of_finrank_le sub dim]
    exact ⟨id,id⟩
  | succ k ih =>
    obtain ⟨W,right,d,small⟩ : ∃ W : Space E, W ≤ V ∧
        distance U W ≤ 1 ∧ finrank (ZMod 2) V ≤ finrank (ZMod 2) W + k := by
      by_cases rev : V ≤ U
      · rw [le_antisymm sub rev]
        exact ⟨V,le_rfl,by simp,Nat.le_add_right _ _⟩
      obtain ⟨v,hv,out⟩ := Set.not_subset.mp rev
      have rank := finrank_sup_span_singleton (show v ∉ U from out)
      refine ⟨U ⊔ span (ZMod 2) {v},
        sup_le sub ((span_singleton_le_iff_mem v V).mpr hv),?_,by omega⟩
      rw [distance_of_le le_sup_left,rank]
      omega
    constructor
    · rw [Function.iterate_succ_apply']
      exact fun h ↦ (ih m right small).1 (one pack d h)
    rw [Function.iterate_succ_apply]
    rw [distance_comm] at d
    exact fun h ↦ one pack d ((ih (g m) right small).2 h)

theorem tripleStability :
    open Finset Matrix Function Cap Saturation in
    open scoped Classical in
    open Replication Block Detour in
    ∀ (F : ℕ → Type) [∀ n, Fintype (F n)] (B : ∀ n, Space (F n)),
      (∀ m, ∃ n, HasMinor (B n) (triples (B m))) → Stable F B := by
  intro F _ B copies k m
  choose g pack using copies
  refine ⟨g^[k] (g^[k] m),?_⟩
  intro E _ U V d minor
  obtain ⟨left,right⟩ := (distance_le_iff U V).mp d
  have middle := (inclusion pack k (g^[k] m) inf_le_left left).2 minor
  exact (inclusion pack k m inf_le_right right).1 middle

theorem stableGrid :
    open Finset Matrix Function Cap Saturation in
    open scoped Classical in
    open Replication Block Detour in
    Stable Grid.Edge Grid.gradient := tripleStability _ _ threeGrids

theorem stableCone :
    open Finset Matrix Function Cap Saturation in
    open scoped Classical in
    open Replication Block Detour in
    Stable Cone cone := tripleStability _ _ threeCones

end GroupOptimization.DeltaModularIP.Shared.CapPrune

/-! # A binary matching argument for rational cap descent -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.CapPrune

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication Prune Block Detour

variable {E V I J M : Type} {n m d k : ℕ} {L : Submodule ℚ (E → ℚ)}
    {S P W D R : Set E} {U X : Space E} {Y : Space I}

set_option maxHeartbeats 350000 in
private theorem erase [Fintype E] (u : Bits E) (ud : u ∈ center (modTwo L) D)
    (live : restrictCoords (ZMod 2) W u ≠ 0) (wit : Witness L W D)
    (v : Bits E) (vw : v ∈ center (modTwo L) W) (same : Set.EqOn v u S) :
    ∃ x ∈ center (modTwo L) (D ∪ S), restrictCoords (ZMod 2) W x ≠ 0 := by
  obtain ⟨hu,hD⟩ := Wing.mem_center_iff.mp ud
  obtain ⟨hv,hW⟩ := Wing.mem_center_iff.mp vw
  refine ⟨u-v,Wing.mem_center_iff.mpr ⟨(modTwo L).sub_mem hu hv,?_⟩,?_⟩
  · rintro i (hi|hi)
    · rw [Pi.sub_apply,hD i hi,hW i (wit.1 hi),sub_self]
    rw [Pi.sub_apply,same hi,sub_self]
  rw [map_sub,show restrictCoords (ZMod 2) W v = 0 from
    funext fun i ↦ hW i i.property,sub_zero]
  exact live

set_option maxHeartbeats 350000 in
theorem step :
    ∀ (F : ℕ → Type) [∀ n, Fintype (F n)] (B : ∀ n, Space (F n)), IsGood F B → Advance F B := by
  rintro F _ B ⟨triple,thin,stable⟩ d m
  obtain ⟨i,projected⟩ := stable (Nat.log 2 d) m
  obtain ⟨j,pinned⟩ := stable (1 + Nat.log 2 d) i
  obtain ⟨l,matchable⟩ := thin j
  obtain ⟨n,many⟩ := triple l
  refine ⟨n,?_⟩
  intro E _ L cap large
  obtain ⟨W,S,_,dis,_,left,right,_⟩ := branches (modTwo L) _ (large.trans many)
  have restore (R : Set E) (minor : HasMinor (project (modTwo L) R) (B i)) :
      HasMinor (modTwo (project L R)) (B m) := by
    refine projected (project (modTwo L) R) (modTwo (project L R)) ?_ minor
    rw [distance_comm,distance_modTwo_project]
    exact (rank_loss_le_log_rho L R).trans (Nat.log_mono_right cap)
  by_cases early : rho (project L W) < rho L ∨ rho (project L W) ≤ 1
  · refine ⟨W,early,restore W ?_⟩
    exact pinned (project (modTwo L) W) (project (modTwo L) W) (by rw [distance_self]; exact Nat.zero_le _) (left.trans matchable.minor)
  push Not at early
  obtain ⟨D,x,wit,mem,live⟩ := pivot L W early.2 early.1
  obtain ⟨T,sub,⟨v,hv,same⟩,kept⟩ := thinInside _ _ _ S right matchable x
  refine ⟨D ∪ T,Or.inl (progress L W D (D ∪ T) wit Set.subset_union_left
    (erase x mem live wit v hv same)),restore (D ∪ T) ?_⟩
  refine returnPins (modTwo L) (B i) D T (dis.mono wit.1 sub) ?_
  refine pinned (project (center (modTwo L) W) T) (project (center (modTwo L) D) T) ?_ kept
  exact (distance_project_le _ _ T).trans
    ((cost L W D wit).trans (Nat.add_le_add_left (Nat.log_mono_right cap) _))

theorem stop :
    ∀ (F : ℕ → Type) [∀ n, Fintype (F n)] (B : ∀ n, Space (F n)), IsGood F B → Keep F B := by
  intro F _ B good d m
  suffices aux : ∀ k : ℕ, ∃ n : ℕ, ∀ {E : Type} [Fintype E] (L : Submodule ℚ (E → ℚ)),
      rho L ≤ k + 1 → HasMinor (modTwo L) (B n) → Contains L (B m) by
    obtain ⟨n,go⟩ := aux d
    exact ⟨n,fun L cap large ↦ go L (cap.trans (Nat.le_succ _)) large⟩
  intro k
  induction k with
  | zero =>
    refine ⟨m,?_⟩
    intro E _ L low hit
    exact ⟨E,inferInstance,id,injective_id,by simpa using low,by simpa using hit⟩
  | succ d ih =>
    obtain ⟨j,prev⟩ := ih
    obtain ⟨n,go⟩ := step F B good (d+1+1) j
    refine ⟨n,?_⟩
    intro E _ L cap large
    obtain ⟨S,drop,hit⟩ := go L cap large
    obtain ⟨M,inst,f,inj,one,found⟩ := prev (project L S) (by omega) hit
    refine ⟨M,inst,Subtype.val ∘ f,Subtype.val_injective.comp inj,?_,?_⟩
    · rw [← copies_comp]; exact one
    rw [← copies_comp]; exact found

theorem gridCase :
    Keep Grid.Edge Grid.gradient := stop _ _ ⟨threeGrids,thinGrids,stableGrid⟩

theorem coneCase :
    Keep Cone cone := stop _ _ ⟨threeCones,thinCones,stableCone⟩

end GroupOptimization.DeltaModularIP.Shared.CapPrune

end
