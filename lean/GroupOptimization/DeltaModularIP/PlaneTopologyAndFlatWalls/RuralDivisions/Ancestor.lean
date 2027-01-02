import GroupOptimization.DeltaModularIP.PlaneTopologyAndFlatWalls.Definitions.ForEach
import GroupOptimization.DeltaModularIP.PlaneTopologyAndFlatWalls.RuralDivisions.Access

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Module
open scoped Classical

namespace Disk

open Function (Bijective Injective Involutive Surjective comp_apply)
open GroupSFM.Machine hiding Small
open PlaneWall (Sphere)
open Interface (Operations)

section

open Shared Shared.WallGraph Shared.Torso

variable {V E : Type} {G : Graph V E} {Z X Y : Set V} {F : Set E}

variable {t : E → Set V} {c : Fin 4 → V} {n : ℕ} {s : Fin n → Set V}



/- An array of length k can use the same addressing constants as
any longer array. Unused positions are set to zero. -/


/- Hopcroft and Tarjan, Lemma 3. Form separate lists for the two
ends of an edge. Each insertion records the preceding head in the
link field of the new edge. The null link is zero. -/
section

variable {u k : ℕ} {v : Fin k → Fin u} {S : Set (Fin k)} {x : Fin u}

theorem ruralDivisions_aux_occMem (v : Fin k → Fin u) (S : Set (Fin k)) (x) (i) :
    i ∈ ruralDivisions_aux_occ v S x k ↔ i ∈ S ∧ v i = x := by
  simp [ruralDivisions_aux_occ,List.take_of_length_le]

end



/- Hopcroft and Tarjan, Lemma 3. Use a single auxiliary root with
one arc to every vertex. Its children start searches in the distinct
components, including isolated vertices. -/





/- Hopcroft and Tarjan, Lemma 3. Discovery numbers start at one.
An exit stores the largest number in the completed subtree. -/





/- Operations on explicit vectors of bits and indices. The bounds in
Time include copying all entries of a vector when an entry changes. -/




section

open GroupSFM.Machine (Small)

def ruralDivisions_aux_verdict (i : ruralDivisions_aux_instance) (out : Value) : Prop :=
  (∃ P Q : Path i.graph, P.between (i.corners 0) (i.corners 2) ∧ Q.between (i.corners 1) (i.corners 3) ∧
    Disjoint (Set.range P.v) (Set.range Q.v) ∧
    out = .pair (ruralDivisions_aux_pathCode P) (ruralDivisions_aux_pathCode Q)) ∨
    ∃ D, rural i.graph i.corners D ∧ out = flapCode D

private theorem ruralDivisions_aux_readTag {i : ruralDivisions_aux_instance}
    {out : Value} {l : List ℕ} (ok : ruralDivisions_aux_verdict i out)
    (layout : GraphRAM.Layout out l) :
    ∃ t r, l = t :: r ∧
      (t = 3 → ruralDivisions_aux_isPair ruralDivisions_aux_packet ruralDivisions_aux_packet out) ∧
      (t ≠ 3 → ruralDivisions_aux_isVector ruralDivisions_aux_packet out) := by
  have packet (P : Path i.graph) : ruralDivisions_aux_packet (ruralDivisions_aux_pathCode P) :=
    ⟨_,_,rfl,⟨_,_,rfl,fun _ ↦ ⟨_,rfl⟩⟩,⟨_,_,rfl,fun _ ↦ ⟨_,rfl⟩⟩⟩
  rcases ok with ⟨P,Q,_,_,_,rfl⟩ | ⟨D,_,rfl⟩
  · cases layout
    exact ⟨3,_,rfl,fun _ ↦ ⟨_,_,rfl,packet P,packet Q⟩,fun h ↦ (h rfl).elim⟩
  unfold flapCode at layout
  cases layout
  exact ⟨4,_,rfl,(by intro h; cases h),fun _ ↦ ⟨_,_,rfl,fun _ ↦
    ⟨_,_,rfl,⟨_,_,rfl,fun _ ↦ ⟨_,rfl⟩⟩,⟨_,_,rfl,fun _ ↦ ⟨_,rfl⟩⟩⟩⟩⟩

variable {G : ruralDivisions_aux_env ruralDivisions_aux_instance}
    {out : ruralDivisions_aux_instance → Value}

private theorem ruralDivisions_aux_P.societyOutput
    (one : ruralDivisions_aux_P G (fun _ ↦ .idx 1))
    (ok : ∀ i, ruralDivisions_aux_verdict i (out i))
    (data : ruralDivisions_aux_encoded G out) : ruralDivisions_aux_P G out := by
  obtain ⟨l,layout,tape⟩ := data
  choose t r eq yes no using fun i ↦ ruralDivisions_aux_readTag (ok i) (layout i)
  have tag := (one.readFirst (n := t) (l := r)
    (tape.congr fun i ↦ congrArg ruralDivisions_aux_tape (eq i))).1
  apply ruralDivisions_aux_P.branch (P := fun i ↦ t i = 3) (tag.eqIdx (one.nat 3))
  · intro W k
    exact ruralDivisions_aux_parse.decode
      (ruralDivisions_aux_parse.pair ruralDivisions_aux_packetParser ruralDivisions_aux_packetParser)
      (one.pull k) (fun i ↦ yes i.1 i.2) (fun i ↦ layout i.1) (tape.pull k)
  intro W k
  exact ruralDivisions_aux_parse.decode (ruralDivisions_aux_parse.vec ruralDivisions_aux_packetParser)
    (one.pull k) (fun i ↦ no i.1 i.2) (fun i ↦ layout i.1) (tape.pull k)

/-- The bounded-index execution fixes the output in both computational settings.
Its time and space allowances are computed from the two graph counts. -/
theorem ruralDivisions_aux_runSociety {code : List GraphRAM.Instruction} {a b : ℕ}
    (ram : ∀ i : ruralDivisions_aux_instance, GraphRAM.Exec code
      (a * (i.u+1) * (i.m+i.u+1)) ((i.u+i.m+2)^b) i.input (out i))
    (ok : ∀ i, ruralDivisions_aux_verdict i (out i)) :
    ∃ q d e, ∀ i : ruralDivisions_aux_instance, graphRun q code a d e i.u i.m i.input
      (ruralDivisions_aux_verdict i) := by
  have words : Time (fun i : ruralDivisions_aux_instance ↦ i.u + i.m)
      (fun i ↦ i.input.words) := by
    apply (((Small.base.add (.const 2)).pow 2).mul (.const 10)).mono
    intro i
    have h := i.words
    simp only [start,Value.words] at h
    omega
  have compile : ∀ W : ruralDivisions_aux_env ruralDivisions_aux_instance,
      ruralDivisions_aux_P W (fun _ ↦ .idx 1) →
      ruralDivisions_aux_P W ruralDivisions_aux_instance.input → ruralDivisions_aux_P W out := by
    intro W one data
    have src := one.societyInput data
    unfold ruralDivisions_aux_instance.input ruralDivisions_aux_input graphCode at data
    have u := data.fst.fst
    have m := data.fst.snd.len
    have clock := ((one.nat a).mul (u.add one)).mul ((m.add u).add one)
    have space := one.power ((u.add m).add (one.nat 2)) b
    exact one.societyOutput ok (one.simulate clock space (fun _ ↦ src.spec) code ram)
  obtain ⟨q,d,e,run⟩ := ruralDivisions_aux_launchRAM words ram compile
  refine ⟨q,d,e,fun i ↦ ?_⟩
  obtain ⟨t,x,exec,calls,time,bits,ops,cpu,rfl⟩ := run i
  exact ⟨t,_,exec,calls,time,bits,ops,cpu,ok i⟩

end




section

variable {u : ℕ}

private theorem ruralDivisions_aux_labelNumber.inj :
    Injective (ruralDivisions_aux_labelNumber (u := u)) := by
  intro l
  induction l with
  | nil =>
    rintro (_|⟨x,xs⟩) h
    · rfl
    simp only [ruralDivisions_aux_labelNumber] at h
    omega
  | cons x xs ih =>
    rintro (_|⟨y,ys⟩) h
    · simp only [ruralDivisions_aux_labelNumber] at h
      omega
    simp only [ruralDivisions_aux_labelNumber] at h
    have eq : ruralDivisions_aux_labelNumber xs = ruralDivisions_aux_labelNumber ys := by
      rcases lt_trichotomy (ruralDivisions_aux_labelNumber xs)
        (ruralDivisions_aux_labelNumber ys) with lt|eq|gt
      · have le := Nat.mul_le_mul_right (u+1) lt
        rw [Nat.succ_mul] at le
        omega
      · exact eq
      have le := Nat.mul_le_mul_right (u+1) gt
      rw [Nat.succ_mul] at le
      omega
    rw [eq] at h
    rw [ih eq,show x = y by omega]

theorem ruralDivisions_aux_indexAt.inj :
    Injective (fun S : Set (Fin u) ↦ ruralDivisions_aux_indexAt S u) := by
  intro S T eq
  have h : ruralDivisions_aux_digits S u = ruralDivisions_aux_digits T u :=
    ruralDivisions_aux_labelNumber.inj eq
  ext x
  have mem : x ∈ ruralDivisions_aux_digits S u ↔ x ∈ ruralDivisions_aux_digits T u := by rw [h]
  have full : (List.finRange u).take u = List.finRange u := List.take_of_length_le (by simp)
  simpa [ruralDivisions_aux_digits,full] using mem

theorem ruralDivisions_aux_indexAt.isolated (c : Fin 4 → Fin u) (x : Fin u) :
    ruralDivisions_aux_indexAt (ruralDivisions_aux_label c x) u =
      if x ∈ Set.range c then x.val+1 else 0 := by
  have mem (y) : y ∈ ruralDivisions_aux_digits (ruralDivisions_aux_label c x) u ↔
      y = x ∧ y ∈ Set.range c := by
    have full : (List.finRange u).take u = List.finRange u := List.take_of_length_le (by simp)
    simp [ruralDivisions_aux_digits,ruralDivisions_aux_label,full]
  unfold ruralDivisions_aux_indexAt
  generalize hl : ruralDivisions_aux_digits (ruralDivisions_aux_label c x) u = l at mem ⊢
  have uniq : l.Nodup := by
    rw [← hl]
    exact List.nodup_reverse.mpr (((List.nodup_finRange u).take).filter _)
  cases l with
  | nil =>
    rw [if_neg (fun h ↦ List.not_mem_nil ((mem x).mpr ⟨rfl,h⟩))]
    rfl
  | cons y ys =>
    obtain ⟨rfl,hy⟩ := (mem y).mp List.mem_cons_self
    have empty : ys = [] := List.eq_nil_iff_forall_not_mem.mpr (by
      intro z hz
      obtain ⟨rfl,_⟩ := (mem z).mp (List.mem_cons_of_mem _ hz)
      exact (List.nodup_cons.mp uniq).1 hz)
    rw [empty,if_pos hy]
    simp [ruralDivisions_aux_labelNumber]

end

namespace ruralDivisions_aux_instance

variable {i : ruralDivisions_aux_instance} {B p k : ℕ} {m n : ℕ → ℕ}

theorem labelRecord (i : ruralDivisions_aux_instance)
    {n : ℕ} {s : Fin n → Set (Fin i.u)} (inj : Injective s)
    (ran : Set.range s = ruralDivisions_aux_labels i.graph i.corners i.edgeLabels) :
    ruralDivisions_aux_record i.graph i.corners (i.coreAt i.u)
      (ruralDivisions_aux_group i.graph i.corners i.edgeLabels s) := by
  obtain ⟨step,ok,eq⟩ := ruralDivisions_aux_runScan i.graph (Set.range i.corners)
    (edges := (List.finRange i.m).reverse) (by simp) (List.finRange i.u)
  exact ⟨step,List.finRange i.u,i.edgeLabels,n,s,ok,by simp,
    (coreAt.final i).trans eq,i.coloring,inj,ran,rfl⟩

end ruralDivisions_aux_instance

end

section

open Shared Shared.WallGraph Shared.Torso
open Complex Metric

variable {V E : Type} {a b : E → V} {H : Set E} {m n : ℕ}

/-- Pull a drawing slightly into the unit disk except for a prescribed
finite set of rim points. The distance factor is small enough that the
resulting radial map is injective on the closed disk. -/
private theorem ruralDivisions_aux_pull (R : Set ℂ) (closed : IsClosed R) (live : R.Nonempty)
    (rim : R ⊆ sphere (0 : ℂ) 1) :
    ∃ F : ℂ → ℂ, Continuous F ∧ Set.InjOn F (closedBall 0 1) ∧
      (∀ z ∈ R, F z = z) ∧ ∀ z ∈ closedBall 0 1, z ∉ R → F z ∈ ball 0 1 := by
  let d (z : ℂ) := 1 - infDist z R / 4
  have upper (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) 1) : 1/2 ≤ d z := by
    obtain ⟨x,hx⟩ := live
    have h := infDist_le_dist_of_mem (x := z) hx
    unfold d
    linarith [mem_closedBall.mp hz,dist_triangle z 0 x,dist_comm (0 : ℂ) x,mem_sphere.mp (rim hx)]
  refine ⟨fun z ↦ d z • z,?_,?_,?_,?_⟩
  · exact (continuous_const.sub ((continuous_infDist_pt R).div_const _)).smul continuous_id
  · intro z hz w hw eq
    by_contra ne
    have wn : ‖w‖ ≤ 1 := by simpa only [mem_closedBall,dist_zero_right] using hw
    have e : d z • (z-w) = (d w - d z) • w := by
      change d z • z = d w • w at eq
      rw [smul_sub,sub_smul (d w) (d z),eq]
    have h := congrArg norm e
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_nonneg (by linarith [upper z hz] : 0 ≤ d z)] at h
    have l : |d w - d z| ≤ ‖z-w‖ / 4 := by
      have i := infDist_le_infDist_add_dist (x := z) (y := w) (s := R)
      have j := infDist_le_infDist_add_dist (x := w) (y := z) (s := R)
      rw [dist_comm w z] at j
      rw [dist_eq_norm] at i j
      unfold d
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    nlinarith [norm_pos_iff.mpr (sub_ne_zero.mpr ne),upper z hz,abs_nonneg (d w - d z)]
  · intro z hz
    simp [d,infDist_zero_of_mem hz]
  intro z hz out
  have small : d z < 1 := by
    unfold d
    linarith [(closed.notMem_iff_infDist_pos live).mp out]
  have norm : ‖z‖ ≤ 1 := by simpa only [mem_closedBall,dist_zero_right] using hz
  rw [mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (by linarith [upper z hz] : 0 ≤ d z)]
  nlinarith [upper z hz]

def ruralDivisions_aux_ink (A : Set V) (H : Set E) (v : V → ℂ) (P : E → Set ℂ) :=
  v '' A ∪ ⋃ i ∈ H, P i

/-- An unused short arc at a vertex will accommodate a one-node flap. -/
def ruralDivisions_aux_free (X : Set ℂ) (z : ℂ) :=
  ∃ C y, jordanCurves_aux_arc C z y ∧ C \ {z} ⊆ ball 0 1 \ X

structure ruralDivisions_aux_web (a b : E → V) (A : Set V) (H : Set E)
    (v : V → ℂ) (P : E → Set ℂ) : Prop where
  ends : vertices a b H ⊆ A
  one : Set.InjOn v A
  arc : ∀ i ∈ H, jordanCurves_aux_arc (P i) (v (a i)) (v (b i))
  vertex : ∀ i ∈ H, ∀ w ∈ A, v w ∈ P i → a i = w ∨ b i = w
  meet : ∀ i ∈ H, ∀ j ∈ H, i ≠ j → P i ∩ P j ⊆ v '' A
  free : ∀ w ∈ A, ruralDivisions_aux_free (ruralDivisions_aux_ink A H v P) (v w)

def ruralDivisions_aux_at (t : ℝ) := (Circle.exp t).val

def ruralDivisions_aux_ordered (t : Fin n → ℝ) :=
  StrictMono t ∧ ∀ i j, t j < t i + 2 * Real.pi

def ruralDivisions_aux_plot (a b : E → V) (H : Set E) (p : Fin n → V) :=
  Rural.simple a b H → ∀ t : Fin n → ℝ, ruralDivisions_aux_ordered t →
    ∃ v : V → ℂ, ∃ P : E → Set ℂ,
      let A := vertices a b H ∪ Set.range p
      ruralDivisions_aux_web a b A H v P ∧
      (∀ i, v (p i) = ruralDivisions_aux_at (t i)) ∧
      ruralDivisions_aux_ink A H v P ⊆ ball 0 1 ∪ v '' Set.range p

theorem ruralDivisions_aux_atSphere (t : ℝ) :
    ruralDivisions_aux_at t ∈ sphere (0 : ℂ) 1 := (Circle.exp t).property

theorem ruralDivisions_aux_atInj {a b : ℝ} (ab : b < a + 2 * Real.pi)
    (ba : a < b + 2 * Real.pi) (e : ruralDivisions_aux_at a = ruralDivisions_aux_at b) : a = b := by
  apply Circle.exp_injOn_Icc (show max a b - min a b < 2 * Real.pi by
    rcases le_total a b with l|l
    · rw [min_eq_left l,max_eq_right l]; linarith
    rw [min_eq_right l,max_eq_left l]; linarith)
    ⟨min_le_left _ _,le_max_left _ _⟩ ⟨min_le_right _ _,le_max_right _ _⟩
  exact Subtype.ext e

theorem ruralDivisions_aux_atEdge {x y : ℝ} (lt : x < y) (short : y < x + 2 * Real.pi) :
    jordanCurves_aux_arc (ruralDivisions_aux_at '' Set.Icc x y)
      (ruralDivisions_aux_at x) (ruralDivisions_aux_at y) := by
  apply jordanCurves_aux_interval (continuous_subtype_val.comp Circle.exp.continuous) lt
  intro r hr s hs e
  exact ruralDivisions_aux_atInj (by linarith [hr.1,hs.2]) (by linarith [hs.1,hr.2]) e

theorem ruralDivisions_aux_rimInj {t : Fin n → ℝ} (h : ruralDivisions_aux_ordered t) :
    Injective (fun i ↦ ruralDivisions_aux_at (t i)) :=
  fun i j eq ↦ h.1.injective (ruralDivisions_aux_atInj (h.2 i j) (h.2 j i) eq)

theorem ruralDivisions_aux_notOn {z : ℂ} (hz : z ∈ sphere (0 : ℂ) 1) :
    z ∉ ball (0 : ℂ) 1 := fun h ↦ (mem_ball.mp h).ne (mem_sphere.mp hz)

private theorem ruralDivisions_aux_unused {X : Set ℂ} (closed : IsClosed X)
    {z : ℂ} (h : z ∈ sphere (0 : ℂ) 1) (off : z ∉ X) :
    ruralDivisions_aux_free (insert z X) z := by
  obtain ⟨r,pos,sub⟩ := Metric.isOpen_iff.mp closed.isOpen_compl z off
  have cl : z ∈ closure (ball (0 : ℂ) 1) := by
    rw [closure_ball _ one_ne_zero]
    exact sphere_subset_closedBall h
  obtain ⟨y,yb,yi⟩ := mem_closure_iff.mp cl _ isOpen_ball (mem_ball_self pos)
  have ne : z ≠ y := fun e ↦ ruralDivisions_aux_notOn h (e.symm ▸ yi)
  have c : Continuous (AffineMap.lineMap z y : ℝ → ℂ) := by
    simp only [show (AffineMap.lineMap z y : ℝ → ℂ) =
      fun s : ℝ ↦ (1-s) • z + s • y from funext (AffineMap.lineMap_apply_module z y)]
    fun_prop
  have arc := jordanCurves_aux_interval c zero_lt_one (AffineMap.lineMap_injective ℝ ne).injOn
  refine ⟨segment ℝ z y,y,by simpa [segment_eq_image_lineMap] using arc,?_⟩
  rintro w ⟨hw,out⟩
  have inside := sub ((convex_ball z r).segment_subset (mem_ball_self pos) yb hw)
  refine ⟨?_,fun k ↦ k.elim out inside⟩
  by_cases wy : w = y
  · exact wy.symm ▸ yi
  exact openSegment_subset_ball_of_ne (sphere_subset_closedBall h) (ball_subset_closedBall yi) ne
    (mem_openSegment_of_ne_left_right (Ne.symm (show w ≠ z from out)) (Ne.symm wy) hw)

theorem ruralDivisions_aux_blank (a b : E → V) (p : Fin n → V) (hp : Injective p) :
    ruralDivisions_aux_plot a b ∅ p := by
  intro _ t ht
  let v := Function.extend p (fun i ↦ ruralDivisions_aux_at (t i)) (fun _ ↦ 0)
  have hv (i) : v (p i) = ruralDivisions_aux_at (t i) := hp.extend_apply _ _ _
  have ve : vertices a b ∅ = ∅ := by simp [vertices]
  refine ⟨v,fun _ ↦ ∅,?_⟩
  rw [ve,Set.empty_union]
  have ink : ruralDivisions_aux_ink (Set.range p) ∅ v (fun _ : E ↦ ∅) =
      v '' Set.range p := by simp [ruralDivisions_aux_ink]
  refine ⟨⟨ve.subset.trans (Set.empty_subset _),?_,by simp,by simp,by simp,?_⟩,
    hv,ink.subset.trans Set.subset_union_right⟩
  · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ eq
    rw [hv,hv] at eq
    exact congrArg p (ruralDivisions_aux_rimInj ht eq)
  rintro _ ⟨i,rfl⟩
  rw [ink]
  have hz : v (p i) ∈ sphere (0 : ℂ) 1 := by rw [hv]; exact ruralDivisions_aux_atSphere _
  have m : v (p i) ∈ v '' Set.range p := ⟨_,Set.mem_range_self _,rfl⟩
  have fin : (v '' Set.range p \ {v (p i)}).Finite := ((Set.finite_range p).image v).sdiff
  have free := ruralDivisions_aux_unused fin.isClosed hz
    (show v (p i) ∉ v '' Set.range p \ {v (p i)} from fun h ↦ h.2 rfl)
  rwa [Set.insert_sdiff_singleton,Set.insert_eq_of_mem m] at free

/-- Moving the starting point of the rim amounts to adding one turn
to the angles that wrap past the old start. -/
theorem ruralDivisions_aux_rotate (p : Fin (n+1) → V) (i : Fin (n+1))
    (old : ruralDivisions_aux_plot a b H (Rural.rot p i)) :
    ruralDivisions_aux_plot a b H p := by
  intro simple t ht
  let s (j : Fin (n+1)) := if n+1 ≤ j.val+i.val then t (j+i) + 2 * Real.pi else t (j+i)
  have index (j k : Fin (n+1)) (a : n+1 ≤ j.val+i.val) (b : ¬n+1 ≤ k.val+i.val) :
      j+i < k+i := by
    rw [Fin.lt_def,Fin.val_add_eq_ite,Fin.val_add_eq_ite,ite_eq_left a,ite_eq_right b]
    omega
  have ord : ruralDivisions_aux_ordered s := by
    constructor
    · intro j k le
      unfold s
      split_ifs with h g g
      · apply add_lt_add_left
        apply ht.1
        rw [Fin.lt_def,Fin.val_add_eq_ite,Fin.val_add_eq_ite,ite_eq_left h,ite_eq_left g]
        omega
      · omega
      · exact ht.2 _ _
      apply ht.1
      rw [Fin.lt_def,Fin.val_add_eq_ite,Fin.val_add_eq_ite,ite_eq_right h,ite_eq_right g]
      omega
    intro j k
    unfold s
    split_ifs with h g g
    · linarith [ht.2 (j+i) (k+i)]
    · exact add_lt_add_left (ht.1 (index k j h g)) _
    · linarith [ht.2 (j+i) (k+i),Real.pi_pos]
    exact ht.2 _ _
  obtain ⟨v,P,g,angles,ink⟩ := old simple s ord
  have ran : Set.range (Rural.rot p i) = Set.range p := by
    refine Set.Subset.antisymm (by rintro _ ⟨j,rfl⟩; exact ⟨j+i,rfl⟩) ?_
    rintro _ ⟨j,rfl⟩
    exact ⟨j-i,by simp [Rural.rot]⟩
  rw [ran] at g ink
  refine ⟨v,P,g,?_,ink⟩
  intro j
  have eq := angles (j-i)
  simp only [Rural.rot,s,sub_add_cancel] at eq
  split_ifs at eq <;> simpa [ruralDivisions_aux_at] using eq

theorem ruralDivisions_aux_extra (a b : E → V) (p : Fin n → V) (H : Set E)
    (e : E) (out : e ∉ H) (same : a e = b e ∨ Adj a b H (a e) (b e)) :
    ruralDivisions_aux_plot a b (insert e H) p := by
  intro simple
  rcases same with h|⟨j,hj,m⟩
  · exact (simple.1 _ (Set.mem_insert _ _) h).elim
  have eq := simple.2 e (Set.mem_insert _ _) j (.inr hj) m
  exact (out (eq.symm ▸ hj)).elim

private theorem ruralDivisions_aux_closed [Finite V] [Finite E] {A : Set V}
    {v : V → ℂ} {P : E → Set ℂ} (web : ruralDivisions_aux_web a b A H v P) :
    IsClosed (ruralDivisions_aux_ink A H v P) :=
  ((Set.toFinite A).image v).isClosed.union
    ((Set.toFinite H).isClosed_biUnion (fun i h ↦ (jordanCurves_aux_compactArc (web.arc i h)).isClosed))

private theorem ruralDivisions_aux_place [Finite V] [Finite E] {A : Set V} {s : V}
    {v : V → ℂ} {P : E → Set ℂ} (web : ruralDivisions_aux_web a b A H v P)
    (fresh : s ∉ A) {z : ℂ} (hz : z ∈ sphere (0 : ℂ) 1)
    (off : z ∉ ruralDivisions_aux_ink A H v P) :
    ∃ w, w s = z ∧ Set.EqOn w v A ∧ ruralDivisions_aux_web a b (insert s A) H w P ∧
      ruralDivisions_aux_ink (insert s A) H w P = insert z (ruralDivisions_aux_ink A H v P) := by
  let w := Function.update v s z
  have ws : w s = z := Function.update_self s _ _
  have same : Set.EqOn w v A := fun x h ↦ Function.update_of_ne (show x ≠ s from
    fun e ↦ fresh (e ▸ h)) _ _
  have image : w '' insert s A = insert z (v '' A) := by
    rw [Set.image_insert_eq,ws,same.image_eq]
  have ink : ruralDivisions_aux_ink (insert s A) H w P =
      insert z (ruralDivisions_aux_ink A H v P) := by
    rw [ruralDivisions_aux_ink,image,Set.insert_union,ruralDivisions_aux_ink]
  have no (i) (hi : i ∈ H) : z ∉ P i := fun h ↦ off (.inr (Set.mem_iUnion₂.mpr ⟨i,hi,h⟩))
  have diff (x) (h : x ∈ A) : z ≠ w x := fun e ↦ off (.inl ⟨x,h,(same h).symm.trans e.symm⟩)
  refine ⟨w,ws,same,⟨web.ends.trans (Set.subset_insert _ _),?_,?_,?_,?_,?_⟩,ink⟩
  · rintro x (rfl|hx) y (rfl|hy) eq
    · rfl
    · exact (diff y hy (ws.symm.trans eq)).elim
    · exact (diff x hx (ws.symm.trans eq.symm)).elim
    exact web.one hx hy ((same hx).symm.trans (eq.trans (same hy)))
  · intro i hi
    rw [same (web.ends (.inl ⟨i,hi,rfl⟩)),same (web.ends (.inr ⟨i,hi,rfl⟩))]
    exact web.arc i hi
  · rintro i hi x (rfl|hx) h
    · exact (no i hi (ws ▸ h)).elim
    exact web.vertex i hi x hx ((same hx) ▸ h)
  · intro i hi j hj ne
    rw [image]
    exact (web.meet i hi j hj ne).trans (Set.subset_insert _ _)
  rintro x (rfl|hx)
  · rw [ws,ink]
    exact ruralDivisions_aux_unused (ruralDivisions_aux_closed web) hz off
  rw [ink,same hx]
  obtain ⟨C,y,c,free⟩ := web.free x hx
  refine ⟨C,y,c,fun u hu ↦ ?_⟩
  obtain ⟨inB,out⟩ := free hu
  exact ⟨inB,fun k ↦ k.elim (fun e ↦ ruralDivisions_aux_notOn hz (e ▸ inB)) out⟩

theorem ruralDivisions_aux_isolatedRim [Finite V] [Finite E] (p : Fin n → V)
    (s : V) (ends : s ∉ vertices a b H) (miss : s ∉ Set.range p)
    (old : ruralDivisions_aux_plot a b H p) :
    ruralDivisions_aux_plot a b H (Fin.cons s p) := by
  intro simple t ht
  have ord : ruralDivisions_aux_ordered (fun i : Fin n ↦ t i.succ) :=
    ⟨fun _ _ h ↦ ht.1 (Fin.succ_lt_succ_iff.mpr h),fun _ _ ↦ ht.2 _ _⟩
  obtain ⟨v,P,web,angles,ink⟩ := old simple _ ord
  let z := ruralDivisions_aux_at (t 0)
  have hz : z ∈ sphere (0 : ℂ) 1 := ruralDivisions_aux_atSphere _
  have off : z ∉ ruralDivisions_aux_ink (vertices a b H ∪ Set.range p) H v P := by
    intro h
    obtain ⟨_,⟨j,rfl⟩,e⟩ := (ink h).resolve_left (ruralDivisions_aux_notOn hz)
    exact Fin.succ_ne_zero j (ruralDivisions_aux_rimInj ht ((angles j).symm.trans e))
  obtain ⟨w,ws,same,g,eq⟩ := ruralDivisions_aux_place web (not_or.mpr ⟨ends,miss⟩) hz off
  refine ⟨w,P,?_⟩
  rw [Fin.range_cons,Set.union_insert]
  refine ⟨g,?_,?_⟩
  · intro i
    cases i using Fin.cases with
    | zero => exact ws
    | succ j =>
      rw [Fin.cons_succ,same (show p j ∈ vertices a b H ∪ Set.range p from .inr ⟨j,rfl⟩)]
      exact angles _
  rw [eq,Set.image_insert_eq,ws,(same.mono Set.subset_union_right).image_eq,Set.union_insert]
  exact Set.insert_subset_insert ink

/-- Insert the intermediate vertices of a peeled path in the first
gap of an ordered rim, as in the reattachment step of (8.5). -/
theorem ruralDivisions_aux_interpolate (m : ℕ) (t : Fin (n+2) → ℝ)
    (ht : ruralDivisions_aux_ordered t) :
    ∃ u : Fin (m+2) → ℝ, u 0 = t 0 ∧ u (Fin.last (m+1)) = t (Fin.succ 0) ∧
      ruralDivisions_aux_ordered (Fin.append u (fun j : Fin n ↦ t j.succ.succ)) := by
  let d := (t (Fin.succ 0) - t 0) / ((m:ℝ)+1)
  have diff : t 0 < t (Fin.succ 0) := ht.1 (Fin.succ_pos _)
  have pos : 0 < d := div_pos (sub_pos.mpr diff) (by positivity)
  let u (i : Fin (m+2)) := t 0 + i.val * d
  have start : u 0 = t 0 := by simp [u]
  have last : u (Fin.last (m+1)) = t (Fin.succ 0) := by
    simp only [u,d,Fin.val_last,Nat.cast_add,Nat.cast_one]
    rw [mul_div_cancel₀ _ (by positivity : (m:ℝ)+1 ≠ 0)]
    ring
  have mono : StrictMono u := fun i j h ↦ add_lt_add_right
    (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr (show i.val < j.val from h)) pos) _
  let w (j : Fin n) := t j.succ.succ
  have lo (i : Fin (m+2)) : t 0 ≤ u i := start ▸ mono.monotone (Fin.zero_le i)
  have hi (i : Fin (m+2)) : u i ≤ t (Fin.succ 0) := (mono.monotone (Fin.le_last i)).trans_eq last
  have gap (j : Fin n) : t (Fin.succ 0) < w j :=
    ht.1 (Fin.succ_lt_succ_iff.mpr (Fin.succ_pos j))
  have bound (i) : t 0 ≤ Fin.append u w i ∧ Fin.append u w i < t 0 + 2 * Real.pi := by
    cases i using Fin.addCases with
    | left i =>
      rw [Fin.append_left]
      exact ⟨lo i,(hi i).trans_lt (ht.2 _ _)⟩
    | right j =>
      rw [Fin.append_right]
      exact ⟨(diff.trans (gap j)).le,ht.2 _ _⟩
  refine ⟨u,start,last,?_,fun i j ↦ by
    change Fin.append u w j < Fin.append u w i + 2 * Real.pi
    linarith [(bound i).1,(bound j).2]⟩
  change StrictMono (Fin.append u w)
  intro i j
  cases i using Fin.addCases <;> cases j using Fin.addCases <;>
    simp only [Fin.append_left,Fin.append_right,Fin.lt_def,Fin.val_castAdd,Fin.val_natAdd]
  · exact fun h ↦ mono h
  · exact fun _ ↦ lt_of_le_of_lt (hi _) (gap _)
  · intro h; omega
  intro h
  apply ht.1
  simp only [Fin.lt_def,Fin.val_succ]
  omega

theorem ruralDivisions_aux_addRim {A : Set V} {v : V → ℂ} {P : E → Set ℂ}
    {L : Set E} (old : ruralDivisions_aux_web a b A H v P)
    (ink : ruralDivisions_aux_ink A H v P ⊆ ball 0 1 ∪ v '' A)
    (ends : vertices a b (H ∪ L) ⊆ A)
    (Q : E → Set ℂ) (arc : ∀ i ∈ L, jordanCurves_aux_arc (Q i) (v (a i)) (v (b i)))
    (on : ∀ i ∈ L, Q i ⊆ sphere (0 : ℂ) 1)
    (vertex : ∀ i ∈ L, ∀ w ∈ A, v w ∈ Q i → a i = w ∨ b i = w)
    (meet : ∀ i ∈ L, ∀ j ∈ L, i ≠ j → Q i ∩ Q j ⊆ v '' A)
    (bound : v '' A ⊆ closedBall (0 : ℂ) 1) :
    ∃ R, ruralDivisions_aux_web a b A (H ∪ L) v R ∧
      ruralDivisions_aux_ink A (H ∪ L) v R ⊆ closedBall 0 1 := by
  let R (e) := if e ∈ H then P e else Q e
  have sub : ruralDivisions_aux_ink A (H ∪ L) v R ⊆
      ruralDivisions_aux_ink A H v P ∪ sphere (0 : ℂ) 1 := by
    rintro z (h|h)
    · exact .inl (.inl h)
    obtain ⟨i,hi,h⟩ := Set.mem_iUnion₂.mp h
    unfold R at h
    split_ifs at h with m
    · exact .inl (.inr (Set.mem_iUnion₂.mpr ⟨i,m,h⟩))
    exact .inr (on _ (hi.resolve_left m) h)
  have cross (i) (hi : i ∈ H) (j) (hj : j ∈ L) : P i ∩ Q j ⊆ v '' A :=
    fun _ h ↦ (ink (.inr (Set.mem_iUnion₂.mpr ⟨i,hi,h.1⟩))).resolve_left
      (ruralDivisions_aux_notOn (on j hj h.2))
  refine ⟨R,⟨ends,old.one,?_,?_,?_,?_⟩,
    sub.trans (Set.union_subset (ink.trans (Set.union_subset ball_subset_closedBall bound))
      sphere_subset_closedBall)⟩
  · intro i hi
    unfold R
    split_ifs with h
    · exact old.arc _ h
    exact arc _ (hi.resolve_left h)
  · intro i hi
    unfold R
    split_ifs with h
    · exact old.vertex _ h
    exact vertex _ (hi.resolve_left h)
  · intro i hi j hj ne
    unfold R
    split_ifs with m n n
    · exact old.meet _ m _ n ne
    · exact cross _ m _ (hj.resolve_left n)
    · rw [Set.inter_comm]
      exact cross _ n _ (hi.resolve_left m)
    exact meet _ (hi.resolve_left m) _ (hj.resolve_left n) ne
  intro w hw
  obtain ⟨C,y,c,f⟩ := old.free _ hw
  exact ⟨C,y,c,fun _ h ↦ ⟨(f h).1,fun k ↦ (sub k).elim (f h).2
    (fun m ↦ ruralDivisions_aux_notOn m (f h).1)⟩⟩

/-- Contract the rim away from the vertices retained on the outer
face. All old arcs and unused arcs are carried by the same injection. -/
theorem ruralDivisions_aux_contract {A : Set V} {v : V → ℂ} {P : E → Set ℂ}
    (web : ruralDivisions_aux_web a b A H v P)
    (bound : ruralDivisions_aux_ink A H v P ⊆ closedBall 0 1)
    {p : Fin (n+1) → V} {t : Fin (n+1) → ℝ}
    (rim : ∀ i, v (p i) = ruralDivisions_aux_at (t i)) :
    ∃ u : V → ℂ, ∃ Q : E → Set ℂ, ruralDivisions_aux_web a b A H u Q ∧
      (∀ i, u (p i) = ruralDivisions_aux_at (t i)) ∧
      ruralDivisions_aux_ink A H u Q ⊆ ball 0 1 ∪ u '' Set.range p := by
  let R := v '' Set.range p
  have on : R ⊆ sphere (0 : ℂ) 1 := by
    rintro _ ⟨_,⟨i,rfl⟩,rfl⟩
    rw [rim]
    exact ruralDivisions_aux_atSphere _
  obtain ⟨F,cf,inj,fix,move⟩ := ruralDivisions_aux_pull R
    ((Set.finite_range p).image v).isClosed ⟨v (p 0),_,⟨0,rfl⟩,rfl⟩ on
  have vb (w) (hw : w ∈ A) := bound (.inl ⟨w,hw,rfl⟩)
  have pb (i) (hi : i ∈ H) : P i ⊆ closedBall 0 1 :=
    fun _ h ↦ bound (.inr (Set.mem_iUnion₂.mpr ⟨i,hi,h⟩))
  let u := F ∘ v
  let Q i := F '' P i
  have cover : ruralDivisions_aux_ink A H u Q ⊆ F '' ruralDivisions_aux_ink A H v P := by
    rintro z (⟨w,hw,rfl⟩|h)
    · exact ⟨_,.inl ⟨w,hw,rfl⟩,rfl⟩
    obtain ⟨i,hi,w,hw,rfl⟩ := Set.mem_iUnion₂.mp h
    exact ⟨_,.inr (Set.mem_iUnion₂.mpr ⟨i,hi,hw⟩),rfl⟩
  refine ⟨u,Q,⟨web.ends,fun x hx y hy h ↦ web.one hx hy (inj (vb x hx) (vb y hy) h),
    fun i h ↦ jordanCurves_aux_mapArc (web.arc _ h) (pb _ h) cf.continuousOn inj,?_,?_,?_⟩,
    fun i ↦ (fix _ ⟨_,⟨i,rfl⟩,rfl⟩).trans (rim i),?_⟩
  · rintro i hi w hw ⟨z,hz,e⟩
    exact web.vertex i hi w hw (inj (pb i hi hz) (vb w hw) e ▸ hz)
  · rintro i hi j hj ne _ ⟨⟨z,hz,rfl⟩,w,hw,e⟩
    obtain ⟨x,hx,rfl⟩ := web.meet _ hi _ hj ne ⟨hz,inj (pb j hj hw) (pb i hi hz) e ▸ hw⟩
    exact ⟨x,hx,rfl⟩
  · intro w hw
    obtain ⟨C,y,c,f⟩ := web.free w hw
    have cb : C ⊆ closedBall 0 1 := by
      intro z hz
      by_cases e : z = v w
      · exact e.symm ▸ vb w hw
      exact ball_subset_closedBall (f ⟨hz,e⟩).1
    refine ⟨_,_,jordanCurves_aux_mapArc c cb cf.continuousOn inj,?_⟩
    rintro _ ⟨⟨z,hz,rfl⟩,off⟩
    have h := f (show z ∈ C \ {v w} from
      ⟨hz,fun e ↦ off (congrArg F (show z = v w from e))⟩)
    refine ⟨move _ (cb hz) (fun k ↦ ruralDivisions_aux_notOn (on k) h.1),?_⟩
    intro k
    obtain ⟨r,hr,e⟩ := cover k
    exact h.2 (inj (bound hr) (cb hz) e ▸ hr)
  intro z hz
  obtain ⟨w,hw,rfl⟩ := cover hz
  by_cases h : w ∈ R
  · obtain ⟨x,hx,rfl⟩ := h
    exact .inr ⟨x,hx,rfl⟩
  exact .inl (move _ (bound hw) h)

theorem ruralDivisions_aux_active (p : Fin (m+2) → V) (w : Fin n → V)
    {e : Fin (m+1) → E} (row : Rural.Strip a b H p e) :
    vertices a b (Rural.shed a b H p) ∪ Set.range (Fin.append p w) =
      vertices a b H ∪ Set.range (Rural.ring (p 0) (p (Fin.last (m+1))) w) := by
  have path (i) : p i ∈ vertices a b H := by
    have ends (j : Fin (m+1)) : p j.castSucc ∈ vertices a b H ∧ p j.succ ∈ vertices a b H := by
      rcases row.across j with ⟨l,r⟩|⟨l,r⟩
      · exact ⟨.inl ⟨_,row.edges j,l⟩,.inr ⟨_,row.edges j,r⟩⟩
      exact ⟨.inr ⟨_,row.edges j,r⟩,.inl ⟨_,row.edges j,l⟩⟩
    cases i using Fin.cases with
    | zero => exact (ends 0).1
    | succ j => exact (ends j).2
  have app : Set.range (Fin.append p w) = Set.range p ∪ Set.range w := by
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨i,rfl⟩
      cases i using Fin.addCases with
      | left j => exact .inl ⟨j,(Fin.append_left _ _ _).symm⟩
      | right j => exact .inr ⟨j,(Fin.append_right _ _ _).symm⟩
    rintro _ (⟨j,rfl⟩|⟨j,rfl⟩)
    · exact ⟨_,Fin.append_left _ _ j⟩
    exact ⟨_,Fin.append_right _ _ j⟩
  rw [Rural.ring,Fin.range_cons,Fin.range_cons,app]
  have sub : vertices a b (Rural.shed a b H p) ⊆ vertices a b H :=
    Set.union_subset_union (Set.image_mono fun _ h ↦ h.1) (Set.image_mono fun _ h ↦ h.1)
  have back : vertices a b H ⊆ vertices a b (Rural.shed a b H p) ∪ Set.range p := by
    rintro _ (⟨i,h,rfl⟩|⟨i,h,rfl⟩)
    · exact or_iff_not_imp_right.mpr fun m ↦ .inl ⟨_,⟨h,.inl m⟩,rfl⟩
    exact or_iff_not_imp_right.mpr fun m ↦ .inr ⟨_,⟨h,.inr m⟩,rfl⟩
  apply Set.Subset.antisymm
  · rintro z (h|⟨i,rfl⟩|h)
    · exact .inl (sub h)
    · exact .inl (path i)
    exact .inr (.inr (.inr h))
  rintro z (h|rfl|rfl|h)
  · exact (back h).imp_right Or.inl
  · exact .inr (.inl ⟨_,rfl⟩)
  · exact .inr (.inl ⟨_,rfl⟩)
  exact .inr (.inr h)

/-- A missing rim edge is charged twice. A strip exposes one missing
edge per step of the path and replaces at most one old gap. -/
def ruralDivisions_aux_gap (a b : E → V) (H : Set E) (x y : V) :=
  if Adj a b H x y then 0 else 1

def ruralDivisions_aux_track (a b : E → V) (H : Set E) (s : V) : V → List V → ℕ
  | x, [] => ruralDivisions_aux_gap a b H x s
  | x, y :: l => ruralDivisions_aux_gap a b H x y + ruralDivisions_aux_track a b H s y l

def ruralDivisions_aux_missing (a b : E → V) (H : Set E) : List V → ℕ
  | [] => 0
  | x :: l => ruralDivisions_aux_track a b H x x l

private theorem ruralDivisions_aux_trackEnd (a b : E → V) (H : Set E)
    (x y s : V) (l : List V) :
    ruralDivisions_aux_track a b H s x (l ++ [y]) =
      ruralDivisions_aux_track a b H y x l + ruralDivisions_aux_gap a b H y s := by
  induction l generalizing x with
  | nil => rfl
  | cons z l ih => simp only [List.cons_append,ruralDivisions_aux_track,ih,add_assoc]

theorem ruralDivisions_aux_cycle (a b : E → V) (H : Set E) (l : List V) (i : ℕ) :
    ruralDivisions_aux_missing a b H (l.rotate i) = ruralDivisions_aux_missing a b H l := by
  induction i generalizing l with
  | zero => simp
  | succ i ih =>
    match l with
    | [] => simp
    | [x] => simp
    | x :: y :: l =>
      rw [List.rotate_cons_succ,ih,List.cons_append,ruralDivisions_aux_missing,
        ruralDivisions_aux_missing,ruralDivisions_aux_trackEnd,ruralDivisions_aux_track,add_comm]

theorem ruralDivisions_aux_cycleFin (p : Fin (n+1) → V) (i : Fin (n+1)) :
    List.ofFn (Rural.rot p i) = (List.ofFn p).rotate i.val := by
  apply List.ext_getElem
  · simp
  intro k hk hk'
  rw [List.getElem_rotate,List.getElem_ofFn,List.getElem_ofFn,Rural.rot]
  apply congrArg p
  apply Fin.ext
  simp only [Fin.val_add,List.length_ofFn]

private theorem ruralDivisions_aux_trackLe (a b : E → V) (H : Set E)
    (x y s : V) (l : List V) :
    ruralDivisions_aux_track a b H s x l ≤ ruralDivisions_aux_track a b H y x l + 1 := by
  induction l generalizing x with
  | nil => simp only [ruralDivisions_aux_track,ruralDivisions_aux_gap]; split_ifs <;> omega
  | cons z l ih => simp only [ruralDivisions_aux_track]; have := ih z; omega

theorem ruralDivisions_aux_missingCons (a b : E → V) (H : Set E) (s : V) (l : List V) :
    ruralDivisions_aux_missing a b H (s::l) ≤ ruralDivisions_aux_missing a b H l + 2 := by
  cases l with
  | nil =>
    simp only [ruralDivisions_aux_missing,ruralDivisions_aux_track,ruralDivisions_aux_gap]
    split <;> decide
  | cons x l =>
    simp only [ruralDivisions_aux_missing,ruralDivisions_aux_track]
    have := ruralDivisions_aux_trackLe a b H x x s l
    unfold ruralDivisions_aux_gap
    split <;> omega

end
end Disk
end GroupOptimization.DeltaModularIP
end
