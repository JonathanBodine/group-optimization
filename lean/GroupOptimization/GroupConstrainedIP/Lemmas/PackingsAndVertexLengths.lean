import GroupOptimization.GroupConstrainedIP.Lemmas.FlowAlgorithm

/-!
# Packings and vertex lengths

For the subgroup test we work in the lift by the full group. Only return
arcs from group coordinates outside the subgroup may carry flow.
The dual potential system includes the length budget. Its
infeasibility certificate gives the rooted flows after normalization.

For rounding we greedily select disjoint cycles. If there are too few,
we partition a heavy reference cycle into batches, run the disjoint
paths algorithm on each batch and project the paths back to the graph.
Both constructions use the same procedure for extracting a simple
cycle from a closed walk.
-/

noncomputable section

namespace GroupOptimization.Graphic

open GainGraphs Finset

theorem testForFixedSubgroup_aux_ends_perm {V E G : Type*} {D : GainMultidigraph V E G} (C : SimpleCycle D) :
    (C.arcs.map D.tail).Perm (C.arcs.map D.head) := by
  have h := follows_vertices C.follows
  rw [C.closed] at h
  apply List.Perm.cons_inv (a := C.start)
  exact List.IsRotated.cons_append_singleton.perm.trans (List.Perm.of_eq h)

end GroupOptimization.Graphic

namespace GroupOptimization.testForFixedSubgroup_aux_Rows

open GainGraphs Toll
open scoped Classical

theorem testForFixedSubgroup_aux_mem_mask {q : ℕ} {G : Type*} [AddCommGroup G] (g : Fin q ≃ G)
    {L : AddSubgroup G} {i : Fin q} : i ∈ mask g L ↔ g i ∈ L := by simp [mask]

def price {V E G : Type*} (D : GainMultidigraph V E G) (d : E → ℚ) (y : V → ℚ) (e : E) :=
  d e + y (D.head e)

theorem testForFixedSubgroup_aux_toll_sum {V E G : Type*} {D : GainMultidigraph V E G} (C : SimpleCycle D) (y : V → ℚ) :
    ((C.arcs.map D.head).map y).sum = ∑ v ∈ C.verts, y v := by
  rw [SimpleCycle.verts, List.sum_toFinset _ C.nodupVerts]
  exact ((Graphic.testForFixedSubgroup_aux_ends_perm C).map y).sum_eq.symm

section
variable {V E G : Type*} [AddCommGroup G] {D : GainMultidigraph V E G}

/-- Potentials for walks from each root, indexed by terminal vertex and gain. -/
def Potential (D : GainMultidigraph V E G) (L : AddSubgroup G) (p : E → ℚ)
    (z : V → V → G → ℚ) : Prop :=
  (∀ u, z u u 0 ≤ 0) ∧ (∀ u g, g ∉ L → 1 ≤ z u u g) ∧
  ∀ u e g, z u (D.head e) (g + D.gain e) ≤ z u (D.tail e) g + p e

variable {L : AddSubgroup G} {p : E → ℚ} {z : V → V → G → ℚ}

theorem Potential.testForFixedSubgroup_aux_bound (h : Potential D L p z) (r u v : V) (g : G)
    (es : List E) (hw : Follows D u es v) :
    z r v (g + (es.map D.gain).sum) ≤ z r u g + (es.map p).sum := by
  induction es generalizing u g with
  | nil =>
    change u = v at hw
    simp [hw]
  | cons e es ih =>
    obtain ⟨he,hf⟩ := hw
    subst u
    simp only [List.map_cons,List.sum_cons,← add_assoc]
    exact (ih _ _ hf).trans (add_le_add_left (h.2.2 r e g) _)

theorem Potential.testForFixedSubgroup_aux_walk (h : Potential D L p z) (W : Walk D)
    (hc : W.finish = W.start) (hn : W.gain ∉ L) :
    1 ≤ (W.arcs.map p).sum := by
  have hb := h.testForFixedSubgroup_aux_bound W.start _ _ 0 W.arcs W.follows
  rw [hc, zero_add] at hb
  exact (h.2.1 _ _ hn).trans (hb.trans (add_le_of_nonpos_left (h.1 _)))

end

open Polyhedra Matrix GroupSFM.Machine GainGraphs Graphic.Grid
open scoped Classical

abbrev Row (t : ℕ) := (Fin t → ℚ) × ℚ
abbrev Rows (r t : ℕ) := Fin r → Row t

variable {r s t n q e : ℕ}

def Holds (R : Rows r t) (v : Fin t → ℚ) : Prop := ∀ i, (R i).1 ⬝ᵥ v ≤ (R i).2

theorem testForFixedSubgroup_aux_append (R : Rows r t) (S : Rows s t) (v : Fin t → ℚ) :
    Holds (Fin.append R S) v ↔ Holds R v ∧ Holds S v := by
  simp [Holds, Fin.forall_fin_add]

theorem testForFixedSubgroup_aux_flatten (R : Fin r → Rows s t) (v : Fin t → ℚ) :
    Holds (flat R) v ↔ ∀ i, Holds (R i) v := by
  unfold Holds
  rw [forall_pack]
  simp only [flat_pack]

def unit (i : Fin t) : Fin t → ℚ := fun j ↦ if i = j then 1 else 0

@[local simp] theorem testForFixedSubgroup_aux_unit_dot (i : Fin t) (v : Fin t → ℚ) : unit i ⬝ᵥ v = v i := by
  simp [unit,dotProduct,ite_mul]

abbrev dim (n q : ℕ) := n + n * (n * q)

def yIdx (q : ℕ) (u : Fin n) : Fin (dim n q) := u.castAdd _

variable {G : Type*} (g : Fin q ≃ G)

def zIdx (u v : Fin n) (h : G) : Fin (dim n q) := (pack u (pack v (g.symm h))).natAdd n

def total (n q : ℕ) : Fin (dim n q) → ℚ := fun j ↦ if j.val < n then 1 else 0

@[local simp] theorem testForFixedSubgroup_aux_total_dot (v : Fin (dim n q) → ℚ) :
    total n q ⬝ᵥ v = ∑ i, front v i := by
  simp [dotProduct,dim,Fin.sum_univ_add,total,front]

def write (y : Fin n → ℚ) (z : Fin n → Fin n → G → ℚ) : Fin (dim n q) → ℚ :=
  join y (fun u ↦ flat (fun v i ↦ z u v (g i)))

def read (w : Fin (dim n q) → ℚ) (u v : Fin n) (h : G) : ℚ := w (zIdx g u v h)

@[local simp] theorem testForFixedSubgroup_aux_write_front (y : Fin n → ℚ) (z : Fin n → Fin n → G → ℚ) :
    front (write g y z) = y := by simp [write]

@[local simp] theorem testForFixedSubgroup_aux_read_write (y : Fin n → ℚ) (z : Fin n → Fin n → G → ℚ) :
    read g (write g y z) = z := by
  funext u v h
  simp [read, write, zIdx]

variable [AddCommGroup G] (D : GainMultidigraph (Fin n) (Fin e) G) (d : Fin e → ℚ) (b : ℕ)
  (L : AddSubgroup G)

noncomputable def outside (u : Fin n) (i : Fin q) : Row (dim n q) :=
  if g i ∈ L then (0,0) else (- unit (zIdx g u u (g i)), -1)

def relax (u : Fin n) (a : Fin e) (i : Fin q) : Row (dim n q) :=
  (unit (zIdx g u (D.head a) (g i + D.gain a)) - unit (zIdx g u (D.tail a) (g i)) -
    unit (yIdx q (D.head a)), d a)

abbrev count (n e q : ℕ) := 1 + (n + (n + (n*q + n*(e*q))))

noncomputable def rows : Rows (count n e q) (dim n q) :=
  Fin.append (fun _ : Fin 1 ↦ (total n q, (b : ℚ)))
    (Fin.append (fun u : Fin n ↦ (- unit (yIdx q u), 0))
      (Fin.append (fun u : Fin n ↦ (unit (zIdx g u u 0), 0))
        (Fin.append (flat (outside g L)) (flat fun u ↦ flat (relax g D d u)))))

theorem testForFixedSubgroup_aux_outside_iff (w : Fin (dim n q) → ℚ) :
    Holds (flat (outside g L)) w ↔ ∀ u h, h ∉ L → 1 ≤ read g w u u h := by
  rw [testForFixedSubgroup_aux_flatten]
  constructor
  · intro h u a ha
    simpa [outside,ha,neg_dotProduct,read] using h u (g.symm a)
  · intro h u i
    by_cases hi : g i ∈ L
    · simp [outside,hi]
    · simpa [outside,hi,neg_dotProduct,read] using h u (g i) hi

theorem testForFixedSubgroup_aux_relax_iff (w : Fin (dim n q) → ℚ) :
    Holds (flat fun u ↦ flat (relax g D d u)) w ↔
      ∀ u a h, read g w u (D.head a) (h + D.gain a) ≤
        read g w u (D.tail a) h + price D d (front w) a := by
  simp only [testForFixedSubgroup_aux_flatten]
  simp only [Holds,relax,sub_dotProduct,testForFixedSubgroup_aux_unit_dot,read,price]
  constructor
  · intro h u a l
    have hh := h u a (g.symm l)
    rw [g.apply_symm_apply] at hh
    change _ ≤ _ + (_ + w (yIdx q (D.head a)))
    linarith
  · intro h u a i
    have hh := h u a (g i)
    change _ ≤ _ + (_ + w (yIdx q (D.head a))) at hh
    linarith

theorem testForFixedSubgroup_aux_rows_iff (w : Fin (dim n q) → ℚ) :
    Holds (rows g D d b L) w ↔ Budget (front w) b ∧ Potential D L (price D d (front w)) (read g w) := by
  rw [rows,testForFixedSubgroup_aux_append,testForFixedSubgroup_aux_append,
    testForFixedSubgroup_aux_append,testForFixedSubgroup_aux_append,
    testForFixedSubgroup_aux_outside_iff,testForFixedSubgroup_aux_relax_iff]
  simp only [Holds, testForFixedSubgroup_aux_total_dot, forall_const, neg_dotProduct, testForFixedSubgroup_aux_unit_dot, neg_nonpos,
    Budget, Potential]
  exact ⟨fun ⟨s,h,z⟩ ↦ ⟨⟨h,s⟩,z⟩, fun ⟨⟨h,s⟩,z⟩ ↦ ⟨s,h,z⟩⟩

end GroupOptimization.testForFixedSubgroup_aux_Rows

/-!
# Assembling and testing indexed rational inequalities
-/

namespace GroupOptimization.GroupSFM.Machine

open testForFixedSubgroup_aux_Rows Graphic.Grid

def Value.testForFixedSubgroup_aux_inequality {t : ℕ} (R : Row t) : Value := .pair (.rats R.1) (.rat R.2)

def Value.testForFixedSubgroup_aux_inequalities {r t : ℕ} (R : Rows r t) : Value :=
  .vec r fun i ↦ .testForFixedSubgroup_aux_inequality (R i)

namespace Run

universe w

variable {Ω : Type w} {E : Env Ω} {r s t : Ω → ℕ}

theorem testForFixedSubgroup_aux_tollUnit {i : ∀ u, Fin (t u)} (ht : SP E (fun u ↦ .idx (t u)))
    (hi : SP E (fun u ↦ .idx (i u).val)) :
    SP E (fun u ↦ .rats (testForFixedSubgroup_aux_Rows.unit (i u))) := by
  refine ht.vector fun D l hj ↦ ?_
  exact ((hi.pull l).eqFin hj).iteQ (oneQ D) (zeroQ D)

theorem testForFixedSubgroup_aux_tollZero (ht : SP E (fun u ↦ .idx (t u))) :
    SP E (fun u ↦ .rats (0 : Fin (t u) → ℚ)) :=
  ht.vector fun D _ _ ↦ zeroQ D

theorem testForFixedSubgroup_aux_tollNeg {x : ∀ u, Fin (t u) → ℚ} (h : SP E (fun u ↦ .rats (x u))) :
    SP E (fun u ↦ .rats (-x u)) :=
  h.len.vector fun _ l hi ↦ ((h.pull l).entry hi).negQ

theorem testForFixedSubgroup_aux_tollSub {x y : ∀ u, Fin (t u) → ℚ}
    (h : SP E (fun u ↦ .rats (x u))) (k : SP E (fun u ↦ .rats (y u))) :
    SP E (fun u ↦ .rats (x u - y u)) :=
  h.len.vector fun _ l hi ↦ ((h.pull l).entry hi).subQ ((k.pull l).entry hi)

theorem testForFixedSubgroup_aux_tollAppend {A : ∀ u, Rows (r u) (t u)} {B : ∀ u, Rows (s u) (t u)}
    (ha : SP E (fun u ↦ .testForFixedSubgroup_aux_inequalities (A u)))
    (hb : SP E (fun u ↦ .testForFixedSubgroup_aux_inequalities (B u))) :
    SP E (fun u ↦ .testForFixedSubgroup_aux_inequalities (Fin.append (A u) (B u))) := by
  refine (ha.appendArray hb).congr fun u ↦ congrArg (Value.vec _) ?_
  funext i
  induction i using Fin.addCases <;> simp

theorem testForFixedSubgroup_aux_tollBlock {A : ∀ u, Fin (r u) → Rows (s u) (t u)}
    (hr : SP E (fun u ↦ .idx (r u))) (hs : SP E (fun u ↦ .idx (s u)))
    (body : ∀ D : Env (Steps r), Lift D E Sigma.fst → SP D (fun i ↦ .idx i.2.val) →
      SP D (fun i ↦ .testForFixedSubgroup_aux_inequalities (A i.1 i.2))) :
    SP E (fun u ↦ .testForFixedSubgroup_aux_inequalities (flat (A u))) :=
  gridBlock (x := fun u i j ↦ .testForFixedSubgroup_aux_inequality (A u i j)) (hr.vec body) hs

theorem testForFixedSubgroup_aux_tollArray {A : ∀ u, Rows (r u) (t u)}
    (hr : SP E (fun u ↦ .idx (r u)))
    (body : ∀ D : Env (Steps r), Lift D E Sigma.fst → SP D (fun i ↦ .idx i.2.val) →
      SP D (fun i ↦ .testForFixedSubgroup_aux_inequality (A i.1 i.2))) :
    SP E (fun u ↦ .testForFixedSubgroup_aux_inequalities (A u)) := hr.vec body

end Run
end GroupOptimization.GroupSFM.Machine

/-!
# Subgroup masks by addition table scans
-/

namespace GroupOptimization.GroupSFM.Machine.Run

open testForFixedSubgroup_aux_Rows
open scoped Classical

variable {Ω : Type*} {E : Env Ω} {q : Ω → ℕ} {m : ℕ}
  {G : Ω → Type*} [∀ u, AddCommGroup (G u)] {g : ∀ u, Fin (q u) ≃ G u}
  {H L : ∀ u, AddSubgroup (G u)}

omit [∀ u, AddCommGroup (G u)] in
theorem testForFixedSubgroup_aux_groupAt {i : ∀ u, Fin (q u)} (g : ∀ u, Fin (q u) ≃ G u)
    (hi : SP E (fun u ↦ .idx (i u).val)) :
    SP E (fun u ↦ .element (g u) (g u (i u))) :=
  hi.congr fun u ↦ by simp [Value.element]

end GroupOptimization.GroupSFM.Machine.Run

/-!
# Writing the lifted LP from the graph, lengths and subgroup mask
-/

namespace GroupOptimization.GroupSFM.Machine.Run

open GainGraphs testForFixedSubgroup_aux_Rows
open scoped Classical

variable {Ω : Type*} {E : Env Ω} {n e q : Ω → ℕ}
  {G : Ω → Type*} [∀ u, AddCommGroup (G u)] {g : ∀ u, Fin (q u) ≃ G u}
  {D : ∀ u, GainMultidigraph (Fin (n u)) (Fin (e u)) (G u)}
  {L : ∀ u, AddSubgroup (G u)}

theorem testForFixedSubgroup_aux_tollDim (hn : SP E (fun u ↦ .idx (n u))) (hq : SP E (fun u ↦ .idx (q u))) :
    SP E (fun u ↦ .idx (dim (n u) (q u))) := hn.add (hn.mul (hn.mul hq))

theorem testForFixedSubgroup_aux_tollRoot {x y : ∀ u, Fin (n u)} {h : ∀ u, G u}
    (hn : SP E (fun u ↦ .idx (n u))) (ht : SP E (fun u ↦ .group (g u)))
    (hx : SP E (fun u ↦ .idx (x u).val)) (hy : SP E (fun u ↦ .idx (y u).val))
    (hh : SP E (fun u ↦ .element (g u) (h u))) :
    SP E (fun u ↦ .idx (zIdx (g u) (x u) (y u) (h u)).val) := by
  have hq := ht.snd.len
  exact hn.add ((hn.mul hq).packIndex hx
    (hq.packIndex (v := fun u ↦ (g u).symm (h u)) hy hh))

theorem testForFixedSubgroup_aux_tollOutside {x : ∀ u, Fin (n u)} {i : ∀ u, Fin (q u)}
    (hn : SP E (fun u ↦ .idx (n u))) (ht : SP E (fun u ↦ .group (g u)))
    (hl : SP E (fun u ↦ .mask (Toll.mask (g u) (L u))))
    (hx : SP E (fun u ↦ .idx (x u).val)) (hi : SP E (fun u ↦ .idx (i u).val)) :
    SP E (fun u ↦ .testForFixedSubgroup_aux_inequality (outside (g u) (L u) (x u) (i u))) := by
  have hd := hn.testForFixedSubgroup_aux_tollDim ht.snd.len
  have hz := hn.testForFixedSubgroup_aux_tollRoot ht hx hx (testForFixedSubgroup_aux_groupAt g hi)
  have cond := (hl.mem hi).iff (B := fun u ↦ g u (i u) ∈ L u) fun _ ↦ testForFixedSubgroup_aux_Rows.testForFixedSubgroup_aux_mem_mask _
  refine (cond.ite (hd.testForFixedSubgroup_aux_tollZero.both (zeroQ E))
    ((hd.testForFixedSubgroup_aux_tollUnit hz).testForFixedSubgroup_aux_tollNeg.both (oneQ E).negQ)).congr fun u ↦ ?_
  unfold outside
  split <;> rfl

variable {d : ∀ u, Fin (e u) → ℚ}

theorem testForFixedSubgroup_aux_tollRelax {x : ∀ u, Fin (n u)} {a : ∀ u, Fin (e u)} {i : ∀ u, Fin (q u)}
    (hn : SP E (fun u ↦ .idx (n u))) (ht : SP E (fun u ↦ .group (g u)))
    (hx : SP E (fun u ↦ .idx (x u).val)) (hi : SP E (fun u ↦ .idx (i u).val))
    (hs : SP E (fun u ↦ .idx ((D u).src (a u)).val))
    (hr : SP E (fun u ↦ .idx ((D u).dst (a u)).val))
    (hg : SP E (fun u ↦ .element (g u) ((D u).gain (a u))))
    (hc : SP E (fun u ↦ .rat (d u (a u)))) :
    SP E (fun u ↦ .testForFixedSubgroup_aux_inequality (relax (g u) (D u) (d u) (x u) (a u) (i u))) := by
  have hd := hn.testForFixedSubgroup_aux_tollDim ht.snd.len
  have hj := testForFixedSubgroup_aux_groupAt g hi
  have hz := hd.testForFixedSubgroup_aux_tollUnit (hn.testForFixedSubgroup_aux_tollRoot ht hx hr (ht.plus hj hg))
  have hy := hd.testForFixedSubgroup_aux_tollUnit (hn.testForFixedSubgroup_aux_tollRoot ht hx hs hj)
  have h := hd.testForFixedSubgroup_aux_tollUnit (i := fun u ↦ yIdx (q u) ((D u).dst (a u))) hr
  exact ((hz.testForFixedSubgroup_aux_tollSub hy).testForFixedSubgroup_aux_tollSub h).both hc

theorem testForFixedSubgroup_aux_tollRows (hn : SP E (fun u ↦ .idx (n u))) (ht : SP E (fun u ↦ .group (g u)))
    (hs : SP E (fun u ↦ .vec (e u) fun i ↦ .idx ((D u).src i).val))
    (hr : SP E (fun u ↦ .vec (e u) fun i ↦ .idx ((D u).dst i).val))
    (hg : SP E (fun u ↦ .labels (g u) (D u).gain)) (hc : SP E (fun u ↦ .rats (d u)))
    (hl : SP E (fun u ↦ .mask (Toll.mask (g u) (L u)))) {b : Ω → ℕ} (hb' : SP E (fun u ↦ .idx (b u))) :
    SP E (fun u ↦ .testForFixedSubgroup_aux_inequalities (rows (g u) (D u) (d u) (b u) (L u))) := by
  have hq := ht.snd.len
  have hd := hn.testForFixedSubgroup_aux_tollDim hq
  have hb : SP E (fun u ↦ .rats (total (n u) (q u))) :=
    hd.vector fun F l hj ↦ (hj.lt (hn.pull l)).iteQ (oneQ F) (zeroQ F)
  unfold rows
  refine testForFixedSubgroup_aux_tollAppend
    ((one E).testForFixedSubgroup_aux_tollArray fun _ l _ ↦ (hb.pull l).both (hb'.castQ.pull l)) ?_
  refine testForFixedSubgroup_aux_tollAppend (hn.testForFixedSubgroup_aux_tollArray fun F l hi ↦ ?_) ?_
  · exact ((hd.pull l).testForFixedSubgroup_aux_tollUnit
      (i := fun i ↦ yIdx (q i.1) i.2) hi).testForFixedSubgroup_aux_tollNeg.both (zeroQ F)
  refine testForFixedSubgroup_aux_tollAppend (hn.testForFixedSubgroup_aux_tollArray fun F l hi ↦ ?_) ?_
  · have hz := (hn.pull l).testForFixedSubgroup_aux_tollRoot (ht.pull l) hi hi (ht.fst.pull l)
    exact ((hd.pull l).testForFixedSubgroup_aux_tollUnit hz).both (zeroQ F)
  refine testForFixedSubgroup_aux_tollAppend (hn.testForFixedSubgroup_aux_tollBlock hq fun F l hi ↦ ?_) ?_
  · exact (hq.pull l).testForFixedSubgroup_aux_tollArray fun _ k hj ↦
      (hn.pull (k.trans l)).testForFixedSubgroup_aux_tollOutside (ht.pull (k.trans l)) (hl.pull (k.trans l)) (hi.pull k) hj
  refine hn.testForFixedSubgroup_aux_tollBlock (hc.len.mul hq) fun F l hx ↦ ?_
  refine (hc.len.pull l).testForFixedSubgroup_aux_tollBlock (hq.pull l) fun U k ha ↦ ?_
  refine ((hq.pull l).pull k).testForFixedSubgroup_aux_tollArray fun W j hi ↦ ?_
  let r := j.trans (k.trans l)
  exact testForFixedSubgroup_aux_tollRelax (E := W) (D := fun i ↦ D i.1.1.1) (a := fun i ↦ i.1.2) (d := fun i ↦ d i.1.1.1)
    (hn.pull r) (ht.pull r) (hx.pull (j.trans k)) hi
    ((hs.pull r).get (ha.pull j)) ((hr.pull r).get (ha.pull j))
    ((hg.pull r).get (ha.pull j)) ((hc.pull r).entry (ha.pull j))

end GroupOptimization.GroupSFM.Machine.Run

/-!
# Charging the extraction of a simple cycle outside a subgroup

The mask is in the original group numbering. Erasing trivial-gain
segments uses only the addition table and this mask.
-/

namespace GroupOptimization.GroupSFM.Machine.Run

open RationalWalks GainGraphs
open scoped Classical

variable {Ω : Type*} {E : Env Ω} {e n q : Ω → ℕ}
    {G : Ω → Type*} [∀ i, AddCommGroup (G i)]
    {D : ∀ i, GainMultidigraph (Fin (n i)) (Fin (e i)) (G i)}
    {g : ∀ i, Fin (q i) ≃ G i}
    {H : ∀ i, AddSubgroup (G i)}
    {l : ∀ i, List (Fin (e i))}
    (ht : SP E (fun i ↦ .group (g i)))
    (hh : SP E (fun i ↦ .mask (Toll.mask (g i) (H i))))
    (hs : SP E (fun i ↦ .indices (fun j ↦ ((D i).tail j).val)))
    (hg : SP E (fun i ↦ .labels (g i) (D i).gain))
    (hl : SP E (fun i ↦ .pathIds (l i)))

include hh in
theorem testForFixedSubgroup_aux_elementIn {x : ∀ i, G i} (hx : SP E (fun i ↦ .element (g i) (x i))) :
    SP E (fun i ↦ .bit (decide (x i ∈ H i))) := by
  refine (hh.mem (i := fun i ↦ (g i).symm (x i)) hx).iff fun i ↦ ?_
  rw [testForFixedSubgroup_aux_Rows.testForFixedSubgroup_aux_mem_mask,(g i).apply_symm_apply]

include ht hh hs hg hl

theorem testForFixedSubgroup_aux_pathReduce : SP E (fun i ↦ .pathIds (reduce (D i) (H i) (l i))) := by
  refine (hl.pathRepeats hs).branchOn ?_ ?_
  · intro F r
    have hi := (hl.pull r).pathSegment (hs.pull r) (fun i ↦ i.2)
    have ho := (hl.pull r).pathBypass (hs.pull r) (fun i ↦ i.2)
    have hh' := (hh.pull r).testForFixedSubgroup_aux_elementIn ((ht.pull r).pathGain hi (hg.pull r))
    exact (hh'.ite ho hi).congr fun i ↦ by rw [reduce,dite_eq_left i.2]; split <;> rfl
  · intro F r
    exact (hl.pull r).congr fun i ↦ by rw [reduce,dite_eq_right i.2]

theorem testForFixedSubgroup_aux_pathExtract :
    SP E (fun i ↦ .pathIds (RationalWalks.extract (D i) (H i) (l i))) := by
  let s := fun i j ↦ Value.pathIds ((reduce (D i) (H i))^[j] (l i))
  refine hl.len.fold (s := s) hl ⟨?_,?_⟩ ?_
  · have hn := hl.len.idx_time
    have he := hs.len.idx_time
    refine ((((hn.mul he).add hn).add (.const 1)).pull Sigma.fst).mono fun i ↦ ?_
    have hm := (iterate_part (D i.1) (H i.1) (l i.1) i.2.val).length_le
    refine (Value.list_words (w := e i.1) (fun a _ ↦ a.isLt)).trans ?_
    exact Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_right _ hm) hm) _
  · refine (Small.const 0).mono fun i ↦ ?_
    exact Value.list_width (fun _ _ ↦ le_rfl)
  intro F r _ hz
  exact (testForFixedSubgroup_aux_pathReduce (ht.pull r) (hh.pull r) (hs.pull r) (hg.pull r) hz).congr
    fun i ↦ by simp only [s,Function.iterate_succ_apply']

end GroupOptimization.GroupSFM.Machine.Run

/-!
# A separate lifted network for each root

Keep all group coordinates in the lift for Claim 8.A. A
return arc goes from the chosen root with any group coordinate
to that root with coordinate zero. Inactive returns carry zero flow.
-/

namespace GroupOptimization.testForFixedSubgroup_aux_QuotientTest

open RationalWalks Graphic.Grid GainGraphs Finset
open scoped Classical

abbrev Arc (e q : ℕ) := Fin (q+e*q)
abbrev Node (n q : ℕ) := Fin (n*q)

variable {n e q : ℕ} {G : Type*} [AddCommGroup G]
  (g : Fin q ≃ G) (D : GainMultidigraph (Fin n) (Fin e) G)
  (d : Fin e → ℚ) (L : AddSubgroup G) (u : Fin n)

def atNode (v : Fin n) (a : G) := pack v (g.symm a)

def lift : GainMultidigraph (Node n q) (Arc e q) Unit where
  tail := join (pack u) fun a i ↦ pack (D.tail a) i
  head := join (fun _ ↦ atNode g u 0) fun a i ↦ atNode g (D.head a) (g i + D.gain a)
  gain := fun _ ↦ ()

def reward : Arc e q → ℚ := join (fun _ ↦ 1) fun a _ ↦ -d a

def charge (t : Fin n → ℚ) : Arc e q → ℚ :=
  join (fun _ ↦ 0) fun a _ ↦ t (D.head a)

def load (v : Fin n) : Arc e q → ℚ := charge D (fun j ↦ if v = j then 1 else 0)

def score (x : Fin n → Arc e q → ℚ) := ∑ u, ∑ a, x u a * reward d a

def usage (x : Fin n → Arc e q → ℚ) (v : Fin n) :=
  ∑ u, ∑ a, x u a * load D v a

def Active (x : Fin n → Arc e q → ℚ) :=
  ∀ u i, 0 < x u (i.castAdd _) → g i ∉ L

structure Mass (b : ℕ) (x : Fin n → Arc e q → ℚ) : Prop where
  circ : ∀ u, Circulation (lift g D u) (x u)
  active : Active g L x
  capacity : ∀ v, usage D x v ≤ 1
  large : (b:ℚ) < score d x

omit [AddCommGroup G] in
theorem testForFixedSubgroup_aux_load_nonneg (v : Fin n) (a : Arc e q) : 0 ≤ load D v a := by
  revert a
  rw [forall_join]
  constructor
  · simp [load,charge]
  intro _ _
  simp only [load,charge,join_right,flat_pack]
  split <;> norm_num

omit [AddCommGroup G] in
theorem testForFixedSubgroup_aux_charge_zero (a : Arc e q) : charge D 0 a = 0 := by
  revert a
  rw [forall_join]
  simp [charge]

end GroupOptimization.testForFixedSubgroup_aux_QuotientTest

/-!
# The separating certificate of the rooted potential test

An infeasible test already provides the fractional packing needed in
the alternative. No auxiliary optimization or decomposition oracle is
needed. We first read the certificate as a linear identity for all
potentials and all coefficients of the right hand side.
-/

namespace GroupOptimization.testForFixedSubgroup_aux_QuotientTest

open GainGraphs Graphic.Grid GroupSFM.Machine Matrix testForFixedSubgroup_aux_Rows
open scoped Classical

variable {r t n e q : ℕ} {R : Rows r t} {Y : Fin r → ℚ}

structure Certificate (R : Rows r t) (Y : Fin r → ℚ) : Prop where
  pos : ∀ i, 0 ≤ Y i
  perp : ∀ w : Fin t → ℚ, ∑ i, Y i * ((R i).1 ⬝ᵥ w) = 0
  sep : ∑ i, Y i * (R i).2 < 0

def test (R : Rows r t) (Y : Fin r → ℚ) (c : ℚ) (w : Fin t → ℚ) :=
  ∑ i, Y i * ((R i).1 ⬝ᵥ w - c * (R i).2)

theorem Certificate.testForFixedSubgroup_aux_zero (h : Certificate R Y) (w : Fin t → ℚ) :
    test R Y 0 w = 0 := by simpa [test] using h.perp w

theorem Certificate.testForFixedSubgroup_aux_one (h : Certificate R Y) : 0 < test R Y 1 0 := by
  simpa [test,Finset.sum_neg_distrib] using neg_pos.mpr h.sep

abbrev Proof (n e q : ℕ) := Fin (count n e q) → ℚ

def beta (Y : Proof n e q) := Y ((0:Fin 1).castAdd _)

def slack (Y : Proof n e q) (v : Fin n) :=
  Y ((v.castAdd _).natAdd 1)

def backFlow (Y : Proof n e q) (u : Fin n) (i : Fin q) :=
  Y (((((pack u i).castAdd _).natAdd n).natAdd n).natAdd 1)

def forwardFlow (Y : Proof n e q) (u : Fin n) (a : Fin e) (i : Fin q) :=
  Y (((((pack u (pack a i)).natAdd (n*q)).natAdd n).natAdd n).natAdd 1)

end GroupOptimization.testForFixedSubgroup_aux_QuotientTest

/-!
# Reading the two flow blocks of a separating certificate

Normalize the potential of every lifted root to zero. The root rows
then contribute nothing. The outside constraints act exactly as unit
reward arcs returning to those roots.
-/

namespace GroupOptimization.testForFixedSubgroup_aux_QuotientTest

open RationalWalks GainGraphs Graphic.Grid Matrix testForFixedSubgroup_aux_Rows Finset
open scoped Classical

variable {n e q : ℕ} {G : Type*} [AddCommGroup G]
  (g : Fin q ≃ G) (D : GainMultidigraph (Fin n) (Fin e) G)
  (d : Fin e → ℚ) (b : ℕ) (L : AddSubgroup G)
  (Y : Proof n e q)

noncomputable def raw (u : Fin n) : Arc e q → ℚ :=
  join (fun i ↦ if g i ∈ L then 0 else backFlow Y u i) (forwardFlow Y u)

def gauge (Z : Fin n → Node n q → ℚ) (u v : Fin n) (a : G) :=
  Z u (atNode g v a) - Z u (atNode g u 0)

def contribution (t : Fin n → ℚ) (Z : Fin n → Node n q → ℚ) (c : ℚ)
    (u : Fin n) (a : Arc e q) :=
  Z u ((lift g D u).head a) - Z u ((lift g D u).tail a) -
  charge D t a + c * reward d a

theorem testForFixedSubgroup_aux_raw_pos {R : Rows (count n e q) (dim n q)}
    (h : Certificate R Y) (u : Fin n) (a : Arc e q) : 0 ≤ raw g L Y u a := by
  revert a
  rw [forall_join]
  simp only [raw,join_left,join_right,flat_pack]
  constructor
  · intro i
    split
    · exact le_rfl
    exact h.pos _
  exact fun _ _ ↦ h.pos _

theorem testForFixedSubgroup_aux_raw_active : Active g L (raw g L Y) := by
  intro u i hi h
  simp [raw,h] at hi

variable (t : Fin n → ℚ) (Z : Fin n → Node n q → ℚ) (c : ℚ)

theorem testForFixedSubgroup_aux_outside_term (u : Fin n) (i : Fin q) :
    let w := write g t (gauge g Z)
    let r := outside g L u i
    backFlow Y u i * (r.1 ⬝ᵥ w - c * r.2) =
      raw g L Y u (i.castAdd _) * contribution g D d t Z c u (i.castAdd _) := by
  have he : ∀ a, write g t (gauge g Z) (zIdx g u u a) = gauge g Z u u a :=
    fun a ↦ congrFun (congrFun (congrFun (testForFixedSubgroup_aux_read_write g t (gauge g Z)) u) u) a
  by_cases h : g i ∈ L
  · simp [outside,h,raw]
  simp only [outside,ite_eq_right h,neg_dotProduct,testForFixedSubgroup_aux_unit_dot,he,
    raw,contribution,lift,charge,reward,join_left,gauge,atNode,Equiv.symm_apply_apply]
  ring

theorem testForFixedSubgroup_aux_relax_term (u : Fin n) (a : Fin e) (i : Fin q) :
    let w := write g t (gauge g Z)
    let r := relax g D d u a i
    forwardFlow Y u a i * (r.1 ⬝ᵥ w - c * r.2) =
      raw g L Y u ((pack a i).natAdd q) *
        contribution g D d t Z c u ((pack a i).natAdd q) := by
  have he : ∀ v h, write g t (gauge g Z) (zIdx g u v h) = gauge g Z u v h :=
    fun v h ↦ congrFun (congrFun (congrFun (testForFixedSubgroup_aux_read_write g t (gauge g Z)) u) v) h
  have hy : write g t (gauge g Z) (yIdx q (D.head a)) = t (D.head a) :=
    congrFun (testForFixedSubgroup_aux_write_front g t (gauge g Z)) _
  simp only [relax,sub_dotProduct,testForFixedSubgroup_aux_unit_dot,he,hy,raw,contribution,lift,
    charge,reward,join_right,flat_pack,gauge,atNode,Equiv.symm_apply_apply]
  ring

theorem testForFixedSubgroup_aux_expansion :
    test (rows g D d b L) Y c (write g t (gauge g Z)) =
      beta Y * ((∑ v, t v) - c*b) +
      (∑ v, slack Y v * -t v) +
      ∑ u, ∑ a, raw g L Y u a * contribution g D d t Z c u a := by
  have hy : ∀ v, write g t (gauge g Z) (yIdx q v) = t v :=
    fun _ ↦ congrFun (testForFixedSubgroup_aux_write_front g t (gauge g Z)) _
  have he : ∀ u, write g t (gauge g Z) (zIdx g u u 0) = 0 := by
    intro u
    exact (congrFun (congrFun (congrFun (testForFixedSubgroup_aux_read_write g t (gauge g Z)) u) u) 0).trans
      (sub_self _)
  simp only [test,rows,Fin.sum_univ_add,sum_pack,Fin.append_left,Fin.append_right,
    flat_pack,Fin.sum_univ_one,testForFixedSubgroup_aux_total_dot,
    testForFixedSubgroup_aux_write_front,neg_dotProduct,testForFixedSubgroup_aux_unit_dot,hy,
    he,mul_zero,sub_zero,sum_const_zero,zero_add]
  simp only [beta,slack,add_assoc]
  congr 1
  congr 1
  rw [← sum_add_distrib]
  refine sum_congr rfl fun u _ ↦ ?_
  congr 1
  · exact sum_congr rfl fun i _ ↦ testForFixedSubgroup_aux_outside_term g D d L Y t Z c u i
  exact sum_congr rfl fun a _ ↦ sum_congr rfl fun i _ ↦ testForFixedSubgroup_aux_relax_term g D d L Y t Z c u a i

end GroupOptimization.testForFixedSubgroup_aux_QuotientTest

/-!
# The flow, capacity and reward identities
-/

namespace GroupOptimization.testForFixedSubgroup_aux_QuotientTest.Certificate

open RationalWalks GainGraphs Graphic.Grid Matrix testForFixedSubgroup_aux_Rows Finset
open scoped Classical

variable {n e q : ℕ} {G : Type*} [AddCommGroup G]
  {g : Fin q ≃ G} {D : GainMultidigraph (Fin n) (Fin e) G}
  {d : Fin e → ℚ} {b : ℕ} {L : AddSubgroup G}
  {Y : Proof n e q} (h : Certificate (rows g D d b L) Y)

include h

theorem testForFixedSubgroup_aux_profitable : beta Y * (b:ℚ) < score d (raw g L Y) := by
  have he : write (n := n) g 0 (gauge g 0) = 0 := by
    ext i
    induction i using Fin.addCases <;> simp [write,join,gauge,flat]
  have eq := testForFixedSubgroup_aux_expansion g D d b L Y 0 0 1
  rw [he] at eq
  have hb := h.testForFixedSubgroup_aux_one
  rw [eq] at hb
  simp [contribution,testForFixedSubgroup_aux_charge_zero] at hb
  unfold score
  linarith

theorem testForFixedSubgroup_aux_capacity (v : Fin n) : usage D (raw g L Y) v ≤ beta Y := by
  let t : Fin n → ℚ := fun j ↦ if v = j then 1 else 0
  have eq := (testForFixedSubgroup_aux_expansion g D d b L Y t 0 0).symm.trans (h.testForFixedSubgroup_aux_zero _)
  have hl : 0 ≤ slack Y v := h.pos _
  unfold usage load
  simp only [contribution,Pi.zero_apply,sub_self,zero_mul,add_zero,zero_sub,mul_neg,
    sum_neg_distrib,sub_zero] at eq
  have ht : ∑ j, t j = 1 := by simp [t]
  have hs : ∑ j, slack Y j * t j = slack Y v := by simp [t]
  rw [ht,hs,mul_one] at eq
  change ∑ u, ∑ a, raw g L Y u a * charge D t a ≤ beta Y
  linarith

theorem testForFixedSubgroup_aux_circulation (u : Fin n) : Circulation (lift g D u) (raw g L Y u) := by
  refine ⟨testForFixedSubgroup_aux_raw_pos _ _ _ h _,?_⟩
  intro z
  let Z := fun v ↦ if v = u then z else 0
  have eq := (testForFixedSubgroup_aux_expansion g D d b L Y 0 Z 0).symm.trans (h.testForFixedSubgroup_aux_zero _)
  simp only [contribution,Pi.zero_apply,testForFixedSubgroup_aux_charge_zero,sub_zero,zero_mul,mul_zero,
    neg_zero,sum_const_zero,add_zero,zero_add] at eq
  rw [sum_eq_single u] at eq
  · simpa [Z] using eq
  · intro v _ hv
    simp [Z,hv]
  · simp

end GroupOptimization.testForFixedSubgroup_aux_QuotientTest.Certificate

/-!
# Every lifted arc respects the corresponding vertex budget

For a return arc, test conservation with the indicator of copies of
the root outside the subgroup. Incoming ordinary flow covers the sum
of all positive return flows. This also proves the budget multiplier
of a separating certificate cannot vanish.
-/

namespace GroupOptimization.testForFixedSubgroup_aux_QuotientTest

open GainGraphs RationalWalks Graphic.Grid Finset testForFixedSubgroup_aux_Rows
open scoped Classical

variable {n e q : ℕ} {G : Type*} [AddCommGroup G]
  {g : Fin q ≃ G} {D : GainMultidigraph (Fin n) (Fin e) G}
  {L : AddSubgroup G} {x : Fin n → Arc e q → ℚ}

omit [AddCommGroup G] in
theorem testForFixedSubgroup_aux_load_le (hx : ∀ u i, 0 ≤ x u i) (u v : Fin n) :
    ∑ a, x u a * load D v a ≤ usage D x v :=
  single_le_sum (f := fun w ↦ ∑ a, x w a * load D v a)
    (fun _ _ ↦ sum_nonneg fun _ _ ↦ mul_nonneg (hx _ _) (testForFixedSubgroup_aux_load_nonneg _ _ _)) (mem_univ u)

noncomputable def marker (g : Fin q ≃ G) (L : AddSubgroup G) (u : Fin n) :
    Node n q → ℚ :=
  flat fun v i ↦ if u = v ∧ g i ∉ L then 1 else 0

theorem testForFixedSubgroup_aux_mark_bound (g : Fin q ≃ G) (D : GainMultidigraph (Fin n) (Fin e) G)
    (L : AddSubgroup G) (u : Fin n) (a : Arc e q) :
    marker g L u ((lift g D u).head a) - marker g L u ((lift g D u).tail a) ≤ load D u a := by
  revert a
  rw [forall_join]
  constructor
  · intro i
    simp [marker,lift,atNode,load,charge]
    split <;> norm_num
  intro i j
  simp only [marker,lift,atNode,load,charge,join_right,flat_pack]
  split_ifs <;> norm_num
  tauto

theorem testForFixedSubgroup_aux_return_le (hc : ∀ u, Circulation (lift g D u) (x u))
    (ha : Active g L x) (u : Fin n) (i : Fin q) :
    x u (i.castAdd _) ≤ usage D x u := by
  refine le_trans ?_ (testForFixedSubgroup_aux_load_le (D := D) (fun v ↦ (hc v).pos) u u)
  by_cases hi : 0 < x u (i.castAdd _)
  · let w := marker g L u
    let δ := fun a ↦ w ((lift g D u).head a) - w ((lift g D u).tail a)
    have ht (a : Arc e q) : x u a * δ a ≤ x u a * load D u a :=
      mul_le_mul_of_nonneg_left (testForFixedSubgroup_aux_mark_bound g D L u a) ((hc u).pos a)
    have he : ∑ a, x u a * δ a = 0 := (hc u).balance w
    have hs := single_le_sum (f := fun a ↦ x u a * load D u a - x u a * δ a)
      (fun a _ ↦ sub_nonneg.mpr (ht a)) (mem_univ (i.castAdd (e*q)))
    rw [sum_sub_distrib,he,sub_zero] at hs
    have hn := ha _ _ hi
    simpa [δ,w,lift,marker,atNode,hn,load,charge] using hs
  exact (not_lt.mp hi).trans (sum_nonneg fun a _ ↦
    mul_nonneg ((hc u).pos a) (testForFixedSubgroup_aux_load_nonneg D u a))

theorem testForFixedSubgroup_aux_flow_le (hc : ∀ u, Circulation (lift g D u) (x u))
    (ha : Active g L x) {b : ℚ} (hb : ∀ v, usage D x v ≤ b)
    (u : Fin n) (a : Arc e q) : x u a ≤ b := by
  revert a
  rw [forall_join]
  refine ⟨fun i ↦ (testForFixedSubgroup_aux_return_le hc ha u i).trans (hb u),?_⟩
  intro i j
  refine le_trans ?_ ((testForFixedSubgroup_aux_load_le (fun v ↦ (hc v).pos) u _).trans (hb (D.head i)))
  have h := single_le_sum (f := fun a ↦ x u a * load D (D.head i) a)
    (fun a _ ↦ mul_nonneg ((hc u).pos a) (testForFixedSubgroup_aux_load_nonneg D _ a))
    (mem_univ ((pack i j).natAdd q))
  have he : load D (D.head i) ((pack i j).natAdd q) = 1 := by simp [load,charge]
  rwa [he,mul_one] at h

theorem Mass.testForFixedSubgroup_aux_bound {d : Fin e → ℚ} {b : ℕ} (h : Mass g D d L b x) (u i) :
    x u i ≤ 1 := testForFixedSubgroup_aux_flow_le h.circ h.active h.capacity u i

theorem Certificate.testForFixedSubgroup_aux_positive {d : Fin e → ℚ} {b : ℕ} {Y : Proof n e q}
    (h : Certificate (rows g D d b L) Y) : 0 < beta Y := by
  have hz : 0 ≤ beta Y := h.pos _
  by_contra hn
  have hb : beta Y = 0 := le_antisymm (not_lt.mp hn) hz
  have bound := testForFixedSubgroup_aux_flow_le h.testForFixedSubgroup_aux_circulation
    (testForFixedSubgroup_aux_raw_active _ _ _) h.testForFixedSubgroup_aux_capacity
  have zero : ∀ u a, raw g L Y u a = 0 :=
    fun u a ↦ le_antisymm ((bound u a).trans_eq hb) ((h.testForFixedSubgroup_aux_circulation u).pos a)
  have := h.testForFixedSubgroup_aux_profitable
  simp [score,hb,zero] at this

end GroupOptimization.testForFixedSubgroup_aux_QuotientTest

/-!
# Normalizing the certificate by its positive budget price
-/

namespace GroupOptimization.testForFixedSubgroup_aux_QuotientTest

open RationalWalks Graphic.Grid GainGraphs Finset testForFixedSubgroup_aux_Rows
open scoped Classical

variable {n e q : ℕ} {G : Type*} [AddCommGroup G]
  (g : Fin q ≃ G) (L : AddSubgroup G) (Y : Proof n e q)

noncomputable def normalized (u : Fin n) (a : Arc e q) :=
  raw g L Y u a / beta Y

variable {g L Y} {D : GainMultidigraph (Fin n) (Fin e) G}
  {d : Fin e → ℚ} {b : ℕ}

theorem Certificate.testForFixedSubgroup_aux_mass (h : Certificate (rows g D d b L) Y) :
    Mass g D d L b (normalized g L Y) := by
  have hp := h.testForFixedSubgroup_aux_positive
  have hc (u : Fin n) (f : Arc e q → ℚ) :
      ∑ a, normalized g L Y u a * f a =
        (∑ a,raw g L Y u a * f a) / beta Y := by
    simp only [normalized,div_mul_eq_mul_div,Finset.sum_div]
  constructor
  · intro u
    refine ⟨fun a ↦ div_nonneg ((h.testForFixedSubgroup_aux_circulation u).pos a) hp.le,fun z ↦ ?_⟩
    rw [hc,(h.testForFixedSubgroup_aux_circulation u).balance z,zero_div]
  · intro u i hi
    by_contra hm
    simp [normalized,raw,hm] at hi
  · intro v
    unfold usage
    simp only [hc,← sum_div]
    exact (div_le_iff₀ hp).mpr ((h.testForFixedSubgroup_aux_capacity v).trans_eq (one_mul _).symm)
  · unfold score
    simp only [hc,← sum_div]
    rw [lt_div_iff₀ hp,mul_comm]
    exact h.testForFixedSubgroup_aux_profitable

end GroupOptimization.testForFixedSubgroup_aux_QuotientTest

/-!
# Projecting a simple cycle in a rooted lift

Omit the return arcs. They do not change the physical vertex, so
the projection of even an unrotated cycle is a closed walk. Its gain
is the sum of the group coordinates of the omitted returns.
-/

namespace GroupOptimization.testForFixedSubgroup_aux_QuotientTest

open GainGraphs Graphic.Grid
open scoped Classical

variable {n e q : ℕ} {G : Type*} [AddCommGroup G]
  {g : Fin q ≃ G} {D : GainMultidigraph (Fin n) (Fin e) G} {u : Fin n}

def baseId : Arc e q → Option (Fin e) := join (fun _ ↦ none) fun a _ ↦ some a
def backId : Arc e q → Option (Fin q) := join some fun _ _ ↦ none

def project (l : List (Arc e q)) := l.filterMap baseId
def returns (l : List (Arc e q)) := l.filterMap backId

variable {l : List (Arc e q)} {v w : Node n q}

theorem testForFixedSubgroup_aux_projected (h : Follows (lift g D u) v l w) :
    Follows D (row v) (project l) (row w) := by
  induction l generalizing v with
  | nil => obtain rfl : v = w := h; rfl
  | cons a l ih =>
    obtain ⟨rfl,h⟩ := h
    have ht := ih h
    clear h
    induction a using Fin.addCases with
    | left i =>
      simpa [project,baseId,lift,atNode] using ht
    | right b =>
      simpa [project,baseId,lift,atNode,flat,Follows] using ht

theorem testForFixedSubgroup_aux_gain (h : Follows (lift g D u) v l w) :
    ((project l).map D.gain).sum - ((returns l).map g).sum =
      g (col w) - g (col v) := by
  induction l generalizing v with
  | nil => obtain rfl : v = w := h; simp [project,returns]
  | cons a l ih =>
    obtain ⟨rfl,h⟩ := h
    have ht := ih h
    clear h
    induction a using Fin.addCases with
    | left i =>
      simp [project,returns,baseId,backId,lift,atNode] at ht ⊢
      rw [← ht]
      abel
    | right b =>
      simp [project,returns,baseId,backId,lift,atNode,flat] at ht ⊢
      rw [add_sub_assoc,ht]
      abel

theorem testForFixedSubgroup_aux_earned (d : Fin e → ℚ) (l : List (Arc e q)) :
    (l.map (reward d)).sum =
      ((returns l).length : ℚ) - ((project l).map d).sum := by
  induction l with
  | nil => simp [project,returns]
  | cons a l ih =>
    induction a using Fin.addCases <;>
      simp [reward,project,returns,baseId,backId,flat] at ih ⊢ <;> rw [ih] <;> ring

omit [AddCommGroup G] in
theorem testForFixedSubgroup_aux_charged (D : GainMultidigraph (Fin n) (Fin e) G) (t : Fin n → ℚ)
    (l : List (Arc e q)) :
    (l.map (charge D t)).sum = (((project l).map D.head).map t).sum := by
  induction l with
  | nil => simp [project]
  | cons a l ih =>
    induction a using Fin.addCases <;>
      simp [charge,project,baseId,flat] at ih ⊢ <;> rw [ih]

theorem testForFixedSubgroup_aux_returned_heads (g : Fin q ≃ G) (D : GainMultidigraph (Fin n) (Fin e) G)
    (u : Fin n) (l : List (Arc e q)) :
    ((returns l).map fun _ ↦ atNode g u 0).Sublist (l.map (lift g D u).head) := by
  induction l with
  | nil => exact .slnil
  | cons a l ih =>
    induction a using Fin.addCases with
    | left i =>
      simp only [returns,List.filterMap_cons,backId,join_left,
        List.map_cons,lift] at ih ⊢
      exact .cons_cons _ ih
    | right b =>
      simp only [returns,List.filterMap_cons,backId,join_right,flat,List.map_cons,lift] at ih ⊢
      exact .cons _ ih

theorem testForFixedSubgroup_aux_one_return (C : SimpleCycle (lift g D u)) :
    (returns C.arcs).length ≤ 1 := by
  have h := (testForFixedSubgroup_aux_returned_heads g D u C.arcs).nodup
    ((Graphic.testForFixedSubgroup_aux_ends_perm C).nodup_iff.mp C.nodupVerts)
  cases he : returns C.arcs with
  | nil => simp
  | cons i l =>
    cases l with
    | nil => simp
    | cons j l =>
      simp [he] at h

theorem testForFixedSubgroup_aux_return_mem {i : Fin q} (h : i ∈ returns l) : i.castAdd (e*q) ∈ l := by
  obtain ⟨a,ha,he⟩ := List.mem_filterMap.mp h
  induction a using Fin.addCases with
  | left j =>
    simp [backId] at he
    exact he ▸ ha
  | right b => simp [backId,flat] at he

end GroupOptimization.testForFixedSubgroup_aux_QuotientTest

/-!
# A profitable lifted cycle supplies a cheap simple cycle

The reward is the number of returns minus the cost at the given
scale. All returns in one lift have the same head. A simple cycle
with positive reward therefore contains exactly one such arc.
-/

namespace GroupOptimization.testForFixedSubgroup_aux_QuotientTest

open GainGraphs RationalWalks Graphic.Grid Finset
open scoped Classical

variable {n e q : ℕ} {G : Type*} [AddCommGroup G]
  {g : Fin q ≃ G} {D : GainMultidigraph (Fin n) (Fin e) G}
  {u : Fin n} {d : Fin e → ℚ} {L : AddSubgroup G}
  {x : Fin n → Arc e q → ℚ}

theorem testForFixedSubgroup_aux_subcost {X : Type*} {l r : List X} {f : X → ℚ} (hf : ∀ i, 0 ≤ f i)
    (h : l.Sublist r) : (l.map f).sum ≤ (r.map f).sum := by
  induction h with
  | slnil => exact le_rfl
  | cons a _ ih =>
    simpa only [List.map_cons,List.sum_cons] using ih.trans (le_add_of_nonneg_left (hf a))
  | cons_cons a _ ih =>
    simpa only [List.map_cons,List.sum_cons] using add_le_add_right ih (f a)

theorem testForFixedSubgroup_aux_positive_return (hd : ∀ a, 0 ≤ d a) (C : SimpleCycle (lift g D u))
    (hp : 0 < (C.arcs.map (reward d)).sum) :
    ∃ i, returns C.arcs = [i] := by
  have h := testForFixedSubgroup_aux_one_return C
  have hn := Toll.sum_nonneg hd (project C.arcs)
  rw [testForFixedSubgroup_aux_earned] at hp
  cases he : returns C.arcs with
  | nil =>
    simp [he] at hp
    linarith
  | cons i l =>
    cases l with
    | nil => exact ⟨i,rfl⟩
    | cons j l => simp [he] at h

theorem testForFixedSubgroup_aux_fruitful (hd : ∀ a, 0 ≤ d a) (ha : Active g L x)
    (C : SimpleCycle (lift g D u)) (hs : ∀ i ∈ C.arcs, 0 < x u i)
    (hp : 0 < (C.arcs.map (reward d)).sum) :
    Outside D L (project C.arcs) ∧ ((project C.arcs).map d).sum < 1 ∧
      (C.arcs.map (reward d)).sum ≤ 1 := by
  obtain ⟨i,hi⟩ := testForFixedSubgroup_aux_positive_return hd C hp
  have hc := testForFixedSubgroup_aux_projected C.follows
  have hg := testForFixedSubgroup_aux_gain C.follows
  rw [C.closed] at hc hg
  simp only [hi,List.map_singleton,List.sum_singleton,sub_self,sub_eq_zero] at hg
  have hi' := ha u i (hs _ (testForFixedSubgroup_aux_return_mem (i := i) (by simp [hi])))
  have hm := Toll.sum_nonneg hd (project C.arcs)
  rw [testForFixedSubgroup_aux_earned,hi] at hp ⊢
  simp only [List.length_singleton,Nat.cast_one] at hp ⊢
  exact ⟨⟨⟨_,hc⟩,hg.symm ▸ hi'⟩,sub_pos.mp hp,sub_le_self _ hm⟩

omit [AddCommGroup G] in
theorem testForFixedSubgroup_aux_load_selected (C : SimpleCycle D) {l : List (Arc e q)} (hc : C.arcs.Sublist (project l))
    (v : Fin n) :
    (if v ∈ C.verts then 1 else 0 : ℚ) ≤ (l.map (load D v)).sum := by
  let t := fun j ↦ if v = j then (1:ℚ) else 0
  change _ ≤ (l.map (charge D t)).sum
  rw [testForFixedSubgroup_aux_charged]
  have ht (j) : 0 ≤ t j := by unfold t; split <;> norm_num
  have h := testForFixedSubgroup_aux_subcost ht (hc.map D.head)
  rw [testForFixedSubgroup_aux_Rows.testForFixedSubgroup_aux_toll_sum] at h
  simpa [t] using h

end GroupOptimization.testForFixedSubgroup_aux_QuotientTest

/-!
# Selecting profitable pieces

A selected row contains a projected simple cycle, found by erasing
zero-gain subwalks after taking the quotient. Each output row is
charged to its own input piece. Hence this selection cannot increase
the load at any vertex.
-/

namespace GroupOptimization.testForFixedSubgroup_aux_QuotientTest

open RationalWalks GainGraphs Graphic.Grid Finset
open scoped Classical

variable {n e q : ℕ} {G : Type*} [AddCommGroup G]
  (g : Fin q ≃ G) (D : GainMultidigraph (Fin n) (Fin e) G)
  (d : Fin e → ℚ) (L : AddSubgroup G)
  (x : Fin n → Arc e q → ℚ)

abbrev rows (n e q : ℕ) := n * (q + e*q)

noncomputable def pieces : Fin (rows n e q) → Piece (q + e*q) :=
  flat fun u ↦ decompose (lift g D u) (x u)

def Profitable (p : Piece (q + e*q)) :=
  0 < p.weight ∧ 0 < (p.ids.map (reward d)).sum

noncomputable def selected :=
  univ.filter fun i ↦ Profitable d (pieces g D x i)

noncomputable def chosen (i : Fin (selected g D d x).card) :=
  pieces g D x (Graphic.nth (selected g D d x) i)

noncomputable def item (i : Fin (selected g D d x).card) : Piece e :=
  let p := chosen g D d x i
  ⟨RationalWalks.extract D L (project p.ids),p.weight⟩

variable {g D d L x} {b : ℕ}

theorem testForFixedSubgroup_aux_chosen_ok (i : Fin (selected g D d x).card) :
    Profitable d (chosen g D d x i) :=
  (mem_filter.mp (Graphic.nth_mem (selected g D d x) i)).2

namespace Mass

variable (h : Mass g D d L b x)

include h

theorem testForFixedSubgroup_aux_correct (i : Fin (rows n e q)) :
    (pieces g D x i).Correct (lift g D (row i)) :=
  (h.circ _).decompose.correct _

theorem testForFixedSubgroup_aux_sum_cost (c : Arc e q → ℚ) :
    ∑ i, (pieces g D x i).weight * ((pieces g D x i).ids.map c).sum =
      ∑ u, ∑ a, x u a * c a := by
  rw [sum_pack]
  refine sum_congr rfl fun u _ ↦ ?_
  simp only [pieces,flat_pack]
  exact (h.circ u).decompose.weighted c

theorem testForFixedSubgroup_aux_used {i : Fin (rows n e q)} (hi : 0 < (pieces g D x i).weight)
    {a} (ha : a ∈ (pieces g D x i).ids) : 0 < x (row i) a := by
  rw [← (h.circ (row i)).decompose.flow]
  refine lt_of_lt_of_le ?_ (single_le_sum
    (f := fun j ↦ (decompose (lift g D (row i)) (x (row i)) j).flow a) ?_ (mem_univ (col i)))
  · change 0 < (pieces g D x i).flow a
    rwa [Piece.flow,ite_eq_left ha]
  intro j _
  rw [Piece.flow]
  split
  · exact ((h.circ _).decompose.correct _).pos
  exact le_rfl

theorem testForFixedSubgroup_aux_selected_ok (hd : ∀ i, 0 ≤ d i) (i : Fin (selected g D d x).card) :
    Outside D L (project (chosen g D d x i).ids) ∧
      ((project (chosen g D d x i).ids).map d).sum < 1 ∧
      ((chosen g D d x i).ids.map (reward d)).sum ≤ 1 := by
  let j := Graphic.nth (selected g D d x) i
  have ht := testForFixedSubgroup_aux_chosen_ok i
  rcases h.testForFixedSubgroup_aux_correct j with ⟨_,hz⟩|⟨C,hc,_⟩
  · exact (ht.1.ne' hz).elim
  refine (show C.arcs = (chosen g D d x i).ids from hc) ▸ ?_
  exact testForFixedSubgroup_aux_fruitful hd h.active C (fun _ ha ↦ h.testForFixedSubgroup_aux_used (i := j) ht.1 (hc ▸ ha))
    (by rw [hc]; exact ht.2)

theorem testForFixedSubgroup_aux_witness (hd : ∀ i, 0 ≤ d i) (i : Fin (selected g D d x).card) :
    ∃ C : SimpleCycle D, C.arcs = (item g D d L x i).ids ∧
      C.gain ∉ L ∧ (C.arcs.map d).sum < 1 ∧
      ∀ v, (if v ∈ C.verts then 1 else 0 : ℚ) ≤ ((chosen g D d x i).ids.map (load D v)).sum := by
  have hf := h.testForFixedSubgroup_aux_selected_ok hd i
  obtain ⟨C,hc,hg,hl⟩ := extract_correct hf.1
  exact ⟨C,hc,hg,(testForFixedSubgroup_aux_subcost hd hl).trans_lt hf.2.1,testForFixedSubgroup_aux_load_selected C hl⟩

end Mass
end GroupOptimization.testForFixedSubgroup_aux_QuotientTest

/-!
# Retained mass and vertex capacities

Discarded pieces made nonpositive contributions to the original
fractional objective. Every retained piece contributes at most
its mass to that objective.
-/

namespace GroupOptimization.testForFixedSubgroup_aux_QuotientTest

open RationalWalks GainGraphs Graphic.Grid Finset
open scoped Classical

variable {n e q : ℕ} {G : Type*} [AddCommGroup G]
  {g : Fin q ≃ G} {D : GainMultidigraph (Fin n) (Fin e) G}
  {d : Fin e → ℚ} {L : AddSubgroup G}
  {b : ℕ} {x : Fin n → Arc e q → ℚ}

theorem testForFixedSubgroup_aux_sum_nth (S : Finset (Fin n)) (f : Fin n → ℚ) :
    ∑ i, f (Graphic.nth S i) = ∑ j ∈ S, f j := by
  refine sum_bij (fun i _ ↦ Graphic.nth S i) (fun i _ ↦ Graphic.nth_mem S i)
    (fun _ _ _ _ h ↦ (Graphic.nth S).injective h) ?_ (fun _ _ ↦ rfl)
  intro j hj
  obtain ⟨i,hi⟩ := Graphic.exists_nth hj
  exact ⟨i,mem_univ i,hi⟩

theorem testForFixedSubgroup_aux_chosen_sum (g : Fin q ≃ G) (D : GainMultidigraph (Fin n) (Fin e) G)
    (d : Fin e → ℚ) (x : Fin n → Arc e q → ℚ)
    (f : Piece (q+e*q) → ℚ) :
    ∑ i, f (chosen g D d x i) = ∑ j ∈ selected g D d x, f (pieces g D x j) :=
  testForFixedSubgroup_aux_sum_nth _ (fun i ↦ f (pieces g D x i))

namespace Mass

variable (h : Mass g D d L b x)

include h

theorem testForFixedSubgroup_aux_retained (hd : ∀ a, 0 ≤ d a) :
    (b:ℚ) < ∑ i, (chosen g D d x i).weight := by
  let c := fun p : Piece (q+e*q) ↦ p.weight * (p.ids.map (reward d)).sum
  have hb : (b:ℚ) < ∑ i, c (pieces g D x i) := h.large.trans_eq (h.testForFixedSubgroup_aux_sum_cost _).symm
  have h₁ : (∑ i, c (pieces g D x i)) ≤ ∑ i ∈ selected g D d x, c (pieces g D x i) := by
    refine sum_le_sum_of_subset_of_nonpos (subset_univ _) ?_
    intro i hi hni
    by_cases hp : 0 < (pieces g D x i).weight
    · exact mul_nonpos_of_nonneg_of_nonpos hp.le
        (not_lt.mp fun t ↦ hni (mem_filter.mpr ⟨hi,hp,t⟩))
    have he := le_antisymm (not_lt.mp hp) (h.testForFixedSubgroup_aux_correct i).pos
    simp [c,he]
  rw [← testForFixedSubgroup_aux_chosen_sum] at h₁
  exact (hb.trans_le h₁).trans_le (sum_le_sum fun i _ ↦
    mul_le_of_le_one_right (testForFixedSubgroup_aux_chosen_ok i).1.le (h.testForFixedSubgroup_aux_selected_ok hd i).2.2)

theorem testForFixedSubgroup_aux_preserved (v : Fin n) :
    ∑ i, (chosen g D d x i).weight * ((chosen g D d x i).ids.map (load D v)).sum ≤ 1 := by
  let c := fun p : Piece (q+e*q) ↦ p.weight * (p.ids.map (load D v)).sum
  rw [testForFixedSubgroup_aux_chosen_sum g D d x c]
  refine le_trans ?_ ((h.testForFixedSubgroup_aux_sum_cost (load D v)).trans_le (h.capacity v))
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ ↦
    mul_nonneg (h.testForFixedSubgroup_aux_correct i).pos
      (Toll.sum_nonneg
        (testForFixedSubgroup_aux_load_nonneg _ _) _)

end Mass
end GroupOptimization.testForFixedSubgroup_aux_QuotientTest

/-!
# Indexed lists for the rounding lemma

Keep labels in the original group. Membership in L tests whether
the quotient gain vanishes. Costs are expressed in units of the
common scale. Every array row is an actual positive-mass cycle.
-/

namespace GroupOptimization.testForFixedSubgroup_aux_QuotientTest

open GainGraphs RationalWalks Finset

variable {n e q : ℕ} {G : Type*} [AddCommGroup G]

structure Family (D : GainMultidigraph (Fin n) (Fin e) G) where
  size : ℕ
  cycle : Fin size → SimpleCycle D
  mass : Fin size → ℚ

variable {D : GainMultidigraph (Fin n) (Fin e) G}

namespace Family

variable (F : Family D)

def volume := ∑ i, F.mass i

noncomputable def through (v : Fin n) := ∑ i, if v ∈ (F.cycle i).verts then F.mass i else 0

structure Heavy (d : Fin e → ℚ) (L : AddSubgroup G) (b : ℕ) : Prop where
  pos : ∀ i, 0 < F.mass i
  outside : ∀ i, (F.cycle i).gain ∉ L
  cheap : ∀ i, ((F.cycle i).arcs.map d).sum < 1
  capacity : ∀ v, F.through v ≤ 1
  large : (b:ℚ) ≤ F.volume

end Family

variable {g : Fin q ≃ G} {d : Fin e → ℚ} {L : AddSubgroup G} {b : ℕ}
  {x : Fin n → Arc e q → ℚ}

theorem Mass.testForFixedSubgroup_aux_family (h : Mass g D d L b x) (hd : ∀ i, 0 ≤ d i) :
    ∃ C : Fin (selected g D d x).card → SimpleCycle D,
      (∀ i, (C i).arcs = (item g D d L x i).ids) ∧
      (Family.mk (selected g D d x).card C (fun i ↦ (item g D d L x i).weight)).Heavy d L b := by
  choose C hc hg he hv using h.testForFixedSubgroup_aux_witness hd
  refine ⟨C,hc,fun i ↦ (testForFixedSubgroup_aux_chosen_ok i).1,hg,he,?_,(h.testForFixedSubgroup_aux_retained hd).le⟩
  intro v
  refine le_trans (sum_le_sum ?_) (h.testForFixedSubgroup_aux_preserved v)
  intro i _
  have hm := mul_le_mul_of_nonneg_left (hv i v) (testForFixedSubgroup_aux_chosen_ok i).1.le
  simpa only [item,mul_ite,mul_one,mul_zero] using hm

end GroupOptimization.testForFixedSubgroup_aux_QuotientTest

/-!
# Charging the lifted arc arrays
-/

namespace GroupOptimization.GroupSFM.Machine.Run

open testForFixedSubgroup_aux_QuotientTest GainGraphs Graphic.Grid
open scoped Classical

variable {Ω : Type*} {E : Env Ω} {n e q : Ω → ℕ}
  {G : Ω → Type*} [∀ i, AddCommGroup (G i)]
  {g : ∀ i, Fin (q i) ≃ G i}
  {D : ∀ i, GainMultidigraph (Fin (n i)) (Fin (e i)) (G i)}
  {u : ∀ i, Fin (n i)}
  (ht : SP E (fun i ↦ .group (g i)))
  (hu : SP E (fun i ↦ .idx (u i).val))

include ht hu in
theorem testForFixedSubgroup_aux_liftSrc (hs : SP E (fun i ↦ .indices fun a ↦ ((D i).tail a).val)) :
    SP E (fun i ↦ .indices fun a ↦ ((testForFixedSubgroup_aux_QuotientTest.lift (g i) (D i) (u i)).tail a).val) := by
  have hq := ht.snd.len
  refine joinGrid (f := fun i (v : Node (n i) (q i)) ↦ .idx v.val)
    (x := fun i ↦ pack (u i))
    (q := fun i a j ↦ pack ((D i).tail a) j)
    (hq.vec fun _ l hj ↦ (hq.pull l).packIndex (hu.pull l) hj) hq ?_
  refine hs.len.vec fun F r ha ↦ ?_
  exact (hq.pull r).vec fun _ l hj ↦
    (hq.pull (l.trans r)).packIndex (((hs.pull r).get ha).pull l) hj

include ht hu in
theorem testForFixedSubgroup_aux_liftDst (hs : SP E (fun i ↦ .indices fun a ↦ ((D i).head a).val))
    (hg : SP E (fun i ↦ .labels (g i) (D i).gain)) :
    SP E (fun i ↦ .indices fun a ↦ ((testForFixedSubgroup_aux_QuotientTest.lift (g i) (D i) (u i)).head a).val) := by
  have hq := ht.snd.len
  refine joinGrid (f := fun i (v : Node (n i) (q i)) ↦ .idx v.val)
    (x := fun i (_ : Fin (q i)) ↦ atNode (g i) (u i) 0)
    (q := fun i a j ↦ atNode (g i) ((D i).head a) (g i j + (D i).gain a))
    (hq.vec fun _ l _ ↦ (hq.packIndex hu ht.fst).pull l) hq ?_
  refine hs.len.vec fun F r ha ↦ ?_
  refine (hq.pull r).vec fun _ l hj ↦ ?_
  have hb := (ht.pull (l.trans r)).plus (testForFixedSubgroup_aux_groupAt _ hj) (((hg.pull r).get ha).pull l)
  exact (hq.pull (l.trans r)).packIndex (((hs.pull r).get ha).pull l) hb

theorem testForFixedSubgroup_aux_liftReward {d : ∀ i, Fin (e i) → ℚ}
    (hq : SP E (fun i ↦ .idx (q i))) (hd : SP E (fun i ↦ .rats (d i))) :
    SP E (fun i ↦ .rats (reward (q := q i) (d i))) := by
  refine joinRationals (hq.vector fun F _ _ ↦ oneQ F) hq ?_
  exact hd.len.vec fun _ r ha ↦ (hq.pull r).vector fun _ l _ ↦
    (((hd.pull r).entry ha).negQ.pull l)

end GroupOptimization.GroupSFM.Machine.Run

/-!
# Charging access to the infeasibility certificate
-/

namespace GroupOptimization.GroupSFM.Machine.Run

open testForFixedSubgroup_aux_QuotientTest GainGraphs Graphic.Grid
open scoped Classical

variable {Ω : Type*} {E : Env Ω} {n e q : Ω → ℕ}
  {G : Ω → Type*} [∀ i, AddCommGroup (G i)]
  {g : ∀ i, Fin (q i) ≃ G i}
  {L : ∀ i, AddSubgroup (G i)} {u : ∀ i, Fin (n i)}
  {Y : ∀ i, Proof (n i) (e i) (q i)}
  (hn : SP E (fun i ↦ .idx (n i)))
  (he : SP E (fun i ↦ .idx (e i)))
  (hq : SP E (fun i ↦ .idx (q i)))
  (hh : SP E (fun i ↦ .mask (Toll.mask (g i) (L i))))
  (hY : SP E (fun i ↦ .rats (Y i)))
  (hu : SP E (fun i ↦ .idx (u i).val))

include hY in
theorem testForFixedSubgroup_aux_budgetPrice : SP E (fun i ↦ .rat (beta (Y i))) :=
  hY.entry (j := fun _ ↦ (0:Fin 1).castAdd _) (zero E)

include hn hq hh hY hu in
theorem testForFixedSubgroup_aux_liftBack :
    SP E (fun i ↦ .rats fun j ↦ if g i j ∈ L i then 0 else backFlow (Y i) (u i) j) := by
  refine hq.vector fun F r hj ↦ ?_
  have h := (hh.pull r).testForFixedSubgroup_aux_elementIn (testForFixedSubgroup_aux_groupAt _ hj)
  have hv := (hq.pull r).packIndex (hu.pull r) hj

  have hN := hn.pull r
  exact h.iteQ (zeroQ F) ((hY.pull r).entry ((one F).add (hN.add (hN.add hv))))

include hn he hq hY hu in
theorem testForFixedSubgroup_aux_liftForward :
    SP E (fun i ↦ .vec (e i) fun a ↦ .rats (forwardFlow (Y i) (u i) a)) := by
  refine he.vec fun F r ha ↦ (hq.pull r).vector fun J l hj ↦ ?_
  have hN := hn.pull (l.trans r)
  have hQ := hq.pull (l.trans r)
  have hA := (he.mul hq).pull (l.trans r)
  have hv := hA.packIndex (hu.pull (l.trans r)) (hQ.packIndex (ha.pull l) hj)
  exact (hY.pull (l.trans r)).entry ((one J).add (hN.add (hN.add ((hN.mul hQ).add hv))))

include hn he hq hh hY in
theorem testForFixedSubgroup_aux_normalizedArcs (hp : ∀ i, 0 < beta (Y i)) :
    SP E (fun i ↦ .vec (n i) fun v ↦ .rats (normalized (g i) (L i) (Y i) v)) := by
  refine hn.vec fun F r hv ↦ ?_
  have hb := testForFixedSubgroup_aux_liftBack (hn.pull r) (hq.pull r) (hh.pull r) (hY.pull r) hv
  have hf := testForFixedSubgroup_aux_liftForward (hn.pull r) (he.pull r) (hq.pull r) (hY.pull r) hv
  have hx := joinRationals hb (hq.pull r) hf
  exact hx.len.vector fun _ l ha ↦ ((hx.pull l).entry ha).divQ
    (hY.testForFixedSubgroup_aux_budgetPrice.pull (l.trans r)) (fun _ ↦ (hp _).ne')

end GroupOptimization.GroupSFM.Machine.Run

/-!
# Charging projection of lifted arc words
-/

namespace GroupOptimization.GroupSFM.Machine.Run

open testForFixedSubgroup_aux_QuotientTest Graphic.Grid

variable {Ω : Type*} {E : Env Ω} {e q : Ω → ℕ}

theorem testForFixedSubgroup_aux_projectArcs {l : ∀ i, List (Arc (e i) (q i))}
    (he : SP E (fun i ↦ .idx (e i))) (hq : SP E (fun i ↦ .idx (q i)))
    (hl : SP E (fun i ↦ .pathIds (l i))) :
    SP E (fun i ↦ .pathIds (project (l i))) := by
  refine hl.scan (g := fun _ t ↦ .pathIds (project t))
    (nil E fun i (a : Fin (e i)) ↦ .idx a.val) ⟨?_,?_⟩ ?_
  · have hn := hl.len.idx_time
    refine ((((hn.mul he.idx_time).add hn).add (.const 1)).pull Sigma.fst).mono fun i ↦ ?_
    have hm : (project ((l i.1).drop ((l i.1).length - i.2.val))).length ≤ (l i.1).length :=
      (List.length_filterMap_le _ _).trans (List.drop_sublist _ _).length_le
    refine (Value.list_words (w := e i.1) (fun a _ ↦ a.isLt)).trans ?_
    exact Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_right _ hm) hm) _
  · refine (Small.const 0).mono fun i ↦ ?_
    exact Value.list_width (fun _ _ ↦ le_rfl)
  intro F r a t ha ht
  refine (ha.lt (hq.pull r)).branchOn ?_ ?_
  · intro J s
    refine (ht.pull s).congr fun i ↦ ?_

    let j : Fin (q i.val.1) := ⟨_,i.property⟩
    have H : a i.val = j.castAdd _ := Fin.ext rfl
    rw [H]
    simp [project,baseId]
  intro J s
  let j := fun i : {i : Scan l // ¬(a i).val < q i.1} ↦
    (⟨(a i.val).val - q i.val.1,by
        have := i.property
        have := (a i.val).isLt
        omega⟩ : Fin (e i.val.1 * q i.val.1))
  have hq' := hq.pull (s.trans r)
  have hj := (he.pull (s.trans r)).gridRow (a := j) hq' ((ha.pull s).sub hq')
  have hx := singleton (e := fun i (x : Fin (e i.val.1)) ↦ .idx x.val)
    (a := fun i ↦ Graphic.Grid.row (j i)) hj
  refine (hx.append (ht.pull s)).congr fun i ↦ ?_
  have H : a i.val = (j i).natAdd (q i.val.1) :=
    Fin.ext (Nat.add_sub_of_le (le_of_not_gt i.property)).symm
  rw [H]
  simp [project,baseId,flat,Value.pathIds]

end GroupOptimization.GroupSFM.Machine.Run

/-!
# A charged list of profitable simple cycles

The program scans the full rectangular array of pieces, ranks
the profitable slots, and extracts one physical cycle per retained slot.
-/

namespace GroupOptimization.GroupSFM.Machine.Run

open testForFixedSubgroup_aux_QuotientTest GainGraphs Graphic.Grid
open scoped Classical

variable {Ω : Type*} {E : Env Ω} {n e q b : Ω → ℕ}
  {G : Ω → Type*} [∀ i, AddCommGroup (G i)]
  {g : ∀ i, Fin (q i) ≃ G i}
  {L : ∀ i, AddSubgroup (G i)}
  {D : ∀ i, GainMultidigraph (Fin (n i)) (Fin (e i)) (G i)}
  {x : ∀ i, Fin (n i) → Arc (e i) (q i) → ℚ}
  {d : ∀ i, Fin (e i) → ℚ}
  (ht : SP E (fun i ↦ .group (g i)))
  (hs : SP E (fun i ↦ .indices fun a ↦ ((D i).tail a).val))
  (hr : SP E (fun i ↦ .indices fun a ↦ ((D i).head a).val))
  (hg : SP E (fun i ↦ .labels (g i) (D i).gain))
  (hd : SP E (fun i ↦ .rats (d i)))
  (hh : SP E (fun i ↦ .mask (Toll.mask (g i) (L i))))
  (hx : SP E (fun i ↦ .vec (n i) fun v ↦ .rats (x i v)))
  (h : ∀ i, Mass (g i) (D i) (d i) (L i) (b i) (x i))

include ht hs hr hg hx h in
theorem testForFixedSubgroup_aux_liftPieces :
    SP E (fun i ↦ .vec (rows (n i) (e i) (q i))
      fun j ↦ .cyclePiece (pieces (g i) (D i) (x i) j)) := by
  have hq := ht.snd.len
  have ht' := hq.add (hs.len.mul hq)
  refine gridBlock (x := fun i u j ↦ .cyclePiece
    (RationalWalks.decompose (testForFixedSubgroup_aux_QuotientTest.lift (g i) (D i) u) (x i u) j)) ?_ ht'
  refine hx.len.vec fun F r hu ↦ ?_
  exact decomposeUnit (testForFixedSubgroup_aux_liftSrc (ht.pull r) hu (hs.pull r))
    (testForFixedSubgroup_aux_liftDst (ht.pull r) hu (hr.pull r) (hg.pull r)) ((hx.pull r).get hu)
    (fun i ↦ (h i.1).circ _) (fun i ↦ (h i.1).testForFixedSubgroup_aux_bound _)

include hd in
theorem testForFixedSubgroup_aux_selectedMask (hq : SP E (fun i ↦ .idx (q i)))
    (hp : SP E (fun i ↦ .vec (rows (n i) (e i) (q i))
      fun j ↦ .cyclePiece (pieces (g i) (D i) (x i) j))) :
    SP E (fun i ↦ .mask (selected (g i) (D i) (d i) (x i))) := by
  refine hp.len.mask fun F r hj ↦ ?_
  have ha := (hp.pull r).get hj
  have hv := ha.fst.pathSum ((testForFixedSubgroup_aux_liftReward hq hd).pull r)
  exact (((zeroQ F).ltQ ha.snd).conj ((zeroQ F).ltQ hv)).iff fun i ↦ by
    exact ⟨fun h ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩,
      fun h ↦ (Finset.mem_filter.mp h).2⟩

include ht hs hr hg hd hh hx h in
theorem testForFixedSubgroup_aux_listItems :
    SP E (fun i ↦ .vec (selected (g i) (D i) (d i) (x i)).card
      fun j ↦ .cyclePiece (item (g i) (D i) (d i) (L i) (x i) j)) := by
  have hq := ht.snd.len
  have hp := testForFixedSubgroup_aux_liftPieces ht hs hr hg hx h
  have hm := testForFixedSubgroup_aux_selectedMask hd hq hp
  refine hm.card.vec fun F r hj ↦ ?_
  have hv := (hp.pull r).get ((hm.pull r).nthMask hj)
  have ha := testForFixedSubgroup_aux_projectArcs (hs.len.pull r) (hq.pull r) hv.fst
  exact (testForFixedSubgroup_aux_pathExtract (ht.pull r) (hh.pull r) (hs.pull r) (hg.pull r) ha).both hv.snd

end GroupOptimization.GroupSFM.Machine.Run

namespace GroupOptimization.GroupConstrainedIP

open Polyhedra Matrix IP GroupSFM GroupSFM.Machine
open scoped Classical

open GainGraphs NetworkOpt

namespace roundingCycles_aux_Bounds

open Certificates

variable {Ω : Type*} {N n e k : Ω → ℕ} {E : Env Ω}

theorem roundingCycles_aux_graph {G : Ω → Type} [∀ u, AddCommGroup (G u)] {g : ∀ u, Fin (k u) ≃ G u}
    {P : ∀ u, PricedGraph (G u) (n u) (e u)}
    (hn : Time N n) (he : Time N e) (hk : Time N k) :
    Time N (fun u ↦ (Value.pricedGraph (g u) (P u)).words) := by
  refine WordCost.pair (hn.add (.const 1)) (WordCost.pair
      (WordCost.pair (WordCost.vec he ?_) (WordCost.vec he ?_))
    (WordCost.pair (WordCost.fractions he)
      (WordCost.pair (WordCost.vec hk (WordCost.vec (hk.pull Sigma.fst) ?_))
        (WordCost.vec he ?_))))
  · exact (hn.pull Sigma.fst).mono fun i ↦ ((P i.1).D.tail i.2).isLt
  · exact (hn.pull Sigma.fst).mono fun i ↦ ((P i.1).D.head i.2).isLt
  · exact ((hk.pull Sigma.fst).pull Sigma.fst).mono fun i ↦
      ((g i.1.1).symm (g i.1.1 i.1.2 + g i.1.1 i.2)).isLt
  · exact (hk.pull Sigma.fst).mono fun i ↦ ((g i.1).symm ((P i.1).D.gain i.2)).isLt

def degree (δ : ℕ × ℕ → ℕ) (p : ℕ × ℕ) := p.1 + p.2 + δ p + 1

theorem roundingCycles_aux_large (δ : ℕ × ℕ → ℕ) (p : ℕ × ℕ) (s : ℕ) :
    s + 2 ≤ (s+2)^degree δ p ∧ p.1 + p.2 ≤ (s+2)^degree δ p := by
  have h : 2 ≤ s + 2 := by omega
  refine ⟨Nat.le_self_pow (by unfold degree; omega) _,?_⟩
  exact (show p.1 + p.2 ≤ degree δ p by unfold degree; omega).trans
    (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left h _))

variable {src : Ω → Value} {param : Ω → ℕ × ℕ} {size : Ω → ℕ}
    {δ : ℕ × ℕ → ℕ}

def dim (size : Ω → ℕ) (param : Ω → ℕ × ℕ) (δ : ℕ × ℕ → ℕ) (u : Ω) :=
  (size u + 2)^degree δ (param u)

def env (hw : Time (dim size param δ) (fun u ↦ (src u).words)) : Env Ω :=
  ⟨fun _ ↦ silent, dim size param δ, src,
    fun u B ↦ (size u + (src u).width + 2)^degree δ (param u) ≤ B, hw,
    Small.budget fun u B h ↦ by
      have := (roundingCycles_aux_large δ (param u) (size u + (src u).width)).1
      omega⟩

theorem roundingCycles_aux_finish {hw : Time (dim size param δ) (fun u ↦ (src u).words)}
    (hd : Computable δ) {y : Ω → Value} (a : Act (env hw) y)
    {accept : Ω → Value → Prop} (ok : ∀ u, accept u (y u)) :
    ∃ (q : ICode) (t b : ℕ × ℕ → ℕ), Computable t ∧ Computable b ∧
      ∀ u, Runs q (t (param u)) (b (param u)) (size u) (src u) (accept u) := by
  obtain ⟨q,c,hc,ht,e,hb⟩ := a
  obtain ⟨d,h⟩ := ht.bound
  have ha := Primrec.nat_add.to_comp
  have hm := Primrec.nat_mul.to_comp
  have hg : Computable (fun p ↦ degree δ p + 2) :=
    ha.comp (ha.comp (ha.comp (ha.comp Computable.fst Computable.snd) hd) (.const 1)) (.const 2)
  refine ⟨q,_,_,hm.comp hg (.const d),hm.comp hg (.const e),fun u ↦
    ⟨c u, y u, hc u, (Seed.Integral.noCalls (hc u)).1,?_,?_,ok u⟩⟩
  · rw [one_mul,pow_mul,pow_add]
    apply (h u).trans
    apply Nat.pow_le_pow_left
    change dim size param δ u + 2 ≤ dim size param δ u * (size u + 2)^2
    have ht : 2 ≤ dim size param δ u :=
      le_trans (by omega : 2 ≤ size u + 2) (roundingCycles_aux_large δ _ _).1
    have := Nat.mul_le_mul_left (dim size param δ u)
      (Nat.pow_le_pow_left (by omega : 2 ≤ size u + 2) 2)
    omega
  · rw [one_mul,pow_mul,pow_add]
    let w := size u + (src u).width + 2
    let B := w ^ degree δ (param u)
    apply (hb u B le_rfl).trans
    apply Nat.pow_le_pow_left
    change dim size param δ u + B + 2 ≤ B * w^2
    have hw' : 2 ≤ w := by unfold w; omega
    have hl : dim size param δ u ≤ B := Nat.pow_le_pow_left (by unfold w; omega) _
    have hl' : w ≤ B := (roundingCycles_aux_large δ _ _).1
    have := Nat.mul_le_mul_left B (Nat.pow_le_pow_left hw' 2)
    omega

def Solved (E : Env Ω) (ok : Ω → Value → Prop) :=
  ∃ y : Ω → Value, Act E y ∧ ∀ u, ok u (y u)

theorem roundingCycles_aux_cases {C : Ω → Prop} [DecidablePred C] {ok : Ω → Value → Prop}
    (h : Act E (fun u ↦ .bit (decide (C u))))
    (yes : Solved (E.on C) (fun u ↦ ok u.val))
    (no : Solved (E.on fun u ↦ ¬ C u) (fun u ↦ ok u.val)) :
    Solved E ok := by
  obtain ⟨_,h⟩ := h
  obtain ⟨y,hy,fy⟩ := yes
  obtain ⟨z,hz,fz⟩ := no
  let v := fun u ↦ if t : C u then y ⟨u,t⟩ else z ⟨u,t⟩
  refine ⟨v,Seed.Integral.split (E := E) (C := C) (a := v) h ?_ ?_,fun u ↦ ?_⟩
  · change Act (E.on C) (fun u ↦ v u.val)
    rw [show (fun u : {u // C u} ↦ v u.val) = y from
      funext fun u ↦ dite_eq_left u.2]
    exact hy
  · change Act (E.on fun u ↦ ¬ C u) (fun u ↦ v u.val)
    rw [show (fun u : {u // ¬C u} ↦ v u.val) = z from
      funext fun u ↦ dite_eq_right u.2]
    exact hz
  · unfold v
    split
    · exact fy ⟨u,by assumption⟩
    · exact fz ⟨u,by assumption⟩

theorem roundingCycles_aux_after {x : Ω → Value} {ok : Ω → Value → Prop} (h : Act E x)
    (body : ∀ F : Env Ω, F.src = x → (∀ u, F.oracle u = silent) → Solved F ok) :
    Solved E ok := by
  obtain ⟨q,hq⟩ := h
  let F : Env Ω := ⟨fun _ ↦ silent, E.N, x, E.pre, hq.out.1, hq.out.2⟩
  obtain ⟨y,⟨r,hr⟩,hy⟩ := body F rfl (fun _ ↦ rfl)
  exact ⟨y,⟨_,hq.comp hr⟩,hy⟩

end roundingCycles_aux_Bounds

namespace roundingCycles_aux_Rounding

open Finset Certificates
open roundingCycles_aux_Bounds

structure Input where
  m : ℕ
  κ : ℕ
  n : ℕ
  e : ℕ
  k : ℕ
  G : Type
  add : AddCommGroup G
  g : Fin k ≃ G
  P : PricedGraph G n e
  a : Fractions 1
  U : CycleList P.D
  two : 2 ≤ m
  wall : Wall.PackingGainsAfterDeletion.{0,0,0} m κ
  small : k ≤ m
  cost : 0 ≤ P.price.val
  pos : 0 < a.val 0
  light : Light P ⊥ (a.val 0) (Ξ₂ m κ) U

attribute [instance] Input.add

theorem roundingCycles_aux_fresh {X I : Type*} [Fintype I] {P : I → Finset X}
    (h : Pairwise fun i j ↦ Disjoint (P i) (P j)) (S : Finset X)
    (hs : S.card < Fintype.card I) : ∃ i, Disjoint (P i) S := by
  by_contra! bad
  choose f hf hm using fun i ↦ not_disjoint_iff.mp (bad i)
  let g (i : I) : S := ⟨f i, hm i⟩
  have inj : Function.Injective g := by
    intro i j e
    have he : f i = f j := congrArg Subtype.val e
    by_contra hn
    exact disjoint_left.mp (h hn) (hf i) (he.symm ▸ hf j)
  exact hs.not_ge (by simpa using Fintype.card_le_of_injective g inj)

variable {e : ℕ} {d : Fin e → ℚ}

theorem roundingCycles_aux_union_le (hd : ∀ a, 0 ≤ d a) (A B : Finset (Fin e)) :
    ∑ a ∈ A ∪ B, d a ≤ (∑ a ∈ A, d a) + ∑ a ∈ B, d a := by
  rw [← sum_union_inter]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦ hd i)

theorem roundingCycles_aux_family_le {I : Type*} [Fintype I] (hd : ∀ a, 0 ≤ d a) (A : I → Finset (Fin e)) :
    ∑ a ∈ univ.biUnion A, d a ≤ ∑ i, ∑ a ∈ A i, d a := by
  generalize (univ : Finset I) = s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [biUnion_insert, sum_insert ha]
    exact (roundingCycles_aux_union_le hd _ _).trans (add_le_add le_rfl ih)

theorem roundingCycles_aux_list_le (hd : ∀ a, 0 ≤ d a) (l : List (Fin e)) :
    ∑ a ∈ l.toFinset, d a ≤ (l.map d).sum := by
  have h := ((List.dedup_sublist l).map d).sum_le_sum (by
    intro x hx
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
    exact hd a)
  rwa [← List.sum_toFinset _ (List.nodup_dedup _), List.toFinset_dedup] at h

namespace Input

variable (I : Input)
def size := I.n+I.e+I.U.count
def param := (I.m,I.κ)
def src := packingInput I.m I.κ (.pair (.pricedGraph I.g I.P)
    (.pair (.fractions I.a) (cyclesInput I.U)))
def ok (out : Value) := ∃ S : Finset (Fin I.e), out = .mask S ∧
    (∑ j ∈ S, I.P.price.val j) ≤ Ξ₁ I.m I.κ * I.a.val 0 ∧
    ∀ X : Finset (Fin I.n), X.card ≤ I.κ →
      ∃ C : SimpleCycle I.P.D, C.gain ≠ 0 ∧ Disjoint C.verts X ∧ ∀ i ∈ C.arcs, i ∈ S

def allowed (s : Finset (Fin I.U.count)) (i : Fin I.U.count) :=
  ∀ j ∈ s, Disjoint (I.U.C i).verts (I.U.C j).verts

def scan : ℕ → Finset (Fin I.U.count)
  | 0 => ∅
  | r+1 =>
    let s := scan r
    if h : r < I.U.count then
      if I.allowed s ⟨r,h⟩ then insert ⟨r,h⟩ s else s
    else s

def chosen := I.scan I.U.count

theorem roundingCycles_aux_scan_lt (r) (i) (h : i ∈ I.scan r) : i.val < r := by
  induction r with
  | zero => simp [scan] at h
  | succ r ih =>
    have : i ∈ I.scan r ∨ i.val = r := by
      rw [scan] at h
      split at h
      · split at h
        · rcases mem_insert.mp h with rfl | hm
          · exact .inr rfl
          exact .inl hm
        exact .inl h
      exact .inl h
    rcases this with hm | he
    · exact (ih hm).trans (Nat.lt_succ_self r)
    · omega

theorem roundingCycles_aux_earlier (i : Fin I.U.count) {r : ℕ} (hi : i.val < r) :
    i ∈ I.scan r ↔ I.allowed (I.scan i.val) i := by
  induction r with
  | zero => omega
  | succ r ih =>
    rw [scan]
    by_cases he : i.val = r
    · subst r
      simp only [dite_eq_left i.isLt,Fin.eta]
      have hn : i ∉ I.scan i.val := fun h ↦ (lt_irrefl _ (I.roundingCycles_aux_scan_lt _ _ h))
      split <;> simp_all
    have h := ih (by omega)
    split
    · split
      · rw [mem_insert,or_iff_right (fun h ↦ he (congrArg Fin.val h))]
        exact h
      · exact h
    exact h

theorem roundingCycles_aux_greedy (i) : i ∈ I.chosen ↔
    ∀ j ∈ I.chosen, j < i → Disjoint (I.U.C i).verts (I.U.C j).verts := by
  have mem (j) (h : j < i) : j ∈ I.chosen ↔ j ∈ I.scan i.val :=
    (I.roundingCycles_aux_earlier j j.isLt).trans (I.roundingCycles_aux_earlier j h).symm
  rw [chosen,I.roundingCycles_aux_earlier i i.isLt]
  exact ⟨fun h j hj lt ↦ h j ((mem j lt).mp hj),
    fun h j hj ↦ h j ((mem j (I.roundingCycles_aux_scan_lt _ _ hj)).mpr hj) (I.roundingCycles_aux_scan_lt _ _ hj)⟩

def overlaps (i : Fin I.U.count) (v : Fin I.n) :=
  v ∈ (I.U.C i).verts ∧ ∃ j ∈ I.chosen, v ∈ (I.U.C j).verts

theorem roundingCycles_aux_covered (i) : ∃ v, I.overlaps i v := by
  by_cases h : i ∈ I.chosen
  · obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil _ (I.U.C i).nonempty
    have hv : I.P.D.tail a ∈ (I.U.C i).verts := by
      simp only [SimpleCycle.verts,List.mem_toFinset]; exact List.mem_map_of_mem ha
    exact ⟨_,hv,i,h,hv⟩
  rw [I.roundingCycles_aux_greedy] at h
  push Not at h
  obtain ⟨j,hj,_,hd⟩ := h
  obtain ⟨v,hv,hu⟩ := not_disjoint_iff.mp hd
  exact ⟨v,hv,j,hj,hu⟩

def v (i) := pick (I.roundingCycles_aux_covered i)
theorem roundingCycles_aux_assignment : Assignment I.U I.chosen I.v :=
  ⟨I.roundingCycles_aux_greedy,fun i ↦ pick_spec (I.roundingCycles_aux_covered i)⟩

def w (x : Fin I.n) := ∑ i with I.v i = x, I.U.mass.val i

theorem roundingCycles_aux_nonneg (x) : 0 ≤ I.w x := sum_nonneg fun i _ ↦ (I.light.1 i).2.2.le

theorem roundingCycles_aux_capacity (x) : I.w x ≤ 1 := by
  apply le_trans _ (I.light.2.2 x)
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ ↦ (I.light.1 i).2.2.le)
  intro i hi
  rw [← (mem_filter.mp hi).2]
  exact mem_filter.mpr ⟨mem_univ _, (I.roundingCycles_aux_assignment.2 i).1⟩

abbrev J := batchSize I.m I.κ
abbrev T := batchMass I.m I.κ
abbrev limit := (I.κ+1)*I.J
def heavy (r : Fin I.U.count) :=
  r ∈ I.chosen ∧ ((I.limit * (I.T+1) : ℕ) : ℚ) < ∑ x ∈ (I.U.C r).verts, I.w x

theorem roundingCycles_aux_heavy_exists (h : I.chosen.card ≤ I.κ) : ∃ i, I.heavy i := by
  let W := fun r ↦ ∑ x ∈ (I.U.C r).verts, I.w x
  have lower : ∑ i, I.U.mass.val i ≤ ∑ r ∈ I.chosen, W r := by
    have eq (r) : W r = ∑ i, if I.v i ∈ (I.U.C r).verts then I.U.mass.val i else 0 := by
      simp only [W,w,sum_filter]
      rw [sum_comm]
      simp
    simp_rw [eq]
    rw [sum_comm]
    refine sum_le_sum fun i _ ↦ ?_
    obtain ⟨r,hr,hv⟩ := (I.roundingCycles_aux_assignment.2 i).2
    apply le_trans _ (single_le_sum (f := fun r ↦
      if I.v i ∈ (I.U.C r).verts then I.U.mass.val i else 0)
      (fun j _ ↦ by split; exact (I.light.1 i).2.2.le; exact le_rfl) hr)
    simp [hv]
  by_contra! no
  let b := I.limit * (I.T+1)
  have upper : ∑ r ∈ I.chosen, W r ≤ I.chosen.card * (b : ℚ) := by
    simpa using (sum_le_sum (s := I.chosen) (f := W) (g := fun _ ↦ (b : ℚ))
      (fun i hi ↦ not_lt.mp fun lt ↦ no i ⟨hi,lt⟩))
  have hb : 0 < b := by unfold b limit T J batchSize; positivity
  have hv : I.chosen.card * b < Ξ₂ I.m I.κ := by
    rw [show Ξ₂ I.m I.κ = (I.κ+1)*b by unfold Ξ₂ b limit T J; ring]
    exact Nat.mul_lt_mul_of_pos_right (by omega) hb
  have := I.light.2.1.trans (lower.trans upper)
  exact hv.not_ge (by exact_mod_cast this)

def pickCycle (h : I.κ < I.chosen.card) (i : Fin (I.κ+1)) :=
  Graphic.nth I.chosen (i.castLE h)
def direct (h : I.κ < I.chosen.card) :=
  univ.biUnion fun i ↦ (I.U.C (I.pickCycle h i)).arcs.toFinset

theorem roundingCycles_aux_direct_correct (h : I.κ < I.chosen.card) : I.ok (.mask (I.direct h)) := by
  refine ⟨_,rfl,?_,fun X hx ↦ ?_⟩
  · have he := (roundingCycles_aux_family_le (d := I.P.price.val) I.cost
      (fun i ↦ (I.U.C (I.pickCycle h i)).arcs.toFinset)).trans
      (sum_le_sum fun i _ ↦ (roundingCycles_aux_list_le I.cost _).trans (I.light.1 (I.pickCycle h i)).2.1.le)
    refine he.trans ?_
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ?_) I.pos.le
    have := Nat.le_mul_of_pos_left (I.κ+1) (show 0 < 2*batchSize I.m I.κ by unfold batchSize; positivity)
    unfold Ξ₁
    omega
  · have hm (i) : I.pickCycle h i ∈ I.chosen := Graphic.nth_mem _ _
    have hd : Pairwise fun i j ↦ Disjoint (I.U.C (I.pickCycle h i)).verts
        (I.U.C (I.pickCycle h j)).verts := by
      intro i j ne
      have inj : I.pickCycle h i ≠ I.pickCycle h j :=
        fun eq ↦ ne (Fin.ext (congrArg (@Fin.val I.chosen.card) ((Graphic.nth _).injective eq)))
      rcases lt_or_gt_of_ne inj with lt|lt
      · exact ((I.roundingCycles_aux_greedy _).mp (hm j) _ (hm i) lt).symm
      exact (I.roundingCycles_aux_greedy _).mp (hm i) _ (hm j) lt
    obtain ⟨i,hi⟩ := roundingCycles_aux_fresh hd X (by simpa)
    exact ⟨I.U.C (I.pickCycle h i),by simpa using (I.light.1 (I.pickCycle h i)).1,hi,
      fun a ha ↦ mem_biUnion.mpr ⟨i,mem_univ _,List.mem_toFinset.mpr ha⟩⟩

end Input

section Reference
variable {n e : ℕ} {G : Type} {D : NetworkOpt.Digraph G n e}
    (R : SimpleCycle D) {u v : Fin n}

theorem roundingCycles_aux_index_lt (hv : v ∈ R.verts) : refIndex R v < R.arcs.length := by
  simp only [SimpleCycle.verts,List.mem_toFinset] at hv
  simpa [refIndex] using List.idxOf_lt_length_iff.mpr hv

theorem roundingCycles_aux_pos_at (i : Fin R.arcs.length) : refIndex R (D.tail (R.arcs.get i)) = i.val := by
  have ht : i.val < (R.arcs.map D.tail).length := by simp
  simpa only [List.getElem_map, List.get_eq_getElem, refIndex] using
    R.nodupVerts.idxOf_getElem i.val ht

theorem roundingCycles_aux_prefix_follows (hv : v ∈ R.verts) :
    Follows D R.start (R.arcs.take (refIndex R v)) v := by
  have h := roundingCycles_aux_index_lt R hv
  have he : D.tail R.arcs[refIndex R v] = v := by
    have eq := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr
      (show v ∈ R.arcs.map D.tail by simpa [SimpleCycle.verts] using hv))
    simpa only [List.getElem_map,refIndex] using eq
  obtain ⟨w,hw,hw'⟩ := (follows_append _ _).mp
    (show Follows D R.start (R.arcs.take (refIndex R v) ++ R.arcs.drop (refIndex R v)) R.finish by
      simpa using R.follows)
  rw [List.drop_eq_getElem_cons h] at hw'
  exact (hw'.1.symm.trans he) ▸ hw

theorem roundingCycles_aux_finish_eq {l : List (Fin e)} {s x y : Fin n}
    (hx : Follows D s l x) (hy : Follows D s l y) : x = y := by
  induction l generalizing s with
  | nil => exact (show s = x from hx).symm.trans hy
  | cons a l ih => exact ih hx.2 hy.2

def segment (u v : Fin n) := (R.arcs.take (refIndex R v)).drop (refIndex R u)

theorem roundingCycles_aux_split_segment (h : refIndex R u ≤ refIndex R v) :
    R.arcs.take (refIndex R u) ++ segment R u v = R.arcs.take (refIndex R v) := by
  have he := List.take_append_drop (refIndex R u) (R.arcs.take (refIndex R v))
  simpa [segment,List.take_take,min_eq_left h] using he

theorem roundingCycles_aux_segment_follows (hu : u ∈ R.verts) (hv : v ∈ R.verts) (h : refIndex R u ≤ refIndex R v) :
    Follows D u (segment R u v) v := by
  have ht := roundingCycles_aux_prefix_follows R hv
  rw [← roundingCycles_aux_split_segment R h] at ht
  obtain ⟨z,ha,hb⟩ := (follows_append ..).mp ht
  exact roundingCycles_aux_finish_eq ha (roundingCycles_aux_prefix_follows R hu) ▸ hb

theorem roundingCycles_aux_segment_pos {a : Fin e} (ha : a ∈ segment R u v) :
    a ∈ R.arcs ∧ D.tail a ∈ R.verts ∧ refIndex R u ≤ refIndex R (D.tail a) ∧
      refIndex R (D.tail a) < refIndex R v := by
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp ha
  simp only [segment,List.length_drop,List.length_take] at hj
  simp only [segment,List.getElem_drop,List.getElem_take]
  let i : Fin R.arcs.length := ⟨refIndex R u + j,by omega⟩
  have hp : refIndex R (D.tail R.arcs[refIndex R u+j]) = refIndex R u+j := roundingCycles_aux_pos_at R i
  refine ⟨List.getElem_mem ..,?_,by omega,by omega⟩
  simp only [SimpleCycle.verts,List.mem_toFinset]
  exact List.mem_map_of_mem (List.getElem_mem ..)

theorem roundingCycles_aux_segment_gain [AddCommGroup G] (h : refIndex R u ≤ refIndex R v) :
    ((segment R u v).map D.gain).sum = refGain R v - refGain R u := by
  rw [refGain,refGain,← roundingCycles_aux_split_segment R h,List.map_append,List.sum_append,add_sub_cancel_left]

end Reference

namespace Input

variable (I : Input) (R : SimpleCycle I.P.D)

def weight (l t : ℕ) := ∑ x ∈ refInterval R l t, I.w x

theorem roundingCycles_aux_weight_zero {l t} (ht : t ≤ l) : I.weight R l t = 0 := by
  have he : refInterval R l t = ∅ := by ext x; simp [refInterval]; omega
  simp [weight,he]

theorem roundingCycles_aux_weight_mono (l) {a b : ℕ} (h : a ≤ b) : I.weight R l a ≤ I.weight R l b := by
  apply sum_le_sum_of_subset_of_nonneg _ (fun x _ _ ↦ I.roundingCycles_aux_nonneg x)
  intro x hx
  obtain ⟨hv,hl,ht⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨hv,hl,ht.trans_le h⟩

theorem roundingCycles_aux_weight_split {l u} (hu : l ≤ u) :
    I.weight R 0 u = I.weight R 0 l + I.weight R l u := by
  have he : refInterval R 0 u = refInterval R 0 l ∪ refInterval R l u := by
    ext x
    by_cases hx : x ∈ R.verts <;> simp [refInterval,hx]
    omega
  have hd : Disjoint (refInterval R 0 l) (refInterval R l u) := by
    rw [disjoint_left]
    intro x hx hy
    exact (mem_filter.mp hx).2.2.not_ge (mem_filter.mp hy).2.1
  unfold weight
  rw [he,sum_union hd]

theorem roundingCycles_aux_weight_step (l t : ℕ) :
    I.weight R l (t+1) ≤ I.weight R l t + 1 := by
  let S := refInterval R l (t+1) \ refInterval R l t
  have hs : S.card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    have eq (z) (hz : z ∈ S) : refIndex R z = t := by
      simp only [S,refInterval,mem_sdiff,mem_filter] at hz
      exact le_antisymm (Nat.le_of_lt_succ hz.1.2.2)
        (le_of_not_gt fun h ↦ hz.2 ⟨hz.1.1,hz.1.2.1,h⟩)
    have hv : x ∈ R.arcs.map I.P.D.tail := by
      simpa [SimpleCycle.verts] using (mem_filter.mp (mem_sdiff.mp hx).1).1
    exact (List.idxOf_inj hv).mp ((eq x hx).trans (eq y hy).symm)
  have hsub : refInterval R l t ⊆ refInterval R l (t+1) := by
    intro x hx
    obtain ⟨hv,hl,ht⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hv,hl,by omega⟩
  have h : ∑ x ∈ S, I.w x ≤ 1 := by
    apply (sum_le_card_nsmul S _ 1 (fun i _ ↦ I.roundingCycles_aux_capacity i)).trans
    simpa using (show (S.card : ℚ) ≤ 1 by exact_mod_cast hs)
  unfold weight
  rw [← sum_sdiff hsub]
  exact (add_le_add_left h _).trans_eq (add_comm _ _)

theorem roundingCycles_aux_below (l : ℕ) : ∃ t : Fin R.arcs.length, I.weight R l t.val < I.T := by
  refine ⟨⟨0,List.length_pos_of_ne_nil R.nonempty⟩,?_⟩
  rw [I.roundingCycles_aux_weight_zero R (Nat.zero_le _)]
  exact_mod_cast Nat.succ_pos _

/-- The last prefix below the threshold determines the first cut that reaches it. -/
def nextCut (l : ℕ) := (pick (I.roundingCycles_aux_below R l)).val + 1

theorem roundingCycles_aux_cut_le (l : ℕ) : I.nextCut R l ≤ R.arcs.length := (pick (I.roundingCycles_aux_below R l)).isLt

theorem roundingCycles_aux_threshold {l} (h : (I.T : ℚ) ≤ I.weight R l R.arcs.length) :
    FirstThreshold R I.w I.T l (I.nextCut R l) := by
  let t := pick (I.roundingCycles_aux_below R l)
  have hp : I.weight R l t.val < I.T := pick_spec (I.roundingCycles_aux_below R l)
  have hi : (I.T : ℚ) ≤ I.weight R l (t.val+1) := by
    by_contra! hn
    have hm : t.val+1 < R.arcs.length := lt_of_le_of_ne t.isLt (by rintro eq; rw [eq] at hn; exact hn.not_ge h)
    have hg : (⟨_,hm⟩ : Fin R.arcs.length) ≤ t := le_pick (I.roundingCycles_aux_below R l) hn
    exact (Nat.lt_succ_self t.val).not_ge hg
  have hl : l < t.val+1 := by
    by_contra! hn
    rw [I.roundingCycles_aux_weight_zero R hn] at hi
    have : 0 < (I.T : ℚ) := by exact_mod_cast Nat.succ_pos _
    exact this.not_ge hi
  exact ⟨hl,I.roundingCycles_aux_cut_le R _,hi,(I.roundingCycles_aux_weight_step R _ _).trans (by linarith),
    fun i _ hi ↦ (I.roundingCycles_aux_weight_mono R _ (Nat.le_of_lt_succ hi)).trans_lt hp⟩

def cut (i : ℕ) := (I.nextCut R)^[i] 0

theorem roundingCycles_aux_cut_bound (i) : I.cut R i ≤ R.arcs.length := by
  cases i with
  | zero => exact Nat.zero_le _
  | succ i => rw [cut,Function.iterate_succ_apply']; exact I.roundingCycles_aux_cut_le R _

theorem roundingCycles_aux_thresholds (big : ((I.limit * (I.T+1) : ℕ) : ℚ) < ∑ x ∈ R.verts, I.w x)
    (i : ℕ) (hi : i < I.limit) : FirstThreshold R I.w I.T (I.cut R i) (I.cut R (i+1)) := by
  have all : I.weight R 0 R.arcs.length = ∑ x ∈ R.verts, I.w x := by
    unfold weight
    rw [show refInterval R 0 R.arcs.length = R.verts from
      filter_true_of_mem fun x hx ↦ ⟨Nat.zero_le _, roundingCycles_aux_index_lt R hx⟩]
  rw [← all, Nat.cast_mul,Nat.cast_add,Nat.cast_one] at big
  suffices I.weight R 0 (I.cut R i) ≤ (i : ℚ) * (I.T+1 : ℚ) ∧
      FirstThreshold R I.w I.T (I.cut R i) (I.cut R (i+1)) from this.2
  induction i with
  | zero =>
    refine ⟨by simp [cut,weight,refInterval],I.roundingCycles_aux_threshold R ?_⟩
    have : (1 : ℚ) * (I.T+1 : ℚ) ≤ I.limit * (I.T+1 : ℚ) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hi) (by positivity)
    change (I.T : ℚ) ≤ I.weight R 0 _
    linarith
  | succ i ih =>
    obtain ⟨h,hc⟩ := ih (by omega)
    have hw : I.weight R (I.cut R i) (I.cut R (i+1)) ≤ (I.T : ℚ) + 1 := hc.2.2.2.1
    have ht : I.weight R 0 (I.cut R (i+1)) ≤ ((i+1 : ℕ) : ℚ) * (I.T+1 : ℚ) := by
      rw [I.roundingCycles_aux_weight_split R hc.1.le,Nat.cast_add,Nat.cast_one]
      linarith
    refine ⟨ht,?_⟩
    rw [show I.cut R (i+1+1) = I.nextCut R (I.cut R (i+1)) from
      Function.iterate_succ_apply' ..]
    apply I.roundingCycles_aux_threshold
    have := mul_le_mul_of_nonneg_right
      (show ((i+1+1 : ℕ) : ℚ) ≤ I.limit by exact_mod_cast hi)
      (show 0 ≤ (I.T : ℚ) + 1 by positivity)
    rw [I.roundingCycles_aux_weight_split R (I.roundingCycles_aux_cut_bound R (i+1))] at big
    rw [Nat.cast_succ] at this
    linarith

def intervals (b : Fin (I.κ+1)) (j : Fin I.J) :=
  refInterval R (I.cut R (b.val*I.J+j.val)) (I.cut R (b.val*I.J+j.val+1))

theorem roundingCycles_aux_batch {r} (h : I.chosen.card ≤ I.κ) (hr : I.heavy r) (b : Fin (I.κ+1)) :
    Batch I.P (I.U.C r) (I.a.val 0) I.m I.κ (I.intervals (I.U.C r) b) I.U I.v :=
  ⟨I.light,⟨I.chosen,I.roundingCycles_aux_assignment,h,r,hr.1,rfl⟩,I.roundingCycles_aux_capacity,hr.2,
    I.cut _,b.val,rfl,Nat.le_of_lt_succ b.isLt,I.roundingCycles_aux_thresholds _ hr.2,fun _ ↦ rfl⟩

end Input

theorem roundingCycles_aux_project {n e : ℕ} {G : Type} [AddCommGroup G] {D : NetworkOpt.Digraph G n e}
    {u v : Fin n × G} {l : List (Fin e × G)} (h : Follows (liftGraph D) u l v) :
    Follows D u.1 (l.map Prod.fst) v.1 ∧
    v.2 = u.2 + ((l.map Prod.fst).map D.gain).sum := by
  induction l generalizing u with
  | nil => obtain rfl : u = v := h; exact ⟨rfl,by simp⟩
  | cons a l ih =>
    obtain ⟨rfl,h⟩ := h
    obtain ⟨hf,hg⟩ := ih h
    exact ⟨⟨rfl,hf⟩,by simpa [liftGraph,add_assoc] using hg⟩

namespace Input

variable (I : Input) (R : SimpleCycle I.P.D)

def window (b : Fin (I.κ+1)) :=
  refInterval R (I.cut R (b.val * I.J)) (I.cut R ((b.val+1)*I.J))

theorem roundingCycles_aux_ordered (big : ((I.limit * (I.T+1) : ℕ) : ℚ) < ∑ x ∈ R.verts, I.w x)
    {i j} (h : i ≤ j) (hj : j ≤ I.limit) : I.cut R i ≤ I.cut R j := by
  induction j with
  | zero =>
    obtain rfl : i = 0 := by omega
    exact le_rfl
  | succ j ih =>
    by_cases he : i = j+1
    · rw [he]
    exact (ih (by omega) (by omega)).trans (I.roundingCycles_aux_thresholds R big j hj).1.le

theorem roundingCycles_aux_included (big : ((I.limit * (I.T+1) : ℕ) : ℚ) < ∑ x ∈ R.verts, I.w x)
    (b : Fin (I.κ+1)) (j : Fin I.J) : I.intervals R b j ⊆ I.window R b := by
  have hl : (b.val+1)*I.J ≤ I.limit := Nat.mul_le_mul_right _ b.isLt
  have he : b.val*I.J + j.val+1 ≤ (b.val+1)*I.J := by rw [Nat.succ_mul]; omega
  intro x hx
  obtain ⟨hv,hs,ht⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨hv,(I.roundingCycles_aux_ordered R big (Nat.le_add_right ..) (by omega)).trans hs,
    ht.trans_le (I.roundingCycles_aux_ordered R big he hl)⟩

theorem roundingCycles_aux_windows (big : ((I.limit * (I.T+1) : ℕ) : ℚ) < ∑ x ∈ R.verts, I.w x) :
    Pairwise fun i j ↦ Disjoint (I.window R i) (I.window R j) := by
  have sep (i j : Fin (I.κ+1)) (h : i < j) : Disjoint (I.window R i) (I.window R j) := by
    apply disjoint_left.mpr
    intro v hi hj
    have ht := I.roundingCycles_aux_ordered R big (Nat.mul_le_mul_right I.J (show i.val+1 ≤ j.val from h))
      (Nat.mul_le_mul_right _ j.isLt.le)
    exact (mem_filter.mp hi).2.2.not_ge (ht.trans (mem_filter.mp hj).2.1)
  intro i j hij
  exact (lt_or_gt_of_ne hij).elim (sep i j) fun h ↦ (sep j i h).symm

abbrev Link := ArcLinkage (liftGraph I.P.D) I.J
def part (L : I.Link) := univ.biUnion fun i ↦ ((L.path i).arcs.map Prod.fst).toFinset
def retain (L : Fin (I.κ+1) → I.Link) :=
  R.arcs.toFinset ∪ univ.biUnion fun b ↦ I.part (L b)

def valid (b : Fin (I.κ+1)) (L : I.Link) :=
  (∑ i, ((L.path i).arcs.map fun a ↦ I.P.price.val a.1).sum) ≤
    2 * (I.J : ℚ) * I.a.val 0 ∧
  ∀ i, let u := (L.path i).start
       let v := (L.path i).finish
       (∃ j, u.1 ∈ I.intervals R b j) ∧ (∃ j, v.1 ∈ I.intervals R b j) ∧
       refIndex R v.1 ≤ refIndex R u.1 ∧ u.2 = refGain R u.1 ∧ v.2 ≠ refGain R v.1

theorem roundingCycles_aux_intact (L : I.Link) (X : Finset (Fin I.n)) (hx : X.card ≤ I.κ) :
    ∃ j, ∀ a ∈ (L.path j).arcs, I.P.D.tail a.1 ∉ X := by
  let : Fintype I.G := Fintype.ofEquiv _ I.g
  let S := X ×ˢ (univ : Finset I.G)
  have hs : S.card < Fintype.card (Fin I.J) := by
    rw [card_product,card_univ,← Fintype.card_congr I.g,Fintype.card_fin,Fintype.card_fin,mul_comm]
    exact Nat.lt_succ_of_le (Nat.mul_le_mul I.small hx)
  have hd : Pairwise fun i j ↦ Disjoint (L.path i).toWalk.verts.toFinset
      (L.path j).toWalk.verts.toFinset := by
    intro i j h
    exact disjoint_left.mpr fun _ hi hj ↦
      L.disjoint h (List.mem_toFinset.mp hi) (List.mem_toFinset.mp hj)
  obtain ⟨j,hj⟩ := roundingCycles_aux_fresh hd S hs
  refine ⟨j,fun a ha hv ↦ ?_⟩
  exact disjoint_left.mp hj (List.mem_toFinset.mpr (tail_mem_verts _ ha))
    (mem_product.mpr ⟨hv,mem_univ _⟩)

/- One batch avoids all deleted vertices on the reference cycle. Within
that batch, the lifted copies of the deleted vertices miss some path.
Close its projection along the reference cycle inside the batch. -/
theorem roundingCycles_aux_survival (X : Finset (Fin I.n)) (hx : X.card ≤ I.κ)
    (L : Fin (I.κ+1) → I.Link) (hv : ∀ b, I.valid R b (L b))
    (big : ((I.limit * (I.T+1) : ℕ) : ℚ) < ∑ x ∈ R.verts, I.w x) :
    ∃ C : SimpleCycle I.P.D, C.gain ≠ 0 ∧ Disjoint C.verts X ∧
      ∀ i ∈ C.arcs, i ∈ I.retain R L := by
  obtain ⟨b,hb⟩ := roundingCycles_aux_fresh (I.roundingCycles_aux_windows R big) X (by simpa)
  obtain ⟨j,hj⟩ := I.roundingCycles_aux_intact (L b) X hx
  let W := (L b).path j
  let u := W.start
  let v := W.finish
  obtain ⟨⟨s,hs⟩,⟨t,ht⟩,hle,hstart,hend⟩ := (hv b).2 j
  have hu : u.1 ∈ I.window R b := I.roundingCycles_aux_included R big b s hs
  have hv' : v.1 ∈ I.window R b := I.roundingCycles_aux_included R big b t ht
  have hf := roundingCycles_aux_project W.follows
  have out : RationalWalks.Outside I.P.D ⊥
      (W.arcs.map Prod.fst ++ segment R v.1 u.1) := by
    refine ⟨⟨u.1,(follows_append ..).mpr ⟨v.1,hf.1,
      roundingCycles_aux_segment_follows R (mem_filter.mp hv').1 (mem_filter.mp hu).1 hle⟩⟩,?_⟩
    rw [List.map_append,List.sum_append,roundingCycles_aux_segment_gain R hle,AddSubgroup.mem_bot]
    intro hz
    apply hend
    change v.2 = refGain R v.1
    rw [show v.2 = u.2 + _ from hf.2,show u.2 = _ from hstart]
    exact sub_eq_zero.mp (by rw [add_comm,add_sub_assoc]; exact hz)
  obtain ⟨C,_,hg,hC⟩ := RationalWalks.extract_correct out
  refine ⟨C,by simpa using hg,disjoint_left.mpr ?_,?_⟩
  · intro x hx'
    simp only [SimpleCycle.verts,List.mem_toFinset,List.mem_map] at hx'
    obtain ⟨a,ha,rfl⟩ := hx'
    rcases List.mem_append.mp (hC.subset ha) with hp | hr
    · obtain ⟨a,hap,rfl⟩ := List.mem_map.mp hp
      exact hj a hap
    obtain ⟨_,hmem,lo,hi⟩ := roundingCycles_aux_segment_pos R hr
    exact disjoint_left.mp hb (mem_filter.mpr ⟨hmem,(mem_filter.mp hv').2.1.trans lo,
      hi.trans (mem_filter.mp hu).2.2⟩)
  · intro a ha
    rcases List.mem_append.mp (hC.subset ha) with hp | hr
    · exact mem_union_right _ (mem_biUnion.mpr
        ⟨b,mem_univ _,mem_biUnion.mpr ⟨j,mem_univ _,List.mem_toFinset.mpr hp⟩⟩)
    exact mem_union_left _ (List.mem_toFinset.mpr (roundingCycles_aux_segment_pos R hr).1)

theorem roundingCycles_aux_retained {r} (hr : I.heavy r) (L : Fin (I.κ+1) → I.Link)
    (hv : ∀ b, I.valid (I.U.C r) b (L b)) :
    I.ok (.mask (I.retain (I.U.C r) L)) := by
  refine ⟨_,rfl,?_,fun X hx ↦ I.roundingCycles_aux_survival _ X hx L hv hr.2⟩
  apply (roundingCycles_aux_union_le I.cost _ _).trans
  have hb (b) : ∑ a ∈ I.part (L b), I.P.price.val a ≤ 2 * (I.J : ℚ) * I.a.val 0 := by
    refine (roundingCycles_aux_family_le I.cost _).trans (le_trans (sum_le_sum fun i _ ↦ ?_) (hv b).1)
    simpa only [List.map_map,Function.comp_def] using
      roundingCycles_aux_list_le I.cost (((L b).path i).arcs.map Prod.fst)
  refine (add_le_add ((roundingCycles_aux_list_le I.cost _).trans (I.light.1 r).2.1.le)
    ((roundingCycles_aux_family_le I.cost _).trans (sum_le_sum fun b _ ↦ hb b))).trans ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Ξ₁]
  unfold J
  push_cast
  exact le_of_eq (by ring)

end Input

section Programs

variable {Ω : Type*} {E : Env Ω} {I : Ω → Input}
    {r : ∀ u, Fin (I u).U.count}
    (h : SP E (fun u ↦ (I u).src))

include h

theorem roundingCycles_aux_arcList (hr : SP E (fun u ↦ .idx (r u).val)) :
    SP E (fun u ↦ .pathIds ((I u).U.C (r u)).arcs) :=
  h.snd.snd.snd.fst.get (i := r) hr

theorem roundingCycles_aux_vertices (hr : SP E (fun u ↦ .idx (r u).val)) :
    SP E (fun u ↦ .mask ((I u).U.C (r u)).verts) := by
  have ht := (roundingCycles_aux_arcList h hr).pathMap
    (f := fun u ↦ (I u).P.D.tail) h.snd.fst.snd.fst.fst
  refine h.snd.fst.fst.mask fun _ l i ↦ ?_
  exact ((ht.pull l).pathMem i).iff fun _ ↦ by simp [SimpleCycle.verts]

theorem roundingCycles_aux_selected : SP E (fun u ↦ .mask (I u).chosen) := by
  have hn := h.snd.snd.snd.fst.len
  let s := fun u j ↦ Value.mask ((I u).scan j)
  refine hn.fold (s := s) hn.empty (Storage.masks hn.idx_time) ?_
  intro F l hi hs
  have v := roundingCycles_aux_vertices (h.pull l) (r := fun i ↦ i.2) hi
  have ok := (hn.pull l).all (R := fun (i : Steps (fun u ↦ (I u).U.count)) j ↦ j ∈ (I i.1).scan i.2.val →
    Disjoint ((I i.1).U.C i.2).verts ((I i.1).U.C j).verts)
    fun _ t hj ↦ ((hs.pull t).mem hj).imp ((v.pull t).disjoint
      (roundingCycles_aux_vertices (h.pull (t.trans l)) (r := fun i ↦ i.2) hj))
  have test := ok.iff (B := fun i ↦ (I i.1).allowed ((I i.1).scan i.2.val) i.2) fun _ ↦ Iff.rfl
  refine (test.ite (hs.insert hi) hs).congr fun i ↦ ?_
  simp only [s,Input.scan,dite_eq_left i.2.isLt,Fin.eta]
  split <;> rfl

theorem roundingCycles_aux_directMask (many : ∀ u, (I u).κ < (I u).chosen.card) :
    SP E (fun u ↦ .mask ((I u).direct (many u))) := by
  have hv := roundingCycles_aux_selected h
  have hn := h.fst.snd.add (Run.one E)
  refine h.snd.fst.snd.fst.fst.len.mask fun _ l ha ↦ ?_
  refine ((hn.pull l).any (R := fun i j ↦ i.2 ∈
    ((I i.1).U.C ((I i.1).pickCycle (many i.1) j)).arcs) ?_).iff fun i ↦ ?_
  · intro _ t hj
    have hi := (hv.pull (t.trans l)).nthMask
      (i := fun i ↦ i.2.castLE (many i.1.1)) hj
    exact (roundingCycles_aux_arcList (h.pull (t.trans l)) hi).pathMem (ha.pull t)
  · simp [Input.direct]

theorem roundingCycles_aux_assigned : SP E (fun u ↦ .vec (I u).U.count fun i ↦ .idx ((I u).v i).val) := by
  have hv := roundingCycles_aux_selected h
  refine hv.len.vec fun _ l hi ↦ ?_
  have vi := roundingCycles_aux_vertices (h.pull l) (r := fun i ↦ i.2) hi
  refine (h.snd.fst.fst.pull l).selectIndex
    (R := fun i : Steps (fun u ↦ (I u).U.count) ↦ (I i.1).overlaps i.2)
    (fun i : Steps (fun u ↦ (I u).U.count) ↦ (I i.1).roundingCycles_aux_covered i.2) ?_
  intro _ t hx
  have hs := hv.pull (t.trans l)
  refine (((vi.pull t).mem hx).conj (hs.len.any
    (R := fun (i : Steps (fun i : Steps (fun u ↦ (I u).U.count) ↦ (I i.1).n)) j ↦
      j ∈ (I i.1.1).chosen ∧ i.2 ∈ ((I i.1.1).U.C j).verts) ?_)).iff
    fun _ ↦ Iff.rfl
  intro _ f hj
  have v := roundingCycles_aux_vertices (h.pull (f.trans (t.trans l))) (r := fun i ↦ i.2) hj
  exact ((hs.pull f).mem hj).conj (v.mem (hx.pull f))

theorem roundingCycles_aux_mass : SP E (fun u ↦ .rats (I u).w) := by
  have hv := roundingCycles_aux_assigned h
  have hm := h.snd.snd.snd.snd.fractionValues
  refine h.snd.fst.fst.vector fun _ l hx ↦ ?_
  refine ((hm.len.pull l).sumQ (x := fun i j ↦
    if (I i.1).v j = i.2 then (I i.1).U.mass.val j else 0) ?_).congr
    fun i ↦ by simp only [Input.w,sum_filter]
  intro F t hj
  have r := t.trans l
  exact (((hv.pull r).get (i := fun i ↦ i.2) hj).eqFin (hx.pull t)).iteQ
    ((hm.pull r).entry hj) (Run.zeroQ F)

theorem roundingCycles_aux_total {S : ∀ u, Finset (Fin (I u).n)} (hs : SP E (fun u ↦ .mask (S u))) :
    SP E (fun u ↦ .rat (∑ x ∈ S u, (I u).w x)) := by
  have hw := roundingCycles_aux_mass h
  refine (hs.len.sumQ (x := fun u x ↦ if x ∈ S u then (I u).w x else 0) ?_).congr
    fun u ↦ by simp
  exact fun F l i ↦ ((hs.pull l).mem i).iteQ ((hw.pull l).entry i) (Run.zeroQ F)

theorem roundingCycles_aux_sizeJ : SP E (fun u ↦ .idx (I u).J) :=
  (h.fst.fst.mul h.fst.snd).add (Run.one E)

theorem roundingCycles_aux_sizeT : SP E (fun u ↦ .idx (I u).T) :=
  (((roundingCycles_aux_sizeJ h).mul (roundingCycles_aux_sizeJ h)).add (Run.one E)).congr
    fun _ ↦ by simp only [Input.T,batchMass,Input.J,pow_two]

theorem roundingCycles_aux_reference (few : ∀ u, (I u).chosen.card ≤ (I u).κ) :
    SP E (fun u ↦ .idx (pick ((I u).roundingCycles_aux_heavy_exists (few u))).val) := by
  have hv := roundingCycles_aux_selected h
  have hb := (((h.fst.snd.add (Run.one E)).mul (roundingCycles_aux_sizeJ h)).mul ((roundingCycles_aux_sizeT h).add (Run.one E))).castQ
  refine hv.len.selectIndex (R := fun u ↦ (I u).heavy)
    (fun u ↦ (I u).roundingCycles_aux_heavy_exists (few u)) ?_
  intro _ l hi
  have w := roundingCycles_aux_total (h.pull l) (roundingCycles_aux_vertices (h.pull l) (r := fun i ↦ i.2) hi)
  exact (((hv.pull l).mem hi).conj ((hb.pull l).ltQ w)).iff fun _ ↦ Iff.rfl

theorem roundingCycles_aux_interval {a b : Ω → ℕ} (hr : SP E (fun u ↦ .idx (r u).val))
    (ha : SP E (fun u ↦ .idx (a u))) (hb : SP E (fun u ↦ .idx (b u))) :
    SP E (fun u ↦ .mask (refInterval ((I u).U.C (r u)) (a u) (b u))) := by
  let R := fun u ↦ (I u).U.C (r u)
  refine h.snd.fst.fst.mask fun _ l hx ↦ ?_
  have hv := (roundingCycles_aux_arcList h hr).len.pull l
  refine (hv.any (R := fun i j ↦ (I i.1).P.D.tail ((R i.1).arcs.get j) = i.2 ∧
    a i.1 ≤ j.val ∧ j.val < b i.1) ?_).iff fun i ↦ ?_
  · intro _ t hj
    have hj' := ((roundingCycles_aux_arcList h hr).pull (t.trans l)).listGet (i := fun i ↦ i.2) hj
    have hs := (h.snd.fst.snd.fst.fst.pull (t.trans l)).get hj'
    exact (hs.eqFin (hx.pull t)).conj (((ha.pull (t.trans l)).le hj).conj
      (hj.lt (hb.pull (t.trans l))))
  · rw [refInterval,mem_filter]
    constructor
    · rintro ⟨j,he,hl,hu⟩
      rw [← he,roundingCycles_aux_pos_at]
      refine ⟨?_,hl,hu⟩
      simp only [SimpleCycle.verts,List.mem_toFinset]
      exact List.mem_map_of_mem (List.get_mem ..)
    · rintro ⟨hx,hl,hu⟩
      simp only [SimpleCycle.verts,List.mem_toFinset,List.mem_map] at hx
      obtain ⟨a,ha,he⟩ := hx
      obtain ⟨j,hj⟩ := List.mem_iff_get.mp ha
      subst a
      rw [← he,roundingCycles_aux_pos_at] at hl hu
      exact ⟨j,he,hl,hu⟩

theorem roundingCycles_aux_stepCut {a : Ω → ℕ} (hr : SP E (fun u ↦ .idx (r u).val))
    (ha : SP E (fun u ↦ .idx (a u))) :
    SP E (fun u ↦ .idx ((I u).nextCut ((I u).U.C (r u)) (a u))) := by
  have ht := (roundingCycles_aux_sizeT h).castQ
  refine ((roundingCycles_aux_arcList h hr).len.selectIndex
    (R := fun u j ↦ (I u).weight ((I u).U.C (r u)) (a u) j.val < (I u).T)
    (fun u ↦ (I u).roundingCycles_aux_below _ (a u)) ?_).add (Run.one E)
  intro _ l hj
  exact (roundingCycles_aux_total (h.pull l) (roundingCycles_aux_interval (h.pull l) (hr.pull l) (ha.pull l) hj)).ltQ (ht.pull l)

theorem roundingCycles_aux_cut {a : Ω → ℕ} (hr : SP E (fun u ↦ .idx (r u).val))
    (ha : SP E (fun u ↦ .idx (a u))) :
    SP E (fun u ↦ .idx ((I u).cut ((I u).U.C (r u)) (a u))) := by
  let R := fun u ↦ (I u).U.C (r u)
  let s := fun u j ↦ Value.idx ((I u).cut (R u) j)
  refine ha.fold (s := s) (Run.zero E) ⟨?_,.const 0⟩ ?_
  · exact (((roundingCycles_aux_arcList h hr).len.idx_time.add (.const 1)).pull Sigma.fst).mono fun i ↦
      Nat.add_le_add_right ((I i.1).roundingCycles_aux_cut_bound _ _) _
  intro _ l _ hs
  exact (roundingCycles_aux_stepCut (h.pull l) (hr.pull l) hs).congr fun i ↦ by
    simp only [s,R,Input.cut,Function.iterate_succ_apply']

end Programs

namespace Input
variable (I : Input)
def request (r : Fin I.U.count) (b : Fin (I.κ+1)) :=
  packingInput I.m I.κ (batchInput (m := I.m) (κ := I.κ) I.g I.P (I.U.C r) I.a
    (I.intervals (I.U.C r) b) I.U I.v)

theorem roundingCycles_aux_width (r b) : (I.request r b).width = I.src.width := by
  simp only [request,src,packingInput,batchInput,Value.width,Value.ofList,Value.mask_width]
  simp

theorem roundingCycles_aux_words (δ : ℕ × ℕ → ℕ) : Time (dim size param δ) (fun u ↦ u.src.words) := by
  let N := dim size param δ
  have h : Time N size := Small.base.mono fun u ↦ le_trans (Nat.le_add_right _ 2)
    (roundingCycles_aux_large δ _ _).1
  have t : Time N (fun u ↦ u.m + u.κ) := Small.base.mono fun u ↦ (roundingCycles_aux_large δ u.param u.size).2
  have hn : Time N Input.n := h.mono fun u ↦ by unfold size; omega
  have he : Time N Input.e := h.mono fun u ↦ by unfold size; omega
  have hc : Time N (fun u ↦ u.U.count) := h.mono fun u ↦ by unfold size; omega
  have hm : Time N Input.m := t.mono fun u ↦ Nat.le_add_right ..
  have hk : Time N Input.k := hm.mono fun u ↦ u.small
  have hl : Time (fun i : Steps (fun u : Input ↦ u.U.count) ↦ N i.1)
      (fun i ↦ (i.1.U.C i.2).arcs.length) := by
    refine (he.pull Sigma.fst).mono fun i ↦ ?_
    have hh := card_le_univ (i.1.U.C i.2).arcs.toFinset
    rwa [List.toFinset_card_of_nodup (i.1.U.C i.2).nodupVerts.of_map,Fintype.card_fin] at hh
  refine WordCost.pair (WordCost.pair (hm.add (.const 1)) ((t.mono fun _ ↦ Nat.le_add_left ..).add (.const 1)))
    (WordCost.pair (roundingCycles_aux_graph hn he hk) (WordCost.pair (WordCost.fractions (.const 1))
      (WordCost.pair (WordCost.vec hc (WordCost.vec hl ?_)) (WordCost.fractions hc))))
  exact ((he.pull Sigma.fst).pull Sigma.fst).mono fun i ↦
    ((i.1.1.U.C i.1.2).arcs.get i.2).isLt

end Input

section Batches

variable {Ω : Type*} {E : Env Ω} {I : Ω → Input}
    {r : ∀ u, Fin (I u).U.count} {L : ∀ u, Fin ((I u).κ+1) → (I u).Link}

theorem roundingCycles_aux_requests (h : SP E (fun u ↦ (I u).src))
    (hr : SP E (fun u ↦ .idx (r u).val)) :
    SP E (fun u ↦ .vec ((I u).κ+1) ((I u).request (r u))) := by
  have vr := roundingCycles_aux_assigned h
  have hj := roundingCycles_aux_sizeJ h
  have ha := roundingCycles_aux_arcList h hr
  refine (h.fst.snd.add (Run.one E)).vec fun F l hb ↦ ?_
  have x := h.pull l
  refine x.fst.both (x.snd.fst.both (x.snd.snd.fst.both ((ha.pull l).both
    (((hj.pull l).vec fun D t hi ↦ ?_).both (x.snd.snd.snd.both (vr.pull l))))))
  have z := t.trans l
  have a := ((hb.mul (hj.pull l)).pull t).add hi
  exact roundingCycles_aux_interval (h.pull z) (hr.pull z) (roundingCycles_aux_cut (h.pull z) (hr.pull z) a)
    (roundingCycles_aux_cut (h.pull z) (hr.pull z) (a.add (Run.one D)))

theorem roundingCycles_aux_projectedPath {W : ∀ u, ArcPath (liftGraph (I u).P.D)}
    (hw : SP E (fun u ↦ .ofList
      (fun a ↦ .pair (.idx a.1.val) (.groupIndex (I u).g a.2)) (W u).arcs)) :
    SP E (fun u ↦ .pathIds ((W u).arcs.map Prod.fst)) := by
  have hh : SP E (fun u ↦ .list (fun a : Fin (I u).e × (I u).G ↦
      .pair (.idx a.1.val) (.groupIndex (I u).g a.2)) (W u).arcs) := hw
  exact hh.listMap (f := fun _ ↦ Prod.fst)
    (d := fun u (a : Fin (I u).e) ↦ .idx a.val) fun _ _ h ↦ h.fst

theorem roundingCycles_aux_retainMask (h : SP E (fun u ↦ (I u).src))
    (hr : SP E (fun u ↦ .idx (r u).val))
    (hl : SP E (fun u ↦ .vec ((I u).κ+1) fun b ↦ liftedPathOutput (I u).g (L u b))) :
    SP E (fun u ↦ .mask ((I u).retain ((I u).U.C (r u)) (L u))) := by
  have he := h.snd.fst.snd.fst.fst.len
  refine he.mask fun _ l ha ↦ ?_
  have f := ((roundingCycles_aux_arcList h hr).pull l).pathMem ha
  refine (f.disj ((hl.len.pull l).any (R := fun i b ↦ i.2 ∈ (I i.1).part (L i.1 b)) ?_)).iff
    fun i ↦ by simp [Input.retain]
  intro _ t hb
  have p := (hl.pull (t.trans l)).get (i := fun i ↦ i.2) hb
  refine (p.len.any (R := fun i j ↦ i.1.2 ∈
    ((L i.1.1 i.2).path j).arcs.map Prod.fst) ?_).iff fun i ↦ by simp [Input.part]
  intro F s hj
  have hp := roundingCycles_aux_projectedPath (E := F) (I := fun i ↦ I i.1.1.1)
    (W := fun i ↦ (L i.1.1.1 i.1.2).path i.2) ((p.pull s).get (i := fun i ↦ i.2) hj)
  exact hp.pathMem (ha.pull (s.trans t))

end Batches

/- Run the same integer program on each of the batches. The total time is
bounded by a sum over batches and the bit bound by their maximum. -/
theorem roundingCycles_aux_mapCalls {Ω : Type*} {E : Env Ω} {n : Ω → ℕ}
    {x y : ∀ u, Fin (n u) → Value} {q : ICode}
    (hx : Act E (fun u ↦ .vec (n u) (x u)))
    (hq : Seed.Integral.Runs (fun t : Steps n ↦ E.N t.1) (fun t ↦ E.pre t.1)
      (fun t ↦ x t.1 t.2) q (fun t ↦ y t.1 t.2)) :
    Act E (fun u ↦ .vec (n u) (y u)) := by
  have hn : Time E.N n := by
    obtain ⟨_,r⟩ := hx.len
    exact r.out.1.mono fun _ ↦ Nat.le_succ _
  obtain ⟨p,hp⟩ := hx
  let V := fun u ↦ Value.vec (n u) (x u)
  have hv := hp.out
  let src := fun t : Steps n ↦ Value.pair (V t.1) (.idx t.2.val)
  have hi : Time (fun i : Steps n ↦ E.N i.1) (fun i ↦ (Value.idx i.2.val).words) :=
    (hn.pull Sigma.fst).mono fun i ↦ i.2.isLt
  have fit : Seed.Integral.Fits (fun t : Steps n ↦ E.N t.1) (fun t ↦ E.pre t.1) src :=
    ⟨((hv.1.pull Sigma.fst).add hi).add (.const 1),
      (hv.2.pull Sigma.fst).max (.const 0)⟩
  have get : Seed.Integral.Runs (fun t : Steps n ↦ E.N t.1) (fun t ↦ E.pre t.1)
      src (.rational (.prim .get)) (fun i ↦ x i.1 i.2) :=
    fit.prim .get .get (fun i ↦ by simp only [src,V,WithLiterals.Prim.eval,dite_eq_left i.2.isLt])
      (fun i ↦ by simp only [src,V,Prim.eval,dite_eq_left i.2.isLt])
  obtain ⟨c,hc,ht,hw⟩ := get.comp hq
  have count : Seed.Integral.Runs E.N E.pre V (.rational (.prim .len)) (fun u ↦ .idx (n u)) :=
    hv.prim .len .len (fun _ ↦ rfl) (fun _ ↦ rfl)
  obtain ⟨s,he,hs,hb⟩ := count
  have mt : Time E.N (fun u ↦ (Cost.many fun i ↦ c ⟨u,i⟩).time) :=
    (Small.sum (f := fun u i ↦ (c ⟨u,i⟩).time) ht hn).add ((hn.add (.const 1)).pow 2)
  have mw : Small E.N E.pre (fun u ↦ (Cost.many fun i ↦ c ⟨u,i⟩).bits) :=
    Small.sup (f := fun u i ↦ (c ⟨u,i⟩).bits) hw
  exact ⟨_, hp.comp (q := .tab (.rational (.prim .len)) (.comp (.rational (.prim .get)) q))
    ⟨fun u ↦ (s u).join (.many fun i ↦ c ⟨u,i⟩),
     fun u ↦ .tab (he u) fun i ↦ hc ⟨u,i⟩, (hs.add mt).add (.const 1),hb.max mw⟩⟩

def Routine (q : ICode) (d b : ℕ × ℕ → ℕ) :=
  ∀ (I : Input) (r : Fin I.U.count), I.chosen.card ≤ I.κ → I.heavy r → ∀ j : Fin (I.κ+1),
    Runs q (d I.param) (b I.param) I.size (I.request r j)
      (fun o ↦ ∃ L : I.Link, o = liftedPathOutput I.g L ∧ I.valid (I.U.C r) j L)

def work (d b : ℕ × ℕ → ℕ) (p : ℕ × ℕ) := d p + b p

variable {Ω : Type*} {E : Env Ω} {I : Ω → Input}

theorem roundingCycles_aux_directBranch (hs : E.src = fun u ↦ (I u).src) (silentE : ∀ u, E.oracle u = silent)
    (many : ∀ u, (I u).κ < (I u).chosen.card) :
    Solved E (fun u ↦ (I u).ok) := by
  have a : Act E (fun u ↦ (I u).src) := Act.arg E hs
  have h : SP E (fun u ↦ (I u).src) := (Run.arg E).congr fun u ↦ congrFun hs u
  exact ⟨_, Act.begin silentE (by rw [hs]; exact a) a.snd.snd.fst (fun _ ↦ Nat.one_pos)
    (roundingCycles_aux_directMask h many),fun u ↦ (I u).roundingCycles_aux_direct_correct (many u)⟩

theorem roundingCycles_aux_batchBranch {q : ICode} {d b : ℕ × ℕ → ℕ} (hq : Routine q d b)
    (hs : E.src = fun u ↦ (I u).src) (silentE : ∀ u, E.oracle u = silent)
    (few : ∀ u, (I u).chosen.card ≤ (I u).κ)
    (hN : ∀ u, ((I u).size+2)^degree (work d b) (I u).param ≤ E.N u)
    (hB : ∀ u B, E.pre u B →
      ((I u).size+(I u).src.width+2)^degree (work d b) (I u).param ≤ B) :
    Solved E (fun u ↦ (I u).ok) := by
  let r := fun u ↦ pick ((I u).roundingCycles_aux_heavy_exists (few u))
  have hr : ∀ u, (I u).heavy (r u) := fun u ↦ pick_spec _
  have a : Act E (fun u ↦ (I u).src) := Act.arg E hs
  have h : SP E (fun u ↦ (I u).src) := (Run.arg E).congr fun u ↦ congrFun hs u
  have ar := Act.begin silentE (by rw [hs]; exact a) a.snd.snd.fst (fun _ ↦ Nat.one_pos)
    (roundingCycles_aux_requests h (roundingCycles_aux_reference h few))
  choose t o run _ time bits ok using fun u j ↦ hq (I u) (r u) (few u) (hr u) j
  choose L he valid using ok
  have hl : Act E (fun u ↦ .vec ((I u).κ+1) fun j ↦ liftedPathOutput (I u).g (L u j)) := by
    refine roundingCycles_aux_mapCalls (q := q) ar ⟨fun i ↦ t i.1 i.2,fun i ↦ ?_,
      Small.base.mono fun i ↦ ?_,Small.budget fun i B hi ↦ ?_⟩
    · have call := run i.1 i.2
      rw [he] at call
      exact call
    · have ht := time i.1 i.2
      rw [one_mul] at ht
      exact ht.trans ((Nat.pow_le_pow_right (by omega)
        (show d (I i.1).param ≤ degree (work d b) (I i.1).param by unfold degree work; omega)).trans
        (hN i.1))
    · have hw := bits i.1 i.2
      rw [one_mul,Input.roundingCycles_aux_width] at hw
      exact hw.trans ((Nat.pow_le_pow_right (by omega)
        (show b (I i.1).param ≤ degree (work d b) (I i.1).param by unfold degree work; omega)).trans
        (hB i.1 B hi))
  refine roundingCycles_aux_after (a.pair hl) fun F hf sf ↦ ?_
  have aa := Act.arg F hf
  have tt : SP F (fun u ↦ .pair (I u).src
      (.vec ((I u).κ+1) fun j ↦ liftedPathOutput (I u).g (L u j))) :=
    (Run.arg F).congr fun u ↦ congrFun hf u
  have result := roundingCycles_aux_retainMask (I := I) (L := L) tt.fst (roundingCycles_aux_reference tt.fst few) tt.snd
  exact ⟨_,Act.begin sf (by rw [hf]; exact aa) aa.fst.snd.snd.fst (fun _ ↦ Nat.one_pos) result,
    fun u ↦ (I u).roundingCycles_aux_retained (hr u) _ (valid u)⟩

theorem roundingCycles_aux_program {q : ICode} {d b : ℕ × ℕ → ℕ} (hq : Routine q d b) :
    Solved (env (Input.roundingCycles_aux_words (work d b))) Input.ok := by
  let E := env (Input.roundingCycles_aux_words (work d b))
  have a : Act E Input.src := Act.arg E rfl
  have t : SP E Input.src := Run.arg E
  have ht : Act E (fun I ↦ .bit (decide (I.κ < I.chosen.card))) :=
    Act.begin (E := E) (fun _ ↦ rfl) a a.snd.snd.fst (fun _ ↦ Nat.one_pos)
      (t.fst.snd.lt (roundingCycles_aux_selected (I := id) t).card)
  apply roundingCycles_aux_Bounds.roundingCycles_aux_cases ht
  · exact roundingCycles_aux_directBranch (I := Subtype.val) rfl (fun _ ↦ rfl) (fun u ↦ u.2)
  · exact roundingCycles_aux_batchBranch (I := Subtype.val) hq rfl (fun _ ↦ rfl) (fun u ↦ le_of_not_gt u.2)
      (fun _ ↦ le_rfl) (fun _ _ h ↦ h)

end roundingCycles_aux_Rounding

/-- Lemma 8.2 (Rounding a list of cycles of bounded cost). For quotient-labelled cycles
of mass at least Ξ₂, return an arc set of cost at most Ξ₁a. After every deletion of at
most κ vertices it still contains a cycle of nonzero quotient gain. -/
theorem roundingCycles :
    ∃ (q : ICode) (time bits : ℕ × ℕ → ℕ), Computable time ∧ Computable bits ∧
    ∀ m κ : ℕ, 2 ≤ m → Wall.PackingGainsAfterDeletion.{0,0,0} m κ →
      let d := time (m,κ)
      let b := bits (m,κ)
      ∀ (Γ : Type) [AddCommGroup Γ] {n e k : ℕ} (g : Fin k ≃ Γ)
        (P : PricedGraph Γ n e) (a : Fractions 1) (U : CycleList P.D), k ≤ m →
        0 ≤ P.price.val → 0 < a.val 0 → Light P ⊥ (a.val 0) (Ξ₂ m κ) U →
        let input := Value.pair (.pricedGraph g P) (.pair (.fractions a) (cyclesInput U))
        Runs q d b (n+e+U.count) (packingInput m κ input) fun out ↦
          ∃ S : Finset (Fin e), out = .mask S ∧ (∑ j ∈ S, P.price.val j) ≤ Ξ₁ m κ * a.val 0 ∧
          ∀ X : Finset (Fin n), X.card ≤ κ →
            ∃ C : SimpleCycle P.D, C.gain ≠ 0 ∧ Disjoint C.verts X ∧ ∀ i ∈ C.arcs, i ∈ S := by
  obtain ⟨q,d,b,hd,hb,hq⟩ := disjointPathsForBatch
  have hr : roundingCycles_aux_Rounding.Routine q d b := fun I r h hh j ↦
    hq I.m I.κ I.two I.wall I.G I.g I.P (I.U.C r) I.a (I.intervals (I.U.C r) j) I.U I.v
      I.small I.cost I.pos (I.roundingCycles_aux_batch h hh j)
  obtain ⟨y,hy,ok⟩ := roundingCycles_aux_Rounding.roundingCycles_aux_program hr
  have hw : Computable (roundingCycles_aux_Rounding.work d b) := Primrec.nat_add.to_comp.comp hd hb
  obtain ⟨p,t,b',ht,hb',run⟩ := roundingCycles_aux_Bounds.roundingCycles_aux_finish hw hy
    (accept := roundingCycles_aux_Rounding.Input.ok) ok
  refine ⟨p,t,b',ht,hb',?_⟩
  intro m κ hm hw d' b'' Γ inst n e k g P a U hk hc ha hl
  exact run ⟨m,κ,n,e,k,Γ,inst,g,P,a,U,hm,hw,hk,hc,ha,hl⟩

namespace testForFixedSubgroup_aux_Test

open testForFixedSubgroup_aux_Rows Graphic.Grid Certificates

/- The potential inequalities are the dual of the rooted flow problem. Add
the bound on the dual objective as the first row. A separating multiplier
for this row gives the normalization of the primal flows. -/

structure Input where
  m : ℕ
  κ : ℕ
  n : ℕ
  e : ℕ
  k : ℕ
  G : Type
  add : AddCommGroup G
  g : Fin k ≃ G
  P : PricedGraph G n e
  a : Fractions 1
  H : AddSubgroup G
  L : AddSubgroup G
  cost : 0 ≤ P.price.val
  pos : 0 < a.val 0

attribute [instance] Input.add

namespace Input
variable (I : Input)

def size := I.n + I.e + I.k
def param := (I.m,I.κ)
def src := packingInput I.m I.κ (.pair (.pricedGraph I.g I.P) (.pair (.fractions I.a)
  (.pair (subgroupInput I.g I.H) (subgroupInput I.g I.L))))
def ok (out : Value) :=
  (∃ y : Fractions I.n, out = .pair (.bit true) (.fractions y) ∧
    Charges I.P (I.a.val 0) I.L (Ξ₂ I.m I.κ) y.val) ∨
  ∃ U : CycleList I.P.D, out = .pair (.bit false) (cyclesInput U) ∧
    Light I.P I.L (I.a.val 0) (Ξ₂ I.m I.κ) U

def d (i : Fin I.e) := I.P.price.val i / I.a.val 0
def R := rows I.g I.P.D I.d (Ξ₂ I.m I.κ) I.L
def den := factor I.P.price * (I.a.num 0).toNat

theorem testForFixedSubgroup_aux_a_pos : 0 < I.a.num 0 := by
  have h := I.pos
  have hd : 0 < (I.a.den 0 : ℚ) := by exact_mod_cast I.a.pos 0
  rw [Fractions.val,lt_div_iff₀ hd,zero_mul] at h
  exact_mod_cast h

theorem testForFixedSubgroup_aux_den_pos : 0 < I.den := Nat.mul_pos (positive _) (by have := I.testForFixedSubgroup_aux_a_pos; omega)
theorem testForFixedSubgroup_aux_cast_den : (I.den : ℚ) = (factor I.P.price : ℚ) * (I.a.num 0 : ℚ) := by
  rw [den,Nat.cast_mul,← Int.cast_natCast (I.a.num 0).toNat,Int.toNat_of_nonneg I.testForFixedSubgroup_aux_a_pos.le]

def Integral (r : ℚ) := ∃ z : ℤ, (z : ℚ) = (I.den : ℚ) * r

theorem testForFixedSubgroup_aux_d_int (a : Fin I.e) : I.Integral (I.d a) := by
  refine ⟨clearVec I.P.price a * (I.a.den 0 : ℤ),?_⟩
  have he : (clearVec I.P.price a : ℚ) = factor I.P.price * I.P.price.val a :=
    congrFun (cleared I.P.price) a
  have ha : (I.a.num 0 : ℚ) ≠ 0 := by exact_mod_cast I.testForFixedSubgroup_aux_a_pos.ne'
  have hd : (I.a.den 0 : ℚ) ≠ 0 := by exact_mod_cast (I.a.pos 0).ne'
  rw [Int.cast_mul,Int.cast_natCast,he,I.testForFixedSubgroup_aux_cast_den,d]
  change _ = _ * (_ / ((I.a.num 0 : ℚ) / I.a.den 0))
  field_simp

theorem testForFixedSubgroup_aux_rhs_int (i : Fin (count I.n I.e I.k)) : I.Integral (I.R i).2 := by
  have hz : I.Integral 0 := ⟨0,by simp⟩
  have hn : I.Integral (-1) := ⟨-(I.den : ℤ),by simp⟩
  revert i
  simp only [R,rows,Fin.forall_fin_add,Fin.append_left,Fin.append_right,
    flat,relax,forall_const]
  refine ⟨⟨(I.den : ℤ) * Ξ₂ I.m I.κ,by simp⟩,fun _ ↦ hz,fun _ ↦ hz,?_,fun i ↦ I.testForFixedSubgroup_aux_d_int _⟩
  intro i
  unfold outside
  split
  · exact hz
  · exact hn

def Coeff (r : ℚ) := ∃ z : ℤ, (z : ℚ) = r ∧ z.natAbs.size ≤ 2

theorem testForFixedSubgroup_aux_coeff (i : Fin (count I.n I.e I.k)) (j : Fin (dim I.n I.k)) :
    Coeff ((I.R i).1 j) := by
  have hz : Coeff 0 := ⟨0,by simp,by decide⟩
  have hp : Coeff 1 := ⟨1,by simp,by decide⟩
  have hn : Coeff (-1) := ⟨-1,by simp,by decide⟩
  have ht : Coeff (-2) := ⟨-2,by norm_num,by decide⟩
  revert i
  simp only [R,rows,Fin.forall_fin_add,Fin.append_left,Fin.append_right,flat,relax,
    total,unit,Pi.neg_apply,Pi.sub_apply,forall_const]
  refine ⟨?_,?_,?_,?_,?_⟩
  · split <;> assumption
  · intro v; split <;> simp [hn,hz]
  · intro v; split <;> assumption
  · intro v
    unfold outside
    split
    · exact hz
    · simp only [Pi.neg_apply,unit]; split <;> simp [hz,hn]
  · intro v
    split_ifs <;> norm_num <;> assumption

def A : Mat ℤ (count I.n I.e I.k) (dim I.n I.k) :=
  Matrix.of fun i j ↦ (I.testForFixedSubgroup_aux_coeff i j).choose
def rhs : Fractions (count I.n I.e I.k) :=
  ⟨fun i ↦ (I.testForFixedSubgroup_aux_rhs_int i).choose,fun _ ↦ I.den,fun _ ↦ I.testForFixedSubgroup_aux_den_pos⟩
def obj : Fractions (dim I.n I.k) := ⟨0,fun _ ↦ 1,fun _ ↦ Nat.one_pos⟩

theorem testForFixedSubgroup_aux_entry (i j) : overQ I.A i j = (I.R i).1 j := (I.testForFixedSubgroup_aux_coeff i j).choose_spec.1
theorem testForFixedSubgroup_aux_right (i) : I.rhs.val i = (I.R i).2 := by
  have hd : (I.den : ℚ) ≠ 0 := by exact_mod_cast I.testForFixedSubgroup_aux_den_pos.ne'
  change ((I.testForFixedSubgroup_aux_rhs_int i).choose : ℚ) / I.den = _
  rw [(I.testForFixedSubgroup_aux_rhs_int i).choose_spec,mul_comm,mul_div_cancel_right₀ _ hd]

theorem testForFixedSubgroup_aux_words : Time (roundingCycles_aux_Bounds.dim size param (fun _ ↦ 0))
    (fun I ↦ I.src.words) := by
  let N := roundingCycles_aux_Bounds.dim size param (fun _ ↦ 0)
  have h : Time N size := Small.base.mono fun u ↦ le_trans (Nat.le_add_right _ 2)
    (roundingCycles_aux_Bounds.roundingCycles_aux_large _ _ _).1
  have t : Time N (fun u ↦ u.m + u.κ) := Small.base.mono fun u ↦
    (roundingCycles_aux_Bounds.roundingCycles_aux_large (fun _ ↦ 0) (u.param) (u.size)).2
  have hn : Time N n := h.mono fun u ↦ by unfold size; omega
  have he : Time N e := h.mono fun u ↦ by unfold size; omega
  have hk : Time N k := h.mono fun u ↦ by unfold size; omega
  have mask (L : ∀ u : Input, AddSubgroup u.G) :
      Time N (fun u ↦ (subgroupInput u.g (L u)).words) := by
    simp only [subgroupInput,Value.mask_words]
    exact (hk.add hk).add (.const 1)
  open roundingCycles_aux_Bounds in
    exact WordCost.pair (WordCost.pair ((t.mono fun _ ↦ Nat.le_add_right ..).add (.const 1))
      ((t.mono fun _ ↦ Nat.le_add_left ..).add (.const 1)))
      (WordCost.pair (roundingCycles_aux_graph hn he hk)
        (WordCost.pair (WordCost.fractions (.const 1)) (WordCost.pair (mask H) (mask L))))

end Input

variable {Ω : Type*} {E : Env Ω} {k : Ω → ℕ} {G : Ω → Type}
    [∀ u, AddCommGroup (G u)] {g : ∀ u, Fin (k u) ≃ G u}

theorem testForFixedSubgroup_aux_table (ht : SP E (fun u ↦ .fixedTable (g u))) :
    SP E (fun u ↦ .group (g u)) := by
  let R := fun u i ↦ (g u).symm (g u i + g u i) = i
  have hex : ∀ u, ∃ i, R u i := fun u ↦ ⟨(g u).symm 0, by simp [R]⟩
  refine ((ht.len.selectIndex (R := R) hex ?_).both ht).congr ?_
  · intro D l hi
    have row := (ht.pull l).get (i := fun i ↦ i.2) hi
    exact (row.get (i := fun i ↦ i.2) hi).eqFin hi
  · intro u
    have h : R u (Machine.pick (hex u)) := pick_spec _
    have h0 : g u (Machine.pick (hex u)) = 0 := by simpa [R, Equiv.symm_apply_eq] using h
    have hi : Machine.pick (hex u) = (g u).symm 0 := by rw [← h0, Equiv.symm_apply_apply]
    rw [hi]
    rfl

variable {I : Ω → Input}

theorem testForFixedSubgroup_aux_prices (h : SP E (fun u ↦ (I u).src)) : SP E (fun u ↦ .rats (I u).d) := by
  have hc := h.snd.fst.snd.snd.fst.fractionValues
  have ha := h.snd.snd.fst.fractionValues.entry (j := fun _ ↦ (0 : Fin 1)) (Run.zero E)
  exact hc.len.vector fun _ l i ↦ ((hc.pull l).entry i).divQ (ha.pull l)
    (fun t ↦ (I t.1).pos.ne')

theorem testForFixedSubgroup_aux_lp (h : SP E (fun u ↦ (I u).src)) :
    SP E (fun u ↦ lpInput (I u).A (I u).rhs (I u).obj 2) := by
  have g := h.snd.fst
  have t := testForFixedSubgroup_aux_table g.snd.snd.snd.fst
  have hn := g.fst
  have hn' := hn.testForFixedSubgroup_aux_tollDim t.snd.len
  have hk := h.fst.snd.add (Run.one E)
  have hj := (h.fst.fst.mul h.fst.snd).add (Run.one E)
  have hb : SP E (fun u ↦ .idx (Ξ₂ (I u).m (I u).κ)) :=
    (((hk.mul hk).mul hj).mul (((hj.mul hj).add (Run.one E)).add (Run.one E))).congr
      fun _ ↦ by simp only [Ξ₂,batchMass,batchSize,pow_two]
  have hr : SP E (fun u ↦ .testForFixedSubgroup_aux_inequalities (I u).R) :=
    Run.testForFixedSubgroup_aux_tollRows hn t g.snd.fst.fst g.snd.fst.snd g.snd.snd.snd.snd
      (testForFixedSubgroup_aux_prices h) h.snd.snd.snd.snd hb
  have hm : SP E (fun u ↦ .integerMatrix (I u).A) := by
    refine hr.len.vec fun _ l hi ↦ ?_
    refine ((hr.pull l).get (i := fun i ↦ i.2) hi).fst.congr fun i ↦ congrArg Value.rats ?_
    exact funext fun j ↦ ((I i.1).testForFixedSubgroup_aux_entry i.2 j).symm
  have hd : SP E (fun u ↦ .rat (I u).den) :=
    ((factors g.snd.snd.fst).mulQ (h.snd.snd.fst.fst.entry
      (j := fun _ ↦ (0 : Fin 1)) (Run.zero E))).congr fun u ↦ by rw [(I u).testForFixedSubgroup_aux_cast_den]
  have hnumer : SP E (fun u ↦ .integerVector (I u).rhs.num) := by
    refine hr.len.vector fun _ l hi ↦ ?_
    refine ((hd.pull l).mulQ ((hr.pull l).get (i := fun i ↦ i.2) hi).snd).congr fun i ↦ ?_
    exact congrArg Value.rat ((I i.1).testForFixedSubgroup_aux_rhs_int i.2).choose_spec.symm
  have hz : SP E (fun u ↦ .fractions (I u).obj) :=
    hn'.zeroHeights.both
      (hn'.vector fun F _ _ ↦ (Run.oneQ F).congr fun _ ↦ by simp [Input.obj])
  exact (Run.const E 2).both (hm.both ((hnumer.both
    (hr.len.vector fun _ l _ ↦ hd.pull l)).both hz))

open testForFixedSubgroup_aux_QuotientTest RationalWalks

def Multiple (B : ℚ) (x : ℚ) := ∃ z : ℤ, (z : ℚ) = B * x

theorem testForFixedSubgroup_aux_zero_multiple (B : ℚ) : Multiple B 0 := ⟨0,by simp⟩

theorem testForFixedSubgroup_aux_piece_multiple {V G : Type} {e : ℕ} (D : GainMultidigraph V (Fin e) G)
    {B : ℚ} {x : Fin e → ℚ} (h : ∀ i, Multiple B (x i)) :
    Multiple B (cyclePiece D x).weight := by
  unfold cyclePiece
  split
  · exact h _
  · exact testForFixedSubgroup_aux_zero_multiple B

theorem testForFixedSubgroup_aux_iter_multiple {V G : Type} {e : ℕ} (D : GainMultidigraph V (Fin e) G)
    {B : ℚ} {x : Fin e → ℚ} (h : ∀ i, Multiple B (x i)) (r : ℕ) (i : Fin e) :
    Multiple B ((RationalWalks.next D)^[r] x i) := by
  induction r generalizing i with
  | zero => exact h _
  | succ r ih =>
    rw [Function.iterate_succ_apply',RationalWalks.next,Piece.flow]
    split
    · obtain ⟨a,ha⟩ := ih i
      obtain ⟨b,hb⟩ := testForFixedSubgroup_aux_piece_multiple D ih
      exact ⟨a-b,by rw [Int.cast_sub,ha,hb,mul_sub]⟩
    · rw [sub_zero]; exact ih _

namespace Input

variable (J : Input) (Y : Fractions (count J.n J.e J.k))
abbrev cert := Certificate J.R Y.val
def scale := (factor Y : ℚ) * beta Y.val
def flow := normalized J.g J.L Y.val
def slots := (selected J.g J.P.D J.d (J.flow Y)).card
def part := item J.g J.P.D J.d J.L (J.flow Y)

theorem testForFixedSubgroup_aux_scale_pos (h : J.cert Y) : 0 < J.scale Y := mul_pos (posQ _) h.testForFixedSubgroup_aux_positive

theorem testForFixedSubgroup_aux_scale_int : ∃ z : ℤ, (z : ℚ) = J.scale Y :=
  ⟨clearVec Y ((0:Fin 1).castAdd _), congrFun (cleared Y) _⟩

theorem testForFixedSubgroup_aux_multiple (h : J.cert Y) (u : Fin J.n) (i : Arc J.e J.k) :
    Multiple (J.scale Y) (J.flow Y u i) := by
  have hb : beta Y.val ≠ 0 := h.testForFixedSubgroup_aux_positive.ne'
  have he : (J.scale Y) * J.flow Y u i = factor Y * raw J.g J.L Y.val u i := by
    unfold scale flow normalized
    field_simp
  unfold Multiple
  rw [he]
  clear he
  have hi (j) : ∃ z : ℤ, (z : ℚ) = factor Y * Y.val j :=
    ⟨clearVec Y j,congrFun (cleared Y) j⟩
  revert i
  rw [forall_join]
  constructor
  · intro j
    simp only [raw,join_left]
    split
    · exact ⟨0,by simp⟩
    · exact hi _
  · intro a j
    simp only [raw,join_right,flat_pack]
    exact hi _

theorem testForFixedSubgroup_aux_part_multiple (h : J.cert Y) (i : Fin (J.slots Y)) :
    Multiple (J.scale Y) (J.part Y i).weight :=
  testForFixedSubgroup_aux_piece_multiple _ (testForFixedSubgroup_aux_iter_multiple _ (J.testForFixedSubgroup_aux_multiple Y h _) _)

def chosenInput (h : J.cert Y) (C : Fin (J.slots Y) → SimpleCycle J.P.D) :
    CycleList J.P.D :=
  ⟨J.slots Y,C,⟨fun i ↦ (J.testForFixedSubgroup_aux_part_multiple Y h i).choose,
    fun _ ↦ (J.testForFixedSubgroup_aux_scale_int Y).choose.toNat,fun _ ↦ by
      have hp := J.testForFixedSubgroup_aux_scale_pos Y h
      rw [← (J.testForFixedSubgroup_aux_scale_int Y).choose_spec] at hp
      have : 0 < (J.testForFixedSubgroup_aux_scale_int Y).choose := by exact_mod_cast hp
      omega⟩⟩

theorem testForFixedSubgroup_aux_as_nat (h : J.cert Y) :
    ((J.testForFixedSubgroup_aux_scale_int Y).choose.toNat : ℚ) = J.scale Y := by
  have hp := J.testForFixedSubgroup_aux_scale_pos Y h
  rw [← (J.testForFixedSubgroup_aux_scale_int Y).choose_spec] at hp
  have : 0 < (J.testForFixedSubgroup_aux_scale_int Y).choose := by exact_mod_cast hp
  rw [← Int.cast_natCast,Int.toNat_of_nonneg this.le]
  exact (J.testForFixedSubgroup_aux_scale_int Y).choose_spec

theorem testForFixedSubgroup_aux_mass_val (h : J.cert Y) (C : Fin (J.slots Y) → SimpleCycle J.P.D) (i) :
    (J.chosenInput Y h C).mass.val i = (J.part Y i).weight := by
  change ((J.testForFixedSubgroup_aux_part_multiple Y h i).choose : ℚ) / (J.testForFixedSubgroup_aux_scale_int Y).choose.toNat = _
  rw [(J.testForFixedSubgroup_aux_part_multiple Y h i).choose_spec,
    J.testForFixedSubgroup_aux_as_nat Y h,mul_comm,mul_div_cancel_right₀ _
    (J.testForFixedSubgroup_aux_scale_pos Y h).ne']

theorem testForFixedSubgroup_aux_list_correct (h : J.cert Y) :
    ∃ C : Fin (J.slots Y) → SimpleCycle J.P.D, (∀ i, (C i).arcs = (J.part Y i).ids) ∧
      Light J.P J.L (J.a.val 0) (Ξ₂ J.m J.κ) (J.chosenInput Y h C) := by
  obtain ⟨C,hc,hf⟩ := h.testForFixedSubgroup_aux_mass.testForFixedSubgroup_aux_family (fun i ↦ div_nonneg (J.cost i) J.pos.le)
  refine ⟨C,hc,fun i ↦ ⟨hf.outside i,?_,(J.testForFixedSubgroup_aux_mass_val Y h C i).symm ▸ hf.pos i⟩,?_,?_⟩
  · have hh : ((C i).arcs.map J.d).sum < 1 := hf.cheap i
    have eq (l : List (Fin J.e)) :
        (l.map J.d).sum = (l.map J.P.price.val).sum / J.a.val 0 := by
      induction l with
      | nil => simp
      | cons a l ih => rw [List.map_cons,List.sum_cons,ih,List.map_cons,List.sum_cons,add_div]; rfl
    rw [eq,div_lt_one J.pos] at hh
    exact hh
  · simp only [J.testForFixedSubgroup_aux_mass_val Y h C]
    exact hf.large
  · intro v
    rw [Finset.sum_filter]
    simp only [J.testForFixedSubgroup_aux_mass_val Y h C]
    exact hf.capacity v

def lengths (X : Fractions (dim J.n J.k)) : Fractions J.n :=
  ⟨front X.num,front X.den,fun _ ↦ X.pos _⟩

theorem testForFixedSubgroup_aux_lp_cases {out : Value} (h : LPReply J.A J.rhs.val J.obj.val out) :
    ∃ (p : Prop) (w : Value), out = .pair (.pair (.bit (decide p)) (.bit (decide p))) w ∧
      (p → ∃ X : Fractions (dim J.n J.k), ∃ z : Value, w = .pair (.fractions X) z ∧
        Charges J.P (J.a.val 0) J.L (Ξ₂ J.m J.κ) (J.lengths X).val) ∧
      (¬p → ∃ y : Fractions (count J.n J.e J.k), w = .fractions y ∧ J.cert y) := by
  rcases h with ⟨y,he,hp,ht,hs⟩ | ⟨x,d,_,_,_,hd⟩ | ⟨x,y,he,hx,_⟩
  · refine ⟨False,_,by simpa using he,fun h ↦ h.elim,fun _ ↦ ⟨y,rfl,hp,?_,?_⟩⟩
    · intro w
      have hm : ∀ i, (J.R i).1 = overQ J.A i := fun i ↦ funext fun j ↦ (J.testForFixedSubgroup_aux_entry i j).symm
      simp only [hm]
      change y.val ⬝ᵥ overQ J.A *ᵥ w = 0
      rw [dotProduct_mulVec,← mulVec_transpose,ht,zero_dotProduct]
    · rw [dotProduct_comm] at hs
      simpa only [dotProduct,J.testForFixedSubgroup_aux_right] using hs
  · have hz : J.obj.val = 0 := by ext; simp [obj,Fractions.val]
    simp [hz] at hd
  · have hh : Holds J.R x.val := by
      intro i
      rw [show (J.R i).1 = overQ J.A i from funext fun j ↦ (J.testForFixedSubgroup_aux_entry i j).symm,
        ← J.testForFixedSubgroup_aux_right]
      exact hx i
    obtain ⟨hb,hp⟩ := (testForFixedSubgroup_aux_rows_iff _ _ _ _ _ _).mp hh
    exact ⟨True,_,by simpa using he,fun _ ↦ ⟨x,_,rfl,hb,hp.testForFixedSubgroup_aux_walk⟩,fun h ↦ (h trivial).elim⟩

end Input

open roundingCycles_aux_Bounds (Solved)

theorem testForFixedSubgroup_aux_lengths_program {w : Ω → Value} (silentE : ∀ u, E.oracle u = silent)
    (src : E.src = fun u ↦ .pair (I u).src (w u))
    (h : ∀ u, ∃ X : Fractions (testForFixedSubgroup_aux_Rows.dim (I u).n (I u).k),
      ∃ z : Value, w u = .pair (.fractions X) z ∧
        Charges (I u).P ((I u).a.val 0) (I u).L (Ξ₂ (I u).m (I u).κ) ((I u).lengths X).val) :
    Solved E (fun u ↦ (I u).ok) := by
  choose X z he ht using h
  have a := Act.arg E src
  have t : SP E (fun u ↦ .pair (I u).src (w u)) := (Run.arg E).congr fun u ↦ congrFun src u
  have hx : SP E (fun u ↦ .fractions (X u)) := (t.snd.congr he).fst
  have hn := t.fst.snd.fst.fst
  refine ⟨fun u ↦ .pair (.bit true) (.fractions ((I u).lengths (X u))),
    Act.begin silentE (by rw [src]; exact a) a.fst.snd.snd.fst (fun _ ↦ Nat.one_pos) ?_,
    fun u ↦ .inl ⟨_,rfl,ht u⟩⟩
  exact (Run.yes E).both ((hn.vector fun _ l hi ↦
    (hx.fst.pull l).entry (j := fun i : Steps (fun u ↦ (I u).n) ↦ yIdx (I i.1).k i.2) hi).both
    (hn.vector fun _ l hi ↦ (hx.snd.pull l).entry (j := fun i : Steps (fun u ↦ (I u).n) ↦ yIdx (I i.1).k i.2) hi))

theorem testForFixedSubgroup_aux_cycles_program {w : Ω → Value} (silentE : ∀ u, E.oracle u = silent)
    (src : E.src = fun u ↦ .pair (I u).src (w u))
    (h : ∀ u, ∃ Y : Fractions (count (I u).n (I u).e (I u).k),
      w u = .fractions Y ∧ (I u).cert Y) : Solved E (fun u ↦ (I u).ok) := by
  choose Y he hc using h
  choose C hC hU using fun u ↦ (I u).testForFixedSubgroup_aux_list_correct (Y u) (hc u)
  let U := fun u ↦ (I u).chosenInput (Y u) (hc u) (C u)
  have a := Act.arg E src
  have t : SP E (fun u ↦ .pair (I u).src (w u)) := (Run.arg E).congr fun u ↦ congrFun src u
  have hy : SP E (fun u ↦ .fractions (Y u)) := t.snd.congr he
  have g := t.fst.snd.fst
  have ht := testForFixedSubgroup_aux_table g.snd.snd.snd.fst
  have hl := t.fst.snd.snd.snd.snd
  have hx := Run.testForFixedSubgroup_aux_normalizedArcs
    (Y := fun u ↦ (Y u).val) (e := fun u ↦ (I u).e)
    g.fst g.snd.fst.fst.len ht.snd.len hl hy.fractionValues (fun u ↦ (hc u).testForFixedSubgroup_aux_positive)
  have hp : SP E (fun u ↦ .vec ((I u).slots (Y u)) fun j ↦
      .cyclePiece ((I u).part (Y u) j)) :=
    Run.testForFixedSubgroup_aux_listItems (b := fun u ↦ Ξ₂ (I u).m (I u).κ)
      (D := fun u ↦ (I u).P.D) ht g.snd.fst.fst g.snd.fst.snd g.snd.snd.snd.snd
      (testForFixedSubgroup_aux_prices t.fst) hl hx (fun u ↦ (hc u).testForFixedSubgroup_aux_mass)
  have hd : SP E (fun u ↦ .rat ((I u).scale (Y u))) :=
    (factors hy).mulQ (Run.testForFixedSubgroup_aux_budgetPrice
      (n := fun u ↦ (I u).n) (e := fun u ↦ (I u).e) (q := fun u ↦ (I u).k) hy.fractionValues)
  refine ⟨fun u ↦ .pair (.bit false) (cyclesInput (U u)),
    Act.begin silentE (by rw [src]; exact a) a.fst.snd.snd.fst (fun _ ↦ Nat.one_pos) ?_,
    fun u ↦ .inr ⟨_,rfl,hU u⟩⟩
  refine (Run.no E).both ((hp.len.vec fun _ l hi ↦ ?_).both
    ((hp.len.vector fun _ l hi ↦ ?_).both (hp.len.vector fun _ l _ ↦ ?_)))
  · refine ((hp.pull l).get (i := fun i ↦ i.2) hi).fst.congr fun i ↦ ?_
    exact congrArg Value.pathIds (hC i.1 i.2).symm
  · refine ((hd.pull l).mulQ ((hp.pull l).get (i := fun i ↦ i.2) hi).snd).congr fun i ↦ ?_
    exact congrArg Value.rat ((I i.1).testForFixedSubgroup_aux_part_multiple (Y i.1) (hc i.1) i.2).choose_spec.symm
  · exact (hd.pull l).congr fun i ↦ congrArg Value.rat ((I i.1).testForFixedSubgroup_aux_as_nat (Y i.1) (hc i.1)).symm

theorem testForFixedSubgroup_aux_program : Solved (roundingCycles_aux_Bounds.env Input.testForFixedSubgroup_aux_words) Input.ok := by
  let E := roundingCycles_aux_Bounds.env Input.testForFixedSubgroup_aux_words
  have a : Act E Input.src := Act.arg E rfl
  have t : SP E Input.src := Run.arg E
  have h := testForFixedSubgroup_aux_lp (I := id) t
  have data := Act.begin (E := E) (fun _ ↦ rfl) a a.snd.snd.fst (fun _ ↦ Nat.one_pos) h
  obtain ⟨q,d,b,hq⟩ := linearProgramming
  let sz := fun J : Input ↦ count J.n J.e J.k + testForFixedSubgroup_aux_Rows.dim J.n J.k + 2
  have ht : Time E.N sz := ((h.snd.fst.len.idx_time.add
    h.snd.snd.snd.fst.len.idx_time).add (.const 2))
  choose c o run _ time bits rep using fun J : Input ↦
    hq _ _ 2 J.A J.rhs J.obj (fun i j ↦ (J.testForFixedSubgroup_aux_coeff i j).choose_spec.2)
  obtain ⟨r,hr⟩ := data
  have output : Act E o := by
    refine ⟨_,hr.comp (q := q) ⟨c,run,?_,?_⟩⟩
    · exact ((ht.add (.const 2)).pow d).mono fun J ↦ by simpa only [one_mul] using time J
    · exact ((((Small.of_time ht).add hr.out.2).add (.const 2)).pow b).mono fun J ↦ by
        simpa only [one_mul,sz,id_eq] using bits J
  choose C w he hy hn using fun J : Input ↦ J.testForFixedSubgroup_aux_lp_cases (rep J)
  have resp : Act E (fun u ↦ .pair (.pair (.bit (decide (C u))) (.bit (decide (C u)))) (w u)) :=
    funext he ▸ output
  apply roundingCycles_aux_Bounds.roundingCycles_aux_after (a.pair resp)
  intro F hf hs
  have arg := Act.arg F hf
  apply roundingCycles_aux_Bounds.roundingCycles_aux_cases arg.snd.fst.fst
  · have a' := Act.arg (F.on C) (a := fun u : {u // C u} ↦ u.1.src)
      (b' := fun u : {u // C u} ↦ Value.pair (.pair (.bit (decide (C u.1))) (.bit (decide (C u.1)))) (w u.1))
      (funext fun u : {u // C u} ↦ congrFun hf u.1)
    exact roundingCycles_aux_Bounds.roundingCycles_aux_after (a'.fst.pair a'.snd.snd) fun _ hx s ↦
      testForFixedSubgroup_aux_lengths_program (I := Subtype.val) s hx (fun u ↦ hy u.1 u.2)
  · have a' := Act.arg (F.on fun u ↦ ¬C u) (a := fun u : {u // ¬C u} ↦ u.1.src)
      (b' := fun u : {u // ¬C u} ↦ Value.pair (.pair (.bit (decide (C u.1))) (.bit (decide (C u.1)))) (w u.1))
      (funext fun u : {u // ¬C u} ↦ congrFun hf u.1)
    exact roundingCycles_aux_Bounds.roundingCycles_aux_after (a'.fst.pair a'.snd.snd) fun _ hx s ↦
      testForFixedSubgroup_aux_cycles_program (I := Subtype.val) s hx (fun u ↦ hn u.1 u.2)

end testForFixedSubgroup_aux_Test

/-- Claim 8.A (Test for a fixed subgroup). Under the hypotheses of Theorem 8.1 fix a maximal
proper subgroup containing H. Test this subgroup alone, returning either valid lengths
or the mass list for Γ = G/L. -/
theorem testForFixedSubgroup :
    ∃ (q : ICode) (time bits : ℕ × ℕ → ℕ), Computable time ∧ Computable bits ∧
    ∀ m κ : ℕ, 2 ≤ m → Wall.PackingGainsAfterDeletion.{0,0,0} m κ →
      let d := time (m,κ)
      let b := bits (m,κ)
      ∀ (G : Type) [AddCommGroup G] {n e k : ℕ} (g : Fin k ≃ G)
        (P : PricedGraph G n e) (a : Fractions 1) (H L : AddSubgroup G), k ≤ m →
        H ≤ L → IsCoatom L → 0 ≤ P.price.val → 0 < a.val 0 →
        let input := Value.pair (.pricedGraph g P) (.pair (.fractions a)
          (.pair (subgroupInput g H) (subgroupInput g L)))
        Runs q d b (n+e+k) (packingInput m κ input) fun out ↦
          (∃ y : Fractions n, out = .pair (.bit true) (.fractions y) ∧
            Charges P (a.val 0) L (Ξ₂ m κ) y.val) ∨
          ∃ U : CycleList P.D, out = .pair (.bit false) (cyclesInput U) ∧
            Light P L (a.val 0) (Ξ₂ m κ) U := by
  obtain ⟨y,hy,ok⟩ := testForFixedSubgroup_aux_Test.testForFixedSubgroup_aux_program
  obtain ⟨p,d,b,hd,hb,run⟩ := roundingCycles_aux_Bounds.roundingCycles_aux_finish (Computable.const 0)
    hy (accept := testForFixedSubgroup_aux_Test.Input.ok) ok
  refine ⟨p,d,b,hd,hb,?_⟩
  intro m κ _ _ d' b' G inst n e k g P a H L _ _ _ hc ha
  exact run ⟨m,κ,n,e,k,G,inst,g,P,a,H,L,hc,ha⟩

end GroupOptimization.GroupConstrainedIP
