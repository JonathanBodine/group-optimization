import GroupOptimization.GroupConstrainedIP.Lemmas.PackingsAndVertexLengths

/-! # A free threshold in the vertex-length LP

Adapt the fixed subgroup test of Paper II. The budget is passed directly
in the first index of the input, with no packing theorem parameter.
The lifted circulation decomposition and the LP routines are unchanged.
-/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.ScaleLP

open Polyhedra Matrix IP GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical
open GainGraphs NetworkOpt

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
    Charges I.P (I.a.val 0) I.L I.m y.val) ∨
  ∃ U : CycleList I.P.D, out = .pair (.bit false) (cyclesInput U) ∧
    Light I.P I.L (I.a.val 0) I.m U

def d (i : Fin I.e) := I.P.price.val i / I.a.val 0
def R := rows I.g I.P.D I.d I.m I.L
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
  refine ⟨⟨(I.den : ℤ) * I.m,by simp⟩,fun _ ↦ hz,fun _ ↦ hz,?_,fun i ↦ I.testForFixedSubgroup_aux_d_int _⟩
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
  have hb : SP E (fun u ↦ .idx (I u).m) := h.fst.fst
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
      Light J.P J.L (J.a.val 0) J.m (J.chosenInput Y h C) := by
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
        Charges J.P (J.a.val 0) J.L J.m (J.lengths X).val) ∧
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
        Charges (I u).P ((I u).a.val 0) (I u).L ((I u).m) ((I u).lengths X).val) :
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
    Run.testForFixedSubgroup_aux_listItems (b := fun u ↦ (I u).m)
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

end GroupOptimization.GeneralDeltaIP.AstraWalks.ScaleLP
