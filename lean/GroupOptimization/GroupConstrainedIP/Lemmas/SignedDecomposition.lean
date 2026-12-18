import GroupOptimization.GroupConstrainedIP.Programs.InputSize
import GroupOptimization.Tape.Machine
import GroupOptimization.Tape.Input
import GroupOptimization.Tape.Output
import GroupOptimization.TU.TreePathRecognition
import GroupOptimization.GroupConstrainedIP.Lemmas.Signing.SignRun
import GroupOptimization.GroupConstrainedIP.Lemmas.Restore.Project

noncomputable section

/-! ## Unsigned recognition

The support phase records a tree and the endpoints of each path on tape 2.
Read that tape before the sign phase, which could reject a valid family of
undirected paths. -/

namespace GroupOptimization.TreePaths

open IntegerTape
open private Capped Capped.seq Capped.weaken Capped.branch emitEndpointArray
  emitEndpointArray_spec ArrayAt nat_ratSize from GroupOptimization.TU.TreePathRecognition

variable {r s : ℕ}

/-- The row count prefixes successful answers, so even success on an
empty rectangle is distinguishable from rejection. -/
def supportAnswer (T : TreeEdges r) (P : ColumnPairs r s) : Output :=
  ([], (r : ℚ) :: endpoints T P)

private def graphRealization_aux_header : Program :=
  .seq (.op (.base (.emitRat 0))) <|
  .seq (.op (.base (.copy 3 0))) <|
  .seq (.op (.base (.ratMove 0 .right))) <|
  .seq (.op (.base (.field .add 3 3 0))) <|
      .op (.base (.field .add 3 3 3))

private def graphRealization_aux_emit : Program :=
  .branch (.seq graphRealization_aux_header (emitEndpointArray 3 2)) .skip

private def graphRealization_aux_cap (r s : ℕ) := 2*(r+s)+3

private theorem graphRealization_aux_fits {n : ℕ} (h : n ≤ 2*(r+s)) :
    RationalTape.ratSize (n : ℚ) ≤ graphRealization_aux_cap r s := by
  rw [nat_ratSize]
  have := Nat.size_le_self n
  unfold graphRealization_aux_cap
  omega

private theorem graphRealization_aux_emit_yes (M : Polyhedra.Mat ℤ r s) (T : TreeEdges r) (P : ColumnPairs r s) :
    ∃ z, Capped graphRealization_aux_emit (boundary M true (endpoints T P)) (graphRealization_aux_cap r s) (16*(r+s)+20) z ∧
      z.result = supportAnswer T P := by
  let xs := endpoints T P
  let b := graphRealization_aux_cap r s
  let st := boundary M true xs
  let a := { st with outputRev := [(r : ℚ)] }
  let c := a.putRat 3 (r : ℚ)
  let d := { c with rat := Function.update c.rat 0 ((c.rat 0).move .right) }
  let e := d.putRat 3 ((r+s : ℕ) : ℚ)
  let f := e.putRat 3 ((2*(r+s) : ℕ) : ℚ)
  have fit : RationalTape.ratSize (r : ℚ) ≤ b := graphRealization_aux_fits (by omega)
  have ha : Capped (.op (.base (.emitRat 0))) st b 1 a := by
    refine ⟨[.base (.store r)],.next rfl (.refl ..),le_rfl,?_⟩
    simpa [WritesFit, Event.rationals, RationalTape.Event.rational] using fit
  have hc : Capped (.op (.base (.copy 3 0))) a b 1 c := by
    refine ⟨[.base (.store r)],.next rfl (.refl ..),le_rfl,?_⟩
    simpa [WritesFit, Event.rationals, RationalTape.Event.rational] using fit
  have hd : Capped (.op (.base (.ratMove 0 .right))) c b 1 d := by
    refine ⟨[.base .tick], .next rfl (.refl ..),le_rfl,?_⟩
    simp [WritesFit,Event.rationals,RationalTape.Event.rational]
  have he : Capped (.op (.base (.field .add 3 3 0))) d b 1 e := by
    refine ⟨[.base (.field .add ((r+s : ℕ) : ℚ))], .next ?_ (.refl ..),le_rfl,?_⟩
    · unfold e
      rw [Nat.cast_add]
      rfl
    · simpa only [WritesFit, List.mem_singleton, forall_eq, Event.rationals,
        RationalTape.Event.rational, Option.toList_some] using
          (graphRealization_aux_fits (n := r+s) (r := r) (s := s) (by omega))
  have hf : Capped (.op (.base (.field .add 3 3 3))) e b 1 f := by
    refine ⟨[.base (.field .add ((2*(r+s) : ℕ) : ℚ))], .next ?_ (.refl ..),le_rfl,?_⟩
    · unfold f
      rw [two_mul,Nat.cast_add]
      rfl
    · simpa only [WritesFit, List.mem_singleton, forall_eq, Event.rationals,
        RationalTape.Event.rational, Option.toList_some] using
          (graphRealization_aux_fits (n := 2*(r+s)) (r := r) (s := s) le_rfl)
  have len : xs.length = 2*(r+s) := by
    simp only [xs,endpoints,List.length_append,idArray,List.length_ofFn]
    omega
  have data : ArrayAt f 2 xs := by
    intro i
    change xs[0+i.val]?.getD 0 = _
    rw [zero_add, List.getElem?_eq_getElem i.isLt, Option.getD_some]
    rfl
  have fitall : ∀ q ∈ xs, RationalTape.ratSize q ≤ b := by
    have aux {k : ℕ} (p : Fin k → Fin (r+1)) (q : ℚ) (h : q ∈ idArray p) :
        RationalTape.ratSize q ≤ b := by
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
      exact graphRealization_aux_fits (by have := (p i).isLt; omega)
    intro q h
    simp only [xs,endpoints,List.mem_append] at h
    rcases h with ((h|h)|h)|h
    · exact aux _ _ h
    · exact aux _ _ h
    · exact aux _ _ h
    · exact aux _ _ h
  obtain ⟨t,z,hz,ht,hw,ho⟩ := emitEndpointArray_spec (count := 3) (by decide)
    (by rw [len]; rfl) data fitall
    (by rw [len]; have := Nat.size_le_self (2*(r+s)); unfold b graphRealization_aux_cap; omega)
    (by unfold b graphRealization_aux_cap; omega)
  have hp : Capped graphRealization_aux_header st b 9 f := Capped.seq ha (Capped.seq hc (Capped.seq hd (Capped.seq he hf)))
  have hq : Capped (emitEndpointArray 3 2) f b (8 * xs.length + 9) z := ⟨t,hz,ht,hw⟩
  exact ⟨z, Capped.weaken (Capped.branch (yes := .seq graphRealization_aux_header (emitEndpointArray 3 2))
    (no := .skip) (Capped.seq hp hq) rfl) le_rfl (by omega), ho⟩

private theorem graphRealization_aux_emit_no (M : Polyhedra.Mat ℤ r s) :
    Capped graphRealization_aux_emit (boundary M false []) (graphRealization_aux_cap r s) (16*(r+s)+20) (boundary M false []) := by
  have h : Capped .skip (boundary M false []) (graphRealization_aux_cap r s) 1 (boundary M false []) := by
    refine ⟨[.base .tick], .next rfl (.refl ..),le_rfl,?_⟩
    simp [WritesFit,Event.rationals,RationalTape.Event.rational]
  exact Capped.weaken (Capped.branch (yes := .seq graphRealization_aux_header (emitEndpointArray 3 2))
    (no := .skip) h rfl) le_rfl (by omega)

open Turing.MultiTapeTM

def SupportResult (M : Polyhedra.Mat ℤ r s) (out : Output) : Prop :=
  (∃ T P, ModelsSupport M T P ∧ out = supportAnswer T P) ∨
  ((¬ ∃ T P, ModelsSupport M T P) ∧ out = ([], []))

private theorem graphRealization_aux_emit_spec {M : Polyhedra.Mat ℤ r s} {p q : Program}
    {t u : Trace} {mid : Store} {out : Output} (h : PhaseResult M p q t u mid out) :
    ∃ z, Capped graphRealization_aux_emit mid (graphRealization_aux_cap r s) (16*(r+s)+20) z ∧ SupportResult M z.result := by
  obtain ⟨_,_,⟨⟨rfl,_⟩,_,hno,_⟩|⟨T,P,_,hm,⟨rfl,_⟩,_⟩⟩ := h
  · exact ⟨_,graphRealization_aux_emit_no M,.inr ⟨hno,rfl⟩⟩
  · obtain ⟨z,hz,he⟩ := graphRealization_aux_emit_yes M T P
    exact ⟨z,hz,.inl ⟨T,P,hm,he⟩⟩

private theorem graphRealization_aux_execute :
    ∃ (p : Program) (C d : ℕ), ∀ x : TernaryInput,
      let lim := C * (1+x.rows+x.cols)^d
      ∃ t z, Executes p (input x.matrix) t z ∧ Within (input x.matrix) t lim lim ∧
        SupportResult x.matrix z.result := by
  obtain ⟨p,q,_,_,_,c,e,_,_,_,h⟩ := TreePaths.main
  let dim (x : TernaryInput) := x.rows + x.cols
  let bits (x : TernaryInput) := (inputBits x.matrix).length
  have hb : PolyBounded dim bits := by
    apply PolyBounded.of_forall_le 40 2
    intro x
    simpa only [dim,bits,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using
      inputBits_bound x.ternary
  have ht := (PolyBounded.const c).mul (((PolyBounded.self (size := dim)).add (.const 1)).pow e)
  have hw := (PolyBounded.const c).mul ((hb.add (.const 1)).pow e)
  have hl := ((PolyBounded.const 16).mul (PolyBounded.self (size := dim))).add (.const 21)
  obtain ⟨C,d,hl⟩ := ((ht.add hw).add hl).exists_le
  refine ⟨.seq p graphRealization_aux_emit,C,d,fun x ↦ ?_⟩
  let lim := C * (1+x.rows+x.cols)^d
  have bound :
      c * (1+x.rows+x.cols)^e + c * (1+(inputBits x.matrix).length)^e +
        (16*(x.rows+x.cols)+21) ≤ lim := by
    simpa only [lim,dim,bits,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using hl x
  obtain ⟨_,t,mid,_,_,hr,_,⟨hlen,hi,hf⟩,ph,_⟩ := h _ _ x.matrix x.ternary
  obtain ⟨z,he,hz⟩ := graphRealization_aux_emit_spec ph
  have xrun : Capped p (input x.matrix) lim t.length mid :=
    ⟨t,hr,le_rfl,fun e h q hq ↦ (hf e (List.mem_append_left _ h) q hq).trans (by omega)⟩
  have hcap : graphRealization_aux_cap x.rows x.cols ≤ lim := by unfold graphRealization_aux_cap; omega
  obtain ⟨a,ha,l,f⟩ := Capped.seq xrun (Capped.weaken he hcap le_rfl)
  rw [List.length_append] at hlen
  refine ⟨a,z,ha,⟨l.trans (by omega),?_,f⟩,hz⟩
  exact ⟨fun i j ↦ (hi.1 i j).trans (by omega),fun q h ↦ (hi.2 q h).trans (by omega)⟩

/- Run the closed support and output program as the first phase of the binary
simulator, with a single skip as the second phase. An empty tag leaves the
result unchanged by the simulator's rejection-record convention. -/
open ComputableTidilyInPolyTime in
open private TernaryInput.encoding codeTable_fixed_tapes primitiveFits_mono dualRunner
  DualConfig.initial_time DualConfig.result_time DualConfig.encoding DualConfig.initial
  BinaryStore.initial BinaryStore.initial_extent BinaryConfig.advance BinaryConfig.start
  binaryInitial_correct packedInput packedEncoding packedEncoding_input auditedPrefixWidth
  polyAuditedPrefix from GroupOptimization.TU.TreePathRecognition in
private theorem graphRealization_aux_simulate (p : IntegerTape.Program)
    (t : TernaryInput → IntegerTape.Trace) (z : TernaryInput → IntegerTape.Store) (C d : ℕ)
    (hr : ∀ a, IntegerTape.Executes p (input a.matrix) (t a) (z a))
    (hw : ∀ a, let b := C * (1 + a.rows + a.cols)^d
      IntegerTape.Within (input a.matrix) (t a) b b)
    (htag : ∀ a, (z a).result.1 = []) :
    ∃ (machine : BitMachine) (c e : ℕ), ∀ a, machine.returns (inputBits a.matrix)
      (outputBits (z a).result) (c * (1 + a.rows + a.cols)^e) := by
  let src := TernaryInput.encoding
  let N (a : TernaryInput) := a.rows + a.cols
  let B (a : TernaryInput) := C * (1 + a.rows + a.cols)^d
  have srcPoly : PolyBounded N (fun a ↦ (src a).length) := by
    apply PolyBounded.of_forall_le 40 2
    intro a
    change (inputBits a.matrix).length ≤ 40 * (a.rows + a.cols + 1)^2
    simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using inputBits_bound a.ternary
  have bp : PolyBounded N B := PolyBounded.of_forall_le C d (by
    intro a
    simp only [B,N,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]; exact le_rfl)
  have tp : PolyBounded N (fun a ↦ (t a).length) := bp.mono (fun a ↦ (hw a).1)
  have ipoly : PolyBounded N (fun a ↦ a.rows * a.cols + 2) :=
    (((PolyBounded.self (size := N)).mono (fun a ↦ Nat.le_add_right ..)).mul
      ((PolyBounded.self (size := N)).mono (fun a ↦ Nat.le_add_left ..))).add (PolyBounded.const 2)
  have read : ComputableTidilyInPolyTime (fun a ↦ packedInput a) src packedEncoding :=
    ComputableTidilyInPolyTime.of_eq (fun a ↦ packedEncoding_input a)
  let q : IntegerTape.Program := .skip
  let u : IntegerTape.Trace := [.base .tick]
  have runq (a : TernaryInput) : IntegerTape.Executes q (z a) u (z a) := .next rfl (.refl ..)
  obtain ⟨np, fp⟩ := codeTable_fixed_tapes p
  obtain ⟨nq, fq⟩ := codeTable_fixed_tapes q
  let n := max 2 (max np nq)
  have le : 2 ≤ n := le_max_left ..
  have fs (op) (h) := primitiveFits_mono (fp op h) ((le_max_left np nq).trans (le_max_right 2 _))
  have fg (op) (h) := primitiveFits_mono (fq op h) ((le_max_right np nq).trans (le_max_right 2 _))
  obtain ⟨k, Q, finite, replay, c, e, run⟩ := dualRunner p q n fs fg
  obtain ⟨it, is, ip, _, ki, Qi, iFinite, prep, inputRun⟩ :=
    DualConfig.initial_time n p read (const [])
  obtain ⟨ot, os, op, _, ko, Qo, oFinite, answer, readOut⟩ := DualConfig.result_time n
  let b (a : TernaryInput) := BinaryStore.initial n (packedInput a)
  let prepared (a : TernaryInput) := DualConfig.initial p (b a) []
  let finished (a : TernaryInput) :=
    let mid := (BinaryConfig.advance p)^[(t a).length] (BinaryConfig.start p (b a) [])
    (true, (BinaryConfig.advance q)^[u.length] (BinaryConfig.start q mid.2.1 []), (mid.2.2, ([] : IntegerTape.Word)))
  let bound (a : TernaryInput) := auditedPrefixWidth p q n (a.rows * a.cols + 2)
    (B a) (t a).length u.length 0
  let midTime (a : TernaryInput) := c * ((t a).length + u.length + 2) * (bound a + 1)^e
  have actual (a : TernaryInput) := run (b a) _ (z a) (z a) (t a) u _ (B a) []
    (binaryInitial_correct n a le) (BinaryStore.initial_extent n a) (hw a).2.1
    (by
      intro event he
      rcases List.mem_append.mp he with he|he
      · exact (hw a).2.2 event he
      · obtain rfl := List.mem_singleton.mp he
        simp [IntegerTape.Event.rationals,RationalTape.Event.rational]) (hr a) (runq a)
  have exe (a : TernaryInput) : (DualConfig.encoding n (prepared a)).length ≤ bound a ∧
      (DualConfig.encoding n (finished a)).length ≤ bound a ∧
      ∃ S, replay.ComputesTidilyInTimeAndSpace (DualConfig.encoding n (prepared a))
        (DualConfig.encoding n (finished a)) (midTime a) S := (actual a).2
  let allTime (a : TernaryInput) := it a + midTime a + 4 * (DualConfig.encoding n (prepared a)).length + 9 +
    ot (finished a) + 4 * (DualConfig.encoding n (finished a)).length + 9
  let allSpace (a : TernaryInput) := is a + (exe a).2.2.choose + 5 * (DualConfig.encoding n (prepared a)).length +
    (6 * max ki k + 20) + os (finished a) + 5 * (DualConfig.encoding n (finished a)).length +
      (6 * max (max ki k + 2) ko + 20)
  have work : ComputableInTimeAndSpace (fun a ↦ outputBits (z a).result)
      src encBits allTime allSpace := by
    let final := answer.comp (replay.comp prep true) true
    refine ⟨_, _, inferInstance, final, fun a ↦ ?_⟩
    have prior := (inputRun a).comp (exe a).2.2.choose_spec true
    have out := (prior.comp (readOut (finished a)) true).computesInTimeAndSpace
    have hne : (z a).result ≠ rejected := by
      intro h
      have ht := htag a
      rw [h] at ht
      contradiction
    have he := (actual a).1
    simp only [publicResult,ite_eq_right hne] at he
    dsimp only
    rw [← he]
    exact out
  let nat (k : ℕ) := PolyBounded.const (size := N) k
  have poly : PolyBounded N bound := polyAuditedPrefix p q n ipoly bp tp (nat u.length) (nat 0)
  have prepSize := poly.mono (fun a ↦ (exe a).1)
  have finalSize := poly.mono (fun a ↦ (exe a).2.1)
  have midPoly : PolyBounded N midTime :=
    ((nat c).mul ((tp.add (nat u.length)).add (nat 2))).mul ((poly.add (nat 1)).pow e)
  have wholePoly : PolyBounded N allTime :=
    ((((((ip.comp srcPoly).add midPoly).add ((nat 4).mul prepSize)).add (nat 9)).add
      (op.comp finalSize)).add ((nat 4).mul finalSize)).add (nat 9)
  obtain ⟨K, D, large⟩ := wholePoly.exists_le
  obtain ⟨machine, returns⟩ := TreePaths.bitMachine_of_computable work
  refine ⟨machine, K, D, fun a ↦ ?_⟩
  obtain ⟨steps, time, result⟩ := returns a
  refine ⟨steps, time.trans ?_, result⟩
  simpa only [N,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using large a

/-- Uniform binary implementation for the support of an arbitrary
ternary matrix. Rejection returns no endpoint data. -/
theorem supportRecognition :
    ∃ (B : BitMachine) (C d : ℕ), ∀ x : TernaryInput,
      ∃ y, B.returns (inputBits x.matrix) (outputBits y) (C * (1+x.rows+x.cols)^d) ∧
        SupportResult x.matrix y := by
  obtain ⟨p,c,e,h⟩ := graphRealization_aux_execute
  choose t z hx using h
  have tag (x) : (z x).result.1 = [] := by
    rcases (hx x).2.2 with ⟨_,_,_,he⟩|⟨_,he⟩ <;> simp only [he, supportAnswer]
  obtain ⟨B,C,d,hB⟩ := graphRealization_aux_simulate p t z c e
    (fun x ↦ (hx x).1) (fun x ↦ (hx x).2.1) tag
  exact ⟨B,C,d,fun x ↦ ⟨_,hB x,(hx x).2.2⟩⟩

end GroupOptimization.TreePaths

/-! ## Discrete simulation for graph realization -/

namespace GroupOptimization.GroupSFM.Machine.Seed.Run

open Turing Turing.MultiTapeTM Tape

/- The input contains only indices and bits. The transition table, header
   encoding and output parser therefore operate entirely on discrete data. -/
section
variable {Ω : Type*} {E : Env Ω} {m : Ω → ℕ}

theorem graphRealization_aux_cons {A : Ω → Type*} {e : ∀ u, A u → Value}
    {a : ∀ u, A u} {xs : ∀ u, List (A u)}
    (hx : SP E (fun u ↦ .list (e u) (xs u))) (ha : SP E (fun u ↦ e u (a u))) :
    SP E (fun u ↦ .list (e u) (a u :: xs u)) :=
  (ha.singleton (e := e) (a := a) |>.append hx).congr fun _ ↦ by simp

theorem graphRealization_aux_powIndex (h : SP E (fun u ↦ .idx (m u))) (e : ℕ) :
    SP E (fun u ↦ .idx (m u ^ e)) := by
  induction e with
  | zero => exact (one E).congr fun _ ↦ by rw [pow_zero]
  | succ e ih => exact (ih.mul h).congr fun _ ↦ by rw [pow_succ]

end

section
variable {Ω α : Type*} {E : Env Ω} {n : ℕ}

theorem graphRealization_aux_finiteBranch [Fintype α] [DecidableEq α] {key : Ω → α}
    {body : α → Ω → Value}
    (test : ∀ a, SP E (fun u ↦ .bit (decide (key u = a))))
    (row : ∀ a, SP E (body a)) :
    SP E (fun u ↦ body (key u) u) := by
  suffices h : ∀ s : Finset α, SP E
      (fun u ↦ if key u ∈ s then body (key u) u else .bit false) from
    (h Finset.univ).congr fun u ↦ by simp
  intro s
  induction s using Finset.induction_on with
  | empty => exact (no E).congr fun u ↦ by simp
  | @insert a s _ ih =>
    refine ((test a).ite (row a) ih).congr fun u ↦ ?_
    by_cases h : key u = a <;> simp [h]

theorem graphRealization_aux_fixedVector {v : Ω → Fin n → Value}
    (body : ∀ i, SP E (fun u ↦ v u i)) :
    SP E (fun u ↦ .vec n (v u)) := by
  refine (const E n).vec fun D l hi ↦ ?_
  refine graphRealization_aux_finiteBranch (key := fun j ↦ j.2) (body := fun i j ↦ v j.1 i)
    (fun i ↦ (hi.eq (const D i.val)).iff fun u ↦ Fin.ext_iff.symm)
    (fun i ↦ ((body i).pull l).forget)

theorem graphRealization_aux_fixedAll {P : Ω → Fin n → Prop} [∀ u i, Decidable (P u i)]
    (body : ∀ i, SP E (fun u ↦ .bit (decide (P u i)))) :
    SP E (fun u ↦ .bit (decide (∀ i, P u i))) := by
  have hv := graphRealization_aux_fixedVector (v := fun u i ↦ .bit (decide (P u i))) body
  exact (const E n).all fun _ l hi ↦
    (hv.pull l).get (i := fun i ↦ i.2) hi

theorem graphRealization_aux_fixedBits (E : Env Ω) (v : List Bool) :
    SP E (fun _ ↦ .list Value.bit v) := by
  refine graphRealization_aux_fixedVector fun i ↦ ?_
  cases v.get i
  · exact no E
  · exact yes E

end

section
open Tape

variable {Ω : Type*} {E : Env Ω} {x : Ω → List Bool} {n : Ω → ℕ}

theorem graphRealization_aux_bitIncrement (h : SP E (fun u ↦ bits (x u))) :
    SP E (fun u ↦ bits (NatSucc.incr true (x u))) := by
  let g := fun (_ : Ω) xs ↦ Value.pair (bits xs) (bits (NatSucc.incr true xs))
  have ht := h.len.idx_time
  suffices hs : SP E (fun u ↦ g u (x u)) from hs.snd
  refine h.scan (g := g) ((graphRealization_aux_fixedBits E []).both (graphRealization_aux_fixedBits E [true])) ⟨?_, ?_⟩ ?_
  · refine ((((Small.const 4).mul ht).add (.const 5)).pull Sigma.fst).mono fun i ↦ ?_
    have hs := incr_le ((x i.1).drop ((x i.1).length - i.2.val))
    simp only [g, Value.words, bits_words, List.length_drop] at hs ⊢
    omega
  · simp only [g, Value.width, bits_width, max_self]
    exact .const 0
  · intro D _ b xs hb hs
    have hv := hb.holds.ite (hs.snd.graphRealization_aux_cons (no D)) (hs.fst.graphRealization_aux_cons (yes D))
    exact (hs.fst.graphRealization_aux_cons hb).both (hv.congr fun i ↦ by cases b i <;> rfl)

theorem graphRealization_aux_bitHeader (h : SP E (fun u ↦ .idx (n u))) :
    SP E (fun u ↦ bits (encNat (n u))) := by
  refine h.fold (s := fun _ i ↦ bits i.bits) (graphRealization_aux_fixedBits E []) ⟨?_, ?_⟩ ?_
  · refine ((((Small.const 2).mul h.idx_time).add (.const 1)).pull Sigma.fst).mono fun i ↦ ?_
    rw [bits_words, Nat.size_eq_bits_len]
    have h₁ : i.2.val.size ≤ i.2.val := Nat.size_le.mpr Nat.lt_two_pow_self
    have h₂ := i.2.isLt
    omega
  · simp only [bits_width]
    exact .const 0
  · intro D _ _ hs
    exact hs.graphRealization_aux_bitIncrement.congr fun _ ↦ by rw [NatSucc.bits_succ]

theorem graphRealization_aux_bitFrame (h : SP E (fun u ↦ bits (x u))) :
    SP E (fun u ↦ bits (frame (x u))) := by
  refine h.scan (g := fun _ xs ↦ bits (frame xs)) (graphRealization_aux_fixedBits E [false]) ⟨?_, ?_⟩ ?_
  · refine ((((Small.const 4).mul h.len.idx_time).add (.const 3)).pull Sigma.fst).mono
      fun i ↦ ?_
    simp only [bits_words, length_frame, List.length_drop]
    omega
  · simp only [bits_width]
    exact .const 0
  · intro D _ b xs hb hs
    exact (hs.graphRealization_aux_cons hb).graphRealization_aux_cons (yes D)

end

section
variable {Ω : Type*} {E : Env Ω} {n : Ω → ℕ}
  {A : Ω → Type*} {e : ∀ u, A u → Value} {x : ∀ u, List (A u)} {a : ∀ u, A u}

theorem graphRealization_aux_listDrop (hx : SP E (fun u ↦ .list (e u) (x u)))
    (hn : SP E (fun u ↦ .idx (n u))) :
    SP E (fun u ↦ .list (e u) ((x u).drop (n u))) := by
  have h : SP E (fun u ↦ .idx ((x u).drop (n u)).length) :=
    (hx.len.sub hn).congr fun _ ↦ by rw [List.length_drop]
  refine h.vec fun _ l hi ↦ ?_
  let j := fun i : Steps (fun u ↦ ((x u).drop (n u)).length) ↦
    (⟨n i.1 + i.2.val, by
      have h := i.2.isLt
      simp only [List.length_drop] at h
      omega⟩ : Fin (x i.1).length)
  exact ((hx.pull l).listGet (i := j) ((hn.pull l).add hi)).congr fun _ ↦ by
    simp only [List.get_eq_getElem, List.getElem_drop, j]

theorem graphRealization_aux_listTail (hx : SP E (fun u ↦ .list (e u) (x u))) :
    SP E (fun u ↦ .list (e u) (x u).tail) :=
  (hx.graphRealization_aux_listDrop (one E)).congr fun _ ↦ by rw [List.drop_one]

theorem graphRealization_aux_listAt (hx : SP E (fun u ↦ .list (e u) (x u)))
    (hn : SP E (fun u ↦ .idx (n u))) (ha : SP E (fun u ↦ e u (a u))) :
    SP E (fun u ↦ e u ((x u)[n u]?.getD (a u))) := by
  apply (hn.lt hx.len).branch
  · have l := liftOn E fun u ↦ n u < (x u).length
    exact ((hx.pull l).listGet (i := fun i ↦ ⟨_,i.2⟩) (hn.pull l)).congr fun i ↦ by
      rw [List.getElem?_eq_getElem i.2]
      rfl
  · exact (ha.pull (liftOn E fun u ↦ ¬ n u < (x u).length)).congr fun i ↦ by
      rw [List.getElem?_eq_none (le_of_not_gt i.2)]
      rfl

theorem graphRealization_aux_listHead (hx : SP E (fun u ↦ .list (e u) (x u)))
    (ha : SP E (fun u ↦ e u (a u))) :
    SP E (fun u ↦ e u ((x u).headD (a u))) :=
  (hx.graphRealization_aux_listAt (zero E) ha).congr fun u ↦ by cases x u <;> rfl

end

section
open Tape

variable {Ω : Type*} {E : Env Ω} {x : Ω → List Bool}

theorem graphRealization_aux_bitFields (h : SP E (fun u ↦ bits (x u))) :
    SP E (fun u ↦ packets (fields (x u))) := by
  suffices hs : SP E (fun u ↦ suffix (x u)) from hs.snd.fst
  have ht := h.len.idx_time
  have hn := nil E (A := fun _ ↦ List Bool) (fun _ ↦ bits)
  refine h.scan (g := fun _ ↦ suffix) ((no E).both (hn.both hn)) ⟨?_, ?_⟩ ?_
  · have hp := ((ht.mul ((ht.add ht).add (.const 1))).add ht).add (.const 1)
    exact ((((Small.const 2).mul hp).add (.const 3)).pull Sigma.fst).mono
      fun i ↦ suffix_words (by rw [List.length_drop]; omega)
  · simp only [suffix_width]
    exact .const 0
  · intro D _ b xs hb hs
    have hp := hs.snd.snd
    have ht := hp.graphRealization_aux_listTail.graphRealization_aux_cons ((hp.graphRealization_aux_listHead (graphRealization_aux_fixedBits D [])).graphRealization_aux_cons hs.fst)
    have hf := hs.snd.fst.graphRealization_aux_cons (graphRealization_aux_fixedBits D [])
    have hv : SP D (fun i ↦ packets (fields (b i :: xs i))) :=
      (hb.holds.ite ht hf).congr fun i ↦ by
        cases b i with
        | false => rfl
        | true => rw [fields_true]; rfl
    exact hb.both (hv.both hs.snd.fst)

end

section
open Turing Tape

variable {Ω : Type*} {E : Env Ω} {k q : ℕ} {r : Ω → ℕ}
  {x : Ω → List Bool} {c : ∀ u, State k q (x u)}

theorem graphRealization_aux_inputRead (hx : SP E (fun u ↦ .list .bit (x u)))
    (hi : SP E (fun u ↦ .idx (c u).inputPos.val)) :
    SP E (fun u ↦ .idx (symbol (c u).inputSymbol)) := by
  let C := fun u ↦ (c u).inputPos.val = 0 ∨ (c u).inputPos.val = (x u).length + 1
  have hb := (hi.eq (zero E)).disj (hi.eq (hx.len.add (one E)))
  apply hb.branch (C := C)
  · exact (zero _).congr fun u ↦ by rw [inputSymbol_eq_none_of_boundary u.2]; rfl
  have l := liftOn E fun u ↦ ¬ C u
  have h (u : {u // ¬ C u}) : 0 < (c u.1).inputPos.val ∧
      (c u.1).inputPos.val - 1 < (x u.1).length := by
    have ht := (c u.1).inputPos.isLt
    have hu := u.2
    unfold C at hu
    omega
  let j := fun u : {u // ¬ C u} ↦
    (⟨(c u.1).inputPos.val - 1, (h u).2⟩ : Fin (x u.1).length)
  have hs := (hx.pull l).listGet (i := j) ((hi.pull l).sub (one _))
  refine (hs.holds.ite (const _ 2) (one _)).congr fun u ↦ ?_
  have hv := (h u).1
  rw [inputSymbolInner ((c u.1).inputPos.val - 1) (by omega) (h u).2]
  simp only [j, List.get_eq_getElem]
  exact (show ∀ b : Bool, (if b = true then Value.idx 2 else .idx 1) = .idx (symbol (some b))
    from by intro b; cases b <;> rfl) _

theorem graphRealization_aux_workRead (hr : SP E (fun u ↦ .idx (r u)))
    (hc : SP E (fun u ↦ view (r u) (c u))) (i : Fin k) :
    SP E (fun u ↦ .idx (symbol ((c u).workTapeSymbols i))) := by
  have ht := hc.snd.fst.get (i := fun _ ↦ i) (const E i.val)
  let j := fun u ↦ (⟨r u, by omega⟩ : Fin (2*r u+1))
  refine (ht.get (i := j) hr).congr fun u ↦ ?_
  simp [j, Cfg.workTapeSymbols]

theorem graphRealization_aux_readKey (hx : SP E (fun u ↦ .list .bit (x u)))
    (hr : SP E (fun u ↦ .idx (r u))) (hc : SP E (fun u ↦ view (r u) (c u)))
    (a : Key k q) :
    SP E (fun u ↦ .bit (decide (key (c u) = a))) := by
  have hq := hc.fst.fst.eq (const E (label a.1))
  have hi := (graphRealization_aux_inputRead (c := c) hx hc.fst.snd).eq (const E (symbol a.2.1))
  have hw := graphRealization_aux_fixedAll (P := fun u i ↦
    symbol ((c u).workTapeSymbols i) = symbol (a.2.2 i))
    fun i ↦ (graphRealization_aux_workRead hr hc i).eq (const E (symbol (a.2.2 i)))
  refine (hq.conj (hi.conj hw)).iff fun u ↦ ?_
  rcases a with ⟨s, i, w⟩
  simp only [key, Prod.mk.injEq, label_injective.eq_iff, symbol_injective.eq_iff]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ funext_iff.symm

end

section
open Tape

variable {Ω : Type*} {E : Env Ω} {k q : ℕ} {r : Ω → ℕ}
  {x : Ω → List Bool} {c : ∀ u, State k q (x u)}

theorem graphRealization_aux_workMove {f : Ω → ℤ → Option Bool} {p : Ω → ℤ}
    (hr : SP E (fun u ↦ .idx (r u)))
    (hf : SP E (fun u ↦ Tape.slot (r u+1) (f u) (p u)))
    (w : Option (Option Bool)) (d : SignType) :
    SP E (fun u ↦ Tape.slot (r u) (Tape.write (f u) (p u) w) (p u + d)) := by
  refine (((const E 2).mul hr).add (one E)).vec fun D l hi ↦ ?_
  have hj := hi.add (const D (shift d))
  have h := (hf.pull l).get (i := fun j ↦ old d j.2) hj
  cases w with
  | none => exact h.congr fun j ↦ by rw [shift_id]; rfl
  | some a =>
    have ht := hj.eq ((hr.pull l).add (one D))
    refine (ht.ite (const D (symbol a)) h).congr fun j ↦ ?_
    rw [shift_id, Tape.write, Function.update_apply]
    have hh : p j.1 + (old d j.2).val - ((r j.1 + 1 : ℕ) : ℤ) = p j.1 ↔
        j.2.val + shift d = r j.1 + 1 := by simp only [old]; omega
    simp only [hh]
    split <;> rfl

theorem graphRealization_aux_inputMove (hx : SP E (fun u ↦ .list .bit (x u)))
    (hi : SP E (fun u ↦ .idx (c u).inputPos.val)) (d : SignType) :
    SP E (fun u ↦ .idx (moveInputPos (c u).inputPos d).val) := by
  cases d with
  | zero => exact hi.congr fun _ ↦ by simp
  | neg =>
    refine (hi.sub (one E)).congr fun u ↦ ?_
    have h := val_moveInputPos_eq (c u).inputPos .neg
    simp only [SignType.cast] at h
    congr 1
    omega
  | pos =>
    have h := hi.lt (hx.len.add (one E))
    refine (h.ite (hi.add (one E)) hi).congr fun u ↦ ?_
    have hm := val_moveInputPos_eq (c u).inputPos .pos
    simp only [SignType.cast] at hm
    split <;> congr 1 <;> omega

theorem graphRealization_aux_applyAction (hx : SP E (fun u ↦ .list .bit (x u)))
    (hr : SP E (fun u ↦ .idx (r u))) (hc : SP E (fun u ↦ view (r u+1) (c u)))
    (a : Action k Bool (Fin q)) :
    SP E (fun u ↦ view (r u) (a.apply (c u))) := by
  have hi := graphRealization_aux_inputMove (c := c) hx hc.fst.snd a.inputTape
  have ho := hc.snd.snd.append (graphRealization_aux_fixedBits E a.output.toList)
  refine ((const E (label a.state)).both hi).both (Run.both (graphRealization_aux_fixedVector ?_) ho)
  intro i
  refine (graphRealization_aux_workMove hr (hc.snd.fst.get (i := fun _ ↦ i) (const E i.val))
    (a.workTapes i).1 (a.workTapes i).2).congr fun u ↦ ?_
  cases h : (a.workTapes i).1 <;> simp [Action.apply, h, Tape.write]

end

section
variable {Ω : Type*} {E : Env Ω} {k q : ℕ} {r : Ω → ℕ}
  {x : Ω → List Bool} {c : ∀ u, State k q (x u)}

theorem graphRealization_aux_tapeStep (M : MultiTapeTM k Bool (Fin q))
    (hx : SP E (fun u ↦ .list .bit (x u))) (hr : SP E (fun u ↦ .idx (r u)))
    (hc : SP E (fun u ↦ view (r u+1) (c u))) :
    SP E (fun u ↦ view (r u) (M.step (c u))) := by
  refine (graphRealization_aux_finiteBranch (body := fun a u ↦ view (r u) ((action M a).apply (c u)))
    (graphRealization_aux_readKey hx (hr.add (one E)) hc)
    (fun a ↦ graphRealization_aux_applyAction hx hr hc (action M a))).congr fun u ↦ ?_
  rw [action_eq]

theorem graphRealization_aux_tapeStart (M : MultiTapeTM k Bool (Fin q)) (hr : SP E (fun u ↦ .idx (r u))) :
    SP E (fun u ↦ view (r u) (M.initCfg (x u))) := by
  have hv := (((const E 2).mul hr).add (one E)).vec (x := fun _ _ ↦ .idx 0)
    (fun D _ _ ↦ zero D)
  have ht := graphRealization_aux_fixedVector (n := k) (v := fun u _ ↦ .vec (2*r u+1) fun _ ↦ .idx 0)
    fun _ ↦ hv
  have hi := (const E (label (some M.q₀))).both (one E)
  refine (hi.both (ht.both (nil E (fun _ ↦ Value.bit)))).congr fun u ↦ ?_
  simp [view, MultiTapeNTM.initCfg, Cfg.init, Tape.slot, symbol]

end

section
variable {Ω : Type*} {E : Env Ω} {k q : ℕ} {n : Ω → ℕ} {x y : Ω → List Bool}

private theorem graphRealization_aux_tapeStorage (M : MultiTapeTM k Bool (Fin q))
    (hx : SP E (fun u ↦ .list .bit (x u))) (hn : SP E (fun u ↦ .idx (n u))) :
    Storage E n (fun u i ↦ view (n u-i) (run M (x u) i)) (fun _ _ _ ↦ True) := by
  constructor
  · have t := hn.idx_time
    have h : Time E.N (fun u ↦ q + (x u).length + k * (4*(2*n u+1)+1) + k + 2*n u + 10) :=
      (((((Small.const q).add hx.len.idx_time).add
        ((Small.const k).mul (((Small.const 4).mul
          (((Small.const 2).mul t).add (.const 1))).add (.const 1)))).add
          (.const k)).add ((Small.const 2).mul t)).add (.const 10)
    refine (h.pull Sigma.fst).mono fun i ↦ (view_words _ _).trans ?_
    have ht := (length_output M (x i.1) i.2.val).trans i.2.isLt.le
    gcongr
    exact Nat.sub_le _ _
  · simp only [view_width]
    exact .const 0

theorem graphRealization_aux_tapeRun (M : MultiTapeTM k Bool (Fin q))
    (hx : SP E (fun u ↦ .list .bit (x u))) (hn : SP E (fun u ↦ .idx (n u))) :
    SP E (fun u ↦ .list .bit (run M (x u) (n u)).output) := by
  have h := hn.fold (graphRealization_aux_tapeStart (x := x) M hn) (graphRealization_aux_tapeStorage M hx hn)
  suffices hs : SP E (fun u ↦ view (n u - n u) (run M (x u) (n u))) from hs.snd.snd
  refine h fun D l hi hc ↦ ?_
  let r := fun i : Steps n ↦ n i.1 - (i.2.val + 1)
  have hr := (hn.pull l).sub (hi.add (one D))
  have step : SP D (fun i ↦ view (r i + 1) (run M (x i.1) i.2.val)) :=
    hc.congr fun i ↦ by
      have := i.2.isLt
      rw [show n i.1 - i.2.val = r i + 1 by unfold r; omega]
  exact (graphRealization_aux_tapeStep M (hx.pull l) hr step).congr fun _ ↦ by rw [run_succ]

/-- Exact observation at the timeout. No promise on inputs. -/
theorem graphRealization_aux_bitMachine (B : TreePaths.BitMachine)
    (hx : SP E (fun u ↦ .list .bit (x u))) (hn : SP E (fun u ↦ .idx (n u))) :
    SP E (fun u ↦ .list .bit (run B.tm (x u) (n u)).output) :=
  graphRealization_aux_tapeRun B.tm hx hn

/-- Exact output when the original machine returns within the allowance. -/
theorem graphRealization_aux_bitMachineReturns (B : TreePaths.BitMachine)
    (hx : SP E (fun u ↦ .list .bit (x u))) (hn : SP E (fun u ↦ .idx (n u)))
    (ho : ∀ u, B.returns (x u) (y u) (n u)) : SP E (fun u ↦ .list .bit (y u)) := by
  refine (graphRealization_aux_bitMachine B hx hn).congr fun u ↦ ?_
  obtain ⟨t, ht, hh, hy⟩ := ho u
  rw [Tape.run, MultiTapeTM.runFrom_eq_of_halt _ _ ht hh, hy]

end

end GroupOptimization.GroupSFM.Machine.Seed.Run

namespace GroupOptimization.GroupConstrainedIP

open Polyhedra Matrix IP GroupSFM GroupSFM.Machine
open scoped Classical

open StarRefinement Assembly Signed

variable {n p v k : ℕ}

/-! ## Paths and the signed tree matrix -/

/-- Lemma B.1. A path lists distinct vertices and uses the prescribed edges in either direction.
The realizing graph is connected with n edges on n+1 vertices, hence a tree. -/
def RealizesPaths (K : Graph (n+1) n) (paths : Fin k → Finset (Fin n)) :=
  ArcEndpoints.Connected K ∧ ∀ i, let m := (paths i).card
    ∃ (f : Fin m ↪ Fin n) (g : Fin (m+1) ↪ Fin (n+1)),
      Set.range f = paths i ∧ ∀ j,
        -- j.castSucc and j.succ index consecutive vertices. Sym2 forgets edge orientation.
        Sym2.mk (K.head (f j)) (K.tail (f j)) = Sym2.mk (g j.castSucc) (g j.succ)

/-- A separate signed test used in the construction for Theorem 5.1.
Traversing each listed path from its last vertex to its first must follow all the
edge orientations. Failure of this test alone does not rule out an undirected tree. -/
def RealizesOrientedPaths (K : Graph (n+1) n) (paths : Fin k → Finset (Fin n)) :=
  Polyhedra.Digraph.Connected K ∧ ∀ i, let m := (paths i).card
    ∃ (f : Fin m ↪ Fin n) (g : Fin (m+1) ↪ Fin (n+1)),
      Set.range f = paths i ∧ ∀ j, K.head (f j) = g j.castSucc ∧ K.tail (f j) = g j.succ

open TreePaths (TreeEdges ColumnPairs)

private def graphRealization_aux_matrix (F : Fin k → Finset (Fin n)) : Mat ℤ n k :=
  fun i j ↦ if i ∈ F j then 1 else 0

private def graphRealization_aux_cut (T : TreeEdges n) (i : Fin n) (a : Fin (n+1)) : ℤ :=
  if T.joined {j | j ≠ i} (T.head i) a then 1 else 0

private theorem graphRealization_aux_delta (T : TreeEdges n) (h : T.Tree) (i j : Fin n) :
    graphRealization_aux_cut T i (T.head j) - graphRealization_aux_cut T i (T.tail j) =
      if j = i then 1 else 0 := by
  by_cases he : j = i
  · subst j
    have hn : ¬ T.joined {j | j ≠ i} (T.head i) (T.tail i) :=
      fun e ↦ h.1 i (.symm _ _ e)
    have hr : T.joined {j | j ≠ i} (T.head i) (T.head i) := .refl _
    simp [graphRealization_aux_cut,hn,hr]
  have he' : T.joined {j | j ≠ i} (T.tail j) (T.head j) := .rel _ _ ⟨j,he,rfl,rfl⟩
  have iff : T.joined {j | j ≠ i} (T.head i) (T.head j) ↔
      T.joined {j | j ≠ i} (T.head i) (T.tail j) :=
    ⟨fun e ↦ .trans _ _ _ e (.symm _ _ he'),fun e ↦ .trans _ _ _ e he'⟩
  simp [graphRealization_aux_cut,iff,he]

private theorem graphRealization_aux_sum {m : ℕ} (a : Fin (m+1) → ℤ) :
    a 0 - a (Fin.last m) = ∑ j : Fin m, (a j.castSucc - a j.succ) := by
  rw [Finset.sum_sub_distrib]
  linear_combination (Fin.sum_univ_castSucc a) + (Fin.sum_univ_succ a).symm

private theorem graphRealization_aux_walk {T : TreeEdges n} {S : Set (Fin n)}
    {a b : Fin (n+1)} (h : T.joined S a b) :
    (SimpleGraph.fromRel fun x y ↦ ∃ i ∈ S, T.tail i = x ∧ T.head i = y).Reachable a b := by
  induction h with
  | rel x y e =>
    by_cases h : x = y
    · subst y; exact .rfl
    exact SimpleGraph.Adj.reachable ⟨h,.inl e⟩
  | refl => exact .rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

private theorem graphRealization_aux_connected (T : TreeEdges n) :
    ArcEndpoints.Connected T ↔ Digraph.Connected T := by
  constructor
  · intro h x y
    obtain ⟨w⟩ := h.preconnected x y
    induction w with
    | nil => exact .refl _
    | cons he _ ih =>
      refine .trans _ _ _ ?_ ih
      rw [SimpleGraph.fromRel_adj] at he
      rcases he.2 with ⟨e,a,b⟩ | ⟨e,a,b⟩
      · exact .rel _ _ ⟨e,trivial,a,b⟩
      exact .symm _ _ (.rel _ _ ⟨e,trivial,a,b⟩)
  · intro h
    refine ⟨fun x y ↦ ?_⟩
    simpa only [Set.mem_univ, true_and] using graphRealization_aux_walk (h x y)

/-- Along a simple path the indicator of the head side of the cut at edge e
changes at most once. The change is nonzero exactly when e occurs, and its
sign records the direction of traversal. -/
private theorem graphRealization_aux_entries {T : TreeEdges n} (ht : T.Tree)
    (P : ColumnPairs n k) (j : Fin k) {m : ℕ} (f : Fin m ↪ Fin n)
    (g : Fin (m+1) ↪ Fin (n+1)) (h₀ : g 0 = P.head j) (hm : g (Fin.last m) = P.tail j)
    (hs : ∀ l, Sym2.mk (T.head (f l)) (T.tail (f l)) = Sym2.mk (g l.castSucc) (g l.succ)) :
    (∀ e, pathMatrix T P e j ≠ 0 ↔ e ∈ Set.range f) ∧
    ∀ l, pathMatrix T P (f l) j = 1 → T.head (f l) = g l.castSucc ∧ T.tail (f l) = g l.succ := by
  have path (e) : pathMatrix T P e j =
      ∑ l : Fin m, (graphRealization_aux_cut T e (g l.castSucc) -
        graphRealization_aux_cut T e (g l.succ)) := by
    refine Eq.trans ?_ (graphRealization_aux_sum (graphRealization_aux_cut T e ∘ g))
    simp only [Function.comp_apply,h₀,hm]
    rfl
  have off (e l) (hne : f l ≠ e) :
      graphRealization_aux_cut T e (g l.castSucc) - graphRealization_aux_cut T e (g l.succ) = 0 := by
    have d := graphRealization_aux_delta T ht e (f l)
    rw [ite_eq_right hne] at d
    rcases Sym2.eq_iff.mp (hs l) with ⟨a,b⟩|⟨a,b⟩ <;> rw [← a,← b]
    · exact d
    exact sub_eq_zero.mpr (sub_eq_zero.mp d).symm
  have step (l) : pathMatrix T P (f l) j ≠ 0 ∧
      (pathMatrix T P (f l) j = 1 → T.head (f l) = g l.castSucc ∧ T.tail (f l) = g l.succ) := by
    rw [path,Finset.sum_eq_single l (fun i _ hi ↦ off _ i (f.injective.ne hi)) (by simp)]
    have d := graphRealization_aux_delta T ht (f l) (f l)
    rw [ite_eq_left rfl] at d
    rcases Sym2.eq_iff.mp (hs l) with ⟨a,b⟩|⟨a,b⟩ <;> rw [← a,← b]
    · exact ⟨by omega,fun _ ↦ ⟨rfl,rfl⟩⟩
    exact ⟨by omega,fun h ↦ by omega⟩
  refine ⟨fun e ↦ ⟨fun h ↦ ?_,?_⟩,fun l ↦ (step l).2⟩
  · by_contra hn
    exact h ((path e).trans (Finset.sum_eq_zero fun l _ ↦ off e l fun he ↦ hn ⟨l,he⟩))
  · rintro ⟨l,rfl⟩
    exact (step l).1

private theorem graphRealization_aux_mem (F : Fin k → Finset (Fin n)) (e : Fin n) (j : Fin k) :
    graphRealization_aux_matrix F e j ≠ 0 ↔ e ∈ F j := by
  simp [graphRealization_aux_matrix]

open private connected_rightInverse from GroupOptimization.TU.NetworkMatrices in
/-- Use the two ends of each listed path as its column pair. -/
private theorem graphRealization_aux_support {T : TreeEdges n} {F : Fin k → Finset (Fin n)}
    (h : RealizesPaths T F) : ∃ P, TreePaths.ModelsSupport (graphRealization_aux_matrix F) T P := by
  obtain ⟨U,hU⟩ := connected_rightInverse ((graphRealization_aux_connected T).mp h.1) 0
  have ht := (reduced_det_iff_tree T 0).mp (isUnit_det_of_right_inverse hU).ne_zero
  choose f g hf hg using h.2
  let P : ColumnPairs n k := ⟨fun j ↦ g j (Fin.last _),fun j ↦ g j 0⟩
  have nz (i j) : pathMatrix T P i j ≠ 0 ↔ graphRealization_aux_matrix F i j ≠ 0 := by
    rw [(graphRealization_aux_entries ht P j (f j) (g j) rfl rfl (hg j)).1 i,hf,
      graphRealization_aux_mem]
    rfl
  refine ⟨P,ht,nz,fun j hz ↦ (TreePaths.pathMatrix_column_zero_iff T P ht j).mp fun i ↦ ?_⟩
  exact by_contra fun hi ↦ (nz i j).mp hi (hz i)

/-- Extract the ordered vertices of the simple path inside the specified support. -/
private theorem graphRealization_aux_traversal {T : TreeEdges n} {P : ColumnPairs n k}
    {F : Fin k → Finset (Fin n)} (ht : T.Tree) (j : Fin k)
    (he : ∀ e, pathMatrix T P e j ≠ 0 ↔ e ∈ F j) :
    let m := (F j).card
    ∃ (f : Fin m ↪ Fin n) (g : Fin (m+1) ↪ Fin (n+1)),
      Set.range f = F j ∧ ∀ l,
        Sym2.mk (T.head (f l)) (T.tail (f l)) = Sym2.mk (g l.castSucc) (g l.succ) ∧
        (pathMatrix T P (f l) j = 1 → T.head (f l) = g l.castSucc ∧ T.tail (f l) = g l.succ) := by
  have join : T.joined (F j) (P.tail j) (P.head j) := by
    apply (TreePaths.joined_iff_path_support T P ht (F j) j).mpr
    exact fun i hi ↦ by_contra fun h ↦ hi ((he i).mp h)
  obtain ⟨w,hw⟩ := (graphRealization_aux_walk (.symm _ _ join : T.joined (F j) _ _)).exists_isPath
  let g : Fin (w.length+1) ↪ Fin (n+1) := ⟨fun i ↦ w.getVert i.val,
    fun i l h ↦ Fin.ext (hw.getVert_injOn (Nat.le_of_lt_succ i.isLt)
      (Nat.le_of_lt_succ l.isLt) h)⟩
  have step (i : Fin w.length) : ∃ e ∈ F j,
      (T.head e = g i.castSucc ∧ T.tail e = g i.succ) ∨
      (T.tail e = g i.castSucc ∧ T.head e = g i.succ) := by
    have ha := w.adj_getVert_succ i.isLt
    rw [SimpleGraph.fromRel_adj] at ha
    rcases ha.2 with ⟨e,h,a,b⟩|⟨e,h,a,b⟩
    · exact ⟨e,h,.inr ⟨a,b⟩⟩
    exact ⟨e,h,.inl ⟨b,a⟩⟩
  choose f _ hs using step
  have inj : Function.Injective f := by
    intro i l h
    have h' := hs i
    rw [h] at h'
    rcases h' with ⟨a,b⟩|⟨a,b⟩ <;> rcases hs l with ⟨c,d⟩|⟨c,d⟩
    · exact Fin.castSucc_injective _ (g.injective (a.symm.trans c))
    · have e := congrArg Fin.val (g.injective (a.symm.trans d))
      have e' := congrArg Fin.val (g.injective (b.symm.trans c))
      simp only [Fin.val_castSucc,Fin.val_succ] at e e'
      omega
    · have e := congrArg Fin.val (g.injective (a.symm.trans d))
      have e' := congrArg Fin.val (g.injective (b.symm.trans c))
      simp only [Fin.val_castSucc,Fin.val_succ] at e e'
      omega
    exact Fin.castSucc_injective _ (g.injective (a.symm.trans c))
  have edges (l) : Sym2.mk (T.head (f l)) (T.tail (f l)) = Sym2.mk (g l.castSucc) (g l.succ) :=
    Sym2.eq_iff.mpr ((hs l).imp id And.symm)
  have entry := graphRealization_aux_entries ht P j ⟨f,inj⟩ g w.getVert_zero w.getVert_length edges
  have range : Set.range f = F j := Set.ext fun e ↦ (entry.1 e).symm.trans (he e)
  have len : (F j).card = w.length := by
    exact (Set.ncard_coe_finset _).symm.trans ((congrArg Set.ncard range.symm).trans
      ((Set.ncard_range_of_injective inj).trans (Nat.card_fin _)))
  dsimp only
  rw [len]
  exact ⟨⟨f,inj⟩,g,range,fun l ↦ ⟨edges l,entry.2 l⟩⟩

private theorem graphRealization_aux_undirected {T : TreeEdges n} {P : ColumnPairs n k}
    {F : Fin k → Finset (Fin n)} (h : TreePaths.ModelsSupport (graphRealization_aux_matrix F) T P) :
    RealizesPaths T F := by
  refine ⟨(graphRealization_aux_connected T).mpr h.1.2,fun j ↦ ?_⟩
  obtain ⟨f,g,hf,hg⟩ := graphRealization_aux_traversal (P := P) (F := F) h.1 j
    (fun e ↦ (h.2.1 e j).trans (graphRealization_aux_mem F e j))
  exact ⟨f,g,hf,fun l ↦ (hg l).1⟩

section

open Turing.MultiTapeTM Machine.Tape
variable {Ω : Type*} {E : Env Ω} {N K : Ω → ℕ}
  {F : ∀ u, Fin (K u) → Finset (Fin (N u))}

private theorem graphRealization_aux_flatten {x : Ω → List (List Bool)}
    (h : Seed.SP E (fun u ↦ packets (x u))) :
    Seed.SP E (fun u ↦ bits (x u).flatten) := by
  refine h.scan (g := fun _ t ↦ bits t.flatten) (Seed.Run.graphRealization_aux_fixedBits E [])
    ⟨?_,?_⟩ (fun D _ a t ha ht ↦ ha.append ht)
  · have aux {l : List (List Bool)} {m : ℕ} (hh : ∀ a ∈ l, a.length ≤ m) :
        l.flatten.length ≤ l.length * m := by
      induction l with
      | nil => simp
      | cons a l ih =>
        rw [List.flatten_cons,List.length_append,List.length_cons,Nat.succ_mul]
        have := ih fun b hb ↦ hh b (List.mem_cons_of_mem _ hb)
        have := hh a List.mem_cons_self
        omega
    have b := h.len.idx_time.mul h.words
    refine (((b.add b).add (.const 1)).pull Sigma.fst).mono fun i ↦ ?_
    let l := (x i.1).drop ((x i.1).length - i.2.val)
    have e : l.flatten.length ≤ (x i.1).length * (packets (x i.1)).words := by
      refine (aux (m := (packets (x i.1)).words) ?_).trans (Nat.mul_le_mul_right _ ?_)
      · intro a ha
        have ha' := (Value.list_mem (enc := bits) (List.mem_of_mem_drop ha)).1
        rw [bits_words] at ha'
        unfold packets
        omega
      · simp [l]
    change (bits l.flatten).words ≤ _
    rw [bits_words]
    exact Nat.add_le_add_right (Nat.add_le_add e e) _
  · simp only [bits_width]
    exact .const 0

private def graphRealization_aux_word (b : Bool) := RationalTape.ratWord (if b then 1 else 0)

private theorem graphRealization_aux_block {x : Ω → List Bool} (h : Seed.SP E (fun u ↦ bits (x u))) :
    Seed.SP E (fun u ↦ bits (encList encBits ((x u).map graphRealization_aux_word))) := by
  let g := fun t : List Bool ↦ encList encBits (t.map graphRealization_aux_word)
  have len (t) : (g t).length ≤ 13*t.length := by
    induction t with
    | nil => exact le_rfl
    | cons b t ih =>
      change (frame (graphRealization_aux_word b) ++ g t).length ≤ _
      rw [List.length_append,List.length_cons]
      have : (frame (graphRealization_aux_word b)).length ≤ 13 := by cases b <;> decide
      omega
  refine h.scan (g := fun _ t ↦ bits (g t)) (Seed.Run.graphRealization_aux_fixedBits E [])
    ⟨?_,?_⟩ ?_
  · refine ((((Small.const 26).mul h.len.idx_time).add (.const 1)).pull Sigma.fst).mono fun i ↦ ?_
    have := len ((x i.1).drop ((x i.1).length-i.2.val))
    rw [bits_words]
    rw [List.length_drop] at this
    omega
  · simp only [bits_width]
    exact .const 0
  · intro D _ a t ha ht
    have w : Seed.SP D (fun i ↦ bits (graphRealization_aux_word (a i))) :=
      (ha.holds.ite (Seed.Run.graphRealization_aux_fixedBits D (graphRealization_aux_word true))
        (Seed.Run.graphRealization_aux_fixedBits D (graphRealization_aux_word false))).congr
        fun i ↦ by cases a i <;> rfl
    exact w.graphRealization_aux_bitFrame.append ht

private theorem graphRealization_aux_ofFn {α : Type} {c : α → Value}
    {x : ∀ u, Fin (N u) → α} (h : Seed.SP E (fun u ↦ .vec (N u) (fun i ↦ c (x u i)))) :
    Seed.SP E (fun u ↦ .list c (List.ofFn (x u))) := by
  refine h.congr fun u ↦ Value.vec_eq List.length_ofFn.symm ?_
  intro i j hj
  simp [← hj]

private theorem graphRealization_aux_input (hn : Seed.SP E (fun u ↦ .idx (N u)))
    (h : Seed.SP E (fun u ↦ .vec (K u) (fun j ↦ .mask (F u j)))) :
    Seed.SP E (fun u ↦ bits (TreePaths.inputBits (graphRealization_aux_matrix (F u)))) := by
  let row u i := List.ofFn fun j ↦ decide (i ∈ F u j)
  have v : Seed.SP E (fun u ↦ packets (List.ofFn (row u))) := by
    refine graphRealization_aux_ofFn (hn.vec ?_)
    intro D l hi
    refine graphRealization_aux_ofFn ((h.pull l).len.vec ?_)
    intro G r hj
    exact ((h.pull (r.trans l)).get (i := fun i ↦ i.2) hj).get
      (i := fun i ↦ i.1.2) (hi.pull r)
  have hd := hn.graphRealization_aux_bitHeader.graphRealization_aux_bitFrame.append
    h.len.graphRealization_aux_bitHeader
  have b := graphRealization_aux_block (graphRealization_aux_flatten v)
  refine (hd.graphRealization_aux_bitFrame.append b.graphRealization_aux_bitFrame).congr fun u ↦ ?_
  simp only [TreePaths.inputBits,RationalTape.inputWord,encPair_apply,List.map_cons,List.map_nil,
    encList_cons,encList_nil,List.append_nil,TreePaths.entries,RationalSolve.rowMajor,
    List.map_flatten,List.map_ofFn,Function.comp_def,row,graphRealization_aux_matrix,
    graphRealization_aux_word,decide_eq_true_eq,Matrix.map_apply,apply_ite Int.cast,
    Int.cast_one,Int.cast_zero]

private theorem graphRealization_aux_idx {x : Ω → List Bool}
    (h : Seed.SP E (fun u ↦ bits (x u))) (hb : Time E.N (fun u ↦ magnitude (x u))) :
    Seed.SP E (fun u ↦ .idx (magnitude (x u))) := by
  refine h.scan (g := fun _ t ↦ .idx (magnitude t)) (Seed.Run.zero E) ⟨?_,.const 0⟩ ?_
  · have aux (x : List Bool) (k : ℕ) : magnitude (x.drop k) ≤ magnitude x := by
      induction x generalizing k with
      | nil => simp
      | cons a x ih =>
        cases k with
        | zero => simp
        | succ k =>
          refine (ih k).trans ?_
          cases a <;> simp [magnitude,Nat.bit] <;> omega
    exact ((hb.add (.const 1)).pull Sigma.fst).mono fun i ↦ Nat.succ_le_succ (aux _ _)
  · intro D _ b xs hb hs
    have v := hs.add hs
    exact (hb.holds.ite (v.add (Seed.Run.one D)) v).congr fun i ↦ by
      cases b i <;> simp [magnitude,Nat.bit,two_mul]

private theorem graphRealization_aux_decode {a : Ω → ℕ}
    (h : Seed.SP E (fun u ↦ bits (RationalTape.ratWord (a u)))) (hb : Time E.N a) :
    Seed.SP E (fun u ↦ .idx (a u)) := by
  have r := (h.graphRealization_aux_bitFields.graphRealization_aux_listHead
    (Seed.Run.graphRealization_aux_fixedBits E [])).graphRealization_aux_listTail
  have z : Seed.SP E (fun u ↦ bits ((a u).bits)) := r.congr fun u ↦ by
    simp only [RationalTape.ratWord,encPair_apply,fields_frame,List.headD_cons,List.tail_cons,
      encBits_apply,encNat_apply,Rat.num_natCast,Int.natAbs_natCast]
  exact (graphRealization_aux_idx z (by simpa only [magnitude,Nat.foldr_bit_bits] using hb)).congr
    fun _ ↦ by simp [magnitude,Nat.foldr_bit_bits]
end

/-! ### Running tree-path recognition on the incidence vectors -/

open Certificates Machine.Tape Turing.MultiTapeTM

private def graphRealization_aux_value (T : TreeEdges n) :=
  withResult (.vec n fun i ↦ .endpoints (T.tail i,T.head i))

private def graphRealization_aux_result (R : TreeEdges n → (Fin k → Finset (Fin n)) → Prop)
    (F : Fin k → Finset (Fin n)) (y : Value) :=
  (y = noResult ∧ ¬∃ T, R T F) ∨ ∃ T, R T F ∧ y = graphRealization_aux_value T

private theorem graphRealization_aux_ternary (F : Fin k → Finset (Fin n)) :
    ∀ i j, Ternary (graphRealization_aux_matrix F i j) := by
  intro i j
  unfold graphRealization_aux_matrix
  split <;> simp [Ternary]

section
variable {Ω : Type*} {E : Env Ω} {N K : Ω → ℕ}

private theorem graphRealization_aux_table {T : ∀ u, TreeEdges (N u)}
    {P : ∀ u, ColumnPairs (N u) (K u)} (hn : Seed.SP E (fun u ↦ .idx (N u)))
    (h : Seed.SP E (fun u ↦ packets ((TreePaths.endpoints (T u) (P u)).map RationalTape.ratWord))) :
    Seed.SP E (fun u ↦ graphRealization_aux_value (T u)) := by
  refine (Seed.Run.yes E).both (hn.vec ?_)
  intro D l hi
  have aux (i : Steps N) : i.2.val < N i.1 := i.2.isLt
  have first := (h.pull l).graphRealization_aux_listAt hi (Seed.Run.graphRealization_aux_fixedBits D [])
  have second := (h.pull l).graphRealization_aux_listAt ((hn.pull l).add hi)
    (Seed.Run.graphRealization_aux_fixedBits D [])
  have x : Seed.SP D (fun i ↦ bits (RationalTape.ratWord ((T i.1).tail i.2).val)) := by
    refine first.congr fun i ↦ ?_
    simp [TreePaths.endpoints,IntegerTape.idArray,List.getElem?_append,aux]
  have y : Seed.SP D (fun i ↦ bits (RationalTape.ratWord ((T i.1).head i.2).val)) := by
    refine second.congr fun i ↦ ?_
    simp [TreePaths.endpoints,IntegerTape.idArray,List.getElem?_append,aux]
  exact (graphRealization_aux_decode x ((hn.pull l).idx_time.mono fun i ↦
    Nat.le_of_lt_succ ((T i.1).tail i.2).isLt)).both (graphRealization_aux_decode y
      ((hn.pull l).idx_time.mono fun i ↦ Nat.le_of_lt_succ ((T i.1).head i.2).isLt))

private theorem graphRealization_aux_read {F : ∀ u, Fin (K u) → Finset (Fin (N u))}
    (hn : Seed.SP E (fun u ↦ .idx (N u)))
    (h : Seed.SP E (fun u ↦ .vec (K u) (fun j ↦ .mask (F u j))))
    (B : TreePaths.BitMachine) (c d : ℕ) {o : Ω → TreePaths.Output}
    (hb : ∀ u, B.returns (TreePaths.inputBits (graphRealization_aux_matrix (F u)))
      (TreePaths.outputBits (o u)) (c * (1+N u+K u)^d)) :
    Seed.SP E (fun u ↦ packets ((o u).1 :: ((o u).2.map RationalTape.ratWord))) := by
  have clock := (Seed.Run.const E c).mul
    ((((Seed.Run.one E).add hn).add h.len).graphRealization_aux_powIndex d)
  have out := Seed.Run.graphRealization_aux_bitMachineReturns B (graphRealization_aux_input hn h)
    clock hb
  exact out.graphRealization_aux_bitFields.congr fun u ↦ by
    simp only [TreePaths.outputBits,encPair_apply,fields_frame,encBits_apply,fields_list]

/-- On support success the output contains a count followed by the endpoint
arrays. An empty data block certifies that no support tree exists. -/
private theorem graphRealization_aux_unsignedProgram {F : ∀ u, Fin (K u) → Finset (Fin (N u))}
    (hn : Seed.SP E (fun u ↦ .idx (N u)))
    (h : Seed.SP E (fun u ↦ .vec (K u) (fun j ↦ .mask (F u j)))) :
    ∃ y, Seed.SP E y ∧ ∀ u, graphRealization_aux_result RealizesPaths (F u) (y u) := by
  obtain ⟨B,c,d,run⟩ := TreePaths.supportRecognition
  let M (u) : TreePaths.TernaryInput :=
    ⟨N u,K u,graphRealization_aux_matrix (F u),graphRealization_aux_ternary (F u)⟩
  choose o hb ok using fun u ↦ run (M u)
  have data := (graphRealization_aux_read hn h B c d (o := o) hb).graphRealization_aux_listTail
  have len : Seed.SP E (fun u ↦ .idx (o u).2.length) := data.len.congr fun u ↦ by simp
  let C := fun u ↦ 0 < (o u).2.length
  have success (u : {u // C u}) : ∃ T P,
      TreePaths.ModelsSupport (graphRealization_aux_matrix (F u.1)) T P ∧
      o u.1 = TreePaths.supportAnswer T P := by
    refine (ok u.1).resolve_right fun bad ↦ ?_
    have hu := u.2
    simp [C,bad.2] at hu
  choose T P support ans using success
  let y (u) := if hu : C u then graphRealization_aux_value (T ⟨u,hu⟩) else noResult
  refine ⟨y,((Seed.Run.zero E).lt len).branch (C := C) ?_ ?_,fun u ↦ ?_⟩
  · have table := data.graphRealization_aux_listTail.pull (Seed.liftOn E C)
    refine (graphRealization_aux_table (T := T) (P := P) (hn.pull (Seed.liftOn E C))
      (table.congr fun u ↦ ?_)).congr fun u ↦ by simp only [y,dite_eq_left u.2]
    rw [List.tail_cons,ans]
    rfl
  · exact ((Seed.Run.no _).both (Seed.Run.no _)).congr fun u ↦ by
      simp only [y,dite_eq_right u.2,noResult]
  · by_cases hu : C u
    · exact .inr ⟨_,graphRealization_aux_undirected (support ⟨u,hu⟩),dite_eq_left hu⟩
    refine .inl ⟨dite_eq_right hu,fun ⟨S,hs⟩ ↦ ?_⟩
    obtain ⟨Q,hQ⟩ := graphRealization_aux_support hs
    rcases ok u with ⟨_,_,_,he⟩|⟨no,_⟩
    · exact hu (by simp [C,he,TreePaths.supportAnswer])
    exact no ⟨S,Q,hQ⟩

end

private structure graphRealization_aux_Input where
  n : ℕ
  k : ℕ
  F : Fin k → Finset (Fin n)

private def graphRealization_aux_size (I : graphRealization_aux_Input) := I.n + I.k
private def graphRealization_aux_src (I : graphRealization_aux_Input) : Value :=
  .pair (.idx I.n) (.vec I.k fun i ↦ .mask (I.F i))

private theorem graphRealization_aux_words :
    Time graphRealization_aux_size (fun I ↦ (graphRealization_aux_src I).words) := by
  have n : Time graphRealization_aux_size (fun I ↦ I.n) := Small.base.mono fun _ ↦ Nat.le_add_right ..
  have k : Time graphRealization_aux_size (fun I ↦ I.k) := Small.base.mono fun _ ↦ Nat.le_add_left ..
  refine (((n.add (.const 1)).add (((k.mul ((n.add n).add (.const 1))).add k).add
    (.const 1))).add (.const 1)).mono fun I ↦ ?_
  simp [graphRealization_aux_src,Value.mask,Value.words]

private theorem graphRealization_aux_empty (F : Fin k → Finset (Fin 0)) : ∃ T, RealizesOrientedPaths T F := by
  let T : TreeEdges 0 := ⟨Fin.elim0,Fin.elim0⟩
  refine ⟨T,fun a b ↦ by rw [show a = b by omega]; exact .refl _,fun i ↦ ?_⟩
  have h : F i = ∅ := Finset.eq_empty_of_forall_notMem fun a ↦ Fin.elim0 a
  rw [h]
  exact ⟨Function.Embedding.refl _,Function.Embedding.refl _,by ext a; exact Fin.elim0 a,
    fun j ↦ Fin.elim0 j⟩

/-- Convert either recognition test into an integer program. With no edges,
all requests are empty and the endpoint vector can be returned immediately. -/
private theorem graphRealization_aux_finish
    (R : ∀ {n k : ℕ}, TreeEdges n → (Fin k → Finset (Fin n)) → Prop)
    (base : ∀ {k : ℕ} (F : Fin k → Finset (Fin 0)), ∃ T, R T F)
    {y : graphRealization_aux_Input → Value}
    (prog : Seed.SP (make graphRealization_aux_size graphRealization_aux_src graphRealization_aux_words) y)
    (ok : ∀ I, graphRealization_aux_result R I.F (y I)) :
    ∃ (q : ICode) (d e : ℕ), ∀ (n k : ℕ) (F : Fin k → Finset (Fin n)),
      Runs q d e (n+k) (.pair (.idx n) (.vec k fun i ↦ .mask (F i)))
        (graphRealization_aux_result R F) := by
  let E := make graphRealization_aux_size graphRealization_aux_src graphRealization_aux_words
  have a : Act E graphRealization_aux_src := Act.arg E rfl
  have act : Act E y := by
    refine a.fst.byZero ?_ ?_
    · let Z := E.on (fun I ↦ I.n = 0)
      have v : Act Z (fun I ↦ graphRealization_aux_src I.1) := Act.arg Z rfl
      have eq : (fun I : {I : graphRealization_aux_Input // I.n = 0} ↦ y I.1) =
          fun I ↦ withResult (.vec I.1.n fun _ ↦ .bit false) := by
        funext I
        rcases ok I.1 with ⟨_,hn⟩|⟨T,_,he⟩
        · have ex : ∀ {n : ℕ} (F : Fin I.1.k → Finset (Fin n)), n = 0 →
              ∃ T, R T F := by rintro _ F rfl; exact base F
          exact (hn (ex _ I.2)).elim
        · rw [he]
          exact congrArg withResult (Value.vec_eq rfl fun i j _ ↦ by
            have := i.isLt
            have := I.2
            omega)
      rw [eq]
      exact (v.fst.bool true).pair (Resign.zeros v.fst)
    · let D := E.on (fun I ↦ ¬ I.n = 0)
      have v : Act D (fun I ↦ graphRealization_aux_src I.1) := Act.arg D rfl
      obtain ⟨_,zeros⟩ := Resign.zeros v.fst
      obtain ⟨_,same⟩ := v
      have pad := same.pair (zeros.pair same)
      have start := pad.comp (Seed.Integral.start (fun I ↦ Nat.pos_of_ne_zero I.2) pad.out)
      have unit := (start.comp start.out.first).pair same
      obtain ⟨_,run⟩ := Seed.Integral.discrete (fun _ ↦ rfl)
        (prog.pull (Seed.liftOn E fun I ↦ ¬ I.n = 0))
      exact ⟨_,unit.comp run⟩
  obtain ⟨q,d,e,run⟩ := act.finish (accept := fun I ↦ graphRealization_aux_result R I.F) ok
  exact ⟨q,d,e,fun n k F ↦ run ⟨n,k,F⟩⟩

/-- Lemma B.1 (Graph realization). Construct a realizing tree in polynomial time or certify
that no such tree exists, allowing empty sets and unused edges. On success return n endpoint pairs
of vertex indices. The vertex count n + 1 is implicit. -/
theorem graphRealization :
    ∃ (q : ICode) (d e : ℕ), ∀ (n k : ℕ) (paths : Fin k → Finset (Fin n)),
      Runs q d e (n+k) (.pair (.idx n) (.vec k fun i ↦ .mask (paths i))) fun out ↦
        (out = noResult ∧ ¬∃ K, RealizesPaths K paths) ∨
        ∃ K, RealizesPaths K paths ∧
          out = withResult (.vec n fun i ↦ .endpoints (K.tail i, K.head i)) := by
  let E := make graphRealization_aux_size graphRealization_aux_src graphRealization_aux_words
  have arg : Seed.SP E graphRealization_aux_src := Seed.Run.arg E
  obtain ⟨y,prog,ok⟩ := graphRealization_aux_unsignedProgram arg.fst arg.snd
  refine graphRealization_aux_finish RealizesPaths ?_ prog ok
  intro k F
  obtain ⟨T,hT⟩ := graphRealization_aux_empty F
  refine ⟨T,(graphRealization_aux_connected T).mpr hT.1,fun j ↦ ?_⟩
  obtain ⟨f,g,hf,hg⟩ := hT.2 j
  exact ⟨f,g,hf,fun i ↦ Sym2.eq_iff.mpr (.inl (hg i))⟩

/-- Claim B.B. Encode the simplified matrix, its cographic graph with all vertices,
the class of each old copy, and the three positions of each old marker. -/
def restorationInput {m : ℕ} (A : Mat ℤ p n) (K : Graph v n) (f : Fin m → Fin n)
    (T : Fin k → Fin 3 ↪ Fin m) : Value :=
  .pair (.integerMatrix A) (.pair (.signedGraph K)
    (.pair (.vec m fun a ↦ .idx (f a).val) (.vec k fun i ↦ .vec 3 fun j ↦ .idx (T i j).val)))

/-- Claim B.B. Count vertices explicitly, including isolated ones. Each new tree edge
contributes two triples, hence six occurrences in addition to the m original elements. -/
def RestorationSize {m b l : ℕ} (S : SignedTree m b l) (limit : ℕ) :=
  let vertices := fun u ↦ match S.display u with
    | .graphic w _ | .cographic w _ => w
    | .matrix _ _ => 0
  (∑ u, S.cols u) = m + 6*l ∧
    S.encode.words + S.encode.width + (∑ u, vertices u) ≤ limit

/-! ## Restoring parallel copies

The projection argument uses a layout with one triangle node per center.
To compute it, order the centers by representative marker, the triangles
by their old marker indices, and the internal vertices by class and then
position on the subdivided edge. -/

namespace Restore

open Finset
open private PathVertex PathSlot pathNode pathNode_adjacent pathPot pathPot_node pathPrefix
  pathPrefix_succ path_telescope oriented from GroupOptimization.GroupConstrainedIP.Lemmas.Restore.Subdivision

variable {e r : ℕ}

/-- A subdivision with explicit vertex numbers. Internal vertices of a
    class form one interval following all original vertices. -/
private structure restoringParallelCopies_aux_Order (c : Fin r → Fin e) where
  d : Fin e → ℕ
  pos : ∀ j, Fin (d j + 1) ≃ {i // c i = j}

namespace restoringParallelCopies_aux_Order
variable {c : Fin r → Fin e} (O : restoringParallelCopies_aux_Order c) (K : Graph v e)
private def restoringParallelCopies_aux_num : PathVertex v O.d ≃ Fin (v + ∑ i, O.d i) :=
  (Equiv.sumCongr (Equiv.refl _) finSigmaFinEquiv).trans finSumFinEquiv
private def restoringParallelCopies_aux_perm : PathSlot O.d ≃ Fin r :=
  (Equiv.sigmaCongrRight O.pos).trans (Equiv.sigmaFiberEquiv c)

private def restoringParallelCopies_aux_embed : Fin v ↪ Fin (v + ∑ i, O.d i) :=
  ⟨fun a ↦ (O.restoringParallelCopies_aux_num (v := v)) (.inl a),fun _ _ h ↦ Sum.inl.inj ((O.restoringParallelCopies_aux_num (v := v)).injective h)⟩

private def restoringParallelCopies_aux_base : Graph (v + ∑ i, O.d i) r :=
  let k := O.restoringParallelCopies_aux_perm.symm
  ⟨fun i ↦ (O.restoringParallelCopies_aux_num (v := v)) (pathNode K O.d (k i).1 (k i).2.castSucc),
   fun i ↦ (O.restoringParallelCopies_aux_num (v := v)) (pathNode K O.d (k i).1 (k i).2.succ)⟩

private theorem restoringParallelCopies_aux_src (j : Fin e) (k : Fin (O.d j+1)) :
    ArcEndpoints.tail (O.restoringParallelCopies_aux_base K) (O.restoringParallelCopies_aux_perm ⟨j,k⟩) = (O.restoringParallelCopies_aux_num (v := v)) (pathNode K O.d j k.castSucc) := by
  dsimp only [restoringParallelCopies_aux_base]; rw [Equiv.symm_apply_apply]

private theorem restoringParallelCopies_aux_dst (j : Fin e) (k : Fin (O.d j+1)) :
    ArcEndpoints.head (O.restoringParallelCopies_aux_base K) (O.restoringParallelCopies_aux_perm ⟨j,k⟩) = (O.restoringParallelCopies_aux_num (v := v)) (pathNode K O.d j k.succ) := by
  dsimp only [restoringParallelCopies_aux_base]; rw [Equiv.symm_apply_apply]

private theorem restoringParallelCopies_aux_loopless (hk : K.Loopless) : (O.restoringParallelCopies_aux_base K).Loopless := by
  intro i
  obtain ⟨⟨j,k⟩,rfl⟩ := O.restoringParallelCopies_aux_perm.surjective i
  rw [O.restoringParallelCopies_aux_src,O.restoringParallelCopies_aux_dst]
  exact (O.restoringParallelCopies_aux_num (v := v)).injective.ne (pathNode_adjacent hk O.d j k)

private theorem restoringParallelCopies_aux_tension (x : Fin r → Binary) :
    Kernel (.cographic _ (O.restoringParallelCopies_aux_base K)) x ↔ Kernel (.cographic _ K) (total c x) := by
  have eq (j) : total c x j = ∑ k, x (O.restoringParallelCopies_aux_perm ⟨j,k⟩) :=
    ((O.pos j).sum_comp (fun i ↦ x i.val)).symm
  constructor
  · rintro ⟨g,hg⟩
    refine ⟨g ∘ O.restoringParallelCopies_aux_embed,fun j ↦ ?_⟩
    let f := fun k ↦ g ((O.restoringParallelCopies_aux_num (v := v)) (pathNode K O.d j k))
    have hh (k : Fin (O.d j + 1)) :
        x (O.restoringParallelCopies_aux_perm ⟨j,k⟩) = f k.succ - f k.castSucc := by
      rw [hg, O.restoringParallelCopies_aux_dst, O.restoringParallelCopies_aux_src]
    rw [eq,path_telescope f _ hh]
    simp [f,pathNode,restoringParallelCopies_aux_embed]; rfl
  · rintro ⟨g,hg⟩
    let y := x ∘ O.restoringParallelCopies_aux_perm
    have ht (j) : ∑ k, y ⟨j,k⟩ = g (ArcEndpoints.head K j) - g (ArcEndpoints.tail K j) := (eq j).symm.trans (hg _)
    refine ⟨pathPot K O.d g y ∘ (O.restoringParallelCopies_aux_num (v := v)).symm,fun i ↦ ?_⟩
    obtain ⟨⟨j,k⟩,rfl⟩ := O.restoringParallelCopies_aux_perm.surjective i
    rw [O.restoringParallelCopies_aux_src,O.restoringParallelCopies_aux_dst]
    simp only [Function.comp_apply, Equiv.symm_apply_apply,pathPot_node K O.d g y ht,
      Fin.val_succ,Fin.val_castSucc,pathPrefix_succ]
    change y ⟨j,k⟩ = _
    abel

private theorem restoringParallelCopies_aux_propagate (hc : (ArcEndpoints.Connected K)) (P : Fin v → Prop)
    (step : ∀ j, P (ArcEndpoints.tail K j) ↔ P (ArcEndpoints.head K j)) (a b : Fin v) : P a ↔ P b := by
  obtain ⟨w⟩ := hc.preconnected a b
  induction w with
  | nil => rfl
  | cons h _ ih =>
    refine Iff.trans ?_ ih
    rw [SimpleGraph.fromRel_adj] at h
    rcases h.2 with ⟨j,rfl,rfl⟩ | ⟨j,rfl,rfl⟩
    · exact step j
    · exact (step j).symm

private theorem restoringParallelCopies_aux_connected (hc : (ArcEndpoints.Connected K)) (D : Graph (v + ∑ i, O.d i) r)
    (he : ∀ i, (ArcEndpoints.tail D i = ArcEndpoints.tail (O.restoringParallelCopies_aux_base K) i ∧ ArcEndpoints.head D i = ArcEndpoints.head (O.restoringParallelCopies_aux_base K) i) ∨
      (ArcEndpoints.tail D i = ArcEndpoints.head (O.restoringParallelCopies_aux_base K) i ∧ ArcEndpoints.head D i = ArcEndpoints.tail (O.restoringParallelCopies_aux_base K) i)) :
    ArcEndpoints.Connected D := by
  obtain ⟨u⟩ := (SimpleGraph.connected_iff _).mp hc |>.2
  let G := SimpleGraph.fromRel fun a b ↦ ∃ i, ArcEndpoints.tail D i = a ∧ ArcEndpoints.head D i = b
  let P := fun a ↦ G.Reachable (O.restoringParallelCopies_aux_embed u) a
  have same (i) : P (ArcEndpoints.tail (O.restoringParallelCopies_aux_base K) i) ↔ P (ArcEndpoints.head (O.restoringParallelCopies_aux_base K) i) := by
    by_cases h : ArcEndpoints.tail (O.restoringParallelCopies_aux_base K) i = ArcEndpoints.head (O.restoringParallelCopies_aux_base K) i
    · rw [h]
    have ha : G.Adj (ArcEndpoints.tail (O.restoringParallelCopies_aux_base K) i) (ArcEndpoints.head (O.restoringParallelCopies_aux_base K) i) := by
      refine ⟨h,?_⟩
      exact (he i).imp (fun g ↦ ⟨i,g⟩) fun g ↦ ⟨i,g⟩
    exact ⟨fun h ↦ h.trans ha.reachable,fun h ↦ h.trans ha.symm.reachable⟩
  have walk (j) (k : Fin (O.d j + 2)) :
      P (O.restoringParallelCopies_aux_embed (ArcEndpoints.tail K j)) ↔ P ((O.restoringParallelCopies_aux_num (v := v)) (pathNode K O.d j k)) := by
    induction k using Fin.induction with
    | zero => simp [pathNode]; rfl
    | succ k ih =>
      have t := same (O.restoringParallelCopies_aux_perm ⟨j,k⟩)
      rw [O.restoringParallelCopies_aux_src,O.restoringParallelCopies_aux_dst] at t
      exact ih.trans t
  have reach (a) : P (O.restoringParallelCopies_aux_embed a) := by
    refine (restoringParallelCopies_aux_propagate K hc (fun v ↦ P (O.restoringParallelCopies_aux_embed v)) ?_ u a).mp .rfl
    intro j
    have h := walk j (Fin.last _)
    simp only [Fin.val_last,pathNode,Nat.add_one_ne_zero,dite_false,dite_true] at h
    exact h
  have all (a) : P a := by
    obtain ⟨a,rfl⟩ := (O.restoringParallelCopies_aux_num (v := v)).surjective a
    rcases a with x|⟨j,k⟩
    · exact reach x
    have hw := (walk j k.succ.castSucc).mp (reach _)
    have hne : k.val + 1 ≠ O.d j + 1 := by omega
    simpa [pathNode,hne,k.isLt.ne] using hw
  exact (SimpleGraph.connected_iff G).mpr
    ⟨fun a b ↦ (all a).symm.trans (all b),⟨O.restoringParallelCopies_aux_embed u⟩⟩

private theorem restoringParallelCopies_aux_tail_eq (j : Fin e) (k : Fin (O.d j+1)) (u : Fin v) :
    ArcEndpoints.tail (O.restoringParallelCopies_aux_base K) (O.restoringParallelCopies_aux_perm ⟨j,k⟩) = O.restoringParallelCopies_aux_embed u ↔ k = 0 ∧ ArcEndpoints.tail K j = u := by
  rw [O.restoringParallelCopies_aux_src]
  change (O.restoringParallelCopies_aux_num (v := v)) _ = (O.restoringParallelCopies_aux_num (v := v)) (.inl u) ↔ _
  rw [(O.restoringParallelCopies_aux_num (v := v)).injective.eq_iff]
  have h : k.val ≠ O.d j + 1 := k.isLt.ne
  by_cases hk : k = 0
  · simp [pathNode,hk]
  have hv : k.val ≠ 0 := fun e ↦ hk (Fin.ext e)
  simp [pathNode,h,hk,hv]

private theorem restoringParallelCopies_aux_head_eq (j : Fin e) (k : Fin (O.d j+1)) (u : Fin v) :
    ArcEndpoints.head (O.restoringParallelCopies_aux_base K) (O.restoringParallelCopies_aux_perm ⟨j,k⟩) = O.restoringParallelCopies_aux_embed u ↔ k = Fin.last _ ∧ ArcEndpoints.head K j = u := by
  rw [O.restoringParallelCopies_aux_dst]
  change (O.restoringParallelCopies_aux_num (v := v)) _ = (O.restoringParallelCopies_aux_num (v := v)) (.inl u) ↔ _
  rw [(O.restoringParallelCopies_aux_num (v := v)).injective.eq_iff]
  by_cases hk : k = Fin.last _
  · simp [pathNode,hk]
  have hv : k.val ≠ O.d j := fun e ↦ hk (Fin.ext e)
  simp [pathNode,hk,hv]

end restoringParallelCopies_aux_Order

variable {c : Fin r → Fin e} {K : Graph v e} {P : Fin r → Fin v → Prop}

private def restoringParallelCopies_aux_fiber (c : Fin r → Fin e) (j : Fin e) :=
  univ.filter fun i ↦ c i = j

private def restoringParallelCopies_aux_d (c : Fin r → Fin e) (j : Fin e) :=
  (restoringParallelCopies_aux_fiber c j).card - 1

/-- Put the two possible marked ends first and last, breaking ties
among the remaining copies by their indices. -/
private def restoringParallelCopies_aux_priority (K : Graph v e) (c : Fin r → Fin e)
    (P : Fin r → Fin v → Prop) (i : Fin r) :=
  if P i (ArcEndpoints.tail K (c i)) then i.val else if P i (ArcEndpoints.head K (c i)) then 2*r+i.val else r+i.val

private theorem restoringParallelCopies_aux_priority_inj :
    Function.Injective (restoringParallelCopies_aux_priority K c P) := by
  intro a b h
  unfold restoringParallelCopies_aux_priority at h
  split_ifs at h <;> omega

private def restoringParallelCopies_aux_before (K : Graph v e) (c : Fin r → Fin e)
    (P : Fin r → Fin v → Prop) (i : Fin r) :=
  (restoringParallelCopies_aux_fiber c (c i)).filter fun a ↦
    restoringParallelCopies_aux_priority K c P a < restoringParallelCopies_aux_priority K c P i

private theorem restoringParallelCopies_aux_strict {i a : Fin r} (h : c i = c a)
    (h' : restoringParallelCopies_aux_priority K c P i < restoringParallelCopies_aux_priority K c P a) :
    (restoringParallelCopies_aux_before K c P i).card <
      (restoringParallelCopies_aux_before K c P a).card := by
  apply card_lt_card
  refine ⟨fun b hb ↦ ?_,fun he ↦ ?_⟩
  · obtain ⟨hb,hb'⟩ := mem_filter.mp hb
    rw [h] at hb
    exact mem_filter.mpr ⟨hb,hb'.trans h'⟩
  have hm : i ∈ restoringParallelCopies_aux_before K c P a :=
    mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,h⟩,h'⟩
  exact (lt_irrefl _) (mem_filter.mp (he hm)).2

private theorem restoringParallelCopies_aux_card (h : Pins K c P) (j) :
    (restoringParallelCopies_aux_fiber c j).card = restoringParallelCopies_aux_d c j + 1 := by
  obtain ⟨i,hi⟩ := h.onto j
  have : 0 < (restoringParallelCopies_aux_fiber c j).card :=
    card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  unfold restoringParallelCopies_aux_d
  omega

private def restoringParallelCopies_aux_rank (h : Pins K c P) (j : Fin e) (i : {i // c i = j}) :
    Fin (restoringParallelCopies_aux_d c j + 1) :=
  ⟨(restoringParallelCopies_aux_before K c P i.val).card, by
    rw [← restoringParallelCopies_aux_card h j]
    conv_rhs => rw [← i.property]
    apply card_lt_card
    refine ⟨filter_subset _ _,fun he ↦ ?_⟩
    exact (lt_irrefl _) (mem_filter.mp (he (mem_filter.mpr ⟨mem_univ i.val,rfl⟩))).2⟩

private def restoringParallelCopies_aux_order (h : Pins K c P) :
    restoringParallelCopies_aux_Order c where
  d := restoringParallelCopies_aux_d c
  pos j := (Equiv.ofBijective (restoringParallelCopies_aux_rank h j) (by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    refine ⟨?_,by rw [Fintype.card_subtype,Fintype.card_fin]; exact restoringParallelCopies_aux_card h j⟩
    intro a b he
    have he' := congrArg Fin.val he
    rcases lt_trichotomy (restoringParallelCopies_aux_priority K c P a.val)
        (restoringParallelCopies_aux_priority K c P b.val) with e|e|e
    · exact ((restoringParallelCopies_aux_strict (a.2.trans b.2.symm) e).ne he').elim
    · exact Subtype.ext (restoringParallelCopies_aux_priority_inj e)
    exact ((restoringParallelCopies_aux_strict (b.2.trans a.2.symm) e).ne he'.symm).elim)).symm

private def restoringParallelCopies_aux_graph (h : Pins K c P) :
    Graph (v + ∑ j, restoringParallelCopies_aux_d c j) r :=
  let B := (restoringParallelCopies_aux_order h).restoringParallelCopies_aux_base K
  let flip := fun i ↦ P i (ArcEndpoints.tail K (c i))
  ⟨fun i ↦ if flip i then ArcEndpoints.head B i else ArcEndpoints.tail B i,
   fun i ↦ if flip i then ArcEndpoints.tail B i else ArcEndpoints.head B i⟩

private theorem restoringParallelCopies_aux_subdivide (hc : ArcEndpoints.Connected K) (hl : K.Loopless)
    (h : Pins K c P) :
    let D := restoringParallelCopies_aux_graph h
    ∃ a : Fin v ↪ Fin (v + ∑ j, restoringParallelCopies_aux_d c j),
      ArcEndpoints.Connected D ∧ D.Loopless ∧
      (∀ i u, P i u → ArcEndpoints.head D i = a u) ∧
      (∀ u, (∃ i, P i u) → ∀ i, (ArcEndpoints.tail D i = a u ∨ ArcEndpoints.head D i = a u) → P i u) ∧
      ∀ x : Vec Binary r, Kernel (.cographic _ D) x ↔ Kernel (.cographic v K) (total c x) := by
  let O := restoringParallelCopies_aux_order h
  let d := restoringParallelCopies_aux_d c
  have first (j) (i : {i // c i = j}) (hi : P i.val (ArcEndpoints.tail K j)) : O.pos j 0 = i := by
    apply (O.pos j).eq_symm_apply.mp
    apply Fin.ext
    change 0 = (restoringParallelCopies_aux_before K c P i.val).card
    refine (card_eq_zero.mpr (eq_empty_of_forall_notMem ?_)).symm
    intro a ha
    obtain ⟨hca,lt⟩ := mem_filter.mp ha
    have ca := (mem_filter.mp hca).2.trans i.2
    unfold restoringParallelCopies_aux_priority at lt
    rw [ca,i.2,ite_eq_left hi] at lt
    split at lt
    next hh => exact (lt_irrefl _) (by rwa [h.apart _ _ _ hh hi (ca.trans i.2.symm)] at lt)
    split at lt <;> omega
  have last (j) (i : {i // c i = j}) (hi : P i.val (ArcEndpoints.head K j)) : O.pos j (Fin.last _) = i := by
    apply (O.pos j).eq_symm_apply.mp
    apply Fin.ext
    change d j = (restoringParallelCopies_aux_before K c P i.val).card
    have nt : ¬ P i.val (ArcEndpoints.tail K j) := fun hh ↦ hl j (h.only _ _ _ hh hi)
    have eq : restoringParallelCopies_aux_before K c P i.val =
        (restoringParallelCopies_aux_fiber c j).erase i.val := by
      ext a
      simp only [restoringParallelCopies_aux_before,mem_filter,mem_erase,i.2]
      constructor
      · exact fun ⟨ha,lt⟩ ↦ ⟨fun e ↦ by rw [e] at lt; exact (lt_irrefl _) lt,ha⟩
      rintro ⟨hn,ha⟩
      have ca := (mem_filter.mp ha).2
      have nh : ¬ P a (ArcEndpoints.head K j) := fun hh ↦ hn (h.apart _ _ _ hh hi (ca.trans i.2.symm))
      refine ⟨ha,?_⟩
      unfold restoringParallelCopies_aux_priority
      rw [ca,i.2,ite_eq_right nt,ite_eq_left hi,ite_eq_right nh]
      split <;> omega
    rw [eq,card_erase_of_mem (show i.val ∈ restoringParallelCopies_aux_fiber c j from mem_filter.mpr ⟨mem_univ _,i.2⟩)]
    rfl
  let B := O.restoringParallelCopies_aux_base K
  let flip := fun i ↦ P i (ArcEndpoints.tail K (c i))
  let D := restoringParallelCopies_aux_graph h
  have he (i) : (ArcEndpoints.tail D i = ArcEndpoints.tail B i ∧ ArcEndpoints.head D i = ArcEndpoints.head B i) ∨
      (ArcEndpoints.tail D i = ArcEndpoints.head B i ∧ ArcEndpoints.head D i = ArcEndpoints.tail B i) := by
    by_cases h : flip i <;> simp [D,restoringParallelCopies_aux_graph,flip,B,O] at h ⊢ <;> simp [h]
  have restoringParallelCopies_aux_src (i) (hi : P i (ArcEndpoints.tail K (c i))) : ArcEndpoints.tail B i = O.restoringParallelCopies_aux_embed (ArcEndpoints.tail K (c i)) := by
    have hp : O.restoringParallelCopies_aux_perm ⟨c i,0⟩ = i := congrArg Subtype.val (first (c i) ⟨i,rfl⟩ hi)
    exact (congrArg (ArcEndpoints.tail B) hp.symm).trans ((O.restoringParallelCopies_aux_tail_eq K ..).mpr ⟨rfl,rfl⟩)
  have restoringParallelCopies_aux_dst (i) (hi : P i (ArcEndpoints.head K (c i))) : ArcEndpoints.head B i = O.restoringParallelCopies_aux_embed (ArcEndpoints.head K (c i)) := by
    have hp : O.restoringParallelCopies_aux_perm ⟨c i,Fin.last _⟩ = i := congrArg Subtype.val (last (c i) ⟨i,rfl⟩ hi)
    exact (congrArg (ArcEndpoints.head B) hp.symm).trans ((O.restoringParallelCopies_aux_head_eq K ..).mpr ⟨rfl,rfl⟩)
  refine ⟨O.restoringParallelCopies_aux_embed,O.restoringParallelCopies_aux_connected K hc D he,?_,?_,?_,
    fun x ↦ (oriented he x).trans (O.restoringParallelCopies_aux_tension K x)⟩
  · intro i
    rcases he i with ⟨a,b⟩|⟨a,b⟩ <;> rw [a,b]
    · exact O.restoringParallelCopies_aux_loopless K hl i
    exact (O.restoringParallelCopies_aux_loopless K hl i).symm
  · intro i u hi
    change (if flip i then ArcEndpoints.tail B i else ArcEndpoints.head B i) = _
    split
    next h' => exact (restoringParallelCopies_aux_src i h').trans (congrArg O.restoringParallelCopies_aux_embed (h.only i _ _ h' hi))
    next h' =>
      rcases h.meets i u hi with rfl | rfl
      · exact (h' hi).elim
      exact restoringParallelCopies_aux_dst i hi
  · intro u hu i hi
    have hb : ArcEndpoints.tail B i = O.restoringParallelCopies_aux_embed u ∨ ArcEndpoints.head B i = O.restoringParallelCopies_aux_embed u := by
      rcases he i with ⟨a,b⟩|⟨a,b⟩ <;> rw [a,b] at hi
      · exact hi
      exact hi.symm
    obtain ⟨⟨j,k⟩,rfl⟩ := O.restoringParallelCopies_aux_perm.surjective i
    rcases hb with t|t
    · obtain ⟨rfl,rfl⟩ := (O.restoringParallelCopies_aux_tail_eq K ..).mp t
      obtain ⟨i,hi,ci⟩ := h.covers _ hu j (.inl rfl)
      have ht : O.restoringParallelCopies_aux_perm ⟨j,0⟩ = i := congrArg Subtype.val (first j ⟨i,ci⟩ hi)
      rwa [ht]
    · obtain ⟨rfl,rfl⟩ := (O.restoringParallelCopies_aux_head_eq K ..).mp t
      obtain ⟨i,hi,ci⟩ := h.covers _ hu j (.inr rfl)
      have ht : O.restoringParallelCopies_aux_perm ⟨j,Fin.last _⟩ = i := congrArg Subtype.val (last j ⟨i,ci⟩ hi)
      rwa [ht]

end Restore

/-! ### Numbered bags, marker forms and projection -/

namespace Restore.Layout
open Finset Bonds

variable {m l : ℕ} {A : Mat ℤ p n} {K : Graph v n}
  {f : Fin m → Fin n} {T : Fin k → Fin 3 ↪ Fin m} (L : Layout l A K f T)

private def restoringParallelCopies_aux_build : L.Main := by
  let h := restoringParallelCopies_aux_subdivide L.core.2.2.2.2.1 (noLoops L.core) L.pins
  let a := h.choose
  have hc := h.choose_spec.1
  have hl := h.choose_spec.2.1
  have hp := h.choose_spec.2.2.1
  have ha := h.choose_spec.2.2.2.1
  have he := h.choose_spec.2.2.2.2
  refine ⟨_,restoringParallelCopies_aux_graph L.pins,hc,hl,he,fun z ↦
    ⟨a (L.center z),L.core,he,L.key_surj,?_,?_,hl,?_,?_⟩⟩
  · intro i j h
    simp only [Function.comp_apply,key_fresh] at h
    exact (L.edge z).injective h
  · rw [show L.key ∘ L.fresh z = L.edge z from funext (L.key_fresh z)]
    exact L.tri z
  · rintro _ ⟨j,rfl⟩
    exact hp _ _ ⟨z,j,rfl,rfl⟩
  · intro i hi
    obtain ⟨z',j,hj,hz⟩ := ha _ ⟨_,z,0,rfl,rfl⟩ i hi
    exact ⟨j,by rwa [← L.center.injective hz]⟩

end Restore.Layout

open Finset Restore

private structure restoringParallelCopies_aux_Task where
  p : ℕ
  n : ℕ
  v : ℕ
  m : ℕ
  k : ℕ
  A : Mat ℤ p n
  K : Graph v n
  f : Fin m → Fin n
  T : Fin k → Fin 3 ↪ Fin m
  hc : CographicPiece A K
  hm : MarkedCopies A f T

namespace restoringParallelCopies_aux_Task
variable (I : restoringParallelCopies_aux_Task)

private def restoringParallelCopies_aux_size := I.p + I.n + I.v + I.m + I.k
private def restoringParallelCopies_aux_input := restorationInput I.A I.K I.f I.T

private def restoringParallelCopies_aux_center (i : Fin I.k) :=
  let a := I.f (I.T i 0)
  if CenteredAt I.K I.f (I.T i) (ArcEndpoints.tail I.K a)
  then ArcEndpoints.tail I.K a else ArcEndpoints.head I.K a

private theorem restoringParallelCopies_aux_star (i) : CenteredAt I.K I.f (I.T i) (I.restoringParallelCopies_aux_center i) := by
  obtain ⟨z,hz⟩ := markedBonds I.A I.K _ I.f I.T I.hc I.hm i
  unfold restoringParallelCopies_aux_center
  dsimp only
  split
  · assumption
  next h =>
    rcases (hz (I.f (I.T i 0))).mp ⟨0,rfl⟩ with e | e
    · rw [e]; exact hz
    exact (h (e.symm ▸ hz)).elim

/-- The largest marker index at each center represents the whole batch. -/
private def restoringParallelCopies_aux_reps :=
  univ.filter fun i ↦ ∀ j, I.restoringParallelCopies_aux_center j = I.restoringParallelCopies_aux_center i → j ≤ i

private abbrev restoringParallelCopies_aux_l := I.restoringParallelCopies_aux_reps.card
private def restoringParallelCopies_aux_rep (z : Fin I.restoringParallelCopies_aux_l) := I.restoringParallelCopies_aux_reps.orderEmbOfFin rfl z

private def restoringParallelCopies_aux_centers : Fin I.restoringParallelCopies_aux_l ↪ Fin I.v where
  toFun z := I.restoringParallelCopies_aux_center (I.restoringParallelCopies_aux_rep z)
  inj' := by
    have m (z) : I.restoringParallelCopies_aux_rep z ∈ I.restoringParallelCopies_aux_reps := I.restoringParallelCopies_aux_reps.orderEmbOfFin_mem rfl z
    intro x y he
    exact (I.restoringParallelCopies_aux_reps.orderEmbOfFin rfl).injective (le_antisymm
      ((mem_filter.mp (m y)).2 _ he) ((mem_filter.mp (m x)).2 _ he.symm))

private theorem restoringParallelCopies_aux_exists (i) : ∃ z, I.restoringParallelCopies_aux_centers z = I.restoringParallelCopies_aux_center i := by
  have h : ∃ j, I.restoringParallelCopies_aux_center j = I.restoringParallelCopies_aux_center i := ⟨i,rfl⟩
  have m : pick h ∈ I.restoringParallelCopies_aux_reps := mem_filter.mpr
    ⟨mem_univ _,fun j hj ↦ le_pick h (hj.trans (pick_spec h))⟩
  have hx : pick h ∈ Set.range I.restoringParallelCopies_aux_rep := by
    change pick h ∈ Set.range (I.restoringParallelCopies_aux_reps.orderEmbOfFin rfl)
    rw [range_orderEmbOfFin]
    exact m
  obtain ⟨z,hz⟩ := hx
  exact ⟨z,(congrArg I.restoringParallelCopies_aux_center hz).trans (pick_spec h)⟩

private def restoringParallelCopies_aux_node (i) := pick (I.restoringParallelCopies_aux_exists i)

private theorem restoringParallelCopies_aux_match (i) : I.restoringParallelCopies_aux_centers (I.restoringParallelCopies_aux_node i) = I.restoringParallelCopies_aux_center i :=
  pick_spec (I.restoringParallelCopies_aux_exists i)

private theorem restoringParallelCopies_aux_inj (i) : Function.Injective (I.f ∘ I.T i) := by
  have eq := (I.hm.2.2 i).1.1
  have inj := card_image_iff.mp (show (univ.image (I.f ∘ I.T i)).card =
    (univ : Finset (Fin 3)).card by simpa using eq)
  exact fun _ _ he ↦ inj (mem_univ _) (mem_univ _) he

private def restoringParallelCopies_aux_edge (z : Fin I.restoringParallelCopies_aux_l) : Fin 3 ↪ Fin I.n :=
  ⟨I.f ∘ I.T (I.restoringParallelCopies_aux_rep z),I.restoringParallelCopies_aux_inj _⟩

private theorem restoringParallelCopies_aux_find (i j) : ∃ a, I.f (I.T i a) = I.restoringParallelCopies_aux_edge (I.restoringParallelCopies_aux_node i) j := by
  apply (I.restoringParallelCopies_aux_star i _).mpr
  rw [← I.restoringParallelCopies_aux_match]
  exact (I.restoringParallelCopies_aux_star (I.restoringParallelCopies_aux_rep (I.restoringParallelCopies_aux_node i)) _).mp ⟨j,rfl⟩

private def restoringParallelCopies_aux_layout : Layout I.restoringParallelCopies_aux_l I.A I.K I.f I.T where
  core := I.hc
  onto := I.hm.1
  center := I.restoringParallelCopies_aux_centers
  node := I.restoringParallelCopies_aux_node
  used z := ⟨I.restoringParallelCopies_aux_rep z,I.restoringParallelCopies_aux_centers.injective (I.restoringParallelCopies_aux_match _)⟩
  edge := I.restoringParallelCopies_aux_edge
  tri z := (I.hm.2.2 (I.restoringParallelCopies_aux_rep z)).1
  star z := I.restoringParallelCopies_aux_star (I.restoringParallelCopies_aux_rep z)
  reorder i := Equiv.ofBijective (fun j ↦ pick (I.restoringParallelCopies_aux_find i j)) (by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_,rfl⟩
    intro a b he
    dsimp only at he
    apply (I.restoringParallelCopies_aux_edge _).injective
    rw [← pick_spec (I.restoringParallelCopies_aux_find i a),← pick_spec (I.restoringParallelCopies_aux_find i b),he])
  atEdge i j := pick_spec (I.restoringParallelCopies_aux_find i j)
  disjoint := I.hm.2.1

private abbrev restoringParallelCopies_aux_r := I.restoringParallelCopies_aux_layout.r
private abbrev restoringParallelCopies_aux_key := I.restoringParallelCopies_aux_layout.key
private abbrev restoringParallelCopies_aux_pin := I.restoringParallelCopies_aux_layout.tagged
private abbrev restoringParallelCopies_aux_main := I.restoringParallelCopies_aux_layout.restoringParallelCopies_aux_build
private def restoringParallelCopies_aux_tree := Restore.join (I.restoringParallelCopies_aux_layout.bags I.restoringParallelCopies_aux_main)

private theorem restoringParallelCopies_aux_added : AddedNodes I.K I.f I.T I.restoringParallelCopies_aux_tree := by
  let J := {u : Fin (I.restoringParallelCopies_aux_l+1) // u ≠ 0}
  have existsIndex (u : J) : ∃ j, u.val = Fin.succ j := by
    obtain ⟨u,hu⟩ := u
    cases u using Fin.cases with
    | zero => exact (hu rfl).elim
    | succ j => exact ⟨j,rfl⟩
  choose j hj using existsIndex
  refine ⟨fun u ↦ I.restoringParallelCopies_aux_centers (j u),fun u ↦ ⟨I.restoringParallelCopies_aux_rep (j u),I.restoringParallelCopies_aux_star _⟩,?_⟩
  intro z x hx y hy
  have he := I.restoringParallelCopies_aux_centers.injective (Eq.trans hx (Eq.symm hy))
  exact Subtype.ext ((hj x).trans ((congrArg Fin.succ he).trans (hj y).symm))

private theorem restoringParallelCopies_aux_count : ∑ u, I.restoringParallelCopies_aux_tree.cols u = I.m + 6 * I.restoringParallelCopies_aux_l := by
  let L := I.restoringParallelCopies_aux_layout
  have m : L.loose.card + I.k*3 = I.m := by
    have h := Fintype.card_congr L.all
    rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin] at h
    rwa [← Fintype.card_fin L.loose.card,← Fintype.card_congr L.freeMap]
  have group : ∑ z, (L.group z).card = I.k := by
    simpa [Layout.group] using sum_fiberwise univ L.node (fun _ ↦ (1 : ℕ))
  rw [Fin.sum_univ_succ]
  change L.loose.card + I.restoringParallelCopies_aux_l*3 + ∑ z, ((L.group z).card+1)*3 = _
  rw [← sum_mul,sum_add_distrib,group,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  omega

end restoringParallelCopies_aux_Task

namespace restoringParallelCopies_aux_Task
variable {Ω : Type} {E : Env Ω} {I : Ω → restoringParallelCopies_aux_Task}

/-! ### Locating the centers and matching each old marker to its star -/

private abbrev restoringParallelCopies_aux_Read (E : Env Ω) (I : Ω → restoringParallelCopies_aux_Task) :=
  SP E (fun u ↦ (I u).restoringParallelCopies_aux_input)

private theorem restoringParallelCopies_aux_nP (h : restoringParallelCopies_aux_Read E I) :
    SP E (fun u ↦ .idx (I u).n) := h.snd.fst.snd.fst.len
private theorem restoringParallelCopies_aux_mP (h : restoringParallelCopies_aux_Read E I) :
    SP E (fun u ↦ .idx (I u).m) := h.snd.snd.fst.len
private theorem restoringParallelCopies_aux_kP (h : restoringParallelCopies_aux_Read E I) :
    SP E (fun u ↦ .idx (I u).k) := h.snd.snd.snd.len

private theorem restoringParallelCopies_aux_tailP (h : restoringParallelCopies_aux_Read E I) {i : ∀ u, Fin (I u).n}
    (hi : SP E (fun u ↦ .idx (i u).val)) :
    SP E (fun u ↦ .rat (ArcEndpoints.tail (I u).K (i u)).val) :=
  h.snd.fst.snd.fst.get hi

private theorem restoringParallelCopies_aux_headP (h : restoringParallelCopies_aux_Read E I) {i : ∀ u, Fin (I u).n}
    (hi : SP E (fun u ↦ .idx (i u).val)) :
    SP E (fun u ↦ .rat (ArcEndpoints.head (I u).K (i u)).val) :=
  h.snd.fst.snd.snd.get hi

private theorem restoringParallelCopies_aux_copyP (h : restoringParallelCopies_aux_Read E I) {i : ∀ u, Fin (I u).k} {j : Ω → Fin 3}
    (hi : SP E (fun u ↦ .idx (i u).val)) (hj : SP E (fun u ↦ .idx (j u).val)) :
    SP E (fun u ↦ .idx ((I u).T (i u) (j u)).val) :=
  (h.snd.snd.snd.get hi).get hj

private theorem restoringParallelCopies_aux_classP (h : restoringParallelCopies_aux_Read E I) {i : ∀ u, Fin (I u).k} {j : Ω → Fin 3}
    (hi : SP E (fun u ↦ .idx (i u).val)) (hj : SP E (fun u ↦ .idx (j u).val)) :
    SP E (fun u ↦ .idx ((I u).f ((I u).T (i u) (j u))).val) :=
  h.snd.snd.fst.get (restoringParallelCopies_aux_copyP h hi hj)

private theorem restoringParallelCopies_aux_eqVertex {V : Ω → ℕ} {a b : ∀ u, Fin (V u)}
    (ha : SP E (fun u ↦ .rat (a u).val)) (hb : SP E (fun u ↦ .rat (b u).val)) :
    SP E (fun u ↦ .bit (decide (a u = b u))) :=
  (ha.eqQ hb).iff fun u ↦ by simp [Fin.ext_iff]

private theorem restoringParallelCopies_aux_centerP (h : restoringParallelCopies_aux_Read E I) {i : ∀ u, Fin (I u).k}
    (hi : SP E (fun u ↦ .idx (i u).val)) :
    SP E (fun u ↦ .rat ((I u).restoringParallelCopies_aux_center (i u)).val) := by
  let a u := (I u).f ((I u).T (i u) 0)
  let z u := ArcEndpoints.tail (I u).K (a u)
  have ha := restoringParallelCopies_aux_classP h hi (j := fun _ ↦ 0) (Run.zero E)
  have hz : SP E (fun u ↦ .rat (z u).val) := restoringParallelCopies_aux_tailP h ha
  have test : SP E (fun u ↦ .bit (decide (CenteredAt (I u).K (I u).f ((I u).T (i u)) (z u)))) := by
    refine ((restoringParallelCopies_aux_nP h).all (R := fun u e ↦
      (∃ j, (I u).f ((I u).T (i u) j) = e) ↔
        ArcEndpoints.head (I u).K e = z u ∨ ArcEndpoints.tail (I u).K e = z u) ?_).iff fun _ ↦ Iff.rfl
    intro D l he
    have inRange := (Run.const D 3).any (R := fun b j ↦
      (I b.1).f ((I b.1).T (i b.1) j) = b.2) fun _ r hj ↦
      (restoringParallelCopies_aux_classP (h.pull (r.trans l)) (hi.pull (r.trans l)) hj).eqFin (he.pull r)
    have incident := (restoringParallelCopies_aux_eqVertex (restoringParallelCopies_aux_headP (h.pull l) he) (hz.pull l)).disj
      (restoringParallelCopies_aux_eqVertex (restoringParallelCopies_aux_tailP (h.pull l) he) (hz.pull l))
    exact ((inRange.imp incident).conj (incident.imp inRange)).iff fun _ ↦ iff_iff_implies_and_implies.symm
  refine (test.ite hz (restoringParallelCopies_aux_headP h ha)).congr fun u ↦ ?_
  unfold restoringParallelCopies_aux_center
  dsimp only [a,z]
  split <;> rfl

private theorem restoringParallelCopies_aux_repsP (h : restoringParallelCopies_aux_Read E I) :
    SP E (fun u ↦ .mask (I u).restoringParallelCopies_aux_reps) := by
  refine (restoringParallelCopies_aux_kP h).mask fun D l hi ↦ ?_
  have hv := restoringParallelCopies_aux_centerP (h.pull l) hi
  refine ((restoringParallelCopies_aux_kP (h.pull l)).all (R := fun a j ↦
    (I a.1).restoringParallelCopies_aux_center j = (I a.1).restoringParallelCopies_aux_center a.2 → j ≤ a.2) ?_).iff fun a ↦ by
      simp only [restoringParallelCopies_aux_reps,mem_filter,mem_univ,true_and]
  intro F r hj
  exact (restoringParallelCopies_aux_eqVertex (restoringParallelCopies_aux_centerP (h.pull (r.trans l)) hj) (hv.pull r)).imp
    ((hj.le (hi.pull r)).iff fun _ ↦ Iff.rfl)

private theorem restoringParallelCopies_aux_lP (h : restoringParallelCopies_aux_Read E I) :
    SP E (fun u ↦ .idx (I u).restoringParallelCopies_aux_l) := (restoringParallelCopies_aux_repsP h).card

private theorem restoringParallelCopies_aux_repP (h : restoringParallelCopies_aux_Read E I) {z : ∀ u, Fin (I u).restoringParallelCopies_aux_l}
    (hz : SP E (fun u ↦ .idx (z u).val)) :
    SP E (fun u ↦ .idx ((I u).restoringParallelCopies_aux_rep (z u)).val) :=
  ((restoringParallelCopies_aux_repsP h).orderedIndices (fun _ ↦ rfl)).indexAt hz

private theorem restoringParallelCopies_aux_nodeP (h : restoringParallelCopies_aux_Read E I) {i : ∀ u, Fin (I u).k}
    (hi : SP E (fun u ↦ .idx (i u).val)) :
    SP E (fun u ↦ .idx ((I u).restoringParallelCopies_aux_node (i u)).val) := by
  refine (restoringParallelCopies_aux_lP h).selectIndex (R := fun u z ↦
    (I u).restoringParallelCopies_aux_centers z = (I u).restoringParallelCopies_aux_center (i u)) (fun u ↦ (I u).restoringParallelCopies_aux_exists _) ?_
  intro D l hz
  exact restoringParallelCopies_aux_eqVertex (restoringParallelCopies_aux_centerP (h.pull l) (restoringParallelCopies_aux_repP (h.pull l) hz)) ((restoringParallelCopies_aux_centerP h hi).pull l)

private theorem restoringParallelCopies_aux_edgeP (h : restoringParallelCopies_aux_Read E I) {z : ∀ u, Fin (I u).restoringParallelCopies_aux_l} {j : Ω → Fin 3}
    (hz : SP E (fun u ↦ .idx (z u).val)) (hj : SP E (fun u ↦ .idx (j u).val)) :
    SP E (fun u ↦ .idx ((I u).restoringParallelCopies_aux_edge (z u) (j u)).val) :=
  restoringParallelCopies_aux_classP h (restoringParallelCopies_aux_repP h hz) hj

private theorem restoringParallelCopies_aux_oldP (h : restoringParallelCopies_aux_Read E I) {i : ∀ u, Fin (I u).k} {j : Ω → Fin 3}
    (hi : SP E (fun u ↦ .idx (i u).val)) (hj : SP E (fun u ↦ .idx (j u).val)) :
    SP E (fun u ↦ .idx ((I u).restoringParallelCopies_aux_layout.old (i u,j u)).val) := by
  have e := restoringParallelCopies_aux_edgeP h (restoringParallelCopies_aux_nodeP h hi) hj
  refine restoringParallelCopies_aux_copyP h hi (j := fun u ↦ pick ((I u).restoringParallelCopies_aux_find (i u) (j u))) ?_
  refine (Run.const E 3).selectIndex (R := fun u a ↦
    (I u).f ((I u).T (i u) a) = (I u).restoringParallelCopies_aux_edge ((I u).restoringParallelCopies_aux_node (i u)) (j u))
      (fun u ↦ (I u).restoringParallelCopies_aux_find _ _) ?_
  intro D l ha
  exact (restoringParallelCopies_aux_classP (h.pull l) (hi.pull l) ha).eqFin (e.pull l)

private theorem restoringParallelCopies_aux_groupP (h : restoringParallelCopies_aux_Read E I) {z : ∀ u, Fin (I u).restoringParallelCopies_aux_l}
    (hz : SP E (fun u ↦ .idx (z u).val)) :
    SP E (fun u ↦ .mask ((I u).restoringParallelCopies_aux_layout.group (z u))) := by
  refine (restoringParallelCopies_aux_kP h).mask fun D l hi ↦ ?_
  exact ((restoringParallelCopies_aux_nodeP (h.pull l) hi).eqFin (hz.pull l)).iff fun a ↦ by
    simp only [Layout.group,mem_filter,mem_univ,true_and]; rfl

private theorem restoringParallelCopies_aux_looseP (h : restoringParallelCopies_aux_Read E I) :
    SP E (fun u ↦ .mask (I u).restoringParallelCopies_aux_layout.loose) := by
  refine (restoringParallelCopies_aux_mP h).mask fun D l ha ↦ ?_
  have used := (restoringParallelCopies_aux_kP (h.pull l)).any (R := fun a i ↦
    ∃ j, (I a.1).restoringParallelCopies_aux_layout.old (i,j) = a.2) fun G r hi ↦ by
      refine (Run.const G 3).any ?_
      intro J s hj
      exact (restoringParallelCopies_aux_oldP (h.pull (s.trans (r.trans l))) (hi.pull s) hj).eqFin (ha.pull (s.trans r))
  exact used.neg.iff fun a ↦ by simp [Layout.loose,Set.mem_range]

private theorem restoringParallelCopies_aux_rP (h : restoringParallelCopies_aux_Read E I) :
    SP E (fun u ↦ .idx (I u).restoringParallelCopies_aux_r) :=
  (restoringParallelCopies_aux_looseP h).card.add ((restoringParallelCopies_aux_lP h).mul (Run.const E 3))

/-! ### Numbering the free columns and the fresh triples in the root bag -/

private abbrev restoringParallelCopies_aux_baseBag (J : restoringParallelCopies_aux_Task) := J.restoringParallelCopies_aux_layout.base J.restoringParallelCopies_aux_main

/-- The class and optional original column of a segment in the root bag. -/
private def restoringParallelCopies_aux_record (J : restoringParallelCopies_aux_Task) (a : Fin J.restoringParallelCopies_aux_r) : Value :=
  .pair (.idx (J.restoringParallelCopies_aux_key a).val) (.occurrence (J.restoringParallelCopies_aux_baseBag.name a))

private theorem restoringParallelCopies_aux_freeRecord (J : restoringParallelCopies_aux_Task) (a : Fin J.restoringParallelCopies_aux_r)
    (i : Fin J.restoringParallelCopies_aux_layout.loose.card) (e : a.val = i.val) :
    J.restoringParallelCopies_aux_record a =
      let b := J.restoringParallelCopies_aux_layout.loose.orderEmbOfFin rfl i
      .pair (.idx (J.f b).val) (.pair (.bit true) (.idx b.val)) := by
  have ha : a = J.restoringParallelCopies_aux_layout.root (.inl (J.restoringParallelCopies_aux_layout.freeMap.symm i)) := by
    apply Fin.ext
    refine e.trans ?_
    change i.val = (J.restoringParallelCopies_aux_layout.freeMap (J.restoringParallelCopies_aux_layout.freeMap.symm i)).val
    rw [Equiv.apply_symm_apply]
  rw [ha,restoringParallelCopies_aux_record,restoringParallelCopies_aux_key,Layout.key_free]
  unfold restoringParallelCopies_aux_baseBag Bag.name
  erw [Layout.baseAt]
  rfl

private theorem restoringParallelCopies_aux_freshRecord (J : restoringParallelCopies_aux_Task) (a : Fin J.restoringParallelCopies_aux_r)
    (b : Fin (J.restoringParallelCopies_aux_l*3)) (e : a.val = J.restoringParallelCopies_aux_layout.loose.card + b.val) :
    J.restoringParallelCopies_aux_record a =
      .pair (.idx (J.restoringParallelCopies_aux_edge (finProdFinEquiv.symm b).1 (finProdFinEquiv.symm b).2).val)
        (.pair (.bit false) (.idx 0)) := by
  have ha : a = J.restoringParallelCopies_aux_layout.fresh (finProdFinEquiv.symm b).1 (finProdFinEquiv.symm b).2 := by
    apply Fin.ext
    refine e.trans ?_
    change _ = J.restoringParallelCopies_aux_layout.loose.card + (finProdFinEquiv (finProdFinEquiv.symm b)).val
    rw [Equiv.apply_symm_apply]
  rw [ha,restoringParallelCopies_aux_record,restoringParallelCopies_aux_key,Layout.key_fresh,Layout.fresh_eq]
  unfold restoringParallelCopies_aux_baseBag Bag.name
  erw [Layout.baseAt]
  rfl

private theorem restoringParallelCopies_aux_recordP (h : restoringParallelCopies_aux_Read E I) {a : ∀ u, Fin (I u).restoringParallelCopies_aux_r}
    (ha : SP E (fun u ↦ .idx (a u).val)) :
    SP E (fun u ↦ (I u).restoringParallelCopies_aux_record (a u)) := by
  have mask := restoringParallelCopies_aux_looseP h
  let P := fun u ↦ (a u).val < (I u).restoringParallelCopies_aux_layout.loose.card
  refine (ha.lt mask.card).branchOn ?_ ?_
  · intro D l
    let i := fun u : {u // P u} ↦ (⟨(a u.1).val,u.2⟩ : Fin (I u.1).restoringParallelCopies_aux_layout.loose.card)
    let b := fun u ↦ (I u.1).restoringParallelCopies_aux_layout.loose.orderEmbOfFin rfl (i u)
    have hb := ((mask.pull l).orderedIndices (fun _ ↦ rfl)).indexAt (s := i) (ha.pull l)
    have hf := ((h.pull l).snd.snd.fst.get (i := b) hb)
    exact (hf.both ((Run.yes D).both hb)).congr fun u ↦ ((I u.1).restoringParallelCopies_aux_freeRecord _ (i u) rfl).symm
  intro D l
  let b := fun u : {u // ¬ P u} ↦ (⟨(a u.1).val - (I u.1).restoringParallelCopies_aux_layout.loose.card,by
    have h := u.2
    unfold P at h
    have hl : (a u.1).val < (I u.1).restoringParallelCopies_aux_layout.loose.card + (I u.1).restoringParallelCopies_aux_l*3 := (a u.1).2
    omega⟩ : Fin ((I u.1).restoringParallelCopies_aux_l*3))
  have hb : SP D (fun u ↦ .idx (b u).val) := (ha.pull l).sub (mask.card.pull l)
  have hz := (Run.const D 3).unpackRow ((restoringParallelCopies_aux_lP h).pull l) hb
  have hj := (Run.const D 3).unpackVertex ((restoringParallelCopies_aux_lP h).pull l) hb
  exact ((restoringParallelCopies_aux_edgeP (h.pull l) hz hj).both ((Run.no D).both (Run.zero D))).congr
    fun u ↦ ((I u.1).restoringParallelCopies_aux_freshRecord _ (b u) (Nat.add_sub_of_le (not_lt.mp u.2)).symm).symm

private theorem restoringParallelCopies_aux_freshP (h : restoringParallelCopies_aux_Read E I) {z : ∀ u, Fin (I u).restoringParallelCopies_aux_l} {j : Ω → Fin 3}
    (hz : SP E (fun u ↦ .idx (z u).val)) (hj : SP E (fun u ↦ .idx (j u).val)) :
    SP E (fun u ↦ .idx ((I u).restoringParallelCopies_aux_layout.fresh (z u) (j u)).val) :=
  (restoringParallelCopies_aux_looseP h).card.add ((Run.const E 3).packIndex hz hj)

/-! ### Computing the order and length of each subdivided path -/

private theorem restoringParallelCopies_aux_pinP (h : restoringParallelCopies_aux_Read E I) {a : ∀ u, Fin (I u).restoringParallelCopies_aux_r} {x : ∀ u, Fin (I u).v}
    (ha : SP E (fun u ↦ .idx (a u).val)) (hx : SP E (fun u ↦ .rat (x u).val)) :
    SP E (fun u ↦ .bit (decide ((I u).restoringParallelCopies_aux_pin (a u) (x u)))) := by
  refine ((restoringParallelCopies_aux_lP h).any (R := fun u z ↦ ∃ j, (I u).restoringParallelCopies_aux_layout.fresh z j = a u ∧
    (I u).restoringParallelCopies_aux_centers z = x u) ?_).iff fun _ ↦ Iff.rfl
  intro D l hz
  have hc := restoringParallelCopies_aux_centerP (h.pull l) (restoringParallelCopies_aux_repP (h.pull l) hz)
  refine (Run.const D 3).any ?_
  intro F r hj
  exact ((restoringParallelCopies_aux_freshP (h.pull (r.trans l)) (hz.pull r) hj).eqFin (ha.pull (r.trans l))).conj
    (restoringParallelCopies_aux_eqVertex (hc.pull r) (hx.pull (r.trans l)))

private theorem restoringParallelCopies_aux_priorityP (h : restoringParallelCopies_aux_Read E I) {a : ∀ u, Fin (I u).restoringParallelCopies_aux_r}
    (ha : SP E (fun u ↦ .idx (a u).val)) :
    SP E (fun u ↦ .idx (restoringParallelCopies_aux_priority (I u).K (I u).restoringParallelCopies_aux_key (I u).restoringParallelCopies_aux_pin (a u))) := by
  have key : SP E (fun u ↦ .idx ((I u).restoringParallelCopies_aux_key (a u)).val) := (restoringParallelCopies_aux_recordP h ha).fst
  have r := restoringParallelCopies_aux_rP h
  exact (restoringParallelCopies_aux_pinP h ha (restoringParallelCopies_aux_tailP h key)).iteIdx ha ((restoringParallelCopies_aux_pinP h ha (restoringParallelCopies_aux_headP h key)).iteIdx
    (((Run.const E 2).mul r).add ha) (r.add ha))

private theorem restoringParallelCopies_aux_fiberP (h : restoringParallelCopies_aux_Read E I) {j : ∀ u, Fin (I u).n}
    (hj : SP E (fun u ↦ .idx (j u).val)) :
    SP E (fun u ↦ .mask (restoringParallelCopies_aux_fiber (I u).restoringParallelCopies_aux_key (j u))) := by
  refine (restoringParallelCopies_aux_rP h).mask fun D l hi ↦ ?_
  exact ((restoringParallelCopies_aux_recordP (h.pull l) hi).fst.eqFin (hj.pull l)).iff fun _ ↦ by simp [restoringParallelCopies_aux_fiber]

private theorem restoringParallelCopies_aux_beforeP (h : restoringParallelCopies_aux_Read E I) {a : ∀ u, Fin (I u).restoringParallelCopies_aux_r}
    (ha : SP E (fun u ↦ .idx (a u).val)) :
    SP E (fun u ↦ .idx (restoringParallelCopies_aux_before (I u).K (I u).restoringParallelCopies_aux_key (I u).restoringParallelCopies_aux_pin (a u)).card) := by
  have mask := restoringParallelCopies_aux_fiberP h (restoringParallelCopies_aux_recordP h ha).fst
  refine Run.card ((restoringParallelCopies_aux_rP h).mask fun D l hi ↦ ?_)
  exact (((mask.pull l).mem hi).conj ((restoringParallelCopies_aux_priorityP (h.pull l) hi).lt
    ((restoringParallelCopies_aux_priorityP h ha).pull l))).iff fun _ ↦ by simp only [restoringParallelCopies_aux_before,mem_filter]

private theorem restoringParallelCopies_aux_dP (h : restoringParallelCopies_aux_Read E I) {j : ∀ u, Fin (I u).n}
    (hj : SP E (fun u ↦ .idx (j u).val)) :
    SP E (fun u ↦ .idx (restoringParallelCopies_aux_d (I u).restoringParallelCopies_aux_key (j u))) :=
  (restoringParallelCopies_aux_fiberP h hj).card.sub (Run.one E)

private theorem restoringParallelCopies_aux_totalP (h : restoringParallelCopies_aux_Read E I) :
    SP E (fun u ↦ .idx (∑ j, restoringParallelCopies_aux_d (I u).restoringParallelCopies_aux_key j)) :=
  (restoringParallelCopies_aux_nP h).sumIdx fun _ l hj ↦ restoringParallelCopies_aux_dP (h.pull l) hj

private theorem restoringParallelCopies_aux_prefixP (h : restoringParallelCopies_aux_Read E I) {j : ∀ u, Fin (I u).n}
    (hj : SP E (fun u ↦ .idx (j u).val)) :
    SP E (fun u ↦ .idx (∑ i : Fin (j u).val, restoringParallelCopies_aux_d (I u).restoringParallelCopies_aux_key (Fin.castLE (j u).2.le i))) :=
  hj.sumIdx fun _ l hi ↦ restoringParallelCopies_aux_dP (h.pull l) (j := fun a ↦ Fin.castLE (j a.1).2.le a.2) hi

end restoringParallelCopies_aux_Task

/-! ### Converting path positions into vertex indices -/

namespace Restore
open private pathNode from GroupOptimization.GroupConstrainedIP.Lemmas.Restore.Subdivision
variable {e r : ℕ} {c : Fin r → Fin e} {K : Graph v e} {P : Fin r → Fin v → Prop}

private def restoringParallelCopies_aux_address (K : Graph v e) (c : Fin r → Fin e) (j : Fin e) (t : ℕ) :=
  if t = 0 then (ArcEndpoints.tail K j).val else
  if t = restoringParallelCopies_aux_d c j + 1 then (ArcEndpoints.head K j).val else
  v + ((∑ i : Fin j.val, restoringParallelCopies_aux_d c (Fin.castLE j.2.le i)) + (t-1))

private theorem restoringParallelCopies_aux_address_eq (h : Pins K c P) (j : Fin e) (t : Fin (restoringParallelCopies_aux_d c j + 2)) :
    ((restoringParallelCopies_aux_order h).restoringParallelCopies_aux_num (v := v) (pathNode K (restoringParallelCopies_aux_d c) j t)).val =
      restoringParallelCopies_aux_address K c j t.val := by
  unfold pathNode restoringParallelCopies_aux_address
  split_ifs
  · rfl
  · rfl
  change v + (finSigmaFinEquiv (n := restoringParallelCopies_aux_d c) ⟨j,⟨t.val-1,_⟩⟩).val = _
  rw [finSigmaFinEquiv_apply]

private theorem restoringParallelCopies_aux_ends (h : Pins K c P) (i : Fin r) :
    let k := (restoringParallelCopies_aux_before K c P i).card
    let a := restoringParallelCopies_aux_address K c (c i) k
    let b := restoringParallelCopies_aux_address K c (c i) (k+1)
    let flip := P i (ArcEndpoints.tail K (c i))
    (ArcEndpoints.tail (restoringParallelCopies_aux_graph h) i).val = (if flip then b else a) ∧
    (ArcEndpoints.head (restoringParallelCopies_aux_graph h) i).val = (if flip then a else b) := by
  let O := restoringParallelCopies_aux_order h
  let k := restoringParallelCopies_aux_rank h (c i) ⟨i,rfl⟩
  have he : O.restoringParallelCopies_aux_perm ⟨c i,k⟩ = i :=
    congrArg Subtype.val ((O.pos (c i)).apply_symm_apply ⟨i,rfl⟩)
  have ht : (ArcEndpoints.tail (O.restoringParallelCopies_aux_base K) i).val = restoringParallelCopies_aux_address K c (c i) k.val :=
    (congrArg Fin.val ((congrArg (ArcEndpoints.tail (O.restoringParallelCopies_aux_base K)) he.symm).trans
      (O.restoringParallelCopies_aux_src K _ _))).trans (restoringParallelCopies_aux_address_eq h (c i) k.castSucc)
  have hh : (ArcEndpoints.head (O.restoringParallelCopies_aux_base K) i).val = restoringParallelCopies_aux_address K c (c i) (k.val+1) :=
    (congrArg Fin.val ((congrArg (ArcEndpoints.head (O.restoringParallelCopies_aux_base K)) he.symm).trans
      (O.restoringParallelCopies_aux_dst K _ _))).trans (restoringParallelCopies_aux_address_eq h (c i) k.succ)
  by_cases hf : P i (ArcEndpoints.tail K (c i))
  · simp only [restoringParallelCopies_aux_graph,hf,ite_true]; exact ⟨hh,ht⟩
  simp only [restoringParallelCopies_aux_graph,hf,ite_false]; exact ⟨ht,hh⟩
end Restore

namespace restoringParallelCopies_aux_Task
variable {Ω : Type} {E : Env Ω} {I : Ω → restoringParallelCopies_aux_Task}

private theorem restoringParallelCopies_aux_addressP (h : restoringParallelCopies_aux_Read E I) {j : ∀ u, Fin (I u).n} {t : Ω → ℕ}
    (hj : SP E (fun u ↦ .idx (j u).val)) (ht : SP E (fun u ↦ .idx (t u))) :
    SP E (fun u ↦ .rat (restoringParallelCopies_aux_address (I u).K (I u).restoringParallelCopies_aux_key (j u) (t u))) := by
  have mid := h.snd.fst.fst.addQ (((restoringParallelCopies_aux_prefixP h hj).add (ht.sub (Run.one E))).castQ)
  refine ((ht.eq (Run.zero E)).ite (restoringParallelCopies_aux_tailP h hj)
    ((ht.eq ((restoringParallelCopies_aux_dP h hj).add (Run.one E))).ite (restoringParallelCopies_aux_headP h hj) mid)).congr fun u ↦ ?_
  simp only [restoringParallelCopies_aux_address,Nat.cast_ite,Nat.cast_add]
  split_ifs <;> rfl

private theorem restoringParallelCopies_aux_endsP (h : restoringParallelCopies_aux_Read E I) {a : ∀ u, Fin (I u).restoringParallelCopies_aux_r}
    (ha : SP E (fun u ↦ .idx (a u).val)) :
    SP E (fun u ↦ .pair (.rat (ArcEndpoints.tail (I u).restoringParallelCopies_aux_main.D (a u)).val)
      (.rat (ArcEndpoints.head (I u).restoringParallelCopies_aux_main.D (a u)).val)) := by
  have key : SP E (fun u ↦ .idx ((I u).restoringParallelCopies_aux_key (a u)).val) := (restoringParallelCopies_aux_recordP h ha).fst
  have k := restoringParallelCopies_aux_beforeP h ha
  have x := restoringParallelCopies_aux_addressP h key k
  have y := restoringParallelCopies_aux_addressP h key (k.add (Run.one E))
  have flip := restoringParallelCopies_aux_pinP h ha (restoringParallelCopies_aux_tailP h key)
  refine ((flip.ite y x).both (flip.ite x y)).congr fun u ↦ ?_
  obtain ⟨ht,hh⟩ := restoringParallelCopies_aux_ends (I u).restoringParallelCopies_aux_layout.pins (a u)
  change _ = Value.pair (.rat (ArcEndpoints.tail (restoringParallelCopies_aux_graph (I u).restoringParallelCopies_aux_layout.pins) (a u)).val)
    (.rat (ArcEndpoints.head (restoringParallelCopies_aux_graph (I u).restoringParallelCopies_aux_layout.pins) (a u)).val)
  rw [ht,hh]
  split <;> rfl

private theorem restoringParallelCopies_aux_pair {x y : Ω → Value} (a : SP E x) (b : SP E y) :
    SP E (fun u ↦ .pair (x u) (y u)) := a.both b

private theorem restoringParallelCopies_aux_rootDisplayP (h : restoringParallelCopies_aux_Read E I) :
    SP E (fun u ↦ .signedDisplay (I u).restoringParallelCopies_aux_baseBag.D) := by
  have count : SP E (fun u ↦ .rat ((I u).v + ∑ j, restoringParallelCopies_aux_d (I u).restoringParallelCopies_aux_key j : ℕ)) :=
    (h.snd.fst.fst.addQ (restoringParallelCopies_aux_totalP h).castQ).congr fun _ ↦ by rw [Nat.cast_add]
  refine (Run.one E).both (count.both (restoringParallelCopies_aux_pair ?_ ?_))
  · exact (restoringParallelCopies_aux_rP h).vec fun _ l hi ↦ (restoringParallelCopies_aux_endsP (h.pull l) hi).fst
  exact (restoringParallelCopies_aux_rP h).vec fun _ l hi ↦ (restoringParallelCopies_aux_endsP (h.pull l) hi).snd

private theorem restoringParallelCopies_aux_leafNone (J : restoringParallelCopies_aux_Task) (z : Fin J.restoringParallelCopies_aux_l)
    (b : Fin (J.restoringParallelCopies_aux_layout.s z)) (e : (finProdFinEquiv.symm b).1.val = 0) :
    (J.restoringParallelCopies_aux_layout.side z).name b = none := by
  have he : b = J.restoringParallelCopies_aux_layout.leaf z (none,(finProdFinEquiv.symm b).2) := by
    apply finProdFinEquiv.symm.injective
    change _ = finProdFinEquiv.symm (finProdFinEquiv (0,(finProdFinEquiv.symm b).2))
    rw [Equiv.symm_apply_apply]
    exact Prod.ext (Fin.ext e) rfl
  unfold Bag.name
  rw [he,Layout.sideAt]
  rfl

private theorem restoringParallelCopies_aux_leafSome (J : restoringParallelCopies_aux_Task) (z : Fin J.restoringParallelCopies_aux_l)
    (b : Fin (J.restoringParallelCopies_aux_layout.s z)) (i : Fin (J.restoringParallelCopies_aux_layout.group z).card)
    (e : (finProdFinEquiv.symm b).1.val = i.val + 1) :
    (J.restoringParallelCopies_aux_layout.side z).name b =
      some (J.restoringParallelCopies_aux_layout.old (((J.restoringParallelCopies_aux_layout.group z).orderEmbOfFin rfl i),
        (finProdFinEquiv.symm b).2)) := by
  have he : b = J.restoringParallelCopies_aux_layout.leaf z (some ((J.restoringParallelCopies_aux_layout.groupMap z).symm i),
      (finProdFinEquiv.symm b).2) := by
    apply finProdFinEquiv.symm.injective
    change _ = finProdFinEquiv.symm (finProdFinEquiv
      ((finSuccEquiv _).symm (some ((J.restoringParallelCopies_aux_layout.groupMap z)
        ((J.restoringParallelCopies_aux_layout.groupMap z).symm i))),(finProdFinEquiv.symm b).2))
    rw [Equiv.symm_apply_apply,Equiv.apply_symm_apply,finSuccEquiv_symm_some]
    exact Prod.ext (Fin.ext e) rfl
  unfold Bag.name
  conv_lhs => rw [he,Layout.sideAt]
  rfl

/-! ### Reading the triangle nodes -/

private theorem restoringParallelCopies_aux_sP (h : restoringParallelCopies_aux_Read E I) {z : ∀ u, Fin (I u).restoringParallelCopies_aux_l}
    (hz : SP E (fun u ↦ .idx (z u).val)) :
    SP E (fun u ↦ .idx ((I u).restoringParallelCopies_aux_layout.s (z u))) :=
  ((restoringParallelCopies_aux_groupP h hz).card.add (Run.one E)).mul (Run.const E 3)

private theorem restoringParallelCopies_aux_sideNameP (h : restoringParallelCopies_aux_Read E I) {z : ∀ u, Fin (I u).restoringParallelCopies_aux_l}
    {b : ∀ u, Fin ((I u).restoringParallelCopies_aux_layout.s (z u))} (hz : SP E (fun u ↦ .idx (z u).val))
    (hb : SP E (fun u ↦ .idx (b u).val)) :
    SP E (fun u ↦ .occurrence (((I u).restoringParallelCopies_aux_layout.side (z u)).name (b u))) := by
  have grp := restoringParallelCopies_aux_groupP h hz
  have count := grp.card.add (Run.one E)
  have hi := (Run.const E 3).unpackRow count hb
  have hj := (Run.const E 3).unpackVertex count hb
  refine (hi.eq (Run.zero E)).branchOn ?_ ?_
  · intro D l
    refine ((Run.no D).both (Run.zero D)).congr fun u ↦ ?_
    erw [restoringParallelCopies_aux_leafNone (I u.1) (z u.1) (b u.1) u.2]
    rfl
  intro D l
  let row := fun u ↦ (finProdFinEquiv.symm (b u)).1
  let t := fun u : {u // (row u).val ≠ 0} ↦
    (⟨(row u.1).val-1,by
      have := u.2
      have h : (row u.1).val < ((I u.1).restoringParallelCopies_aux_layout.group (z u.1)).card + 1 := (row u.1).2
      omega⟩ : Fin ((I u.1).restoringParallelCopies_aux_layout.group (z u.1)).card)
  let a := fun u ↦ ((I u.1).restoringParallelCopies_aux_layout.group (z u.1)).orderEmbOfFin rfl (t u)
  have ht := ((grp.pull l).orderedIndices (fun _ ↦ rfl)).indexAt (s := t)
    ((hi.pull l).sub (Run.one D))
  refine ((Run.yes D).both (restoringParallelCopies_aux_oldP (h.pull l) (i := a) ht (hj.pull l))).congr fun u ↦ ?_
  have e : (row u.1).val = (t u).val+1 := (Nat.sub_add_cancel (Nat.pos_of_ne_zero u.2)).symm
  erw [restoringParallelCopies_aux_leafSome (I u.1) (z u.1) (b u.1) (t u) e]
  rfl

private theorem restoringParallelCopies_aux_sideDisplayP (h : restoringParallelCopies_aux_Read E I) {z : ∀ u, Fin (I u).restoringParallelCopies_aux_l}
    (hz : SP E (fun u ↦ .idx (z u).val)) :
    SP E (fun u ↦ .signedDisplay ((I u).restoringParallelCopies_aux_layout.side (z u)).D) := by
  have count := (restoringParallelCopies_aux_groupP h hz).card.add (Run.one E)
  refine (Run.zero E).both (((Run.const E 3).castQ).both (restoringParallelCopies_aux_pair ?_ ?_))
  · refine (restoringParallelCopies_aux_sP h hz).vec fun D l hb ↦ ?_
    exact ((Run.const D 3).unpackVertex (count.pull l) hb).castQ
  refine (restoringParallelCopies_aux_sP h hz).vec fun D l hb ↦ ?_
  have hj := (Run.const D 3).unpackVertex (count.pull l) hb
  refine ((hj.eq (Run.const D 2)).iteIdx (Run.zero D) (hj.add (Run.one D))).castQ.congr fun u ↦ ?_
  have eq (j : Fin 3) : (if j.val = 2 then 0 else j.val + 1) = (j+1).val := by fin_cases j <;> rfl
  rw [eq]
  rfl

/-! ### Encoding the bags and their incidence tree -/

private def restoringParallelCopies_aux_body {m l : ℕ} (B : Restore.Bag m l) :=
  Value.pair (.signedDisplay B.D)
    (.pair (.vec B.e fun i ↦ .occurrence (B.name i))
      (.pair (.vec m fun a ↦ .occurrence (B.pos a))
        (.vec l fun j ↦ .bagSlot (B.mark j))))

/-- Search the column names to compute the inverse position array. -/
private theorem restoringParallelCopies_aux_position {m l : Ω → ℕ} {B : ∀ u, Restore.Bag (m u) (l u)}
    {a : ∀ u, Fin (m u)}
    (names : SP E (fun u ↦ .vec (B u).e fun i ↦ .occurrence ((B u).name i)))
    (ha : SP E (fun u ↦ .idx (a u).val)) :
    SP E (fun u ↦ .occurrence ((B u).pos (a u))) := by
  let R := fun u i ↦ (B u).name i = some (a u)
  have test : SP E (fun u ↦ .vec (B u).e fun i ↦ .bit (decide (R u i))) := by
    refine names.len.vec fun D s hi ↦ ?_
    have entry := (names.pull s).get (i := fun i ↦ i.2) hi
    refine (entry.fst.holds.conj (entry.snd.eq (ha.pull s))).iff fun u ↦ ?_
    unfold R
    cases (B u.1).name u.2 <;> simp [Fin.ext_iff]
  have existsName := names.len.any (R := R) fun _ s hi ↦ (test.pull s).get (i := fun i ↦ i.2) hi
  refine existsName.branchOn ?_ ?_
  · intro D s
    have good := (names.len.pull s).selectIndex (R := fun u ↦ R u.1) (fun u ↦ u.2)
      fun _ r hi ↦ (test.pull (r.trans s)).get (i := fun i ↦ i.2) hi
    refine ((Run.yes D).both good).congr fun u ↦ ?_
    rw [((B u.1).inverse _ _).mp (pick_spec u.2)]
    rfl
  intro D s
  refine ((Run.no D).both (Run.zero D)).congr fun u ↦ ?_
  cases he : (B u.1).pos (a u.1) with
  | none => rfl
  | some i => exact (u.2 ⟨i,((B u.1).inverse i _).mpr he⟩).elim

private theorem restoringParallelCopies_aux_bodyP {m l : Ω → ℕ} {B : ∀ u, Restore.Bag (m u) (l u)}
    (hm : SP E (fun u ↦ .idx (m u))) (display : SP E (fun u ↦ .signedDisplay (B u).D))
    (names : SP E (fun u ↦ .vec (B u).e fun i ↦ .occurrence ((B u).name i)))
    (slots : SP E (fun u ↦ .vec (l u) fun j ↦ .bagSlot ((B u).mark j))) :
    SP E (fun u ↦ restoringParallelCopies_aux_body (B u)) :=
  display.both (names.both ((hm.vec (x := fun u a ↦ .occurrence ((B u).pos a))
    fun _ s ha ↦ restoringParallelCopies_aux_position (B := fun i : Steps m ↦ B i.1) (names.pull s) ha).both slots))

private theorem restoringParallelCopies_aux_baseP (h : restoringParallelCopies_aux_Read E I) :
    SP E (fun u ↦ restoringParallelCopies_aux_body (I u).restoringParallelCopies_aux_baseBag) := by
  refine restoringParallelCopies_aux_bodyP (restoringParallelCopies_aux_mP h) (restoringParallelCopies_aux_rootDisplayP h) ?_ ?_
  · exact (restoringParallelCopies_aux_rP h).vec fun _ s hi ↦ (restoringParallelCopies_aux_recordP (h.pull s) hi).snd
  refine (restoringParallelCopies_aux_lP h).vec fun D s hz ↦ restoringParallelCopies_aux_pair (Run.const D 3) ?_
  exact (Run.const D 3).vec fun _ r hj ↦ restoringParallelCopies_aux_freshP (h.pull (r.trans s)) (hz.pull r) hj

private theorem restoringParallelCopies_aux_sideP (h : restoringParallelCopies_aux_Read E I) {z : ∀ u, Fin (I u).restoringParallelCopies_aux_l}
    (hz : SP E (fun u ↦ .idx (z u).val)) :
    SP E (fun u ↦ restoringParallelCopies_aux_body ((I u).restoringParallelCopies_aux_layout.side (z u))) := by
  refine restoringParallelCopies_aux_bodyP (restoringParallelCopies_aux_mP h) (restoringParallelCopies_aux_sideDisplayP h hz) ?_ ?_
  · exact (restoringParallelCopies_aux_sP h hz).vec fun _ s hi ↦ restoringParallelCopies_aux_sideNameP (h.pull s) (hz.pull s) hi
  refine (restoringParallelCopies_aux_lP h).vec fun D s hi ↦ ?_
  have arm := (Run.const D 3).both ((Run.const D 3).vec (x := fun _ i ↦ .idx i.val)
    fun _ _ hj ↦ hj)
  refine ((hi.eqFin (hz.pull s)).ite arm ((Run.zero D).both (Run.no D))).congr fun u ↦ ?_
  dsimp only [Layout.side]
  split
  · simp [Value.bagSlot,Triples.arm,Layout.leaf,finProdFinEquiv_apply_val]
  rfl

private theorem restoringParallelCopies_aux_program (h : restoringParallelCopies_aux_Read E I) :
    SP E (fun u ↦ (I u).restoringParallelCopies_aux_tree.encode) := by
  have hl := restoringParallelCopies_aux_lP h
  refine restoringParallelCopies_aux_pair (restoringParallelCopies_aux_pair (Run.zero E) ?_) ?_
  · exact hl.vec fun D _ hj ↦ (Run.zero D).both (hj.add (Run.one D))
  refine (hl.add (Run.one E)).vec (x := fun u j ↦
    restoringParallelCopies_aux_body ((I u).restoringParallelCopies_aux_layout.bags (I u).restoringParallelCopies_aux_main j)) fun D s hi ↦ ?_
  refine (hi.eq (Run.zero D)).branchOn ?_ ?_
  · intro F r
    refine (restoringParallelCopies_aux_baseP (h.pull (r.trans s))).congr fun u ↦ ?_
    rw [show u.1.2 = 0 from Fin.ext u.2]
    rfl
  intro F r
  let z := fun u : {i : Steps (fun u ↦ (I u).restoringParallelCopies_aux_l + 1) // i.2.val ≠ 0} ↦
    (⟨u.1.2.val - 1,by have := u.2; have h : u.1.2.val < (I u.1.1).restoringParallelCopies_aux_l + 1 := u.1.2.isLt; omega⟩ : Fin (I u.1.1).restoringParallelCopies_aux_l)
  refine (restoringParallelCopies_aux_sideP (h.pull (r.trans s)) (z := z) ((hi.pull r).sub (Run.one F))).congr fun u ↦ ?_
  rw [show u.1.2 = (z u).succ from Fin.ext (Nat.sub_add_cancel (Nat.pos_of_ne_zero u.2)).symm]
  rfl

/-! ### Bounding input storage -/

private theorem restoringParallelCopies_aux_words : Time restoringParallelCopies_aux_size (fun J ↦ J.restoringParallelCopies_aux_input.words) := by
  have hp : Time restoringParallelCopies_aux_size p := Small.base.mono fun J ↦ by unfold restoringParallelCopies_aux_size; omega
  have hn : Time restoringParallelCopies_aux_size n := Small.base.mono fun J ↦ by unfold restoringParallelCopies_aux_size; omega
  have hm : Time restoringParallelCopies_aux_size m := Small.base.mono fun J ↦ by unfold restoringParallelCopies_aux_size; omega
  have hk : Time restoringParallelCopies_aux_size k := Small.base.mono fun J ↦ by unfold restoringParallelCopies_aux_size; omega
  have row := (hn.add hn).add (.const 1)
  have mat : Time restoringParallelCopies_aux_size (fun J ↦ (Value.integerMatrix J.A).words) := by
    refine (((hp.mul row).add hp).add (.const 1)).mono fun J ↦ ?_
    change (Value.mat (J.A.map Int.cast)).words ≤ _
    rw [Value.mat_words]
  have graph : Time restoringParallelCopies_aux_size (fun J ↦ (Value.signedGraph J.K).words) := by
    refine ((Small.const 1).add ((row.add row).add (.const 1)) |>.add (.const 1)).mono fun J ↦ ?_
    simp only [Value.signedGraph,Value.slotIDs,Value.words,Value.rats_words,le_refl]
  have cls : Time restoringParallelCopies_aux_size (fun J ↦ (Value.vec J.m fun i ↦ .idx (J.f i).val).words) :=
    WordCost.vec hm ((hn.pull Sigma.fst).mono fun i ↦ (i.1.f i.2).isLt)
  have marks : Time restoringParallelCopies_aux_size (fun J ↦
      (Value.vec J.k fun i ↦ .vec 3 fun j ↦ .idx (J.T i j).val).words) := by
    refine WordCost.vec hk (WordCost.vec (.const 3) ?_)
    exact ((hm.pull Sigma.fst).pull Sigma.fst).mono fun i ↦ (i.1.1.T i.1.2 i.2).isLt
  exact (mat.add ((graph.add ((cls.add marks).add (.const 1))).add (.const 1))).add (.const 1)

private theorem restoringParallelCopies_aux_width : Time restoringParallelCopies_aux_size (fun J ↦ J.restoringParallelCopies_aux_input.width) := by
  refine (Small.base.add (.const 3)).mono fun J ↦ ?_
  have h (a : ℕ) (ha : a ≤ J.v) : RationalTape.ratSize (a : ℚ) ≤ J.restoringParallelCopies_aux_size + 3 := by
    simp only [RationalTape.ratSize,Rat.num_natCast,Int.natAbs_natCast,Rat.den_natCast]
    have := Nat.size_le_self a
    have : (1 : ℕ).size = 1 := by decide
    unfold restoringParallelCopies_aux_size
    omega
  refine max_le ?_ (max_le ?_ (max_le (Finset.sup_le fun _ _ ↦ Nat.zero_le _)
    (Finset.sup_le fun _ _ ↦ Finset.sup_le fun _ _ ↦ Nat.zero_le _)))
  · change (Value.mat (J.A.map Int.cast)).width ≤ _
    refine le_trans (b := 3) (Value.mat_width fun i j ↦ ?_) (by omega)
    obtain ⟨s,hs⟩ := J.hc.1.apply i j
    change RationalTape.ratSize (J.A i j : ℚ) ≤ 3
    rw [← hs]
    cases s <;> decide
  exact max_le (h _ le_rfl) (max_le (Value.rats_width fun i ↦ h _ (ArcEndpoints.tail J.K i).2.le)
    (Value.rats_width fun i ↦ h _ (ArcEndpoints.head J.K i).2.le))

private def restoringParallelCopies_aux_env : Env restoringParallelCopies_aux_Task :=
  ⟨fun _ ↦ silent,restoringParallelCopies_aux_size,restoringParallelCopies_aux_input,fun _ _ ↦ True,restoringParallelCopies_aux_words,restoringParallelCopies_aux_width⟩

/-! ### Initializing the integer program and counting all vertices -/

private theorem restoringParallelCopies_aux_positive (J : restoringParallelCopies_aux_Task) : 0 < J.n := by
  by_contra hn
  apply J.hc.2.2.2.2.2.1
  refine ⟨J.v,J.K,fun x ↦ ?_⟩
  have hx : x = 0 := by funext i; have := i.2; omega
  rw [hx]
  exact iff_of_true (mulVec_zero _) (mulVec_zero _)

private theorem restoringParallelCopies_aux_nonempty (J : restoringParallelCopies_aux_Task) : J.v ≠ 0 := by
  obtain ⟨a⟩ := (SimpleGraph.connected_iff _).mp J.hc.2.2.2.2.1 |>.2
  exact Nat.ne_of_gt (Nat.zero_lt_of_lt a.2)

private theorem restoringParallelCopies_aux_assembled : Act restoringParallelCopies_aux_env (fun J ↦ J.restoringParallelCopies_aux_tree.encode) := by
  have src : Act restoringParallelCopies_aux_env restoringParallelCopies_aux_input := Act.arg restoringParallelCopies_aux_env rfl
  have v : Act restoringParallelCopies_aux_env (fun J ↦ .rat J.v) := src.snd.fst.fst
  have q : Act restoringParallelCopies_aux_env (fun _ ↦ .rat 1) :=
    (v.pair v).reg .divQ .divQ (fun J ↦ by simp [WithLiterals.Prim.eval,J.restoringParallelCopies_aux_nonempty])
      (fun J ↦ by simp [Prim.eval,J.restoringParallelCopies_aux_nonempty])
  obtain ⟨_,vec⟩ := src.snd.fst.snd.fst
  obtain ⟨_,same⟩ := src
  have pad := same.pair (vec.pair same)
  have start := pad.comp (Seed.Integral.start restoringParallelCopies_aux_positive pad.out)
  have dk := start.comp start.out.first
  have unit := dk.comp dk.out.first
  have arg : restoringParallelCopies_aux_Read restoringParallelCopies_aux_env id := Run.arg restoringParallelCopies_aux_env
  obtain ⟨_,one⟩ := q
  obtain ⟨_,run⟩ := Seed.Integral.simulated ((restoringParallelCopies_aux_program arg).integer (fun _ ↦ rfl))
  exact ⟨_,((unit.pair one).pair same).comp run⟩

private def restoringParallelCopies_aux_vertices (J : restoringParallelCopies_aux_Task) :=
  ∑ u, match J.restoringParallelCopies_aux_tree.display u with
    | .graphic w _ | .cographic w _ => w
    | .matrix _ _ => 0

private theorem restoringParallelCopies_aux_verticesP : Time restoringParallelCopies_aux_size restoringParallelCopies_aux_vertices := by
  have arg : restoringParallelCopies_aux_Read restoringParallelCopies_aux_env id := Run.arg restoringParallelCopies_aux_env
  have hv : Time restoringParallelCopies_aux_size v := Small.base.mono fun J ↦ by unfold restoringParallelCopies_aux_size; omega
  refine ((hv.add (restoringParallelCopies_aux_totalP arg).idx_time).add ((restoringParallelCopies_aux_lP arg).idx_time.mul (.const 3))).mono
    fun J ↦ ?_
  rw [restoringParallelCopies_aux_vertices,Fin.sum_univ_succ]
  change J.v + (∑ j, restoringParallelCopies_aux_d J.restoringParallelCopies_aux_key j) + (∑ _ : Fin J.restoringParallelCopies_aux_l, 3) ≤ _
  simp

end restoringParallelCopies_aux_Task

/-- Claim B.B (Restoring parallel copies). In the final cographic piece of Claim B.A,
construct the full tree in polynomial bit time. Realize the old and fresh triples in
the prescribed graph forms, retain the binary projection and surjectivity of Lemma A.3
and add at most one graphic node per marked-star center. -/
theorem restoringParallelCopies :
    ∃ (q : ICode) (d e : ℕ), ∀ {n p v k : ℕ} (A : Mat ℤ p n) (K : Graph v n)
      (m : ℕ) (f : Fin m → Fin n) (T : Fin k → Fin 3 ↪ Fin m),
      CographicPiece A K → MarkedCopies A f T →
      let size := p+n+v+m+k
      Runs q d e size (restorationInput A K f T) fun out ↦
        ∃ (b l : ℕ) (S : SignedTree m b l), out = S.encode ∧ RestorationSize S ((size+2)^d) ∧
          BinaryTree S ∧ GraphForms S ∧ (∀ i, RealizedMarker S (T i)) ∧
          (∀ x, BinaryProjection S x ↔
            (A.submatrix id f).map (Int.castRingHom Binary) *ᵥ x = 0) ∧
          AddedNodes K f T S := by
  obtain ⟨q,run⟩ := restoringParallelCopies_aux_Task.restoringParallelCopies_aux_assembled
  have fit := run.out
  obtain ⟨t,he,ht,e,hb⟩ := run
  obtain ⟨d,hd⟩ := Time.bound
    (ht.add ((fit.1.add fit.2).add restoringParallelCopies_aux_Task.restoringParallelCopies_aux_verticesP))
  refine ⟨q,d,e,?_⟩
  intro n p v k A K m f T hc hm
  let J : restoringParallelCopies_aux_Task := ⟨p,n,v,m,k,A,K,f,T,hc,hm⟩
  let L := J.restoringParallelCopies_aux_layout
  let B := J.restoringParallelCopies_aux_main
  let l := J.restoringParallelCopies_aux_l
  refine ⟨t J,J.restoringParallelCopies_aux_tree.encode,he J,(Seed.Integral.noCalls (he J)).1,?_,?_,
    l+1,l,J.restoringParallelCopies_aux_tree,rfl,⟨J.restoringParallelCopies_aux_count,?_⟩,
    (L.valid B).treeOk _,L.forms B,
    L.realized B,L.projection B,J.restoringParallelCopies_aux_added⟩
  · rw [one_mul]
    exact (Nat.le_add_right ..).trans (hd J)
  · rw [one_mul]
    exact hb J J.restoringParallelCopies_aux_input.width trivial
  have h := (Nat.le_add_left _ (t J).time).trans (hd J)
  convert h using 1
  · refine congrArg (_ + ·) (Finset.sum_congr rfl fun u _ ↦ ?_)
    cases u using Fin.cases <;> rfl
  · rfl

/-- Claim B.C (Signing two representations). Given TU representations of the same binary
kernel as in the last step of Theorem 5.1, sign the first to match over both ℝ and ℤ.
A true bit negates the corresponding column and a false bit leaves it unchanged. -/
theorem signingTwoRepresentations :
    ∃ (q : ICode) (d e : ℕ), ∀ (n p r : ℕ) (A : Mat ℤ p n) (B : Mat ℤ r n),
      TotallyUnimodular A → TotallyUnimodular B →
      (∀ x, A.map (Int.castRingHom Binary) *ᵥ x = 0 ↔ B.map (Int.castRingHom Binary) *ᵥ x = 0) →
      Runs q d e (p+r+n) (.pair (.idx n) (.pair (.integerMatrix A) (.integerMatrix B))) fun out ↦
        ∃ neg : Fin n → Bool, out = .vec n (fun i ↦ .bit (neg i)) ∧
          let s : Vec ℤ n := fun i ↦ if neg i then -1 else 1
          let M := A * diagonal s
          (∀ x, M *ᵥ x = 0 ↔ B *ᵥ x = 0) ∧
          ∀ x, Circuits.realMat M *ᵥ x = 0 ↔ Circuits.realMat B *ᵥ x = 0 := by
  obtain ⟨q,t,he,ht,e,hb⟩ := Resign.Task.assembled
  obtain ⟨d,hd⟩ := ht.bound
  refine ⟨q,d,e,?_⟩
  intro n p r A B a b h
  let I : Resign.Task := ⟨n,p,r,A,B,a,b,h⟩
  refine ⟨t I,I.answer,he I,(Seed.Integral.noCalls (he I)).1,?_,?_,I.flips,rfl,I.valid⟩
  · rw [one_mul]; exact hd I
  · rw [one_mul]; exact hb I I.src.width le_rfl

end GroupOptimization.GroupConstrainedIP
