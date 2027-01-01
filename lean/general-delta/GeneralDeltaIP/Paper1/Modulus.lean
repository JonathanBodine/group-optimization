import GeneralDeltaIP.Paper1.Update

/-! # A single deterministic program with no supplied period bound -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S1.Slice

open Matrix Finset GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

variable {I : Slice} {m M : ℕ} {xs : List I.Point} {qs : List I.Query} {p : I.Quote}

open Polyhedra IP Certificates Gain.PriceLP TrimodularIP.Program TrimodularIP.Margin
variable {Ω : Type} {E : Env Ω} {A : Ω → Slice} {k : Ω → ℕ}
    {ys : ∀ i, List (A i).Point} {vs : ∀ i, (A i).Point} {ps : ∀ i, (A i).Quote}

open TrimodularIP.RepresentativeCode
variable {D g K R B d : ℕ} {Ξ : Type} {F : Ω → Slice}

theorem iteration (hB : 0 < B) (a : ∀ i, (F i).Admissible D g K R B)
    {q : ∀ i : Call F D g K R B, i.slice.Query}
    (b : Binary Call.input fun i ↦ (q i).encode)
    (s : ∀ i, (q i).sound i.m i.xs ∧ size (q i).encode ≤ (size i.slice.input + 2)^d)
    (π : Ξ → Ω) {src v : Ξ → Value} {k : Ξ → ℕ}
    (arg : Binary src fun i ↦ (F (π i)).input) (state : Binary src v)
    (hv : ∀ i, (F (π i)).Frame (ceiling R g B) d (k i) (v i)) :
    Procedure src fun i ↦ (F (π i)).Frame (ceiling R g B) d (k i + 1) := by
  refine Gain.tagged (A := fun i ↦ (F (π i)).Done (ceiling R g B) d (k i))
    (B := fun i ↦ (F (π i)).History d (k i)) (fun _ z ↦ z.val) (fun _ z ↦ z.val)
    state hv ?_ ?_
  · intro Λ f z t
    have stop : Binary src (fun _ ↦ .bit false) := Act.bool arg.fst.fst.fst false
    exact ((stop.pull f).pair t).result fun i ↦ .inl ⟨⟨_,(z i).2.1,
      (z i).2.2.trans (storage_mono _ _ _)⟩,rfl⟩
  intro Λ f h t
  let c : Λ → Call F D g K R B := fun i ↦
    ⟨π (f i),a _,(h i).m,(h i).xs,_,(h i).pre⟩
  have code : Binary (fun i ↦ src (f i)) (fun i ↦ (q (c i)).encode) :=
    ((arg.pull f).pair t.fst).seq (b.pull c)
  have next := next_code (A := fun i ↦ F (π (f i))) (v := h) (Q := fun i ↦ q (c i))
    (arg.pull f) t code (fun i ↦ (a _).qpos)
  exact next.result fun i ↦ update (a _) hB _ (s (c i)).1 (s (c i)).2

theorem initial (A : Ω → Slice) (d : ℕ) :
    Binary (fun i ↦ (A i).input) fun i ↦ .pair (.bit true) ((A i).start d).val := by
  let src := fun i ↦ (A i).input
  have a : Binary src src := Act.arg _ rfl
  refine Binary.map a.fst.fst a fun E _ ↦ ?_
  exact (Run.yes E).both (((Run.one E).both
    (Run.nil E (fun i ↦ @Value.integerVector (A i).J.n))).both
    (Run.nil E (fun i ↦ @Query.encode (A i))))

theorem footprint (a : ∀ i, (F i).Admissible D g K R B) (d : ℕ)
    (π : Ξ → Ω) {k : Ξ → ℕ} {v : Ξ → Value}
    (le : ∀ i, k i ≤ fuel K R (F (π i)).J.n)
    (p : ∀ i, (F (π i)).Frame (ceiling R g B) d (k i) (v i)) :
    Time (fun i ↦ size (F (π i)).input) (fun i ↦ size (v i)) := by
  let src := fun i ↦ (F (π i)).input
  have h : Binary src src := Act.arg _ rfl
  have n : Time (fun i ↦ size (src i)) (fun i ↦ (F (π i)).J.n) := indexBound (Act.len h.snd.fst)
  have S : Time (fun i ↦ size (src i)) (fun i ↦ (F (π i)).J.S) := indexBound h.fst.snd.snd.fst
  have count := Binary.map h.fst.fst h.snd.fst fun _ x ↦ fuel_code K R x.len
  have len : Time (fun i ↦ size (src i)) k := (indexBound count).mono le
  have e : Time (fun i ↦ size (src i)) (fun i ↦ (F (π i)).entry d) :=
    (Small.base.add (.const 2)).pow d
  have row := (e.add ((n.add n).add (.const 1))).add (.const 5)
  have room := (((((len.add (.const 1)).mul row).add e).add S).add (.const 12)).add (.const 2)
  exact room.mono fun i ↦ frame_size (a _) (p i)

set_option maxHeartbeats 1000000 in
theorem local_program (hD : 0 < D) (hg : 0 < g) (hB : 0 < B)
    (a : ∀ i, (F i).Admissible D g K R B) :
    Procedure (fun i ↦ (F i).input) (fun i ↦ (F i).correct (ceiling R g B)) := by
  obtain ⟨q,d,code,valid⟩ := Call.uniform F hD hg hB K R
  let src := fun i ↦ (F i).input
  let n := fun i ↦ fuel K R (F i).J.n
  let X := fun i j ↦ {v // (F i).Frame (ceiling R g B) d j v}
  let enc := fun i j (v : X i j) ↦ v.val
  let init := fun i ↦ (⟨.pair (.bit true) ((F i).start d).val,
    .inr ⟨_,rfl⟩⟩ : X i 0)
  have arg : Binary src src := Act.arg _ rfl
  have count := Binary.map arg.fst.fst arg.snd.fst fun _ x ↦ fuel_code K R x.len
  have loop : ∃ out : ∀ i, X i (n i), Binary src (fun i ↦ (out i).val) := by
    let f := fun i : States n X ↦ i.1.1
    refine Gain.binaryIterate (n := n) (X := X) (enc := enc) (init := init) count
      (initial F d) (footprint a d f (k := fun i ↦ i.1.2.val)
        (fun i ↦ i.1.2.isLt.le) (fun i ↦ i.2.property)) ?_
    have u := Binary.arg (fun i : States n X ↦ src (f i))
      (fun i ↦ .pair (.idx i.1.2.val) i.2.val)
    have run := iteration hB a code valid f (k := fun i ↦ i.1.2.val)
      u.fst u.snd.snd (fun i ↦ i.2.property)
    obtain ⟨v,t,hv⟩ := Procedure.iff_binary.mp run
    exact ⟨fun i ↦ ⟨_,hv i⟩,t⟩
  obtain ⟨out,hout⟩ := loop
  choose z hz using fun i ↦ complete (a i) (out i).property
  exact (hout.congr hz).snd.result fun i ↦ (z i).property.1

/-- Uniformize over arbitrary numberings as in RegularPricing.Uniform. -/
theorem leastModulus : LeastModulus := by
  intro D g K R B hD hg hB
  by_contra bad
  let T := ICode × ℕ × ℕ
  have fail (t : T) : ∃ I : Slice, I.Admissible D g K R B ∧
      ¬ Runs t.1 t.2.1 t.2.2 (Gain.cost I.input) I.input (I.correct (ceiling R g B)) := by
    by_contra no
    exact bad ⟨t.1,t.2.1,t.2.2,fun I h ↦ not_not.mp fun e ↦ no ⟨I,h,e⟩⟩
  choose F ha hn using fail
  obtain ⟨q,d,e,run⟩ := local_program hD hg hB ha
  exact hn (q,d,e) (run (q,d,e))

end GroupOptimization.GeneralDeltaIP.Paper.S1.Slice
