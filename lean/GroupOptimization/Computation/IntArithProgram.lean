import GroupOptimization.Statements.IntegerTape
import GroupOptimization.Computation.ArithmeticProgram

namespace GroupOptimization.IntegerTape

theorem reach_trans {ι} {f : Option (Word → Bool)} {spec : Calls ι}
    {k s t l u v j z} (h : Reach f spec k s t l u) (g : Reach f spec l u v j z) :
    Reach f spec k s (t ++ v) j z := by
  induction h with
  | refl => exact g
  | next hs _ ih => exact .next hs (ih g)
  | call hs hc _ ih => simpa using Reach.call hs hc (ih g)

private theorem empty_reach {f t k z} {s : Store} (h : Reach f noCalls [] s t k z) :
    t = [] ∧ s = z := by
  cases h with
  | refl => exact ⟨rfl, rfl⟩
  | next hs => cases hs
  | call hs => cases hs

private theorem closed_unique {f k s t l z} (h : Reach f noCalls k s t l z)
    (hl : l = []) {v u} (g : Reach f noCalls k s v [] u) : t = v ∧ z = u := by
  induction h generalizing v u with
  | refl =>
    subst hl
    obtain ⟨hv, hu⟩ := empty_reach g
    exact ⟨hv.symm, hu⟩
  | next hs _ ih =>
    cases g with
    | refl => cases hs
    | next hg ht =>
      rw [hs] at hg
      cases hg
      obtain ⟨rfl, rfl⟩ := ih hl ht
      exact ⟨rfl, rfl⟩
    | call _ hc => exact nomatch hc
  | call _ hc => exact nomatch hc

theorem determinism : Determinism := fun _ _ _ _ _ _ _ h g => closed_unique h rfl g

/-- Transport a single transition to a different continuation representation. -/
private def transport {ι κ : Type} (stack : Stack ι → Stack κ)
    (hole : ι → Stack ι → Step κ) : Step ι → Step κ
  | .next e u k => .next e u (stack k)
  | .call i k => hole i k
  | .fault => .fault
  | .halt => .halt

private theorem primitive_transport {ι κ : Type} (g : Stack ι → Stack κ)
    (hole : ι → Stack ι → Step κ) (k : Stack ι) (f : Option (Word → Bool)) (s : Store) (i : Instr) :
    primitive f s (g k) i = transport g hole (primitive f s k i) := by
  cases i with
  | base i =>
    cases f <;> cases i <;> simp only [primitive, Option.getD, RationalTape.primitive] <;>
      (try split) <;> rfl
  | divmod => simp only [primitive]; split <;> rfl

private theorem step_append {ι} (f : Option (Word → Bool)) (s : Store) {k : Stack ι} (hk : k ≠ [])
    (suffix : Stack ι) : step f s (k ++ suffix) =
      transport (· ++ suffix) (fun i rest => .call i (rest ++ suffix)) (step f s k) := by
  rcases k with _ | ⟨_ | c, k⟩
  · exact (hk rfl).elim
  · rfl
  cases c with
  | op i => exact primitive_transport (· ++ suffix) _ k f s i
  | loop _ => cases hf : s.flag <;> simp [step, hf, transport]
  | skip | seq | branch | invoke | hole => rfl

theorem reach_suffix {f k s t l z} (h : Reach f noCalls k s t l z) (suffix : Stack Empty) :
    Reach f noCalls (k ++ suffix) s t (l ++ suffix) z := by
  induction h with
  | refl => exact .refl _ _
  | call _ hc => exact nomatch hc
  | next hs _ ih =>
    apply Reach.next _ ih
    rw [step_append _ _ (by rintro rfl; cases hs), hs]
    rfl

private theorem uncons_run {f k s t z} (hk : k ≠ [])
    (h : Reach f noCalls k s t [] z) :
    ∃ e u rest v, step f s k = .next e u rest ∧
      t = e :: v ∧ Reach f noCalls rest u v [] z := by
  cases h with
  | refl => exact (hk rfl).elim
  | next hs ht => exact ⟨_, _, _, _, hs, rfl, ht⟩
  | call _ hc => exact nomatch hc

/-- Run a nonempty stack prefix until it first gives control to the suffix. -/
private theorem split_closed {f k suffix s t z}
    (h : Reach f noCalls (k ++ suffix) s t [] z) :
    ∃ v w u, t = v ++ w ∧ Reach f noCalls k s v [] u ∧ Reach f noCalls suffix u w [] z := by
  by_cases hk : k = []
  · subst k
    exact ⟨[], t, s, rfl, .refl _ _, h⟩
  obtain ⟨e, u, rest, v, hs, rfl, ht⟩ := uncons_run (by simp [hk]) h
  rw [step_append _ _ hk] at hs
  cases hs' : step f s k <;> rw [hs'] at hs <;> cases hs
  case next.refl =>
    obtain ⟨v₁, v₂, u₂, rfl, h₁, h₂⟩ := split_closed ht
    exact ⟨_ :: v₁, v₂, _, rfl, .next hs' h₁, h₂⟩
termination_by t.length

private def linked (lib : ℕ → Program) (k : Stack ℕ) : Stack Empty :=
  k.map (Option.map (link lib))

private theorem step_link (lib : ℕ → Program) (f : Option (Word → Bool)) (s : Store) (k : Stack ℕ) :
    step f s (linked lib k) =
      transport (linked lib) (fun i rest =>
        .next (.base .enter) s (some (lib i) :: none :: linked lib rest))
        (step f s k) := by
  rcases k with _ | ⟨_ | c, k⟩
  · rfl
  · rfl
  cases c with
  | op i => exact primitive_transport _ _ _ _ _ _
  | branch | loop => cases hf : s.flag <;> simp [linked, step, link, transport, hf]
  | skip | seq | invoke | hole => rfl

private theorem link_reach (lib : ℕ → Program) {f k s t l z}
    (h : Reach f (fun i => ExecutesWith f (lib i)) k s t l z) :
    Reach f noCalls (linked lib k) s t (linked lib l) z := by
  induction h with
  | refl => exact .refl _ _
  | next hs _ ih =>
    apply Reach.next _ ih
    rw [step_link, hs]
    rfl
  | @call k s i rest inner u t k' z hs run _ ih =>
    apply Reach.next
    · rw [step_link, hs]; rfl
    · exact reach_trans (reach_suffix run (none :: linked lib rest)) (.next rfl ih)

private theorem unlink_run (lib : ℕ → Program) {f k s t z}
    (h : Reach f noCalls (linked lib k) s t [] z) :
    Reach f (fun i => ExecutesWith f (lib i)) k s t [] z := by
  by_cases hk : k = []
  · subst k
    obtain ⟨rfl, rfl⟩ := empty_reach h
    exact .refl _ _
  obtain ⟨e, u, rest, v, hs, rfl, ht⟩ := uncons_run (by simpa [linked] using hk) h
  rw [step_link] at hs
  cases ho : step f s k <;> rw [ho] at hs <;> cases hs
  case next.refl =>
    exact .next ho (unlink_run lib ht)
  case call.refl i rest =>
    obtain ⟨inner, after, entry, rfl, body, tailRun⟩ :=
      split_closed (k := [some (lib i)]) (suffix := none :: linked lib rest) ht
    obtain ⟨retEvent, u', k', rem, hleave, rfl, remRun⟩ := uncons_run (by simp) tailRun
    cases hleave
    exact .call ho body (unlink_run lib remRun)
termination_by t.length
decreasing_by
  all_goals rw [show t = _ :: _ from by assumption]
  · simp
  · rw [show v = _ ++ _ from by assumption, show after = _ :: _ from by assumption]
    simp
    omega

theorem callComposition : CallComposition := by
  intro lib p f s t z
  exact ⟨fun h => link_reach lib h, fun h => unlink_run lib (k := [some p]) h⟩

/-- A live RationalTape primitive either preserves the continuation and driver or faults. -/
private theorem base_cases (i : RationalTape.Instr) (f : Word → Bool) (s : Store) :
    (∃ e u, ∀ {ι : Type} (k : RationalTape.Stack ι),
      RationalTape.primitive i (.live f) s k = .next e u k (.live f)) ∨
    (∀ {ι : Type} (k : RationalTape.Stack ι), RationalTape.primitive i (.live f) s k = .fault) := by
  cases i with
  | field op t a b =>
    by_cases h : op = .div ∧ (s.rat b).read = 0
    · exact Or.inr fun k => by simp [RationalTape.primitive, h]
    · let q := op.value (s.rat a).read (s.rat b).read
      exact Or.inl ⟨.field op q, s.putRat t q, fun k => by simp [RationalTape.primitive, h, q]⟩
  | _ => exact Or.inl ⟨_, _, fun _ => rfl⟩

private def translateBase {ι} (k : Stack ι) : RationalTape.Step Empty → Step ι
  | .next e u _ _ => .next (.base e) u k
  | _ => .fault

private theorem primitive_base_some {ι} (f : Word → Bool) (s : Store) (k : Stack ι)
    (i : RationalTape.Instr) : primitive (some f) s k (.base i) =
      translateBase k (RationalTape.primitive i (.live f) s ([] : RationalTape.Stack Empty)) := by
  cases i <;> rfl

private theorem primitive_base_none {ι} {i : RationalTape.Instr} (hi : i ≠ .ask)
    (s : Store) (k : Stack ι) (f : Word → Bool) :
    primitive none s k (.base i) = primitive (some f) s k (.base i) := by
  cases i with
  | ask => exact (hi rfl).elim
  | field op t a b =>
    by_cases hr : op = .div ∧ (s.rat b).read = 0 <;> simp [primitive, RationalTape.primitive, hr]
  | _ => rfl

private theorem fits_base_live {f k s e z rest b} (i : RationalTape.Instr)
    (hs : primitive (some f) s (k : Stack Empty) (.base i) = .next e z rest)
    (hin : Fits s b) (hw : ∀ x ∈ e.rationals, RationalTape.ratSize x ≤ b) : Fits z b := by
  rw [primitive_base_some] at hs
  rcases base_cases i f s with ⟨ev, u, hu⟩ | hf
  · rw [hu] at hs
    cases hs
    have hr : RationalTape.Reach f RationalTape.noCalls [some (.op i)] s [ev] [] z :=
      .next (hu []) (.refl _ _)
    apply RationalTape.prefixSizes _ _ _ _ _ _ _ hr hin
    intro x hx
    apply hw x
    cases he : ev.rational with
    | none => simp [he] at hx
    | some => simpa [Event.rationals, he] using hx
  · rw [hf] at hs
    cases hs

private theorem fits_primitive {o k s e z rest b} (i : Instr)
    (hs : primitive o s (k : Stack Empty) i = .next e z rest)
    (hin : Fits s b) (hw : ∀ x ∈ e.rationals, RationalTape.ratSize x ≤ b) : Fits z b := by
  cases i with
  | base i =>
    cases o with
    | some f => exact fits_base_live i hs hin hw
    | none =>
      by_cases hi : i = .ask
      · subst i; cases hs
      · rw [primitive_base_none hi _ _ (fun _ => false)] at hs
        exact fits_base_live i hs hin hw
  | divmod =>
    simp only [primitive] at hs
    split at hs
    · cases hs
    · cases hs
      exact RationalTape.fits_putRat (RationalTape.fits_putRat hin _ (hw _ (by simp [Event.rationals]))) _
        (hw _ (by simp [Event.rationals]))

private theorem fits_step {o k s e z rest b}
    (hs : step o s (k : Stack Empty) = .next e z rest) (hin : Fits s b)
    (hw : ∀ x ∈ e.rationals, RationalTape.ratSize x ≤ b) : Fits z b := by
  rcases k with _ | ⟨_ | c, k⟩
  · cases hs
  · cases hs; exact hin
  cases c <;> try exact fits_primitive _ hs hin hw
  all_goals cases hs
  all_goals exact hin

theorem prefixSizes : PrefixSizes := by
  intro o k rest s z t b h
  induction h with
  | refl => exact fun hin _ => hin
  | call _ hc => exact nomatch hc
  | next hs _ ih =>
    intro hin hw
    exact ih (fits_step hs hin (hw _ List.mem_cons_self))
      (fun e he => hw e (List.mem_cons_of_mem _ he))

private def liftStack (k : RationalTape.Stack Empty) : Stack Empty := k.map (Option.map liftTape)

/-- Each step on a lifted closed stack is either a shared halt, a shared fault, or a
shared step emitting one base event. This also preserves the oracle on the RationalTape side. -/
private theorem lift_step_cases (f : Word → Bool) (s : Store) (k : RationalTape.Stack Empty) :
    (RationalTape.step (.live f) s k = .halt ∧ step (some f) s (liftStack k) = .halt) ∨
    (RationalTape.step (.live f) s k = .fault ∧ step (some f) s (liftStack k) = .fault) ∨
    ∃ e u l, RationalTape.step (.live f) s k = .next e u l (.live f) ∧
      step (some f) s (liftStack k) = .next (.base e) u (liftStack l) := by
  rcases k with _ | ⟨_ | c, k⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr (Or.inr ⟨_, _, _, rfl, rfl⟩)
  cases c with
  | hole i => exact nomatch i
  | op i =>
    rcases base_cases i f s with ⟨e, u, hu⟩ | hf
    · refine Or.inr (Or.inr ⟨e, u, k, hu k, ?_⟩)
      change primitive (some f) s (liftStack k) (.base i) = _
      rw [primitive_base_some, hu]; rfl
    · refine Or.inr (Or.inl ⟨hf k, ?_⟩)
      change primitive (some f) s (liftStack k) (.base i) = _
      rw [primitive_base_some, hf]; rfl
  | branch | loop =>
    cases h : s.flag <;>
      simp [RationalTape.step, step, liftStack, liftTape, h]
  | skip | seq | invoke => exact Or.inr (Or.inr ⟨_, _, _, rfl, rfl⟩)

private theorem lift_forward {f k s t l z} (h : RationalTape.Reach f RationalTape.noCalls k s t l z) :
    Reach (some f) noCalls (liftStack k) s (t.map Event.base) (liftStack l) z := by
  induction h with
  | refl => exact .refl _ _
  | call _ hc => exact nomatch hc
  | @next k s e u l t k' z hs _ ih =>
    rcases lift_step_cases f s k with ⟨he, _⟩ | ⟨he, _⟩ | ⟨_, _, _, he, he'⟩ <;>
      rw [hs] at he <;> cases he
    exact .next he' ih

private theorem lift_backward {f k s t z} (h : Reach (some f) noCalls (liftStack k) s t [] z) :
    ∃ u, RationalTape.Reach f RationalTape.noCalls k s u [] z ∧ t = u.map Event.base := by
  cases k with
  | nil =>
    obtain ⟨rfl, rfl⟩ := empty_reach h
    exact ⟨[], .refl _ _, rfl⟩
  | cons c k =>
    obtain ⟨e, v, rest, tail, hs, rfl, ht⟩ := uncons_run (by simp [liftStack]) h
    rcases lift_step_cases f s (c :: k) with ⟨_, he⟩ | ⟨_, he⟩ | ⟨ev, u, l, hm, he⟩ <;>
      rw [hs] at he <;> cases he
    obtain ⟨v', hv, rfl⟩ := lift_backward ht
    exact ⟨ev :: v', .next hm hv, rfl⟩
termination_by t.length

private def FreeStack : Stack Empty → Prop
  | [] => True
  | none :: k => FreeStack k
  | some c :: k => OracleFree c ∧ FreeStack k

private theorem prim_free_oracle {i : Instr} (hi : OracleFree (.op i : Program))
    (f : Word → Bool) (s : Store) (k : Stack Empty) :
    primitive none s k i = primitive (some f) s k i := by
  cases i with
  | base i =>
    apply primitive_base_none
    rintro rfl
    exact hi
  | divmod => rfl

private theorem step_free_oracle {k : Stack Empty} (h : FreeStack k) (s : Store) (f : Word → Bool) :
    step none s k = step (some f) s k := by
  rcases k with _ | ⟨_ | c, k⟩ <;> try rfl
  cases c <;> first | rfl | exact prim_free_oracle h.1 f s k

private theorem primitive_rest {o k i s e u l} (h : primitive o s k i = .next e u l) :
    l = (k : Stack Empty) := by
  cases i with
  | base i =>
    cases o with
    | none =>
      by_cases hi : i = .ask
      · subst i; cases h
      · rw [primitive_base_none hi _ _ (fun _ => false), primitive_base_some] at h
        unfold translateBase at h; split at h <;> cases h; rfl
    | some =>
      rw [primitive_base_some] at h
      unfold translateBase at h; split at h <;> cases h; rfl
  | divmod =>
    simp only [primitive] at h; split at h <;> cases h; rfl

private theorem step_free_rest {k : Stack Empty} (hk : FreeStack k) {o s e u l}
    (h : step o s k = .next e u l) : FreeStack l := by
  rcases k with _ | ⟨_ | c, k⟩
  · cases h
  · cases h; exact hk
  cases c with
  | skip => cases h; exact hk.2
  | op => rw [primitive_rest h]; exact hk.2
  | seq => cases h; exact ⟨hk.1.1, hk.1.2, hk.2⟩
  | invoke => cases h; exact ⟨hk.1, hk.2⟩
  | branch =>
    cases h
    cases s.flag <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;>
      first | exact ⟨hk.1.2, hk.2⟩ | exact ⟨hk.1.1, hk.2⟩
  | loop =>
    cases h
    cases s.flag <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;>
      first | exact hk.2 | exact ⟨hk.1, hk⟩
  | hole i => exact nomatch i

private theorem free_reach {o o' k s t l z}
    (agree : ∀ k, FreeStack k → ∀ s, step o s k = step o' s k)
    (h : Reach o noCalls k s t l z) (hk : FreeStack k) : Reach o' noCalls k s t l z := by
  induction h with
  | refl => exact .refl _ _
  | call _ hc => exact nomatch hc
  | next hs _ ih => exact .next ((agree _ hk _).symm.trans hs) (ih (step_free_rest hk hs))

private theorem lift_free {p : RationalTape.Program} (hp : RationalSolve.OracleFree p) : OracleFree (liftTape p) := by
  induction p with
  | op i => cases i <;> trivial
  | seq a b ha hb | branch a b ha hb => exact ⟨ha hp.1, hb hp.2⟩
  | loop a ha | invoke a ha => exact ha hp
  | skip => trivial
  | hole i => exact nomatch i

theorem lift : Lift := by
  constructor
  · intro f p s t z
    constructor
    · exact fun h => lift_backward (k := [some p]) h
    · rintro ⟨u, h, rfl⟩
      exact lift_forward h
  · intro p hp
    have h := lift_free hp
    refine ⟨h, fun f s t z => ?_⟩
    have hk : FreeStack [some (liftTape p)] := ⟨h, trivial⟩
    exact ⟨fun r => free_reach (fun _ h s => step_free_oracle h s f) r hk,
      fun r => free_reach (fun _ h s => (step_free_oracle h s f).symm) r hk⟩

theorem writesFit_base_iff (t : RationalTape.Trace) (b : ℕ) :
    WritesFit (t.map Event.base) b ↔ RationalTape.WritesFit t b := by
  simp [WritesFit, RationalTape.WritesFit, Event.rationals, List.mem_filterMap]
  grind

/-- The opposite-sign case uses the predecessor of the nonzero dividend magnitude.
This realizes floor division using unsigned binary division under either divisor sign. -/
private theorem floor_by_magnitudes (a b : ℤ) :
    a.fdiv b = if a*b < 0 then -(((a.natAbs - 1) / b.natAbs + 1 : ℕ) : ℤ)
      else ((a.natAbs / b.natAbs : ℕ) : ℤ) := by
  rcases a with (_ | a) | a <;> rcases b with (_ | b) | b <;>
    simp [Int.mul_neg_iff, Int.fdiv, Int.natAbs, Int.negSucc_eq] <;> omega

open Turing.MultiTapeTM

private def wire : ℚ ↪ Word where
  toFun := RationalTape.ratWord
  inj' := by
    intro x y h
    change encPair encIntBin encNat (x.num, x.den) = encPair encIntBin encNat (y.num, y.den) at h
    have he := (encPair encIntBin encNat).injective h
    exact Rat.ext (congrArg Prod.fst he) (congrArg Prod.snd he)

open ComputableInPolyTime in
private theorem floor_machine {α : Type} {enc : α ↪ Word} {a b : α → ℤ}
    (ha : ComputableInPolyTime a enc encIntBin) (hb : ComputableInPolyTime b enc encIntBin) :
    ComputableInPolyTime (fun x => (a x).fdiv (b x)) enc encIntBin := by
  have am := intBin_natAbs.comp ha
  have bm := intBin_natAbs.comp hb
  have one : ComputableInPolyTime (fun _ : α => (1 : ℕ)) enc encNat := .const 1
  have down := binary_add' (binary_div' (binary_sub' am one) bm) one
  have opposite := intBin_lt' (intBin_mul' ha hb) (.const 0)
  have ans := opposite.ite_decide (intBin_neg.comp (intBin_natCast.comp down))
    (intBin_natCast.comp (binary_div' am bm))
  exact ans.of_enc_eq (fun x => congrArg encIntBin (floor_by_magnitudes _ _))

open ComputableInPolyTime in
theorem divmodMachine : DivmodMachine := by
  refine ⟨wire, fun _ => rfl, ?_⟩
  have data : ComputableInPolyTime (fun q : ℚ => (q.num, q.den)) wire (encPair encIntBin encNat) :=
    .of_eq (fun _ => rfl)
  have x := data.fst'.comp (fst wire wire)
  have y := data.fst'.comp (snd wire wire)
  have dx := data.snd'.comp (fst wire wire)
  have dy := data.snd'.comp (snd wire wire)
  have ok := decide_and (decide_eq' dx (.const 1))
    (decide_and (decide_eq' dy (.const 1)) (decide_ne y (.const 0)))
  have q := floor_machine x y
  have r := intBin_sub' x (intBin_mul' y q)
  have cast : ComputableInPolyTime (fun z : ℤ => (z : ℚ)) encIntBin wire := by
    have ident : ComputableInPolyTime (fun z : ℤ => z) encIntBin encIntBin := id'
    have unit : ComputableInPolyTime (fun _ : ℤ => (1 : ℕ)) encIntBin encNat := .const 1
    apply (ident.prod unit).of_enc_eq
    intro z
    change encPair encIntBin encNat ((z : ℚ).num, (z : ℚ).den) = encPair encIntBin encNat (z, 1)
    simp
  exact ok.ite_decide ((optionSome (encPair wire wire)).comp ((cast.comp q).prod (cast.comp r)))
    (.const none)

end GroupOptimization.IntegerTape
