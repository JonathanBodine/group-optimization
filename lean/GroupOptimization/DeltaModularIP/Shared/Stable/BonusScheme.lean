import GroupOptimization.DeltaModularIP.Shared.IntegerProgramming.ShoreSpectrum

/-! # Competitors of equal polynomial value -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Stable.Polynomial

open Finset
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP TrimodularIP.Margin
open TrimodularIP.Program GroupConstrainedIP.Certificates
open Labelled (agrees matchesPrice succeeds sound extend)
open PolyHit

variable {Ω : Type} {src : Ω → Value} {n m : Ω → ℕ} {G : ∀ i, Graph (Fin (n i))}
    {A : ∀ i, Finset (Fin (n i))} {L : ∀ i, Finset (Fin (n i)) → Prop}
    {w : ∀ i, Fin (n i) → ℤ} {r g d : ℕ}

theorem finish :
    ∀ {n m g d : ℕ} (G : Graph (Fin n)) (A : Finset (Fin n)) (L : Finset (Fin n) → Prop)
      (w : Fin n → ℤ) (a : Fin m → Proposal (Fin n)) (b : Reply (Fin n)),
      Checkable g d L → Finds g d G A w a →
      Answer G A L w (fun Y => ∃ j, Labelled.matchesPrice G A (a j) Y) b → optimal G A L w b := by
  intro n m g d G A L w a b test finds reply
  obtain ⟨l,t,size,deg,law⟩ := test
  refine ⟨reply.1,?_⟩
  intro Y hy
  let B := A.powerset.filter (accepts G A L)
  have mem (T) : T ∈ B ↔ accepts G A L T := by
    unfold B
    rw [mem_filter, mem_powerset]
    exact ⟨And.right, fun h ↦ ⟨h.1,h⟩⟩
  have ne : B.Nonempty := ⟨Y, (mem _).mpr hy⟩
  obtain ⟨S, hs, opt⟩ := exists_max_image B (fun T ↦ ∑ i ∈ T, tilt w i) ne
  have ok := (mem S).mp hs
  have best : wins G A (tilt w) l S := by
    refine ⟨ok.1,ok.2.1,?_⟩
    intro T sub ind eq
    exact opt T ((mem T).mpr ⟨sub,ind,(law _).mpr (eq.trans ((law _).mp ok.2.2))⟩)
  have le : (∑ i ∈ Y, w i) ≤ ∑ i ∈ S, w i :=
    le_of_not_gt fun gt ↦ (opt Y ((mem _).mpr hy)).not_gt ((perturbWeights w S Y).2 gt)
  have win := reply.2 S ok (finds l S size deg best)
  exact ⟨win.1,le.trans win.2⟩

theorem directCode {S : ∀ i, Finset (Fin (n i))}
    (arg : Binary src (fun i ↦ input (G i) (A i) (w i)))
    (ht : Tests src L) (identity : Binary src src) (set : Binary src (fun i ↦ (Numbering.fin (n i)).bits (S i))) :
    ∃ a : ∀ i, Reply (Fin (n i)),
      (∀ i, valid (G i) (A i) (L i) (a i) ∧
        (accepts (G i) (A i) (L i) (S i) → succeeds (w i) (a i) (S i))) ∧
      Binary src (fun i ↦ (a i).encode (Numbering.fin (n i))) := by
  refine ⟨fun i ↦ ⟨accepts (G i) (A i) (L i) (S i), S i⟩,
    fun _ ↦ ⟨id,fun h ↦ ⟨h,le_rfl⟩⟩,?_⟩
  have key := ht.apply id identity (X := S) set
  refine Binary.map arg.fst (arg.pair (set.pair key)) fun _ h ↦ ?_
  exact (((subsetCode h.snd.fst h.fst.snd.snd.fst).conj
    ((independentCode h.fst.snd.fst h.snd.fst).conj h.snd.snd)).iff
      (B := fun i => accepts (G i) (A i) (L i) (S i)) fun _ => Iff.rfl).both h.snd.fst

end GroupOptimization.DeltaModularIP.Shared.Stable.Polynomial

end

/-! # A uniform optimizer for polynomially labelled stable sets -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Stable.Polynomial

open Finset
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP TrimodularIP.Margin
open Labelled (agrees matchesPrice succeeds sound extend)
open PolyHit

variable {Ω : Type} {src : Ω → Value} {n m : Ω → ℕ} {G : ∀ i, Graph (Fin (n i))}
    {A : ∀ i, Finset (Fin (n i))} {L : ∀ i, Finset (Fin (n i)) → Prop}
    {w : ∀ i, Fin (n i) → ℤ} {r g d : ℕ}

theorem oneProposal (search : OnCut g d r) {p : ∀ i, Proposal (Fin (n i))}
    (arg : Binary src (fun i ↦ input (G i) (A i) (w i)))
    (data : Binary src (fun i ↦ (p i).encode (Numbering.fin (n i))))
    (ht : Tests src L) (identity : Binary src src) (size : ∀ i, Checkable g d (L i)) (pack : ∀ i, Pack (G i) (A i) r) :
    ∃ b : ∀ i, Reply (Fin (n i)),
      (∀ i, Answer (G i) (A i) (L i) (w i) (matchesPrice (G i) (A i) (p i)) (b i)) ∧
      Binary src (fun i ↦ (b i).encode (Numbering.fin (n i))) := by
  refine answerPair (fun i Y ↦ (p i).set = Y)
    (fun i ↦ goodPrice (G i) (A i) (p i).price) arg ?_ (onPrice search arg data.snd ht size pack)
  obtain ⟨a,ok,out⟩ := directCode (S := fun i ↦ (p i).set) arg ht identity data.fst
  refine ⟨a,fun i ↦ ⟨(ok i).1,?_⟩,out⟩
  rintro Y h rfl
  exact (ok i).2 h

theorem optimize (search : OnCut g d r)
    (arg : Binary src (fun i ↦ input (G i) (A i) (w i)))
    (ht : Tests src L) (size : ∀ i, Checkable g d (L i)) (pack : ∀ i, Pack (G i) (A i) r) :
    ∃ b : ∀ i, Reply (Fin (n i)),
      (∀ i, optimal (G i) (A i) (L i) (w i) (b i)) ∧
      Binary src (fun i ↦ (b i).encode (Numbering.fin (n i))) := by
  obtain ⟨k,p,find,data⟩ := findCode g d r (w := w) arg pack
  have count : Binary src (fun i ↦ .idx (k i)) := Binary.map arg.fst data fun _ d ↦ d.len
  have combine := answerTable (L := L) (m := k) (fun i j ↦ matchesPrice (G i) (A i) (p i j)) arg count
  have key := Binary.arg (fun i : Steps k ↦ src i.1) (fun i ↦ .idx i.2.val)
  have base := key.fst.seq (arg.pull Sigma.fst)
  have items := key.fst.seq (data.pull Sigma.fst)
  have item := Binary.map base.fst (items.pair key.snd)
    (z := fun i ↦ (p i.1 i.2).encode (Numbering.fin (n i.1)))
    fun _ d ↦ d.fst.get (i := fun i ↦ i.2) d.snd
  obtain ⟨b,ok,out⟩ := combine (oneProposal search base item (ht.seq Sigma.fst key.fst) key (fun i ↦ size i.1) (fun i ↦ pack i.1))
  exact ⟨b,fun i ↦ finish _ _ _ _ _ _ (size i) (find i) (ok i),out⟩

private theorem fromCut (h : OnCut g d r) : SolveAt g d r := by
  intro Ω src n G A L w arg ht size pack
  obtain ⟨b,ok,out⟩ := optimize h (bitData_iff.mp arg) ht size pack
  exact ⟨b,ok,bitData_iff.mpr out⟩

theorem pricing :
    ∀ g d r : ℕ, SolveAt g d r := by
  intro g d r
  induction r with
  | zero => exact fromCut (emptyCut g d)
  | succ r ih => exact fromCut (cutStep ih)

end GroupOptimization.DeltaModularIP.Shared.Stable.Polynomial

end

/-! # Transporting a test through the stable set encoding -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Stable.Clause.Tested

open Finset
open scoped Classical

open GroupSFM GroupSFM.Machine
open private lift_set from GroupOptimization.DeltaModularIP.Shared.Stable.LabelRec

variable {n : ℕ} (C : System (Fin n)) (L : Finset (Fin n) → Prop) (w : Fin n → ℤ)

def decode (S : Finset (Fin (points n).n)) : Finset (Fin n) :=
  bits (read (pushSet (points n) S))

theorem unary : PolyHit.UnaryMap (decode (n := n)) := by
  intro i
  obtain ⟨j,hj⟩ := (points n).e.surjective (Sum.inl i)
  refine ⟨{j}, by simp, fun X Y h => ?_⟩
  simp [decode, bits, read, ← hj, in_pushSet, h j (mem_singleton_self j)]

theorem degree {L : Finset (Fin n) → Prop} {g d : ℕ} (h : Polynomial.Checkable g d L) :
    Polynomial.Checkable g d (fun X => L (decode X)) := by
  obtain ⟨l,t,sz,deg,law⟩ := h
  exact .test _ t sz (PolyHit.substitution deg unary) fun _ => law _

theorem goodSet (S : Finset (Fin (points n).n)) :
    Polynomial.accepts (numbered C) (domain C) (fun X => L (decode X)) S ↔
      let Y := pushSet (points n) S
      Y ⊆ active C ∧ Independent (graph C) Y ∧ L (bits (read Y)) := by
  have sub : S ⊆ domain C ↔ pushSet (points n) S ⊆ active C := by
    constructor
    · intro inc x hx
      obtain ⟨j,hj,rfl⟩ := mem_map.mp hx
      exact mem_indexSet.mp (inc hj)
    exact fun h _ hi ↦ mem_indexSet.mpr (h (in_pushSet.mpr hi))
  simp only [Polynomial.accepts, sub, pushIndependent]
  rfl

theorem correct {a : Reply (Fin (points n).n)}
    (opt : Polynomial.optimal (numbered C) (domain C) (fun X => L (decode X)) (prices w) a) :
    answer C w L (recover a) := by
  let Y := pushSet (points n) a.chosen
  have eq : (fun i ↦ decide (i ∈ (recover a).chosen)) = read Y := by
    funext i
    simp [recover,Y]
  unfold answer
  rw [eq]
  constructor
  · rintro ⟨ok,full⟩
    obtain ⟨inc,ind,sum⟩ := (goodSet C L _).mp (opt.1 ok)
    obtain ⟨_,all,_⟩ := bonus C w w _ ind
    refine ⟨(equivalence C _).mpr ?_,sum⟩
    rw [← all full]
    exact ⟨inc,ind⟩
  intro b fit hb
  have slot := (equivalence C b).mp fit
  have test : Polynomial.accepts (numbered C) (domain C) (fun X => L (decode X)) (indexSet (points n) (select b)) := by
    rw [goodSet]
    simp only [lift_set]
    refine ⟨slot.1,slot.2,?_⟩
    simpa [decode, lift_set,read_select] using hb
  obtain ⟨ok,le⟩ := opt.2 _ test
  have ind := ((goodSet C L _).mp (opt.1 ok)).2.1
  have cost : ∑ x ∈ select b, reward w x ≤ ∑ x ∈ Y, reward w x := by
    have h := pushSum (L := points n) (reward w) (indexSet (points n) (select b))
    rw [lift_set] at h
    rw [h, show Y = pushSet (points n) a.chosen from rfl, pushSum]
    exact le
  obtain ⟨full,better⟩ := (bonus C w w _ ind).2.2 b cost
  exact ⟨⟨ok,full⟩,better⟩

end GroupOptimization.DeltaModularIP.Shared.Stable.Clause.Tested

end

/-! # Compiling the constraint system and evaluating its lifted predicate -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Stable.Clause.Tested

open Finset
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP TrimodularIP.Margin

variable {Ω : Type} {src : Ω → Value} {n : Ω → ℕ} {g r : ℕ}
    {C : ∀ i, System (Fin (n i))} {w : ∀ i, Fin (n i) → ℤ}
    {L : ∀ i, Finset (Fin (n i)) → Prop}

theorem toGraph (data : Binary src (fun i ↦ input (C i) (w i))) :
    Binary src (fun i ↦ Stable.input (numbered (C i)) (domain (C i))
      (prices (w i))) := by
  refine Binary.map data.fst data fun E d ↦ ?_
  have size : SP E (fun i ↦ .idx (n i)) := d.snd.snd.len
  have adj := graphCode (C := C) size d.snd.fst.snd
  have act := activeCode (C := C) size d.snd.fst.fst
  have pr := pricesCode (w := w) d.snd.snd
  simp only [Stable.input, domain, numbered, indexGraph_eq, indexBits]
  exact d.fst.both (adj.both (act.both pr))

theorem fromGraph {a : ∀ i, Reply (Fin (points (n i)).n)}
    (data : Binary src (fun i ↦ input (C i) (w i)))
    (out : Binary src (fun i ↦ (a i).encode (Numbering.fin (points (n i)).n))) :
    Binary src (fun i ↦ (recover (a i)).encode (Numbering.fin (n i))) := by
  refine Binary.map data.fst (data.snd.snd.pair out) fun E d ↦ ?_
  have size : SP E (fun i ↦ .idx (n i)) := d.fst.len
  have bits : SP E (fun i ↦ (points (n i)).bits (pushSet (points (n i)) (a i).chosen)) :=
    d.snd.snd.congr fun _ ↦ (pushBits ..).symm
  exact ((d.snd.fst.conj (completeCode size bits)).iff
    (B := fun i ↦ (recover (a i)).ok) fun _ ↦ Iff.rfl).both (readCode size bits)

theorem test {X : ∀ i, Finset (Fin (points (n i)).n)}
    (data : Binary src (fun i ↦ input (C i) (w i)))
    (x : Binary src (fun i ↦ (Numbering.fin (points (n i)).n).bits (X i))) :
    Binary src (fun i ↦ (Numbering.fin (n i)).bits (decode (X i))) := by
  refine Binary.map data.fst (data.snd.snd.pair x) fun E d ↦ ?_
  have size : SP E (fun i ↦ .idx (n i)) := d.fst.len
  have b : SP E (fun i ↦ (points (n i)).bits (pushSet (points (n i)) (X i))) :=
    d.snd.congr fun _ ↦ (pushBits ..).symm
  exact readCode size b

theorem pricing :
    ∀ {g d r : ℕ} {Ω : Type} {src : Ω → Value} {n : Ω → ℕ}
      {C : ∀ i, System (Fin (n i))} {w : ∀ i, Fin (n i) → ℤ}
      {L : ∀ i, Finset (Fin (n i)) → Prop},
      BitData src (fun i => input (C i) (w i)) → Polynomial.Tests src L →
      (∀ i, Polynomial.Checkable g d (L i)) → (∀ i, Packing (C i) r) →
      ∃ b : ∀ i, Reply (Fin (n i)), (∀ i, answer (C i) (w i) (L i) (b i)) ∧
        BitData src (fun i => (b i).encode (Numbering.fin (n i))) := by
  intro g d r Ω src n C w L arg ht size pack
  have data := bitData_iff.mp arg
  have tests : Polynomial.Tests src (fun i X ↦ L i (decode X)) := by
    have key := Binary.arg (fun i : Σ i, Finset (Fin (points (n i)).n) ↦ src i.1)
      fun i ↦ (Numbering.fin (points (n i.1)).n).bits i.2
    have exam := test (n := fun i ↦ n i.1) (key.fst.seq (data.pull Sigma.fst)) key.snd
    exact bitData_iff.mpr (ht.apply Sigma.fst key.fst exam)
  obtain ⟨a,opt,out⟩ := Polynomial.pricing g d r (bitData_iff.mpr (toGraph data))
    tests (fun i ↦ degree (size i)) (fun i ↦ indexPack _ (preserve _ r (pack i)))
  exact ⟨fun i ↦ recover (a i),fun i ↦ correct _ _ _ (opt i),
    bitData_iff.mpr (fromGraph (a := a) data (bitData_iff.mp out))⟩

end GroupOptimization.DeltaModularIP.Shared.Stable.Clause.Tested

end

/-! # One auxiliary variable per bonus -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Stable.Bonus

open Finset
open scoped Classical

open Clause GroupSFM GroupSFM.Machine

variable {n m g d r : ℕ} (G : Scheme n m)

def conflict (x y : Literal (Fin (n+m))) :=
  ∃ i : Fin n, ∃ j : Fin m, x.1 = i.castAdd m ∧ y.1 = j.natAdd n ∧
    y.2 = true ∧ G.forbid j (i,x.2)

private theorem conflict_ne {x y : Literal (Fin (n+m))} (h : conflict G x y) :
    x.1 ≠ y.1 := by
  obtain ⟨i,j,hx,hy,_⟩ := h
  rw [hx,hy]
  intro h
  have h' := congrArg Fin.val h
  simp at h'
  omega

def clauses : System (Fin (n+m)) where
  allowed _ := True
  ban x y := conflict G x y ∨ conflict G y x
  symm := Or.symm
  diff := fun h => h.elim (conflict_ne G) fun h => (conflict_ne G h).symm

def project (S : Finset (Fin (n+m))) := univ.filter fun i : Fin n => i.castAdd m ∈ S

def head (b : Fin (n+m) → Bool) (i : Fin n) := b (i.castAdd m)

def make (b : Fin n → Bool) : Fin (n+m) → Bool :=
  Fin.addCases b (fun j => decide (paid G j b))

def gains : Fin (n+m) → ℤ := Fin.addCases (fun _ : Fin n => 0) G.reward

@[simp] theorem head_make (b : Fin n → Bool) : head (make G b) = b := by
  funext i
  simp [head,make]

theorem project_bits (b : Fin (n+m) → Bool) :
    project (Tested.bits b) = Tested.bits (head b) := by
  ext i
  exact ⟨fun h => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp (mem_filter.mp h).2).2⟩,
    fun h => mem_filter.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩⟩⟩

theorem fits (b : Fin (n+m) → Bool) :
    Fits (clauses G) b ↔ ∀ j : Fin m, b (j.natAdd n) = true → paid G j (head b) := by
  constructor
  · intro h j hj i hi
    exact h.2 (i.castAdd m) (j.natAdd n) (Or.inl ⟨i,j,rfl,rfl,hj,hi⟩)
  intro h
  have no (a b' : Fin (n+m)) : ¬ conflict G (a,b a) (b',b b') := by
    rintro ⟨i,j,e,v,hj,hi⟩
    change a = i.castAdd m at e
    change b' = j.natAdd n at v
    subst a b'
    exact h j hj i hi
  exact ⟨fun _ => trivial, fun a b' => not_or.mpr ⟨no a b',no b' a⟩⟩

theorem canonical (b : Fin n → Bool) :
    Fits (clauses G) (make G b) ∧ value (gains G) (make G b) = score G b := by
  constructor
  · rw [fits, head_make]
    simp [make]
  rw [value, Fin.sum_univ_add]
  simp [make,gains,score]

theorem upper (h : ∀ j, 0 ≤ G.reward j) {b : Fin (n+m) → Bool}
    (hf : Fits (clauses G) b) : value (gains G) b ≤ score G (head b) := by
  rw [value, Fin.sum_univ_add]
  simp [gains, score]
  apply sum_le_sum
  intro j _
  by_cases hj : b (j.natAdd n) = true
  · simp [hj, (fits G b).mp hf j hj]
  have hn := Bool.eq_false_iff.mpr hj
  by_cases h' : paid G j (head b) <;> simp [hn,h', h j]

end GroupOptimization.DeltaModularIP.Shared.Stable.Bonus

end

/-! # Suppressing auxiliary variables preserves the odd packing bound -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Stable.Bonus

open Finset
open scoped Classical

open Clause GroupSFM GroupSFM.Machine

variable {n m g d r : ℕ} (G : Scheme n m)

theorem balanced {S : Finset (Fin (n+m))} (h : colors G (project S)) :
    Balanced (clauses G) S := by
  obtain ⟨c,hc⟩ := h
  let side (j : Fin m) := ∃ p : Literal (Fin n), p.1 ∈ project S ∧ G.forbid j p ∧ c p.1 = p.2
  let a : Fin (n+m) → Bool := Fin.addCases c (fun j => !decide (side j))
  have ok (x y : Literal (Fin (n+m))) (hx : x.1 ∈ S) (ban : conflict G x y) :
      (a x.1 == x.2) ≠ (a y.1 == y.2) := by
    obtain ⟨i,j,hx',hy',hy,hh⟩ := ban
    have hi : i ∈ project S := mem_filter.mpr ⟨mem_univ _,hx' ▸ hx⟩
    have he : side j ↔ c i = x.2 := by
      constructor
      · rintro ⟨p,hp,hu,hv⟩
        have e := hc j p (i,x.2) hp hi hu hh
        exact beq_iff_eq.mp (e.symm.trans (beq_iff_eq.mpr hv))
      exact fun e => ⟨(i,x.2),hi,hh,e⟩
    rw [hx',hy',hy]
    by_cases e : c i = x.2 <;> simp [a,he,e]
  refine ⟨a,?_⟩
  intro x y hx hy hn
  exact hn.elim (ok x y hx) fun h => (ok y x hy h).symm

theorem packing (h : Packable G r) : Packing (clauses G) r := by
  intro k B disj odd
  apply h (fun i => project (B i))
  · intro i j hij
    exact disjoint_left.mpr fun _ ha hb =>
      disjoint_left.mp (disj hij) (mem_filter.mp ha).2 (mem_filter.mp hb).2
  exact fun i hh => odd i (balanced G hh)

theorem test {L : Finset (Fin n) → Prop} (h : Polynomial.Checkable g d L) :
    Polynomial.Checkable g d (fun X : Finset (Fin (n+m)) => L (project X)) := by
  obtain ⟨l,a,sz,deg,law⟩ := h
  refine .test _ a sz (PolyHit.substitution deg (u := project) ?_) fun _ => law _
  intro i
  exact ⟨{i.castAdd m},by simp,fun X Y hh => by simp [project,hh _ (mem_singleton_self _)]⟩

def take (a : Reply (Fin (n+m))) : Reply (Fin n) := ⟨a.ok,project a.chosen⟩

theorem correct {L : Finset (Fin n) → Prop} {a : Reply (Fin (n+m))}
    (pos : ∀ j, 0 ≤ G.reward j)
    (h : Tested.answer (clauses G) (gains G) (fun X => L (project X)) a) :
    answer G L (take a) := by
  let b := fun i => decide (i ∈ a.chosen)
  have he : (fun i => decide (i ∈ (take a).chosen)) = head b := by
    funext i
    simp [take,project,head,b]
  unfold answer
  rw [he]
  constructor
  · intro ok
    simpa [take,Tested.bits] using (h.1 ok).2
  intro u hu
  obtain ⟨fit,eq⟩ := canonical G u
  obtain ⟨ok,hv⟩ := h.2 _ fit (by simpa only [project_bits, head_make] using hu)
  exact ⟨ok,eq.ge.trans (hv.trans (upper G pos (h.1 ok).1))⟩

end GroupOptimization.DeltaModularIP.Shared.Stable.Bonus

end

/-! # Generating constraints between auxiliary choices and the input bits -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Stable.Bonus

open Finset
open scoped Classical

open Clause GroupSFM GroupSFM.Machine GroupConstrainedIP TrimodularIP.Margin

variable {Ω : Type} {E : Env Ω} {src : Ω → Value} {n m : Ω → ℕ}
    {G : ∀ i, Scheme (n i) (m i)} {L : ∀ i, Finset (Fin (n i)) → Prop}

private theorem conflictCode {x y : ∀ i, Literal (Fin (n i + m i))}
    (data : SP E (fun i => (G i).input))
    (p : SP E (fun i => (Numbering.fin (n i + m i)).node.key (x i)))
    (q : SP E (fun i => (Numbering.fin (n i + m i)).node.key (y i))) :
    SP E (fun i => .bit (decide (conflict (G i) (x i) (y i)))) := by
  have N := data.fst
  have M := data.snd.fst.len
  obtain ⟨v,b⟩ := WalkLP.nodeParts (N.add M) p
  obtain ⟨u,a⟩ := WalkLP.nodeParts (N.add M) q
  have flag := (a.eqFin (WalkLP.side true)).iff (B := fun i => (y i).2 = true)
    fun i => Numbering.binary.e.symm.injective.eq_iff
  refine (N.any (R := fun i l => ∃ j : Fin (m i), (x i).1 = l.castAdd (m i) ∧
    (y i).1 = j.natAdd (n i) ∧ (y i).2 = true ∧ (G i).forbid j (l,(x i).2)) ?_).iff
    fun _ => Iff.rfl
  intro F f l
  have left := (v.pull f).eqFin (j := fun i => i.2.castAdd (m i.1)) l
  have key := (Run.const F 2).packIndex l (b.pull f)
  refine (M.pull f).any (R := fun i j => (x i.1).1 = i.2.castAdd (m i.1) ∧
    (y i.1).1 = j.natAdd (n i.1) ∧ (y i.1).2 = true ∧ (G i.1).forbid j (i.2,(x i.1).2)) ?_
  intro H k j
  have r := k.trans f
  have right := (u.pull r).eqFin (j := fun i => i.2.natAdd (n i.1.1)) ((N.pull r).add j)
  have line := (data.snd.snd.pull r).get (i := fun i => i.2) j
  have test := line.get (i := fun i => (Numbering.fin (n i.1.1)).node.e.symm
    (i.1.2,(x i.1.1).2)) (key.pull k)
  exact ((left.pull k).conj (right.conj ((flag.pull r).conj test))).iff fun i => by simp

theorem clauseCode (data : SP E (fun i => (G i).input)) :
    SP E (fun i => Tested.input (clauses (G i)) (gains (G i))) := by
  have M := data.snd.fst.len
  have N := data.fst
  have count := WalkLP.statesCount (N.add M)
  have w : SP E (fun i => Value.integerVector (gains (G i))) := by
    exact Run.concat (U := fun _ => ℤ) (encode := fun _ a => Value.rat a)
      (x := fun i (_ : Fin (n i)) => 0) (y := fun i => (G i).reward)
      (N.vec fun F _ _ => (Run.zeroQ F).congr fun _ => by simp) data.snd.fst
  refine ((Run.one E).both (Run.oneQ E)).both (Q := fun _ _ => True) ?_
  refine Run.both (P := fun _ _ => True) (Q := fun _ _ => True) ?_ w
  refine Run.both (P := fun _ _ => True) (Q := fun _ _ => True) ?_ ?_
  · refine count.vec fun F _ _ => (Run.yes F).congr fun _ => ?_
    have bool (p : Prop) (d : Decidable p) (h : p) :
        Value.bit true = .bit (@decide p d) := by simp [h]
    apply bool
    exact mem_filter.mpr ⟨mem_univ _,trivial⟩
  refine count.vec fun D f a => (count.pull f).vec fun F k b => ?_
  have x := WalkLP.atKey (E := D) (fun i => (Numbering.fin (n i.1 + m i.1)).node) a
  have y := WalkLP.atKey (E := F) (fun i => (Numbering.fin (n i.1.1 + m i.1.1)).node) b
  have arg := data.pull (k.trans f)
  exact ((conflictCode arg (x.pull k) y).disj
    (conflictCode arg y (x.pull k))).iff fun _ => Iff.rfl

end GroupOptimization.DeltaModularIP.Shared.Stable.Bonus

end

/-! # Optimizing simultaneous conjunction rewards -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Stable.Bonus

open Finset
open scoped Classical

open Clause GroupSFM GroupSFM.Machine GroupConstrainedIP TrimodularIP.Margin

variable {Ω : Type} {E : Env Ω} {src : Ω → Value} {n m : Ω → ℕ}
    {G : ∀ i, Scheme (n i) (m i)} {L : ∀ i, Finset (Fin (n i)) → Prop}

theorem projectCode {X : ∀ i, Finset (Fin (n i + m i))}
    (size : SP E (fun i => .idx (n i)))
    (code : SP E (fun i => (Numbering.fin (n i + m i)).bits (X i))) :
    SP E (fun i => (Numbering.fin (n i)).bits (project (X i))) := by
  refine size.vec fun F f a => ?_
  refine ((code.pull f).get (i := fun i => i.2.castAdd (m i.1)) a).congr fun i => ?_
  simp [project,Numbering.fin]
  congr 1

theorem projectTest (seed : Binary src (fun _ => Seed.seed true))
    (arg : Binary src (fun i => (G i).input))
    (ht : Polynomial.Tests src L) :
    Polynomial.Tests src (n := fun i => n i + m i) (fun i X => L i (project X)) := by
  have key := Binary.arg (fun i : Σ i, Finset (Fin (n i + m i)) => src i.1)
    fun i => (Numbering.fin (n i.1 + m i.1)).bits i.2
  have data := Binary.map (key.fst.seq (seed.pull Sigma.fst))
    ((key.fst.seq (arg.fst.pull Sigma.fst)).pair key.snd)
    (z := fun i => (Numbering.fin (n i.1)).bits (project i.2)) fun _ a =>
      projectCode (n := fun i : Σ i, Finset (Fin (n i + m i)) => n i.1) (m := fun i => m i.1) a.fst a.snd
  exact bitData_iff.mpr (ht.apply Sigma.fst key.fst data)

theorem pricing :
    ∀ {g d r : ℕ} {Ω : Type} {src : Ω → Value} {n m : Ω → ℕ}
      {G : ∀ i, Scheme (n i) (m i)} {L : ∀ i, Finset (Fin (n i)) → Prop},
      BitData src (fun _ ↦ .pair (.idx 1) (.rat 1)) → BitData src (fun i => (G i).input) →
      Polynomial.Tests src L → (∀ i, Polynomial.Checkable g d (L i)) →
      (∀ i j, 0 ≤ (G i).reward j) → (∀ i, Packable (G i) r) →
      ∃ b : ∀ i, Reply (Fin (n i)), (∀ i, answer (G i) (L i) (b i)) ∧
        BitData src (fun i => (b i).encode (Numbering.fin (n i))) := by
  intro g d r Ω src n m G L seed arg ht size pos pack
  have base := bitData_iff.mp seed
  have data := bitData_iff.mp arg
  have code := Binary.map base data (z := fun i => Tested.input (clauses (G i)) (gains (G i)))
    fun _ x => clauseCode x
  obtain ⟨b,ok,out⟩ := Tested.pricing (g := g) (d := d) (r := r) (bitData_iff.mpr code)
    (projectTest base data ht) (fun i => test (size i)) (fun i => packing _ (pack i))
  refine ⟨fun i => take (b i), fun i => correct _ (pos i) (ok i), bitData_iff.mpr ?_⟩
  refine Binary.map base (data.fst.pair (bitData_iff.mp out)) fun _ h => ?_
  exact h.snd.fst.both (projectCode (n := n) (m := m) h.fst h.snd.snd)

end GroupOptimization.DeltaModularIP.Shared.Stable.Bonus

end
