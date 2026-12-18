import GroupOptimization.CongruencySubmodular.Lemmas.MinimizationByEnumeration
import GroupOptimization.CongruencySubmodular.Lemmas.MinimumCutWithRequirements

/-!
# Corollary 1.3. Congruence-constrained cuts and closures
-/

noncomputable section
namespace GroupOptimization.CongruencySubmodular

open GroupSFM GroupSFM.Machine

namespace Cuts

variable {n : ℕ} {G : Type} [AddCommGroup G] [Fintype G]

/-- Corollary 1.3. Membership conditions, the prescribed label, and the optional
requirement that the side be nonempty and proper. -/
def sides [DecidableEq G] (D : Description n) (labels : Fin n → G) (r : G) (proper : Bool) :=
  (fiber D.family labels r).filter fun X ↦ proper = true → X.Nonempty ∧ X ≠ Finset.univ

/-- Corollary 1.3. The search sees labels, target, membership requirements and the
nonempty proper side flag. Only the cut reduction receives the weighted graph. -/
def searchInput (e : Fin (Fintype.card G) ≃ G) (labels : Fin n → G) (r : G)
    (D : Description n) (proper : Bool) : Value :=
  let groupData := Value.pair (.fixedTable e) (.labels e labels)
  .pair (.pair groupData (.groupIndex e r)) (.pair D.input (.bit proper))

/-- Corollary 1.3. The two components of the input are the weighted graph and the
data for the search. -/
def input (e : Fin (Fintype.card G) ≃ G) (arcs : List (Arc n)) (w : Fin n → ℚ)
    (labels : Fin n → G) (r : G) (D : Description n) (proper : Bool) : Value :=
  .pair (weightedGraph arcs w) (searchInput e labels r D proper)

/-- Corollary 1.3, proof in Section 5. The search may add inclusions and exclusions
for enumeration or to force a pair of distinct vertices in and out. -/
def Strengthens (D E : Description n) : Prop :=
  D.required ⊆ E.required ∧ D.excluded ⊆ E.excluded ∧ E.arcs = D.arcs

/-- Corollary 1.3. Recover the restriction and its exact ordinary value, or an
empty vector if the minimum side violates the requirements. This specifies the
output that the reduction must compute from the graph, requirements and side. -/
def recovered (arcs : List (Arc n)) (w : Fin n → ℚ) (E : Description n)
    (Y : Finset (Fin (n + 2))) : Value :=
  let X := restriction Y
  .minimumReply (if X ∈ E.family then some (X, objective arcs w X) else none)

/-- Corollary 1.3. One ordinary minimization request from the search. On the
weighted graph and strengthened description, the reduction builds the network
of Lemma 5.2 and recovers a reply for every minimum source side. The last
existential ranges over all such runs under the outer `WithRequests`. -/
def minimumCut (reduce cut : Code) (arcs : List (Arc n)) (w : Fin n → ℚ)
    (D : Description n) (q : Value) (charge : Cost) (reply : Value) : Prop :=
  let graphData := weightedGraph arcs w
  let source := (Fin.last n).castSucc
  let sink := Fin.last (n + 1)
  ∃ E, Strengthens D E ∧ q = E.input ∧
    ∃ network, Augmented arcs E source sink network ∧ Represents arcs w E source network ∧
      ∃ cost, CutRun cut network source sink cost ∧
        let request := cutRequest network source sink
        let run := fun Y : Finset (Fin (n + 2)) ↦
          WithRequests (cutCall request cost Y) reduce (.pair graphData q)
        -- Require total recovery before selecting a reply. No tie may be discarded.
        (∀ Y, MinimumSourceSide network source sink Y →
          run Y fun t z ↦ t.calls = 1 ∧ z = recovered arcs w E Y) ∧
        -- Charge pairing the saved graph with q and the entire run for this side.
        ∃ Y, MinimumSourceSide network source sink Y ∧
          run Y fun t z ↦ charge = (Cost.formPair graphData q).join t ∧ reply = z

end Cuts

open Requests GroupOptimization.Positive RationalTape

/-!
The reduction calls Lemma 5.2 and evaluates (5.1) on the returned side.
To bound *every* charge allowed by `minimumCut`, first show that two successful
one-call runs starting from the same input must issue the same request. The
tagged encoding then fixes the network, and the silent solver fixes its cost.

The search passes a saved description to the ordinary requests of Lemma 2.2.
One extra inclusion and exclusion suffice for all ordered pairs in the proper
case. The final scan tests the label and, when requested, the size of each side.
-/

section

variable {c d : Calls} {H : Prop}

/-- Two fixed reply conventions either agree at each common query or have
disjoint domains. In the latter case a run accepted by both makes no calls. -/
private def cuts_aux_agree (c d : Calls) (H : Prop) :=
  (∀ x t y u z, c x t y → d x u z → t = u ∧ y = z ∧ H) ∧
  (∀ x t y u z, c x t y → c x u z → t = u ∧ y = z)

private def cuts_aux_sync (A B : RunSpec) (H : Prop) :=
  ∀ x P Q, A x P → B x Q →
    ∃ t y, P t y ∧ Q t y ∧ (t.calls = 0 ∨ H) ∧ ∀ R, R t y → A x R

private theorem cuts_aux_tab {A B : RunSpec} (h : cuts_aux_sync A B H) (x : Value)
    (n : ℕ) (P Q : (Fin n → Cost) → (Fin n → Value) → Prop)
    (hp : tabRuns A x n P) (hq : tabRuns B x n Q) :
    ∃ t y, P t y ∧ Q t y ∧ ((Cost.many t).calls = 0 ∨ H) ∧
      ∀ R, R t y → tabRuns A x n R := by
  induction n with
  | zero => exact ⟨_,_,hp,hq,.inl (by simp [Cost.many]),fun _ r ↦ r⟩
  | succ n ih =>
    rw [tabRuns] at hp hq
    obtain ⟨a,b,ha,hb,hc,hr⟩ := ih _ _ hp hq
    obtain ⟨t,y,ht,hy,hs,hf⟩ := h _ _ _ ha hb
    refine ⟨_,_,ht,hy,?_,fun R r ↦ ?_⟩
    · by_cases e : H
      · exact .inr e
      have eq := hc.resolve_right e
      simp only [Cost.many] at eq
      exact .inl (by simp [Cost.many,Fin.sum_univ_castSucc,eq,hs.resolve_right e])
    · rw [tabRuns]
      apply hr
      exact hf _ r

private theorem cuts_aux_loop {A B : RunSpec} (h : cuts_aux_sync A B H) (x z : Value)
    (n : ℕ) (P Q : (Fin n → Cost) → Value → Prop)
    (hp : loopRuns A x z n P) (hq : loopRuns B x z n Q) :
    ∃ t y, P t y ∧ Q t y ∧ ((Cost.many t).calls = 0 ∨ H) ∧
      ∀ R, R t y → loopRuns A x z n R := by
  induction n with
  | zero => exact ⟨_,_,hp,hq,.inl (by simp [Cost.many]),fun _ r ↦ r⟩
  | succ n ih =>
    rw [loopRuns] at hp hq
    obtain ⟨a,b,ha,hb,hc,hr⟩ := ih _ _ hp hq
    obtain ⟨t,y,ht,hy,hs,hf⟩ := h _ _ _ ha hb
    refine ⟨_,_,ht,hy,?_,fun R r ↦ ?_⟩
    · by_cases e : H
      · exact .inr e
      have eq := hc.resolve_right e
      simp only [Cost.many] at eq
      exact .inl (by simp [Cost.many,Fin.sum_univ_castSucc,eq,hs.resolve_right e])
    · rw [loopRuns]
      apply hr
      exact hf _ r

private theorem cuts_aux_join {a b : Cost} (h : a.calls = 0 ∨ H) (k : b.calls = 0 ∨ H) :
    (a.join b).calls = 0 ∨ H := by
  by_cases e : H
  · exact .inr e
  exact .inl (by simp [Cost.join,h.resolve_right e,k.resolve_right e])

private theorem cuts_aux_same (agree : cuts_aux_agree c d H) (p : Code) :
    cuts_aux_sync (WithRequests c p) (WithRequests d p) H := by
  induction p with
  | prim o =>
    rintro x P Q ⟨t,y,ht,hp⟩ ⟨s,z,hs,hq⟩
    cases ht with | prim he =>
      cases hs with | prim hf =>
        cases Option.some.inj (he.symm.trans hf)
        exact ⟨_,_,hp,hq,.inl rfl,fun _ r ↦ ⟨_,_,.prim he,r⟩⟩
  | ask =>
    rintro x P Q ⟨⟨t,y,ht⟩,hp⟩ ⟨⟨s,z,hs⟩,hq⟩
    obtain ⟨rfl,rfl,h⟩ := agree.1 _ _ _ _ _ ht hs
    refine ⟨_,_,hp _ _ ht,hq _ _ hs,.inr h,fun _ r ↦ ⟨⟨_,_,ht⟩,?_⟩⟩
    intro u z hu
    obtain ⟨rfl,rfl⟩ := agree.2 _ _ _ _ _ ht hu
    exact r
  | pair p q ih jh | comp p q ih jh =>
    intro x P Q hp hq
    obtain ⟨a,y,ha,ha',hc,hr⟩ := ih _ _ _ hp hq
    obtain ⟨b,z,hb,hb',he,hs⟩ := jh _ _ _ ha ha'
    exact ⟨_,_,hb,hb',cuts_aux_join hc he,fun _ r ↦ hr _ (hs _ r)⟩
  | branch p q r ih jh kh =>
    intro x P Q hp hq
    simp only [WithRequests,RunSpec.branch] at hp hq ⊢
    obtain ⟨a,y,ha,ha',hc,hr⟩ := ih _ _ _ hp hq
    cases y with
    | bit v =>
      cases v
      · obtain ⟨b,z,hb,hb',he,hs⟩ := kh _ _ _ ha ha'
        refine ⟨_,_,hb,hb',cuts_aux_join hc he,fun _ t ↦ ?_⟩
        apply hr
        exact hs _ t
      · obtain ⟨b,z,hb,hb',he,hs⟩ := jh _ _ _ ha ha'
        refine ⟨_,_,hb,hb',cuts_aux_join hc he,fun _ t ↦ ?_⟩
        apply hr
        exact hs _ t
    | _ => exact ha.elim
  | tab p q ih jh =>
    intro x P Q hp hq
    simp only [WithRequests,RunSpec.tab] at hp hq ⊢
    obtain ⟨a,y,ha,ha',hc,hr⟩ := ih _ _ _ hp hq
    cases y with
    | idx n =>
      obtain ⟨b,z,hb,hb',he,hs⟩ := cuts_aux_tab jh x n _ _ ha ha'
      refine ⟨_,_,hb,hb',cuts_aux_join hc he,fun _ t ↦ ?_⟩
      apply hr
      exact hs _ t
    | _ => exact ha.elim
  | loop p q r ih jh kh =>
    intro x P Q hp hq
    simp only [WithRequests,RunSpec.loop] at hp hq ⊢
    obtain ⟨a,y,ha,ha',hc,hr⟩ := ih _ _ _ hp hq
    cases y with
    | idx n =>
      obtain ⟨b,z,hb,hb',he,hs⟩ := jh _ _ _ ha ha'
      obtain ⟨u,v,hu,hu',hi,hj⟩ := cuts_aux_loop kh x z n _ _ hb hb'
      refine ⟨_,_,hu,hu',cuts_aux_join hc (cuts_aux_join he hi),fun _ t ↦ ?_⟩
      apply hr
      exact hs _ (hj _ t)
    | _ => exact ha.elim

private theorem cuts_aux_fixed {n : ℕ} {p : Code} {x q : Value} {a : Cost}
    {Y : Finset (Fin n)} {P : Cost → Value → Prop}
    (h : WithRequests (Cuts.cutCall q a Y) p x P) :
    ∃ t y, P t y ∧ ∀ R, WithRequests (Cuts.cutCall q a Y) p x R ↔ R t y := by
  have ha : cuts_aux_agree (Cuts.cutCall q a Y) (Cuts.cutCall q a Y) True := by
    simp only [cuts_aux_agree,Cuts.cutCall]
    grind
  obtain ⟨t,y,ht,_,_,hr⟩ := cuts_aux_same ha p x _ _ h h
  refine ⟨t,y,ht,fun R ↦ ⟨fun hR ↦ ?_,hr R⟩⟩
  obtain ⟨u,v,⟨rfl,rfl⟩,hv,_⟩ := cuts_aux_same ha p x
    (fun u v ↦ t = u ∧ y = v) R (hr _ ⟨rfl,rfl⟩) hR
  exact hv

end

section
open Cuts
variable {n : ℕ}

private theorem cuts_aux_list {α : Type} {f : α → Value} {xs ys : List α}
    (inj : ∀ a ∈ xs, ∀ b ∈ ys, f a = f b → a = b)
    (h : Value.ofList f xs = Value.ofList f ys) : xs = ys := by
  have e : xs.map f = ys.map f := by
    let decode : Value → List Value
      | .vec _ v => List.ofFn v
      | _ => []
    have hd (l : List α) : decode (.ofList f l) = l.map f := by
      change List.ofFn (fun i ↦ f (l.get i)) = _
      rw [List.ofFn_comp' l.get f,List.ofFn_get]
    rw [← hd,← hd,h]
  clear h
  induction xs generalizing ys with
  | nil => simpa using e.symm
  | cons a xs ih =>
    cases ys with
    | nil => simp at e
    | cons b ys =>
      obtain ⟨ha,ht⟩ := List.cons.inj e
      exact congrArg₂ List.cons (inj a (by simp) b (by simp) ha)
        (ih (fun u hu v hv ↦ inj u (by simp [hu]) v (by simp [hv])) ht)

private theorem cuts_aux_ends {a b : Fin n × Fin n} (h : Value.endpoints a = .endpoints b) :
    a = b :=
  Prod.ext (Fin.ext (Value.idx.inj (Value.pair.inj h).1))
    (Fin.ext (Value.idx.inj (Value.pair.inj h).2))

private theorem cuts_aux_description {D E : Description n} (h : D.input = E.input) : D = E := by
  obtain ⟨m,a⟩ := Value.pair.inj h
  have h₁ := Value.mask_injective (Value.pair.inj m).1
  have h₂ := Value.mask_injective (Value.pair.inj m).2
  have h₃ := cuts_aux_list (f := @Value.endpoints n) (fun _ _ _ _ ↦ cuts_aux_ends) a
  cases D
  cases E
  congr

private theorem cuts_aux_network {s t : Fin n} {A B : List (Arc n)}
    (h : cutRequest A s t = cutRequest B s t) : A = B := by
  let binary (l : List (Arc n)) := l.all fun a ↦ decide (a.capacity = 0 ∨ a.capacity = 1)
  obtain ⟨hf,hv⟩ := Value.pair.inj (Value.pair.inj (Value.pair.inj h).2).1
  have flags : binary A = binary B := Value.bit.inj hf
  by_cases b : binary A = true
  · have b' := flags.symm.trans b
    simp only [binary] at b b'
    simp only [b,b',ite_true] at hv
    refine cuts_aux_list (xs := A) (ys := B) ?_ hv
    intro a ha d hd he
    obtain ⟨e,f⟩ := Value.pair.inj he
    obtain ⟨u,v⟩ := Prod.mk.inj (cuts_aux_ends e)
    have ca := of_decide_eq_true (List.all_eq_true.mp b a ha)
    have cd := of_decide_eq_true (List.all_eq_true.mp b' d hd)
    have cap : a.capacity = d.capacity := by
      have := Value.bit.inj f
      grind
    cases a
    cases d
    congr
  · have b' : binary B ≠ true := by rwa [← flags]
    simp only [binary] at b b'
    simp only [b,b',Bool.false_eq_true,ite_false,graph] at hv
    refine cuts_aux_list (xs := A) (ys := B) ?_ hv
    intro a _ d _ he
    obtain ⟨e,f⟩ := Value.pair.inj he
    obtain ⟨u,v⟩ := Prod.mk.inj (cuts_aux_ends e)
    have cap := Value.rat.inj f
    cases a
    cases d
    congr

private theorem cuts_aux_unique {p cut : Code} {x : Value} {s t : Fin n}
    {A B : List (Arc n)} {a b : Cost}
    (ha : CutRun cut A s t a) (hb : CutRun cut B s t b)
    (ra : ∀ Y, MinimumSourceSide A s t Y →
      WithRequests (cutCall (cutRequest A s t) a Y) p x fun t _ ↦ t.calls = 1)
    (rb : ∀ Y, MinimumSourceSide B s t Y →
      WithRequests (cutCall (cutRequest B s t) b Y) p x fun t _ ↦ t.calls = 1) :
    A = B ∧ a = b := by
  obtain ⟨Y,hy,ey⟩ := ha
  obtain ⟨Z,hz,ez⟩ := hb
  have eq : A = B := by
    by_contra h
    have hq : cutRequest A s t ≠ cutRequest B s t := fun e ↦ h (cuts_aux_network e)
    have ag : cuts_aux_agree (cutCall (cutRequest A s t) a Y)
        (cutCall (cutRequest B s t) b Z) False := by
      simp only [cuts_aux_agree,cutCall]
      grind
    obtain ⟨u,v,hu,_,hc,_⟩ := cuts_aux_same ag p x _ _ (ra Y ey) (rb Z ez)
    exact Nat.zero_ne_one (hc.resolve_right id |>.symm.trans hu)
  subst B
  let no : Calls := fun _ _ _ ↦ False
  have ag : cuts_aux_agree no no True := by simp [cuts_aux_agree,no]
  obtain ⟨u,v,hu,hv,_⟩ := cuts_aux_same ag cut (cutRequest A s t)
    (fun t _ ↦ t = a) (fun t _ ↦ t = b) (Seed.quiet hy _ rfl) (Seed.quiet hz _ rfl)
  exact ⟨rfl,hu.symm.trans hv⟩

end

section
open Cuts
variable {N B n : ℕ} {p q r : Code} {x y z : Value}

/-- Width-controlled arithmetic, including partial sums of the cut prices. -/
private def cuts_aux_eval (N B : ℕ) (p : Code) (x y : Value) :=
  ∀ s, N ≤ s → x.words ≤ s → x.width ≤ B →
    ∃ t, Exec silent p x t y ∧ t.time ≤ budget p s ∧ t.bits ≤ B ∧
      y.words ≤ t.time ∧ y.width ≤ B

private theorem cuts_aux_copy (h : Limited N p x y) : cuts_aux_eval N B p x y := by
  intro s hn hs hb
  obtain ⟨t,he,ht,hw,hy,hb'⟩ := h s hn hs
  exact ⟨t,he,ht,hw.trans hb,hy,hb'.trans hb⟩

private theorem cuts_aux_comp (a : cuts_aux_eval N B p x y) (b : cuts_aux_eval N B q y z) :
    cuts_aux_eval N B (.comp p q) x z := by
  intro s hn hs hb
  obtain ⟨t,ht,tt,tb,tw,ty⟩ := a s hn hs hb
  obtain ⟨u,hu,ut,ub,uw,uy⟩ := b (s + budget p s) (by omega) (by omega) ty
  exact ⟨_,.comp ht hu,Nat.succ_le_succ (Nat.add_le_add tt ut),max_le tb ub,
    uw.trans ((Nat.le_add_left ..).trans (Nat.le_succ _)),uy⟩

private theorem cuts_aux_pair (a : cuts_aux_eval N B p x y) (b : cuts_aux_eval N B q x z) :
    cuts_aux_eval N B (.pair p q) x (.pair y z) := by
  intro s hn hs hb
  obtain ⟨t,ht,tt,tb,tw,ty⟩ := a s hn hs hb
  obtain ⟨u,hu,ut,ub,uw,uy⟩ := b s hn hs hb
  refine ⟨_,.pair ht hu,Nat.add_le_add (Nat.succ_le_succ (Nat.add_le_add tt ut))
    (Nat.pow_le_pow_left ?_ _),max_le (max_le tb ub) (max_le ty uy),?_,max_le ty uy⟩
  · simp only [Value.words]; omega
  · simp only [Value.words,Cost.pair,Cost.join]; omega

private theorem cuts_aux_op {o : Prim} {u v w : ℚ} (a : cuts_aux_eval N B p x (.rat u))
    (b : cuts_aux_eval N B q x (.rat v)) (h : o.eval (.pair (.rat u) (.rat v)) = some (.rat w))
    (hw : ratSize w ≤ B) : cuts_aux_eval N B (op o p q) x (.rat w) := by
  apply cuts_aux_comp (cuts_aux_pair a b)
  intro s _ hs hb
  refine ⟨_,.prim h,Nat.pow_le_pow_left ?_ _,max_le hb hw,?_,hw⟩
  · rw [Value.words]
    have := Nat.le_self_pow (by decide : 2 ≠ 0) (s+2)
    omega
  · exact Nat.one_le_pow _ _ (by omega)

private theorem cuts_aux_if {b : Bool} (a : Limited N p x (.bit b))
    (h : cuts_aux_eval N B (if b then q else r) x y) :
    cuts_aux_eval N B (.branch p q r) x y := by
  intro s hn hs hb
  obtain ⟨t,ht,tt,tb,_⟩ := a s hn hs
  obtain ⟨u,hu,ut,ub,uw,uy⟩ := h s hn hs hb
  cases b
  · exact ⟨_,.branchF ht hu,Nat.succ_le_succ (Nat.add_le_add tt (ut.trans (Nat.le_add_left ..))),
      max_le (tb.trans hb) ub,uw.trans ((Nat.le_add_left ..).trans (Nat.le_succ _)),uy⟩
  · exact ⟨_,.branchT ht hu,Nat.succ_le_succ (Nat.add_le_add tt (ut.trans (Nat.le_add_right ..))),
      max_le (tb.trans hb) ub,uw.trans ((Nat.le_add_left ..).trans (Nat.le_succ _)),uy⟩

private def cuts_aux_sum (p q r : Code) : Code :=
  .loop p q (op .addQ (right.comp right) ((left.pair (right.comp left)).comp r))

private theorem cuts_aux_total {f : Fin n → ℚ} {W : ℕ} (hn : n ≤ N) (hp : Limited N p x (.idx n))
    (hq : cuts_aux_eval N B q x (.rat 0))
    (body : ∀ i, cuts_aux_eval N B r (.pair x (.idx i.val)) (.rat (f i)))
    (hw : ∀ i, ratSize (f i) ≤ W) (hz : 2 ≤ W) (hb : 2 * (n * W) + 3 ≤ B) :
    cuts_aux_eval N B (cuts_aux_sum p q r) x (.rat (∑ i, f i)) := by
  have width (k) : ratSize (upto f k) ≤ B := by
    apply (ratSize_sum _ _).trans
    apply le_trans _ hb
    have le (i : Fin n) : ratSize (if i.val < k then f i else 0) ≤ W := by
      split
      · exact hw i
      · exact hz
    have h := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ le i
    simpa using Nat.add_le_add_left (Nat.mul_le_mul_left 2 h) 3
  let step := op .addQ (right.comp right) ((left.pair (right.comp left)).comp r)
  let state (k) := Value.rat (upto f k)
  have iter (i : Fin n) : cuts_aux_eval N B step (.pair x (.pair (.idx i.val) (state i.val)))
      (state (i.val+1)) := by
    refine cuts_aux_op (cuts_aux_copy (Limited.snd.comp Limited.snd))
      (cuts_aux_comp (cuts_aux_copy (Limited.fst.pair (Limited.snd.comp Limited.fst))) (body i))
      ?_ (width _)
    simp [Prim.eval,upto_step]
  intro s hN hs hx
  obtain ⟨t,ht,tt,tb,_⟩ := hp s hN hs
  rw [← upto_full f]
  rw [← upto_zero f] at hq
  obtain ⟨u,hu,ut,ub,uw,_⟩ := hq s hN hs hx
  choose a ha atime ab aw _ using fun i ↦ iter i (3*s+4) (by omega)
    (by simp only [Value.words,state]; omega)
    (by simpa [Value.width,state] using And.intro hx (width i.val))
  have sum : (Cost.many a).time ≤ s * budget step (3*s+4) + (s+1)^2 := by
    refine Nat.add_le_add ((Finset.sum_le_sum fun i _ ↦ atime i).trans ?_)
      (Nat.pow_le_pow_left (by omega) _)
    simpa using Nat.mul_le_mul_right (budget step (3*s+4)) (hn.trans hN)
  refine ⟨_,.loop (y := state) ht hu ha,Nat.succ_le_succ (Nat.add_le_add tt
    (Nat.succ_le_succ (Nat.add_le_add ut sum))),max_le (tb.trans hx)
      (max_le ub (Finset.sup_le (s := Finset.univ) fun i _ ↦ ab i)),?_,width n⟩
  simp only [Value.words,Cost.join]
  omega

end

section
open Cuts
open Requests.Limited
variable {N B n : ℕ} {A : List (Arc n)} {w : Fin n → ℚ}

private def cuts_aux_zeroQ : Code :=
  let v := left.comp right
  let a := op .get v (Requests.zero (Requests.len v))
  op .subQ a a

private theorem cuts_aux_zero_run {z : Value} (hn : 0 < n) (hb : 2 ≤ B) :
    cuts_aux_eval N B cuts_aux_zeroQ (.pair (weightedGraph A w) z) (.rat 0) := by
  have hg : Limited N (op .get (left.comp right) (Requests.zero (Requests.len (left.comp right))))
      (.pair (weightedGraph A w) z) (.rat (w ⟨0,hn⟩)) :=
    (Limited.fst.comp Limited.snd).get (Limited.fst.comp Limited.snd).len.zero hn
  exact cuts_aux_op (cuts_aux_copy hg) (cuts_aux_copy hg) (by simp [Prim.eval]) hb

private def cuts_aux_price : Code :=
  let edges := left.comp left
  let weights := left.comp right
  let mask := left.comp (right.comp right)
  let arc := op .get (left.comp edges) right
  let active := op .and (op .get mask (arc.comp left |>.comp left))
    ((op .get mask (arc.comp left |>.comp right)).comp (.prim .not))
  let cap := Code.branch active (arc.comp right) (left.comp cuts_aux_zeroQ)
  let vertex := Code.branch (op .get mask right) (op .get (left.comp weights) right)
    (left.comp cuts_aux_zeroQ)
  op .subQ (cuts_aux_sum (Requests.len edges) cuts_aux_zeroQ cap)
    (cuts_aux_sum (Requests.len weights) cuts_aux_zeroQ vertex)

private def cuts_aux_bits (s W : ℕ) := 2 * (2 * (2 * (s * (W+2)) + 3) + 1) + W + 2

private theorem cuts_aux_price_run (hn : 0 < n) (X : Finset (Fin n)) {W : ℕ}
    (hw : (weightedGraph A w).width ≤ W) (hs : n ≤ N) (ha : A.length ≤ N)
    (hb : cuts_aux_bits N W ≤ B) :
    cuts_aux_eval N B cuts_aux_price (.pair (weightedGraph A w) (.selection (some X)))
      (.rat (objective A w X)) := by
  let x := Value.pair (weightedGraph A w) (.selection (some X))
  let a (i : Fin A.length) := A.get i
  let f (i : Fin A.length) := if (a i).u ∈ X ∧ (a i).v ∉ X then (a i).capacity else 0
  let g (i : Fin n) := if i ∈ X then w i else 0
  have eq : objective A w X = (∑ i, f i) - ∑ i, g i := by
    unfold objective leaving
    congr 1
    · rw [← List.sum_ofFn]
      unfold f a
      rw [List.ofFn_comp' A.get (fun b ↦ if b.u ∈ X ∧ b.v ∉ X then b.capacity else 0),List.ofFn_get]
    · simp [g]
  have edge : Limited N (left.comp left) x (graph A) := Limited.fst.comp Limited.fst
  have vertex : Limited N (left.comp right) x (.vec n fun i ↦ .rat (w i)) :=
    Limited.fst.comp Limited.snd
  have mask : Limited N (right.comp right) x (.mask X) := Limited.snd.comp Limited.snd
  have h0 : cuts_aux_eval N B cuts_aux_zeroQ x (.rat 0) :=
    cuts_aux_zero_run hn (by unfold cuts_aux_bits at hb; omega)
  have fw (i) : ratSize (f i) ≤ W + 2 := by
    unfold f
    split
    · have he : ratSize (a i).capacity ≤ (graph A).width :=
        (le_max_right ..).trans (Finset.le_sup (s := Finset.univ)
          (f := fun j ↦ (Value.pair (.endpoints ((a j).u,(a j).v)) (.rat (a j).capacity)).width)
          (Finset.mem_univ i))
      exact (he.trans ((le_max_left ..).trans hw)).trans (by omega)
    · exact (show ratSize 0 = 2 by decide).le.trans (by omega)
  have gw (i) : ratSize (g i) ≤ W + 2 := by
    unfold g
    split
    · exact ((Finset.le_sup (f := fun j ↦ ratSize (w j)) (Finset.mem_univ i)).trans
        ((le_max_right ..).trans hw)).trans (by omega)
    · exact (show ratSize 0 = 2 by decide).le.trans (by omega)
  have bound {m} (hm : m ≤ N) : 2 * (m * (W+2)) + 3 ≤ B := by
    have := Nat.mul_le_mul_right (W+2) hm
    unfold cuts_aux_bits at hb
    omega
  rw [eq]
  refine cuts_aux_op (cuts_aux_total ha edge.len h0 ?_ fw (by omega) (bound ha))
    (cuts_aux_total hs vertex.len h0 ?_ gw (by omega) (bound hs)) rfl ?_
  · intro i
    have e : Limited N (op .get (left.comp (left.comp left)) right)
        (.pair x (.idx i.val)) (.pair (.endpoints ((a i).u,(a i).v)) (.rat (a i).capacity)) :=
      (Limited.fst.comp edge).get Limited.snd i.isLt
    have m := @Limited.fst N x (.idx i.val)
    refine cuts_aux_if (b := decide ((a i).u ∈ X ∧ (a i).v ∉ X))
      (((m.comp mask).get ((e.comp Limited.fst).comp Limited.fst) (a i).u.isLt).op₂
        (((m.comp mask).get ((e.comp Limited.fst).comp Limited.snd) (a i).v.isLt).comp
          (Limited.simple (a := .not) rfl rfl)) (by simp [Prim.eval])) ?_
    by_cases h : (a i).u ∈ X ∧ (a i).v ∉ X
    · simp only [f,h]
      exact cuts_aux_copy (e.comp Limited.snd)
    · simp only [f,h,decide_false,Bool.false_eq_true,ite_false]
      exact cuts_aux_comp (cuts_aux_copy m) h0
  · intro i
    refine cuts_aux_if ((Limited.fst.comp mask).get Limited.snd i.isLt) ?_
    by_cases h : i ∈ X
    · simp only [g,h,decide_true,ite_true]
      exact cuts_aux_copy ((Limited.fst.comp vertex).get Limited.snd i.isLt)
    · simp only [g,h,decide_false,Bool.false_eq_true,ite_false]
      exact cuts_aux_comp (cuts_aux_copy Limited.fst) h0
  · have sum {m} (v : Fin m → ℚ) (hm : m ≤ N) (hv : ∀ i, ratSize (v i) ≤ W+2) :
        ratSize (∑ i, v i) ≤ 2 * (N * (W+2)) + 3 := by
      apply (ratSize_sum _ _).trans
      have le : ∑ i, ratSize (v i) ≤ m*(W+2) := by
        simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ hv i)
      have := le.trans (Nat.mul_le_mul_right _ hm)
      omega
    have := sum f ha fw
    have := sum g hs gw
    apply (ratSize_sub ..).trans
    unfold cuts_aux_bits at hb
    omega

end

section
open Cuts
variable {N B n : ℕ} {A : List (Arc n)} {w : Fin n → ℚ}

private def cuts_aux_recover : Code :=
  let count := Requests.len (right.comp right)
  let entry := (right.comp right).pair cuts_aux_price
  .branch (right.comp left) (single (one count) entry) (nil count)

private theorem cuts_aux_recover_run (hn : 0 < n) (X : Option (Finset (Fin n))) {W : ℕ}
    (hw : (weightedGraph A w).width ≤ W) (hs : n+1 ≤ N) (ha : A.length ≤ N)
    (hb : cuts_aux_bits N W ≤ B) :
    cuts_aux_eval N B cuts_aux_recover (.pair (weightedGraph A w) (.selection X))
      (.minimumReply (X.map fun S ↦ (S,objective A w S))) := by
  cases X with
  | none => exact cuts_aux_copy ((Limited.snd.comp Limited.fst).no
      ((Limited.snd.comp Limited.snd).len.nil _))
  | some X =>
    refine cuts_aux_if (b := true) (Limited.snd.comp Limited.fst) ?_
    have count : Limited N (one (len (right.comp right)))
        (.pair (weightedGraph A w) (.selection (some X))) (.idx 1) :=
      (Limited.snd.comp Limited.snd).len.one hn hs
    have e := cuts_aux_pair (cuts_aux_copy (Limited.snd.comp Limited.snd))
      (cuts_aux_price_run hn X hw (by omega) ha hb)
    intro s hN hW hB
    obtain ⟨t,ht,tt,tb,_⟩ := count s hN hW
    obtain ⟨u,hu,ut,ub,uw,uy⟩ := (cuts_aux_comp (cuts_aux_copy (Limited.fst (y := .idx 0))) e)
      (3*s+4) (by omega) (by simp only [Value.words,Value.selection] at hW ⊢; omega)
        (by simpa [Value.width,Value.selection] using hB)
    let entry := Value.pair (.mask X) (.rat (objective A w X))
    have eq : Value.minimumReply (some (X,objective A w X)) = .vec 1 (fun _ ↦ entry) := by
      apply congrArg (Value.vec 1)
      funext i
      change Fin 1 at i
      obtain rfl : i = (0 : Fin 1) := Subsingleton.elim ..
      rfl
    simp only [Option.map_some,eq]
    refine ⟨_,.tab (b := fun _ ↦ u) ht (fun i ↦ ?_),Nat.succ_le_succ (Nat.add_le_add tt ?_),
      max_le (tb.trans hB) (Finset.sup_le (s := (Finset.univ : Finset (Fin 1))) fun _ _ ↦ ub),?_,
      Finset.sup_le (s := (Finset.univ : Finset (Fin 1))) fun _ _ ↦ uy⟩
    · obtain rfl : i = (0 : Fin 1) := Subsingleton.elim ..
      exact hu
    · simp only [Cost.many,Fin.sum_univ_one]
      exact Nat.add_le_add (ut.trans (Nat.le_mul_of_pos_left _ (by omega)))
        (Nat.pow_le_pow_left (by omega) _)
    · change entry.words ≤ u.time at uw
      simp only [Cost.join,Cost.many,Value.words,Fin.sum_univ_one]
      omega

private def cuts_aux_prepare : Code :=
  let n := Requests.len (left.comp right)
  let size := op .add n (op .add (one n) (one n))
  .pair size (.pair left right)

private theorem cuts_aux_prepare_run (hn : 0 < n) (hs : n+1 ≤ N) (E : Description n) :
    Limited N cuts_aux_prepare (.pair (weightedGraph A w) E.input)
      (.pair (.idx (n+2)) (.pair (weightedGraph A w) E.input)) := by
  have sz : Limited N (len (left.comp right)) (.pair (weightedGraph A w) E.input) (.idx n) :=
    (Limited.fst.comp Limited.snd).len
  have u := sz.one hn hs
  exact (sz.op₂ (u.op₂ u (o := .add) (w := .idx 2) rfl) rfl).pair
    (Limited.fst.pair Limited.snd)

private def cuts_aux_reduce (p : Code) : Code :=
  .comp (.pair left (.comp cuts_aux_prepare p)) cuts_aux_recover

private def cuts_aux_fee (N : ℕ) :=
  let M := 5*N+10
  (1+N+N+M)^2 + ((M+N+1)^2 + (budget cuts_aux_prepare M + N + 1) + 1 +
    (1+N+M+M)^2 + budget cuts_aux_recover M + 1) + 1

private theorem cuts_aux_fee_time {Ω : Type} {d N : Ω → ℕ} (h : Time d N) :
    Time d (fun i ↦ cuts_aux_fee (N i)) := by
  have m := ((Small.const 5).mul h).add (.const 10)
  have u := Small.const (N := d) (P := fun _ _ ↦ True) 1
  exact (((((u.add h).add h).add m).pow 2).add
    (((((((m.add h).add u).pow 2).add (((budgetTime _ m).add h).add u)).add u).add
      ((((u.add h).add m).add m).pow 2)).add (budgetTime _ m) |>.add u)).add u

private theorem cuts_aux_desc_width (E : Description n) : E.input.width = 0 := by
  simp [Description.input,Value.width,Value.ofList,Value.endpoints]

end

section
open Cuts

variable {n N B : ℕ} {A : List (Arc n)} {w : Fin n → ℚ} {D E : Description n}
    {p cut : Code}

private def cuts_aux_answer (E : Description n)
    (Y : Finset (Fin (n+2))) :=
  if restriction Y ∈ E.family then some (restriction Y) else none

/-- Lemma 5.2 returns a selection. Preserve the graph across the call and
append the exact objective to a successful reply, including both costs. -/
private theorem cuts_aux_reduction (hn : 0 < n) (hs : n+1 ≤ N) (ha : A.length ≤ N)
    (hg : (weightedGraph A w).words ≤ N) (hd : E.input.words ≤ N)
    (hb : cuts_aux_bits N (weightedGraph A w).width ≤ B)
    {q : Value} {cost : Cost} {Y : Finset (Fin (n+2))}
    (h : WithRequests (cutCall q cost Y) p
      (.pair (.idx (n+2)) (.pair (weightedGraph A w) E.input)) fun t y ↦
        t.calls = 1 ∧ t.time ≤ N ∧ t.bits ≤ B ∧
        y = .selection (cuts_aux_answer E Y) ∧
        Selection E.family (objective A w) (cuts_aux_answer E Y)) :
    WithRequests (cutCall q cost Y) (cuts_aux_reduce p) (.pair (weightedGraph A w) E.input)
      fun t y ↦
        let a := (Cost.formPair (weightedGraph A w) E.input).join t
        t.calls = 1 ∧ a.time ≤ cuts_aux_fee N ∧ a.bits ≤ B ∧
        y = recovered A w E Y ∧ y.width ≤ B ∧
        ∃ b, y = .minimumReply b ∧ Answer E.family (objective A w) b := by
  obtain ⟨u,_,⟨uc,ut,ub,rfl,sel⟩,run⟩ := cuts_aux_fixed h
  let g := weightedGraph A w
  let x := g.pair E.input
  let M := 5*N+10
  have gw : g.width ≤ B := by unfold cuts_aux_bits at hb; unfold g; omega
  have hw : x.words ≤ M := by simp only [x,g,M,Value.words]; omega
  have bw : x.width ≤ B := max_le gw (by rw [cuts_aux_desc_width]; omega)
  obtain ⟨v,hv,vt,vb,_⟩ := cuts_aux_prepare_run (A := A) (w := w) hn hs E M
    (by unfold M; omega) hw
  let S := cuts_aux_answer E Y
  have sw : (Value.selection S).words ≤ M := by
    simp [M,Value.selection,Value.words]
    omega
  have sb : (Value.selection S).width = 0 := by simp [Value.selection,Value.width]
  have out : (g.pair (.selection S)).words ≤ M := by
    simp [M,g,Value.selection,Value.words]
    omega
  obtain ⟨z,hz,zt,zb,_,zw⟩ := cuts_aux_recover_run (A := A) (w := w) hn S le_rfl hs ha hb
    M (by unfold M; omega) out (max_le gw (by rw [sb]; omega))
  have he : Exec silent left x (.step x g) g := .prim rfl
  rw [cuts_aux_reduce,WithRequests,RunSpec.comp,WithRequests,RunSpec.pair]
  apply Seed.quiet he
  rw [WithRequests,RunSpec.comp]
  apply Seed.quiet hv
  apply (run _).mpr
  apply Seed.quiet hz
  refine ⟨?_,?_,?_,?_,zw,_,rfl,?_⟩
  · simp [Cost.join,Cost.pair,Cost.step,uc,(Seed.noQueries hv).1,(Seed.noQueries hz).1]
  · have fc : (Cost.formPair g E.input).time ≤ (1+N+N+M)^2 :=
      Nat.pow_le_pow_left (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left hg _) hd) hw) _
    have sc : (Cost.step x g).time ≤ (M+N+1)^2 :=
      Nat.pow_le_pow_left (Nat.succ_le_succ (Nat.add_le_add hw hg)) _
    have pc : (Cost.formPair g (.selection S)).time ≤ (1+N+M+M)^2 :=
      Nat.pow_le_pow_left (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left hg _) sw) out) _
    exact Nat.succ_le_succ (Nat.add_le_add fc (Nat.succ_le_succ (Nat.add_le_add
      (Nat.add_le_add (Nat.succ_le_succ (Nat.add_le_add sc
        (Nat.succ_le_succ (Nat.add_le_add vt ut)))) pc) zt)))
  · exact max_le bw (max_le (max_le (max_le (max_le bw gw) (max_le (vb.trans bw) ub))
      (max_le gw (by rw [show cuts_aux_answer E Y = S from rfl,sb]; omega))) zb)
  · simp only [recovered,S,cuts_aux_answer]
    split <;> rfl
  · change Selection _ _ S at sel
    revert sel
    cases S <;> simp [Answer,Selection]

private def cuts_aux_request (reduce cut : Code) (A : List (Arc n)) (w : Fin n → ℚ)
    (D E : Description n) (N B : ℕ) :=
  (∃ t y, minimumCut reduce cut A w D E.input t y) ∧
  ∀ t y, minimumCut reduce cut A w D E.input t y →
    t.calls = 1 ∧ t.time ≤ cuts_aux_fee N ∧ t.bits ≤ B ∧ y.width ≤ B ∧
    ∃ b, y = .minimumReply b ∧ Answer E.family (objective A w) b

private theorem cuts_aux_ordinary :
    ∃ (reduce cut : Code) (c b : ℕ), ∀ (n : ℕ) (A : List (Arc n)) (w : Fin n → ℚ)
      (D E : Description n) (N B : ℕ), Strengthens D E → 0 < n → n+1 ≤ N → A.length ≤ N →
      (weightedGraph A w).words ≤ N → E.input.words ≤ N →
      (2 + n + A.length + D.arcs.length)^c ≤ N →
      (2 + n + A.length + D.arcs.length + (weightedGraph A w).width)^b ≤ B →
      cuts_aux_bits N (weightedGraph A w).width ≤ B →
      cuts_aux_request reduce cut A w D E N B := by
  obtain ⟨p,cut,c,b,hp⟩ := minimumCutWithRequirements
  refine ⟨cuts_aux_reduce p,cut,c,b,?_⟩
  intro n A w D E N B he hn hs ha hg hd ht hw hb
  let s := (Fin.last n).castSucc
  let t := Fin.last (n+1)
  obtain ⟨U,hu,hr,_,a,hc,h⟩ := hp n A w E
  let q := cutRequest U s t
  let g := weightedGraph A w
  let run (Y : Finset (Fin (n+2))) :=
    WithRequests (cutCall q a Y) (cuts_aux_reduce p) (g.pair E.input)
  have all (Y) (hy : MinimumSourceSide U s t Y) :
      run Y fun v y ↦
        let z := (Cost.formPair g E.input).join v
        v.calls = 1 ∧ z.time ≤ cuts_aux_fee N ∧ z.bits ≤ B ∧
        y = recovered A w E Y ∧ y.width ≤ B ∧
        ∃ r, y = .minimumReply r ∧ Answer E.family (objective A w) r := by
    apply cuts_aux_reduction hn hs ha hg hd hb
    obtain ⟨v,y,⟨vc,vt,vb,vy,vs⟩,hv⟩ := cuts_aux_fixed (h Y hy)
    apply (hv _).mpr
    rw [he.2.2] at vt vb
    simp only [Value.width,cuts_aux_desc_width,max_zero,zero_max] at vb
    exact ⟨vc,vt.trans ht,vb.trans hw,vy,vs⟩
  have recov (Y) (hy : MinimumSourceSide U s t Y) :
      run Y fun v y ↦ v.calls = 1 ∧ y = recovered A w E Y := by
    obtain ⟨v,y,⟨vc,_,_,vy,_⟩,hv⟩ := cuts_aux_fixed (all Y hy)
    exact (hv _).mpr ⟨vc,vy⟩
  constructor
  · obtain ⟨Y,_,hy⟩ := id hc
    obtain ⟨v,y,_,hv⟩ := cuts_aux_fixed (all Y hy)
    exact ⟨_,_,E,he,rfl,U,hu,hr,a,hc,recov,Y,hy,(hv _).mpr ⟨rfl,rfl⟩⟩
  · rintro l z ⟨E',_,eq,V,_,_,a',hc',recov',Y,hy,hv⟩
    obtain rfl := cuts_aux_description eq
    have unique := cuts_aux_unique (p := cuts_aux_reduce p) (x := g.pair E.input) hc hc'
    obtain ⟨rfl,rfl⟩ := unique (fun X hX ↦ by
      obtain ⟨u,y,⟨uc,_⟩,h⟩ := cuts_aux_fixed (recov X hX)
      exact (h _).mpr uc) (fun X hX ↦ by
      obtain ⟨u,y,⟨uc,_⟩,h⟩ := cuts_aux_fixed (recov' X hX)
      exact (h _).mpr uc)
    obtain ⟨v,y,⟨vc,vt,vb,_,yw,ans⟩,hrun⟩ := cuts_aux_fixed (all Y hy)
    obtain ⟨rfl,rfl⟩ := (hrun _).mp hv
    exact ⟨by simp [Cost.join,Cost.formPair,vc],vt,vb,yw,ans⟩

end

/-! ### Passing the membership requirements to a minimization subroutine -/

private def cuts_aux_move : Code :=
  .pair (left.comp left) ((left.comp right).pair right)

/-- Save the description across compositions and iteration bodies. The original
control flow and the values returned by the ordinary oracle are unchanged. -/
private def cuts_aux_lift (sub : Code) : Code → Code
  | .prim p => right.comp (.prim p)
  | .ask => sub
  | .pair p q => .pair (cuts_aux_lift sub p) (cuts_aux_lift sub q)
  | .comp p q => .comp (.pair left (cuts_aux_lift sub p)) (cuts_aux_lift sub q)
  | .branch p q r => .branch (cuts_aux_lift sub p) (cuts_aux_lift sub q) (cuts_aux_lift sub r)
  | .tab p q => .tab (cuts_aux_lift sub p) (cuts_aux_move.comp (cuts_aux_lift sub q))
  | .loop p q r => .loop (cuts_aux_lift sub p) (cuts_aux_lift sub q)
      (cuts_aux_move.comp (cuts_aux_lift sub r))

private structure cuts_aux_env where
  ctx : Value
  T : ℕ
  B : ℕ
  K : ℕ
  words : ctx.words ≤ T
  width : ctx.width ≤ B
  step : Seed.unitCost T ≤ K
  move : budget cuts_aux_move (2*T+1) + 1 ≤ K

section
variable {E : cuts_aux_env} {x y z : Value} {a b u v : Cost} {P Q : RunSpec}

private structure cuts_aux_cost (E : cuts_aux_env) (a u : Cost) : Prop where
  time : a.time ≤ E.T → u.time ≤ a.time * (2*E.K+2)
  bits : u.bits ≤ max E.B a.bits
  seen : a.seen ≤ E.B

private def cuts_aux_size (x : Value) (a : Cost) := x.words ≤ a.time ∧ x.width ≤ a.bits

private def cuts_aux_sim (E : cuts_aux_env) (P Q : RunSpec) :=
  ∀ x R S, P x R → (∀ a y, R a y → cuts_aux_size x a →
    ∀ u, cuts_aux_cost E a u → S u y) → Q (.pair E.ctx x) S

private theorem cuts_aux_step (x y : Value) : cuts_aux_size x (.step x y) :=
  ⟨(show x.words ≤ x.words + y.words + 1 by omega).trans (Nat.le_self_pow (by decide) _),
    le_max_left ..⟩

private theorem cuts_aux_cost_join (ha : cuts_aux_cost E a u) (hb : cuts_aux_cost E b v) :
    cuts_aux_cost E (a.join b) (u.join v) := by
  obtain ⟨ht,hb',hs⟩ := ha
  obtain ⟨kt,kb,ks⟩ := hb
  constructor
  · simp only [Cost.join,Nat.add_mul,one_mul]
    intro h
    specialize ht (by omega)
    specialize kt (by omega)
    omega
  · simp only [Cost.join]; omega
  · exact max_le hs ks

private theorem cuts_aux_size_join (ha : cuts_aux_size x a) (b : Cost) :
    cuts_aux_size x (a.join b) :=
  ⟨ha.1.trans ((Nat.le_add_right ..).trans (Nat.le_succ _)),ha.2.trans (le_max_left ..)⟩

private theorem cuts_aux_pair_cost (ha : cuts_aux_cost E a u) (hb : cuts_aux_cost E b v) (y z : Value) :
    cuts_aux_cost E (.pair a b y z) (.pair u v y z) := by
  obtain ⟨ht,hb,hs⟩ := cuts_aux_cost_join ha hb
  constructor
  · simp only [Cost.pair,Nat.add_mul]
    intro h
    exact Nat.add_le_add (ht (by omega)) (Nat.le_mul_of_pos_right _ (by omega))
  · simp only [Cost.pair]; omega
  · exact hs

private theorem cuts_aux_comp_cost (ha : cuts_aux_cost E a u) (hb : cuts_aux_cost E b v)
    (hx : cuts_aux_size x a) (hy : cuts_aux_size y b) :
    cuts_aux_cost E (a.join b)
      ((Cost.pair (.step (.pair E.ctx x) E.ctx) u E.ctx y).join v) := by
  obtain ⟨ax,ab⟩ := hx
  obtain ⟨by',bb⟩ := hy
  have ew := E.words
  have eb := E.width
  constructor
  · simp only [Cost.pair,Cost.join,Nat.add_mul,one_mul]
    intro h
    have ht := ha.time (by omega)
    have kt := hb.time (by omega)
    have st : (Cost.step (.pair E.ctx x) E.ctx).time ≤ E.K :=
      (Nat.pow_le_pow_left (by simp only [Value.words]; omega) _).trans E.step
    have pt : (Cost.formPair E.ctx y).time ≤ E.K :=
      (Nat.pow_le_pow_left (by simp only [Value.words]; omega) _).trans E.step
    omega
  · have := ha.bits
    have := hb.bits
    simp only [Cost.join,Cost.pair,Cost.formPair,Cost.step,Value.width]
    omega
  · exact max_le ha.seen hb.seen

private def cuts_aux_body (E : cuts_aux_env) (a u : Cost) :=
  (a.time ≤ E.T → u.time ≤ a.time * (2*E.K+2) + E.K) ∧
    u.bits ≤ max E.B a.bits ∧ a.seen ≤ E.B

private theorem cuts_aux_many {n : ℕ} {t w : Fin n → Cost}
    (h : ∀ i, cuts_aux_body E (t i) (w i)) : cuts_aux_cost E (.many t) (.many w) := by
  constructor
  · intro ht
    have le : ∑ i, (w i).time ≤ (∑ i, (t i).time) * (2*E.K+2) + n * E.K := by
      simpa [Finset.sum_add_distrib,Finset.sum_mul] using
        Finset.sum_le_sum (s := Finset.univ) fun i _ ↦
          (h i).1 ((Cost.many_le (a := t) i).1.trans ht)
    have m := Nat.mul_le_mul_right E.K
      ((Nat.le_succ n).trans (Nat.le_self_pow (by decide : 2 ≠ 0) _))
    change n*E.K ≤ (n+1)^2*E.K at m
    simp only [Cost.many,Nat.add_mul,Nat.mul_add,Nat.mul_left_comm _ 2 E.K] at le m ⊢
    omega
  · exact Finset.sup_le (s := Finset.univ) fun i _ ↦
      (h i).2.1.trans (max_le_max le_rfl (Cost.many_le (a := t) i).2.2)
  · exact Finset.sup_le (s := Finset.univ) fun i _ ↦ (h i).2.2

private theorem cuts_aux_iter {c : Calls} {p : Code} (h : cuts_aux_sim E P (WithRequests c p))
    (x y : Value) (R S : Cost → Value → Prop) (hp : P (.pair x y) R)
    (done : ∀ a z, R a z → ∀ u, cuts_aux_body E a u → S u z) :
    WithRequests c (cuts_aux_move.comp p) (.pair (.pair E.ctx x) y) S := by
  let i := Value.pair (.pair E.ctx x) y
  let M := max (2*E.T+1) i.words
  have mv : Limited 0 cuts_aux_move i (.pair E.ctx (.pair x y)) :=
    (Limited.fst.comp Limited.fst).pair ((Limited.fst.comp Limited.snd).pair Limited.snd)
  obtain ⟨t,ht,tt,tb,_⟩ := mv M (Nat.zero_le _) (le_max_right ..)
  rw [WithRequests,RunSpec.comp]
  apply Seed.quiet ht
  apply h _ _ _ hp
  rintro a z ha ⟨aw,ab⟩ u hu
  refine done a z ha _ ⟨?_,?_,hu.seen⟩
  · intro he
    have hm : M = 2*E.T+1 := by
      have := E.words
      apply max_eq_left
      simp only [i,Value.words] at aw ⊢
      omega
    rw [hm] at tt
    have := E.move
    have := hu.time he
    simp only [Cost.join]; omega
  · have := hu.bits
    have := E.width
    simp only [i,Value.width,Cost.join] at ab tb ⊢
    omega

end

section

variable {E : cuts_aux_env} {c d : Calls} {p sub : Code}

private theorem cuts_aux_tab_sim
    (h : cuts_aux_sim E (WithRequests c p) (WithRequests d (cuts_aux_lift sub p)))
    (x : Value) (n : ℕ) (R S : (Fin n → Cost) → (Fin n → Value) → Prop)
    (hp : tabRuns (WithRequests c p) x n R)
    (done : ∀ a y, R a y → ∀ u, (∀ i, cuts_aux_body E (a i) (u i)) → S u y) :
    tabRuns (WithRequests d (cuts_aux_move.comp (cuts_aux_lift sub p))) (.pair E.ctx x) n S := by
  induction n with
  | zero => exact done _ _ hp _ fun i ↦ i.elim0
  | succ n ih =>
    rw [tabRuns] at hp ⊢
    apply ih _ _ hp
    intro a y ha u hu
    apply cuts_aux_iter h _ _ _ _ ha
    intro b w hb v hv
    apply done _ _ hb
    intro i
    cases i using Fin.lastCases with
    | last => simpa using hv
    | cast i => simpa using hu i

private theorem cuts_aux_loop_sim
    (h : cuts_aux_sim E (WithRequests c p) (WithRequests d (cuts_aux_lift sub p)))
    (x z : Value) (n : ℕ) (R S : (Fin n → Cost) → Value → Prop)
    (hp : loopRuns (WithRequests c p) x z n R)
    (done : ∀ a y, R a y → ∀ u, (∀ i, cuts_aux_body E (a i) (u i)) → S u y) :
    loopRuns (WithRequests d (cuts_aux_move.comp (cuts_aux_lift sub p))) (.pair E.ctx x) z n S := by
  induction n with
  | zero => exact done _ _ hp _ fun i ↦ i.elim0
  | succ n ih =>
    rw [loopRuns] at hp ⊢
    apply ih _ _ hp
    intro a y ha u hu
    apply cuts_aux_iter h _ _ _ _ ha
    intro b w hb v hv
    apply done _ _ hb
    intro i
    cases i using Fin.lastCases with
    | last => simpa using hv
    | cast i => simpa using hu i

private theorem cuts_aux_simulate
    (call : cuts_aux_sim E (WithRequests c .ask) (WithRequests d sub)) (p : Code) :
    cuts_aux_sim E (WithRequests c p) (WithRequests d (cuts_aux_lift sub p)) := by
  induction p with
  | ask => exact call
  | prim o =>
    rintro x R S ⟨a,y,ha,hy⟩ done
    cases ha with
    | prim he =>
      let t := Cost.step x y
      let u := Cost.step (.pair E.ctx x) x
      refine Seed.quiet (c := d) (Exec.comp (Exec.prim (p := .snd) rfl) (Exec.prim he))
        _ (done t y hy (cuts_aux_step x y) _ ?_)
      constructor
      · intro ht
        have ht' : t.time ≤ E.T := ht
        have hw := (cuts_aux_step x y).1.trans ht
        have := E.words
        have hu : u.time ≤ E.K :=
          (Nat.pow_le_pow_left (by simp only [Value.words]; omega) _).trans E.step
        have pos : 0 < t.time := by simp [t,Cost.step]
        have := Nat.le_mul_of_pos_left E.K pos
        change u.time + t.time + 1 ≤ t.time * (2*E.K+2)
        rw [Nat.mul_add,Nat.mul_left_comm]
        omega
      · have := E.width
        simp only [Cost.join,t,Cost.step,Value.width]; omega
      · exact Nat.zero_le _
  | pair p q ih jh =>
    intro x R S hp done
    rw [cuts_aux_lift,WithRequests,RunSpec.pair]
    apply ih _ _ _ hp
    intro a y ha hx u hu
    apply jh _ _ _ ha
    intro b z hb _ v hv
    have h := cuts_aux_size_join hx b
    exact done _ _ hb ⟨h.1.trans (Nat.le_add_right ..),h.2.trans (le_max_left ..)⟩ _
      (cuts_aux_pair_cost hu hv y z)
  | comp p q ih jh =>
    intro x R S hp done
    rw [cuts_aux_lift,WithRequests,RunSpec.comp,WithRequests,RunSpec.pair]
    apply Seed.quiet (Exec.prim (p := .fst) rfl)
    apply ih _ _ _ hp
    intro a y ha hx u hu
    apply jh _ _ _ ha
    exact fun b z hb hy v hv ↦ done _ _ hb (cuts_aux_size_join hx b) _
      (cuts_aux_comp_cost hu hv hx hy)
  | branch p q r ih jh kh =>
    intro x R S hp done
    rw [WithRequests,RunSpec.branch] at hp
    rw [cuts_aux_lift,WithRequests,RunSpec.branch]
    apply ih _ _ _ hp
    intro a y ha hx u hu
    cases y with
    | bit b =>
      cases b
      · apply kh _ _ _ ha
        exact fun b z hb _ v hv ↦ done _ _ hb (cuts_aux_size_join hx b) _ (cuts_aux_cost_join hu hv)
      · apply jh _ _ _ ha
        exact fun b z hb _ v hv ↦ done _ _ hb (cuts_aux_size_join hx b) _ (cuts_aux_cost_join hu hv)
    | _ => exact ha.elim
  | tab p q ih jh =>
    intro x R S hp done
    rw [WithRequests,RunSpec.tab] at hp
    rw [cuts_aux_lift,WithRequests,RunSpec.tab]
    apply ih _ _ _ hp
    intro a y ha hx u hu
    cases y with
    | idx n =>
      apply cuts_aux_tab_sim jh x n _ _ ha
      exact fun b z hb v hv ↦ done _ _ hb (cuts_aux_size_join hx _) _
        (cuts_aux_cost_join hu (cuts_aux_many hv))
    | _ => exact ha.elim
  | loop p q r ih jh kh =>
    intro x R S hp done
    rw [WithRequests,RunSpec.loop] at hp
    rw [cuts_aux_lift,WithRequests,RunSpec.loop]
    apply ih _ _ _ hp
    intro a y ha hx u hu
    cases y with
    | idx n =>
      apply jh _ _ _ ha
      intro b z hb _ v hv
      apply cuts_aux_loop_sim kh x z n _ _ hb
      exact fun t w ht l hl ↦ done _ _ ht (cuts_aux_size_join hx _) _
        (cuts_aux_cost_join hu (cuts_aux_cost_join hv (cuts_aux_many hl)))
    | _ => exact ha.elim

end

section

open Cuts
variable {n N B : ℕ} {A : List (Arc n)} {w : Fin n → ℚ} {D : Description n}
    {reduce cut : Code}

private def cuts_aux_pin (D : Description n) (P Q : Finset (Fin n)) : Description n :=
  ⟨D.required ∪ P,D.excluded ∪ Q,D.arcs,D.nodup⟩

private theorem cuts_aux_family (P Q : Finset (Fin n)) :
    (cuts_aux_pin D P Q).family = pin D.family P Q := by
  ext X
  rw [mem_pin]
  simp [Description.family,cuts_aux_pin,Finset.union_subset_iff]
  tauto

private def cuts_aux_union (p q : Code) : Code :=
  .tab (len p) (op .or (op .get (left.comp p) right) (op .get (left.comp q) right))

private theorem cuts_aux_union_run {x : Value} {p q : Code} {P Q : Finset (Fin n)}
    (hp : Limited N p x (.mask P)) (hq : Limited N q x (.mask Q)) (hs : n ≤ N) :
    Limited N (cuts_aux_union p q) x (.mask (P ∪ Q)) := by
  apply hp.len.tab hs
  intro i
  exact ((Limited.fst.comp hp).get Limited.snd i.isLt).op₂
    ((Limited.fst.comp hq).get Limited.snd i.isLt) (by simp [Prim.eval])

private def cuts_aux_query : Code :=
  let m := left.comp left
  .pair ((cuts_aux_union (m.comp left) (right.comp left)).pair
    (cuts_aux_union (m.comp right) (right.comp right))) (left.comp right)

private theorem cuts_aux_query_run (D : Description n) (P Q : Finset (Fin n)) (hs : n ≤ N) :
    Limited N cuts_aux_query (.pair D.input (.pair (.mask P) (.mask Q)))
      (cuts_aux_pin D P Q).input :=
  ((cuts_aux_union_run ((Limited.fst.comp Limited.fst).comp Limited.fst)
    (Limited.snd.comp Limited.fst) hs).pair
      (cuts_aux_union_run ((Limited.fst.comp Limited.fst).comp Limited.snd)
        (Limited.snd.comp Limited.snd) hs)).pair (Limited.fst.comp Limited.snd)

private def cuts_aux_rate (N : ℕ) :=
  Seed.unitCost N + budget cuts_aux_move (2*N+1) + 1 +
    budget cuts_aux_query (2*N+1) + cuts_aux_fee N + 1

private def cuts_aux_context (D : Description n) (B : ℕ) (hd : D.input.words ≤ N) :
    cuts_aux_env :=
  ⟨D.input,N,B,cuts_aux_rate N,hd,by rw [cuts_aux_desc_width]; omega,
    by unfold cuts_aux_rate; omega,by unfold cuts_aux_rate; omega⟩

private theorem cuts_aux_replace (h : ℕ) (hd : D.input.words ≤ N) (hn : n ≤ N)
    (req : ∀ E, Strengthens D E → cuts_aux_request reduce cut A w D E N B) :
    cuts_aux_sim (cuts_aux_context D B hd) (WithRequests (oracleCall D.family (objective A w) h) .ask)
      (WithRequests (minimumCut reduce cut A w D) (cuts_aux_query.comp .ask)) := by
  rintro q R S ⟨⟨_,_,P,Q,b,rfl,⟨hp,hq,_⟩,_⟩,all⟩ done
  let x := Value.pair (.mask P) (.mask Q)
  let E := cuts_aux_pin D P Q
  obtain ⟨ex,legal⟩ := req E ⟨Finset.subset_union_left,Finset.subset_union_left,rfl⟩
  let m := max (2*N+1) (D.input.pair x).words
  obtain ⟨t,ht,tt,tb,_⟩ := cuts_aux_query_run D P Q hn m (by unfold m; omega) (le_max_right ..)
  rw [WithRequests,RunSpec.comp]
  apply Seed.quiet ht
  refine ⟨ex,?_⟩
  intro u y hu
  obtain ⟨_,ut,ub,yb,a,rfl,ha⟩ := legal u y hu
  rw [show E.family = pin D.family P Q from cuts_aux_family P Q] at ha
  let z := Value.minimumReply a
  let v := Cost.answer x z
  have hv : cuts_aux_size x v := cuts_aux_step x z
  apply done v z (all _ _ ⟨P,Q,a,rfl,⟨hp,hq,ha⟩,rfl,rfl⟩) hv
  constructor
  · change v.time ≤ N → (t.join u).time ≤ v.time * (2*cuts_aux_rate N+2)
    intro hle
    have hm : m = 2*N+1 := max_eq_left (by
      have := hv.1.trans hle
      rw [Value.words]; omega)
    rw [hm] at tt
    have pos : 0 < v.time := by simp [v,Cost.answer,Cost.step]
    apply le_trans _ (Nat.le_mul_of_pos_left _ pos)
    simp only [Cost.join,cuts_aux_rate]; omega
  · have hb : t.bits ≤ 0 := by
      simpa [Value.width,cuts_aux_desc_width] using tb
    exact (max_le (hb.trans (Nat.zero_le B)) ub).trans (le_max_left ..)
  · exact yb

private theorem cuts_aux_ring (D : Description n) : RingFamily D.family := by
  let d : Presentation (Fin n) := ⟨false,D.required,D.excluded,D.arcs⟩
  have fam : d.family = D.family := by
    ext X
    simp [d,Presentation.Closed,Description.family]
  rw [← fam]
  exact ⟨fun _ hx _ hy ↦ d.ring.union hx hy,fun _ hx _ hy ↦ d.ring.inter hx hy⟩

private theorem cuts_aux_submodular (A : List (Arc n)) (w : Fin n → ℚ)
    (L : Finset (Finset (Fin n))) : SubmodularOn L (objective A w) := by
  let W : Cut.Weighted n := ⟨A.map (fun a ↦ ((a.u,a.v),a.capacity)),w,by
    intro a ha
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp ha
    exact v.nonneg⟩
  have cost : W.cost = objective A w := by
    funext X
    simp [W,Cut.Weighted.cost,Cut.leaving,Cut.price,objective,leaving,Function.comp_def]
  rw [← cost]
  exact W.onFamily L

end

section

open Cuts
variable {n : ℕ} {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
  {L : Finset (Finset (Fin n))} {f : Finset (Fin n) → ℚ}
  {g : Fin n → G} {r : G} {proper : Bool} {D : Description n}

private def cuts_aux_depth (G : Type) [Fintype G] := 12 * (Fintype.card G - 1) + 1

private def cuts_aux_ok (g : Fin n → G) (r : G) (proper : Bool) (X : Finset (Fin n)) :=
  decide ((∑ i ∈ X, g i) = r ∧ (proper = true → 0 < X.card ∧ X.card < n))

omit [Fintype G] in
private theorem cuts_aux_eligible (X : Finset (Fin n)) :
    X ∈ sides D g r proper ↔ X ∈ D.family ∧ cuts_aux_ok g r proper X = true := by
  have he : X ≠ Finset.univ ↔ X.card < n := by
    have h : X.card ≤ n := by simpa using X.card_le_univ
    constructor
    · intro hx
      exact lt_of_le_of_ne h fun e ↦ hx (Finset.eq_univ_of_card X (by simpa using e))
    · rintro h rfl
      simp at h
  simp only [sides,Finset.mem_filter,mem_fiber,cuts_aux_ok,decide_eq_true_eq,he,Finset.card_pos]
  tauto

/-- Run isolation in the family with the ordered pair already forced.
One extra pin on each side batches all such pairs in a single enumeration. -/
private theorem cuts_aux_isolate (hl : RingFamily L) (hf : SubmodularOn L f)
    (P Q X : Finset (Fin n)) (cp : P.card ≤ 1) (cq : Q.card ≤ 1)
    (hx : X ∈ fiber (pin L P Q) g r) :
    ∃ S ∈ fiber (pin L P Q) g r, f S ≤ f X ∧ Listed (cuts_aux_depth G) L f S := by
  let F := fun X ↦ (f X : ℝ)
  let M := pin L P Q
  have ring := pin_ring hl.closed P Q
  have hr : RingFamily M :=
    ⟨fun _ hx _ hy ↦ ring.union hx hy,fun _ hx _ hy ↦ ring.inter hx hy⟩
  have sm : SubmodularOn M F := by
    intro Y Z hy hz
    unfold F
    exact_mod_cast (hf.restrict P Q) hy hz
  obtain ⟨S,hs,he,hm⟩ := exists_minimal (f := F) (show (fiber M g r).Nonempty from ⟨X,hx⟩)
  have opt : Minimal (Minimizes (fiber M g r) F) S := by
    have h := mem_fiber.mpr (show S ∈ M ∧ _ from ⟨hs,he⟩)
    refine ⟨⟨h,fun Y hy ↦ ?_⟩,fun Y hy sub ↦ ?_⟩
    · exact (hm _ (mem_fiber.mp hy).1 (mem_fiber.mp hy).2).1
    · exact (hm _ (mem_fiber.mp hy.1).1 (mem_fiber.mp hy.1).2).2 (hy.2 h) sub
  obtain ⟨U,V,_,_,cu,cv,least⟩ := isolationByMembership G _ M hr F sm g r S opt
    (12 * (Fintype.card G - 1)) (fun W _ _ ↦ positiveTransversal W G)
  have eq : pin M U V = pin L (U ∪ P) (V ∪ Q) := by
    ext Y
    simp only [M,mem_pin,Finset.union_subset_iff,Finset.disjoint_union_right]
    tauto
  rw [eq] at least
  have iff (Z : Finset (Fin n)) : Minimizes (pin L (U ∪ P) (V ∪ Q)) F Z ↔
      Minimizes (pin L (U ∪ P) (V ∪ Q)) f Z := by
    simp [Minimizes,IsMinOn,IsMinFilter,Filter.eventually_principal,F]
  have hS := (iff S).mp least.1
  obtain ⟨_,hp,hq⟩ := mem_pin.mp hS.1
  refine ⟨S,mem_fiber.mpr ⟨hs,he⟩,?_,U ∪ P,V ∪ Q,hq.mono_left hp,
    (Finset.card_union_le ..).trans (Nat.add_le_add cu cp),
    (Finset.card_union_le ..).trans (Nat.add_le_add cv cq),
    hS,fun Y hy ↦ least.2 ((iff Y).mpr hy)⟩
  exact_mod_cast (show (f S : ℝ) ≤ f X from opt.1.2 hx)

private theorem cuts_aux_cover (hf : SubmodularOn D.family f) (X : Finset (Fin n))
    (hx : X ∈ sides D g r proper) :
    ∃ S ∈ sides D g r proper, f S ≤ f X ∧ Listed (cuts_aux_depth G) D.family f S := by
  obtain ⟨hx,hp⟩ := Finset.mem_filter.mp hx
  obtain ⟨hd,he⟩ := mem_fiber.mp hx
  cases proper with
  | false =>
    obtain ⟨S,hs,k⟩ := cuts_aux_isolate (g := g) (r := r) (cuts_aux_ring D) hf ∅ ∅ X
      (by simp) (by simp) (by simp [hd,he])
    exact ⟨S,by simpa [sides] using hs,k⟩
  | true =>
    obtain ⟨⟨u,hu⟩,ht⟩ := hp rfl
    obtain ⟨v,hv⟩ : ∃ v, v ∉ X := by
      by_contra! h
      exact ht (Finset.eq_univ_of_forall h)
    obtain ⟨S,hs,k⟩ := cuts_aux_isolate (g := g) (r := r) (cuts_aux_ring D) hf {u} {v} X
      (by simp) (by simp) (by simp [hd,hu,hv,he])
    obtain ⟨hs,he'⟩ := mem_fiber.mp hs
    obtain ⟨hs,hu',hv'⟩ := mem_pin.mp hs
    refine ⟨S,Finset.mem_filter.mpr ⟨mem_fiber.mpr ⟨hs,he'⟩,fun _ ↦
      ⟨⟨u,hu' (by simp)⟩,fun h ↦ ?_⟩⟩,k⟩
    exact (Finset.disjoint_left.mp hv') (show v ∈ S by simp [h]) (by simp)

private theorem cuts_aux_optimal {xs : List (Finset (Fin n) × ℚ)}
    (g : Fin n → G) (r : G) (proper : Bool) (hf : SubmodularOn D.family f)
    (enum : Enumerates (cuts_aux_depth G) D.family f xs) :
    Selection (sides D g r proper) f
      ((best (cuts_aux_ok g r proper) xs.reverse).map Prod.fst) := by
  obtain ⟨pairs,_,mem,rel⟩ := enum
  have sound (a) (ha : a ∈ xs.reverse) : a.1 ∈ D.family ∧ a.2 = f a.1 := by
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp (List.mem_reverse.mp ha)
    have h := rel.get (i := i.val) (by rw [rel.length_eq]; exact i.isLt) i.isLt
    exact ⟨(mem_pin.mp h.1.1.1).1,h.2⟩
  let ok := cuts_aux_ok g r proper
  have cover (X) (hx : X ∈ sides D g r proper) :
      ∃ a ∈ xs.reverse, ok a.1 ∧ a.2 ≤ f X := by
    obtain ⟨S,hs,hf',P,Q,d,c,e,l⟩ := cuts_aux_cover hf X hx
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp ((mem P Q).mpr ⟨d,c,e,⟨S,l.1.1⟩⟩)
    let j : Fin xs.length := ⟨i.val,by rw [← rel.length_eq]; exact i.isLt⟩
    have hj := rel.get (i := i.val) i.isLt j.isLt
    rw [hi] at hj
    have eq : (xs.get j).1 = S := le_antisymm (hj.1.2 l.1) (l.2 hj.1.1)
    refine ⟨xs.get j,List.mem_reverse.mpr (List.get_mem ..),?_,?_⟩
    · rw [eq]; exact (cuts_aux_eligible S).mp hs |>.2
    · exact hj.2.le.trans (eq ▸ hf' : f (xs.get j).1 ≤ f X)
  have result := best_correct ok xs.reverse
  change Selection _ _ ((best ok xs.reverse).map Prod.fst)
  cases e : best ok xs.reverse with
  | none =>
    rw [e] at result
    apply Finset.eq_empty_of_forall_notMem
    intro X hx
    obtain ⟨a,ha,h,_⟩ := cover X hx
    exact Bool.false_ne_true ((result a ha).symm.trans h)
  | some a =>
    rw [e] at result
    obtain ⟨ha,hok,hm⟩ := result
    obtain ⟨hd,he⟩ := sound _ ha
    refine ⟨(cuts_aux_eligible _).mpr ⟨hd,hok⟩,fun X hx ↦ ?_⟩
    obtain ⟨b,hb,h,k⟩ := cover X hx
    exact he.ge.trans ((hm b hb h).trans k)

end

section

open Cuts
variable {n N m : ℕ} {G : Type} [AddCommGroup G] [Fintype G]
  {p q r : Code} {x : Value}

/-- Build a fixed index using the positive length of the addition table. -/
private def cuts_aux_literal (p : Code) : ℕ → Code
  | 0 => Requests.zero p
  | k+1 => op .add (cuts_aux_literal p k) (one p)

private theorem cuts_aux_literal_run (h : Limited N p x (.idx m)) (hm : 0 < m)
    (hs : m+1 ≤ N) (k : ℕ) : Limited N (cuts_aux_literal p k) x (.idx k) := by
  induction k with
  | zero => exact h.zero
  | succ k ih => exact ih.op₂ (h.one hm hs) rfl

private def cuts_aux_label (zeroIndex : ℕ) (table labels mask : Code) : Code :=
  let acc := right.comp right
  let i := right.comp left
  let row := op .get (left.comp table) acc
  let add := op .get row (op .get (left.comp labels) i)
  .loop (len mask) (cuts_aux_literal (len table) zeroIndex)
    (.branch (op .get (left.comp mask) i) add acc)

private theorem cuts_aux_label_run (e : Fin (Fintype.card G) ≃ G) {g : Fin n → G}
    {X : Finset (Fin n)} (hp : Limited N p x (.fixedTable e))
    (hq : Limited N q x (.labels e g)) (hr : Limited N r x (.mask X))
    (hn : n ≤ N) (hs : Fintype.card G+1 ≤ N) :
    Limited N (cuts_aux_label (e.symm 0).val p q r) x (.groupIndex e (∑ i ∈ X, g i)) := by
  let f (i : Fin n) := if i ∈ X then g i else 0
  let state (k) := Value.groupIndex e (upto f k)
  have final : state n = Value.groupIndex e (∑ i ∈ X, g i) := by
    simp [state,upto_full,f]
  rw [← final]
  apply Limited.loop (v := state) hr.len hn
  · rw [show state 0 = .groupIndex e 0 by simp [state,upto_zero]]
    exact cuts_aux_literal_run hp.len Fintype.card_pos hs _
  · intro i _
    exact (Nat.succ_le_succ (e.symm (upto f i)).isLt.le).trans hs
  intro i hi
  let j : Fin n := ⟨i,hi⟩
  let src := x.pair (.pair (.idx i) (state i))
  have index : Limited N (right.comp left) src (.idx j.val) := Limited.snd.comp Limited.fst
  have acc : Limited N (right.comp right) src (state i) := Limited.snd.comp Limited.snd
  have test := (Limited.fst.comp hr).get index hi
  change Limited N _ src (.bit (decide (j ∈ X))) at test
  have eq := upto_step f j
  change upto f (i+1) = upto f i + f j at eq
  unfold state
  rw [eq]
  by_cases h : j ∈ X
  · have row := (Limited.fst.comp hp).get acc (e.symm (upto f i)).isLt
    have sum := row.get ((Limited.fst.comp hq).get index hi) (e.symm (g j)).isLt
    rw [decide_eq_true h] at test
    apply test.yes
    simpa [f,h] using sum
  · rw [decide_eq_false h] at test
    rw [show f j = 0 by simp [f,h],add_zero]
    exact test.no acc

private def cuts_aux_check (zeroIndex : ℕ) : Code :=
  let data := left.comp left
  let group := data.comp left
  let target := data.comp right
  let proper := left.comp (right.comp right)
  let mask := right.comp left
  let label := cuts_aux_label zeroIndex (group.comp left) (group.comp right) mask
  let size := count mask
  let test := op .and (op .lt (Requests.zero size) size) (op .lt size (len mask))
  op .and (op .eq label target) (op .or (proper.comp (.prim .not)) test)

private theorem cuts_aux_check_run [DecidableEq G] (e : Fin (Fintype.card G) ≃ G)
    (g : Fin n → G) (r : G) (D : Description n) (proper : Bool)
    (a : Finset (Fin n) × ℚ) (hn : 0 < n) (hs : n+1 ≤ N) (hm : Fintype.card G+1 ≤ N) :
    Limited N (cuts_aux_check (e.symm 0).val)
      (.pair (searchInput e g r D proper) (encode a)) (.bit (cuts_aux_ok g r proper a.1)) := by
  let src := Value.pair (searchInput e g r D proper) (encode a)
  have mask : Limited N (right.comp left) src (.mask a.1) := Limited.snd.comp Limited.fst
  have p : Limited N (left.comp (right.comp right)) src (.bit proper) :=
    Limited.fst.comp (Limited.snd.comp Limited.snd)
  have target : Limited N ((left.comp left).comp right) src (.groupIndex e r) :=
    (Limited.fst.comp Limited.fst).comp Limited.snd
  have label := cuts_aux_label_run e (g := g)
    (((Limited.fst.comp Limited.fst).comp Limited.fst).comp Limited.fst)
    (((Limited.fst.comp Limited.fst).comp Limited.fst).comp Limited.snd) mask (by omega) hm
  have size := Limited.countRun hs mask hn
  have labelEq := label.op₂ target (o := .eq)
    (w := .bit (decide ((∑ i ∈ a.1, g i) = r))) (by
      simp [Value.groupIndex,Prim.eval,← Fin.ext_iff])
  have nonempty := size.zero.op₂ size (o := .lt) (w := .bit (decide (0 < a.1.card))) rfl
  have small := size.op₂ mask.len (o := .lt) (w := .bit (decide (a.1.card < n))) rfl
  have both := nonempty.op₂ small (o := .and)
    (w := .bit (decide (0 < a.1.card ∧ a.1.card < n))) (by simp [Prim.eval])
  have allow := (p.comp (Limited.simple (a := .not) rfl rfl)).op₂ both (o := .or)
    (w := .bit (decide (proper = true → 0 < a.1.card ∧ a.1.card < n)))
    (by cases proper <;> simp [Prim.eval])
  exact labelEq.op₂ allow (by simp [Prim.eval,cuts_aux_ok])

end

section

open Cuts
variable {n N : ℕ} {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

private def cuts_aux_cheaper : Code :=
  let entry := left.comp right
  let new := single (one (len (entry.comp left))) entry
  .branch (isEmpty right) new
    (.branch (op .leQ (entry.comp right) (value right)) new right)

private theorem cuts_aux_cheaper_run (x : Value) (a : Finset (Fin n) × ℚ) (b : Reply (Fin n) ℚ)
    (hn : 0 < n) (hs : n+1 ≤ N) :
    Limited N cuts_aux_cheaper (.pair (.pair x (encode a)) (.minimumReply b))
      (.minimumReply (cheaper a b)) := by
  let src := (x.pair (encode a)).pair (.minimumReply b)
  have entry : Limited N (left.comp right) src (encode a) := Limited.fst.comp Limited.snd
  have old : Limited N right src (.minimumReply b) := Limited.snd
  have new := Limited.single (e := encode) (a := a) ((entry.comp Limited.fst).len.one hn hs)
    entry (by omega)
  cases b with
  | none => exact (old.len.op₂ old.len.zero rfl).yes new
  | some b =>
    apply (old.len.op₂ old.len.zero rfl).no
    have test := (entry.comp Limited.snd).op₂ (Limited.valueRun (X := b.1) (z := b.2) old)
      (o := .leQ) (w := .bit (decide (a.2 ≤ b.2))) rfl
    rw [cheaper]
    split
    next h =>
      rw [decide_eq_true h] at test
      exact test.yes new
    next h =>
      rw [decide_eq_false h] at test
      exact test.no old

private def cuts_aux_scan (zeroIndex : ℕ) : Code :=
  let entry := op .get (left.comp right) (right.comp left)
  let arg := ((left.comp left).pair entry).pair (right.comp right)
  let step := Code.branch (left.comp (cuts_aux_check zeroIndex)) cuts_aux_cheaper right
  .loop (len right) (nil (len right)) (arg.comp step)

private theorem cuts_aux_scan_run (e : Fin (Fintype.card G) ≃ G)
    (g : Fin n → G) (r : G) (D : Description n) (proper : Bool)
    (xs : List (Finset (Fin n) × ℚ)) (hn : 0 < n) (hs : 2*n+5 ≤ N)
    (hm : Fintype.card G+1 ≤ N) (hl : xs.length ≤ N) :
    Limited N (cuts_aux_scan (e.symm 0).val)
      (.pair (searchInput e g r D proper) (.ofList encode xs))
      (.minimumReply (best (cuts_aux_ok g r proper) xs.reverse)) := by
  let ok := cuts_aux_ok g r proper
  let acc (i) := best ok (xs.take i).reverse
  let state (i) := Value.minimumReply (acc i)
  have eq : state xs.length = .minimumReply (best ok xs.reverse) := by simp [state,acc]
  rw [← eq]
  apply Limited.loop (v := state) Limited.snd.len hl
  · exact Limited.snd.len.nil encode
  · exact fun i _ ↦ (Offers.reply_size (acc i)).trans hs
  intro i hi
  let a := xs.get ⟨i,hi⟩
  have step : acc (i+1) = if ok a.1 then cheaper a (acc i) else acc i := by
    unfold acc
    rw [List.take_succ_eq_append_getElem hi,List.reverse_append,List.reverse_singleton,
      List.singleton_append,best]
    rfl
  change Limited _ _ _ (.minimumReply (acc (i+1)))
  rw [step]
  apply (((Limited.fst.comp Limited.fst).pair
    ((Limited.fst.comp Limited.snd).get (Limited.snd.comp Limited.fst) hi)).pair
      (Limited.snd.comp Limited.snd)).comp
  have test := cuts_aux_check_run e g r D proper a hn (by omega) hm
  split
  next h =>
    rw [show cuts_aux_ok g r proper a.1 = true from h] at test
    exact (Limited.fst.comp test).yes (cuts_aux_cheaper_run _ _ _ hn (by omega))
  next h =>
    rw [show cuts_aux_ok g r proper a.1 = false from Bool.eq_false_iff.mpr h] at test
    exact (Limited.fst.comp test).no Limited.snd

private def cuts_aux_select : Code :=
  let n := len left
  let bad := op .lt n n
  let mask := (op .get right (Requests.zero n)).comp left
  .branch (isEmpty right) (bad.pair left) ((truth n).pair mask)

private theorem cuts_aux_select_run (X : Reply (Fin n) ℚ) :
    Limited N cuts_aux_select (.pair (.mask (∅ : Finset (Fin n))) (.minimumReply X))
      (.selection (X.map Prod.fst)) := by
  cases X with
  | none =>
    exact (Limited.snd.len.op₂ Limited.snd.len.zero rfl).yes
      ((Limited.fst.len.op₂ Limited.fst.len (by simp [Prim.eval])).pair Limited.fst)
  | some a =>
    exact (Limited.snd.len.op₂ Limited.snd.len.zero rfl).no
      (Limited.fst.len.truth.pair ((Limited.snd.get Limited.fst.len.zero
        (show 0 < (some a).toList.length by simp)).comp Limited.fst))

private def cuts_aux_sizeCode : Code := len ((left.comp left).comp right)

private def cuts_aux_finish (zeroIndex : ℕ) : Code :=
  .comp ((left.comp (empty cuts_aux_sizeCode)).pair (cuts_aux_scan zeroIndex)) cuts_aux_select

private theorem cuts_aux_finish_run (e : Fin (Fintype.card G) ≃ G)
    (g : Fin n → G) (r : G) (D : Description n) (proper : Bool)
    (xs : List (Finset (Fin n) × ℚ)) (hn : 0 < n) (hs : 2*n+5 ≤ N)
    (hm : Fintype.card G+1 ≤ N) (hl : xs.length ≤ N) :
    Limited N (cuts_aux_finish (e.symm 0).val)
      (.pair (searchInput e g r D proper) (.ofList encode xs))
      (.selection ((best (cuts_aux_ok g r proper) xs.reverse).map Prod.fst)) :=
  ((Limited.fst.comp (Limited.maskEmpty (by omega)
    ((Limited.fst.comp Limited.fst).comp Limited.snd).len)).pair
      (cuts_aux_scan_run e g r D proper xs hn hs hm hl)).comp (cuts_aux_select_run _)

end

section

open Cuts

private def cuts_aux_searchCost (N : ℕ) := N * (2*cuts_aux_rate N+2)
private def cuts_aux_searchBits (N B b : ℕ) := B + (N+B+2)^b

private def cuts_aux_enum (p : Code) (c b : ℕ) :=
  ∀ (n h : ℕ) (A : List (Arc n)) (w : Fin n → ℚ) (D : Description n)
    (reduce cut : Code) (N B : ℕ),
    D.input.words ≤ N → n+h ≤ N → (n+2)^(c*(h+1)) ≤ N →
    (∀ E, Strengthens D E → cuts_aux_request reduce cut A w D E N B) →
    ∀ R : Cost → Value → Prop,
      (∀ xs, Enumerates h D.family (objective A w) xs → xs.length ≤ (n+1)^(2*h) →
        ∀ t : Cost, t.time ≤ cuts_aux_searchCost N → t.bits ≤ cuts_aux_searchBits N B b →
          R t (.ofList encode xs)) →
      WithRequests (minimumCut reduce cut A w D) p (.pair D.input (Requests.input n h)) R

private theorem cuts_aux_enumeration : ∃ (p : Code) (c b : ℕ), cuts_aux_enum p c b := by
  obtain ⟨p,c,b,run⟩ := enumerationOfLeastMinimizers
  refine ⟨cuts_aux_lift (cuts_aux_query.comp .ask) p,c,b,?_⟩
  intro n h A w D reduce cut N B hd hn ht req R done
  apply cuts_aux_simulate (cuts_aux_replace h hd (by omega) req) p _ _ _
    (run n h D.family (cuts_aux_ring D) (objective A w) (cuts_aux_submodular A w _))
  rintro a _ ⟨_,atime,ab,xs,he,hl,rfl⟩ _ u hu
  refine done xs he hl u ((hu.time (atime.trans ht)).trans
    (Nat.mul_le_mul_right _ (atime.trans ht))) ?_
  have seen : a.seen ≤ B := hu.seen
  have hbits : a.bits ≤ (N+B+2)^b := ab.trans (Nat.pow_le_pow_left (by omega) _)
  exact hu.bits.trans (max_le (Nat.le_add_right ..) (hbits.trans (Nat.le_add_left ..)))

private def cuts_aux_init (h : ℕ) : Code :=
  let table := (left.comp left).comp left
  .pair (right.comp left) (cuts_aux_sizeCode.pair (cuts_aux_literal (len table) h))

private def cuts_aux_main (p : Code) (h z : ℕ) : Code :=
  .comp (.pair (left.pair right) ((cuts_aux_init h).comp p)) (cuts_aux_finish z)

private def cuts_aux_mainTime (h z N : ℕ) :=
  budget (left.pair right) N + (budget (cuts_aux_init h) N + cuts_aux_searchCost N + 1) + 1 +
    (1+N+N+(2*N+1))^2 + budget (cuts_aux_finish z) (2*N+1) + 1

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
  {n N B c b : ℕ} {A : List (Arc n)} {w : Fin n → ℚ} {D : Description n}
  {reduce cut p : Code}

omit [DecidableEq G] in
private theorem cuts_aux_inputWidth (e : Fin (Fintype.card G) ≃ G)
    (g : Fin n → G) (r : G) (D : Description n) (proper : Bool) :
    (searchInput e g r D proper).width = 0 := by
  simp [searchInput,Value.width,Value.fixedTable,Value.labels,Value.groupIndex,cuts_aux_desc_width]

/-- Each listed value is the minimum on a pinned family. Its width is bounded
by that of any ordinary reply for the same pins, independently of the tie. -/
private theorem cuts_aux_valid_width {xs : List (Finset (Fin n) × ℚ)}
    (req : ∀ E, Strengthens D E → cuts_aux_request reduce cut A w D E N B)
    {h : ℕ} (he : Enumerates h D.family (objective A w) xs) :
    (Value.ofList encode xs).width ≤ B := by
  obtain ⟨pairs,_,_,rel⟩ := he
  apply Value.list_width (enc := @encode n)
  intro a ha
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp ha
  let j : Fin pairs.length := ⟨i.val,by rw [rel.length_eq]; exact i.isLt⟩
  obtain ⟨hl,hz⟩ := rel.get j.isLt i.isLt
  let pq := pairs.get j
  let E := cuts_aux_pin D pq.1 pq.2
  obtain ⟨⟨t,y,ht⟩,all⟩ := req E ⟨Finset.subset_union_left,Finset.subset_union_left,rfl⟩
  obtain ⟨_,_,_,hb,u,rfl,hu⟩ := all t y ht
  rw [show E.family = pin D.family pq.1 pq.2 from cuts_aux_family ..] at hu
  cases u with
  | none =>
    have hm := hl.1.1
    rw [show pin D.family pq.1 pq.2 = ∅ from hu] at hm
    exact (Finset.notMem_empty _ hm).elim
  | some a =>
    have eq : (xs.get i).2 = a.2 := hz.trans
      ((le_antisymm (hl.1.2 hu.1.1) (hu.1.2 hl.1.1)).trans hu.2.symm)
    have hmem : (encode a).width ≤ B :=
      (Value.list_mem (enc := encode) (List.mem_singleton_self a)).2.trans hb
    simpa only [encode,Value.width,Value.mask_width,eq] using hmem

private theorem cuts_aux_main_run (enum : cuts_aux_enum p c b)
    (e : Fin (Fintype.card G) ≃ G) (g : Fin n → G) (r : G) (proper : Bool)
    (hn : 0 < n) (hs : 2*n+5 ≤ N) (hm : Fintype.card G+1 ≤ N)
    (hd : D.input.words ≤ N) (hx : (searchInput e g r D proper).words ≤ N)
    (hh : n + cuts_aux_depth G ≤ N) (hl : Limited.space n (cuts_aux_depth G) ≤ N)
    (ht : (n+2)^(c*(cuts_aux_depth G+1)) ≤ N)
    (req : ∀ E, Strengthens D E → cuts_aux_request reduce cut A w D E N B)
    (R : Cost → Value → Prop) (done : ∀ X, Selection (sides D g r proper) (objective A w) X →
      ∀ t : Cost, t.time ≤ cuts_aux_mainTime (cuts_aux_depth G) (e.symm 0).val N →
        t.bits ≤ cuts_aux_searchBits N B b → R t (.selection X)) :
    WithRequests (minimumCut reduce cut A w D) (cuts_aux_main p (cuts_aux_depth G) (e.symm 0).val)
      (searchInput e g r D proper) R := by
  let data := searchInput e g r D proper
  let h := cuts_aux_depth G
  have zero : data.width = 0 := cuts_aux_inputWidth ..
  have init : Limited N (cuts_aux_init h) data (.pair D.input (Requests.input n h)) :=
    (Limited.snd.comp Limited.fst).pair
      (((Limited.fst.comp Limited.fst).comp Limited.snd).len.pair (cuts_aux_literal_run
        ((Limited.fst.comp Limited.fst).comp Limited.fst).len Fintype.card_pos hm h))
  have keep : Limited N (left.pair right) data data := Limited.fst.pair Limited.snd
  obtain ⟨u,hu,ut,ub,_⟩ := keep N le_rfl hx
  obtain ⟨v,hv,vt,vb,_⟩ := init N le_rfl hx
  rw [cuts_aux_main,WithRequests,RunSpec.comp,WithRequests,RunSpec.pair]
  apply Seed.quiet hu
  rw [WithRequests,RunSpec.comp]
  apply Seed.quiet hv
  apply enum n h A w D reduce cut N B hd hh ht req
  intro xs he len t tt tb
  let ys := Value.ofList encode xs
  have yw : ys.words ≤ N := (Limited.fits (n := n) (h := h) (e := encode) len
    (fun _ _ ↦ by simp [encode,Value.words]; omega)).trans hl
  have yb : ys.width ≤ B := cuts_aux_valid_width req he
  have sz : (data.pair ys).words ≤ 2*N+1 := by
    rw [Value.words]; change data.words ≤ N at hx; omega
  have bound : (data.pair ys).width ≤ B := max_le (zero.le.trans (Nat.zero_le _)) yb
  obtain ⟨l,hl',lt,lb,_⟩ := cuts_aux_finish_run e g r D proper xs hn hs hm
    (by unfold Limited.space Limited.lengthBound at hl; unfold h at len; omega)
    (2*N+1) (by omega) sz
  apply Seed.quiet hl'
  apply done _ (cuts_aux_optimal g r proper (cuts_aux_submodular A w _) he)
  · have pc : (Cost.formPair data ys).time ≤ (1+N+N+(2*N+1))^2 :=
      Nat.pow_le_pow_left (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left hx _) yw) sz) _
    exact Nat.succ_le_succ (Nat.add_le_add (Nat.add_le_add (Nat.succ_le_succ
      (Nat.add_le_add ut (Nat.succ_le_succ (Nat.add_le_add vt tt)))) pc) lt)
  · have le : B ≤ cuts_aux_searchBits N B b := Nat.le_add_right ..
    have db := zero.le.trans (Nat.zero_le B)
    exact max_le (max_le (max_le (ub.trans (db.trans le))
      (max_le (vb.trans (db.trans le)) tb)) (bound.trans le)) (lb.trans (bound.trans le))

end

section

open Cuts
variable {n N B : ℕ} {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
  {A : List (Arc n)} {w : Fin n → ℚ} {D : Description n} {reduce cut : Code}

private def cuts_aux_isZero := op .eq cuts_aux_sizeCode (Requests.zero cuts_aux_sizeCode)

private def cuts_aux_emptyCase (z : ℕ) : Code :=
  let table := (left.comp left).comp left
  let eq := op .eq (left.comp right) (cuts_aux_literal (len table) z)
  .pair (op .and eq ((right.comp right).comp (.prim .not))) (empty cuts_aux_sizeCode)

private def cuts_aux_none : Code :=
  .pair (op .lt cuts_aux_sizeCode cuts_aux_sizeCode) (empty cuts_aux_sizeCode)

/-- Test ordinary feasibility first. This also guarantees a charged request
whenever more than one side may compete. -/
private def cuts_aux_infeasible : Code :=
  op .eq (len ((right.comp left).comp .ask)) (Requests.zero cuts_aux_sizeCode)

private def cuts_aux_search (p : Code) (h z : ℕ) : Code :=
  .branch cuts_aux_isZero (cuts_aux_emptyCase z)
    (.branch cuts_aux_infeasible cuts_aux_none (cuts_aux_main p h z))

private def cuts_aux_guardTime (N : ℕ) :=
  budget (right.comp left) N + cuts_aux_fee N + 1 + (N+3)^2 + 1 +
    budget (Requests.zero cuts_aux_sizeCode) N + 1 + (1+2+1+4)^2 + (4+1+1)^2 + 1

private def cuts_aux_searchTime (h z N : ℕ) :=
  budget cuts_aux_isZero N + (budget (cuts_aux_emptyCase z) N +
    (cuts_aux_guardTime N + (budget cuts_aux_none N + cuts_aux_mainTime h z N) + 1)) + 1

omit [DecidableEq G] in
private theorem cuts_aux_size_run (e : Fin (Fintype.card G) ≃ G) (g : Fin n → G)
    (r : G) (D : Description n) (proper : Bool) :
    Limited N cuts_aux_sizeCode (searchInput e g r D proper) (.idx n) :=
  ((Limited.fst.comp Limited.fst).comp Limited.snd).len

private theorem cuts_aux_empty_run (e : Fin (Fintype.card G) ≃ G) (g : Fin 0 → G)
    (r : G) (D : Description 0) (proper : Bool) (hm : Fintype.card G+1 ≤ N)
    (f : Finset (Fin 0) → ℚ) :
    ∃ X, Limited N (cuts_aux_emptyCase (e.symm 0).val) (searchInput e g r D proper)
        (.selection X) ∧ Selection (sides D g r proper) f X ∧
        (sides D g r proper).card ≤ 1 := by
  let data := searchInput e g r D proper
  have tab : Limited N ((left.comp left).comp left) data (.fixedTable e) :=
    (Limited.fst.comp Limited.fst).comp Limited.fst
  have target : Limited N (left.comp right) data (.groupIndex e r) := Limited.fst.comp Limited.snd
  have flag : Limited N (right.comp right) data (.bit proper) := Limited.snd.comp Limited.snd
  have eq := target.op₂ (cuts_aux_literal_run tab.len Fintype.card_pos hm (e.symm 0).val)
    (o := .eq) (w := .bit (decide (r = 0))) (by simp [Prim.eval,Value.groupIndex,← Fin.ext_iff])
  have test := eq.op₂ (flag.comp (Limited.simple (a := .not) rfl rfl)) (o := .and)
    (w := .bit (decide (r = 0 ∧ proper = false))) (by cases proper <;> simp [Prim.eval])
  have mask := Limited.maskEmpty (by omega) (cuts_aux_size_run (N := N) e g r D proper)
  have mem : ∅ ∈ sides D g r proper ↔ r = 0 ∧ proper = false := by
    simp [sides,Description.family,show D.required = ∅ from Subsingleton.elim ..,eq_comm]
    exact fun _ _ ↦ Subsingleton.elim ..
  have small : (sides D g r proper).card ≤ 1 :=
    Finset.card_le_one.mpr fun _ _ _ _ ↦ Subsingleton.elim ..
  by_cases h : r = 0 ∧ proper = false
  · rw [decide_eq_true h] at test
    refine ⟨some ∅,test.pair mask,⟨mem.mpr h,fun Y _ ↦ ?_⟩,small⟩
    change f ∅ ≤ f Y
    rw [Subsingleton.elim Y ∅]
  · rw [decide_eq_false h] at test
    exact ⟨none,test.pair mask,Finset.eq_empty_of_forall_notMem fun Y hy ↦
      h (mem.mp ((Subsingleton.elim Y ∅) ▸ hy)),small⟩

omit [DecidableEq G] in
private theorem cuts_aux_guard (e : Fin (Fintype.card G) ≃ G) (g : Fin n → G) (r : G)
    (proper : Bool) (hs : 2*n+5 ≤ N) (hx : (searchInput e g r D proper).words ≤ N)
    (req : cuts_aux_request reduce cut A w D D N B)
    (R : Cost → Value → Prop) (done : ∀ b : Bool, (b = true → D.family = ∅) →
      ∀ t : Cost, 0 < t.calls → t.time ≤ cuts_aux_guardTime N → t.bits ≤ B → R t (.bit b)) :
    WithRequests (minimumCut reduce cut A w D) cuts_aux_infeasible
      (searchInput e g r D proper) R := by
  let data := searchInput e g r D proper
  have read : Limited N (right.comp left) data D.input := Limited.snd.comp Limited.fst
  obtain ⟨v,hv,vt,vb,_⟩ := read N le_rfl hx
  obtain ⟨u,hu,ut,ub,_⟩ := (cuts_aux_size_run (N := N) e g r D proper).zero N le_rfl hx
  have dw : data.width = 0 := cuts_aux_inputWidth ..
  rw [cuts_aux_infeasible,op,WithRequests,RunSpec.comp,WithRequests.eq_3,RunSpec.pair,
    len,WithRequests.eq_4,RunSpec.comp,WithRequests.eq_4,RunSpec.comp]
  apply Seed.quiet hv
  refine ⟨req.1,?_⟩
  intro a y ha
  obtain ⟨ac,at',ab,yb,b,rfl,ans⟩ := req.2 _ _ ha
  let z := Value.minimumReply b
  let k := b.toList.length
  have hl : Exec silent (.prim .len) z (.step z (.idx k)) (.idx k) := .prim rfl
  apply Seed.quiet hl
  apply Seed.quiet hu
  let q := Value.pair (.idx k) (.idx 0)
  have he : Exec silent (.prim .eq) q (.step q (.bit (decide (k = 0)))) (.bit (decide (k = 0))) :=
    .prim rfl
  apply Seed.quiet he
  apply done
  · intro h
    cases b with
    | none => exact ans
    | some a => simp [k] at h
  · simp only [Cost.join,Cost.pair,ac]
    omega
  · have wz : z.words ≤ N := (Offers.reply_size b).trans hs
    have hk : k ≤ 1 := by cases b <;> simp [k]
    have lt : (Cost.step z (.idx k)).time ≤ (N+3)^2 := by
      apply Nat.pow_le_pow_left
      simp only [Value.words]
      omega
    have pt : (Cost.formPair (.idx k) (.idx 0)).time ≤ (1+2+1+4)^2 :=
      Nat.pow_le_pow_left (by simp only [Value.words]; omega) _
    have et : (Cost.step q (.bit (decide (k = 0)))).time ≤ (4+1+1)^2 :=
      Nat.pow_le_pow_left (by simp only [q,Value.words]; omega) _
    exact Nat.succ_le_succ (Nat.add_le_add (Nat.add_le_add (Nat.succ_le_succ
      (Nat.add_le_add (Nat.succ_le_succ (Nat.add_le_add (Nat.succ_le_succ
      (Nat.add_le_add vt at')) lt)) ut)) pt) et)
  · have h₁ := vb.trans (dw.le.trans (Nat.zero_le B))
    have h₂ := ub.trans ((cuts_aux_inputWidth e g r D proper).le.trans (Nat.zero_le B))
    simp only [Cost.join,Cost.pair,Cost.step,Cost.formPair,Value.width,q]
    exact max_le (max_le (max_le (max_le (max_le h₁ ab) (max_le yb (Nat.zero_le _))) h₂)
      (max_le (Nat.zero_le _) (Nat.zero_le _))) (by simp)

end

section

open Cuts
variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
  {n N B c b : ℕ} {A : List (Arc n)} {w : Fin n → ℚ} {D : Description n}
  {reduce cut p : Code}

private theorem cuts_aux_run (enum : cuts_aux_enum p c b)
    (e : Fin (Fintype.card G) ≃ G) (g : Fin n → G) (r : G) (proper : Bool)
    (hs : 2*n+5 ≤ N) (hm : Fintype.card G+1 ≤ N)
    (hd : D.input.words ≤ N) (hx : (searchInput e g r D proper).words ≤ N)
    (hh : n + cuts_aux_depth G ≤ N) (hl : Limited.space n (cuts_aux_depth G) ≤ N)
    (ht : (n+2)^(c*(cuts_aux_depth G+1)) ≤ N)
    (req : 0 < n → ∀ E, Strengthens D E → cuts_aux_request reduce cut A w D E N B)
    (R : Cost → Value → Prop)
    (done : ∀ t : Cost, t.time ≤ cuts_aux_searchTime (cuts_aux_depth G) (e.symm 0).val N →
      t.bits ≤ cuts_aux_searchBits N B b → (1 < (sides D g r proper).card → 0 < t.calls) →
      ∀ X, Selection (sides D g r proper) (objective A w) X → R t (.selection X)) :
    WithRequests (minimumCut reduce cut A w D)
      (cuts_aux_search p (cuts_aux_depth G) (e.symm 0).val) (searchInput e g r D proper) R := by
  let data := searchInput e g r D proper
  have size := cuts_aux_size_run (N := N) e g r D proper
  have test : Limited N cuts_aux_isZero data (.bit (decide (n = 0))) := size.op₂ size.zero rfl
  obtain ⟨t,he,tt,tb,_⟩ := test N le_rfl hx
  have hz : data.width = 0 := cuts_aux_inputWidth ..
  have db : data.width ≤ cuts_aux_searchBits N B b := hz.le.trans (Nat.zero_le _)
  rw [cuts_aux_search,WithRequests,RunSpec.branch]
  apply Seed.quiet he
  by_cases h : n = 0
  · subst n
    obtain ⟨X,run,sel,small⟩ := cuts_aux_empty_run e g r D proper hm (objective A w)
    obtain ⟨u,hu,ut,ub,_⟩ := run N le_rfl hx
    apply Seed.quiet hu
    exact done _ (Nat.succ_le_succ (Nat.add_le_add tt (ut.trans (Nat.le_add_right ..))))
      (max_le (tb.trans db) (ub.trans db)) (fun k ↦ (not_lt_of_ge small k).elim) X sel
  rw [decide_eq_false h]
  have hn := Nat.pos_of_ne_zero h
  have ask := req hn D ⟨Finset.Subset.refl _,Finset.Subset.refl _,rfl⟩
  change WithRequests _ (.branch cuts_aux_infeasible cuts_aux_none
    (cuts_aux_main p (cuts_aux_depth G) (e.symm 0).val)) data (fun u y ↦ R (t.join u) y)
  rw [WithRequests,RunSpec.branch]
  apply cuts_aux_guard e g r proper hs hx ask
  intro flag hf u uc ut ub
  have le : B ≤ cuts_aux_searchBits N B b := Nat.le_add_right ..
  have finish (v : Cost) (vt : v.time ≤ budget cuts_aux_none N +
      cuts_aux_mainTime (cuts_aux_depth G) (e.symm 0).val N)
      (vb : v.bits ≤ cuts_aux_searchBits N B b)
      (X) (sel : Selection (sides D g r proper) (objective A w) X) :
      R (t.join (u.join v)) (.selection X) :=
    done _ (Nat.succ_le_succ (Nat.add_le_add tt
      ((Nat.succ_le_succ (Nat.add_le_add ut vt)).trans (Nat.le_add_left ..))))
      (max_le (tb.trans db) (max_le (ub.trans le) vb))
      (fun _ ↦ by simp only [Cost.join]; omega) X sel
  cases flag with
  | true =>
    have out : Limited N cuts_aux_none data (.selection (none : Option (Finset (Fin n)))) :=
      (size.op₂ size (by simp [Prim.eval])).pair (Limited.maskEmpty (by omega) size)
    obtain ⟨v,hv,vt,vb,_⟩ := out N le_rfl hx
    apply Seed.quiet hv
    apply finish v (vt.trans (Nat.le_add_right ..)) (vb.trans db)
    change sides D g r proper = ∅
    simp [sides,fiber,hf rfl]
  | false =>
    apply cuts_aux_main_run enum e g r proper hn hs hm hd hx hh hl ht (req hn)
    exact fun X sel v vt vb ↦ finish v (vt.trans (Nat.le_add_left ..)) vb X sel

end

/-! ### Uniform bounds for the complete search -/

private def cuts_aux_vector (s : ℕ) := s * (2*s+4) + s + 1
private def cuts_aux_table (s : ℕ) := s * cuts_aux_vector s + s + 1

private def cuts_aux_capacity (m h c k d : ℕ) :=
  let s := d + m + 2
  20 * (cuts_aux_table s + cuts_aux_vector s + s + 1) + s^k + s^(c*(h+1)) +
    (s+h) + (s^(2*h) * (4*s+6) + s^(2*h) + 1)

private def cuts_aux_totalTime (h z N : ℕ) :=
  (2*N+1)^2 + (2*N+1)^2 + 1 + cuts_aux_searchTime h z N + 1

private def cuts_aux_width (N k d W : ℕ) := (d+2+W)^k + cuts_aux_bits N W

section
open Cuts

private theorem cuts_aux_vector_size {n s : ℕ} {v : Fin n → Value} (hn : n ≤ s)
    (hv : ∀ i, (v i).words ≤ 2*s+4) : (Value.vec n v).words ≤ cuts_aux_vector s := by
  have h : ∑ i, (v i).words ≤ n * (2*s+4) := by
    simpa using Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hv i
  exact Nat.succ_le_succ (Nat.add_le_add (h.trans (Nat.mul_le_mul_right _ hn)) hn)

private theorem cuts_aux_desc_words {n s : ℕ} (E : Description n) (hn : n ≤ s)
    (he : E.arcs.length ≤ s) : E.input.words ≤ 4*s+4 + cuts_aux_vector s := by
  have edges : (Value.ofList .endpoints E.arcs).words ≤ cuts_aux_vector s := by
    apply cuts_aux_vector_size he
    intro i
    have h₁ := (E.arcs.get i).1.isLt
    have h₂ := (E.arcs.get i).2.isLt
    simp only [Value.endpoints,Value.words]; omega
  change (Value.pair _ (Value.ofList _ _)).words ≤ _
  rw [Value.words,Value.words,Value.mask_words,Value.mask_words]
  omega

private theorem cuts_aux_input_size {n s : ℕ} {G : Type} [AddCommGroup G] [Fintype G]
    (e : Fin (Fintype.card G) ≃ G) (A : List (Arc n)) (w : Fin n → ℚ)
    (g : Fin n → G) (r : G) (D : Description n) (proper : Bool)
    (hn : n ≤ s) (hm : Fintype.card G ≤ s) (ha : A.length ≤ s) (hd : D.arcs.length ≤ s) :
    (Cuts.input e A w g r D proper).words ≤ 20 * (cuts_aux_table s + cuts_aux_vector s + s + 1) := by
  have arcs : (graph A).words ≤ cuts_aux_vector s := by
    apply cuts_aux_vector_size ha
    intro i
    have hu := (A.get i).u.isLt
    have hv := (A.get i).v.isLt
    simp only [Value.endpoints,Value.words]; omega
  have weights : (Value.vec n (fun i ↦ .rat (w i))).words ≤ cuts_aux_vector s :=
    cuts_aux_vector_size hn fun _ ↦ by simp [Value.words]
  have graph : (weightedGraph A w).words ≤ cuts_aux_vector s + cuts_aux_vector s + 1 :=
    Nat.succ_le_succ (Nat.add_le_add arcs weights)
  have idx (x : G) : (Value.groupIndex e x).words ≤ 2*s+4 := by
    have := (e.symm x).isLt
    simp only [Value.groupIndex,Value.words]; omega
  have labels : (Value.labels e g).words ≤ cuts_aux_vector s :=
    cuts_aux_vector_size hn (fun i ↦ idx _)
  have table : (Value.fixedTable e).words ≤ cuts_aux_table s := by
    let row := fun i ↦ Value.vec (Fintype.card G) (fun j ↦ .groupIndex e (e i + e j))
    have rh (i) : (row i).words ≤ cuts_aux_vector s := cuts_aux_vector_size hm (fun j ↦ idx _)
    have sum : ∑ i, (row i).words ≤ Fintype.card G * cuts_aux_vector s := by
      simpa using Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ rh i
    exact Nat.succ_le_succ (Nat.add_le_add (sum.trans (Nat.mul_le_mul_right _ hm)) hm)
  have desc := cuts_aux_desc_words D hn hd
  have target := idx r
  simp only [Cuts.input,searchInput,Value.words]
  omega

private theorem cuts_aux_dimensions {n : ℕ} {G : Type} [AddCommGroup G] [Fintype G]
    (e : Fin (Fintype.card G) ≃ G) (A : List (Arc n)) (w : Fin n → ℚ)
    (g : Fin n → G) (r : G) (D : Description n) (proper : Bool) (h c k : ℕ) :
    let d := n + A.length + D.arcs.length
    let N := cuts_aux_capacity (Fintype.card G) h c k d
    2*n+5 ≤ N ∧ Fintype.card G+1 ≤ N ∧ A.length ≤ N ∧
    (Cuts.input e A w g r D proper).words ≤ N ∧
    (∀ E : Description n, E.arcs = D.arcs → E.input.words ≤ N) ∧
    n+h ≤ N ∧ Limited.space n h ≤ N ∧ (n+2)^(c*(h+1)) ≤ N ∧ (d+2)^k ≤ N := by
  intro d N
  let s := d + Fintype.card G + 2
  have hn : n+2 ≤ s := by unfold s d; omega
  have hd : d+2 ≤ s := by unfold s; omega
  have hx := cuts_aux_input_size (s := s) e A w g r D proper (by omega)
    (by unfold s; omega) (by unfold s d; omega) (by unfold s d; omega)
  have bounds : 20 * (cuts_aux_table s + cuts_aux_vector s + s + 1) ≤ N ∧ s^k ≤ N ∧
      s^(c*(h+1)) ≤ N ∧ s+h ≤ N ∧ s^(2*h) * (4*s+6) + s^(2*h) + 1 ≤ N := by
    unfold N cuts_aux_capacity
    dsimp only
    unfold s
    omega
  obtain ⟨h1,h2,h3,h4,h5⟩ := bounds
  refine ⟨by omega,by unfold s at *; omega,by unfold s d at *; omega,hx.trans h1,?_,
    by omega,?_,(Nat.pow_le_pow_left hn _).trans h3,(Nat.pow_le_pow_left hd _).trans h2⟩
  · intro E he
    have := cuts_aux_desc_words E (show n ≤ s by omega) (by rw [he]; unfold s d; omega)
    omega
  · have le := Nat.pow_le_pow_left (show n+1 ≤ s by omega) (2*h)
    exact (Nat.succ_le_succ (Nat.add_le_add (Nat.mul_le_mul le
      (show 4*n+6 ≤ 4*s+6 by omega)) le)).trans h5

end

section

private theorem cuts_aux_polynomial (m h c k : ℕ) :
    Time id (cuts_aux_capacity m h c k) := by
  have s : Time (id : ℕ → ℕ) (fun d ↦ d+m+2) :=
    (Small.base.add (.const m)).add (.const 2)
  have v := ((s.mul (((Small.const 2).mul s).add (.const 4))).add s).add (.const 1)
  have t := ((s.mul v).add s).add (.const 1)
  have a := (Small.const 20).mul (((t.add v).add s).add (.const 1))
  have r := s.pow (2*h)
  have l := ((r.mul (((Small.const 4).mul s).add (.const 6))).add r).add (.const 1)
  exact (((a.add (s.pow k)).add (s.pow (c*(h+1)))).add (s.add (.const h))).add l

private theorem cuts_aux_time_bound (h z : ℕ) {N : ℕ → ℕ} (n : Time id N) :
    ∃ a : ℕ, ∀ d, cuts_aux_totalTime h z (N d) ≤ (d+2)^a := by
  have one' : Time (id : ℕ → ℕ) (fun _ ↦ 1) := .const 1
  have two : Time (id : ℕ → ℕ) (fun _ ↦ 2) := .const 2
  have m := (two.mul n).add one'
  have fee := cuts_aux_fee_time n
  have unit := ((((Small.const 8).mul n).add (.const 80)).pow 2)
  have rate : Time id (fun i ↦ cuts_aux_rate (N i)) :=
    ((((unit.add (budgetTime cuts_aux_move m)).add one').add
      (budgetTime cuts_aux_query m)).add fee).add one'
  have cost := n.mul ((two.mul rate).add two)
  have guard : Time id (fun i ↦ cuts_aux_guardTime (N i)) := by
    have a := ((((budgetTime (right.comp left) n).add fee).add one').add
      ((n.add (.const 3)).pow 2)).add one'
    have b := (a.add (budgetTime (Requests.zero cuts_aux_sizeCode) n)).add one'
    exact ((b.add (.const ((1+2+1+4)^2))).add (.const ((4+1+1)^2))).add one'
  have main : Time id (fun i ↦ cuts_aux_mainTime h z (N i)) := by
    have init := ((budgetTime (cuts_aux_init h) n).add cost).add one'
    have form := (((one'.add n).add n).add m).pow 2
    exact (((((budgetTime (left.pair right) n).add init).add one').add form).add
      (budgetTime (cuts_aux_finish z) m)).add one'
  have search : Time id (fun i ↦ cuts_aux_searchTime h z (N i)) :=
    ((budgetTime cuts_aux_isZero n).add ((budgetTime (cuts_aux_emptyCase z) n).add
      ((guard.add ((budgetTime cuts_aux_none n).add main)).add one'))).add one'
  exact Time.bound (((((m.pow 2).add (m.pow 2)).add one').add search).add one')

private theorem cuts_aux_bits_bound (b k : ℕ) {N : ℕ → ℕ} (n : Time id N) :
    ∃ a : ℕ, ∀ d W, cuts_aux_searchBits (N d) (cuts_aux_width (N d) k d W) b ≤
      (d+2+W)^a := by
  let base := fun i : ℕ × ℕ ↦ i.1 + i.2
  have u : Time base Prod.fst := Small.base.mono fun i ↦ Nat.le_add_right ..
  have w : Time base Prod.snd := Small.base.mono fun i ↦ Nat.le_add_left ..
  have size : Time base (fun i ↦ N i.1) := by
    obtain ⟨a,ha⟩ := n.bound
    exact (u.add (.const 2) |>.pow a).mono fun i ↦ ha i.1
  have two : Time base (fun _ ↦ 2) := .const 2
  have partialSum := (two.mul (size.mul (w.add two))).add (.const 3)
  have price := ((two.mul ((two.mul partialSum).add (.const 1))).add w).add two
  have width := (((u.add two).add w).pow k).add price
  have total : Time base (fun i ↦ cuts_aux_searchBits (N i.1)
      (cuts_aux_width (N i.1) k i.1 i.2) b) :=
    width.add (((size.add width).add two).pow b)
  obtain ⟨a,ha⟩ := total.bound
  exact ⟨a,fun d W ↦ (ha (d,W)).trans (Nat.pow_le_pow_left (by simp [base]; omega) _)⟩

end

/-- Corollary 1.3 (Congruence-constrained cuts and closures). For fixed G, minimize
outgoing capacity minus vertex weight at a prescribed label in deterministic strongly
polynomial time, with optional inclusions, exclusions, implications and a nonempty
proper side requirement. The search learns costs only through ordinary directed
minimum cuts and works for every choice of minimum source sides. -/
theorem cuts (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G]
    (e : Fin (Fintype.card G) ≃ G) :
    ∃ (search reduce cut : Code) (c b : ℕ), ∀ (n : ℕ) (arcs : List (Cuts.Arc n)) (w : Fin n → ℚ)
      (labels : Fin n → G) (r : G) (D : Description n) (proper : Bool),
      let x := Cuts.input e arcs w labels r D proper
      let data := Cuts.searchInput e labels r D proper
      -- Charge both input projections. Each call pays for construction, cut and recovery.
      let split := (Cost.step x (Cuts.weightedGraph arcs w)).join (.step x data)
      let s := 2 + n + arcs.length + D.arcs.length
      WithRequests (Cuts.minimumCut reduce cut arcs w D) search data fun t y ↦
        let total := split.join t
        let feasible := Cuts.sides D labels r proper
        total.time ≤ s ^ c ∧ total.bits ≤ (s + x.width) ^ b ∧
        -- The search can settle an empty or singleton feasible family without a call.
        (1 < feasible.card → 0 < total.calls) ∧
        ∃ X, y = .selection X ∧ Selection feasible (Cuts.objective arcs w) X := by
  obtain ⟨reduce,cut,k,l,ordinary⟩ := cuts_aux_ordinary
  obtain ⟨p,c,b,enum⟩ := cuts_aux_enumeration
  let h := cuts_aux_depth G
  let z := (e.symm 0).val
  have poly := cuts_aux_polynomial (Fintype.card G) h c k
  obtain ⟨C,time⟩ := cuts_aux_time_bound h z poly
  obtain ⟨J,bits⟩ := cuts_aux_bits_bound b l poly
  refine ⟨cuts_aux_search p h z,reduce,cut,C,J,?_⟩
  intro n arcs w labels r D proper x data split s
  let d := n + arcs.length + D.arcs.length
  let graph := Cuts.weightedGraph arcs w
  let N := cuts_aux_capacity (Fintype.card G) h c k d
  let B := cuts_aux_width N l d graph.width
  have ds : s = d+2 := by unfold s d; omega
  obtain ⟨hs,hm,ha,hx,hd,hh,hl,ht,hk⟩ := cuts_aux_dimensions e arcs w labels r D proper h c k
  change x.words ≤ N at hx
  have pair : x.words = graph.words + data.words + 1 := rfl
  have hg : graph.words ≤ N := by omega
  have hw : data.words ≤ N := by omega
  have req (hn : 0 < n) (E : Description n) (he : Cuts.Strengthens D E) :
      cuts_aux_request reduce cut arcs w D E N B := by
    apply ordinary n arcs w D E N B he hn _ ha hg (hd E he.2.2)
    · rw [← ds] at hk
      exact hk
    · change (s + graph.width)^l ≤ B
      rw [ds]
      exact Nat.le_add_right ..
    · exact Nat.le_add_left ..
    · change 2*n+5 ≤ N at hs
      omega
  apply cuts_aux_run enum e labels r proper hs hm (hd D rfl) hw hh hl ht req
  intro t tt tb tc X sel
  refine ⟨?_,?_,fun hx ↦ (tc hx).trans_le (Nat.le_add_left ..),X,rfl,sel⟩
  · rw [ds]
    apply le_trans _ (time d)
    have leftCost : (Cost.step x graph).time ≤ (2*N+1)^2 :=
      Nat.pow_le_pow_left (by omega) _
    have rightCost : (Cost.step x data).time ≤ (2*N+1)^2 :=
      Nat.pow_le_pow_left (by omega) _
    exact Nat.succ_le_succ (Nat.add_le_add (Nat.succ_le_succ
      (Nat.add_le_add leftCost rightCost)) tt)
  · have eq : data.width = 0 := cuts_aux_inputWidth ..
    have iw : x.width = graph.width := by
      change max graph.width data.width = _
      rw [eq,max_zero]
    have bw : graph.width ≤ B :=
      (show graph.width ≤ cuts_aux_bits N graph.width by unfold cuts_aux_bits; omega).trans
        (Nat.le_add_left ..)
    have sw : split.bits ≤ B := by
      change max (max x.width graph.width) (max x.width data.width) ≤ B
      omega
    rw [ds,iw]
    exact (max_le (sw.trans (Nat.le_add_right ..)) tb).trans (bits d graph.width)

end GroupOptimization.CongruencySubmodular
