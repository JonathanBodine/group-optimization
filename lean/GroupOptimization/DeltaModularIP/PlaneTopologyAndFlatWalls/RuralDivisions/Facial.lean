import GroupOptimization.DeltaModularIP.PlaneTopologyAndFlatWalls.RuralDivisions.KeyStore

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Module
open scoped Classical

namespace Disk

open Function (Bijective Injective Involutive Surjective comp_apply)
open GroupSFM.Machine hiding Small
open PlaneWall (Sphere)
open Interface (Operations)

namespace ruralDivisions_aux_instance

def sizedAnswer (i : ruralDivisions_aux_instance) (out : Value) :=
  ∀ l, GraphRAM.Layout out l → 5 ≤ l.length ∧ l.length ≤ 64*(i.u+1)*(i.m+i.u+1)

private theorem pathLength {i : ruralDivisions_aux_instance} (P : Path i.graph) :
    ∃ l, GraphRAM.Layout (ruralDivisions_aux_pathCode P) l ∧ l.length = 7+4*P.len := by
  let a := fun j : Fin (P.len+1) ↦ [2,(P.v j).val]
  let b := fun j : Fin P.len ↦ [2,(P.e j).val]
  refine ⟨_,.pair (.vec (a := a) (fun _ ↦ .idx _)) (.vec (a := b) (fun _ ↦ .idx _)),?_⟩
  simp only [List.length_cons,List.length_append,
    ruralDivisions_aux_rowLength (d := 2) a (fun _ ↦ rfl),
    ruralDivisions_aux_rowLength (d := 2) b (fun _ ↦ rfl)]
  omega

theorem pathLengths {i : ruralDivisions_aux_instance} (P Q : Path i.graph) :
    i.sizedAnswer (.pair (ruralDivisions_aux_pathCode P) (ruralDivisions_aux_pathCode Q)) := by
  obtain ⟨x,hx,lx⟩ := pathLength (i := i) P
  obtain ⟨y,hy,ly⟩ := pathLength (i := i) Q
  intro l h
  rw [ruralDivisions_aux_uniqueLayout h (.pair hx hy),List.length_cons,List.length_append,lx,ly]
  have bound (R : Path i.graph) : R.len+1 ≤ i.u := by
    simpa using Fintype.card_le_of_injective R.v R.v.injective
  have le := Nat.le_mul_of_pos_right (64*(i.u+1)) (by omega : 0 < i.m+i.u+1)
  have := bound P
  have := bound Q
  constructor <;> omega

end ruralDivisions_aux_instance

section

open GraphRAM

def ruralDivisions_aux_negativeProgram : Prop :=
  ∃ (code : List Instruction) (a d : ℕ), ∀ i : ruralDivisions_aux_instance,
    ¬ ruralDivisions_aux_cross i.graph i.corners → ∃ out,
      Exec code (a*(i.u+1)*(i.m+i.u+1)) ((i.u+i.m+2)^d) i.input out ∧
        ruralDivisions_aux_verdict i out ∧ i.sizedAnswer out

private def ruralDivisions_aux_chooseArray (yes no : List Instruction) :=
  ((ruralDivisions_aux_translate 41 yes).unlessLT 42 2).seq
    ((ruralDivisions_aux_translate 41 no).unlessLT 1 42)

/-- A positive test requests paths. A negative test requests a division.
Only one call is made from the second array, whose input is still intact. -/
private theorem ruralDivisions_aux_chooseRun {B t D : ℕ} {m : ℕ → ℕ}
    {yes no : List Instruction} {flag : Bool} {i : ruralDivisions_aux_instance}
    {out : Value} (h : ruralDivisions_aux_localMem 41 B m i.initialMemory)
    (zero : m 1 = 0) (unit : m 2 = 1) (bit : m 42 = flag.toNat)
    (space : 43+2*D ≤ B) (run : Exec (if flag then yes else no) t D i.input out)
    (size : i.sizedAnswer out) :
    ∃ n l, ruralDivisions_aux_runs
      ((ruralDivisions_aux_chooseArray yes no).seq ruralDivisions_aux_packOut) B m
        (3*t+2+ruralDivisions_aux_packCost*(64*(i.u+1)*(i.m+i.u+1))) n ∧
      GraphRAM.Layout out l ∧ n 0 = l.length ∧ ∀ j : Fin l.length, n (j.val+1) = l.get j := by
  obtain ⟨v,l,call,safe,away,layout,len,cells⟩ := h.call (by decide) (by omega) run
  have keep (j) (lo : j < 41) (ne : j ≠ 7) := away j ne (fun k ↦ by
    unfold ruralDivisions_aux_bank; omega)
  have same := away 42 (by decide) (fun k ↦ by unfold ruralDivisions_aux_bank; omega)
  have zero' := (keep 1 (by decide) (by decide)).trans zero
  have unit' := (keep 2 (by decide) (by decide)).trans unit
  have branch : ruralDivisions_aux_runs (ruralDivisions_aux_chooseArray yes no) B m (3*t+2) v := by
    cases flag with
    | true =>
      have enter := ruralDivisions_aux_runs.enter (x := 42) (y := 2) h.safe
        (by rw [unit,bit]; decide) call
      exact enter.seq (.skip safe (by rw [zero',same,bit]; decide))
    | false =>
      have skip := ruralDivisions_aux_runs.skip (x := 42) (y := 2)
        (a := ruralDivisions_aux_translate 41 yes) h.safe (by rw [bit,unit]; decide)
      exact (skip.seq (.enter h.safe (by rw [zero,bit]; decide) call)).mono (by omega)
  have small : l.length ≤ D := by
    obtain ⟨_,dst,k,_,w,_,encoding,_,_,_,_,_,bound,final,_⟩ := run
    rw [ruralDivisions_aux_uniqueLayout layout encoding,← final]
    exact bound k le_rfl 0
  obtain ⟨long,short⟩ := size l layout
  obtain ⟨n,pack,result⟩ := ruralDivisions_aux_packOutRun (l := l)
    safe zero' unit' (by omega) long len cells
  exact ⟨n,l,branch.seq (pack.mono (Nat.mul_le_mul_left _ short)),layout,result⟩

def ruralDivisions_aux_switchRAM (test yes no : List Instruction) :=
  (ruralDivisions_aux_instance.splitInputArrays.seq (ruralDivisions_aux_translate 40 test)).seq
    ((ruralDivisions_aux_chooseArray yes no).seq ruralDivisions_aux_packOut)

theorem ruralDivisions_aux_switchRun {test yes no : List Instruction} {a b d e : ℕ}
    {i : ruralDivisions_aux_instance} {flag : Bool} {out : Value}
    (check : Exec test (a*(i.u+1)*(i.m+i.u+1)) ((i.u+i.m+2)^d) i.input (.bit flag))
    (action : Exec (if flag then yes else no) (b*(i.u+1)*(i.m+i.u+1)) ((i.u+i.m+2)^e) i.input out)
    (size : i.sizedAnswer out) :
    Exec ((ruralDivisions_aux_switchRAM test yes no).place 0)
      ((ruralDivisions_aux_instance.arrayCost+3*a+3*b+2+ruralDivisions_aux_packCost*64)*
        (i.u+1)*(i.m+i.u+1)) ((i.u+i.m+2)^(max d e+8)) i.input out := by
  let s := i.u+i.m+2
  let B := s^(max d e+8)
  have big : 2 ≤ s := by unfold s; omega
  have lb (k : ℕ) (le : k ≤ max d e + 1) : s^k * 128 ≤ B := by
    have lo := Nat.pow_le_pow_left big 7
    exact (Nat.mul_le_mul_left (s^k) lo).trans
      (by rw [← pow_add]; exact Nat.pow_le_pow_right (by omega) (by omega))
  have input := lb 1 (by omega)
  rw [pow_one] at input
  have len := i.length
  have u : i.u ≤ B := by unfold s at input; omega
  obtain ⟨m,split,zero,unit,left,right⟩ := i.splitRun u (by unfold s at input; omega)
  have room (k : ℕ) (le : k ≤ max d e) : 43+2*(i.u+i.m+2)^k ≤ B := by
    have cap := lb k (by omega)
    have pos : 0 < s^k := by positivity
    change 43+2*s^k ≤ B
    omega
  obtain ⟨v,dst,run,safe,keep,layout,_,entries⟩ := left.call (by decide)
    (by have := room d (le_max_left _ _); omega) check
  obtain rfl := ruralDivisions_aux_uniqueLayout layout (.bit flag)
  have value : v 42 = flag.toNat := entries ⟨0,by simp⟩
  have hold (j) (lo : j < 40) (ne : j ≠ 7) := keep j ne
    (fun k ↦ by unfold ruralDivisions_aux_bank; omega)
  have second : ruralDivisions_aux_localMem 41 B v i.initialMemory := by
    refine ⟨safe,(hold 31 (by decide) (by decide)).trans right.ptr,fun j ↦ ?_⟩
    rw [keep _ (by unfold ruralDivisions_aux_bank; omega)
      (fun k ↦ by unfold ruralDivisions_aux_bank; omega),right.tape]
  obtain ⟨n,l,chosen,hl,output⟩ := ruralDivisions_aux_chooseRun second
    ((hold 1 (by decide) (by decide)).trans zero) ((hold 2 (by decide) (by decide)).trans unit)
    value (room e (le_max_right _ _)) action size
  refine (((split.seq run).seq chosen).mono ?_).exec i.layout hl (fun _ ↦ rfl)
    (i.smallInput u (by unfold s at input; omega)) output.1 output.2
  have pos : 1 ≤ (i.u+1)*(i.m+i.u+1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  nlinarith only [pos]

end

theorem ruralDivisions_aux_extendExec {u m a b d e : ℕ} {input out : Value}
    {code : List GraphRAM.Instruction}
    (run : GraphRAM.Exec code (a*(u+1)*(m+u+1)) ((u+m+2)^d) input out)
    (ha : a ≤ b) (hd : d ≤ e) :
    GraphRAM.Exec code (b*(u+1)*(m+u+1)) ((u+m+2)^e) input out := by
  obtain ⟨src,dst,t,pc,mem,h,k,le,rest⟩ :=
    ruralDivisions_aux_larger run (Nat.pow_le_pow_right (by omega) hd)
  exact ⟨src,dst,t,pc,mem,h,k,le.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ha)),rest⟩

namespace ruralDivisions_aux_instance

/-- The final scan receives the key table in order of first occurrence.
Every row is decoded from the input graph and these integer keys. -/
def displayProgram : Prop :=
  ∃ (body : ruralDivisions_aux_fragment) (a b : ℕ), ∀ (i : ruralDivisions_aux_instance)
    (B : ℕ), (i.u+i.m+2)^b ≤ B → ∀ m, (∀ j, m j ≤ B) → ∀ r,
    i.keyStore B (i.counts i.u) r i.usedKeys m → r ≤ 7*i.u →
    ∀ s : Fin r → Set (Fin i.u),
      rural i.graph i.corners (ruralDivisions_aux_group i.graph i.corners i.edgeLabels s) →
      (∀ j : Fin r, m (i.keyStart (i.counts i.u)+j.val) = i.key (s j)) →
      ∃ n l, ruralDivisions_aux_runs body B m (a * (i.u+1) * (i.m+i.u+1)) n ∧
        GraphRAM.Layout (flapCode (ruralDivisions_aux_group i.graph i.corners i.edgeLabels s)) l ∧
        5 ≤ l.length ∧ l.length ≤ 64*(i.u+1)*(i.m+i.u+1) ∧
        n 0 = l.length ∧ ∀ j : Fin l.length, n (j.val+1) = l.get j

theorem displayProgram.negative (program : displayProgram) :
    ruralDivisions_aux_negativeProgram := by
  obtain ⟨body,a,b,emit⟩ := program
  let listCost := ruralDivisions_aux_passCost false 1 + ruralDivisions_aux_passCost true 1
  refine ⟨(((((ruralDivisions_aux_room.seq ruralDivisions_aux_passBoth).seq buildCore).seq
    paintLabels).seq groupCode).seq body).place 0,64+listCost+coreCost+paintTime 1 1+groupCost+a,max 11 b,?_⟩
  intro i flat
  let B := (i.u+i.m+2)^max 11 b
  have cap (j : ℕ) (le : j ≤ max 11 b) : (i.u+i.m+2)^j ≤ B :=
    Nat.pow_le_pow_right (by omega) le
  have small : (i.u+i.m+2)*64 ≤ B := by
    apply le_trans _ (cap 7 (by omega))
    rw [show 7 = 6+1 from rfl,pow_succ,Nat.mul_comm]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (show 2 ≤ i.u+i.m+2 by omega) 6)
  have u : i.u ≤ B := by omega
  have room : 5*i.m+48 ≤ B := by omega
  obtain ⟨z,load,loaded⟩ := i.loadRun u room
  obtain ⟨w,lists,index⟩ := i.passRun (by omega) loaded
  obtain ⟨x,scan,smallX,scanned⟩ := index.runCore (cap _ (by omega))
  obtain ⟨y,paint,smallY,painted⟩ := scanned.runLabels (cap _ (by omega)) smallX
  obtain ⟨m,r,group,smallM,keys⟩ := painted.group (cap _ (by omega)) smallY
  obtain ⟨le,s,rural,entries⟩ := keys.flaps flat
  obtain ⟨n,l,run,layout,long,short,len,words⟩ := emit i B (cap _ (by omega)) m smallM r
    keys le s rural entries
  refine ⟨_,?_,.inr ⟨_,rural,rfl⟩,fun dst h ↦ ?_⟩
  · have charge : ruralDivisions_aux_passCost false i.m + ruralDivisions_aux_passCost true i.m ≤
        listCost * (i.u+1) * (i.m+i.u+1) := by
      apply (Nat.add_le_add (ruralDivisions_aux_passTime false i.m)
        (ruralDivisions_aux_passTime true i.m)).trans
      rw [← Nat.add_mul]
      exact Nat.mul_le_mul (Nat.le_mul_of_pos_right listCost (Nat.succ_pos _)) (by omega)
    have budget : 30*i.m+64 ≤ 64*(i.u+1)*(i.m+i.u+1) := by nlinarith
    have sum {l r : ruralDivisions_aux_fragment} {v w z : ℕ → ℕ} {x y : ℕ}
        (left : ruralDivisions_aux_runs l B v (x*(i.u+1)*(i.m+i.u+1)) w)
        (right : ruralDivisions_aux_runs r B w (y*(i.u+1)*(i.m+i.u+1)) z) :
        ruralDivisions_aux_runs (l.seq r) B v ((x+y)*(i.u+1)*(i.m+i.u+1)) z :=
      (left.seq right).mono (by rw [Nat.add_mul,Nat.add_mul])
    have prep := sum (load.mono budget) (lists.mono charge)
    have steps := sum (sum (sum (sum prep scan) paint) group) run
    exact steps.exec i.layout layout (fun _ ↦ rfl) (i.smallInput u room) len words
  rw [ruralDivisions_aux_uniqueLayout h layout]
  exact ⟨long,short⟩

end ruralDivisions_aux_instance

section

open Function (update)
open ruralDivisions_aux_expr (lit peek)
open ruralDivisions_aux_fragment (seq)

/-- Equality to the current key is tested by two truncated differences. -/
private def ruralDivisions_aux_matchKey (e : ruralDivisions_aux_expr) :=
  ruralDivisions_aux_expr.bin .add (.bin .sub e (peek (lit 26))) (.bin .sub (peek (lit 26)) e)

private theorem ruralDivisions_aux_effect.key {B x y : ℕ} {m n : ℕ → ℕ}
    {e : ruralDivisions_aux_expr} {f : ruralDivisions_aux_fragment}
    (lo : 26 ≤ B) (one : m 2 = 1) (target : m 26 = y) (bx : x ≤ B) (by' : y ≤ B)
    (read : ∀ s, 8 ≤ s → s ≤ 10 → ruralDivisions_aux_expr.read B m s e x)
    (yes : x = y → ruralDivisions_aux_effect f B m f.length n ∧ n 2 = 1) (no : x ≠ y → n = m) :
    ruralDivisions_aux_effect (ruralDivisions_aux_select (lit 0)
      (ruralDivisions_aux_matchKey e) .empty f) B m
      (ruralDivisions_aux_select (lit 0) (ruralDivisions_aux_matchKey e) .empty f).length n := by
  have val : ruralDivisions_aux_expr.read B m 8 (ruralDivisions_aux_matchKey e) (x-y+(y-x)) :=
    .plus (.minus (read 8 le_rfl (by decide)) (.peek (.lit (by decide) lo)
      (by decide) target) (by omega))
      (.minus (.peek (.lit (by decide) lo) (by decide) target)
        (read 10 (by decide) le_rfl) (by omega)) (by omega)
  have zero : ruralDivisions_aux_expr.read B m 7 (lit 0) 0 := .lit (by decide) (Nat.zero_le _)
  by_cases eq : x = y
  · obtain ⟨next,one'⟩ := yes eq
    exact .right one zero val (by omega) next one'
  rw [no eq]
  exact .left one zero val (by omega) .empty

end

namespace ruralDivisions_aux_instance

open Function (update)
open ruralDivisions_aux_expr (lit peek)
open ruralDivisions_aux_fragment (seq)
local infixl:65 " +ᵣ " => ruralDivisions_aux_expr.bin ruralDivisions_aux_alu.add

private def flagVertex :=
  ruralDivisions_aux_assign (peek (lit 25) +ᵣ peek (lit 23)) vertexKeyExpr

private def flagEnd (b : Bool) :=
  ruralDivisions_aux_assign (peek (lit 25) +ᵣ endpointExpr b) (peek (lit 26))

private def flagPair := seq (flagEnd false) (flagEnd true)

private def flagBoth :=
  ruralDivisions_aux_select (lit 0) (ruralDivisions_aux_matchKey edgeKeyExpr) .empty flagPair

private def flagRow :=
  seq (ruralDivisions_aux_forEach 4 flagVertex) (ruralDivisions_aux_forEach 6 flagBoth)

private def flagCost (u m : ℕ) :=
  ruralDivisions_aux_forCost 4 u flagVertex.length + ruralDivisions_aux_forCost 6 m flagBoth.length

private def unchangedRow (b u : ℕ) (m v : ℕ → ℕ) :=
  ∀ j, j ≠ 23 → (j < b ∨ b+u ≤ j) → v j = m j

private structure rowInput (i : ruralDivisions_aux_instance) (B p b : ℕ)
    (S : Set (Fin i.u)) (m : ℕ → ℕ) : Prop where
  data : i.labelData B p m
  start : m 25 = b
  low : p+i.m ≤ b
  space : b+i.u ≤ B
  target : m 26 = i.key S
  limit : i.key S ≤ B

variable {i : ruralDivisions_aux_instance} {B p b : ℕ} {S : Set (Fin i.u)}
    {m v w : ℕ → ℕ}

private theorem unchangedRow.write {u : ℕ} (h : unchangedRow b u m v)
    {j : ℕ} (hj : j = 23 ∨ b ≤ j ∧ j < b+u) (z : ℕ) :
    unchangedRow b u m (update v j z) :=
  fun k hk outside ↦ (Function.update_of_ne (by omega) _ _).trans (h k hk outside)

private theorem rowInput.keep (h : i.rowInput B p b S m)
    (same : unchangedRow b i.u m v) : i.rowInput B p b S v := by
  have := h.low
  have := h.data.lower
  exact ⟨h.data.keep (fun j hj live ↦ same j (by omega) (.inl (by omega))),
    (same 25 (by decide) (.inl (by omega))).trans h.start,h.low,h.space,
    (same 26 (by decide) (.inl (by omega))).trans h.target,h.limit⟩

private theorem vertexKeyBound (i : ruralDivisions_aux_instance) (x : Fin i.u) :
    i.vertexKey x ≤ (i.u+1)^3 := by
  unfold vertexKey
  split
  · have card : (ruralDivisions_aux_label i.corners x).ncard ≤ 3 :=
      (Set.ncard_le_ncard (show ruralDivisions_aux_label i.corners x ⊆ {x} from
        Set.inter_subset_left)).trans (by simp)
    exact ruralDivisions_aux_indexAt.bound card i.u
  exact Nat.zero_le _

private theorem rowInput.isolates (h : i.rowInput B p b S m) :
    ∃ n, ruralDivisions_aux_effect (ruralDivisions_aux_forEach 4 flagVertex) B m
      (ruralDivisions_aux_forCost 4 i.u flagVertex.length) n ∧
      unchangedRow b i.u m n ∧ ∀ x : Fin i.u, n (b+x.val) = i.vertexKey x := by
  let I (k : ℕ) (v : ℕ → ℕ) := unchangedRow b i.u m v ∧
    ∀ x : Fin i.u, x.val < k → v (b+x.val) = i.vertexKey x
  have := h.data.lower
  have := h.low
  have := h.space
  have init : I 0 m := ⟨fun _ _ _ ↦ rfl,fun _ hx ↦ (Nat.not_lt_zero _ hx).elim⟩
  have index {k v} (hv : I k v) (z : ℕ) : I k (update v 23 z) :=
    ⟨hv.1.write (.inl rfl) _,fun x hx ↦
      (Function.update_of_ne (by omega) _ _).trans (hv.2 x hx)⟩
  have body (x : Fin i.u) v (hv : I x.val v) (pos : v 23 = x.val) :
      ∃ w, ruralDivisions_aux_effect flagVertex B v flagVertex.length w ∧
        w 23 = x.val ∧ I (x.val+1) w := by
    have state := h.keep hv.1
    have run := ruralDivisions_aux_effect.assign state.data.data.unit
      (.plus (.peek (.lit (by decide) (by omega)) (by decide) state.start)
        (.peek (.lit (by decide) (by omega)) (by decide) pos) (by omega))
      (state.data.vertex (by decide) pos)
    refine ⟨_,run,(Function.update_of_ne (by omega) _ _).trans pos,
      hv.1.write (.inr ⟨by omega,by omega⟩) _,fun y hy ↦ ?_⟩
    rcases (Nat.lt_succ_iff.mp hy).eq_or_lt with eq|lt
    · rw [Fin.ext eq,Function.update_self]
    rw [Function.update_of_ne (by omega),hv.2 y lt]
  obtain ⟨n,run,keep,ok⟩ := ruralDivisions_aux_effect.forEach I (by omega) (r := 4)
    (by decide) (by omega) init (fun hv ↦ ⟨(h.keep hv.1).data.data.unit,
      (h.keep hv.1).data.data.vertices⟩) index body
  exact ⟨n,run,keep,fun x ↦ ok x x.isLt⟩

private def memberAt (i : ruralDivisions_aux_instance) (S : Set (Fin i.u))
    (k : ℕ) (x : Fin i.u) :=
  i.vertexKey x = i.key S ∨ ∃ e : Fin i.m, e.val < k ∧ i.edgeKey e = i.key S ∧
    ruralDivisions_aux_meets i.graph.tail i.graph.head e x

private theorem memberAt.succ (e : Fin i.m) (x : Fin i.u) :
    i.memberAt S (e.val+1) x ↔ i.memberAt S e.val x ∨
      i.edgeKey e = i.key S ∧ (i.endpoint false e = x ∨ i.endpoint true e = x) := by
  constructor
  · rintro (hit | ⟨f,hf,mem,inc⟩)
    · exact .inl (.inl hit)
    rcases (Nat.lt_succ_iff.mp hf).eq_or_lt with eq|lt
    · have fe : f = e := Fin.ext eq
      subst f
      exact .inr ⟨mem,inc⟩
    exact .inl (.inr ⟨f,lt,mem,inc⟩)
  rintro ((hit|⟨f,hf,mem,inc⟩)|⟨mem,inc⟩)
  · exact .inl hit
  · exact .inr ⟨f,by omega,mem,inc⟩
  exact .inr ⟨e,by omega,mem,inc⟩

private theorem memberAt.last (x : Fin i.u) :
    i.memberAt S i.m x ↔
      x ∈ ruralDivisions_aux_verts i.graph i.corners i.edgeLabels S := by
  unfold memberAt ruralDivisions_aux_verts
  rw [Set.mem_union,ruralDivisions_aux_touch,or_comm,i.vertexKeyEq]
  simp only [edgeKeyEq,Fin.isLt,true_and]
  rfl

private theorem rowInput.pair (h : i.rowInput B p b S m)
    (e : Fin i.m) (pos : m 23 = e.val) :
    ∃ n, ruralDivisions_aux_effect flagPair B m flagPair.length n ∧ n 23 = e.val ∧
      unchangedRow b i.u m n ∧
      ∀ x : Fin i.u, n (b+x.val) =
        if i.endpoint false e = x ∨ i.endpoint true e = x then i.key S else m (b+x.val) := by
  have := h.data.lower
  have := h.low
  have := h.space
  have write (side : Bool) {v} (hv : i.rowInput B p b S v) (atE : v 23 = e.val) :=
    ruralDivisions_aux_effect.assign (B := B) hv.data.data.unit
      (.plus (.peek (.lit (by decide) (by omega)) (by decide) hv.start)
        (hv.data.data.endpointExpr side (by decide) atE) (by have := (i.endpoint side e).isLt; omega))
      (.peek (.lit (by decide) (by omega)) (by decide) hv.target)
  let v := update m (b+(i.endpoint false e).val) (i.key S)
  have keep : unchangedRow b i.u m m := fun _ _ _ ↦ rfl
  have left : unchangedRow b i.u m v :=
    keep.write (.inr ⟨by omega,Nat.add_lt_add_left (i.endpoint false e).isLt _⟩) _
  have idx : v 23 = e.val := (Function.update_of_ne (by omega) _ _).trans pos
  refine ⟨_,(write false h pos).seq (write true (h.keep left) idx),
    (Function.update_of_ne (by omega) _ _).trans idx,
    left.write (.inr ⟨by omega,Nat.add_lt_add_left (i.endpoint true e).isLt _⟩) _,?_⟩
  intro x
  by_cases r : i.endpoint true e = x
  · rw [if_pos (.inr r),← r,Function.update_self]
  rw [Function.update_of_ne (by simpa [Fin.ext_iff] using Ne.symm r)]
  by_cases l : i.endpoint false e = x
  · rw [if_pos (.inl l),← l,Function.update_self]
  rw [Function.update_of_ne (by simpa [Fin.ext_iff] using Ne.symm l),if_neg (not_or.mpr ⟨l,r⟩)]

end ruralDivisions_aux_instance

namespace ruralDivisions_aux_instance

open Function (update)
open ruralDivisions_aux_expr (lit peek)
open ruralDivisions_aux_fragment (seq)
local infixl:65 " +ᵣ " => ruralDivisions_aux_expr.bin ruralDivisions_aux_alu.add

variable {i : ruralDivisions_aux_instance} {B p b : ℕ} {S : Set (Fin i.u)}
    {m v w : ℕ → ℕ}

private theorem rowInput.flags (h : i.rowInput B p b S m) :
    ∃ n, ruralDivisions_aux_effect flagRow B m (flagCost i.u i.m) n ∧
      unchangedRow b i.u m n ∧ ∀ x : Fin i.u, n (b+x.val) ≤ B ∧
      (n (b+x.val) = i.key S ↔ x ∈ ruralDivisions_aux_verts i.graph i.corners i.edgeLabels S) := by
  have := h.data.lower
  have := h.low
  have := h.space
  have := h.data.high
  let I (k : ℕ) (v : ℕ → ℕ) := unchangedRow b i.u m v ∧ ∀ x : Fin i.u,
    v (b+x.val) ≤ B ∧ (v (b+x.val) = i.key S ↔ i.memberAt S k x)
  obtain ⟨z,prep,keep,init⟩ := h.isolates
  have start : I 0 z := by
    refine ⟨keep,fun x ↦ ?_⟩
    rw [init]
    exact ⟨(i.vertexKeyBound x).trans h.data.size,by simp [memberAt]⟩
  have index {k v} (hv : I k v) (x : ℕ) : I k (update v 23 x) := by
    refine ⟨hv.1.write (.inl rfl) _,fun y ↦ ?_⟩
    rw [Function.update_of_ne (by omega)]
    exact hv.2 y
  have body (e : Fin i.m) v (hv : I e.val v) (pos : v 23 = e.val) :
      ∃ w, ruralDivisions_aux_effect flagBoth B v flagBoth.length w ∧
        w 23 = e.val ∧ I (e.val+1) w := by
    have state := h.keep hv.1
    have le : i.edgeKey e ≤ (i.u+1)^3 := ruralDivisions_aux_indexAt.bound (i.sizeLabel e) i.u
    have run {n} (yes : i.edgeKey e = i.key S → ruralDivisions_aux_effect flagPair B v
        flagPair.length n ∧ n 2 = 1) (no : i.edgeKey e ≠ i.key S → n = v) :
        ruralDivisions_aux_effect flagBoth B v flagBoth.length n :=
      ruralDivisions_aux_effect.key (by omega) state.data.data.unit state.target
        (le.trans h.data.size) h.limit (fun _ _ hi ↦ state.data.edge (by omega) pos) yes no
    by_cases hit : i.edgeKey e = i.key S
    · obtain ⟨n,both,atE,fixed,words⟩ := state.pair e pos
      have next : unchangedRow b i.u m n :=
        fun j hj out ↦ (fixed j hj out).trans (hv.1 j hj out)
      refine ⟨n,run (fun _ ↦ ⟨both,(h.keep next).data.data.unit⟩)
        (fun ne ↦ (ne hit).elim),atE,next,fun x ↦ ?_⟩
      rw [words,memberAt.succ]
      by_cases touch : i.endpoint false e = x ∨ i.endpoint true e = x
      · rw [if_pos touch]
        exact ⟨h.limit,iff_of_true rfl (.inr ⟨hit,touch⟩)⟩
      rw [if_neg touch,and_iff_right hit,or_iff_left touch]
      exact hv.2 x
    refine ⟨v,run (fun yes ↦ (hit yes).elim) (fun _ ↦ rfl),pos,hv.1,fun x ↦ ?_⟩
    rw [memberAt.succ,or_iff_left (fun h ↦ hit h.1)]
    exact hv.2 x
  obtain ⟨n,steps,same,ok⟩ := ruralDivisions_aux_effect.forEach I (by omega) (r := 6)
    (by decide) (by omega) start (fun hv ↦ ⟨(h.keep hv.1).data.data.unit,
      (h.keep hv.1).data.data.edges⟩) index body
  exact ⟨n,prep.seq steps,same,fun x ↦ ⟨(ok x).1,(ok x).2.trans (memberAt.last x)⟩⟩

end ruralDivisions_aux_instance

section

open Function (update)
open ruralDivisions_aux_expr (lit peek)
open ruralDivisions_aux_fragment (seq)

variable {a b B j x : ℕ} {m n v : ℕ → ℕ} {l r : List ℕ}

/-- Both an index entry and a vector header consist of a tag and a count. -/
private def ruralDivisions_aux_emitPair (tag reg : ℕ) :=
  seq (ruralDivisions_aux_emitWord (lit tag)) (ruralDivisions_aux_emitWord (peek (lit reg)))

private theorem ruralDivisions_aux_effect.emitPair {tag reg : ℕ}
    (one : m 2 = 1) (lo : 38 < a) (pos : m 28 = a) (le : a+2 ≤ B)
    (small : tag ≤ 4) (r : reg = 23 ∨ reg = 29) (value : m reg = x) :
    ∃ n, ruralDivisions_aux_effect (ruralDivisions_aux_emitPair tag reg) B m
      (ruralDivisions_aux_emitPair tag reg).length n ∧ ruralDivisions_aux_written a m n [tag,x] ∧
      n 23 = m 23 := by
  obtain ⟨v,l,h,c,d⟩ := ruralDivisions_aux_effect.emit (B := B) one lo pos (by omega)
    (.lit (by decide) (show tag ≤ B by omega))
  have unit := (h.keep 2 (by omega) (by decide) (by decide) (by decide)).trans one
  have atR : v reg = x := by rcases r with rfl|rfl; exact c.trans value; exact d.trans value
  have endL : v 28 = a+1 := h.cursor
  obtain ⟨n,f,g,h23,_⟩ := ruralDivisions_aux_effect.emit (B := B) unit (by omega) endL
    (by omega) (.peek (.lit (by decide) (by omega)) (by omega) atR)
  exact ⟨n,l.seq f,h.append g lo,h23.trans c⟩

end

section

open Function (update)
open ruralDivisions_aux_expr (lit peek)
open ruralDivisions_aux_fragment (seq)

private def ruralDivisions_aux_takeSet {k : ℕ} (S : Set (Fin k)) (t : ℕ) :=
  ((List.finRange k).take t).filter (fun x ↦ decide (x ∈ S))

private def ruralDivisions_aux_indexWords {k : ℕ} (l : List (Fin k)) :=
  (l.map fun x ↦ [2,x.val]).flatten

private def ruralDivisions_aux_setWords {k : ℕ} (S : Set (Fin k)) :=
  let l := ruralDivisions_aux_takeSet S k
  [4,l.length] ++ ruralDivisions_aux_indexWords l

private def ruralDivisions_aux_ifMatch (e : ruralDivisions_aux_expr) (f : ruralDivisions_aux_fragment) :=
  ruralDivisions_aux_select (lit 0) (ruralDivisions_aux_matchKey e) .empty f

private def ruralDivisions_aux_countSet (reg : ℕ) (e : ruralDivisions_aux_expr) :=
  seq (ruralDivisions_aux_assign (lit 29) (lit 0))
    (ruralDivisions_aux_forEach reg (ruralDivisions_aux_ifMatch e (ruralDivisions_aux_incr 29)))

private def ruralDivisions_aux_listSet (reg : ℕ) (e : ruralDivisions_aux_expr) :=
  ruralDivisions_aux_forEach reg (ruralDivisions_aux_ifMatch e (ruralDivisions_aux_emitPair 2 23))

private def ruralDivisions_aux_printSet (reg : ℕ) (e : ruralDivisions_aux_expr) :=
  seq (seq (ruralDivisions_aux_countSet reg e) (ruralDivisions_aux_emitPair 4 29))
    (ruralDivisions_aux_listSet reg e)

private def ruralDivisions_aux_countCost (reg : ℕ) (e : ruralDivisions_aux_expr) (k : ℕ) :=
  (ruralDivisions_aux_assign (lit 29) (lit 0)).length +
    ruralDivisions_aux_forCost reg k (ruralDivisions_aux_ifMatch e (ruralDivisions_aux_incr 29)).length

private def ruralDivisions_aux_listCost (reg : ℕ) (e : ruralDivisions_aux_expr) (k : ℕ) :=
  ruralDivisions_aux_forCost reg k (ruralDivisions_aux_ifMatch e (ruralDivisions_aux_emitPair 2 23)).length

private def ruralDivisions_aux_printCost (reg : ℕ) (e : ruralDivisions_aux_expr) (k : ℕ) :=
  ruralDivisions_aux_countCost reg e k + (ruralDivisions_aux_emitPair 4 29).length +
    ruralDivisions_aux_listCost reg e k

variable {k a B reg : ℕ} {S : Set (Fin k)} {m n : ℕ → ℕ} {e : ruralDivisions_aux_expr}

private theorem ruralDivisions_aux_takeSet.next (S : Set (Fin k)) (j : Fin k) :
    ruralDivisions_aux_takeSet S (j.val+1) =
      if j ∈ S then ruralDivisions_aux_takeSet S j.val ++ [j]
      else ruralDivisions_aux_takeSet S j.val := by
  unfold ruralDivisions_aux_takeSet
  rw [List.take_succ_eq_append_getElem (by simp),List.filter_append]
  by_cases h : j ∈ S <;> simp [h]

private theorem ruralDivisions_aux_takeSet.size (S : Set (Fin k)) (j : ℕ) :
    (ruralDivisions_aux_takeSet S j).length ≤ j :=
  (List.length_filter_le ..).trans (List.length_take_le ..)

private theorem ruralDivisions_aux_indexWords.length (l : List (Fin k)) :
    (ruralDivisions_aux_indexWords l).length = 2*l.length := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    change ([2,x.val] ++ ruralDivisions_aux_indexWords xs).length = _
    rw [List.length_append,ih]
    simp only [List.length_cons,List.length_nil]
    omega

private theorem ruralDivisions_aux_setWords.layout (S : Set (Fin k)) :
    GraphRAM.Layout (setCode S) (ruralDivisions_aux_setWords S) := by
  let l := ruralDivisions_aux_takeSet S k
  have sorted : l = S.toFinset.sort (· ≤ ·) := by
    simp only [l,ruralDivisions_aux_takeSet,List.take_of_length_le (show (List.finRange k).length ≤ k by simp)]
    apply List.SortedLT.eq_of_mem_iff _ S.toFinset.sortedLT_sort (by simp)
    exact ((List.sortedLT_finRange k).pairwise.filter _).sortedLT
  have eq : l.map (fun x ↦ [2,x.val]) = List.ofFn (fun i ↦ [2,(l.get i).val]) := by
    simpa only [List.map_ofFn,Function.comp_def] using
      (congrArg (List.map fun x : Fin k ↦ [2,x.val]) (List.ofFn_get l)).symm
  change GraphRAM.Layout (setCode S) (4 :: l.length :: (l.map (fun x ↦ [2,x.val])).flatten)
  unfold setCode
  rw [← sorted,eq]
  exact .vec (fun _ ↦ .idx _)

private theorem ruralDivisions_aux_setWords.size (S : Set (Fin k)) :
    2 ≤ (ruralDivisions_aux_setWords S).length ∧
      (ruralDivisions_aux_setWords S).length ≤ 2+2*k := by
  unfold ruralDivisions_aux_setWords
  rw [List.length_append,ruralDivisions_aux_indexWords.length]
  have := ruralDivisions_aux_takeSet.size S k
  simp only [List.length_cons,List.length_nil]
  omega

/-- The membership expression reads only the part of the table
preceding the output, plus the scan index. -/
private structure ruralDivisions_aux_selectData (B a reg : ℕ) (m : ℕ → ℕ)
    (e : ruralDivisions_aux_expr) {k : ℕ} (S : Set (Fin k)) : Prop where
  low : 38 < a
  small : k ≤ B
  regLow : reg < 7
  unit : m 2 = 1
  size : m reg = k
  test : ∀ v, ruralDivisions_aux_protected a m v → ∀ j : Fin k, v 23 = j.val →
    ∃ x, x ≤ B ∧ v 26 ≤ B ∧ (x = v 26 ↔ j ∈ S) ∧
      ∀ s, 8 ≤ s → s ≤ 10 → ruralDivisions_aux_expr.read B v s e x

private theorem ruralDivisions_aux_selectData.facts (h : ruralDivisions_aux_selectData B a reg m e S)
    (same : ruralDivisions_aux_protected a m n) : n 2 = 1 ∧ n reg = k := by
  have := h.low
  have := h.regLow
  exact ⟨(same 2 (by omega) (by decide) (by decide) (by decide)).trans h.unit,
    (same reg (by omega) (by omega) (by omega) (by omega)).trans h.size⟩

private theorem ruralDivisions_aux_selectData.count (h : ruralDivisions_aux_selectData B a reg m e S)
    (pos : m 28 = a) (room : a ≤ B) :
    ∃ n, ruralDivisions_aux_effect (ruralDivisions_aux_countSet reg e) B m
      (ruralDivisions_aux_countCost reg e k) n ∧ ruralDivisions_aux_protected a m n ∧
      n 28 = a ∧ n 29 = (ruralDivisions_aux_takeSet S k).length := by
  let I (t : ℕ) (v : ℕ → ℕ) := ruralDivisions_aux_protected a m v ∧ v 28 = a ∧
    v 29 = (ruralDivisions_aux_takeSet S t).length
  have := h.low
  have init := ruralDivisions_aux_effect.assign h.unit (.lit (by decide) (show 29 ≤ B by omega))
    (.lit (by decide) (Nat.zero_le _))
  have zero : I 0 (update m 29 0) :=
    ⟨ruralDivisions_aux_protected.refl.write (.inr (.inr (.inl rfl))) _,by simp [pos],
      by simp [ruralDivisions_aux_takeSet]⟩
  have index {t v} (hv : I t v) (x : ℕ) : I t (update v 23 x) :=
    ⟨hv.1.write (.inl rfl) _,by simp [hv.2.1],by simp [hv.2.2]⟩
  let f := ruralDivisions_aux_ifMatch e (ruralDivisions_aux_incr 29)
  have body (j : Fin k) v (hv : I j.val v) (atJ : v 23 = j.val) :
      ∃ w, ruralDivisions_aux_effect f B v f.length w ∧ w 23 = j.val ∧ I (j.val+1) w := by
    obtain ⟨x,bx,by',iff,read⟩ := h.test v hv.1 j atJ
    have one := (h.facts hv.1).1
    by_cases mem : j ∈ S
    · have le := ruralDivisions_aux_takeSet.size S j.val
      have inc := ruralDivisions_aux_effect.incr (a := 29) (B := B) one (by decide) (by omega)
        hv.2.2 ((Nat.succ_le_of_lt (le.trans_lt j.isLt)).trans h.small)
      refine ⟨_,ruralDivisions_aux_effect.key (by omega) one rfl bx by' read
        (fun _ ↦ ⟨inc,by simp [one]⟩) (fun ne ↦ (ne (iff.mpr mem)).elim),by simp [atJ],
        hv.1.write (.inr (.inr (.inl rfl))) _,by simp [hv.2.1],?_⟩
      rw [Function.update_self,ruralDivisions_aux_takeSet.next,if_pos mem,List.length_append]
      rfl
    refine ⟨v,ruralDivisions_aux_effect.key (by omega) one rfl bx by' read
      (fun eq ↦ (mem (iff.mp eq)).elim) (fun _ ↦ rfl),atJ,hv.1,hv.2.1,?_⟩
    rw [ruralDivisions_aux_takeSet.next,if_neg mem,hv.2.2]
  obtain ⟨n,run,post⟩ := ruralDivisions_aux_effect.forEach I (by omega)
    (Or.inl h.regLow) h.small zero (fun hv ↦ h.facts hv.1) index body
  exact ⟨n,init.seq run,post⟩

end

section

open ruralDivisions_aux_expr (lit peek)
open Function (update)

variable {a B k reg : ℕ} {m : ℕ → ℕ} {e : ruralDivisions_aux_expr} {S : Set (Fin k)}

private theorem ruralDivisions_aux_selectData.print (h : ruralDivisions_aux_selectData B a reg m e S)
    (pos : m 28 = a) (room : a+(2+2*k) ≤ B) :
    ∃ n, ruralDivisions_aux_effect (ruralDivisions_aux_printSet reg e) B m
      (ruralDivisions_aux_printCost reg e k) n ∧
      ruralDivisions_aux_written a m n (ruralDivisions_aux_setWords S) := by
  let L := ruralDivisions_aux_takeSet S
  let row (t : ℕ) := [4,(L k).length] ++ ruralDivisions_aux_indexWords (L t)
  let I (t : ℕ) (v : ℕ → ℕ) := ruralDivisions_aux_written a m v (row t)
  have low := h.low
  obtain ⟨z,count,keep,head,number⟩ := h.count pos (by omega)
  obtain ⟨w,header,done,_⟩ := ruralDivisions_aux_effect.emitPair (tag := 4) (reg := 29)
    (B := B) (h.facts keep).1 low head (by omega) (by decide) (.inr rfl) number
  have init : I 0 w := by
    have empty : row 0 = [4,(L k).length] := by simp [row,L,ruralDivisions_aux_indexWords,
      ruralDivisions_aux_takeSet]
    unfold I
    rw [empty]
    exact ⟨keep.trans done.keep le_rfl,done.cursor,done.cells⟩
  let f := ruralDivisions_aux_ifMatch e (ruralDivisions_aux_emitPair 2 23)
  have step (j : Fin k) v (hv : I j.val v) (atJ : v 23 = j.val) :
      ∃ n, ruralDivisions_aux_effect f B v f.length n ∧ n 23 = j.val ∧ I (j.val+1) n := by
    obtain ⟨x,bx,by',iff,read⟩ := h.test v hv.keep j atJ
    have one := (h.facts hv.keep).1
    by_cases mem : j ∈ S
    · have len : (row j.val).length ≤ 2+2*j.val := by
        unfold row
        rw [List.length_append,ruralDivisions_aux_indexWords.length]
        exact Nat.add_le_add_left (Nat.mul_le_mul_left 2 (ruralDivisions_aux_takeSet.size S j.val)) _
      have eq : row (j.val+1) = row j.val ++ [2,j.val] := by
        unfold row L
        rw [ruralDivisions_aux_takeSet.next,if_pos mem]
        simp [ruralDivisions_aux_indexWords]
      obtain ⟨n,emit,post,keep23⟩ := ruralDivisions_aux_effect.emitPair (B := B)
        (tag := 2) (reg := 23) one (by omega) hv.cursor (by omega) (by decide) (.inl rfl) atJ
      have next := hv.append post low
      refine ⟨n,ruralDivisions_aux_effect.key (by omega) one rfl bx by' read
        (fun _ ↦ ⟨emit,(h.facts next.keep).1⟩) (fun ne ↦ (ne (iff.mpr mem)).elim),
        keep23.trans atJ,?_⟩
      unfold I
      rw [eq]
      exact next
    refine ⟨v,ruralDivisions_aux_effect.key (by omega) one rfl bx by' read
      (fun eq ↦ (mem (iff.mp eq)).elim) (fun _ ↦ rfl),atJ,?_⟩
    have eq : row (j.val+1) = row j.val := by
      unfold row L
      rw [ruralDivisions_aux_takeSet.next,if_neg mem]
    unfold I
    rw [eq]
    exact hv
  obtain ⟨n,run,post⟩ := ruralDivisions_aux_effect.forEach I (by omega) (Or.inl h.regLow)
    h.small init (fun hv ↦ h.facts hv.keep) (fun hv ↦ hv.index low) step
  exact ⟨n,(count.seq header).seq run,post⟩

private theorem ruralDivisions_aux_printBound {t : ℕ} (le : k ≤ t) (pos : 0 < t) :
    ruralDivisions_aux_printCost reg e k ≤ ruralDivisions_aux_printCost reg e 1*t := by
  unfold ruralDivisions_aux_printCost ruralDivisions_aux_countCost ruralDivisions_aux_listCost
  rw [Nat.add_mul,Nat.add_mul,Nat.add_mul]
  exact Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (Nat.le_mul_of_pos_right _ pos) (ruralDivisions_aux_forBound le pos))
    (Nat.le_mul_of_pos_right _ pos)) (ruralDivisions_aux_forBound le pos)

end

namespace ruralDivisions_aux_instance

open ruralDivisions_aux_expr (lit peek)
open ruralDivisions_aux_fragment (seq)
local infixl:65 " +ᵣ " => ruralDivisions_aux_expr.bin ruralDivisions_aux_alu.add

private def readFlag := peek (peek (lit 25) +ᵣ peek (lit 23))

private def printRow := seq (seq (ruralDivisions_aux_emitWord (lit 3))
  (ruralDivisions_aux_printSet 4 readFlag)) (ruralDivisions_aux_printSet 6 edgeKeyExpr)

private def printTime (u m : ℕ) :=
  (ruralDivisions_aux_emitWord (lit 3)).length + ruralDivisions_aux_printCost 4 readFlag u +
    ruralDivisions_aux_printCost 6 edgeKeyExpr m

private def rowWords (i : ruralDivisions_aux_instance) (S : Set (Fin i.u)) :=
  [3] ++ ruralDivisions_aux_setWords (ruralDivisions_aux_verts i.graph i.corners i.edgeLabels S) ++
    ruralDivisions_aux_setWords (ruralDivisions_aux_edges i.edgeLabels S)

variable {i : ruralDivisions_aux_instance} {a B p b : ℕ} {S : Set (Fin i.u)}
    {m v : ℕ → ℕ}

private theorem rowSize (i : ruralDivisions_aux_instance) (S : Set (Fin i.u)) :
    5 ≤ (i.rowWords S).length ∧ (i.rowWords S).length ≤ 5+2*i.u+2*i.m := by
  have := ruralDivisions_aux_setWords.size (ruralDivisions_aux_verts i.graph i.corners i.edgeLabels S)
  have := ruralDivisions_aux_setWords.size (ruralDivisions_aux_edges i.edgeLabels S)
  simp only [rowWords,List.length_append,List.length_cons,List.length_nil]
  omega

private theorem rowInput.protectedData (h : i.rowInput B p b S m) (lo : b+i.u ≤ a)
    (same : ruralDivisions_aux_protected a m v) : i.rowInput B p b S v := by
  have := h.low
  have := h.data.lower
  exact ⟨h.data.keep (fun j hj live ↦ same j (by omega) (by omega) (by omega) (by omega)),
    (same 25 (by omega) (by decide) (by decide) (by decide)).trans h.start,h.low,h.space,
    (same 26 (by omega) (by decide) (by decide) (by decide)).trans h.target,h.limit⟩

private theorem rowInput.edges (h : i.rowInput B p b S m) (lo : b+i.u ≤ a) :
    ruralDivisions_aux_selectData B a 6 m edgeKeyExpr (ruralDivisions_aux_edges i.edgeLabels S) := by
  have := h.low
  have := h.data.lower
  have := h.data.high
  refine ⟨by omega,by omega,by decide,h.data.data.unit,h.data.data.edges,?_⟩
  intro v keep e pos
  have t := h.protectedData lo keep
  have size : i.edgeKey e ≤ (i.u+1)^3 := ruralDivisions_aux_indexAt.bound (i.sizeLabel e) i.u
  exact ⟨i.edgeKey e,size.trans h.data.size,t.target.symm ▸ h.limit,
    by rw [t.target,i.edgeKeyEq],fun _ _ _ ↦ t.data.edge (by omega) pos⟩

private theorem rowInput.vertices (h : i.rowInput B p b S m) (lo : b+i.u ≤ a)
    (flags : ∀ x : Fin i.u, m (b+x.val) ≤ B ∧
      (m (b+x.val) = i.key S ↔ x ∈ ruralDivisions_aux_verts i.graph i.corners i.edgeLabels S)) :
    ruralDivisions_aux_selectData B a 4 m readFlag
      (ruralDivisions_aux_verts i.graph i.corners i.edgeLabels S) := by
  have := h.low
  have := h.data.lower
  have := h.space
  refine ⟨by omega,by omega,by decide,h.data.data.unit,h.data.data.vertices,?_⟩
  intro v keep x pos
  have t := h.protectedData lo keep
  refine ⟨m (b+x.val),(flags x).1,by rw [t.target]; exact h.limit,
    by rw [t.target]; exact (flags x).2,fun s _ _ ↦ ?_⟩
  exact .peek (.plus (.peek (.lit (by omega) (by omega)) (by decide) t.start)
    (.peek (.lit (by omega) (by omega)) (by decide) pos) (by omega))
    (.inr (by omega)) (keep _ (by omega) (by omega) (by omega) (by omega))

private theorem rowInput.print (h : i.rowInput B p b S m) (lo : b+i.u ≤ a)
    (flags : ∀ x : Fin i.u, m (b+x.val) ≤ B ∧
      (m (b+x.val) = i.key S ↔ x ∈ ruralDivisions_aux_verts i.graph i.corners i.edgeLabels S))
    (pos : m 28 = a) (room : a+(5+2*i.u+2*i.m) ≤ B) :
    ∃ n, ruralDivisions_aux_effect printRow B m (printTime i.u i.m) n ∧
      ruralDivisions_aux_written a m n (i.rowWords S) := by
  have := h.low
  have := h.data.lower
  have low : 38 < a := by omega
  obtain ⟨v,tag,tagged,_,_⟩ := ruralDivisions_aux_effect.emit h.data.data.unit low pos (by omega)
    (.lit (by decide) (show 3 ≤ B by omega))
  have fv (x : Fin i.u) : v (b+x.val) = m (b+x.val) :=
    tagged.keep _ (by omega) (by omega) (by omega) (by omega)
  have hv := h.protectedData lo tagged.keep
  have hv' := hv.vertices (a := a+1) (by omega)
    (fun x ↦ by rw [fv]; exact flags x)
  obtain ⟨w,vertices,hvout⟩ := hv'.print tagged.cursor (by omega)
  have prefixOut := tagged.append hvout low
  have hw := h.protectedData lo prefixOut.keep
  have len := ruralDivisions_aux_setWords.size
    (ruralDivisions_aux_verts i.graph i.corners i.edgeLabels S)
  have space : a+([3] ++ ruralDivisions_aux_setWords
      (ruralDivisions_aux_verts i.graph i.corners i.edgeLabels S)).length+(2+2*i.m) ≤ B := by
    rw [List.length_append]
    simp only [List.length_cons,List.length_nil]
    omega
  obtain ⟨n,edges,heout⟩ := (hw.edges (a := a+([3] ++ ruralDivisions_aux_setWords (ruralDivisions_aux_verts i.graph i.corners i.edgeLabels S)).length) (by omega)).print prefixOut.cursor space
  exact ⟨n,(tag.seq vertices).seq edges,prefixOut.append heout low⟩

end ruralDivisions_aux_instance

namespace ruralDivisions_aux_instance

open Function (update)
open ruralDivisions_aux_expr (lit peek)
open ruralDivisions_aux_fragment (seq)
local infixl:65 " +ᵣ " => ruralDivisions_aux_expr.bin ruralDivisions_aux_alu.add
local infixl:70 " *ᵣ " => ruralDivisions_aux_expr.bin ruralDivisions_aux_alu.mul

/-- Each pair of output vectors needs the pair tag, the two vector headers
and at most one index per vertex and edge. -/
private def rowLimit (i : ruralDivisions_aux_instance) := 5+2*i.u+2*i.m

private def capacity (i : ruralDivisions_aux_instance) := 64*(i.u+1)*(i.m+i.u+1)

private def buffer (i : ruralDivisions_aux_instance) (p : ℕ) :=
  i.seenBase p+i.u+i.capacity

private def rows (i : ruralDivisions_aux_instance) {r : ℕ} (s : Fin r → Set (Fin i.u)) (k : ℕ) :=
  [4,r] ++ ((List.finRange r).take k).flatMap (fun j ↦ i.rowWords (s j))

variable {i : ruralDivisions_aux_instance} {B p r k a : ℕ} {s : Fin r → Set (Fin i.u)}
    {m n : ℕ → ℕ}

private theorem rows.zero : i.rows s 0 = [4,r] := by simp [rows]

private theorem rows.next (j : Fin r) :
    i.rows s (j.val+1) = i.rows s j.val ++ i.rowWords (s j) := by
  unfold rows
  rw [List.take_succ_eq_append_getElem (by simp)]
  simp

private theorem rows.size (hk : k ≤ r) :
    2+5*k ≤ (i.rows s k).length ∧ (i.rows s k).length ≤ 2+k*i.rowLimit := by
  induction k with
  | zero => rw [rows.zero]; simp
  | succ k ih =>
    obtain ⟨l,u⟩ := ih (by omega)
    let j : Fin r := ⟨k,hk⟩
    rw [show k+1 = j.val+1 by rfl,rows.next,List.length_append,Nat.succ_mul k i.rowLimit]
    have len := i.rowSize (s j)
    unfold rowLimit at *
    simp only [show j.val = k from rfl] at *
    omega

private theorem rows.layout :
    GraphRAM.Layout (flapCode (ruralDivisions_aux_group i.graph i.corners i.edgeLabels s))
      (i.rows s r) := by
  have eq : i.rows s r = 4 :: r :: (List.ofFn fun j ↦ i.rowWords (s j)).flatten := by
    have map : (List.finRange r).map (fun j ↦ i.rowWords (s j)) = List.ofFn (fun j ↦ i.rowWords (s j)) := by
      apply List.ext_getElem <;> simp
    rw [rows,List.take_of_length_le (by simp),List.flatMap_def,map]
    rfl
  rw [eq]
  exact GraphRAM.Layout.vec (f := fun j : Fin r ↦
    .pair (setCode (ruralDivisions_aux_verts i.graph i.corners i.edgeLabels (s j)))
          (setCode (ruralDivisions_aux_edges i.edgeLabels (s j))))
    (a := fun j ↦ i.rowWords (s j))
    (fun _ ↦ .pair (ruralDivisions_aux_setWords.layout _) (ruralDivisions_aux_setWords.layout _))

private theorem capacity.large (le : r ≤ 7*i.u) :
    2+r*i.rowLimit ≤ i.capacity := by
  have bound := Nat.mul_le_mul_right i.rowLimit le
  unfold capacity rowLimit at *
  nlinarith

private theorem buffer.bound (i : ruralDivisions_aux_instance) :
    i.buffer (i.counts i.u)+i.capacity ≤ (i.u+i.m+2)^19 := by
  let n := i.u+i.m+2
  have pos : 2 ≤ n := by unfold n; omega
  have base : i.seenBase (i.counts i.u) ≤ n^11 :=
    (Nat.le_add_right _ _).trans i.keySpace
  have dim : i.u ≤ n^11 := le_trans (by unfold n; omega : i.u ≤ n) (Nat.le_self_pow (by decide) _)
  have work : (i.u+1)*(i.m+i.u+1) ≤ n^11 := by
    apply le_trans _ (Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 11))
    rw [sq]
    exact Nat.mul_le_mul (by unfold n; omega) (by unfold n; omega)
  have mul := Nat.mul_le_mul_left (n^11) (Nat.pow_le_pow_left pos 8)
  change _ ≤ n^19
  rw [show 19 = 11+8 from rfl,pow_add]
  unfold buffer capacity
  rw [Nat.mul_assoc 64]
  norm_num at mul
  omega

private structure pages (i : ruralDivisions_aux_instance) (B p : ℕ) {r : ℕ}
    (s : Fin r → Set (Fin i.u)) (m : ℕ → ℕ) : Prop where
  data : i.labelData B p m
  count : r ≤ i.m+i.u
  few : r ≤ 7*i.u
  last : m 24 = i.keyStart p+r
  start : m 25 = i.seenBase p
  out : m 27 = i.buffer p
  space : i.buffer p+i.capacity ≤ B
  labels : ∀ j : Fin r, m (i.keyStart p+j.val) = i.key (s j)
  bounded : ∀ j : Fin r, i.key (s j) ≤ B

private theorem pages.low (h : i.pages B p s m) :
    49 ≤ i.keyStart p ∧ i.keyStart p+r ≤ i.seenBase p ∧
    i.seenBase p+i.u ≤ i.buffer p ∧ i.buffer p ≤ B := by
  have := h.data.lower
  have := h.count
  have := h.space
  unfold buffer seenBase keyStart at *
  omega

private theorem pages.change (h : i.pages B p s m)
    (same : ∀ j, j < i.seenBase p →
      (j < 7 ∨ j = 24 ∨ j = 25 ∨ j = 27 ∨ j = 33 ∨ j = 34 ∨ 39 ≤ j) → n j = m j) :
    i.pages B p s n := by
  obtain ⟨lo,mid,hi,top⟩ := h.low
  have start : i.keyStart p = p+i.m := rfl
  refine ⟨h.data.keep (fun j hj live ↦ same j (by omega) (by omega)),h.count,h.few,
    (same 24 (by omega) (by decide)).trans h.last,(same 25 (by omega) (by decide)).trans h.start,
    (same 27 (by omega) (by decide)).trans h.out,h.space,fun j ↦ ?_,h.bounded⟩
  rw [same _ (by omega) (by omega),h.labels]

private structure progress (i : ruralDivisions_aux_instance) (B p : ℕ) {r : ℕ}
    (s : Fin r → Set (Fin i.u)) (k : ℕ) (m : ℕ → ℕ) : Prop where
  fixed : i.pages B p s m
  pos : m 30 = i.keyStart p+k
  cursor : m 28 = i.buffer p+(i.rows s k).length
  cells : ∀ j : Fin (i.rows s k).length, m (i.buffer p+j.val) = (i.rows s k).get j

private def fetchKey := ruralDivisions_aux_assign (lit 26) (peek (peek (lit 30)))

private def nextRow :=
  seq (seq (seq fetchKey flagRow) printRow) (ruralDivisions_aux_incr 30)

private def nextRowTime (u m : ℕ) :=
  fetchKey.length + flagCost u m + printTime u m + (ruralDivisions_aux_incr 30).length

end ruralDivisions_aux_instance

namespace ruralDivisions_aux_instance

open Function (update)
open ruralDivisions_aux_expr (lit peek)
open ruralDivisions_aux_fragment (seq)
local infixl:65 " +ᵣ " => ruralDivisions_aux_expr.bin ruralDivisions_aux_alu.add
local infixl:70 " *ᵣ " => ruralDivisions_aux_expr.bin ruralDivisions_aux_alu.mul

variable {i : ruralDivisions_aux_instance} {B p r k : ℕ} {s : Fin r → Set (Fin i.u)}
    {m n : ℕ → ℕ}

private theorem progress.fetch (j : Fin r) (h : i.progress B p s j.val m) :
    ∃ n, ruralDivisions_aux_effect (fetchKey.seq flagRow) B m
        (fetchKey.length+flagCost i.u i.m) n ∧ i.progress B p s j.val n ∧
      i.rowInput B p (i.seenBase p) (s j) n ∧ ∀ x : Fin i.u, n (i.seenBase p+x.val) ≤ B ∧
      (n (i.seenBase p+x.val) = i.key (s j) ↔
        x ∈ ruralDivisions_aux_verts i.graph i.corners i.edgeLabels (s j)) := by
  obtain ⟨lo,mid,hi,top⟩ := h.fixed.low
  have atK := h.fixed.labels j
  have read := ruralDivisions_aux_effect.assign (B := B) h.fixed.data.data.unit
    (.lit (by decide) (show 26 ≤ B by omega))
    (.peek (.peek (.lit (by decide) (by omega)) (by decide) h.pos) (.inr (by omega)) atK)
  let v := update m 26 (i.key (s j))
  have pagesV : i.pages B p s v :=
    h.fixed.change fun x _ live ↦ Function.update_of_ne (by omega) _ _
  have start : i.keyStart p = p+i.m := rfl
  have row : i.rowInput B p (i.seenBase p) (s j) v :=
    ⟨pagesV.data,pagesV.start,by omega,by omega,Function.update_self ..,pagesV.bounded j⟩
  obtain ⟨w,mark,same,flags⟩ := row.flags
  have keep (x) (nx : x ≠ 23) (ny : x ≠ 26) (out : x < i.seenBase p ∨ i.seenBase p+i.u ≤ x) :
      w x = m x := (same x nx out).trans (Function.update_of_ne ny _ _)
  refine ⟨w,read.seq mark,⟨h.fixed.change (fun x hx live ↦ keep x (by omega) (by omega) (.inl hx)),
    (keep 30 (by decide) (by decide) (by omega)).trans h.pos,
    (keep 28 (by decide) (by decide) (by omega)).trans h.cursor,fun x ↦ ?_⟩,
    row.keep same,flags⟩
  exact (keep _ (by omega) (by omega) (by omega)).trans (h.cells x)

private theorem progress.advance (j : Fin r) (h : i.progress B p s j.val m) :
    ∃ n, ruralDivisions_aux_effect nextRow B m (nextRowTime i.u i.m) n ∧
      i.progress B p s (j.val+1) n := by
  obtain ⟨v,fetch,hv,row,flags⟩ := h.fetch j
  obtain ⟨lo,mid,hi,top⟩ := hv.fixed.low
  have space := hv.fixed.space
  have len := (rows.size (i := i) (s := s) j.isLt.le).2
  have step : 2+j.val*i.rowLimit+i.rowLimit ≤ i.capacity := by
    rw [Nat.add_assoc,← Nat.succ_mul]
    exact (Nat.add_le_add_left (Nat.mul_le_mul_right _ j.isLt) _).trans
      (capacity.large hv.fixed.few)
  have room : i.buffer p+(i.rows s j.val).length+i.rowLimit ≤ B := by omega
  obtain ⟨w,print,out⟩ := row.print (by omega) flags hv.cursor room
  have pagesW := hv.fixed.change (n := w) (fun x hx live ↦
    out.keep x (by omega) (by omega) (by omega) (by omega))
  have old : ruralDivisions_aux_written (i.buffer p) v v (i.rows s j.val) :=
    ⟨.refl,hv.cursor,hv.cells⟩
  have prefixOut := old.append out (by omega)
  rw [← rows.next] at prefixOut
  have atJ := (out.keep 30 (by omega) (by decide) (by decide) (by decide)).trans hv.pos
  have inc := ruralDivisions_aux_effect.incr (B := B) (a := 30) pagesW.data.data.unit
    (by decide) (by omega) atJ (by omega)
  refine ⟨_,(fetch.seq print).seq inc,pagesW.change (fun _ _ live ↦
    Function.update_of_ne (by omega) _ _),?_,by simp [prefixOut.cursor],fun x ↦ ?_⟩
  · rw [Function.update_self,Nat.add_assoc]
  rw [Function.update_of_ne (by omega),prefixOut.cells]

private def beginRows :=
  seq (seq (ruralDivisions_aux_assign (lit 30) (peek (lit 34) +ᵣ peek (lit 6)))
      (ruralDivisions_aux_assign (lit 29) (.bin .sub (peek (lit 24)) (peek (lit 30)))))
    (seq (ruralDivisions_aux_assign (lit 27) (peek (lit 25) +ᵣ peek (lit 4) +ᵣ
        lit 64 *ᵣ (peek (lit 4) +ᵣ lit 1) *ᵣ (peek (lit 6) +ᵣ peek (lit 4) +ᵣ lit 1)))
      (ruralDivisions_aux_assign (lit 28) (peek (lit 27))))

private def startRows := seq beginRows (ruralDivisions_aux_emitPair 4 29)

private def writePages := seq startRows (ruralDivisions_aux_whileLT 30 24 nextRow)

private def showPages := seq writePages ruralDivisions_aux_ship

private theorem keyStore.beginRows (h : i.keyStore B p r i.usedKeys m)
    (room : i.buffer p+i.capacity ≤ B) (few : r ≤ 7*i.u)
    (safe : ∀ j, m j ≤ B) (labels : ∀ j : Fin r, m (i.keyStart p+j.val) = i.key (s j)) :
    ∃ n, ruralDivisions_aux_effect ruralDivisions_aux_instance.beginRows B m
        ruralDivisions_aux_instance.beginRows.length n ∧ i.pages B p s n ∧
      n 28 = i.buffer p ∧ n 29 = r ∧ n 30 = i.keyStart p := by
  have lo := h.data.lower
  have cnt := h.size
  have start : i.keyStart p = p+i.m := rfl
  have mid : i.seenBase p = i.keyStart p+i.m+i.u := rfl
  have top : i.buffer p = i.seenBase p+i.u+i.capacity := rfl
  let x := update m 30 (i.keyStart p)
  let y := update x 29 r
  let z := update y 27 (i.buffer p)
  let n := update z 28 (i.buffer p)
  have one : m 2 = 1 := h.data.data.unit
  have a := ruralDivisions_aux_effect.assign (B := B) one (.lit (by decide) (show 30 ≤ B by omega))
    (.plus (.peek (.lit (by decide) (by omega)) (by decide) h.data.base)
      (.peek (.lit (by decide) (by omega)) (by decide) h.data.data.edges) h.data.high)
  have b := ruralDivisions_aux_effect.assign (B := B) (show x 2 = 1 by simp [x,one])
    (.lit (by decide) (show 29 ≤ B by omega))
    (.minus (.peek (.lit (by decide) (by omega)) (by decide) (show x 24 = i.keyStart p+r by simp [x,h.ptr]))
      (.peek (.lit (by decide) (by omega)) (by decide) (show x 30 = i.keyStart p from Function.update_self ..))
      (by omega))
  rw [Nat.add_sub_cancel_left] at b
  have u : y 4 = i.u := by simp [y,x,h.data.data.vertices]
  have e : y 6 = i.m := by simp [y,x,h.data.data.edges]
  have size : 64*(i.u+1)*(i.m+i.u+1) ≤ B := by change i.capacity ≤ B; omega
  have part := (Nat.le_mul_of_pos_right (64*(i.u+1)) (by omega : 0 < i.m+i.u+1)).trans size
  have c := ruralDivisions_aux_effect.assign (B := B) (show y 2 = 1 by simp [y,x,one])
    (.lit (by decide) (show 27 ≤ B by omega))
    (.plus (.plus (.peek (.lit (by decide) (by omega)) (by decide) (show y 25 = i.seenBase p by
        simp [y,x,h.start]))
      (.peek (.lit (by decide) (by omega)) (by decide) u) (by omega))
      (.times (.times (.lit (by decide) (show 64 ≤ B by omega))
        (.plus (.peek (.lit (by decide) (by omega)) (by decide) u)
          (.lit (by decide) (show 1 ≤ B by omega)) (by omega)) part)
        (.plus (.plus (.peek (.lit (by decide) (by omega)) (by decide) e)
          (.peek (.lit (by decide) (by omega)) (by decide) u) (by omega))
          (.lit (by decide) (show 1 ≤ B by omega)) (by omega)) size)
      (show i.buffer p ≤ B by omega))
  have d := ruralDivisions_aux_effect.assign (B := B) (show z 2 = 1 by simp [z,y,x,one])
    (.lit (by decide) (show 28 ≤ B by omega))
    (.peek (.lit (by decide) (by omega)) (by decide)
      (show z 27 = i.buffer p from Function.update_self ..))
  have keep (j) (hj : j < 27 ∨ 30 < j) : n j = m j := by
    simp [n,z,y,x,show j ≠ 27 by omega,show j ≠ 28 by omega,show j ≠ 29 by omega,
      show j ≠ 30 by omega]
  refine ⟨n,(a.seq b).seq (c.seq d),⟨h.data.keep (fun j _ live ↦ keep j (by omega)),cnt,few,
    (keep 24 (by decide)).trans h.ptr,(keep 25 (by decide)).trans h.start,by simp [n,z],room,
    fun j ↦ (keep _ (by omega)).trans (labels j),fun j ↦ ?_⟩,Function.update_self ..,
    by simp [n,z,y],by simp [n,z,y,x]⟩
  rw [← labels]
  exact safe _

end ruralDivisions_aux_instance

namespace ruralDivisions_aux_instance

open ruralDivisions_aux_expr (lit peek)

variable {i : ruralDivisions_aux_instance} {B p r : ℕ} {s : Fin r → Set (Fin i.u)}
    {m : ℕ → ℕ}

private def pagesTime (u m r : ℕ) :=
  startRows.length + ruralDivisions_aux_selectTime (peek (lit 30)) (peek (lit 24))
    (r*(nextRowTime u m+1))

private theorem keyStore.writePages (h : i.keyStore B p r i.usedKeys m)
    (room : i.buffer p+i.capacity ≤ B) (few : r ≤ 7*i.u)
    (safe : ∀ j, m j ≤ B) (labels : ∀ j : Fin r, m (i.keyStart p+j.val) = i.key (s j)) :
    ∃ n, ruralDivisions_aux_effect ruralDivisions_aux_instance.writePages B m
      (pagesTime i.u i.m r) n ∧ i.progress B p s r n := by
  obtain ⟨v,prep,hv,cursor,count,start⟩ := h.beginRows room few safe labels
  obtain ⟨lo,mid,hi,top⟩ := hv.low
  have cap := capacity.large few
  obtain ⟨w,header,out,_⟩ := ruralDivisions_aux_effect.emitPair (B := B) (tag := 4)
    (reg := 29) hv.data.data.unit (by omega) cursor (by omega) (by decide) (.inr rfl) count
  have first : i.progress B p s 0 w := by
    refine ⟨hv.change (fun j hj live ↦ out.keep j (by omega) (by omega) (by omega) (by omega)),
      (out.keep 30 (by omega) (by decide) (by decide) (by decide)).trans start,?_,?_⟩
    · rw [rows.zero]; exact out.cursor
    rw [rows.zero]; exact out.cells
  have test (k : ℕ) (_ : k ≤ r) (w) (hw : i.progress B p s k w) :
      w 30 < w 24 ↔ k < r := by rw [hw.pos,hw.fixed.last,Nat.add_lt_add_iff_left]
  obtain ⟨n,run,done⟩ := ruralDivisions_aux_effect.whileLT (a := nextRow) (x := 30) (y := 24)
    (d := nextRowTime i.u i.m) (I := i.progress B p s) (B := B) (by decide)
    (by decide) (by omega) (by omega) first.fixed.data.data.unit r first test
    (fun k hk _ hw ↦ progress.advance ⟨k,hk⟩ hw)
  exact ⟨n,(prep.seq header).seq run,done⟩

private theorem nextRowBound (u m : ℕ) :
    nextRowTime u m+1 ≤ (nextRowTime 1 1+1)*(m+u+1) := by
  let n := m+u+1
  have pos : 0 < n := by unfold n; omega
  have c (a) : a ≤ a*n := Nat.le_mul_of_pos_right _ pos
  have add {x y a b : ℕ} (l : x ≤ a*n) (r : y ≤ b*n) : x+y ≤ (a+b)*n := by
    rw [Nat.add_mul]; exact Nat.add_le_add l r
  have flags : flagCost u m ≤ flagCost 1 1*n :=
    add (ruralDivisions_aux_forBound (by unfold n; omega) pos)
      (ruralDivisions_aux_forBound (by unfold n; omega) pos)
  have print : printTime u m ≤ printTime 1 1*n :=
    add (add (c _) (ruralDivisions_aux_printBound (by unfold n; omega) pos))
      (ruralDivisions_aux_printBound (by unfold n; omega) pos)
  exact add (add (add (add (c _) flags) print) (c _)) (c _)

private def pageCost := pagesTime 1 1 7 + (5*64+13)

private theorem pagesTime.bound (u m r l : ℕ) (few : r ≤ 7*u)
    (short : l ≤ 64*(u+1)*(m+u+1)) :
    pagesTime u m r + (5*l+13) ≤ pageCost*(u+1)*(m+u+1) := by
  let n := (u+1)*(m+u+1)
  have pos : 0 < n := by unfold n; positivity
  have c (a) : a ≤ a*n := Nat.le_mul_of_pos_right _ pos
  have add {x y a b : ℕ} (l : x ≤ a*n) (r : y ≤ b*n) : x+y ≤ (a+b)*n := by
    rw [Nat.add_mul]; exact Nat.add_le_add l r
  have rows : r*(nextRowTime u m+1) ≤ 7*(nextRowTime 1 1+1)*n := by
    apply (Nat.mul_le_mul (few.trans (Nat.mul_le_mul_left 7 (Nat.le_succ _)))
      (nextRowBound u m)).trans
    unfold n
    rw [Nat.mul_mul_mul_comm 7 (u+1)]
  have last : 5*l ≤ 5*64*n := by
    rw [Nat.mul_assoc]
    apply Nat.mul_le_mul_left
    unfold n
    rwa [← Nat.mul_assoc]
  rw [Nat.mul_assoc pageCost]
  exact add (add (c _) (add (c _) (add (c _) (add rows (c _))))) (add last (c _))

/-- Graph Minors XIII (8.6). Emit a pair of increasing lists per key.
The count bound on the negative branch permits a full scan per key. -/
theorem display : displayProgram := by
  refine ⟨showPages,pageCost,19,?_⟩
  intro i B cap m safe r table few s rural labels
  have room := (buffer.bound i).trans cap
  obtain ⟨w,prepare,done⟩ := table.writePages room few safe labels
  obtain ⟨n,run,bound,same⟩ := prepare m safe (fun _ _ ↦ rfl)
  have hr : 0 < r := by
    obtain ⟨j,_⟩ := Set.mem_iUnion.mp (rural.2.choose 0)
    exact Nat.zero_lt_of_lt (show j.val < r from j.isLt)
  obtain ⟨l,u⟩ := rows.size (i := i) (s := s) (le_refl r)
  have short := u.trans (capacity.large few)
  have long : 5 ≤ (i.rows s r).length := by omega
  have sep : (i.rows s r).length < i.buffer (i.counts i.u) := by
    obtain ⟨lo,mid,_,_⟩ := done.fixed.low
    unfold buffer
    omega
  have large : 38 < i.buffer (i.counts i.u) := by
    obtain ⟨lo,mid,hi,_⟩ := done.fixed.low
    omega
  obtain ⟨v,ship,output⟩ := ruralDivisions_aux_shipRun bound
    ((same 2 (by decide)).symm.trans done.fixed.data.data.unit)
    ((same 27 (by decide)).symm.trans done.fixed.out)
    ((same 28 (by decide)).symm.trans done.cursor) sep long
    (fun j ↦ (same _ (.inr (by omega))).symm.trans (done.cells j))
  exact ⟨v,i.rows s r,(run.seq ship).mono (pagesTime.bound _ _ _ _ few short),
    rows.layout,long,short,output⟩

end ruralDivisions_aux_instance

end Disk
end GroupOptimization.DeltaModularIP
end
