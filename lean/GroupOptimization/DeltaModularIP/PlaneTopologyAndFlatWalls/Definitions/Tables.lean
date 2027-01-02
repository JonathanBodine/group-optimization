import GroupOptimization.DeltaModularIP.PlaneTopologyAndFlatWalls.Definitions.Instance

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

/-- A decoder consumes one object and returns the unconsumed suffix.
Its input consists solely of the flat array and the index unit. -/
def ruralDivisions_aux_parse (R : Value → Prop) :=
  ∀ {Ω : Type} {G : ruralDivisions_aux_env Ω} {x : Ω → Value} {l r : Ω → List ℕ},
    ruralDivisions_aux_P G (fun _ ↦ .idx 1) → (∀ i, R (x i)) →
    (∀ i, GraphRAM.Layout (x i) (l i)) →
    ruralDivisions_aux_P G (fun i ↦ ruralDivisions_aux_tape (l i ++ r i)) →
    ruralDivisions_aux_P G x ∧ ruralDivisions_aux_P G (fun i ↦ ruralDivisions_aux_tape (r i))

def ruralDivisions_aux_isIndex (x : Value) := ∃ n, x = .idx n

def ruralDivisions_aux_isPair (R S : Value → Prop) (v : Value) :=
  ∃ x y, v = .pair x y ∧ R x ∧ S y

def ruralDivisions_aux_isVector (R : Value → Prop) (v : Value) :=
  ∃ (n : ℕ) (f : Fin n → Value), v = .vec n f ∧ ∀ j, R (f j)

theorem ruralDivisions_aux_parse.index : ruralDivisions_aux_parse ruralDivisions_aux_isIndex := by
  intro Ω G x l r one shape layout data
  choose n eq using shape
  have h (i) : l i = [2,n i] := by
    have m := layout i
    rw [eq] at m
    exact ruralDivisions_aux_uniqueLayout m (.idx _)
  simp only [h,List.cons_append,List.nil_append] at data
  obtain ⟨value,tail⟩ := one.readFirst (one.readFirst data).2
  exact ⟨value.congr fun i ↦ (eq i).symm,tail⟩

theorem ruralDivisions_aux_parse.pair {R S : Value → Prop}
    (left : ruralDivisions_aux_parse R) (right : ruralDivisions_aux_parse S) :
    ruralDivisions_aux_parse (ruralDivisions_aux_isPair R S) := by
  intro Ω G v l r one shape layout data
  choose x y eq goodX goodY using shape
  have split (i) : ∃ a b, GraphRAM.Layout (x i) a ∧ GraphRAM.Layout (y i) b ∧
      l i = 3 :: (a ++ b) := by
    have h := layout i
    rw [eq] at h
    generalize l i = z at h ⊢
    cases h with | pair ha hb => exact ⟨_,_,ha,hb,rfl⟩
  choose a b ha hb len using split
  simp only [len,List.cons_append,List.append_assoc] at data
  obtain ⟨first,rest⟩ := left (r := fun i ↦ b i ++ r i) one goodX ha (one.readFirst data).2
  obtain ⟨second,tail⟩ := right one goodY hb rest
  exact ⟨(first.pair second).congr fun i ↦ (eq i).symm,tail⟩

section

variable {Ω : Type} {G : ruralDivisions_aux_env Ω} {n k : Ω → ℕ}
    {v : ∀ i, Fin (n i) → Value} {rows : ∀ i, Fin (n i) → List ℕ} {r : Ω → List ℕ}
    {R : Value → Prop}

private theorem ruralDivisions_aux_dropRow {m : ℕ} (f : Fin m → List ℕ) (t : List ℕ) (j : Fin m) :
    ((List.ofFn f).drop j.val).flatten ++ t =
      f j ++ (((List.ofFn f).drop (j.val+1)).flatten ++ t) := by
  rw [List.drop_eq_getElem_cons (by simp)]
  simp [List.append_assoc]

private theorem ruralDivisions_aux_parse.skip (item : ruralDivisions_aux_parse R)
    (one : ruralDivisions_aux_P G (fun _ ↦ .idx 1))
    (good : ∀ i j, R (v i j)) (valid : ∀ i j, GraphRAM.Layout (v i j) (rows i j))
    (data : ruralDivisions_aux_P G (fun i ↦ ruralDivisions_aux_tape ((List.ofFn (rows i)).flatten ++ r i)))
    (amount : ruralDivisions_aux_P G (fun i ↦ .idx (k i))) (bound : ∀ i, k i ≤ n i) :
    ruralDivisions_aux_P G (fun i ↦ ruralDivisions_aux_tape
      (((List.ofFn (rows i)).drop (k i)).flatten ++ r i)) := by
  let suffix i d := ((List.ofFn (rows i)).drop d).flatten ++ r i
  apply amount.loop (a := fun i d ↦ ruralDivisions_aux_tape (suffix i d))
    (by simpa [suffix] using data)
  · apply (data.size.pull Sigma.fst).mono
    intro j
    have h := ruralDivisions_aux_tapePart ((List.ofFn (rows j.1)).take j.2.val).flatten
      (suffix j.1 j.2.val) []
    simpa only [suffix,List.append_nil,← List.append_assoc,← List.flatten_append,
      List.take_append_drop] using h
  intro H lift _ input
  let pos (j : Steps k) : Fin (n j.1) := ⟨j.2.val,lt_of_lt_of_le j.2.isLt (bound _)⟩
  exact (item (r := fun j ↦ suffix j.1 (j.2.val+1)) (one.pull lift)
    (fun j ↦ good _ (pos j)) (fun j ↦ valid _ (pos j))
    (input.congr fun j ↦ congrArg _ (ruralDivisions_aux_dropRow _ _ (pos j)))).2

end

theorem ruralDivisions_aux_parse.vec {R : Value → Prop} (item : ruralDivisions_aux_parse R) :
    ruralDivisions_aux_parse (ruralDivisions_aux_isVector R) := by
  intro Ω G x l r one shape layout data
  choose n v eq good using shape
  have read (i) : ∃ rows : Fin (n i) → List ℕ, (∀ j, GraphRAM.Layout (v i j) (rows j)) ∧
      l i = 4 :: n i :: (List.ofFn rows).flatten := by
    have h := layout i
    rw [eq] at h
    generalize l i = z at h ⊢
    cases h with | vec h => exact ⟨_,h,rfl⟩
  choose rows valid len using read
  simp only [len,List.cons_append] at data
  obtain ⟨size,rest⟩ := one.readFirst (one.readFirst data).2
  have tail := item.skip one good valid rest size (fun _ ↦ le_rfl)
  refine ⟨?_,tail.congr fun i ↦ by simp [List.drop_eq_nil_of_le (show (List.ofFn (rows i)).length ≤ n i by simp)]⟩
  rw [funext eq]
  apply size.tab
  intro H l idx
  have partialRows := item.skip (r := fun i ↦ r i.1) (one.pull l)
    (fun i ↦ good i.1) (fun i ↦ valid i.1) (rest.pull l) idx (fun i ↦ i.2.isLt.le)
  exact (item (r := fun i ↦ ((List.ofFn (rows i.1)).drop (i.2.val+1)).flatten ++ r i.1)
    (one.pull l) (fun i ↦ good i.1 i.2) (fun i ↦ valid i.1 i.2)
    (partialRows.congr fun i ↦ congrArg _ (ruralDivisions_aux_dropRow _ _ i.2))).1

section

open GroupSFM.Machine (Small)

private def ruralDivisions_aux_entryCost (x : Value) : Cost :=
  Cost.pair ((Cost.step (start x) localUnits).join
    (Cost.step localUnits (.idx 1))) (Cost.step (start x) x) (.idx 1) x

private theorem ruralDivisions_aux_entry {p : Program} {x y : Value} {t : Cost} {n : ℕ}
    (run : p.Exec (.pair (.idx 1) x) t y) (ops : Operations p (.pair (.idx 1) x) n y) :
    (graphProgram p).Exec (start x) ((ruralDivisions_aux_entryCost x).join t) y ∧
      Operations (graphProgram p) (start x) (4+n) y := by
  exact ⟨.comp (.pair (.comp (.code (.rational (.prim rfl))) (.code (.rational (.prim rfl))))
    (.code (.rational (.prim rfl)))) run,
    .comp (.pair (.comp (.prim rfl) (.prim rfl)) (.prim rfl)) ops⟩

private theorem ruralDivisions_aux_entryTime {Ω : Type} {N : Ω → ℕ} {x : Ω → Value}
    (w : Time N (fun i ↦ (x i).words)) :
    Time N (fun i ↦ (ruralDivisions_aux_entryCost (x i)).time) := by
  simp only [ruralDivisions_aux_entryCost,Cost.pair,Cost.formPair,Cost.join,Cost.step,start,
    localUnits,Value.words]
  repeat' first | exact w | exact Small.const _ | apply Small.pow _ 2 | apply Small.add

theorem ruralDivisions_aux_P.power {Ω : Type} {G : ruralDivisions_aux_env Ω} {n : Ω → ℕ}
    (one : ruralDivisions_aux_P G (fun _ ↦ .idx 1))
    (data : ruralDivisions_aux_P G (fun i ↦ .idx (n i))) (k : ℕ) :
    ruralDivisions_aux_P G (fun i ↦ .idx ((n i)^k)) := by
  induction k with
  | zero => simpa using one
  | succ k ih => exact (ih.mul data).congr fun i ↦ by rw [pow_succ]

/-- An upper bound on the cells may be enlarged without changing the
history, its length, or its decoded answer. -/
theorem ruralDivisions_aux_larger {code : List GraphRAM.Instruction}
    {a b c : ℕ} {x y : Value} (h : GraphRAM.Exec code a b x y) (le : b ≤ c) :
    GraphRAM.Exec code a c x y := by
  obtain ⟨src,dst,t,pc,mem,l,r,ht,hp,initial,steps,stop,range,out⟩ := h
  exact ⟨src,dst,t,pc,mem,l,r,ht,hp,initial,steps,stop,
    fun i hi j ↦ (range i hi j).trans le,out⟩

theorem ruralDivisions_aux_launchRAM {Ω : Type} {u m : Ω → ℕ}
    {input out : Ω → Value} {c b : ℕ} {code : List GraphRAM.Instruction}
    (words : Time (fun i ↦ u i+m i) (fun i ↦ (input i).words))
    (ram : ∀ i, GraphRAM.Exec code (c * (u i+1) * (m i+u i+1)) ((u i+m i+2)^b) (input i) (out i))
    (program : ∀ G : ruralDivisions_aux_env Ω,
      ruralDivisions_aux_P G (fun _ ↦ .idx 1) → ruralDivisions_aux_P G input →
      ruralDivisions_aux_P G out) :
    ∃ q d e, ∀ i, graphRun q code c d e (u i) (m i) (input i) (fun x ↦ x = out i) := by
  let G : ruralDivisions_aux_env Ω := ⟨fun i ↦ u i+m i,fun i ↦ .pair (.idx 1) (input i),
    ((Small.const 2).add words).add (.const 1),fun i ↦ ⟨_,_,rfl⟩⟩
  have src : ruralDivisions_aux_P G (fun i ↦ .pair (.idx 1) (input i)) :=
    (localSource G).poly
  obtain ⟨_,q,t,_,time,growth,exec⟩ := program G src.fst src.snd
  let cost i := (ruralDivisions_aux_entryCost (input i)).join (t i)
  have total : Time G.N (fun i ↦ (cost i).time) :=
    ((ruralDivisions_aux_entryTime words).add time).add (.const 1)
  have bits : Small G.N (fun i B ↦ (start (input i)).width ≤ B) (fun i ↦ (cost i).bits) := by
    apply ((growth rfl).of_time.add (Small.budget (x := fun i ↦ (start (input i)).width)
      (fun _ _ h ↦ h))).mono
    intro i
    simp only [G,cost,ruralDivisions_aux_entryCost,Cost.pair,Cost.join,Cost.step,
      Cost.formPair,start,localUnits,Value.width]
    omega
  obtain ⟨d,bound⟩ := total.bound
  obtain ⟨e,w⟩ := bits
  refine ⟨q,max d b,e,fun i ↦ ?_⟩
  obtain ⟨run,calls,_,op,_⟩ := exec i
  obtain ⟨run',op'⟩ := ruralDivisions_aux_entry run op
  have limit : (cost i).time ≤ (u i+m i+2)^max d b :=
    (bound i).trans (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
  exact ⟨cost i,out i,run',by simp [cost,ruralDivisions_aux_entryCost,Cost.pair,Cost.join,
    Cost.step,calls],limit,w i _ le_rfl,
    ⟨_,op',(ruralDivisions_aux_opTime op' run').1.trans limit⟩,
    ruralDivisions_aux_larger (ram i) (Nat.pow_le_pow_right (by omega) (le_max_right _ _)),rfl⟩

end

section

open GroupSFM.Machine (Small)

def ruralDivisions_aux_packet :=
  ruralDivisions_aux_isPair (ruralDivisions_aux_isVector ruralDivisions_aux_isIndex)
    (ruralDivisions_aux_isVector ruralDivisions_aux_isIndex)

theorem ruralDivisions_aux_packetParser : ruralDivisions_aux_parse ruralDivisions_aux_packet :=
  ruralDivisions_aux_parse.pair ruralDivisions_aux_parse.index.vec ruralDivisions_aux_parse.index.vec

variable {G : ruralDivisions_aux_env ruralDivisions_aux_instance}
    {out : ruralDivisions_aux_instance → Value}

theorem ruralDivisions_aux_P.societyInput
    (one : ruralDivisions_aux_P G (fun _ ↦ .idx 1))
    (data : ruralDivisions_aux_P G ruralDivisions_aux_instance.input) :
    ruralDivisions_aux_encoded G ruralDivisions_aux_instance.input := by
  unfold ruralDivisions_aux_instance.input ruralDivisions_aux_input graphCode at data ⊢
  refine ruralDivisions_aux_encoded.pair ((one.encodeIndex data.fst.fst).pair ?_ one) ?_ one
  · apply one.encodeVector data.fst.snd.len
    intro W k j
    have p := (data.fst.snd.pull k).get (j := fun i ↦ i.2) j
    exact ((one.pull k).encodeIndex p.fst).pair ((one.pull k).encodeIndex p.snd) (one.pull k)
  apply one.encodeVector data.snd.len
  intro W k j
  exact (one.pull k).encodeIndex ((data.snd.pull k).get (j := fun i ↦ i.2) j)

theorem ruralDivisions_aux_parse.decode {Ω : Type} {H : ruralDivisions_aux_env Ω}
    {R : Value → Prop} {x : Ω → Value} {l : Ω → List ℕ} (parse : ruralDivisions_aux_parse R)
    (one : ruralDivisions_aux_P H (fun _ ↦ .idx 1))
    (shape : ∀ i, R (x i)) (layout : ∀ i, GraphRAM.Layout (x i) (l i))
    (tape : ruralDivisions_aux_P H (fun i ↦ ruralDivisions_aux_tape (l i))) :
    ruralDivisions_aux_P H x :=
  (parse (r := fun _ ↦ []) one shape layout (by simpa using tape)).1

end

section

open GraphRAM

/-- A bounded piece of an instruction history. The caller provides the
initial bound. Each instruction establishes it again for the next memory. -/
inductive ruralDivisions_aux_cpuHistory (code : List Instruction) (B : ℕ) :
    ℕ → (ℕ → ℕ) → ℕ → ℕ → (ℕ → ℕ) → Prop
  | done {p m} : ruralDivisions_aux_cpuHistory code B p m 0 p m
  | next {p m t q n op r w} (read : code[p]? = some op) (act : step p m op = (r,w))
      (bound : ∀ j, w j ≤ B) (tail : ruralDivisions_aux_cpuHistory code B r w t q n) :
      ruralDivisions_aux_cpuHistory code B p m (t+1) q n

variable {code : List Instruction} {B p q r t u : ℕ} {m n w : ℕ → ℕ}

theorem ruralDivisions_aux_cpuHistory.append
    (h : ruralDivisions_aux_cpuHistory code B p m t q n)
    (k : ruralDivisions_aux_cpuHistory code B q n u r w) :
    ruralDivisions_aux_cpuHistory code B p m (t+u) r w := by
  induction h with
  | done => simpa using k
  | next a b c _ ih => rw [Nat.succ_add]; exact .next a b c (ih k)

theorem ruralDivisions_aux_cpuHistory.states
    (h : ruralDivisions_aux_cpuHistory code B p m t q n) (init : ∀ j, m j ≤ B) :
    ∃ (pc : ℕ → ℕ) (mem : ℕ → ℕ → ℕ), pc 0 = p ∧ mem 0 = m ∧
      (∀ i < t, ∃ op, code[pc i]? = some op ∧ step (pc i) (mem i) op = (pc (i+1), mem (i+1))) ∧
      (∀ i ≤ t, ∀ j, mem i j ≤ B) ∧ pc t = q ∧ mem t = n := by
  induction h with
  | done => exact ⟨fun _ ↦ _,fun _ ↦ _,rfl,rfl,fun _ h ↦ (Nat.not_lt_zero _ h).elim,
      fun _ _ ↦ init,rfl,rfl⟩
  | @next p m t q n op r w read act bound tail ih =>
    obtain ⟨a,f,ap,fm,run,ok,endP,endM⟩ := ih bound
    refine ⟨fun i ↦ Nat.casesOn i p a,fun i ↦ Nat.casesOn i m f,rfl,rfl,?_,?_,endP,endM⟩
    · rintro (_|i) hi
      · exact ⟨op,read,by change step p m op = (a 0,f 0); rw [ap,fm,act]⟩
      exact run i (Nat.lt_of_succ_lt_succ hi)
    rintro (_|i) hi
    · exact init
    exact ok i (Nat.le_of_succ_le_succ hi)

/-- Relative blocks use absolute branch targets only after placement. -/
structure ruralDivisions_aux_fragment where
  length : ℕ
  place : ℕ → List Instruction
  size : ∀ p, (place p).length = length

def ruralDivisions_aux_contains (code : List Instruction) (p : ℕ) (l : List Instruction) :=
  ∀ i op, l[i]? = some op → code[p+i]? = some op

theorem ruralDivisions_aux_contains.split {a b : List Instruction}
    (h : ruralDivisions_aux_contains code p (a++b)) :
    ruralDivisions_aux_contains code p a ∧ ruralDivisions_aux_contains code (p+a.length) b := by
  constructor
  · intro i op hi
    apply h
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hi).choose]
    exact hi
  intro i op hi
  rw [Nat.add_assoc]
  apply h
  rw [List.getElem?_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left]
  exact hi

theorem ruralDivisions_aux_contains.head {op : Instruction} {a : List Instruction}
    (h : ruralDivisions_aux_contains code p (op::a)) :
    code[p]? = some op ∧ ruralDivisions_aux_contains code (p+1) a := by
  refine ⟨h 0 _ rfl,?_⟩
  intro i ins hi
  rw [Nat.add_assoc,Nat.add_comm 1]
  exact h (i+1) ins hi

def ruralDivisions_aux_fragment.seq (a b : ruralDivisions_aux_fragment) :
    ruralDivisions_aux_fragment where
  length := a.length + b.length
  place p := a.place p ++ b.place (p+a.length)
  size p := by rw [List.length_append,a.size,b.size]

def ruralDivisions_aux_fragment.atom (op : Instruction) : ruralDivisions_aux_fragment :=
  ⟨1,fun _ ↦ [op],fun _ ↦ rfl⟩

def ruralDivisions_aux_fragment.empty : ruralDivisions_aux_fragment :=
  ⟨0,fun _ ↦ [],fun _ ↦ rfl⟩

def ruralDivisions_aux_runs (a : ruralDivisions_aux_fragment) (B : ℕ)
    (m : ℕ → ℕ) (t : ℕ) (n : ℕ → ℕ) : Prop :=
  ∀ code p, ruralDivisions_aux_contains code p (a.place p) →
    ∃ k ≤ t, ruralDivisions_aux_cpuHistory code B p m k (p+a.length) n

variable {a b : ruralDivisions_aux_fragment}

theorem ruralDivisions_aux_runs.mono (h : ruralDivisions_aux_runs a B m t n) (le : t ≤ u) :
    ruralDivisions_aux_runs a B m u n := by
  intro code p fit
  obtain ⟨k,hk,run⟩ := h code p fit
  exact ⟨k,hk.trans le,run⟩

theorem ruralDivisions_aux_runs.seq (h : ruralDivisions_aux_runs a B m t n)
    (g : ruralDivisions_aux_runs b B n u w) :
    ruralDivisions_aux_runs (a.seq b) B m (t+u) w := by
  intro code p fit
  obtain ⟨l,r⟩ := ruralDivisions_aux_contains.split
    (a := a.place p) (b := b.place (p+a.length)) fit
  rw [a.size] at r
  obtain ⟨i,hi,x⟩ := h code p l
  obtain ⟨j,hj,y⟩ := g code _ r
  refine ⟨i+j,Nat.add_le_add hi hj,?_⟩
  change ruralDivisions_aux_cpuHistory code B p m (i+j) (p+(a.length+b.length)) w
  rw [← Nat.add_assoc]
  exact x.append y

theorem ruralDivisions_aux_runs.empty :
    ruralDivisions_aux_runs .empty B m 0 m :=
  fun _ _ _ ↦ ⟨0,le_rfl,.done⟩

theorem ruralDivisions_aux_runs.atom {op : Instruction}
    (act : ∀ i, step i m op = (i+1,n)) (bound : ∀ j, n j ≤ B) :
    ruralDivisions_aux_runs (.atom op) B m 1 n := by
  intro code p fit
  exact ⟨1,le_rfl,.next (fit 0 op rfl) (act _) bound .done⟩

theorem ruralDivisions_aux_runs.exec {input out : Value} {src dst : List ℕ}
    (h : ruralDivisions_aux_runs a B m t n) (l : GraphRAM.Layout input src) (r : GraphRAM.Layout out dst)
    (initial : ∀ j, m j = ((src.length :: src)[j]?).getD 0) (bound : ∀ j, m j ≤ B)
    (len : n 0 = dst.length) (letters : ∀ j : Fin dst.length, n (j.val+1) = dst.get j) :
    GraphRAM.Exec (a.place 0) t B input out := by
  obtain ⟨k,hk,run⟩ := h (a.place 0) 0 (by intro i op eq; rwa [Nat.zero_add])
  obtain ⟨pc,mem,start,first,steps,safe,stop,last⟩ := run.states bound
  refine ⟨src,dst,k,pc,mem,l,r,hk,start,by rw [first]; exact initial,steps,?_,safe,?_⟩
  · rw [stop,a.size,Nat.zero_add]
  rw [last]
  exact ⟨len,letters⟩

end

section

open GraphRAM

variable {B x y t u : ℕ} {m n : ℕ → ℕ} {a : ruralDivisions_aux_fragment}

/-- A forward comparison either skips a block or enters it. -/
def ruralDivisions_aux_fragment.unlessLT (x y : ℕ) (a : ruralDivisions_aux_fragment) :
    ruralDivisions_aux_fragment where
  length := 1 + a.length
  place p := .branchLT x y (p+(1+a.length)) :: a.place (p+1)
  size p := by simp [a.size,Nat.add_comm]

theorem ruralDivisions_aux_runs.skip (bound : ∀ j, m j ≤ B) (test : m x < m y) :
    ruralDivisions_aux_runs (.unlessLT x y a) B m 1 m := by
  intro code p fit
  change ruralDivisions_aux_contains code p
    (.branchLT x y (p+(1+a.length)) :: a.place (p+1)) at fit
  refine ⟨1,le_rfl,.next (fit.head.1) ?_ bound .done⟩
  simp [step,test,ruralDivisions_aux_fragment.unlessLT]

theorem ruralDivisions_aux_runs.enter (bound : ∀ j, m j ≤ B) (test : m y ≤ m x)
    (run : ruralDivisions_aux_runs a B m t n) :
    ruralDivisions_aux_runs (.unlessLT x y a) B m (t+1) n := by
  intro code p fit
  change ruralDivisions_aux_contains code p
    (.branchLT x y (p+(1+a.length)) :: a.place (p+1)) at fit
  obtain ⟨k,hk,history⟩ := run code (p+1) fit.head.2
  rw [Nat.add_assoc] at history
  refine ⟨k+1,Nat.succ_le_succ hk,.next fit.head.1 ?_ bound history⟩
  simp [step,not_lt.mpr test]

/-- A backward comparison after the body avoids a separate unconditional
jump. Each iteration includes the comparison, even the last one. -/
def ruralDivisions_aux_fragment.againLT (x y : ℕ) (a : ruralDivisions_aux_fragment) :
    ruralDivisions_aux_fragment where
  length := a.length + 1
  place p := a.place p ++ [.branchLT x y p]
  size p := by simp [a.size]

private theorem ruralDivisions_aux_runs.again
    {s : ℕ → ℕ → ℕ} {d : ℕ → ℕ} (n : ℕ)
    (body : ∀ i ≤ n, ruralDivisions_aux_runs a B (s i) (d i) (s (i+1)))
    (safe : ∀ i ≤ n, ∀ j, s (i+1) j ≤ B)
    (more : ∀ i < n, s (i+1) x < s (i+1) y) (last : s (n+1) y ≤ s (n+1) x) :
    ruralDivisions_aux_runs (.againLT x y a) B (s 0)
      (∑ i ∈ Finset.range (n+1), (d i + 1)) (s (n+1)) := by
  intro code p fit
  obtain ⟨inside,tail⟩ := ruralDivisions_aux_contains.split
    (a := a.place p) (b := [.branchLT x y p]) fit
  rw [a.size] at tail
  have test : code[p+a.length]? = some (.branchLT x y p) := tail 0 _ rfl
  have loop (i) (hi : i ≤ n) :
      ∃ k ≤ ∑ j ∈ Finset.range i, (d j + 1),
        ruralDivisions_aux_cpuHistory code B p (s 0) k p (s i) := by
    induction i with
    | zero => exact ⟨0,Nat.zero_le _,.done⟩
    | succ i ih =>
      obtain ⟨k,hk,history⟩ := ih (by omega)
      obtain ⟨r,hr,run⟩ := body i (by omega) code p inside
      rw [Finset.sum_range_succ]
      have back : ruralDivisions_aux_cpuHistory code B (p+a.length) (s (i+1)) 1 p (s (i+1)) :=
        .next test (by simp [step,more i hi]) (safe i (by omega)) .done
      exact ⟨_,Nat.add_le_add hk (Nat.succ_le_succ hr),history.append (run.append back)⟩
  obtain ⟨k,hk,history⟩ := loop n le_rfl
  obtain ⟨r,hr,run⟩ := body n le_rfl code p inside
  rw [Finset.sum_range_succ]
  have exit : ruralDivisions_aux_cpuHistory code B (p+a.length) (s (n+1)) 1
      (p+(a.length+1)) (s (n+1)) :=
    .next test (by simp [step,not_lt.mpr last,Nat.add_assoc]) (safe n le_rfl) .done
  exact ⟨_,Nat.add_le_add hk (Nat.succ_le_succ hr),history.append (run.append exit)⟩

private theorem ruralDivisions_aux_runs.times {s : ℕ → ℕ → ℕ} {d : ℕ} (n : ℕ)
    (body : ∀ i ≤ n, ruralDivisions_aux_runs a B (s i) d (s (i+1)))
    (safe : ∀ i ≤ n, ∀ j, s (i+1) j ≤ B)
    (more : ∀ i < n, s (i+1) x < s (i+1) y) (last : s (n+1) y ≤ s (n+1) x) :
    ruralDivisions_aux_runs (.againLT x y a) B (s 0) ((n+1)*(d+1)) (s (n+1)) := by
  simpa using ruralDivisions_aux_runs.again (d := fun _ ↦ d) n body safe more last

end

section

open Function (update)

variable {B d x y : ℕ} {m n : ℕ → ℕ} {a : ruralDivisions_aux_fragment}

theorem ruralDivisions_aux_boundedWrite {j v : ℕ} (bound : ∀ i, m i ≤ B)
    (h : v ≤ B) : ∀ i, update m j v i ≤ B := by
  intro i
  by_cases e : i = j
  · simpa [e] using h
  simpa [e] using bound i

theorem ruralDivisions_aux_runs.write {op : GraphRAM.Instruction} {j v : ℕ}
    (bound : ∀ i, m i ≤ B) (h : v ≤ B) (act : ∀ k, GraphRAM.step k m op = (k+1,update m j v)) :
    ruralDivisions_aux_runs (.atom op) B m 1 (update m j v) :=
  .atom act (ruralDivisions_aux_boundedWrite bound h)

theorem ruralDivisions_aux_runs.loop {I : ℕ → (ℕ → ℕ) → Prop} (k : ℕ)
    (start : I 0 m)
    (body : ∀ i ≤ k, ∀ v, I i v → ∃ w, ruralDivisions_aux_runs a B v d w ∧ I (i+1) w)
    (safe : ∀ i ≤ k, ∀ w, I (i+1) w → ∀ j, w j ≤ B)
    (more : ∀ i < k, ∀ w, I (i+1) w → w x < w y)
    (last : ∀ w, I (k+1) w → w y ≤ w x) :
    ∃ w, ruralDivisions_aux_runs (.againLT x y a) B m ((k+1)*(d+1)) w ∧ I (k+1) w := by
  have advance (i : ℕ) (v : ℕ → ℕ) :
      ∃ w, i ≤ k → I i v → ruralDivisions_aux_runs a B v d w ∧ I (i+1) w := by
    by_cases h : i ≤ k ∧ I i v
    · obtain ⟨w,hw⟩ := body i h.1 v h.2
      exact ⟨w,fun _ _ ↦ hw⟩
    exact ⟨v,fun a b ↦ (h ⟨a,b⟩).elim⟩
  choose f hf using advance
  let s : ℕ → ℕ → ℕ := Nat.rec m f
  have inv (i) (h : i ≤ k+1) : I i (s i) := by
    induction i with
    | zero => exact start
    | succ i ih => exact (hf i (s i) (by omega) (ih (by omega))).2
  refine ⟨s (k+1),?_,inv _ le_rfl⟩
  apply ruralDivisions_aux_runs.times (s := s) k
  · exact fun i hi ↦ (hf i (s i) hi (inv i (by omega))).1
  · exact fun i hi ↦ safe i hi _ (inv _ (by omega))
  · exact fun i hi ↦ more i hi _ (inv _ (by omega))
  exact last _ (inv _ le_rfl)

end

section

open Function (update)
open ruralDivisions_aux_fragment (seq atom)

/-- Relocate the input suffix from right to left. The first six cells
hold the two size fields and four tags. The tags are known constants,
so they can serve as temporary storage before the first copy. -/
private def ruralDivisions_aux_reserve :=
  seq (atom (.add 1 1 1)) (seq (atom (.one 2))
    (seq (atom (.mul 3 3 5)) (atom (.mul 3 3 5))))

private def ruralDivisions_aux_copyRight :=
  seq (atom (.load 5 0)) (seq (atom (.add 0 0 3)) (seq (atom (.store 0 5))
    (seq (atom (.sub 0 0 3)) (atom (.sub 0 0 2)))))

structure ruralDivisions_aux_shifting (B : ℕ) (M : ℕ → ℕ) (i : ℕ) (m : ℕ → ℕ) : Prop where
  bound : ∀ j, m j ≤ B
  pos : m 0 = M 0 - i
  stop : m 1 = 6
  unit : m 2 = 1
  offset : m 3 = 32
  vertices : m 4 = M 4
  edges : m 6 = M 6
  unread : ∀ j, 6 < j → j ≤ M 0 - i → m j = M j
  moved : ∀ j, M 0 - i < j → j ≤ M 0 → m (j+32) = M j
  free : ∀ j, M 0 + 32 < j → m j = M j

variable {B i : ℕ} {M m : ℕ → ℕ}

private theorem ruralDivisions_aux_reserveRun (bound : ∀ j, M j ≤ B) (room : M 0 + 32 ≤ B)
    (pair : M 1 = 3) (index : M 3 = 2) (vec : M 5 = 4) :
    ∃ m, ruralDivisions_aux_runs ruralDivisions_aux_reserve B M 4 m ∧
      ruralDivisions_aux_shifting B M 0 m := by
  have p := ruralDivisions_aux_runs.write (op := .add 1 1 1) (j := 1) (v := 6) bound
    (by omega) (fun _ ↦ by simp [GraphRAM.step,pair])
  have b₁ := ruralDivisions_aux_boundedWrite (j := 1) (v := 6) bound (by omega)
  have q := ruralDivisions_aux_runs.write (op := .one 2) (j := 2) (v := 1)
    b₁ (by omega) (fun _ ↦ rfl)
  have b₂ := ruralDivisions_aux_boundedWrite (j := 2) (v := 1) b₁ (by omega)
  have r := ruralDivisions_aux_runs.write (op := .mul 3 3 5) (j := 3) (v := 8)
    b₂ (by omega) (fun _ ↦ by simp [GraphRAM.step,index,vec])
  have b₃ := ruralDivisions_aux_boundedWrite (j := 3) (v := 8) b₂ (by omega)
  have s := ruralDivisions_aux_runs.write (op := .mul 3 3 5) (j := 3) (v := 32)
    b₃ (by omega) (fun _ ↦ by simp [GraphRAM.step,vec])
  refine ⟨_,p.seq (q.seq (r.seq s)),ruralDivisions_aux_boundedWrite b₃ (by omega),
    by simp,by simp,by simp,by simp,by simp,by simp,?_,?_,?_⟩
  · intro j hj _
    simp [Function.update_of_ne (show j ≠ 1 by omega),Function.update_of_ne (show j ≠ 2 by omega),
      Function.update_of_ne (show j ≠ 3 by omega)]
  · intro j hj le
    omega
  intro j hj
  simp [Function.update_of_ne (show j ≠ 1 by omega),Function.update_of_ne (show j ≠ 2 by omega),
    Function.update_of_ne (show j ≠ 3 by omega)]

private theorem ruralDivisions_aux_copyRun (room : M 0 + 32 ≤ B) (hi : i < M 0 - 6)
    (h : ruralDivisions_aux_shifting B M i m) :
    ∃ w, ruralDivisions_aux_runs ruralDivisions_aux_copyRight B m 5 w ∧
      ruralDivisions_aux_shifting B M (i+1) w := by
  let j := M 0 - i
  have pos : 6 < j := by unfold j; omega
  have addr : j + 32 ≤ B := by unfold j; omega
  have read : m j = M j := h.unread j pos le_rfl
  have val : M j ≤ B := read ▸ h.bound j
  have p := ruralDivisions_aux_runs.write (op := .load 5 0) (j := 5) h.bound val
    (fun _ ↦ by simp only [GraphRAM.step,h.pos,show M 0 - i = j from rfl,read])
  have b₁ := ruralDivisions_aux_boundedWrite (j := 5) h.bound val
  have q := ruralDivisions_aux_runs.write (op := .add 0 0 3) (j := 0) b₁ addr
    (fun _ ↦ by simp [GraphRAM.step,h.pos,h.offset,j])
  have b₂ := ruralDivisions_aux_boundedWrite (j := 0) b₁ addr
  have r := ruralDivisions_aux_runs.write (op := .store 0 5) (j := j+32) b₂ val
    (fun _ ↦ by simp [GraphRAM.step])
  have b₃ := ruralDivisions_aux_boundedWrite (j := j+32) b₂ val
  have s := ruralDivisions_aux_runs.write (op := .sub 0 0 3) (j := 0) (v := j) b₃
    (by omega) (fun _ ↦ by simp [GraphRAM.step,h.offset])
  have b₄ := ruralDivisions_aux_boundedWrite (j := 0) (v := j) b₃ (by omega)
  have t := ruralDivisions_aux_runs.write (op := .sub 0 0 2) (j := 0) (v := j-1) b₄
    (by omega) (fun _ ↦ by simp [GraphRAM.step,h.unit])
  refine ⟨_,p.seq (q.seq (r.seq (s.seq t))),ruralDivisions_aux_boundedWrite b₄ (by omega),
    by simp [j,Nat.sub_sub],?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simp [h.stop]
  · simp [h.unit]
  · simp [h.offset]
  · simp [h.vertices]
  · simp [h.edges]
  · intro x hx le
    have lt : x < j := by unfold j; omega
    simp [show x ≠ 0 by omega,show x ≠ 5 by omega,show x ≠ j+32 by omega,
      h.unread x hx lt.le]
  · intro x hx le
    by_cases e : x = j
    · subst x; simp
    have lt : j < x := by unfold j at *; omega
    simp [e,show x+32 ≠ 5 by omega,h.moved x lt le]
  intro x hx
  have ne : x ≠ j+32 := by unfold j; omega
  simp [ne,show x ≠ 0 by omega,show x ≠ 5 by omega,h.free x hx]

end

section

def ruralDivisions_aux_room :=
  ruralDivisions_aux_reserve.seq (ruralDivisions_aux_copyRight.againLT 1 0)

theorem ruralDivisions_aux_roomRun {M : ℕ → ℕ} {B : ℕ} (bound : ∀ j, M j ≤ B)
    (space : M 0 + 32 ≤ B) (pair : M 1 = 3) (idx : M 3 = 2) (vec : M 5 = 4)
    (enough : 6 < M 0) :
    ∃ w, ruralDivisions_aux_runs ruralDivisions_aux_room B M (4+(M 0-6)*6) w ∧
      ruralDivisions_aux_shifting B M (M 0-6) w := by
  obtain ⟨m,start,h⟩ := ruralDivisions_aux_reserveRun bound space pair idx vec
  obtain ⟨w,run,shifted⟩ := ruralDivisions_aux_runs.loop
    (a := ruralDivisions_aux_copyRight) (d := 5) (x := 1) (y := 0)
    (I := ruralDivisions_aux_shifting B M) (M 0-7) h
    (fun i hi _ state ↦ ruralDivisions_aux_copyRun space (by omega) state)
    (fun _ _ _ state ↦ state.bound)
    (fun i hi _ state ↦ by rw [state.stop,state.pos]; omega)
    (fun _ state ↦ by rw [state.stop,state.pos]; omega)
  rw [show M 0 - 7 + 1 = M 0 - 6 by omega] at shifted run
  exact ⟨w,start.seq run,shifted⟩

theorem ruralDivisions_aux_rowLength {n d : ℕ} (a : Fin n → List ℕ)
    (width : ∀ i, (a i).length = d) : (List.ofFn a).flatten.length = d*n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ,List.flatten_cons,List.length_append,width,
      ih _ (fun i ↦ width i.succ),Nat.mul_succ,Nat.add_comm]

theorem ruralDivisions_aux_rowEntry {n d j : ℕ} (a : Fin n → List ℕ)
    (width : ∀ i, (a i).length = d) (i : Fin n) (hj : j < d) :
    (List.ofFn a).flatten[d*i.val+j]? = (a i)[j]? := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [List.ofFn_succ,List.flatten_cons]
    refine Fin.cases ?_ (fun i ↦ ?_) i
    · simp only [Fin.val_zero,mul_zero,zero_add]
      rw [List.getElem?_append_left (by rw [width]; exact hj)]
    rw [List.getElem?_append_right (by rw [width,Fin.val_succ,Nat.mul_succ]; omega),
      width,Fin.val_succ,Nat.mul_succ,show d*i.val+d+j-d = d*i.val+j by omega]
    exact ih _ (fun k ↦ width k.succ) i

namespace ruralDivisions_aux_instance

variable (i : ruralDivisions_aux_instance)

def endpoints (e : Fin i.m) :=
  [3,2,(i.graph.tail e).val,2,(i.graph.head e).val]

def terminal (k : Fin 4) := [2,(i.corners k).val]

def flatInput :=
  3 :: 3 :: 2 :: i.u :: 4 :: i.m ::
    ((List.ofFn i.endpoints).flatten ++ 4 :: 4 :: (List.ofFn i.terminal).flatten)

def initialMemory (j : ℕ) :=
  ((i.flatInput.length :: i.flatInput)[j]?).getD 0

theorem layout : GraphRAM.Layout i.input i.flatInput :=
  .pair (.pair (.idx _) (.vec (a := i.endpoints) (fun _ ↦ .pair (.idx _) (.idx _))))
    (.vec (a := i.terminal) (fun _ ↦ .idx _))

theorem length : i.flatInput.length = 5*i.m+16 := by
  simp only [flatInput,List.length_cons,List.length_append,
    ruralDivisions_aux_rowLength (d := 5) i.endpoints (fun _ ↦ rfl),
    ruralDivisions_aux_rowLength (d := 2) i.terminal (fun _ ↦ rfl)]

theorem smallInput {B : ℕ} (u : i.u ≤ B) (room : 5*i.m + 48 ≤ B) :
    ∀ j, i.initialMemory j ≤ B := by
  intro j
  unfold initialMemory
  cases h : (i.flatInput.length :: i.flatInput)[j]? with
  | none => exact Nat.zero_le _
  | some v =>
    have hv := List.mem_of_getElem? h
    change v ≤ B
    rw [i.length] at hv
    simp only [flatInput,List.mem_cons,List.mem_append,List.mem_flatten,List.mem_ofFn] at hv
    rcases hv with h|h|h|h|h|h|h|⟨_,⟨e,rfl⟩,he⟩|h|h|⟨_,⟨k,rfl⟩,hk⟩
    all_goals first | omega | (simp [endpoints] at he; omega) | (simp [terminal] at hk; omega)

end ruralDivisions_aux_instance
end

namespace ruralDivisions_aux_instance

variable (i : ruralDivisions_aux_instance)

private theorem suffix (j : ℕ) : i.initialMemory (7+j) =
    (((List.ofFn i.endpoints).flatten ++ 4 :: 4 :: (List.ofFn i.terminal).flatten)[j]?).getD 0 := by
  rw [Nat.add_comm]
  simp only [initialMemory,flatInput,List.getElem?_cons_succ]

private theorem edgeCell (e : Fin i.m) {j : ℕ} (hj : j < 5) :
    i.initialMemory (7+(5*e.val+j)) = ((i.endpoints e)[j]?).getD 0 := by
  rw [suffix,List.getElem?_append_left (by
    rw [ruralDivisions_aux_rowLength (d := 5) i.endpoints (fun _ ↦ rfl)]
    omega),ruralDivisions_aux_rowEntry i.endpoints (fun _ ↦ rfl) e hj]

private theorem cornerCell (k : Fin 4) :
    i.initialMemory (7+(5*i.m+(2*k.val+1+2))) = (i.corners k).val := by
  have len := ruralDivisions_aux_rowLength (d := 5) i.endpoints (fun _ ↦ rfl)
  rw [suffix,List.getElem?_append_right (by rw [len]; omega),len,Nat.add_sub_cancel_left,
    List.getElem?_cons_succ,List.getElem?_cons_succ,
    ruralDivisions_aux_rowEntry i.terminal (fun _ ↦ rfl) k (show 1 < 2 by decide)]
  rfl

/-- The endpoint arrays retain the original edge indices. This includes
loops and parallel edges. Extra memory above the terminals is zero. -/
structure loaded (B : ℕ) (m : ℕ → ℕ) : Prop where
  bound : ∀ j, m j ≤ B
  unit : m 2 = 1
  vertices : m 4 = i.u
  edges : m 6 = i.m
  left : ∀ e : Fin i.m, m (41+5*e.val) = (i.graph.tail e).val
  right : ∀ e : Fin i.m, m (43+5*e.val) = (i.graph.head e).val
  term : ∀ k : Fin 4, m (42+5*i.m+2*k.val) = (i.corners k).val
  free : ∀ j, 48+5*i.m < j → m j = 0

theorem loadRun {B : ℕ} (u : i.u ≤ B) (space : 5*i.m+48 ≤ B) :
    ∃ m, ruralDivisions_aux_runs ruralDivisions_aux_room B i.initialMemory (30*i.m+64) m ∧
      i.loaded B m := by
  have size : i.initialMemory 0 = 5*i.m+16 := i.length
  obtain ⟨m,h,r⟩ := ruralDivisions_aux_roomRun (i.smallInput u space) (by omega)
    rfl rfl rfl (by omega)
  rw [show 4 + (i.initialMemory 0 - 6)*6 = 30*i.m+64 by omega] at h
  refine ⟨m,h,r.bound,r.unit,r.vertices,r.edges,?_,?_,?_,?_⟩
  · intro e
    rw [show 41 + 5*e.val = 7+(5*e.val+2)+32 by omega,r.moved _ (by omega) (by omega),
      i.edgeCell e (by decide)]
    rfl
  · intro e
    rw [show 43 + 5*e.val = 7+(5*e.val+4)+32 by omega,r.moved _ (by omega) (by omega),
      i.edgeCell e (by decide)]
    rfl
  · intro k
    rw [show 42+5*i.m+2*k.val = 7+(5*i.m+(2*k.val+1+2))+32 by omega,
      r.moved _ (by omega) (by omega),i.cornerCell]
  intro j hj
  rw [r.free j (by omega),initialMemory,List.getElem?_eq_none (by rw [List.length_cons,i.length]; omega)]
  rfl

end ruralDivisions_aux_instance

section

open Function (update)
open ruralDivisions_aux_fragment (seq atom)

/-- Locations 7 through 22 are used to evaluate address and data expressions.
The count fields, the unit and the arrays are outside this interval. -/
def ruralDivisions_aux_agree (s : ℕ) (m n : ℕ → ℕ) :=
  ∀ j, j < s ∨ 23 ≤ j → m j = n j

inductive ruralDivisions_aux_alu
  | add | sub | mul

def ruralDivisions_aux_alu.eval : ruralDivisions_aux_alu → ℕ → ℕ → ℕ
  | .add => Nat.add
  | .sub => Nat.sub
  | .mul => Nat.mul

private def ruralDivisions_aux_alu.emit : ruralDivisions_aux_alu → ℕ → GraphRAM.Instruction
  | .add, j => .add j j (j+1)
  | .sub, j => .sub j j (j+1)
  | .mul, j => .mul j j (j+1)

inductive ruralDivisions_aux_expr
  | lit (x : ℕ)
  | peek (a : ruralDivisions_aux_expr)
  | bin (op : ruralDivisions_aux_alu) (x y : ruralDivisions_aux_expr)

private def ruralDivisions_aux_expr.literal (s : ℕ) : ℕ → ruralDivisions_aux_fragment
  | 0 => atom (.sub s 2 2)
  | n+1 => seq (literal s n) (atom (.add s s 2))

def ruralDivisions_aux_expr.emit (s : ℕ) : ruralDivisions_aux_expr → ruralDivisions_aux_fragment
  | .lit x => literal s x
  | .peek a => seq (a.emit s) (atom (.load s s))
  | .bin op x y => seq (x.emit s) (seq (y.emit (s+1)) (atom (op.emit s)))

/-- Bounds cover every intermediate value, including addresses.
Expression leaves can read only persistent locations. -/
inductive ruralDivisions_aux_expr.read (B : ℕ) (m : ℕ → ℕ) :
    ℕ → ruralDivisions_aux_expr → ℕ → Prop
  | lit {s x} (room : s < 23) (bound : x ≤ B) : read B m s (.lit x) x
  | peek {s e j v} (addr : read B m s e j) (live : j < 7 ∨ 23 ≤ j) (eq : m j = v) :
      read B m s (.peek e) v
  | bin {s x y a b} {op : ruralDivisions_aux_alu} (left : read B m s x a) (right : read B m (s+1) y b)
      (bound : op.eval a b ≤ B) : read B m s (.bin op x y) (op.eval a b)

variable {B s j v : ℕ} {m n : ℕ → ℕ} {e : ruralDivisions_aux_expr}

private theorem ruralDivisions_aux_agree.trans {w : ℕ → ℕ}
    (h : ruralDivisions_aux_agree s m n) (k : ruralDivisions_aux_agree s n w) :
    ruralDivisions_aux_agree s m w := fun i hi ↦ (h i hi).trans (k i hi)

private theorem ruralDivisions_aux_agree.write (h : ruralDivisions_aux_agree s m n)
    (hs : s < 23) (v : ℕ) : ruralDivisions_aux_agree s m (update n s v) := by
  intro i hi
  rw [Function.update_of_ne (show i ≠ s by omega),h i hi]

private theorem ruralDivisions_aux_expr.literalRun (hs : 7 ≤ s) (room : s < 23)
    (unit : m 2 = 1) (bound : ∀ j, m j ≤ B) (le : v ≤ B) :
    ruralDivisions_aux_runs (literal s v) B m (literal s v).length (update m s v) := by
  induction v with
  | zero =>
    exact ruralDivisions_aux_runs.write bound le (fun _ ↦ by simp [GraphRAM.step])
  | succ v ih =>
    have d := ih (by omega)
    have a := ruralDivisions_aux_boundedWrite (j := s) (v := v) bound (by omega)
    have p := ruralDivisions_aux_runs.write (op := .add s s 2) (j := s) a le
      (fun _ ↦ by simp [GraphRAM.step,show 2 ≠ s by omega,unit])
    rw [Function.update_idem] at p
    exact d.seq p

private theorem ruralDivisions_aux_expr.read.room (h : read B m s e v) : s < 23 := by
  induction h with
  | lit r _ => exact r
  | peek _ _ _ ih => exact ih
  | bin _ _ _ ih _ => exact ih

private theorem ruralDivisions_aux_expr.read.run (h : read B m s e v) (hs : 7 ≤ s)
    (unit : m 2 = 1) (bound : ∀ j, n j ≤ B) (same : ruralDivisions_aux_agree 7 m n) :
    ∃ w, ruralDivisions_aux_runs (e.emit s) B n (e.emit s).length w ∧
      (∀ i, w i ≤ B) ∧ ruralDivisions_aux_agree s n w ∧ w s = v := by
  induction h generalizing n with
  | @lit s x room le =>
    have one : n 2 = 1 := (same 2 (by omega)).symm.trans unit
    exact ⟨_,literalRun hs room one bound le,ruralDivisions_aux_boundedWrite bound le,
      ruralDivisions_aux_agree.write (fun _ _ ↦ rfl) room _,Function.update_self ..⟩
  | @peek s a j v addr live eq ih =>
    obtain ⟨w,run,b,keep,hj⟩ := ih hs bound same
    have hw : w j = v := (keep j (by omega)).symm.trans ((same j live).symm.trans eq)
    have le : v ≤ B := hw ▸ b j
    have next := ruralDivisions_aux_runs.write (op := .load s s) (j := s) b le
      (fun _ ↦ by simp [GraphRAM.step,hj,hw])
    exact ⟨_,run.seq next,ruralDivisions_aux_boundedWrite b le,keep.write addr.room _,
      Function.update_self ..⟩
  | @bin s x y a b op left right le ih jh =>
    obtain ⟨w,first,bw,kw,l⟩ := ih hs bound same
    obtain ⟨u,second,bu,ku,r⟩ := jh (by omega) bw (same.trans (fun i hi ↦ kw i (by omega)))
    have value : u s = a := (ku s (by omega)).symm.trans l
    have next := ruralDivisions_aux_runs.write (op := op.emit s) (j := s) bu le
      (fun _ ↦ by cases op <;> simp [GraphRAM.step,ruralDivisions_aux_alu.emit,
        ruralDivisions_aux_alu.eval,value,r])
    have keep := kw.trans (fun i hi ↦ ku i (by omega))
    exact ⟨_,first.seq (second.seq next),ruralDivisions_aux_boundedWrite bu le,
      keep.write left.room _,Function.update_self ..⟩

end

section

open Function (update)
open ruralDivisions_aux_fragment (seq atom)

variable {B s j v t u : ℕ} {m n w : ℕ → ℕ} {a b : ruralDivisions_aux_fragment}

/-- Ignore the temporary cells at block boundaries. The mathematical
description of an array update is then an ordinary function update. -/
def ruralDivisions_aux_effect (a : ruralDivisions_aux_fragment) (B : ℕ)
    (m : ℕ → ℕ) (t : ℕ) (n : ℕ → ℕ) : Prop :=
  ∀ r, (∀ i, r i ≤ B) → ruralDivisions_aux_agree 7 m r →
    ∃ z, ruralDivisions_aux_runs a B r t z ∧ (∀ i, z i ≤ B) ∧ ruralDivisions_aux_agree 7 n z

theorem ruralDivisions_aux_effect.seq (h : ruralDivisions_aux_effect a B m t n)
    (g : ruralDivisions_aux_effect b B n u w) :
    ruralDivisions_aux_effect (a.seq b) B m (t+u) w := by
  intro r br kr
  obtain ⟨z,l,bz,kz⟩ := h r br kr
  obtain ⟨v,s,bv,kv⟩ := g z bz kz
  exact ⟨v,l.seq s,bv,kv⟩

def ruralDivisions_aux_assign (a b : ruralDivisions_aux_expr) :=
  seq (a.emit 7) (seq (b.emit 8) (atom (.store 7 8)))

theorem ruralDivisions_aux_effect.assign {x y : ruralDivisions_aux_expr}
    (unit : m 2 = 1) (addr : ruralDivisions_aux_expr.read B m 7 x j)
    (value : ruralDivisions_aux_expr.read B m 8 y v) :
    ruralDivisions_aux_effect (ruralDivisions_aux_assign x y) B m
      (ruralDivisions_aux_assign x y).length (update m j v) := by
  intro r br kr
  obtain ⟨z,l,bz,kz,hj⟩ := addr.run le_rfl unit br kr
  obtain ⟨p,g,bp,kp,hv⟩ := value.run (by decide) unit bz (kr.trans kz)
  have idx : p 7 = j := (kp 7 (by decide)).symm.trans hj
  have le : v ≤ B := hv ▸ bp 8
  have write := ruralDivisions_aux_runs.write (op := .store 7 8) (j := j)
    bp le (fun _ ↦ by simp [GraphRAM.step,idx,hv])
  refine ⟨_,l.seq (g.seq write),ruralDivisions_aux_boundedWrite bp le,?_⟩
  intro i hi
  by_cases e : i = j
  · simp [e]
  rw [Function.update_of_ne e,Function.update_of_ne e,kr i hi,kz i hi,kp i (by omega)]

theorem ruralDivisions_aux_effect.mono (h : ruralDivisions_aux_effect a B m t n)
    (le : t ≤ u) : ruralDivisions_aux_effect a B m u n := by
  intro r br kr
  obtain ⟨z,l,bz,kz⟩ := h r br kr
  exact ⟨z,l.mono le,bz,kz⟩

theorem ruralDivisions_aux_effect.skip {x y : ℕ}
    (hx : x < 7 ∨ 23 ≤ x) (hy : y < 7 ∨ 23 ≤ y) (lt : m x < m y) :
    ruralDivisions_aux_effect (a.unlessLT x y) B m 1 m := by
  intro r br kr
  exact ⟨r,.skip br (by rwa [← kr _ hx,← kr _ hy]),br,kr⟩

theorem ruralDivisions_aux_effect.enter {x y : ℕ}
    (hx : x < 7 ∨ 23 ≤ x) (hy : y < 7 ∨ 23 ≤ y) (le : m y ≤ m x)
    (h : ruralDivisions_aux_effect a B m t n) :
    ruralDivisions_aux_effect (a.unlessLT x y) B m (t+1) n := by
  intro r br kr
  obtain ⟨z,l,bz,kz⟩ := h r br kr
  exact ⟨z,.enter br (by rwa [← kr _ hx,← kr _ hy]) l,bz,kz⟩

theorem ruralDivisions_aux_effect.times {x y : ℕ} {M : ℕ → ℕ → ℕ}
    (hx : x < 7 ∨ 23 ≤ x) (hy : y < 7 ∨ 23 ≤ y) (k : ℕ)
    (body : ∀ i ≤ k, ruralDivisions_aux_effect a B (M i) t (M (i+1)))
    (more : ∀ i < k, M (i+1) x < M (i+1) y) (last : M (k+1) y ≤ M (k+1) x) :
    ruralDivisions_aux_effect (a.againLT x y) B (M 0) ((k+1)*(t+1)) (M (k+1)) := by
  intro r br kr
  let I := fun i (z : ℕ → ℕ) ↦ (∀ j, z j ≤ B) ∧ ruralDivisions_aux_agree 7 (M i) z
  exact ruralDivisions_aux_runs.loop (I := I) k ⟨br,kr⟩
    (fun i hi z h ↦ body i hi z h.1 h.2)
    (fun _ _ _ h ↦ h.1)
    (fun i hi z h ↦ by rw [← h.2 x hx,← h.2 y hy]; exact more i hi)
    (fun z h ↦ by rwa [← h.2 x hx,← h.2 y hy])

end

section

open Function (update)
open ruralDivisions_aux_expr (lit peek bin)
open ruralDivisions_aux_fragment (seq)

private def ruralDivisions_aux_edgeLoop (a : ruralDivisions_aux_fragment) :=
  seq (ruralDivisions_aux_assign (lit 23) (lit 0)) ((a.againLT 23 6).unlessLT 6 2)

private theorem ruralDivisions_aux_edgeLoopRun {B k : ℕ} {M : ℕ → ℕ}
    {I : ℕ → (ℕ → ℕ) → Prop} {a : ruralDivisions_aux_fragment}
    (unit : M 2 = 1) (count : M 6 = k) (room : 23 ≤ B)
    (start : I 0 (update M 23 0))
    (cursor : ∀ i ≤ k, ∀ v, I i v → v 23 = i ∧ v 6 = k)
    (body : ∀ i < k, ∀ v, I i v → ∃ w,
      ruralDivisions_aux_effect a B v a.length w ∧ I (i+1) w) :
    ∃ w, ruralDivisions_aux_effect (ruralDivisions_aux_edgeLoop a) B M
      ((ruralDivisions_aux_assign (lit 23) (lit 0)).length + (k*(a.length+1)+1)) w ∧ I k w := by
  let init := update M 23 0
  have size : init 6 = k := by simp [init,count]
  have one : init 2 = 1 := by simp [init,unit]
  have set := ruralDivisions_aux_effect.assign unit
    (.lit (by decide) room) (.lit (by decide) (Nat.zero_le _))
  cases k with
  | zero =>
    have lt : init 6 < init 2 := by omega
    rw [Nat.zero_mul]
    exact ⟨init,set.seq (.skip (by decide) (by decide) lt),start⟩
  | succ k =>
    have advance (i : ℕ) (v : ℕ → ℕ) :
        ∃ w, i < k+1 → I i v → ruralDivisions_aux_effect a B v a.length w ∧ I (i+1) w := by
      by_cases h : i < k+1 ∧ I i v
      · obtain ⟨w,hw⟩ := body i h.1 v h.2
        exact ⟨w,fun _ _ ↦ hw⟩
      exact ⟨v,fun a b ↦ (h ⟨a,b⟩).elim⟩
    choose f hf using advance
    let s : ℕ → ℕ → ℕ := Nat.rec init f
    have good (i) (hi : i ≤ k+1) : I i (s i) := by
      induction i with
      | zero => exact start
      | succ i ih => exact (hf i (s i) (by omega) (ih (by omega))).2
    have pos (i) (hi : i ≤ k+1) := cursor i hi (s i) (good i hi)
    have loop : ruralDivisions_aux_effect (a.againLT 23 6) B init
        ((k+1)*(a.length+1)) (s (k+1)) := by
      apply ruralDivisions_aux_effect.times (M := s) (by decide) (by decide) k
      · exact fun i hi ↦ (hf i (s i) (by omega) (good i (by omega))).1
      · intro i hi
        obtain ⟨l,r⟩ := pos (i+1) (by omega)
        omega
      obtain ⟨l,r⟩ := pos (k+1) le_rfl
      omega
    exact ⟨_,set.seq (loop.enter (by decide) (by decide) (show init 2 ≤ init 6 by omega)),good _ le_rfl⟩

end

section

open Function (update)
open ruralDivisions_aux_expr (lit peek bin)
open ruralDivisions_aux_fragment (seq)

variable {B s u k : ℕ} {m : ℕ → ℕ}

theorem ruralDivisions_aux_expr.read.plus {x y : ruralDivisions_aux_expr} {a b : ℕ}
    (l : ruralDivisions_aux_expr.read B m s x a) (r : ruralDivisions_aux_expr.read B m (s+1) y b)
    (le : a+b ≤ B) : ruralDivisions_aux_expr.read B m s (.bin .add x y) (a+b) :=
  .bin l r le

theorem ruralDivisions_aux_expr.read.times {x y : ruralDivisions_aux_expr} {a b : ℕ}
    (l : ruralDivisions_aux_expr.read B m s x a) (r : ruralDivisions_aux_expr.read B m (s+1) y b)
    (le : a*b ≤ B) : ruralDivisions_aux_expr.read B m s (.bin .mul x y) (a*b) :=
  .bin l r le

def ruralDivisions_aux_column (side : Bool) := if side then 43 else 41

private def ruralDivisions_aux_listBase (side : Bool) (u k : ℕ) :=
  49 + 5*k + (if side then u+k else 0)

private def ruralDivisions_aux_listBaseExpr (side : Bool) :=
  ruralDivisions_aux_expr.bin .add (ruralDivisions_aux_expr.bin .add (lit 49) (ruralDivisions_aux_expr.bin .mul (lit 5) (peek (lit 6))))
    (if side then ruralDivisions_aux_expr.bin .add (peek (lit 4)) (peek (lit 6)) else lit 0)

private def ruralDivisions_aux_slotExpr (side : Bool) :=
  ruralDivisions_aux_expr.bin .add (ruralDivisions_aux_listBaseExpr side)
    (peek (ruralDivisions_aux_expr.bin .add (lit (ruralDivisions_aux_column side)) (ruralDivisions_aux_expr.bin .mul (lit 5) (peek (lit 23)))))

private def ruralDivisions_aux_nextExpr (side : Bool) :=
  ruralDivisions_aux_expr.bin .add (ruralDivisions_aux_expr.bin .add (ruralDivisions_aux_listBaseExpr side) (peek (lit 4))) (peek (lit 23))

private def ruralDivisions_aux_nextEdge := ruralDivisions_aux_expr.bin .add (peek (lit 23)) (lit 1)

/-- Insert an edge at the head of its endpoint list. The old head becomes
the link of the edge. Zero terminates a list, so edge numbers start at one. -/
private def ruralDivisions_aux_prependEdge (side : Bool) :=
  seq (ruralDivisions_aux_assign (ruralDivisions_aux_nextExpr side)
      (peek (ruralDivisions_aux_slotExpr side)))
    (seq (ruralDivisions_aux_assign (ruralDivisions_aux_slotExpr side) ruralDivisions_aux_nextEdge)
      (ruralDivisions_aux_assign (lit 23) ruralDivisions_aux_nextEdge))

private theorem ruralDivisions_aux_listBaseRead (side : Bool) (space : 49+7*k+2*u ≤ B)
    (size : m 4 = u) (count : m 6 = k) (hs : s ≤ 17) :
    ruralDivisions_aux_expr.read B m s (ruralDivisions_aux_listBaseExpr side)
      (ruralDivisions_aux_listBase side u k) := by
  refine ruralDivisions_aux_expr.read.plus (.plus (.lit (by omega) (by omega))
    (.times (.lit (by omega) (by omega)) (.peek (.lit (by omega) (by omega))
      (by decide) count) (by omega)) (by omega)) ?_ ?_
  · cases side
    · exact .lit (by omega) (by omega)
    exact .plus (.peek (.lit (by omega) (by omega)) (by decide) size)
      (.peek (.lit (by omega) (by omega)) (by decide) count) (by omega)
  cases side <;> simp <;> omega

end

section

open Function (update)
open ruralDivisions_aux_expr (lit peek bin)

variable {u k d B : ℕ} {v : Fin k → Fin u} {side : Bool} {m M : ℕ → ℕ}

private theorem ruralDivisions_aux_listBaseRange (side : Bool) (u k : ℕ) :
    48+5*k < ruralDivisions_aux_listBase side u k ∧
    ruralDivisions_aux_listBase side u k+u+k ≤ 49+7*k+2*u := by
  cases side <;> simp [ruralDivisions_aux_listBase] <;> omega

theorem ruralDivisions_aux_columnRange (side : Bool) (e : Fin k) :
    23 < ruralDivisions_aux_column side+5*e.val ∧
    ruralDivisions_aux_column side+5*e.val ≤ 48+5*k := by
  cases side <;> simp [ruralDivisions_aux_column] <;> omega

private theorem ruralDivisions_aux_slotRead (side : Bool) (space : 49+7*k+2*u ≤ B)
    (size : m 4 = u) (count : m 6 = k) (e : Fin k) (x : Fin u) (pos : m 23 = e.val)
    (entry : m (ruralDivisions_aux_column side+5*e.val) = x.val) {s : ℕ} (hs : s ≤ 8) :
    ruralDivisions_aux_expr.read B m s (ruralDivisions_aux_slotExpr side)
      (ruralDivisions_aux_listBase side u k+x.val) := by
  have := ruralDivisions_aux_columnRange side e
  have lim := ruralDivisions_aux_listBaseRange side u k
  exact .plus (ruralDivisions_aux_listBaseRead side space size count (by omega))
    (.peek (.plus (.lit (by omega) (by omega)) (.times (.lit (by omega) (by omega))
      (.peek (.lit (by omega) (by omega)) (by decide) pos) (by omega)) (by omega))
      (.inr (by omega)) entry) (by omega)

private theorem ruralDivisions_aux_nextRead (side : Bool) (space : 49+7*k+2*u ≤ B)
    (size : m 4 = u) (count : m 6 = k) (e : Fin k) (pos : m 23 = e.val) :
    ruralDivisions_aux_expr.read B m 7 (ruralDivisions_aux_nextExpr side)
      (ruralDivisions_aux_listBase side u k+u+e.val) := by
  have lim := ruralDivisions_aux_listBaseRange side u k
  exact .plus (.plus (ruralDivisions_aux_listBaseRead side space size count (by decide))
    (.peek (.lit (by decide) (by omega)) (by decide) size) (by omega))
    (.peek (.lit (by decide) (by omega)) (by decide) pos) (by omega)

private theorem ruralDivisions_aux_succRead (room : 23 ≤ B) (pos : m 23 = d) (le : d+1 ≤ B) :
    ruralDivisions_aux_expr.read B m 8 ruralDivisions_aux_nextEdge (d+1) :=
  .plus (.peek (.lit (by decide) room) (by decide) pos) (.lit (by decide) (by omega)) le

private def ruralDivisions_aux_appended (side : Bool) (m : ℕ → ℕ) (e : Fin k) (x : Fin u) :=
  let b := ruralDivisions_aux_listBase side u k
  update (update (update m (b+u+e.val) (m (b+x.val))) (b+x.val) (e.val+1)) 23 (e.val+1)

private theorem ruralDivisions_aux_prependRun (side : Bool) (space : 49+7*k+2*u ≤ B)
    (unit : m 2 = 1) (size : m 4 = u) (count : m 6 = k)
    (e : Fin k) (x : Fin u) (pos : m 23 = e.val)
    (entry : m (ruralDivisions_aux_column side+5*e.val) = x.val) :
    ruralDivisions_aux_effect (ruralDivisions_aux_prependEdge side) B m
      (ruralDivisions_aux_prependEdge side).length (ruralDivisions_aux_appended side m e x) := by
  let b := ruralDivisions_aux_listBase side u k
  have lim : 48+5*k < b := (ruralDivisions_aux_listBaseRange side u k).1
  have range := ruralDivisions_aux_columnRange side e
  let n := update m (b+u+e.val) (m (b+x.val))
  let p := update n (b+x.val) (e.val+1)
  have before (j) (hj : j < b) : n j = m j := Function.update_of_ne (show j ≠ b+u+e.val by omega) _ _
  have after (j) (hj : j < b) : p j = m j :=
    (Function.update_of_ne (show j ≠ b+x.val by omega) _ n).trans (before j hj)
  have l := ruralDivisions_aux_effect.assign unit
    (ruralDivisions_aux_nextRead side space size count e pos)
    (.peek (ruralDivisions_aux_slotRead side space size count e x pos entry (s := 8) le_rfl)
      (.inr (show 23 ≤ b+x.val by omega)) rfl)
  have r := ruralDivisions_aux_effect.assign ((before 2 (by omega)).trans unit)
    (ruralDivisions_aux_slotRead side space ((before 4 (by omega)).trans size)
      ((before 6 (by omega)).trans count) e x ((before 23 (by omega)).trans pos)
      ((before _ (by omega)).trans entry) (s := 7) (by decide))
    (ruralDivisions_aux_succRead (by omega) ((before 23 (by omega)).trans pos) (by omega))
  have inc := ruralDivisions_aux_effect.assign ((after 2 (by omega)).trans unit)
    (.lit (by decide) (show 23 ≤ B by omega))
    (ruralDivisions_aux_succRead (by omega) ((after 23 (by omega)).trans pos) (by omega))
  exact l.seq (r.seq inc)

private structure ruralDivisions_aux_building (side : Bool) (v : Fin k → Fin u)
    (M : ℕ → ℕ) (d : ℕ) (m : ℕ → ℕ) : Prop where
  cursor : m 23 = d
  other : ∀ j, j ≠ 23 → (j < ruralDivisions_aux_listBase side u k ∨
    ruralDivisions_aux_listBase side u k+u+k ≤ j) → m j = M j
  heads : ∀ x : Fin u, m (ruralDivisions_aux_listBase side u k+x.val) =
    ruralDivisions_aux_heads v Set.univ d x
  links : ∀ e : Fin k, m (ruralDivisions_aux_listBase side u k+u+e.val) =
    ruralDivisions_aux_links v Set.univ d e

end

section

open Function (update)

variable {u k d B : ℕ} {v : Fin k → Fin u} {side : Bool} {m M : ℕ → ℕ}

private theorem ruralDivisions_aux_building.init
    (blank : ∀ j, ruralDivisions_aux_listBase side u k ≤ j →
      j < ruralDivisions_aux_listBase side u k+u+k → M j = 0) :
    ruralDivisions_aux_building side v M 0 (update M 23 0) := by
  let b := ruralDivisions_aux_listBase side u k
  have low : 48 + 5*k < b := (ruralDivisions_aux_listBaseRange side u k).1
  change ∀ j, b ≤ j → j < b+u+k → M j = 0 at blank
  refine ⟨Function.update_self ..,fun _ h _ ↦ Function.update_of_ne h _ _,?_,?_⟩
  · intro x
    rw [Function.update_of_ne (show b+x.val ≠ 23 by omega),blank (b+x.val) (by omega) (by omega)]
    simp [ruralDivisions_aux_heads,ruralDivisions_aux_occ,ruralDivisions_aux_link]
  intro e
  rw [Function.update_of_ne (show b+u+e.val ≠ 23 by omega),blank (b+u+e.val) (by omega) (by omega)]
  simp [ruralDivisions_aux_links]

private theorem ruralDivisions_aux_building.step (e : Fin k)
    (h : ruralDivisions_aux_building side v M e.val m) :
    ruralDivisions_aux_building side v M (e.val+1) (ruralDivisions_aux_appended side m e (v e)) := by
  let b := ruralDivisions_aux_listBase side u k
  have low : 48+5*k < b := (ruralDivisions_aux_listBaseRange side u k).1
  unfold ruralDivisions_aux_appended
  refine ⟨Function.update_self ..,?_,?_,?_⟩
  · intro j ne past
    change j < b ∨ b+u+k ≤ j at past
    rw [Function.update_of_ne ne,Function.update_of_ne (show j ≠ b+(v e).val by omega),
      Function.update_of_ne (show j ≠ b+u+e.val by omega)]
    exact h.other _ ne past
  · intro x
    rw [Function.update_of_ne (show b+x.val ≠ 23 by omega),
      ruralDivisions_aux_headStep,ite_eq_left (Set.mem_univ _)]
    by_cases same : x = v e
    · subst x; simp [b]
    have diff := mt Fin.ext same
    rw [Function.update_of_ne (show b+x.val ≠ b+(v e).val by omega),
      Function.update_of_ne (show b+x.val ≠ b+u+e.val by omega),Function.update_of_ne same,h.heads]
  intro f
  rw [Function.update_of_ne (show b+u+f.val ≠ 23 by omega),
    Function.update_of_ne (show b+u+f.val ≠ b+(v e).val by omega),ruralDivisions_aux_linkStep]
  by_cases same : f = e
  · subst f
    rw [Function.update_self,Function.update_self,h.heads]
  have diff := mt Fin.ext same
  rw [Function.update_of_ne (show b+u+f.val ≠ b+u+e.val by omega),Function.update_of_ne same,h.links]

end

section

open ruralDivisions_aux_expr (lit)

variable {u k B : ℕ} {v : Fin k → Fin u} {m : ℕ → ℕ}

def ruralDivisions_aux_passCost (side : Bool) (k : ℕ) :=
  (ruralDivisions_aux_assign (lit 23) (lit 0)).length +
    (k*((ruralDivisions_aux_prependEdge side).length+1)+1)

private theorem ruralDivisions_aux_pass (side : Bool) (space : 49+7*k+2*u ≤ B)
    (unit : m 2 = 1) (size : m 4 = u) (count : m 6 = k)
    (column : ∀ e : Fin k, m (ruralDivisions_aux_column side+5*e.val) = (v e).val)
    (clear : ∀ j, ruralDivisions_aux_listBase side u k ≤ j →
      j < ruralDivisions_aux_listBase side u k+u+k → m j = 0) :
    ∃ w, ruralDivisions_aux_effect (ruralDivisions_aux_edgeLoop (ruralDivisions_aux_prependEdge side))
      B m (ruralDivisions_aux_passCost side k) w ∧ ruralDivisions_aux_building side v m k w := by
  have lim := (ruralDivisions_aux_listBaseRange side u k).1
  apply ruralDivisions_aux_edgeLoopRun (I := ruralDivisions_aux_building side v m)
    unit count (by omega) (.init clear)
  · intro i _ w h
    exact ⟨h.cursor,(h.other 6 (by decide) (.inl (by omega))).trans count⟩
  intro i hi w h
  let e : Fin k := ⟨i,hi⟩
  have range := ruralDivisions_aux_columnRange side e
  have keep (j) (ne : j ≠ 23) (le : j ≤ 48+5*k) : w j = m j :=
    h.other j ne (.inl (by omega))
  exact ⟨_,ruralDivisions_aux_prependRun side space
    ((keep 2 (by decide) (by omega)).trans unit) ((keep 4 (by decide) (by omega)).trans size)
    ((keep 6 (by decide) (by omega)).trans count) e (v e) h.cursor
    ((keep _ range.1.ne' range.2).trans (column e)),h.step e⟩

def ruralDivisions_aux_passBoth :=
  (ruralDivisions_aux_edgeLoop (ruralDivisions_aux_prependEdge false)).seq
    (ruralDivisions_aux_edgeLoop (ruralDivisions_aux_prependEdge true))

end

namespace ruralDivisions_aux_instance

variable (i : ruralDivisions_aux_instance)

def endpoint (side : Bool) := if side then i.graph.head else i.graph.tail

structure indexed (B : ℕ) (m : ℕ → ℕ) : Prop where
  bound : ∀ j, m j ≤ B
  unit : m 2 = 1
  vertices : m 4 = i.u
  edges : m 6 = i.m
  entry : ∀ b (e : Fin i.m), m (ruralDivisions_aux_column b+5*e.val) = (i.endpoint b e).val
  term : ∀ k : Fin 4, m (42+5*i.m+2*k.val) = (i.corners k).val
  heads : ∀ b (x : Fin i.u), m (ruralDivisions_aux_listBase b i.u i.m+x.val) =
    ruralDivisions_aux_heads (i.endpoint b) Set.univ i.m x
  links : ∀ b (e : Fin i.m), m (ruralDivisions_aux_listBase b i.u i.m+i.u+e.val) =
    ruralDivisions_aux_links (i.endpoint b) Set.univ i.m e
  free : ∀ j, 49+7*i.m+2*i.u ≤ j → m j = 0

theorem passRun {B : ℕ} {m : ℕ → ℕ} (space : 49+7*i.m+2*i.u ≤ B)
    (data : i.loaded B m) :
    ∃ w, ruralDivisions_aux_runs ruralDivisions_aux_passBoth B m
      (ruralDivisions_aux_passCost false i.m + ruralDivisions_aux_passCost true i.m) w ∧
      i.indexed B w := by
  let a := ruralDivisions_aux_listBase false i.u i.m
  let b := ruralDivisions_aux_listBase true i.u i.m
  have low : a = 49+5*i.m := by simp [a,ruralDivisions_aux_listBase]
  have mid : b = a+i.u+i.m := by simp [b,ruralDivisions_aux_listBase,low,Nat.add_assoc]
  have high : b+i.u+i.m = 49+7*i.m+2*i.u := by omega
  obtain ⟨n,runL,l⟩ := ruralDivisions_aux_pass (v := i.graph.tail) false space
    data.unit data.vertices data.edges data.left (fun j (hj : a ≤ j) _ ↦ data.free _ (by omega))
  have keep (j) (ne : j ≠ 23) (le : j < a) := l.other j ne (.inl le)
  have clear (j) (hj : b ≤ j) (_ : j < b+i.u+i.m) : n j = 0 :=
    (l.other j (by omega) (.inr (by change a+i.u+i.m ≤ j; omega))).trans (data.free _ (by omega))
  obtain ⟨p,runR,r⟩ := ruralDivisions_aux_pass (v := i.graph.head) true space
    ((keep 2 (by decide) (by omega)).trans data.unit)
    ((keep 4 (by decide) (by omega)).trans data.vertices)
    ((keep 6 (by decide) (by omega)).trans data.edges)
    (fun e ↦ (keep (43+5*e.val) (by omega) (by omega)).trans (data.right e)) clear
  obtain ⟨w,run,bound,same⟩ := runL.seq runR m data.bound (fun _ _ ↦ rfl)
  have read (j) (hj : 23 < j) : w j = p j := (same _ (.inr hj.le)).symm
  have before (j) (hj : 23 < j) (lt : j < b) : w j = n j :=
    (read _ hj).trans (r.other _ hj.ne' (.inl lt))
  have fixed (j) (hj : j < 7 ∨ 23 < j) (lt : j < a) : w j = m j := by
    rw [← same _ (by omega),r.other _ (by omega) (.inl (show j < b by omega)),keep _ (by omega) lt]
  refine ⟨_,run,bound,(fixed 2 (by decide) (by omega)).trans data.unit,
    (fixed 4 (by decide) (by omega)).trans data.vertices,
    (fixed 6 (by decide) (by omega)).trans data.edges,?_,?_,?_,?_,?_⟩
  · intro side e
    have h := ruralDivisions_aux_columnRange side e
    rw [fixed _ (.inr h.1) (by omega)]
    cases side
    · exact data.left _
    exact data.right _
  · intro j
    exact (fixed _ (by omega) (by omega)).trans (data.term j)
  · intro side x
    cases side
    · exact (before (a+x.val) (by omega) (by omega)).trans (l.heads x)
    exact (read (b+x.val) (by omega)).trans (r.heads x)
  · intro side e
    cases side
    · exact (before (a+i.u+e.val) (by omega) (by omega)).trans (l.links e)
    exact (read (b+i.u+e.val) (by omega)).trans (r.links e)
  intro j hj
  rw [read _ (by omega),r.other _ (by omega) (.inr (show b+i.u+i.m ≤ j by omega)),
    l.other _ (by omega) (.inr (show a+i.u+i.m ≤ j by omega)),data.free j (by omega)]

end ruralDivisions_aux_instance

theorem ruralDivisions_aux_passTime (side : Bool) (k : ℕ) :
    ruralDivisions_aux_passCost side k ≤ ruralDivisions_aux_passCost side 1 * (k+1) := by
  let p := (ruralDivisions_aux_assign (.lit 23) (.lit 0)).length
  let t := (ruralDivisions_aux_prependEdge side).length
  change p+(k*(t+1)+1) ≤ (p+(1*(t+1)+1))*(k+1)
  nlinarith

section

open Function (update)

def ruralDivisions_aux_instance.limit (i : ruralDivisions_aux_instance) :=
  49+7*i.m+2*i.u

/-- The input cells and the links that remain fixed during the searches. -/
structure ruralDivisions_aux_instance.tables (i : ruralDivisions_aux_instance)
    (B : ℕ) (m : ℕ → ℕ) : Prop where
  room : i.limit ≤ B
  unit : m 2 = 1
  vertices : m 4 = i.u
  edges : m 6 = i.m
  entry : ∀ b (e : Fin i.m), m (ruralDivisions_aux_column b+5*e.val) = (i.endpoint b e).val
  term : ∀ k : Fin 4, m (42+5*i.m+2*k.val) = (i.corners k).val
  heads : ∀ b (x : Fin i.u), m (ruralDivisions_aux_listBase b i.u i.m+x.val) =
    ruralDivisions_aux_heads (i.endpoint b) Set.univ i.m x
  links : ∀ b (e : Fin i.m), m (ruralDivisions_aux_listBase b i.u i.m+i.u+e.val) =
    ruralDivisions_aux_links (i.endpoint b) Set.univ i.m e

namespace ruralDivisions_aux_instance

variable {i : ruralDivisions_aux_instance} {m : ℕ → ℕ} {B j : ℕ}

theorem indexed.tables (h : i.indexed B m) (room : i.limit ≤ B) : i.tables B m :=
  ⟨room,h.unit,h.vertices,h.edges,h.entry,h.term,h.heads,h.links⟩

theorem tables.change (h : i.tables B m) {n : ℕ → ℕ}
    (keep : ∀ j, j < 7 ∨ 39 ≤ j ∧ j < i.limit → n j = m j) :
    i.tables B n := by
  refine ⟨h.room,(keep 2 (.inl (by decide))).trans h.unit,(keep 4 (.inl (by decide))).trans h.vertices,
    (keep 6 (.inl (by decide))).trans h.edges,?_,?_,?_,?_⟩
  · intro b e
    apply Eq.trans _ (h.entry b e)
    apply keep
    cases b <;> simp [ruralDivisions_aux_column,limit] <;> omega
  · intro k
    exact (keep _ (by unfold limit; omega)).trans (h.term k)
  · intro b x
    have := ruralDivisions_aux_listBaseRange b i.u i.m
    exact (keep _ (by unfold limit; omega)).trans (h.heads b x)
  · intro b e
    have := ruralDivisions_aux_listBaseRange b i.u i.m
    exact (keep _ (by unfold limit; omega)).trans (h.links b e)

theorem tables.write (h : i.tables B m) (hj : 23 ≤ j ∧ j < 39 ∨ i.limit ≤ j) (v : ℕ) :
    i.tables B (update m j v) := by
  apply h.change
  intro k hk
  exact Function.update_of_ne (by unfold limit at *; omega) _ _

def row (i : ruralDivisions_aux_instance) (b : Bool) (x : Fin i.u) :=
  ruralDivisions_aux_occ (i.endpoint b) Set.univ x i.m

def incident (i : ruralDivisions_aux_instance) (x : Fin i.u) :=
  x :: ((i.row false x).map (i.endpoint true) ++ (i.row true x).map (i.endpoint false))

theorem rowOrder (i : ruralDivisions_aux_instance) (x : Fin i.u) :
    i.incident x = ruralDivisions_aux_neighbors i.graph (List.finRange i.m).reverse x := by
  simp [incident,row,ruralDivisions_aux_occ,endpoint,ruralDivisions_aux_neighbors,
    List.take_of_length_le]
  have eq (a b : Fin i.u) : @decide (a = b) (Classical.propDecidable _) = decide (a = b) :=
    congrArg (@decide (a = b)) (Subsingleton.elim _ _)
  simp only [eq]

private theorem nextLink (h : i.tables B m) {b : Bool} {x : Fin i.u} {e : Fin i.m}
    {r : List (Fin i.m)} (tail : e::r <:+ i.row b x) :
    i.endpoint b e = x ∧
    m (ruralDivisions_aux_listBase b i.u i.m+i.u+e.val) = ruralDivisions_aux_link r := by
  obtain ⟨p,hp⟩ := tail
  have hdrop : (ruralDivisions_aux_occ (i.endpoint b) Set.univ x i.m).drop p.length = e::r := by
    change (i.row b x).drop _ = _
    rw [← hp,List.drop_left]
  obtain ⟨eq,link⟩ := ruralDivisions_aux_occDrop Set.univ _ _ hdrop
  exact ⟨eq,(h.links b e).trans link⟩

end ruralDivisions_aux_instance
end

section

open ruralDivisions_aux_expr (lit peek)
local infixl:65 " +ᵣ " => ruralDivisions_aux_expr.bin ruralDivisions_aux_alu.add
local infixl:65 " -ᵣ " => ruralDivisions_aux_expr.bin ruralDivisions_aux_alu.sub
local infixl:70 " *ᵣ " => ruralDivisions_aux_expr.bin ruralDivisions_aux_alu.mul

def ruralDivisions_aux_firstPtr (b : Bool) (x : ruralDivisions_aux_expr) :=
  peek (ruralDivisions_aux_listBaseExpr b +ᵣ x)

private def ruralDivisions_aux_advancePtr (b : Bool) (p : ruralDivisions_aux_expr) :=
  peek (ruralDivisions_aux_listBaseExpr b +ᵣ peek (lit 4) +ᵣ (p -ᵣ lit 1))

private def ruralDivisions_aux_farEnd (b : Bool) (p : ruralDivisions_aux_expr) :=
  peek (lit (ruralDivisions_aux_column (!b)) +ᵣ lit 5 *ᵣ (p -ᵣ lit 1))

namespace ruralDivisions_aux_instance

variable {i : ruralDivisions_aux_instance} {B s : ℕ} {m : ℕ → ℕ}
    {p : ruralDivisions_aux_expr} {x : Fin i.u} {e : Fin i.m} {b : Bool}
    {r : List (Fin i.m)}

theorem tables.firstPtr (h : i.tables B m) (b : Bool) (hs : s ≤ 17)
    (v : ruralDivisions_aux_expr.read B m (s+1) p x.val) :
    ruralDivisions_aux_expr.read B m s (ruralDivisions_aux_firstPtr b p)
      (ruralDivisions_aux_link (i.row b x)) := by
  have room := h.room
  unfold limit at room
  have := ruralDivisions_aux_listBaseRange b i.u i.m
  exact .peek (.plus (ruralDivisions_aux_listBaseRead b room h.vertices h.edges hs) v (by omega))
    (.inr (by omega)) (h.heads b x)

private theorem tables.unpackPtr (h : i.tables B m) (hs : s ≤ 20)
    (v : ruralDivisions_aux_expr.read B m s p (ruralDivisions_aux_link (e::r))) :
    ruralDivisions_aux_expr.read B m s (p -ᵣ lit 1) e.val := by
  have room := h.room
  unfold limit at room
  have idx : ruralDivisions_aux_expr.read B m s (p -ᵣ lit 1) (e.val+1-1) :=
    .bin v (.lit (by omega) (by omega)) (by change e.val+1-1 ≤ B; omega)
  exact idx

private theorem tables.advancePtr (h : i.tables B m) (hs : s ≤ 17)
    (tail : e::r <:+ i.row b x)
    (v : ruralDivisions_aux_expr.read B m (s+1) p (ruralDivisions_aux_link (e::r))) :
    ruralDivisions_aux_expr.read B m s (ruralDivisions_aux_advancePtr b p)
      (ruralDivisions_aux_link r) := by
  have room := h.room
  unfold limit at room
  have := ruralDivisions_aux_listBaseRange b i.u i.m
  exact .peek (.plus (.plus (ruralDivisions_aux_listBaseRead b room h.vertices h.edges hs)
      (.peek (.lit (by omega) (by omega)) (by decide) h.vertices) (by omega))
    (h.unpackPtr (by omega) v) (by omega)) (.inr (by omega)) (nextLink h tail).2

private theorem tables.farEnd (h : i.tables B m) (b : Bool) (hs : s ≤ 17)
    (v : ruralDivisions_aux_expr.read B m (s+2) p (ruralDivisions_aux_link (e::r))) :
    ruralDivisions_aux_expr.read B m s (ruralDivisions_aux_farEnd b p)
      (i.endpoint (!b) e).val := by
  have room := h.room
  unfold limit at room
  have := ruralDivisions_aux_columnRange (!b) e
  exact .peek (.plus (.lit (by omega) (by omega))
    (.times (.lit (by omega) (by omega)) (h.unpackPtr (by omega) v) (by omega)) (by omega))
    (.inr (by omega)) (h.entry (!b) e)

end ruralDivisions_aux_instance
end

section

open Function (update)
open ruralDivisions_aux_fragment (seq atom)

variable {B i j t : ℕ} {m n : ℕ → ℕ} {a b : ruralDivisions_aux_fragment}
    {x y : ruralDivisions_aux_expr}

/-- A successful comparison leaves a positive right operand in cell 8.
The other branch clears it after executing its body, so the second
comparison executes exactly the complementary branch. -/
def ruralDivisions_aux_select (x y : ruralDivisions_aux_expr)
    (a b : ruralDivisions_aux_fragment) :=
  seq (x.emit 7) (seq (y.emit 8)
    (seq ((b.seq (atom (.sub 8 2 2))).unlessLT 7 8) (a.unlessLT 8 2)))

theorem ruralDivisions_aux_effect.empty :
    ruralDivisions_aux_effect .empty B m 0 m :=
  fun _ hi same ↦ ⟨_,.empty,hi,same⟩

theorem ruralDivisions_aux_effect.selectLeft
    (unit : m 2 = 1) (l : ruralDivisions_aux_expr.read B m 7 x i)
    (r : ruralDivisions_aux_expr.read B m 8 y j)
    (lt : i < j) (yes : ruralDivisions_aux_effect a B m t n) :
    ruralDivisions_aux_effect (ruralDivisions_aux_select x y a b) B m
      ((x.emit 7).length+((y.emit 8).length+(1+(t+1)))) n := by
  intro w bw kw
  obtain ⟨u,first,bu,ku,hl⟩ := l.run le_rfl unit bw kw
  obtain ⟨v,second,bv,kv,hr⟩ := r.run (by decide) unit bu (kw.trans ku)
  have same := (kw.trans ku).trans (fun z hz ↦ kv z (by omega))
  have guard : v 7 < v 8 := by rw [← kv 7 (by decide),hl,hr]; exact lt
  have pos : v 2 ≤ v 8 := by rw [← same 2 (by decide),unit,hr]; omega
  obtain ⟨p,run,bp,kp⟩ := yes v bv same
  exact ⟨_,first.seq (second.seq ((ruralDivisions_aux_runs.skip bv guard).seq
    (.enter bv pos run))),bp,kp⟩

theorem ruralDivisions_aux_effect.selectRight
    (unit : m 2 = 1) (l : ruralDivisions_aux_expr.read B m 7 x i)
    (r : ruralDivisions_aux_expr.read B m 8 y j)
    (le : j ≤ i) (no : ruralDivisions_aux_effect b B m t n) (one : n 2 = 1) :
    ruralDivisions_aux_effect (ruralDivisions_aux_select x y a b) B m
      ((x.emit 7).length+((y.emit 8).length+(t+1+1+1))) n := by
  intro w bw kw
  obtain ⟨u,first,bu,ku,hl⟩ := l.run le_rfl unit bw kw
  obtain ⟨v,second,bv,kv,hr⟩ := r.run (by decide) unit bu (kw.trans ku)
  have same := (kw.trans ku).trans (fun z hz ↦ kv z (by omega))
  have guard : v 8 ≤ v 7 := by rw [← kv 7 (by decide),hl,hr]; exact le
  obtain ⟨p,run,bp,kp⟩ := no v bv same
  have clear := ruralDivisions_aux_runs.write (op := .sub 8 2 2) (j := 8)
    bp (Nat.zero_le _) (fun _ ↦ by simp [GraphRAM.step])
  have zero : update p 8 0 8 < update p 8 0 2 := by
    simp [← kp 2 (by decide),one]
  have bound := ruralDivisions_aux_boundedWrite (j := 8) bp (Nat.zero_le _)
  refine ⟨_,first.seq (second.seq ((ruralDivisions_aux_runs.enter bv guard (run.seq clear)).seq
    (.skip bound zero))),bound,?_⟩
  intro z hz
  rw [Function.update_of_ne (show z ≠ 8 by omega),kp z hz]

theorem ruralDivisions_aux_effect.left
    (unit : m 2 = 1) (l : ruralDivisions_aux_expr.read B m 7 x i)
    (r : ruralDivisions_aux_expr.read B m 8 y j) (lt : i < j)
    (yes : ruralDivisions_aux_effect a B m a.length n) :
    ruralDivisions_aux_effect (ruralDivisions_aux_select x y a b) B m
      (ruralDivisions_aux_select x y a b).length n := by
  apply (ruralDivisions_aux_effect.selectLeft unit l r lt yes).mono
  simp only [ruralDivisions_aux_select,ruralDivisions_aux_fragment.seq,
    ruralDivisions_aux_fragment.unlessLT,ruralDivisions_aux_fragment.atom]
  omega

theorem ruralDivisions_aux_effect.right
    (unit : m 2 = 1) (l : ruralDivisions_aux_expr.read B m 7 x i)
    (r : ruralDivisions_aux_expr.read B m 8 y j) (le : j ≤ i)
    (no : ruralDivisions_aux_effect b B m b.length n) (one : n 2 = 1) :
    ruralDivisions_aux_effect (ruralDivisions_aux_select x y a b) B m
      (ruralDivisions_aux_select x y a b).length n := by
  apply (ruralDivisions_aux_effect.selectRight unit l r le no one).mono
  simp only [ruralDivisions_aux_select,ruralDivisions_aux_fragment.seq,
    ruralDivisions_aux_fragment.unlessLT,ruralDivisions_aux_fragment.atom]
  omega

end

section

open Function (update)
open ruralDivisions_aux_expr (lit peek)
open ruralDivisions_aux_fragment (seq)

/-- Each cursor has a self entry for the split arc and two lists of
incidences. The lists preserve their suffixes when a child is visited. -/
private inductive ruralDivisions_aux_instance.tip (i : ruralDivisions_aux_instance)
    (x : Fin i.u) : List (Fin i.u) → ℕ → ℕ → ℕ → Prop
  | fresh : tip i x (i.incident x) 1 (ruralDivisions_aux_link (i.row false x))
      (ruralDivisions_aux_link (i.row true x))
  | rest {l r} (hl : l <:+ i.row false x) (hr : r <:+ i.row true x) :
      tip i x (l.map (i.endpoint true) ++ r.map (i.endpoint false)) 0
        (ruralDivisions_aux_link l) (ruralDivisions_aux_link r)

private def ruralDivisions_aux_resetTip :=
  seq (ruralDivisions_aux_assign (lit 24) (lit 1))
    (seq (ruralDivisions_aux_assign (lit 25) (ruralDivisions_aux_firstPtr false (peek (lit 23))))
      (ruralDivisions_aux_assign (lit 26) (ruralDivisions_aux_firstPtr true (peek (lit 23)))))

private def ruralDivisions_aux_readSide (b : Bool) :=
  let j := if b then 26 else 25
  seq (ruralDivisions_aux_assign (lit 27) (ruralDivisions_aux_farEnd b (peek (lit j))))
    (ruralDivisions_aux_assign (lit j) (ruralDivisions_aux_advancePtr b (peek (lit j))))

def ruralDivisions_aux_readTip :=
  ruralDivisions_aux_select (peek (lit 24)) (lit 1)
    (ruralDivisions_aux_select (peek (lit 25)) (lit 1)
      (ruralDivisions_aux_select (peek (lit 26)) (lit 1)
        (ruralDivisions_aux_assign (lit 27) (peek (lit 4))) (ruralDivisions_aux_readSide true))
      (ruralDivisions_aux_readSide false))
    (seq (ruralDivisions_aux_assign (lit 27) (peek (lit 23))) (ruralDivisions_aux_assign (lit 24) (lit 0)))

namespace ruralDivisions_aux_instance

variable {i : ruralDivisions_aux_instance} {m : ℕ → ℕ} {B : ℕ} {x : Fin i.u}

private theorem tables.resetTip (h : i.tables B m) (vertex : m 23 = x.val) :
    ∃ n, ruralDivisions_aux_effect ruralDivisions_aux_resetTip B m ruralDivisions_aux_resetTip.length n ∧
      (∀ j, j < 24 ∨ 26 < j → n j = m j) ∧ i.tip x (i.incident x) (n 24) (n 25) (n 26) := by
  have room := h.room
  unfold limit at room
  let a := ruralDivisions_aux_link (i.row false x)
  let b := ruralDivisions_aux_link (i.row true x)
  let p := update m 24 1
  let q := update p 25 a
  have hp : i.tables B p := h.write (.inl (by decide)) 1
  have hq : i.tables B q := hp.write (.inl (by decide)) a
  have init := ruralDivisions_aux_effect.assign h.unit (.lit (by decide) (show 24 ≤ B by omega))
    (.lit (by decide) (show 1 ≤ B by omega))
  have l := ruralDivisions_aux_effect.assign hp.unit (.lit (by decide) (show 25 ≤ B by omega))
    (hp.firstPtr false (by decide) (x := x) (p := peek (lit 23))
      (.peek (.lit (by decide) (by omega)) (by decide) (by simp [p,vertex])))
  have r := ruralDivisions_aux_effect.assign hq.unit (.lit (by decide) (show 26 ≤ B by omega))
    (hq.firstPtr true (by decide) (x := x) (p := peek (lit 23))
      (.peek (.lit (by decide) (by omega)) (by decide) (by simp [q,p,vertex])))
  refine ⟨_,init.seq (l.seq r),?_,?_⟩
  · intro j hj
    simp [q,p,show j ≠ 24 by omega,show j ≠ 25 by omega,show j ≠ 26 by omega]
  simp [q,p]
  exact .fresh

private theorem tables.readSide (h : i.tables B m) {b : Bool} {e : Fin i.m}
    {r : List (Fin i.m)} (tail : e::r <:+ i.row b x)
    (ptr : m (if b then 26 else 25) = ruralDivisions_aux_link (e::r)) :
    ruralDivisions_aux_effect (ruralDivisions_aux_readSide b) B m
      (ruralDivisions_aux_readSide b).length
      (update (update m 27 (i.endpoint (!b) e).val) (if b then 26 else 25) (ruralDivisions_aux_link r)) := by
  have room := h.room
  unfold limit at room
  let j := if b then 26 else 25
  have pos : 25 ≤ j ∧ j ≤ 26 := by unfold j; split <;> omega
  let p := update m 27 (i.endpoint (!b) e).val
  have hp : i.tables B p := h.write (.inl (by decide)) _
  have keep : p j = ruralDivisions_aux_link (e::r) :=
    (Function.update_of_ne (show j ≠ 27 by omega) _ _).trans ptr
  have first := ruralDivisions_aux_effect.assign h.unit (.lit (by decide) (show 27 ≤ B by omega))
    (h.farEnd b (e := e) (r := r) (p := peek (lit j)) (by decide)
      (.peek (.lit (by decide) (by omega)) (.inr (by omega)) ptr))
  have next := ruralDivisions_aux_effect.assign hp.unit (.lit (by decide) (show j ≤ B by omega))
    (hp.advancePtr (p := peek (lit j)) (by decide) tail
      (.peek (.lit (by decide) (by omega)) (.inr (by omega)) keep))
  exact first.seq next

end ruralDivisions_aux_instance
end

section

open Function (update)
open ruralDivisions_aux_expr (lit peek)

private theorem ruralDivisions_aux_effect.zeroBranch {a b : ruralDivisions_aux_fragment}
    {B j : ℕ} {m n : ℕ → ℕ} (unit : m 2 = 1)
    (lo : 23 ≤ j) (hi : j ≤ B) (zero : m j = 0) (yes : ruralDivisions_aux_effect a B m a.length n) :
    ruralDivisions_aux_effect (ruralDivisions_aux_select (peek (lit j)) (lit 1) a b) B m
      (ruralDivisions_aux_select (peek (lit j)) (lit 1) a b).length n :=
  .left unit (.peek (.lit (by decide) hi) (.inr lo) zero) (.lit (by decide) (by omega))
    (by decide) yes

private theorem ruralDivisions_aux_effect.posBranch {a b : ruralDivisions_aux_fragment}
    {B j : ℕ} {m n : ℕ → ℕ} (unit : m 2 = 1)
    (lo : 23 ≤ j) (hi : j ≤ B) (pos : 1 ≤ m j) (no : ruralDivisions_aux_effect b B m b.length n)
    (one : n 2 = 1) :
    ruralDivisions_aux_effect (ruralDivisions_aux_select (peek (lit j)) (lit 1) a b) B m
      (ruralDivisions_aux_select (peek (lit j)) (lit 1) a b).length n :=
  .right unit (.peek (.lit (by decide) hi) (.inr lo) rfl) (.lit (by decide) (by omega))
    pos no one

namespace ruralDivisions_aux_instance

variable {i : ruralDivisions_aux_instance} {m : ℕ → ℕ} {B : ℕ} {x : Fin i.u}

private theorem tables.readTip (h : i.tables B m) (vertex : m 23 = x.val)
    {l : List (Fin i.u)} (q : i.tip x l (m 24) (m 25) (m 26)) :
    ∃ n, ruralDivisions_aux_effect ruralDivisions_aux_readTip B m ruralDivisions_aux_readTip.length n ∧
      (∀ j, j < 24 ∨ 27 < j → n j = m j) ∧
      n 27 = (l.head?.map Fin.val).getD i.u ∧ i.tip x l.tail (n 24) (n 25) (n 26) := by
  have room := h.room
  unfold limit at room
  generalize a : m 24 = d at q
  generalize b : m 25 = f at q
  generalize c : m 26 = g at q
  cases q with
  | fresh =>
    let p := update m 27 x.val
    have one : p 2 = 1 := by simp [p,h.unit]
    have write := ruralDivisions_aux_effect.assign h.unit
      (.lit (by decide) (show 27 ≤ B by omega))
      (.peek (.lit (by decide) (show 23 ≤ B by omega)) (by decide) vertex)
    have clear := ruralDivisions_aux_effect.assign one
      (.lit (by decide) (show 24 ≤ B by omega)) (.lit (by decide) (Nat.zero_le _))
    refine ⟨update p 24 0,?_,?_,by simp [p,incident],?_⟩
    · apply ruralDivisions_aux_effect.posBranch h.unit (by decide) (by omega) a.ge
      · exact write.seq clear
      simp [p,h.unit]
    · intro j hj
      simp [p,show j ≠ 24 by omega,show j ≠ 27 by omega]
    simp only [p,incident,List.tail_cons,Function.update_self]
    simp [b,c]
    exact .rest List.suffix_rfl List.suffix_rfl
  | @rest l r hl hr =>
    cases l with
    | cons e l =>
      let n := update (update m 27 (i.endpoint true e).val) 25 (ruralDivisions_aux_link l)
      refine ⟨n,?_,?_,by simp [n],?_⟩
      · apply ruralDivisions_aux_effect.zeroBranch h.unit (by decide) (by omega) a
        apply ruralDivisions_aux_effect.posBranch h.unit (by decide) (by omega)
          (by rw [b]; exact Nat.succ_pos _)
        · exact h.readSide hl b
        simp [n,h.unit]
      · intro j hj
        simp [n,show j ≠ 25 by omega,show j ≠ 27 by omega]
      simp [n,a,c]
      exact .rest ((List.suffix_cons _ _).trans hl) hr
    | nil =>
      cases r with
      | cons e r =>
        let n := update (update m 27 (i.endpoint false e).val) 26 (ruralDivisions_aux_link r)
        refine ⟨n,?_,?_,by simp [n],?_⟩
        · apply ruralDivisions_aux_effect.zeroBranch h.unit (by decide) (by omega) a
          apply ruralDivisions_aux_effect.zeroBranch h.unit (by decide) (by omega) b
          apply ruralDivisions_aux_effect.posBranch h.unit (by decide) (by omega)
            (by rw [c]; exact Nat.succ_pos _)
          · exact h.readSide hr c
          simp [n,h.unit]
        · intro j hj
          simp [n,show j ≠ 26 by omega,show j ≠ 27 by omega]
        simp [n,a,b]
        exact .rest hl ((List.suffix_cons _ _).trans hr)
      | nil =>
        refine ⟨update m 27 i.u,?_,?_,by simp,?_⟩
        · apply ruralDivisions_aux_effect.zeroBranch h.unit (by decide) (by omega) a
          apply ruralDivisions_aux_effect.zeroBranch h.unit (by decide) (by omega) b
          apply ruralDivisions_aux_effect.zeroBranch h.unit (by decide) (by omega) c
          exact ruralDivisions_aux_effect.assign h.unit
            (.lit (by decide) (by omega)) (.peek (.lit (by decide) (by omega)) (by decide) h.vertices)
        · intro j hj
          simp [show j ≠ 27 by omega]
        simp [a,b,c]
        exact .rest hl hr

end ruralDivisions_aux_instance
end

section

variable {W : Type} {N : W → List W} {F C : W → W → ℤ} {K : Set W}

/-- Only the vertex stack needs to be kept during an augmenting search.
Reading the stack from the source recovers all of the intermediate flows. -/
def ruralDivisions_aux_replay (F : W → W → ℤ) : List W → W → W → ℤ
  | [] => F
  | [_] => F
  | y::x::l => ruralDivisions_aux_push (ruralDivisions_aux_replay F (x::l)) x y

def ruralDivisions_aux_saved (F : W → W → ℤ) :
    List (ruralDivisions_aux_frame W) → Prop
  | [] => True
  | (x,L,_)::t => L = ruralDivisions_aux_replay F (x::t.map Prod.fst) ∧ ruralDivisions_aux_saved F t

private theorem ruralDivisions_aux_saved.step (A : Set W) (l : List (ruralDivisions_aux_frame W))
    (h : ruralDivisions_aux_saved F l) :
    ruralDivisions_aux_saved F (ruralDivisions_aux_advance N C F K (A,l)).2 := by
  rcases l with _ | ⟨⟨x,L,r⟩,t⟩
  · exact h
  rw [ruralDivisions_aux_saved] at h
  by_cases stop : x ∈ K
  · simp only [ruralDivisions_aux_advance,ite_eq_left stop,ruralDivisions_aux_saved]
    exact h
  cases r with
  | nil => simpa only [ruralDivisions_aux_advance,ite_eq_right stop] using h.2
  | cons y ys =>
    simp only [ruralDivisions_aux_advance,ite_eq_right stop]
    split
    · rw [ruralDivisions_aux_saved,List.map_cons,ruralDivisions_aux_replay]
      exact ⟨congrArg (fun Z ↦ ruralDivisions_aux_push Z x y) h.1,h⟩
    exact h

theorem ruralDivisions_aux_saved.search (s : W) (j : ℕ) :
    ruralDivisions_aux_saved F (ruralDivisions_aux_search N C F s K j).2 := by
  induction j with
  | zero => exact ⟨rfl,trivial⟩
  | succ j ih =>
    rw [ruralDivisions_aux_search,Function.iterate_succ_apply']
    exact ruralDivisions_aux_saved.step _ _ ih

end

section

variable {W : Type} [Fintype W] {N : W → List W} {F C : W → W → ℤ} {K : Set W}

theorem ruralDivisions_aux_stackLength (s : W) (j : ℕ) :
    (ruralDivisions_aux_search N C F s K j).2.length ≤ Fintype.card W := by
  let q := ruralDivisions_aux_search N C F s K
  have inv (i) : (q i).2.length ≤ (q i).1.ncard := by
    induction i with
    | zero =>
      change 1 ≤ ({s} : Set W).ncard
      simp
    | succ i ih =>
      rw [show q (i+1) = ruralDivisions_aux_advance N C F K (q i) from
        Function.iterate_succ_apply' _ _ _]
      generalize q i = z at ih ⊢
      rcases z with ⟨A,_ | ⟨⟨x,L,l⟩,t⟩⟩
      · exact ih
      by_cases stop : x ∈ K
      · simpa only [ruralDivisions_aux_advance,ite_eq_left stop] using ih
      cases l with
      | nil =>
        simp only [ruralDivisions_aux_advance,ite_eq_right stop]
        exact (Nat.le_succ _).trans ih
      | cons y ys =>
        simp only [ruralDivisions_aux_advance,ite_eq_right stop]
        split
        next h =>
          rw [Set.ncard_insert_of_notMem h.1]
          exact Nat.succ_le_succ ih
        exact ih
  exact (inv j).trans (by simpa using Set.ncard_le_ncard (Set.subset_univ (q j).1))

end

section

open Function (update)
open ruralDivisions_aux_expr (lit peek)
local infixl:65 " +ᵣ " => ruralDivisions_aux_expr.bin ruralDivisions_aux_alu.add

/-- Frame fields occupy cells 23 to 28. Cell 29 points to the saved
frame. The same instructions with source and target exchanged restore it. -/
private def ruralDivisions_aux_atFrame (external : Bool) (d : ℕ) :=
  if external then peek (lit 29) +ᵣ lit d else lit (23+d)

def ruralDivisions_aux_blockMove (save : Bool) : ℕ → ruralDivisions_aux_fragment
  | 0 => .empty
  | d+1 => (ruralDivisions_aux_blockMove save d).seq (ruralDivisions_aux_assign
      (ruralDivisions_aux_atFrame save d) (peek (ruralDivisions_aux_atFrame (!save) d)))

private def ruralDivisions_aux_frameBase (external : Bool) (b : ℕ) :=
  if external then b else 23

variable {m : ℕ → ℕ} {B s b d : ℕ}

private theorem ruralDivisions_aux_atFrameRead (external : Bool) (addr : m 29 = b)
    (low : 49 ≤ b) (room : b+6 ≤ B) (hd : d < 6) (hs : s ≤ 8) :
    ruralDivisions_aux_expr.read B m s (ruralDivisions_aux_atFrame external d)
      (ruralDivisions_aux_frameBase external b+d) := by
  cases external
  · exact .lit (by omega) (by omega)
  change ruralDivisions_aux_expr.read B m s _ (b+d)
  exact .plus (.peek (.lit (by omega) (by omega)) (by decide) addr)
    (.lit (by omega) (by omega)) (by omega)

private theorem ruralDivisions_aux_blockMoveRun (save : Bool) (unit : m 2 = 1) (addr : m 29 = b)
    (low : 49 ≤ b) (room : b+6 ≤ B) (hd : d ≤ 6) :
    ∃ n, ruralDivisions_aux_effect (ruralDivisions_aux_blockMove save d) B m
      (ruralDivisions_aux_blockMove save d).length n ∧
      (∀ j, j < ruralDivisions_aux_frameBase save b ∨ ruralDivisions_aux_frameBase save b+d ≤ j →
        n j = m j) ∧
      ∀ j < d, n (ruralDivisions_aux_frameBase save b+j) = m (ruralDivisions_aux_frameBase (!save) b+j) := by
  let dst := ruralDivisions_aux_frameBase save b
  let src := ruralDivisions_aux_frameBase (!save) b
  have places : (dst = b ∧ src = 23) ∨ (dst = 23 ∧ src = b) := by
    cases save <;> simp [src,dst,ruralDivisions_aux_frameBase]
  induction d with
  | zero => exact ⟨m,.empty,fun _ _ ↦ rfl,fun _ h ↦ (Nat.not_lt_zero _ h).elim⟩
  | succ d ih =>
    obtain ⟨n,run,keep,saved⟩ := ih (by omega)
    have unit' : n 2 = 1 := (keep 2 (by change 2 < dst ∨ dst+d ≤ 2; omega)).trans unit
    have addr' : n 29 = b := (keep 29 (by change 29 < dst ∨ dst+d ≤ 29; omega)).trans addr
    have value : n (src+d) = m (src+d) :=
      keep _ (by change src+d < dst ∨ dst+d ≤ src+d; omega)
    have step := ruralDivisions_aux_effect.assign unit'
      (ruralDivisions_aux_atFrameRead save addr' low room (d := d) hd (by decide))
      (.peek (ruralDivisions_aux_atFrameRead (!save) addr' low room (d := d) hd (by decide))
        (.inr (show 23 ≤ src+d by omega)) value)
    refine ⟨_,run.seq step,?_,?_⟩
    · intro j hj
      change j < dst ∨ dst+(d+1) ≤ j at hj
      rw [Function.update_of_ne (show j ≠ dst+d by omega)]
      exact keep _ (by change j < dst ∨ dst+d ≤ j; omega)
    intro j hj
    by_cases last : j = d
    · subst j; exact Function.update_self ..
    rw [Function.update_of_ne (show dst+j ≠ dst+d by omega)]
    exact saved _ (by omega)

end

namespace ruralDivisions_aux_instance

abbrev node (i : ruralDivisions_aux_instance) := Fin i.u × Bool

abbrev frames (i : ruralDivisions_aux_instance) :=
  List (ruralDivisions_aux_frame i.node)

def arrive (i : ruralDivisions_aux_instance) (split : Bool) (x : i.node) (y : Fin i.u) :
    i.node := (y,if split then !x.2 else x.2)

def neighbors (i : ruralDivisions_aux_instance) (split : Bool) (x : i.node) :=
  (i.incident x.1).map (i.arrive split x)

theorem splitNeighbors (i : ruralDivisions_aux_instance) :
    i.neighbors true = ruralDivisions_aux_lists i.graph (List.finRange i.m).reverse := by
  funext x
  simp only [neighbors,rowOrder]
  rfl

/-- A saved frame contains the current vertex, its side and the rest of
the two incidence lists. The prospective flow is recovered by replay. -/
structure slot (i : ruralDivisions_aux_instance) (split : Bool) (m : ℕ → ℕ)
    (a : ℕ) (x : i.node) (l : List i.node) : Prop where
  atV : m a = x.1.val
  side : m (a+5) = x.2.toNat
  pending : ∃ r, l = r.map (i.arrive split x) ∧ i.tip x.1 r (m (a+1)) (m (a+2)) (m (a+3))

def stack (i : ruralDivisions_aux_instance) (split : Bool) (m : ℕ → ℕ) (base : ℕ) :
    i.frames → Prop
  | [] => True
  | (x,_,l)::r => i.slot split m (base+6*(r.length+1)) x l ∧ i.stack split m base r

variable {i : ruralDivisions_aux_instance} {B a b : ℕ} {m n : ℕ → ℕ} {split : Bool}
    {x : i.node} {l : List i.node} {r : i.frames}

private theorem slot.copy (old : i.slot split m a x l)
    (copy : ∀ j < 6, n (b+j) = m (a+j)) : i.slot split n b x l := by
  refine ⟨(copy 0 (by decide)).trans old.atV,(copy 5 (by decide)).trans old.side,?_⟩
  rw [copy 1 (by decide),copy 2 (by decide),copy 3 (by decide)]
  exact old.pending

theorem stack.keep (old : i.stack split m b r)
    (same : ∀ j, b+6 ≤ j → j < b+6*(r.length+1) → n j = m j) : i.stack split n b r := by
  induction r with
  | nil => trivial
  | cons f t ih =>
    rcases f with ⟨x,L,l⟩
    rw [stack] at old ⊢
    rw [List.length_cons] at same
    exact ⟨old.1.copy (fun j hj ↦ same _ (by omega) (by omega)),
      ih old.2 (fun j hj le ↦ same j hj (by omega))⟩

private theorem tables.working (h : i.tables B m) (keep : ∀ j, j < 23 ∨ 29 ≤ j → n j = m j) :
    i.tables B n := by
  apply h.change
  exact fun j hj ↦ keep j (by omega)

theorem tables.restore (h : i.tables B m) (frame : i.slot split m a x l)
    (addr : m 29 = a) (low : i.limit ≤ a) (space : a+6 ≤ B) :
    ∃ n, ruralDivisions_aux_effect (ruralDivisions_aux_blockMove false 6) B m
        (ruralDivisions_aux_blockMove false 6).length n ∧
      (∀ j, j < 23 ∨ 29 ≤ j → n j = m j) ∧ i.slot split n 23 x l := by
  obtain ⟨n,run,keep,copy⟩ := ruralDivisions_aux_blockMoveRun false h.unit addr
    (by unfold limit at low; omega) space le_rfl
  exact ⟨n,run,keep,frame.copy copy⟩

theorem tables.store (h : i.tables B m) (frame : i.slot split m 23 x l)
    (addr : m 29 = a) (low : i.limit ≤ a) (space : a+6 ≤ B) :
    ∃ n, ruralDivisions_aux_effect (ruralDivisions_aux_blockMove true 6) B m
        (ruralDivisions_aux_blockMove true 6).length n ∧
      (∀ j, j < a ∨ a+6 ≤ j → n j = m j) ∧ i.slot split n a x l := by
  obtain ⟨n,run,keep,copy⟩ := ruralDivisions_aux_blockMoveRun true h.unit addr
    (by unfold limit at low; omega) space le_rfl
  exact ⟨n,run,keep,frame.copy copy⟩

end ruralDivisions_aux_instance

namespace ruralDivisions_aux_instance

variable {i : ruralDivisions_aux_instance} {B a : ℕ} {m n : ℕ → ℕ}
    {split : Bool} {x : i.node} {l : List i.node}

theorem slot.look (frame : i.slot split m 23 x l) (h : i.tables B m) :
    ∃ n, ruralDivisions_aux_effect ruralDivisions_aux_readTip B m ruralDivisions_aux_readTip.length n ∧
      (∀ j, j < 24 ∨ 27 < j → n j = m j) ∧ i.slot split n 23 x l.tail ∧
      ((l = [] ∧ n 27 = i.u) ∨ ∃ y t, l = i.arrive split x y :: t ∧ n 27 = y.val) := by
  obtain ⟨r,rfl,tip⟩ := frame.pending
  obtain ⟨p,run,keep,val,rest⟩ := h.readTip frame.atV tip
  refine ⟨p,run,keep,⟨(keep _ (by decide)).trans frame.atV,
    (keep _ (by decide)).trans frame.side,r.tail,?_,rest⟩,?_⟩
  · cases r <;> rfl
  cases r with
  | nil => exact .inl ⟨rfl,val⟩
  | cons y t => exact .inr ⟨y,_,rfl,val⟩

/-- Reading a nonempty incidence list yields an actual neighboring
vertex and advances precisely the top frame. -/
private theorem tip.subset {r : List (Fin i.u)} {a b c : ℕ}
    (h : i.tip x.1 r a b c) : r ⊆ i.incident x.1 := by
  cases h with
  | fresh => exact fun _ h ↦ h
  | rest hl hr =>
    intro y hy
    apply List.mem_cons_of_mem
    rcases List.mem_append.mp hy with l|r
    · obtain ⟨z,hz,eq⟩ := List.mem_map.mp l
      exact List.mem_append_left _ (List.mem_map.mpr ⟨z,hl.subset hz,eq⟩)
    obtain ⟨z,hz,eq⟩ := List.mem_map.mp r
    exact List.mem_append_right _ (List.mem_map.mpr ⟨z,hr.subset hz,eq⟩)

theorem slot.subset (h : i.slot split m a x l) : l ⊆ i.neighbors split x := by
  obtain ⟨r,rfl,tip⟩ := h.pending
  intro z hz
  obtain ⟨y,hy,eq⟩ := List.mem_map.mp hz
  exact List.mem_map.mpr ⟨_,tip.subset (x := x) hy,eq⟩

def pop := ruralDivisions_aux_assign (.lit 29)
  (.bin .sub (.peek (.lit 29)) (.lit 6))

theorem tables.pop (h : i.tables B m) (addr : m 29 = a+6) (le : a ≤ B) :
    ruralDivisions_aux_effect ruralDivisions_aux_instance.pop B m
      ruralDivisions_aux_instance.pop.length (Function.update m 29 a) := by
  have room := h.room
  unfold limit at room
  have value : ruralDivisions_aux_expr.read B m 8
      (.bin .sub (.peek (.lit 29)) (.lit 6)) (a+6-6) :=
    .bin (.peek (.lit (by decide) (by omega)) (by decide) addr)
      (.lit (by decide) (by omega)) (by change a+6-6 ≤ B; omega)
  rw [Nat.add_sub_cancel] at value
  exact .assign h.unit (.lit (by decide) (by omega)) value

end ruralDivisions_aux_instance

namespace ruralDivisions_aux_instance

open Function (update)
open ruralDivisions_aux_fragment (seq)
open ruralDivisions_aux_expr (lit peek)

private def pushSlot :=
  seq ruralDivisions_aux_resetTip
    (seq (ruralDivisions_aux_assign (lit 29) (.bin .add (peek (lit 29)) (lit 6)))
      (ruralDivisions_aux_blockMove true 6))

variable {i : ruralDivisions_aux_instance} {B a : ℕ} {m : ℕ → ℕ}
    {split : Bool} {x : i.node} {r : i.frames}

private theorem tables.pushSlot (h : i.tables B m) (split : Bool) (x : i.node)
    (site : m 23 = x.1.val) (side : m 28 = x.2.toNat)
    (addr : m 29 = a) (lo : i.limit ≤ a) (room : a+12 ≤ B) :
    ∃ n, ruralDivisions_aux_effect ruralDivisions_aux_instance.pushSlot B m
        ruralDivisions_aux_instance.pushSlot.length n ∧
      n 29 = a+6 ∧ i.slot split n (a+6) x (i.neighbors split x) ∧
      ∀ j, (j < 24 ∨ 26 < j) → j ≠ 29 → (j < a+6 ∨ a+12 ≤ j) → n j = m j := by
  have low : 49 ≤ a := by unfold limit at lo; omega
  obtain ⟨p,reset,hold,tip⟩ := h.resetTip site
  have hp : i.tables B p := h.working (fun j hj ↦ hold j (by omega))
  let q := update p 29 (a+6)
  have hq : i.tables B q := hp.write (.inl (by decide)) _
  have reg : p 29 = a := (hold 29 (by decide)).trans addr
  have incr := ruralDivisions_aux_effect.assign hp.unit
    (.lit (by decide) (show 29 ≤ B by omega))
    (.plus (.peek (.lit (by decide) (show 29 ≤ B by omega)) (by decide) reg)
      (.lit (by decide) (show 6 ≤ B by omega)) (by omega))
  have fresh : i.slot split q 23 x (i.neighbors split x) := by
    have eq : i.slot split p 23 x (i.neighbors split x) :=
      ⟨(hold _ (by decide)).trans site,(hold _ (by decide)).trans side,_,rfl,tip⟩
    exact eq.copy (fun j hj ↦ Function.update_of_ne (by omega) _ _)
  obtain ⟨n,move,keep,slot⟩ := hq.store fresh (show q 29 = a+6 from Function.update_self ..)
    (by omega) (by omega)
  refine ⟨n,reset.seq (incr.seq move),(keep _ (by omega)).trans (Function.update_self ..),slot,?_⟩
  intro j work ne outside
  rw [keep _ (by omega),show q j = p j from Function.update_of_ne ne _ _,hold j work]

private def descend (split : Bool) :=
  let side := if split then ruralDivisions_aux_expr.bin .sub (lit 1) (peek (lit 28)) else peek (lit 28)
  seq (ruralDivisions_aux_assign (lit 23) (peek (lit 27)))
    (seq (ruralDivisions_aux_assign (lit 28) side) pushSlot)

private theorem tables.descend (h : i.tables B m) (split : Bool) (x : i.node) (y : Fin i.u)
    (site : m 27 = y.val) (side : m 28 = x.2.toNat)
    (addr : m 29 = a) (lo : i.limit ≤ a) (room : a+12 ≤ B) :
    ∃ n, ruralDivisions_aux_effect (ruralDivisions_aux_instance.descend split) B m
        (ruralDivisions_aux_instance.descend split).length n ∧
      n 29 = a+6 ∧ i.slot split n (a+6) (i.arrive split x y) (i.neighbors split (i.arrive split x y)) ∧
      ∀ j, (j < 23 ∨ 29 < j) → (j < a+6 ∨ a+12 ≤ j) → n j = m j := by
  have low : 49 ≤ a := by unfold limit at lo; omega
  let p := update m 23 y.val
  let q := update p 28 (i.arrive split x y).2.toNat
  have hp : i.tables B p := h.write (.inl (by decide)) _
  have hq : i.tables B q := hp.write (.inl (by decide)) _
  have first := ruralDivisions_aux_effect.assign h.unit (.lit (by decide) (show 23 ≤ B by omega))
    (.peek (.lit (by decide) (show 27 ≤ B by omega)) (by decide) site)
  have read : ruralDivisions_aux_expr.read B p 8 (peek (lit 28)) x.2.toNat :=
    .peek (.lit (by decide) (by omega)) (by decide) (by simp [p,side])
  have val : ruralDivisions_aux_expr.read B p 8
      (if split then ruralDivisions_aux_expr.bin .sub (lit 1) (peek (lit 28)) else peek (lit 28))
      (i.arrive split x y).2.toNat := by
    cases split
    · exact read
    have eq : (i.arrive true x y).2.toNat = 1-x.2.toNat := by
      simp only [arrive,ite_true]
      cases x.2 <;> rfl
    rw [eq]
    exact .bin (.lit (by decide) (by omega))
      (.peek (.lit (by decide) (by omega)) (by decide) (by simp [p,side]))
      (by change 1-x.2.toNat ≤ B; omega)
  have second := ruralDivisions_aux_effect.assign hp.unit (.lit (by decide) (show 28 ≤ B by omega)) val
  obtain ⟨n,run,height,slot,keep⟩ := hq.pushSlot split (i.arrive split x y)
    (by simp [q,p,arrive]) (Function.update_self ..) (by simp [q,p,addr]) lo room
  refine ⟨_,first.seq (second.seq run),height,slot,?_⟩
  intro j work outside
  rw [keep j (by omega) (by omega) outside]
  simp [q,p,show j ≠ 23 by omega,show j ≠ 28 by omega]

end ruralDivisions_aux_instance

namespace ruralDivisions_aux_instance

def marks (i : ruralDivisions_aux_instance) (b : ℕ) := b+6*(2*i.u+2)

def past (i : ruralDivisions_aux_instance) (b : ℕ) := i.marks b+2*i.u

def rank (i : ruralDivisions_aux_instance) (x : i.node) := 2*x.1.val+x.2.toNat

/-- Locations protected throughout a search, including the adjacency
lists, the capacities and the flow from the preceding augmentation. -/
def fixed (i : ruralDivisions_aux_instance) (b : ℕ) (m n : ℕ → ℕ) :=
  ∀ j, (j < 23 ∨ 29 < j) → (j < b ∨ i.past b ≤ j) → n j = m j

def marked (i : ruralDivisions_aux_instance) (b : ℕ) (m : ℕ → ℕ) (A : Set i.node) :=
  ∀ x, m (i.marks b+i.rank x) = if x ∈ A then 1 else 0

structure activeStack (i : ruralDivisions_aux_instance) (split : Bool)
    (b : ℕ) (m : ℕ → ℕ) (q : ruralDivisions_aux_searchState i.node) : Prop where
  pointer : m 29 = b+6*q.2.length
  saved : i.stack split m b q.2
  visited : i.marked b m q.1

/-- The tests use the current vertex in cells 23 and 28. A candidate
neighbor is supplied in cell 27 only after a successful cursor read. -/
structure tests where
  target : ruralDivisions_aux_expr
  forward : ruralDivisions_aux_expr
  residual : ruralDivisions_aux_expr

structure setup (i : ruralDivisions_aux_instance) (B b : ℕ) (M : ℕ → ℕ)
    (split : Bool) (D : tests) (C F : i.node → i.node → ℤ) (K : Set i.node) : Prop where
  data : i.tables B M
  low : i.limit ≤ b
  high : i.past b ≤ B
  ptr : M 30 = b
  start : M 31 = i.marks b
  target : ∀ m, i.fixed b M m → ∀ x : i.node, m 23 = x.1.val → m 28 = x.2.toNat →
    ruralDivisions_aux_expr.read B m 7 D.target (if x ∈ K then 1 else 0)
  test : ∀ m, i.fixed b M m → ∀ (x : i.node) (y : Fin i.u), m 23 = x.1.val → m 28 = x.2.toNat →
    m 27 = y.val → i.arrive split x y ∈ i.neighbors split x → ∃ l r,
      ruralDivisions_aux_expr.read B m 7 D.forward l ∧
      ruralDivisions_aux_expr.read B m 8 D.residual r ∧
      (l < r ↔ F x (i.arrive split x y) < C x (i.arrive split x y))

variable {i : ruralDivisions_aux_instance} {B b : ℕ} {M m n p : ℕ → ℕ}
    {split : Bool} {D : tests} {C F : i.node → i.node → ℤ} {K A : Set i.node}

theorem rankBound (i : ruralDivisions_aux_instance) (x : i.node) : i.rank x < 2*i.u := by
  unfold rank
  cases x.2 <;> simp
  omega

theorem rankInj (i : ruralDivisions_aux_instance) : Injective i.rank := by
  rintro ⟨u,a⟩ ⟨v,c⟩ h
  cases a <;> cases c <;> simp [rank] at h ⊢ <;> omega

theorem fixed.trans (h : i.fixed b M m) (g : i.fixed b m n) : i.fixed b M n :=
  fun j a k ↦ (g j a k).trans (h j a k)

theorem fixed.temps (h : i.fixed b M m) (keep : ∀ j, j < 23 ∨ 29 < j → n j = m j) :
    i.fixed b M n := h.trans (fun j hj _ ↦ keep j hj)

theorem setup.tables (h : i.setup B b M split D C F K) (same : i.fixed b M m) :
    i.tables B m := by
  have lo := h.low
  have : 49 ≤ b := by unfold limit at lo; omega
  apply h.data.change
  exact fun j hj ↦ same j (by omega) (by omega)

theorem marked.keep (h : i.marked b m A)
    (same : ∀ j, i.marks b ≤ j → j < i.past b → n j = m j) : i.marked b n A := by
  intro x
  have := i.rankBound x
  exact (same _ (by omega) (by unfold past; omega)).trans (h x)

private theorem marked.insert (h : i.marked b m A) (x : i.node) :
    i.marked b (Function.update m (i.marks b+i.rank x) 1) (insert x A) := by
  intro y
  by_cases eq : y = x
  · subst y; simp
  rw [Function.update_of_ne (show i.marks b+i.rank y ≠ i.marks b+i.rank x from
    fun e ↦ eq (i.rankInj (Nat.add_left_cancel e))),h]
  simp [eq]

end ruralDivisions_aux_instance

namespace ruralDivisions_aux_instance

open Function (update)
open ruralDivisions_aux_expr (lit peek)
open ruralDivisions_aux_fragment (seq empty)
local infixl:65 " +ᵣ " => ruralDivisions_aux_expr.bin ruralDivisions_aux_alu.add
local infixl:65 " -ᵣ " => ruralDivisions_aux_expr.bin ruralDivisions_aux_alu.sub
local infixl:70 " *ᵣ " => ruralDivisions_aux_expr.bin ruralDivisions_aux_alu.mul

def candidate (split : Bool) :=
  lit 2 *ᵣ peek (lit 27) +ᵣ (if split then lit 1 -ᵣ peek (lit 28) else peek (lit 28))

def markAddr (split : Bool) := peek (lit 31) +ᵣ candidate split

def enterNode (split : Bool) :=
  seq (ruralDivisions_aux_assign (markAddr split) (lit 1)) (descend split)

def enterIfResidual (split : Bool) (D : tests) :=
  ruralDivisions_aux_select (peek (markAddr split)) (lit 1)
    (ruralDivisions_aux_select D.forward D.residual (enterNode split) empty) empty

def inspectEntry (split : Bool) (D : tests) :=
  seq ruralDivisions_aux_readTip
    (ruralDivisions_aux_select (peek (lit 27)) (peek (lit 4))
      (seq (ruralDivisions_aux_blockMove true 6) (enterIfResidual split D)) pop)

def searchSignal (v : ℕ) := ruralDivisions_aux_assign (lit 27) (lit v)

def inspectFrame (split : Bool) (D : tests) :=
  seq (ruralDivisions_aux_blockMove false 6)
    (ruralDivisions_aux_select D.target (lit 1)
      (seq (inspectEntry split D) (searchSignal 2)) (searchSignal 0))

def stepCode (split : Bool) (D : tests) :=
  ruralDivisions_aux_select (peek (lit 30)) (peek (lit 29)) (inspectFrame split D) (searchSignal 0)

variable {i : ruralDivisions_aux_instance} {B b : ℕ} {M m n : ℕ → ℕ}
    {split : Bool} {D : tests} {C F : i.node → i.node → ℤ} {K A : Set i.node}
    {x : i.node} {y : Fin i.u} {L : i.node → i.node → ℤ} {r : i.frames}

theorem setup.lowBase (h : i.setup B b M split D C F K) : 49 ≤ b := by
  have := h.low
  unfold limit at this
  omega

theorem setup.room (h : i.setup B b M split D C F K) : 49+2*i.u ≤ B := by
  have := h.data.room
  unfold limit at this
  omega

theorem setup.address (h : i.setup B b M split D C F K) (same : i.fixed b M m)
    (site : m 27 = y.val) (side : m 28 = x.2.toNat) :
    ruralDivisions_aux_expr.read B m 7 (markAddr split) (i.marks b+i.rank (i.arrive split x y)) := by
  have room := h.room
  have lo := h.lowBase
  have bound := i.rankBound (i.arrive split x y)
  have high := h.high
  unfold past at high
  have mark : m 31 = i.marks b := (same 31 (by decide) (.inl (by omega))).trans h.start
  refine .plus (.peek (.lit (by decide) (by omega)) (by decide) mark) ?_ (by omega)
  change ruralDivisions_aux_expr.read B m 8 (candidate split) (2*y.val+(i.arrive split x y).2.toNat)
  refine .plus (.times (.lit (by decide) (by omega))
    (.peek (.lit (by decide) (by omega)) (by decide) site) (by omega)) ?_
    (show i.rank (i.arrive split x y) ≤ B by omega)
  cases split
  · exact .peek (.lit (by decide) (by omega)) (by decide) side
  have eq : (i.arrive true x y).2.toNat = 1-x.2.toNat := by
    simp only [arrive,ite_true]
    cases x.2 <;> rfl
  rw [eq]
  exact .bin (.lit (by decide) (by omega))
    (.peek (.lit (by decide) (by omega)) (by decide) side) (by change 1-x.2.toNat ≤ B; omega)

theorem setup.enter (h : i.setup B b M split D C F K) (same : i.fixed b M m)
    (site : m 27 = y.val) (side : m 28 = x.2.toNat)
    (state : i.activeStack split b m (A,r)) (size : r.length ≤ 2*i.u) (L : i.node → i.node → ℤ) :
    let z := i.arrive split x y
    ∃ n, ruralDivisions_aux_effect (enterNode split) B m (enterNode split).length n ∧
      i.fixed b M n ∧ i.activeStack split b n (insert z A,(z,L,i.neighbors split z)::r) := by
  intro z
  let j := i.marks b+i.rank z
  let p := update m j 1
  let a := b+6*r.length
  have bound := h.high
  have lo := h.lowBase
  have low : i.limit ≤ a := h.low.trans (Nat.le_add_right ..)
  have safe : a+12 ≤ i.marks b := by unfold marks a; omega
  have ls : i.marks b ≤ i.past b := Nat.le_add_right ..
  have mid : i.marks b ≤ j := Nat.le_add_right ..
  have lt : j < i.past b := Nat.add_lt_add_left (i.rankBound z) _
  have base : b ≤ a := Nat.le_add_right ..
  have hp : i.fixed b M p :=
    same.trans (fun k _ hk ↦ Function.update_of_ne (show k ≠ j by omega) _ _)
  have write := ruralDivisions_aux_effect.assign (h.tables same).unit
    (h.address same site side) (.lit (by decide) (show 1 ≤ B by omega))
  have keep (k) (hk : k < i.marks b) : p k = m k := Function.update_of_ne (by omega) _ _
  obtain ⟨n,run,addr,slot,nm⟩ := (h.tables hp).descend split x y
    ((keep _ (by omega)).trans site) ((keep _ (by omega)).trans side)
    ((keep _ (by omega)).trans state.pointer : p 29 = a) low (by omega)
  refine ⟨n,write.seq run,hp.trans (fun k work hc ↦ nm k work (by omega)),?_,?_,?_⟩
  · change n 29 = b+6*(r.length+1)
    rw [addr]
    unfold a
    omega
  · rw [stack]
    have eq : b+6*(r.length+1) = a+6 := by unfold a; omega
    rw [eq]
    refine ⟨slot,stack.keep state.saved ?_⟩
    intro k lk uk
    rw [eq] at uk
    exact (nm k (.inr (by omega)) (.inl uk)).trans (keep _ (by omega))
  exact (state.visited.insert z).keep (fun k lk _ ↦ nm k (.inr (by omega)) (.inr (by omega)))

end ruralDivisions_aux_instance
end
end Disk
end GroupOptimization.DeltaModularIP
end
