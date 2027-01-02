import GroupOptimization.DeltaModularIP.PlaneTopologyAndFlatWalls.Definitions.SweepData
import GraphMinor.Compute.Cited
import GraphMinor.Compute.SpecsCrossingReductionProved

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

open Function (update)
open ruralDivisions_aux_expr (lit peek)
open ruralDivisions_aux_fragment (seq)

variable {a B p k j r s : ℕ} {m n : ℕ → ℕ} {v : Fin k → ℕ} {edges : Bool}

variable {i : ruralDivisions_aux_instance} {P Q : Path i.graph}

open Shared Shared.WallGraph Shared.Torso

variable {x y t : Fin i.u} {e : Fin i.m} {A : Set (Fin i.u)}

local infixl:65 " +ᵣ " => ruralDivisions_aux_expr.bin ruralDivisions_aux_alu.add
local infixl:65 " -ᵣ " => ruralDivisions_aux_expr.bin ruralDivisions_aux_alu.sub
local infixl:70 " *ᵣ " => ruralDivisions_aux_expr.bin ruralDivisions_aux_alu.mul

variable {q : ℕ}

variable {X Y : Set (Fin i.u)} {f g : ruralDivisions_aux_expr}

variable {L : List (Fin i.u × Fin i.u)}

variable {b : Bool}

variable {F : List (Option (Fin i.u) × List (Option (Fin i.u)))}
  {w : Option (Fin i.u)} {l : List (Option (Fin i.u))}

variable {P₀ : Option (Fin i.u) → ℕ × ℕ}

variable {V₀ : List (Fin i.u)}

variable {V₁ : List (Fin i.u)}

namespace radix

open GraphMinor.Compute
open Function (update)
open ruralDivisions_aux_expr (lit peek)
open ruralDivisions_aux_fragment (seq)

section

variable {m n u v : ℕ → ℕ} {d w a k : ℕ} {s : State}

private theorem Model.allocated (h : Model d w m s)
    (change : Writes m n (len a)) (size : Stored n d (len a) k)
    (set : u = update n 24 k) (done : Clearing u v a d k) :
    Model d w v (s.setArr a (List.replicate k 0)) := by
  subst u
  have wn := change.keep h.toWorkspace
  have ctrl := controlFrame n (Or.inr rfl : 24 = 23 ∨ 24 = 24) k
  have wu := wn.changed ctrl
  have lo := wn.start
  have saved {r z : ℕ} (value : Stored n d r z) : Stored (update n 24 k) d r z := by
    unfold Stored
    rw [Function.update_of_ne (by decide : 31 ≠ 24),Function.update_of_ne (by decide : 30 ≠ 24)]
    exact ⟨value.1,fun j hj ↦ (Function.update_of_ne
      (by omega : n 30+2*key r j ≠ 24) _ _).trans (value.2 j hj)⟩
  have tab : Table (update n 24 k) := by
    unfold Table
    rw [Function.update_of_ne (by decide : 31 ≠ 24),Function.update_of_ne (by decide : 30 ≠ 24)]
    intro x y hx hy
    exact (Function.update_of_ne (show n 30+2*rowKey (n 31) x y ≠ 24 by omega) _ _).trans
      (change.table h.toWorkspace h.lookup x y hx hy)
  refine ⟨wu.changed done.frame,done.table wu tab,?_,?_,?_,?_⟩
  · rw [done.frame 31 (by have := wu.start; omega) (by decide) (by decide),
      Function.update_of_ne (by decide : 31 ≠ 24),(change.base h.toWorkspace).2]
    exact h.fit
  · intro r
    exact done.save wu (by intro j; unfold reg cell; omega)
      (saved (change.save h.toWorkspace (by unfold reg len; omega) (h.regs r)))
  · intro b
    apply done.save wu (by intro j; unfold len cell; omega)
    apply saved
    by_cases eq : b = a
    · subst b
      rw [State.setArr_arrs_self,List.length_replicate]
      exact size
    rw [State.setArr_arrs_ne _ _ eq]
    exact change.save h.toWorkspace (by unfold len; omega) (h.lengths b)
  intro b j
  by_cases eq : b = a
  · subst b
    rw [State.setArr_arrs_self]
    intro l
    rw [List.getElem_replicate]
    exact done.zeros j (by simpa using l)
  rw [State.setArr_arrs_ne _ _ eq]
  intro l
  exact done.save wu (fun _ e ↦ eq (cell_inj e).1)
    (saved (change.save h.toWorkspace (by unfold cell len; omega) (h.entries b j l)))

private theorem capacityConst (d k : ℕ) (h : Workspace m) :
    m 30 + 2*key k 0 ≤ m 30 ^ (2*key k 0 + 2 + d) := by
  have lo := h.start
  have pow : 2*key k 0 ≤ m 30 ^ (2*key k 0) :=
    le_trans Nat.lt_two_pow_self.le (Nat.pow_le_pow_left (by omega) _)
  have p := Nat.pow_le_pow_right (by omega : 0 < m 30)
    (by omega : 2*key k 0 ≤ 2*key k 0+1+d)
  have q := Nat.le_self_pow (by omega : 2*key k 0+1+d ≠ 0) (m 30)
  rw [show 2*key k 0+2+d = (2*key k 0+1+d)+1 by omega,pow_succ]
  exact le_trans (by omega : m 30+2*key k 0 ≤ m 30 ^ (2*key k 0+1+d)*2)
    (Nat.mul_le_mul_left _ (by omega))

private def fetch (r : ℕ) :=
  ruralDivisions_aux_assign (lit 24) (peek (address (lit (key r 0))))

private theorem allocation (d : ℕ) (pos : 0 < d) (a : ℕ) (e : GraphMinor.Compute.Expr) :
    ∃ (q : ruralDivisions_aux_fragment) (c j : ℕ), ∀ w m s k B, Model d w m s →
    e.eval w s = some k → m 30 ^ j ≤ B →
    ∃ n, ruralDivisions_aux_effect q B m (c*(k+1)) n ∧ Frame m n ∧
      Model d w n (s.setArr a (List.replicate k 0)) := by
  obtain ⟨p,g,prepare⟩ := Reading.code d e (len a)
  obtain ⟨f,c,b,clear⟩ := clearArray a d
  let j := g+b+2*key (len a) 0+2
  refine ⟨seq (seq p (fetch (len a))) f,p.length+(fetch (len a)).length+c,j,?_⟩
  intro w m s k B h ok room
  have wm := h.toWorkspace
  obtain ⟨n,L,change,size⟩ := prepare w m s k B h ok (wm.capacity room (by unfold j; omega))
  have wn := change.keep wm
  have low := wn.start
  have addr : n 30 + 2*key (len a) 0 ≤ B := by
    rw [(change.base wm).1]
    exact (capacityConst 0 _ wm).trans (wm.capacity room (by unfold j; omega))
  have R : ruralDivisions_aux_effect (fetch (len a)) B n (fetch (len a)).length (update n 24 k) :=
    .assign wn.unit (.lit (by decide) (by omega))
      (.peek (wn.addrRead addr (by decide) (.lit (by decide) (by omega)))
        (.inr (by omega)) (size.raw pos))
  have ctrl := controlFrame n (Or.inr rfl : 24 = 23 ∨ 24 = 24) k
  obtain ⟨v,D,H⟩ := clear _ B (wn.changed ctrl)
    (by rw [ctrl.size low,Function.update_self]; exact size.1.le.trans (Nat.pow_le_pow_left wn.small _))
    (by rw [ctrl.size low,(change.base wm).1]; exact wm.capacity room (by unfold j; omega))
  rw [Function.update_self] at D H
  refine ⟨v,((L.seq R).seq D).mono ?_,change.frame.trans (ctrl.trans H.frame low) wm.start,
    h.allocated change size rfl H⟩
  rw [Nat.add_mul]
  exact Nat.add_le_add (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)) le_rfl

end
end radix

namespace radix

open GraphMinor.Compute
open Function (update)
open ruralDivisions_aux_expr (lit peek)
open ruralDivisions_aux_fragment (seq)

private def Test (d : ℕ) (e : GraphMinor.Compute.Expr) (p : ruralDivisions_aux_fragment)
    (k : ℕ) := ∀ w m s z B, Model d w m s → e.eval w s = some z → m 30 ^ k ≤ B →
    ∃ n, ruralDivisions_aux_effect p B m p.length n ∧ Frame m n ∧ Model d w n s ∧ n 24 = z

private theorem testCode (d : ℕ) (e : GraphMinor.Compute.Expr) : ∃ p k, Test d e p k := by
  let F := Reading.inputs d e
  have view := F.view (w := fun i ↦ i.width) (s := fun i ↦ i.state) (d := d) (fun i ↦ i.valid)
  have active : F.Ready (fun i ↦ i.value) := (view.expression e (fun i ↦ i.read)).raw
  obtain ⟨p,k,run⟩ := active.emit 0
  let copy := ruralDivisions_aux_assign (lit 24) (peek (tmp 0))
  refine ⟨seq p copy,k+2,?_⟩
  intro w m s z B h ok room
  have lo := h.start
  have cap := h.toWorkspace.capacity room (by omega : 2 ≤ k+2)
  have space : m 30+1 ≤ B := by nlinarith
  obtain ⟨n,r,hn,val⟩ := run ⟨⟨w,m,s,h⟩,z,ok⟩ B
    (h.toWorkspace.capacity room (by omega : k ≤ k+2)) m (fun _ _ ↦ rfl)
  change Clean m n 0 at hn
  change n (m 30+(2*0+1)) = z at val
  have valid := h.clean hn
  have a := hn.low (by omega : 30 ≤ m 30)
  have store : ruralDivisions_aux_effect copy B n copy.length (update n 24 z) :=
    .assign valid.unit (.lit (by decide) (by omega))
      (valid.toWorkspace.peekTmp (by omega) (by decide) (by rw [a]; exact val))
  have f : Frame m n := fun _ l _ _ ↦ hn.low l
  exact ⟨_,r.seq store,f.trans (controlFrame _ (.inr rfl) _) lo,
    valid.control (.inr rfl) z,Function.update_self ..⟩

private def Simulates (d : ℕ) (c : Cmd) (p : ruralDivisions_aux_fragment) (b k : ℕ) :=
  ∀ {w s u t}, GraphMinor.Compute.Exec w c s u t → ∀ {m B}, Model d w m s →
    m 30 ^ k ≤ B → ∃ n, ruralDivisions_aux_effect p B m (b*t) n ∧ Frame m n ∧ Model d w n u

private def Compiled (d : ℕ) (c : Cmd) := ∃ p b k, Simulates d c p b k

private def restart := ruralDivisions_aux_assign (lit 24) (lit 2)

private def cycle (test body : ruralDivisions_aux_fragment) :=
  seq test ((seq body restart).unlessLT 24 2)

section

variable {d : ℕ} {e : GraphMinor.Compute.Expr} {x y : Cmd}

private theorem Compiled.loop (h : Compiled d x) : Compiled d (.while e x) := by
  obtain ⟨test,k,check⟩ := testCode d e
  obtain ⟨body,b,g,go⟩ := h
  let K := k+g+1
  let C := test.length + restart.length + 2 + b
  refine ⟨(cycle test body).againLT 2 24,C,K,?_⟩
  intro w s u t run m B hm room
  induction t using Nat.strong_induction_on generalizing s m with
  | ind t ih =>
    have cap (p) (hp : p ≤ K) := hm.toWorkspace.capacity room hp
    have pos := e.cost_pos
    have start := hm.start
    have free := hm.toWorkspace.room room (by unfold K; omega)
    cases run with
    | while_false eq =>
      obtain ⟨n,r,f,valid,v⟩ := check _ m _ _ B hm eq (cap _ (by unfold K; omega))
      have one := valid.unit
      have step : ruralDivisions_aux_effect (cycle test body) B m (test.length+1) n :=
        r.seq (.skip (by decide) (by decide) (by omega))
      refine ⟨n,(loopExit (by decide) (by decide) step (by omega)).mono ?_,f,valid⟩
      exact le_trans (by unfold C; omega : test.length+1+1 ≤ C) (Nat.le_mul_of_pos_right _ pos)
    | @while_true _ _ _ mid _ z t₁ t₂ eq yes first rest =>
      obtain ⟨n,r,f,valid,v⟩ := check _ m _ _ B hm eq (cap _ (by unfold K; omega))
      have one := valid.unit
      obtain ⟨l,L,g₁,state⟩ := go first valid (B := B)
        (by rw [f.size start]; exact cap _ (by unfold K; omega))
      have marker : ruralDivisions_aux_effect restart B l restart.length (update l 24 2) :=
        .assign state.unit (.lit (by decide) (by omega)) (.lit (by decide) (by omega))
      have step : ruralDivisions_aux_effect (cycle test body) B m
          (test.length+(b*t₁+restart.length+1)) (update l 24 2) :=
        r.seq (.enter (by decide) (by decide) (by omega) (L.seq marker))
      have next := state.control (Or.inr rfl : 24 = 23 ∨ 24 = 24) 2
      have same := (f.trans g₁ start).trans (controlFrame l (.inr rfl) 2) start
      obtain ⟨p,R,g₂,done⟩ := ih t₂ (by omega) rest next (by rwa [same.size start])
      have again : update l 24 2 2 < update l 24 2 24 := by
        rw [next.unit,Function.update_self]; decide
      refine ⟨p,(loopContinue (by decide) (by decide) step again R).mono ?_,
        same.trans g₂ start,done⟩
      rw [Nat.mul_add,Nat.mul_add C e.cost]
      have le := Nat.le_mul_of_pos_right C pos
      have le' := Nat.mul_le_mul_right t₁ (by unfold C; omega : b ≤ C)
      unfold C at *
      omega

end
end radix

namespace radix

open GraphMinor.Compute
open ruralDivisions_aux_expr (lit peek)
open ruralDivisions_aux_fragment (seq)

section

variable {d : ℕ} {e : GraphMinor.Compute.Expr} {x y : Cmd}

private theorem Compiled.branch (l : Compiled d x) (r : Compiled d y) :
    Compiled d (.ite e x y) := by
  obtain ⟨t,k,check⟩ := testCode d e
  obtain ⟨p,b,h,left⟩ := l
  obtain ⟨q,c,j,right⟩ := r
  let K := k+h+j+1
  let C := t.length+ruralDivisions_aux_selectTime (lit 0) (peek (lit 24)) 0+b+c
  refine ⟨seq t (ruralDivisions_aux_select (lit 0) (peek (lit 24)) p q),C,K,?_⟩
  intro w s u time run m B hm room
  have cap (a) (ha : a ≤ K) := hm.toWorkspace.capacity room ha
  have start := hm.start
  have free := hm.toWorkspace.room room (by unfold K; omega)
  have control := Nat.le_mul_of_pos_right C e.cost_pos
  have large (v : ℕ) : b*v ≤ C*v ∧ c*v ≤ C*v := by
    constructor <;> exact Nat.mul_le_mul_right _ (by unfold C; omega)
  have read (n : ℕ → ℕ) : ruralDivisions_aux_expr.read B n 8 (peek (lit 24)) (n 24) :=
    .peek (.lit (by decide) (by omega)) (by decide) rfl
  cases run with
  | @ite_true _ _ _ _ _ z t' eq yes body =>
    obtain ⟨n,L,f,valid,v⟩ := check _ m _ _ B hm eq (cap _ (by unfold K; omega))
    obtain ⟨a,R,g,done⟩ := left body valid (B := B)
      (by rw [f.size start]; exact cap _ (by unfold K; omega))
    refine ⟨a,(L.seq (.selectLeft valid.unit (.lit (by decide) (Nat.zero_le _))
      (read n) (by omega) R)).mono ?_,f.trans g start,done⟩
    rw [Nat.mul_add]
    have le := (large t').1
    unfold C ruralDivisions_aux_selectTime at *
    omega
  | @ite_false _ _ _ _ _ t' eq body =>
    obtain ⟨n,L,f,valid,v⟩ := check _ m _ _ B hm eq (cap _ (by unfold K; omega))
    obtain ⟨a,R,g,done⟩ := right body valid (B := B)
      (by rw [f.size start]; exact cap _ (by unfold K; omega))
    refine ⟨a,(L.seq (.selectRight valid.unit (.lit (by decide) (Nat.zero_le _))
      (read n) (by omega) R done.unit)).mono ?_,f.trans g start,done⟩
    rw [Nat.mul_add]
    have le := (large t').2
    unfold C ruralDivisions_aux_selectTime at *
    omega

private theorem Compiled.thenDo (l : Compiled d x) (r : Compiled d y) :
    Compiled d (.seq x y) := by
  obtain ⟨p,b,k,left⟩ := l
  obtain ⟨q,c,j,right⟩ := r
  refine ⟨seq p q,b+c,k+j,?_⟩
  intro w s u time run m B h room
  cases run with
  | seq first second =>
    obtain ⟨n,L,f,valid⟩ := left first h (h.toWorkspace.capacity room (Nat.le_add_right ..))
    obtain ⟨a,R,g,done⟩ := right second valid (B := B)
      (by rw [f.size h.start]; exact h.toWorkspace.capacity room (Nat.le_add_left ..))
    refine ⟨a,(L.seq R).mono ?_,f.trans g h.start,done⟩
    rw [Nat.mul_add]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.le_add_right ..))
      (Nat.mul_le_mul_right _ (Nat.le_add_left ..))

/-- Constant overhead per word operation. The exponent, program and
slowdown are selected from the syntax and digit count alone. Allocation
is the only primitive with a data-dependent running time. -/
private theorem compile (pos : 0 < d) (c : Cmd) : Compiled d c := by
  induction c with
  | skip =>
    refine ⟨.empty,0,0,?_⟩
    intro w s u time run m B h _
    cases run
    exact ⟨_,.empty,Frame.refl _,h⟩
  | assign r e =>
    obtain ⟨p,k,code⟩ := Reading.code d e (reg r)
    refine ⟨p,p.length,k,?_⟩
    intro w s u time run m B h room
    have positive := run.time_pos
    cases run with
    | assign eq =>
      obtain ⟨n,L,f,g⟩ := code _ _ _ _ _ h eq room
      exact ⟨_,L.mono (Nat.le_mul_of_pos_right _ positive),f.frame,h.assign f g⟩
  | write a e f =>
    obtain ⟨p,k,code⟩ := Writing.code d a e f
    refine ⟨p,p.length,k,?_⟩
    intro w s u time run m B h room
    have positive := run.time_pos
    cases run with
    | write hi hv _ =>
      obtain ⟨n,L,f,g⟩ := code _ _ _ _ _ _ h hi hv room
      exact ⟨_,L.mono (Nat.le_mul_of_pos_right _ positive),f.frame,h.write f g⟩
  | alloc a e =>
    obtain ⟨p,b,k,code⟩ := allocation d pos a e
    refine ⟨p,b,k,?_⟩
    intro w s u time run m B h room
    cases run with
    | alloc eq =>
      obtain ⟨n,L,f,g⟩ := code _ _ _ _ _ h eq room
      have := e.cost_pos
      exact ⟨_,L.mono (Nat.mul_le_mul_left _ (by omega)),f,g⟩
  | seq _ _ l r => exact l.thenDo r
  | ite _ _ _ l r => exact l.branch r
  | «while» _ _ body => exact body.loop

end
end radix

/-! Graph Minors XIII (8.1). We use the two-paths specification
of GraphMinor (Hajiaghayi and JafariRaviz, Apache 2.0). The input
graph may have loops and parallel edges. We keep the original labelled
incidence lists for the reconstruction after the simple-graph search. -/
open scoped Sym2

private def underlying (i : ruralDivisions_aux_instance) : SimpleGraph (Fin i.u) where
  Adj x y := x ≠ y ∧ WallGraph.Adj i.graph.tail i.graph.head Set.univ x y
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm,h.2.flip⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private theorem underlying.count (i : ruralDivisions_aux_instance) :
    i.underlying.edgeFinset.card ≤ i.m := by
  let f := fun e ↦ s(i.graph.tail e, i.graph.head e)
  have sub : i.underlying.edgeFinset ⊆ Finset.univ.image f := by
    intro z h
    induction z using Sym2.inductionOn with
    | _ x y =>
      have adj : i.underlying.Adj x y := SimpleGraph.mem_edgeFinset.mp h
      obtain ⟨_,e,_,eq⟩ := adj
      refine Finset.mem_image.mpr ⟨e,Finset.mem_univ _,?_⟩
      rcases eq with ⟨l,r⟩|⟨l,r⟩
      · simp [f,l,r]
      simp [f,l,r,Sym2.eq_swap]
  exact (Finset.card_le_card sub).trans (Finset.card_image_le.trans (by simp))

private theorem underlying.square (i : ruralDivisions_aux_instance) :
    i.underlying.edgeFinset.card ≤ i.u*i.u := by
  have h := i.underlying.card_edgeFinset_le_card_choose_two
  rw [Fintype.card_fin,Nat.choose_two_right] at h
  exact h.trans ((Nat.div_le_self _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le ..)))

section

variable {i : ruralDivisions_aux_instance} {x y : Fin i.u}

private theorem underlying.path (p : Path i.graph) (ends : p.between x y) :
    ∃ q : i.underlying.Walk x y, q.IsPath ∧ ∀ z ∈ q.support, z ∈ Set.range p.v := by
  let S := Set.range p.v
  let A := {z | ∃ q : i.underlying.Walk x z, ∀ t ∈ q.support, t ∈ S}
  have start : x ∈ S := ⟨_,ends.1⟩
  have live : x ∈ A := ⟨.nil,by simpa using start⟩
  have finish : y ∈ A := by
    refine (ruralDivisions_aux_tied p).closed A start live ?_ (show y ∈ S from ⟨_,ends.2⟩)
    rintro u _ ⟨q,h⟩ v hv adj
    by_cases same : u = v
    · subst v
      exact ⟨q,h⟩
    refine ⟨q.concat (show i.underlying.Adj u v from ⟨same,adj⟩),?_⟩
    intro t ht
    rw [SimpleGraph.Walk.support_concat,List.mem_append,List.mem_singleton] at ht
    exact ht.elim (h t) (fun e ↦ e.symm ▸ hv)
  obtain ⟨q,h⟩ := finish
  exact ⟨q.bypass,q.bypass_isPath,fun z hz ↦ h z (q.support_bypass_subset_support hz)⟩

private theorem underlying.tied (p : i.underlying.Walk x y) :
    WallGraph.Tied i.graph.tail i.graph.head Set.univ {v | v ∈ p.support} := by
  induction p with
  | nil =>
    simp only [SimpleGraph.Walk.support_nil,List.mem_singleton]
    rintro _ _ _ rfl _ rfl
    rfl
  | @cons u v w e p ih =>
    have eq : {t | t ∈ (SimpleGraph.Walk.cons e p).support} = insert u {t | t ∈ p.support} :=
      by ext; simp
    rw [eq]
    exact ih.adjoin (show v ∈ {t | t ∈ p.support} from p.start_mem_support) e.2.flip

private def inList (i : ruralDivisions_aux_instance) (l : List ℕ) : Set (Fin i.u) :=
  {v | v.val ∈ l} ∩ i.coreAt i.u

private theorem inList.walk (p : i.underlying.Walk x y) :
    i.inList (p.support.map Fin.val) = {v | v ∈ p.support} ∩ i.coreAt i.u := by
  ext z
  simp [inList,Fin.val_inj]

private theorem underlying.reduce
    (p : i.underlying.Walk (i.corners 0) (i.corners 2))
    (q : i.underlying.Walk (i.corners 1) (i.corners 3))
    (sep : List.Disjoint p.support q.support) :
    ruralDivisions_aux_reduced i.graph i.corners (i.coreAt i.u)
      (i.inList (p.support.map Fin.val)) (i.inList (q.support.map Fin.val)) := by
  rw [inList.walk,inList.walk]
  have k (j) := (coreAt.properties i).1 (Set.mem_range_self j)
  exact ⟨Set.inter_subset_right,Set.inter_subset_right,
    Torso.trace _ _ _ _ _ _ (Set.subset_univ _) (underlying.tied p),
    Torso.trace _ _ _ _ _ _ (Set.subset_univ _) (underlying.tied q),
    Set.disjoint_left.mpr (fun _ l r ↦ sep l.1 r.1),
    ⟨p.start_mem_support,k 0⟩,⟨p.end_mem_support,k 2⟩,
    ⟨q.start_mem_support,k 1⟩,⟨q.end_mem_support,k 3⟩⟩

private theorem underlying.negative (no :
    ∀ (p : i.underlying.Walk (i.corners 0) (i.corners 2))
      (q : i.underlying.Walk (i.corners 1) (i.corners 3)),
      p.IsPath → q.IsPath → ¬ List.Disjoint p.support q.support) :
    ¬ ruralDivisions_aux_cross i.graph i.corners := by
  rintro ⟨P,Q,x,y,d⟩
  obtain ⟨p,h,l⟩ := underlying.path P x
  obtain ⟨q,g,r⟩ := underlying.path Q y
  exact no p q h g (fun ⦃z⦄ hz hq ↦ Set.disjoint_left.mp d (l z hz) (r z hq))

end

namespace radix

open Function (update)
open ruralDivisions_aux_expr (lit peek)
open ruralDivisions_aux_fragment (seq)

/-- In column y we maintain the previous quotient. The next quotient
increases by at most one. For the unused zero divisor substitute the
number of rows, so that the whole column is zero. -/
private def increment (x y q l : ℕ) :=
  q + (1 - ((q+1)*(y+(1-y)*l)-x))

private theorem increment_eq (x y l : ℕ) (h : x < l) :
    increment x y ((x-1)/y) l = x/y := by
  by_cases z : y = 0
  · subst y
    simp [increment]
    omega
  have pos := Nat.pos_of_ne_zero z
  have old := bounds (x-1) pos
  have le : (x-1)/y*y ≤ x := by omega
  unfold increment
  rw [show 1-y = 0 by omega,zero_mul,add_zero]
  by_cases small : x < ((x-1)/y+1)*y
  · rw [floor pos le small]
    omega
  have eq : x = ((x-1)/y+1)*y := by omega
  have hi : x < ((x-1)/y+1+1)*y := by rw [Nat.add_mul,one_mul]; omega
  have val := floor pos (le_of_not_gt small) hi
  omega

private def advance := ruralDivisions_aux_assign (lit 26)
  (peek (lit 26) +ᵣ (lit 1 -ᵣ ((peek (lit 26) +ᵣ lit 1) *ᵣ
    (peek (lit 24) +ᵣ (lit 1 -ᵣ peek (lit 24)) *ᵣ peek (lit 28)) -ᵣ peek (lit 23))))

private def record := ruralDivisions_aux_assign
  (address (lit 2 *ᵣ (peek (lit 23) *ᵣ peek (lit 27) +ᵣ peek (lit 24)))) (peek (lit 26))

private structure Grid (p b : ℕ) (m : ℕ → ℕ) : Prop where
  unit : m 2 = 1
  start : m 30 = p
  base : m 31 = b
  cols : m 27 = b*b
  rows : m 28 = b^3

section

variable {m n : ℕ → ℕ} {p b B x y : ℕ}

private theorem Grid.write (h : Grid p b m) {a : ℕ}
    (ha : a = 23 ∨ a = 24 ∨ a = 26 ∨ 40 ≤ a) (z : ℕ) : Grid p b (update m a z) := by
  constructor <;> rw [Function.update_of_ne (by omega)] <;>
    first | exact h.unit | exact h.start | exact h.base | exact h.cols | exact h.rows

private theorem Grid.step (h : Grid p b m) (lo : 40 ≤ p) (large : 2 ≤ b) (small : b ≤ p)
    (room : p^8 ≤ B) (hx : x < b^3) (hy : y < b*b) (cx : m 23 = x) (cy : m 24 = y)
    (old : m 26 = (x-1)/y) :
    let v := update m 26 (x/y)
    ruralDivisions_aux_effect (seq advance record) B m (advance.length+record.length)
      (update v (p+2*rowKey b x y) (x/y)) := by
  intro v
  have dim : b*b ≤ b^3 := by rw [← sq]; exact Nat.pow_le_pow_right (by omega) (by decide)
  have block : 2*b^3*b^3+p+4*(b^3*b^3) ≤ B := by
    have t := Nat.pow_le_pow_left small 6
    have z := Nat.mul_le_mul_left (p^6) (Nat.pow_le_pow_left lo 2)
    rw [← pow_add] at z
    have pp := Nat.le_self_pow (by decide : 6 ≠ 0) p
    rw [Nat.mul_assoc 2,← pow_add]
    norm_num at z ⊢
    omega
  have floorSize : b^3 ≤ b^3*b^3 := Nat.le_mul_of_pos_left _ (by omega)
  have q := Nat.div_le_self (x-1) y
  have sm := Nat.mul_le_mul_right (b^3) (show 1-y ≤ 1 by omega)
  rw [one_mul] at sm
  have mul := Nat.mul_le_mul (by omega : (x-1)/y+1 ≤ b^3)
    (by omega : y+(1-y)*b^3 ≤ 2*b^3)
  rw [← Nat.mul_assoc, Nat.mul_comm (b^3) 2] at mul
  have val : ruralDivisions_aux_expr.read B m 8
      (peek (lit 26) +ᵣ (lit 1 -ᵣ ((peek (lit 26) +ᵣ lit 1) *ᵣ
        (peek (lit 24) +ᵣ (lit 1 -ᵣ peek (lit 24)) *ᵣ peek (lit 28)) -ᵣ peek (lit 23)))) (x/y) := by
    rw [← increment_eq x y _ hx]
    unfold increment
    exact .plus (.peek (.lit (by decide) (by omega)) (by decide) old)
      (.minus (.lit (by decide) (by omega))
        (.minus (.times (.plus (.peek (.lit (by decide) (by omega)) (by decide) old)
          (.lit (by decide) (by omega)) (by omega))
          (.plus (.peek (.lit (by decide) (by omega)) (by decide) cy)
            (.times (.minus (.lit (by decide) (by omega))
              (.peek (.lit (by decide) (by omega)) (by decide) cy) (by omega))
              (.peek (.lit (by decide) (by omega)) (by decide) h.rows) (by omega)) (by omega))
          (by omega)) (.peek (.lit (by decide) (by omega)) (by decide) cx) (by omega))
        (by omega)) (by omega)
  have L : ruralDivisions_aux_effect advance B m advance.length v :=
    .assign h.unit (.lit (by decide) (by omega)) val
  have saved : Grid p b v := h.write (.inr (.inr (.inl rfl))) _
  have valid : Workspace v := ⟨saved.unit,by rwa [saved.start],by rwa [saved.base],
    by rwa [saved.base,saved.start]⟩
  have size : x*(b*b)+y < b^3*b^3 := by
    have l := Nat.mul_le_mul hx dim
    rw [Nat.succ_mul] at l
    omega
  refine L.seq (ruralDivisions_aux_effect.assign saved.unit ?_
    (.peek (.lit (by decide) (by omega)) (by decide) (Function.update_self ..)))
  rw [← saved.start]
  exact valid.addrRead (by rw [saved.start]; unfold rowKey; omega) (by decide)
    (.times (.lit (by decide) (by omega)) (.plus
      (.times (.peek (.lit (by decide) (by omega)) (by decide)
        ((Function.update_of_ne (show 23 ≠ 26 by decide) _ _).trans cx))
        (.peek (.lit (by decide) (by omega)) (by decide) saved.cols) (by omega))
      (.peek (.lit (by decide) (by omega)) (by decide)
        ((Function.update_of_ne (show 24 ≠ 26 by decide) _ _).trans cy)) (by omega)) (by omega))

end
end radix

namespace radix

open Function (update)
open ruralDivisions_aux_expr (lit peek)
open ruralDivisions_aux_fragment (seq)

private def Untouched (p : ℕ) (m n : ℕ → ℕ) :=
  ∀ a, a < p → a < 23 ∨ 32 ≤ a ∨ a = 25 → n a = m a

private def Blank (p : ℕ) (m : ℕ → ℕ) := ∀ r j, m (p+2*key r j) = 0

private structure Sheet (p b : ℕ) (start : ℕ → ℕ) (y x : ℕ) (m : ℕ → ℕ) : Prop where
  grid : Grid p b m
  col : m 24 = y
  saved : Untouched p start m
  empty : Blank p m
  filled : ∀ u v, u < b^3 → v < b*b → v < y ∨ v = y ∧ u < x →
    m (p+2*rowKey b u v) = u/v

private def clearQuotient := ruralDivisions_aux_assign (lit 26) (lit 0)

private def columnCode := seq clearQuotient
  (seq (ruralDivisions_aux_forEach 28 (seq advance record)) (ruralDivisions_aux_incr 24))

private def columnTime (t : ℕ) := clearQuotient.length +
  (ruralDivisions_aux_forCost 28 t (advance.length+record.length) + (ruralDivisions_aux_incr 24).length)

private def fillTable := ruralDivisions_aux_whileLT 24 27 columnCode

section

variable {m n o : ℕ → ℕ} {p b B x y : ℕ}

private theorem rowKey.inj {u v : ℕ} (hy : y < b*b) (hv : v < b*b)
    (e : rowKey b x y = rowKey b u v) : x = u ∧ y = v := by
  unfold rowKey at e
  rcases lt_trichotomy x u with l|rfl|g
  · have h := Nat.mul_le_mul_right (b*b) (show x+1 ≤ u from l)
    rw [Nat.add_mul,one_mul] at h
    omega
  · omega
  have h := Nat.mul_le_mul_right (b*b) (show u+1 ≤ x from g)
  rw [Nat.add_mul,one_mul] at h
  omega

private theorem Sheet.index (h : Sheet p b o y x m) (lo : 40 ≤ p)
    {a : ℕ} (ha : a = 23 ∨ a = 26) (z : ℕ) : Sheet p b o y x (update m a z) := by
  refine ⟨h.grid.write (by omega) _,(Function.update_of_ne (by omega) _ _).trans h.col,
    fun j hj ok ↦ (Function.update_of_ne (by omega) _ _).trans (h.saved j hj ok),
    fun r j ↦ (Function.update_of_ne (by omega) _ _).trans (h.empty r j),?_⟩
  exact fun u v hu hv l ↦ (Function.update_of_ne (by omega) _ _).trans (h.filled u v hu hv l)

private theorem Sheet.next (h : Sheet p b o y x m) (lo : 40 ≤ p) (hy : y < b*b) :
    Sheet p b o y (x+1) (update (update m 26 (x/y)) (p+2*rowKey b x y) (x/y)) := by
  have g := h.index lo (.inr rfl) (x/y)
  refine ⟨g.grid.write (by omega) _,(Function.update_of_ne (by omega) _ _).trans g.col,
    fun j hj ok ↦ (Function.update_of_ne (by omega) _ _).trans (g.saved j hj ok),?_,?_⟩
  · intro r j
    exact (Function.update_of_ne
      (show p+2*key r j ≠ p+2*rowKey b x y by unfold key rowKey; omega) _ _).trans (g.empty r j)
  intro u v hu hv e
  by_cases same : rowKey b u v = rowKey b x y
  · obtain ⟨rfl,rfl⟩ := rowKey.inj hv hy same
    exact Function.update_self ..
  have : u ≠ x ∨ v ≠ y := by
    by_contra! bad
    exact same (by rw [bad.1,bad.2])
  exact (Function.update_of_ne (by omega) _ _).trans (g.filled u v hu hv (by omega))

private theorem Sheet.finish (h : Sheet p b o y (b^3) m) (lo : 40 ≤ p) :
    Sheet p b o (y+1) 0 (update m 24 (y+1)) := by
  refine ⟨h.grid.write (.inr (.inl rfl)) _,Function.update_self ..,
    fun j hj ok ↦ (Function.update_of_ne (by omega) _ _).trans (h.saved j hj ok),
    fun r j ↦ (Function.update_of_ne (by omega) _ _).trans (h.empty r j),?_⟩
  exact fun u v hu hv l ↦
    (Function.update_of_ne (by omega) _ _).trans (h.filled u v hu hv (by omega))

private theorem Sheet.column (h : Sheet p b o y 0 m) (lo : 40 ≤ p) (large : 2 ≤ b)
    (small : b ≤ p) (room : p^8 ≤ B) (hy : y < b*b) :
    ∃ n, ruralDivisions_aux_effect columnCode B m (columnTime (b^3)) n ∧
      Sheet p b o (y+1) 0 n := by
  have space := (Nat.le_self_pow (by decide : 8 ≠ 0) p).trans room
  have row : b^3 ≤ B := (Nat.pow_le_pow_left small 3).trans
    ((Nat.pow_le_pow_right (by omega : 0 < p) (by decide : 3 ≤ 8)).trans room)
  have col : b*b ≤ B := by
    rw [← sq]
    exact (Nat.pow_le_pow_right (by omega : 0 < b) (by decide : 2 ≤ 3)).trans row
  let I := fun j n ↦ Sheet p b o y j n ∧ n 26 = (j-1)/y
  have init : I 0 (update m 26 0) := ⟨h.index lo (.inr rfl) 0,by simp⟩
  have index {j n} (l : I j n) (z : ℕ) : I j (update n 23 z) :=
    ⟨l.1.index lo (.inl rfl) z,(Function.update_of_ne (by decide : 26 ≠ 23) _ _).trans l.2⟩
  have step (j : Fin (b^3)) v (l : I j.val v) (eq : v 23 = j.val) :
      ∃ u, ruralDivisions_aux_effect (seq advance record) B v (advance.length+record.length) u ∧
        u 23 = j.val ∧ I (j.val+1) u := by
    refine ⟨_,l.1.grid.step lo large small room j.isLt hy eq l.1.col l.2,?_,l.1.next lo hy,?_⟩
    · rw [Function.update_of_ne (by omega : 23 ≠ p+2*rowKey b j.val y),
        Function.update_of_ne (by decide : 23 ≠ 26),eq]
    rw [Function.update_of_ne (by omega : 26 ≠ p+2*rowKey b j.val y),Function.update_self,
      Nat.add_sub_cancel]
  have L : ruralDivisions_aux_effect clearQuotient B m clearQuotient.length (update m 26 0) :=
    .assign h.grid.unit (.lit (by decide) (by omega)) (.lit (by decide) (by omega))
  obtain ⟨n,R,done,_⟩ := ruralDivisions_aux_effect.forEach (r := 28) (B := B) I
    (by omega) (by decide) row init (fun g ↦ ⟨g.1.grid.unit,g.1.grid.rows⟩) index step
  exact ⟨_,L.seq (R.seq (.incr done.grid.unit (by decide) (by omega) done.col (by omega))),
    done.finish lo⟩

private def buildTime (b : ℕ) :=
  ruralDivisions_aux_selectTime (peek (lit 24)) (peek (lit 27)) (b*b*(columnTime (b^3)+1))

private theorem Grid.fill (g : Grid p b m) (lo : 40 ≤ p) (large : 2 ≤ b) (small : b ≤ p)
    (room : p^8 ≤ B) (col : m 24 = 0) (empty : Blank p m) :
    ∃ n, ruralDivisions_aux_effect fillTable B m (buildTime b) n ∧ Grid p b n ∧
      Untouched p m n ∧ Blank p n ∧ Table n := by
  have space := (Nat.le_self_pow (by decide : 8 ≠ 0) p).trans room
  let I := fun y n ↦ Sheet p b m y 0 n
  have init : I 0 m := ⟨g,col,fun _ _ _ ↦ rfl,empty,fun _ _ _ _ h ↦ by omega⟩
  obtain ⟨n,R,h⟩ := ruralDivisions_aux_effect.whileLT (I := I) (B := B) (x := 24) (y := 27)
    (by decide) (by decide) (by omega) (by omega) g.unit (b*b) init
    (fun _ _ _ h ↦ by rw [h.col,h.grid.cols])
    (fun _ hy _ h ↦ h.column lo large small room hy)
  refine ⟨n,R,h.grid,h.saved,h.empty,?_⟩
  unfold Table
  rw [h.grid.base,h.grid.start,sq]
  exact fun x y hx hy ↦ h.filled x y hx hy (.inl hy)

end
end radix

namespace radix

open GraphMinor.Compute

private theorem cube_exists (u : ℕ) : ∃ b : ℕ, u < b^3 :=
  ⟨u+1,lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_self_pow (by decide) _)⟩

private def root (u : ℕ) := Nat.find (cube_exists u)

private theorem root_high (u : ℕ) : u < root u ^ 3 := Nat.find_spec (cube_exists u)

private theorem root_low (u : ℕ) {a : ℕ} (h : a < root u) : a^3 ≤ u :=
  le_of_not_gt (Nat.find_min (cube_exists u) h)

private theorem root_le (u : ℕ) : root u ≤ u+1 :=
  Nat.find_min' (cube_exists u) ((Nat.lt_succ_self _).trans_le (Nat.le_self_pow (by decide) _))

private theorem large (i : ruralDivisions_aux_instance) : 2 ≤ root i.u := by
  have size := Fintype.card_le_of_injective _ i.distinct
  rw [Fintype.card_fin,Fintype.card_fin] at size
  by_contra! small
  have bd := Nat.pow_le_pow_left (show root i.u ≤ 1 by omega) 3
  have := root_high i.u
  omega

private theorem root_bound (i : ruralDivisions_aux_instance) : root i.u ^ 3 ≤ 8*i.u := by
  have := large i
  have le := root_low i.u (by omega : root i.u-1 < root i.u)
  have bound := Nat.pow_le_pow_left (by omega : root i.u ≤ 2*(root i.u-1)) 3
  rw [mul_pow] at bound
  omega

private theorem buildTime_bound (i : ruralDivisions_aux_instance) :
    buildTime (root i.u) ≤ 64 * buildTime 1 * (i.u+1)*(i.m+i.u+1) := by
  let b := root i.u
  have hi : b^3 ≤ 8*i.u := root_bound i
  have lo : 2 ≤ b := large i
  have dim : b*b ≤ b^3 := by rw [← sq]; exact Nat.pow_le_pow_right (by omega) (by decide)
  have pos := pow_pos (by omega : 0 < b) 3
  have x : columnTime (b^3) + 1 ≤ (columnTime 1 + 1)*b^3 := by
    unfold columnTime
    rw [Nat.add_mul,Nat.add_mul,Nat.add_mul]
    exact Nat.add_le_add (Nat.add_le_add (Nat.le_mul_of_pos_right _ pos)
      (Nat.add_le_add (ruralDivisions_aux_forBound le_rfl pos)
        (Nat.le_mul_of_pos_right _ pos))) (Nat.le_mul_of_pos_right _ pos)
  have limit := Nat.mul_le_mul (dim.trans hi) hi
  have y : b*b*b^3 ≤ 64*(i.u+1)*(i.m+i.u+1) := by nlinarith
  have z : buildTime b ≤ buildTime 1 * (b*b*b^3) := by
    have positive := Nat.mul_pos (Nat.mul_pos (by omega : 0 < b) (by omega : 0 < b)) pos
    have step : b*b*(columnTime (b^3)+1) ≤ (columnTime 1+1)*(b*b*b^3) :=
      (Nat.mul_le_mul_left _ x).trans (by rw [Nat.mul_left_comm])
    unfold buildTime ruralDivisions_aux_selectTime
    rw [Nat.add_mul,Nat.add_mul,Nat.add_mul,one_mul,one_mul]
    exact Nat.add_le_add (Nat.le_mul_of_pos_right _ positive)
      (Nat.add_le_add (Nat.le_mul_of_pos_right _ positive)
        (Nat.add_le_add step (Nat.le_mul_of_pos_right _ positive)))
  exact z.trans ((Nat.mul_le_mul_left _ y).trans (by ring_nf; exact le_rfl))

/-- Word width for the simple projection. Its edge count has two
different bounds: by the number of input edges for the running time,
and by the square of the vertex count for the radix. -/
private def volume (i : ruralDivisions_aux_instance) :=
  (i.u+1)*(i.underlying.edgeFinset.card+i.u+1)

private def width (i : ruralDivisions_aux_instance) (c : ℕ) := wordSize c (volume i)

private def digits (c : ℕ) := 12*c+1

private theorem width_low (i : ruralDivisions_aux_instance) {c : ℕ} (pos : 0 < c) :
    i.u*i.u < 2 ^ width i c ∧ i.u < 2 ^ width i c := by
  have l := Nat.mul_le_mul (show i.u ≤ i.u+1 by omega)
    (show i.u ≤ i.underlying.edgeFinset.card+i.u+1 by omega)
  have h : i.u*i.u ≤ volume i := l
  have k : i.u+1 ≤ volume i := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  exact ⟨lt_two_pow_wordSize_of_le pos (by omega : i.u*i.u ≤ volume i + 1),
    lt_two_pow_wordSize_of_le pos (by omega : i.u ≤ volume i + 1)⟩

private theorem width_high (i : ruralDivisions_aux_instance) (c : ℕ) :
    2 ^ width i c ≤ root i.u ^ digits c := by
  let b := root i.u
  have lo : 2 ≤ b := large i
  have u : i.u+1 ≤ b^3 := root_high i.u
  have e := underlying.square i
  have dim : i.underlying.edgeFinset.card+i.u+1 ≤ b^3*b^3 :=
    le_trans (by nlinarith : _ ≤ (i.u+1)*(i.u+1)) (Nat.mul_le_mul u u)
  have cap : volume i ≤ b^9 := (Nat.mul_le_mul u dim).trans (by rw [← pow_add,← pow_add])
  have log := Nat.pow_log_le_self 2 (by omega : volume i+2 ≠ 0)
  have big := Nat.mul_le_mul_left (b^9) (Nat.pow_le_pow_left lo 3)
  rw [← pow_add] at big
  change b^9 * 8 ≤ b^12 at big
  have n := Nat.le_self_pow (by decide : 9 ≠ 0) b
  have base : 2 ^ (Nat.log 2 (volume i+2)+1) ≤ b^12 := by rw [pow_succ]; omega
  unfold width wordSize digits
  rw [Nat.mul_comm c, pow_mul, pow_succ _ (12*c), pow_mul _ 12 c]
  exact (Nat.pow_le_pow_left base c).trans (Nat.le_mul_of_pos_right _ (by omega))

end radix

namespace radix

open Function (update)
open ruralDivisions_aux_expr (lit peek)
open ruralDivisions_aux_fragment (seq)

private def squareCode := ruralDivisions_aux_assign (lit 27) (peek (lit 31) *ᵣ peek (lit 31))

private def cubeCode := ruralDivisions_aux_assign (lit 28) (peek (lit 27) *ᵣ peek (lit 31))

private def grow := seq (seq (ruralDivisions_aux_incr 31) squareCode) cubeCode

private def sizeCode := ruralDivisions_aux_whileLT 28 26 grow

private def sizeCost (b : ℕ) :=
  ruralDivisions_aux_selectTime (peek (lit 28)) (peek (lit 26)) (b*(grow.length+1))

private theorem chooseRadix {m : ℕ → ℕ} {p B u : ℕ}
    (lo : 40 ≤ p) (small : u+1 ≤ p) (room : p^8 ≤ B)
    (g : Grid p 0 m) (dim : m 26 = u+1) (zero : m 24 = 0) (empty : Blank p m) :
    ∃ n, ruralDivisions_aux_effect sizeCode B m (sizeCost (root u)) n ∧
      Grid p (root u) n ∧ Untouched p m n ∧ Blank p n ∧ n 24 = 0 := by
  have free := (Nat.le_self_pow (by decide : 8 ≠ 0) p).trans room
  let I := fun j n ↦ Grid p j n ∧ Untouched p m n ∧ Blank p n ∧ n 24 = 0 ∧ n 26 = u+1
  have init : I 0 m := ⟨g,fun _ _ _ ↦ rfl,empty,zero,dim⟩
  have guard (j) (hj : j ≤ root u) (n) (h : I j n) : n 28 < n 26 ↔ j < root u := by
    rw [h.1.rows,h.2.2.2.2]
    exact ⟨fun l ↦ lt_of_le_of_ne hj (fun e ↦ by
      subst j; have := root_high u; omega),fun l ↦ Nat.lt_succ_of_le (root_low _ l)⟩
  have step (j) (hj : j < root u) (n) (h : I j n) :
      ∃ v, ruralDivisions_aux_effect grow B n grow.length v ∧ I (j+1) v := by
    have upper := root_le u
    have val : j+1 ≤ p := by omega
    have square : (j+1)*(j+1) ≤ B := by
      rw [← sq]
      exact (Nat.pow_le_pow_left val 2).trans
        ((Nat.pow_le_pow_right (by omega : 0 < p) (by decide : 2 ≤ 8)).trans room)
    have cube : (j+1)*(j+1)*(j+1) ≤ B := by
      rw [← sq,← pow_succ]
      exact (Nat.pow_le_pow_left val 3).trans
        ((Nat.pow_le_pow_right (by omega : 0 < p) (by decide : 3 ≤ 8)).trans room)
    let a := update n 31 (j+1)
    let b := update a 27 ((j+1)*(j+1))
    have l := ruralDivisions_aux_effect.incr (B := B) h.1.unit (by decide) (by omega)
      h.1.base (by omega)
    have unit := h.1.unit
    have r : ruralDivisions_aux_effect squareCode B a squareCode.length b :=
      .assign (by simp [a,unit]) (.lit (by decide) (by omega))
        (.times (.peek (.lit (by decide) (by omega)) (by decide) (by simp [a]))
          (.peek (.lit (by decide) (by omega)) (by decide) (by simp [a])) square)
    have t : ruralDivisions_aux_effect cubeCode B b cubeCode.length
        (update b 28 ((j+1)*(j+1)*(j+1))) :=
      .assign (by simp [b,a,unit]) (.lit (by decide) (by omega))
        (.times (.peek (.lit (by decide) (by omega)) (by decide) (by simp [b]))
          (.peek (.lit (by decide) (by omega)) (by decide) (by simp [b,a])) cube)
    refine ⟨_,(l.seq r).seq t,?_,?_,?_,?_,?_⟩
    · constructor <;> simp [b,a,h.1.start,unit,pow_succ]
    · intro z hz ok
      simp [a,b,show z ≠ 31 by omega,show z ≠ 27 by omega,show z ≠ 28 by omega,h.2.1 z hz ok]
    · intro s k
      generalize eq : p+2*key s k = z
      simp [a,b,show z ≠ 31 by omega,show z ≠ 27 by omega,show z ≠ 28 by omega]
      rw [← eq,h.2.2.1]
    · simp [a,b,h.2.2.2.1]
    simp [a,b,h.2.2.2.2]
  obtain ⟨n,R,h',saved,fresh,col,_⟩ := ruralDivisions_aux_effect.whileLT
    (B := B) (x := 28) (y := 26) (I := I) (by decide) (by decide) (by omega)
      (by omega) g.unit (root u) init guard step
  exact ⟨n,R,h',saved,fresh,col⟩

private def buffer (i : ruralDivisions_aux_instance) := i.counts i.u+i.m

private def output (i : ruralDivisions_aux_instance) := buffer i+2*i.u

private def origin (i : ruralDivisions_aux_instance) := output i+16*i.u+31

private theorem origin_low (i : ruralDivisions_aux_instance) :
    49 ≤ i.limit ∧ i.flags+i.u ≤ buffer i ∧ i.u+1 ≤ origin i ∧ 40 ≤ origin i := by
  have := i.flagsLow
  have l : 49 ≤ i.limit := by unfold limit; omega
  unfold origin output buffer counts rim
  omega

private theorem origin_high (i : ruralDivisions_aux_instance) :
    origin i ≤ (i.u+i.m+2)^20 := by
  have h := maskSpace i
  have u := (Nat.le_self_pow (by decide : 19 ≠ 0) (i.u+i.m+2))
  have l := Nat.mul_le_mul_left ((i.u+i.m+2)^19) (by omega : 2 ≤ i.u+i.m+2)
  rw [← pow_succ] at l
  change (i.u+i.m+2)^19*2 ≤ (i.u+i.m+2)^20 at l
  unfold origin output buffer
  omega

end radix

namespace radix

open Function (update)
open ruralDivisions_aux_expr (lit peek)
open ruralDivisions_aux_fragment (seq)

private def slots : List ℕ := [24,25,26,27,28,30,31]

private def afterLabels := peek (lit 34) +ᵣ peek (lit 6)

private def block := afterLabels +ᵣ lit 2 *ᵣ peek (lit 4)

private def params : ℕ → ruralDivisions_aux_expr
  | 25 => block
  | 26 => peek (lit 4) +ᵣ lit 1
  | 30 => block +ᵣ lit 16 *ᵣ peek (lit 4) +ᵣ lit 31
  | _ => lit 0

private def setup := loadFields params slots

private def expected (i : ruralDivisions_aux_instance) : ℕ → ℕ
  | 25 => output i
  | 26 => i.u+1
  | 30 => origin i
  | _ => 0

private structure Layout (i : ruralDivisions_aux_instance) (B : ℕ) (m : ℕ → ℕ) : Prop where
  workspace : Workspace m
  base : m 30 = origin i
  radix : m 31 = root i.u
  fields : i.maskInput B (output i) m
  free : ∀ j, output i ≤ j → j < origin i → m j = 0

section

variable {i : ruralDivisions_aux_instance} {m n : ℕ → ℕ} {B : ℕ}

private theorem Layout.keep (h : Layout i B m) (valid : Workspace n)
    (b : n 30 = m 30) (r : n 31 = m 31)
    (eq : ∀ j, j < origin i → j < 7 ∨ j = 25 ∨ j = 32 ∨ 39 ≤ j → n j = m j) :
    Layout i B n := by
  obtain ⟨lo,l,u,p⟩ := origin_low i
  have lt := i.flagsLow
  have data := h.fields
  have floor := data.floor
  refine ⟨valid,b.trans h.base,r.trans h.radix,⟨data.data.change ?_,data.low,data.high,?_,?_,?_⟩,?_⟩
  · intro j hj
    exact eq j (by unfold origin; omega) (by omega)
  · exact (eq 25 (by omega) (by omega)).trans data.base
  · exact (eq 32 (by omega) (by omega)).trans data.flags
  · intro x
    exact (eq _ (by unfold origin; have := data.low; omega) (by omega)).trans (data.core x)
  intro j hj upper
  exact (eq j upper (by omega)).trans (h.free j hj upper)

private theorem Layout.frame (h : Layout i B m) (valid : Workspace n) (f : Frame m n) :
    Layout i B n := by
  have lo := h.workspace.start
  refine h.keep valid (f.size lo) (f 31 (by omega) (by decide) (by decide)) ?_
  intro j hj eq
  exact f _ (by rw [h.base]; omega) (by omega) (by omega)

private theorem readParams (h : i.labelState B (i.counts i.u) i.u m)
    (room : origin i ≤ B) (n : ℕ → ℕ) (unchanged : ∀ j, j ∉ slots → n j = m j)
    (j : ℕ) (hj : j ∈ slots) :
    j ≤ B ∧ ruralDivisions_aux_expr.read B n 8 (params j) (expected i j) := by
  obtain ⟨l,c,z,p⟩ := origin_low i
  have input := h.input.data
  have u := (unchanged 4 (by decide)).trans input.vertices
  have a := (unchanged 34 (by decide)).trans h.base
  have k := (unchanged 6 (by decide)).trans input.edges
  have free : i.counts i.u+i.m+2*i.u+16*i.u+31 ≤ B := room
  have bufferEq : buffer i = i.counts i.u+i.m := rfl
  have outEq : output i = buffer i+2*i.u := rfl
  have base : ruralDivisions_aux_expr.read B n 8 block (output i) :=
    .plus (.plus (.peek (.lit (by decide) (by omega)) (by decide) a)
      (.peek (.lit (by decide) (by omega)) (by decide) k) (by omega))
      (.times (.lit (by decide) (by omega))
        (.peek (.lit (by decide) (by omega)) (by decide) u) (by omega)) (by omega)
  simp only [slots,List.mem_cons,List.not_mem_nil,or_false] at hj
  refine ⟨by omega,?_⟩
  rcases hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact .lit (by decide) (Nat.zero_le _)
  · exact base
  · exact .plus (.peek (.lit (by decide) (by omega)) (by decide) u)
      (.lit (by decide) (by omega)) (by omega)
  · exact .lit (by decide) (Nat.zero_le _)
  · exact .lit (by decide) (Nat.zero_le _)
  · exact .plus (.plus base (.times (.lit (by decide) (by omega))
      (.peek (.lit (by decide) (by omega)) (by decide) u) (by omega))
      (by unfold origin at room; omega)) (.lit (by decide) (by omega)) room
  exact .lit (by decide) (Nat.zero_le _)

end
end radix

namespace radix

open GraphMinor.Compute
open ruralDivisions_aux_fragment (seq)

private def setupTable := seq (seq setup sizeCode) fillTable

private def initPrice := setup.length+sizeCost 1+64*buildTime 1

section

variable {i : ruralDivisions_aux_instance} {m n : ℕ → ℕ} {B : ℕ}

private theorem Workspace.blank (h : Workspace m) (tab : Table m) (zero : Blank (m 30) m)
    (d w : ℕ) (fit : 2^w ≤ m 31 ^ d) : Model d w m (initState []) := by
  have empty (r : ℕ) : Stored m d r 0 :=
    ⟨pow_pos (lt_of_lt_of_le (by decide : 0 < 2) h.large) _,
      fun j _ ↦ by rw [zero r j,Nat.zero_div]⟩
  have arrays (a : ℕ) : (initState []).arrs a = [] := by simp [initState]
  exact ⟨h,tab,fit,fun _ ↦ empty _,fun a ↦ by rw [arrays]; exact empty _,
    fun a j hj ↦ False.elim (by simp [arrays] at hj)⟩

private theorem sizeCost_bound (u : ℕ) : sizeCost (root u) ≤ sizeCost 1 * (u+1) := by
  unfold sizeCost ruralDivisions_aux_selectTime
  rw [Nat.add_mul,Nat.add_mul,Nat.add_mul,one_mul]
  exact Nat.add_le_add (Nat.le_mul_of_pos_right _ (by omega))
    (Nat.add_le_add (Nat.le_mul_of_pos_right _ (by omega))
      (Nat.add_le_add (by rw [Nat.mul_comm _ (u+1)]; exact Nat.mul_le_mul_right _ (root_le _))
        (Nat.le_mul_of_pos_right _ (by omega))))

/-- No initial scratch values are assumed. The blank part of the
labelled graph input is supplied by the preceding label sweep. -/
private theorem initRun (h : i.labelState B (i.counts i.u) i.u m)
    (room : origin i ^ 8 ≤ B) (c : ℕ) :
    ∃ n, ruralDivisions_aux_effect setupTable B m (initPrice*(i.u+1)*(i.m+i.u+1)) n ∧
      Layout i B n ∧ Model (digits c) (width i c) n (initState []) ∧ Blank (origin i) n ∧
      ∀ j, buffer i ≤ j → j < output i → n j = 0 := by
  obtain ⟨lo,l,u,p⟩ := origin_low i
  have high := (Nat.le_self_pow (by decide : 8 ≠ 0) (origin i)).trans room
  obtain ⟨a,L,val,same⟩ := loadFields.run (f := params) (v := expected i)
    slots h.input.data.unit (by decide) (readParams h high)
  have base : Grid (origin i) 0 a :=
    ⟨(same 2 (by decide)).trans h.input.data.unit,val 30 (by decide),val 31 (by decide),
      val 27 (by decide),val 28 (by decide)⟩
  have low := i.flagsLow
  have keep (j) (hj : 39 ≤ j) : a j = m j := same j (by simp [slots]; omega)
  have le : buffer i ≤ output i := Nat.le_add_right ..
  have more : output i ≤ origin i := by unfold origin; omega
  have empty : Blank (origin i) a := by
    intro r j
    exact (keep _ (by omega)).trans (h.fresh _ (by change buffer i ≤ _; omega))
  obtain ⟨v,A,g,ok,fresh,col⟩ := chooseRadix p u room base
    (val 26 (by decide)) (val 24 (by decide)) empty
  obtain ⟨z,D,grid,mem,blank,tab⟩ := g.fill p (large i) ((root_le _).trans u) room col fresh
  have untouched (j) (hj : j < origin i) (free : j < 7 ∨ j = 32 ∨ 39 ≤ j) :
      z j = m j :=
    (mem j hj (by omega)).trans ((ok j hj (by omega)).trans (same j (by simp [slots]; omega)))
  have ws : Workspace z := ⟨grid.unit,by rwa [grid.start],by rw [grid.base]; exact large _,
    by rw [grid.base,grid.start]; exact (root_le _).trans u⟩
  have keepZero (j) (hj : buffer i ≤ j) (upper : j < origin i) : z j = 0 :=
    (untouched j upper (by omega)).trans (h.fresh _ hj)
  have data : i.tables B z := h.input.data.change
    (fun j hj ↦ untouched _ (by omega) (by omega))
  have out : z 25 = output i := (mem 25 (by omega) (by omega)).trans
    ((ok 25 (by omega) (by omega)).trans (val 25 (by decide)))
  have mask : i.maskInput B (output i) z :=
    ⟨data,by omega,by unfold origin at high; omega,out,
      (untouched 32 (by omega) (by omega)).trans h.input.retainedBase,
      fun x ↦ (untouched _ (by omega) (by omega)).trans (h.input.retained x)⟩
  refine ⟨z,((L.seq A).seq D).mono ?_,
    ⟨ws,grid.start,grid.base,mask,fun j hj ↦ keepZero j (by omega)⟩,
    ws.blank tab (by rwa [grid.start]) _ _ (by rw [grid.base]; exact width_high ..),blank,
    fun j hj lt ↦ keepZero _ hj (by omega)⟩
  change setup.length + sizeCost (root i.u) + buildTime (root i.u) ≤ _
  rw [initPrice,Nat.add_mul,Nat.add_mul _ (64*buildTime 1*(i.u+1)),Nat.add_mul setup.length]
  refine Nat.add_le_add ?_ (buildTime_bound i)
  exact le_trans (Nat.add_le_add (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)) (sizeCost_bound _))
    (Nat.le_mul_of_pos_right _ (by omega))

end
end radix

namespace radix

open GraphMinor.Compute
open Function (update)
open ruralDivisions_aux_expr (lit peek)

section

variable {Ω : Type} {F : Inputs Ω} {x : Ω → ℕ}

/-- The input vertex numbers and counters are each shorter than
three digits. Extracting their components only requires table reads. -/
private theorem Inputs.Ready.short (h : F.Ready x) (tab : ∀ i, Table (F.mem i))
    (small : ∀ i, x i < F.rad i^3) : (F.kit tab).Word x := by
  let G := F.kit tab
  have less (i) : G.base i < G.base i^2 := by have := G.large i; nlinarith
  intro j
  induction j with
  | zero => simpa using (show G.reach x from h)
  | succ j ih =>
    have step := G.table ih G.size (fun i ↦ (Nat.div_le_self _ _).trans_lt (small i)) less
    exact G.replace step (fun i ↦ by rw [pow_succ,Nat.div_div_eq_div_mul])

private theorem Inputs.vertex (F : Inputs Ω) (i : Ω → ruralDivisions_aux_instance)
    (data : ∀ j, (i j).tables (F.size j) (F.mem j)) (r : Fin 4) :
    F.Ready (fun j ↦ ((i j).corners r).val) := by
  have room (j) : (i j).u ≤ F.size j := by
    exact le_trans (by unfold ruralDivisions_aux_instance.limit; omega) (data j).room
  refine ⟨F.fitsSize.le (fun j ↦ ((i j).corners r).isLt.le.trans (room j)),fun s ↦ ?_⟩
  obtain ⟨d,b⟩ := F.fitsSize.add (F.constant (2*s+1))
  refine ⟨ruralDivisions_aux_assign (tmp s) (terminalExpr r),d,?_⟩
  intro j B space m h
  have w := h.keep (F.valid j)
  have lo : 40 ≤ F.size j := (F.valid j).start
  have eq : m 30 = F.size j := h.low (le_trans (by decide) (F.valid j).start)
  have cap : F.size j+(2*s+1) ≤ B := (b j).trans space
  have old := (data j).room
  have t := (data j).change (n := m) (fun k hk ↦ h.low (by change k ≤ F.size j; omega))
  have a : (i j).tables B m :=
    ⟨by omega,t.unit,t.vertices,t.edges,t.entry,t.term,t.heads,t.links⟩
  exact ⟨_,ruralDivisions_aux_effect.assign w.unit (w.tmpRead (by omega) (by decide))
    (a.terminal r (by decide)),Clean.write _ _ _,Function.update_self ..⟩

end

/-- The two boundary arrays have one entry per vertex. Row x of
the neighbour array has reserved interval [x*u, x*u+u). -/
private inductive Initial
  | size | terminal (j : Fin 4) | length (a : ℕ)
  | start | stop | neighbor

private def header : Fin 4 → ℕ
  | 0 => 31
  | 2 => 32
  | 1 => 33
  | _ => 34

private def Initial.name (i : ruralDivisions_aux_instance) (m : ℕ → ℕ) : Initial → ℕ
  | .size => reg 30
  | .terminal j => reg (header j)
  | .length a => len a
  | .start => cell 30 (m 24)
  | .stop => cell 31 (m 24)
  | .neighbor => cell 32 (m 24*i.u+m 26)

private def Initial.val (i : ruralDivisions_aux_instance) (m : ℕ → ℕ) : Initial → ℕ
  | .size => i.u
  | .terminal j => (i.corners j).val
  | .length a => if a = 32 then i.u*i.u else i.u
  | .start => m 24*i.u
  | .stop => m 24*i.u+m 26
  | .neighbor => m 23

private structure Cursor (i : ruralDivisions_aux_instance) (m : ℕ → ℕ) : Prop where
  row : m 24 ≤ i.u
  col : m 23 ≤ i.u
  off : m 26 ≤ i.u

private structure InitData where
  i : ruralDivisions_aux_instance
  m : ℕ → ℕ
  B : ℕ
  valid : Layout i B m
  mark : Cursor i m
  lookup : Table m

private def initInputs : Inputs InitData := ⟨InitData.m,fun j ↦ j.valid.workspace⟩

private theorem InitData.vertices (j : InitData) : j.i.u ≤ initInputs.size j := by
  change j.i.u ≤ j.m 30
  rw [j.valid.base]
  exact (Nat.le_succ _).trans (origin_low _).2.2.1

private theorem InitData.tables (j : InitData) : j.i.tables (initInputs.size j) j.m := by
  have h := j.valid.fields.data
  have bound := j.valid.fields.floor.2
  have eq : initInputs.size j = origin j.i := j.valid.base
  exact ⟨by rw [eq]; unfold origin; omega,h.unit,h.vertices,h.edges,h.entry,h.term,h.heads,h.links⟩

private theorem InitData.fits (j : InitData) : j.i.u < initInputs.rad j ^ 3 := by
  change j.i.u < j.m 31 ^ 3
  rw [j.valid.radix]
  exact root_high _

private theorem Initial.small (a : Initial) (j : InitData) (c : ℕ) (pos : 0 < c) :
    a.val j.i j.m < initInputs.rad j ^ digits c := by
  have big := j.fits
  have l := j.valid.workspace.large
  have lo : 2 ≤ initInputs.rad j := l
  have bound := Nat.mul_le_mul (show j.i.u+1 ≤ initInputs.rad j ^ 3 from big)
    (show j.i.u+1 ≤ initInputs.rad j ^ 3 from big)
  rw [← pow_add] at bound
  apply lt_of_lt_of_le _ (Nat.pow_le_pow_right (by omega : 0 < initInputs.rad j)
    (by unfold digits; omega : 3+3 ≤ digits c))
  have r := Nat.mul_le_mul_right j.i.u j.mark.row
  have o := j.mark.off
  have t := j.mark.col
  cases a with
  | terminal k => exact ((j.i.corners k).isLt).trans (by nlinarith)
  | length a => simp only [Initial.val]; split <;> nlinarith
  | _ => simp only [Initial.val]; nlinarith

private theorem Initial.ready (a : Initial) :
    initInputs.Ready (fun j ↦ a.name j.i j.m) ∧
      (initInputs.kit InitData.lookup).Word (fun j ↦ a.val j.i j.m) := by
  let F := initInputs
  let G := F.kit InitData.lookup
  have u : F.Ready (fun j ↦ j.i.u) := .load (a := 4) (F.fitsSize.le InitData.vertices)
    (by decide) (by decide) (fun j ↦ j.tables.vertices)
  have row : F.Ready (fun j ↦ j.m 24) := .load (a := 24)
    (F.fitsSize.le fun j ↦ j.mark.row.trans j.vertices) (by decide) (by decide) (fun _ ↦ rfl)
  have col : F.Ready (fun j ↦ j.m 23) := .load (a := 23)
    (F.fitsSize.le fun j ↦ j.mark.col.trans j.vertices) (by decide) (by decide) (fun _ ↦ rfl)
  have off : F.Ready (fun j ↦ j.m 26) := .load (a := 26)
    (F.fitsSize.le fun j ↦ j.mark.off.trans j.vertices) (by decide) (by decide) (fun _ ↦ rfl)
  have U := u.short InitData.lookup InitData.fits
  have product := (row.short InitData.lookup (fun j ↦ j.mark.row.trans_lt j.fits)).product
    U 3 InitData.fits
  cases a with
  | size => exact ⟨F.number _,U⟩
  | terminal r =>
    exact ⟨F.number _,(F.vertex InitData.i InitData.tables r).short InitData.lookup
      (fun j ↦ (j.i.corners r).isLt.trans j.fits)⟩
  | length a =>
    refine ⟨F.number _,?_⟩
    by_cases eq : a = 32
    · simpa only [Initial.val,ite_eq_left eq] using U.product U 3 InitData.fits
    simpa only [Initial.val,ite_eq_right eq] using U
  | start => exact ⟨row.entry _,product⟩
  | stop => exact ⟨row.entry _,product.add (off.short InitData.lookup
      (fun j ↦ j.mark.off.trans_lt j.fits))⟩
  | neighbor => exact ⟨((row.mul u).add off).entry 32,
      col.short InitData.lookup (fun j ↦ j.mark.col.trans_lt j.fits)⟩

private theorem Initial.code (a : Initial) (c : ℕ) (pos : 0 < c) :
    ∃ (p : ruralDivisions_aux_fragment) (e : ℕ), ∀ i m B, Layout i B m → Cursor i m →
      Table m → origin i ^ e ≤ B →
      ∃ n, ruralDivisions_aux_effect p B m p.length n ∧ Writes m n (a.name i m) ∧
        Stored n (digits c) (a.name i m) (a.val i m) := by
  obtain ⟨p,e,run⟩ := initInputs.write (digits c) (y := fun j : InitData ↦ a.val j.i j.m)
    a.ready.1 (fun k ↦ a.ready.2 k) (fun j ↦ a.small j c pos)
  refine ⟨p,e,fun i m B h idx tab room ↦ run ⟨i,m,B,h,idx,tab⟩ B ?_⟩
  change m 30 ^ e ≤ B
  rwa [h.base]

end radix

namespace radix

open GraphMinor.Compute
open ruralDivisions_aux_fragment (seq)

private def field (t : Fin 8) := if t.val < 5 then reg (30+t.val) else len (25+t.val)

private def action : Fin 8 → Initial
  | 0 => .size
  | 1 => .terminal 0
  | 2 => .terminal 2
  | 3 => .terminal 1
  | 4 => .terminal 3
  | 5 => .length 30
  | 6 => .length 31
  | 7 => .length 32

private def datum (i : ruralDivisions_aux_instance) (t : Fin 8) := (action t).val i (fun _ ↦ 0)

private theorem field_inj : Injective field := by
  intro x y eq
  unfold field reg len at eq
  split at eq <;> split at eq <;> apply Fin.ext <;> omega

private theorem headers (l : List (Fin 8)) (c : ℕ) (pos : 0 < c) :
    ∃ (p : ruralDivisions_aux_fragment) (e : ℕ), ∀ i m B, Layout i B m → Cursor i m →
      Table m → origin i ^ e ≤ B →
      ∃ n, ruralDivisions_aux_effect p B m p.length n ∧ Layout i B n ∧ Table n ∧
        (∀ j, j ≤ origin i → n j = m j) ∧
        (∀ t ∈ l, Stored n (digits c) (field t) (datum i t)) ∧
        ∀ r, (∀ t ∈ l, r ≠ field t) → Stored m (digits c) r 0 → Stored n (digits c) r 0 := by
  induction l with
  | nil => exact ⟨.empty,0,fun i m B h _ t _ ↦
      ⟨_,.empty,h,t,fun _ _ ↦ rfl,by simp,fun _ _ z ↦ z⟩⟩
  | cons a l ih =>
    obtain ⟨p,e,stage⟩ := ih
    obtain ⟨q,d,write⟩ := (action a).code c pos
    refine ⟨seq p q,e+d,?_⟩
    intro i m B h idx t room
    have lo := (origin_low i).2.2.2
    have cap (k) (le : k ≤ e+d) :=
      (Nat.pow_le_pow_right (by omega : 0 < origin i) le).trans room
    obtain ⟨n,L,v,tab,same,old,empty⟩ := stage i m B h idx t (cap _ (Nat.le_add_right ..))
    have cur : Cursor i n := by
      constructor <;> rw [same _ (by omega)] <;> first | exact idx.row | exact idx.col | exact idx.off
    obtain ⟨z,R,g,done⟩ := write i n B v cur tab (cap _ (Nat.le_add_left ..))
    have name : (action a).name i n = field a := by fin_cases a <;> rfl
    have val : (action a).val i n = datum i a := by fin_cases a <;> rfl
    rw [name] at g
    rw [name,val] at done
    refine ⟨z,L.seq R,v.frame (g.keep v.workspace) g.frame,g.table v.workspace tab,
      fun j hj ↦ (g.low j (by rwa [v.base])).trans (same j hj),?_,?_⟩
    · intro b hb
      by_cases eq : b = a
      · exact eq.symm ▸ done
      exact g.save v.workspace (field_inj.ne eq) (old b ((List.mem_cons.mp hb).resolve_left eq))
    exact fun r ne zero ↦ g.save v.workspace (ne a List.mem_cons_self)
      (empty r (fun b hb ↦ ne b (List.mem_cons_of_mem _ hb)) zero)

private def initial (i : ruralDivisions_aux_instance) : State where
  regs r := if r = 30 then i.u else if r = 31 then (i.corners 0).val else
    if r = 32 then (i.corners 2).val else if r = 33 then (i.corners 1).val else
    if r = 34 then (i.corners 3).val else 0
  arrs a := List.replicate (if a = 30 ∨ a = 31 then i.u else if a = 32 then i.u*i.u else 0) 0

private theorem startState {m : ℕ → ℕ} {i : ruralDivisions_aux_instance} {B c : ℕ}
    (h : Layout i B m) (t : Table m)
    (fields : ∀ j : Fin 8, Stored m (digits c) (field j) (datum i j))
    (zero : ∀ r, (∀ j, r ≠ field j) → Stored m (digits c) r 0) :
    Model (digits c) (width i c) m (initial i) := by
  refine ⟨h.workspace,t,by rw [h.radix]; exact width_high ..,?_,?_,?_⟩
  · intro r
    simp only [initial]
    by_cases a : r = 30
    · subst r; exact fields 0
    by_cases b : r = 31
    · subst r; exact fields 1
    by_cases d : r = 32
    · subst r; exact fields 2
    by_cases e : r = 33
    · subst r; exact fields 3
    by_cases f : r = 34
    · subst r; exact fields 4
    rw [if_neg a,if_neg b,if_neg d,if_neg e,if_neg f]
    apply zero
    intro j
    unfold field reg len
    split <;> omega
  · intro a
    simp only [initial,List.length_replicate]
    by_cases l : a = 30
    · subst a
      exact fields 5
    by_cases r : a = 31
    · subst a
      exact fields 6
    by_cases e : a = 32
    · subst a
      exact fields 7
    rw [ite_eq_right (by tauto : ¬(a = 30 ∨ a = 31)),ite_eq_right e]
    apply zero
    intro j
    unfold field reg len
    split <;> omega
  intro a k hk
  simp only [initial,List.getElem_replicate]
  apply zero
  intro j
  unfold field reg len cell
  split <;> omega

end radix

namespace radix

open GraphMinor.Compute
open Function (update)
open ruralDivisions_aux_expr (lit peek)
open ruralDivisions_aux_fragment (seq)

private def resetRegs := seq (seq (ruralDivisions_aux_assign (lit 23) (lit 0))
  (ruralDivisions_aux_assign (lit 24) (lit 0))) (ruralDivisions_aux_assign (lit 26) (lit 0))

private structure Loaded (i : ruralDivisions_aux_instance) (c B : ℕ) (m : ℕ → ℕ)
    (s : State) : Prop where
  layout : Layout i B m
  state : Model (digits c) (width i c) m s

section

variable {i : ruralDivisions_aux_instance} {m n : ℕ → ℕ} {c B a : ℕ} {s : State}

private theorem Loaded.put (h : Loaded i c B m s)
    (ok : a = 23 ∨ a = 24 ∨ a = 26 ∨ buffer i ≤ a ∧ a < output i)
    (z : ℕ) : Loaded i c B (update m a z) s := by
  have ws := h.layout.workspace
  have data := h.layout.fields
  have eq := h.layout.base
  have lo := ws.start
  have l := i.flagsLow
  have low := origin_low i
  have free : output i < origin i := by unfold origin; omega
  have model : Model (digits c) (width i c) (update m a z) s := by
    have t : ∀ j, update m a z (m 30+2*j) = m (m 30+2*j) := fun _ ↦
      Function.update_of_ne (by omega) _ _
    have b : update m a z 30 = m 30 := Function.update_of_ne (by omega) _ _
    have r : update m a z 31 = m 31 := Function.update_of_ne (by omega) _ _
    have same {x y} (old : Stored m (digits c) x y) : Stored (update m a z) (digits c) x y := by
      unfold Stored
      rw [b,r]
      exact ⟨old.1,fun j hj ↦ (t _).trans (old.2 j hj)⟩
    refine ⟨⟨(Function.update_of_ne (by omega : 2 ≠ a) _ _).trans ws.unit,by rwa [b],
      by rw [r]; exact ws.large,by rw [b,r]; exact ws.small⟩,?_,by rw [r]; exact h.state.fit,
      fun j ↦ same (h.state.regs j),fun j ↦ same (h.state.lengths j),
      fun j k lt ↦ same (h.state.entries j k lt)⟩
    unfold Table
    rw [b,r]
    exact fun x y hx hy ↦ (t _).trans (h.state.lookup x y hx hy)
  refine ⟨⟨model.toWorkspace,(Function.update_of_ne (by omega) _ _).trans eq,
    (Function.update_of_ne (by omega) _ _).trans h.layout.radix,
    ⟨data.data.write (by omega) _,data.low,data.high,
      (Function.update_of_ne (by omega) _ _).trans data.base,
      (Function.update_of_ne (by omega) _ _).trans data.flags,
      fun x ↦ (Function.update_of_ne (by omega) _ _).trans (data.core x)⟩,?_⟩,model⟩
  intro j hj lt
  exact (Function.update_of_ne (by unfold output at *; omega) _ _).trans (h.layout.free j hj lt)

private theorem Loaded.reserve (h : Loaded i c B m s) : 40 ≤ B ∧ origin i ≤ m 30 ∧ i.u ≤ B := by
  have := h.layout.fields.data.room
  unfold limit at this
  exact ⟨by omega,h.layout.base.ge,by omega⟩

end
end radix

namespace radix

open GraphMinor.Compute
open Function (update)
open ruralDivisions_aux_expr (lit peek)
open ruralDivisions_aux_fragment (seq)

private theorem prepareGraph (c : ℕ) (pos : 0 < c) :
    ∃ (p : ruralDivisions_aux_fragment) (e k : ℕ), ∀ (i : ruralDivisions_aux_instance) B m,
      i.labelState B (i.counts i.u) i.u m → origin i ^ e ≤ B →
      ∃ n, ruralDivisions_aux_effect p B m (k*(i.u+1)*(i.m+i.u+1)) n ∧
        Loaded i c B n (initial i) ∧ n 24 = 0 ∧ ∀ j, buffer i ≤ j → j < output i → n j = 0 := by
  obtain ⟨q,d,load⟩ := headers (List.finRange 8) c pos
  refine ⟨seq (seq setupTable resetRegs) q,d+8,initPrice+resetRegs.length+q.length,?_⟩
  intro i B m data room
  have low := origin_low i
  have floor := i.flagsLow
  have cap (j) (le : j ≤ d+8) :=
    (Nat.pow_le_pow_right (by omega : 0 < origin i) le).trans room
  obtain ⟨u,L,layout,blank,pristine,fresh⟩ := initRun data (cap 8 (by omega)) c
  have first : Loaded i c B u (initState []) := ⟨layout,blank⟩
  have lo := first.reserve.1
  let v := update (update (update u 23 0) 24 0) 26 0
  have unit := first.state.unit
  have reset : ruralDivisions_aux_effect resetRegs B u resetRegs.length v :=
    ((ruralDivisions_aux_effect.assign unit (.lit (by decide) (by omega))
      (.lit (by decide) (Nat.zero_le _))).seq
      (.assign (by simp [unit]) (.lit (by decide) (by omega))
        (.lit (by decide) (Nat.zero_le _)))).seq
      (.assign (by simp [unit]) (.lit (by decide) (by omega)) (.lit (by decide) (Nat.zero_le _)))
  have start : Loaded i c B v (initState []) :=
    ((first.put (.inl rfl) _).put (.inr (.inl rfl)) _).put (.inr (.inr (.inl rfl))) _
  have cur : Cursor i v := by constructor <;> simp [v]
  obtain ⟨n,R,h,t,same,fields,keep⟩ := load i v B start.layout cur start.state.lookup
    (cap _ (by omega))
  have old (r) : Stored v (digits c) r 0 := by
    have pos' := pow_pos (by have := start.state.large; omega : 0 < v 31) (digits c)
    refine ⟨pos',fun j _ ↦ ?_⟩
    have s := start.layout.workspace.start
    rw [start.layout.base,Nat.zero_div]
    have p := low.2.2.2
    let a := origin i+2*key r j
    have le : 40 ≤ a := by unfold a; omega
    change v a = 0
    simp only [v,Function.update_of_ne (by omega : a ≠ 26),
      Function.update_of_ne (by omega : a ≠ 24),Function.update_of_ne (by omega : a ≠ 23)]
    exact pristine r j
  have ready := startState (c := c) h t (fun j ↦ fields j (by simp))
    (fun r ne ↦ keep r (fun j _ ↦ ne j) (old r))
  refine ⟨n,((L.seq reset).seq R).mono ?_,⟨h,ready⟩,(same 24 (by omega)).trans (by simp [v]),?_⟩
  · have le (a : ℕ) : a ≤ a*(i.u+1)*(i.m+i.u+1) :=
      (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans
        (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
    simp only [Nat.add_mul]
    exact Nat.add_le_add (Nat.add_le_add le_rfl (le _)) (le _)
  intro j hj high
  rw [same _ (by unfold origin; omega)]
  simp [v,show j ≠ 26 by omega,show j ≠ 24 by omega,show j ≠ 23 by omega,fresh j hj high]

end radix

namespace radix

open GraphMinor.Compute
open Function (update)
open ruralDivisions_aux_expr (lit peek)
open ruralDivisions_aux_fragment (seq)

/-- In row x, the stamp x+1 marks a neighbour. Repeated incidences
write the same stamp and earlier rows need no clearing pass. -/
private def stampBase := peek (lit 25) -ᵣ lit 2 *ᵣ peek (lit 4)

private def stamp (b : Bool) :=
  chooseBy (equalBit (endpointExpr b) (peek (lit 24)))
    (ruralDivisions_aux_assign (stampBase +ᵣ endpointExpr (!b)) (peek (lit 24) +ᵣ lit 1)) .empty

private def stamps := seq (stamp false) (stamp true)

private def stampAll := ruralDivisions_aux_forEach 6 stamps

private def stampCost (k : ℕ) := ruralDivisions_aux_forCost 6 k stamps.length

private def Stamped (i : ruralDivisions_aux_instance) (x : Fin i.u) (m : ℕ → ℕ)
    (S : Fin i.u → Prop) :=
  ∀ y : Fin i.u, m (buffer i+y.val) ≤ x.val+1 ∧ (m (buffer i+y.val) = x.val+1 ↔ S y)

section

variable {i : ruralDivisions_aux_instance} {m n : ℕ → ℕ} {c B a : ℕ} {s : State}
  {x : Fin i.u} {e : Fin i.m} {S : Fin i.u → Prop}

private theorem Layout.space (h : Layout i B m) : 49 ≤ buffer i ∧ buffer i+2*i.u ≤ B := by
  have l := origin_low i
  have f := i.flagsLow
  have eq := h.fields.high
  unfold output at eq
  omega

private theorem Layout.bufferRead (h : Layout i B m) (ha : a ≤ 18) :
    ruralDivisions_aux_expr.read B m a stampBase (buffer i) := by
  have := h.space
  have r : output i - 2*i.u = buffer i := by unfold output; omega
  exact r ▸ (show ruralDivisions_aux_expr.read B m a stampBase (output i - 2*i.u) from
    .minus (.peek (.lit (by omega) (by omega)) (by decide) h.fields.base)
      (.times (.lit (by omega) (by omega))
        (.peek (.lit (by omega) (by omega)) (by decide) h.fields.data.vertices) (by omega))
      (by omega))

private theorem Loaded.stamp (h : Loaded i c B m s) (b : Bool)
    (row : m 24 = x.val) (pos : m 23 = e.val) (st : Stamped i x m S) :
    ∃ n, ruralDivisions_aux_effect (radix.stamp b) B m (radix.stamp b).length n ∧
      Loaded i c B n s ∧ n 24 = x.val ∧ n 23 = e.val ∧
      Stamped i x n (fun y ↦ S y ∨ i.endpoint b e = x ∧ i.endpoint (!b) e = y) := by
  have data := h.layout.fields.data
  have room := h.layout.space
  have l := (i.endpoint b e).isLt
  have r := (i.endpoint (!b) e).isLt
  have test : ruralDivisions_aux_expr.read B m 8 (equalBit (endpointExpr b) (peek (lit 24)))
      (indicator (i.endpoint b e = x)) := by
    rw [Fin.ext_iff]
    exact equalBit.read (by decide) (by omega) (by omega) (by omega)
      (fun _ _ _ ↦ data.endpointExpr b (by omega) pos)
      (fun _ _ _ ↦ .peek (.lit (by omega) (by omega)) (by decide) row)
  by_cases yes : i.endpoint b e = x
  · let y := i.endpoint (!b) e
    have free : buffer i ≤ buffer i+y.val ∧ buffer i+y.val < output i :=
      by unfold output; omega
    have addr : ruralDivisions_aux_expr.read B m 7 (stampBase +ᵣ endpointExpr (!b))
        (buffer i+y.val) :=
      .plus (h.layout.bufferRead (by decide)) (data.endpointExpr _ (by decide) pos) (by omega)
    refine ⟨_,.left data.unit (.lit (by decide) (Nat.zero_le _)) test (indicator.pos.mpr yes)
      (.assign data.unit addr (.plus (.peek (.lit (by decide) (by omega)) (by decide) row)
        (.lit (by decide) (by omega)) (by omega))),h.put (.inr (.inr (.inr free))) _,
      (Function.update_of_ne (by omega) _ _).trans row,
      (Function.update_of_ne (by omega) _ _).trans pos,?_⟩
    intro z
    by_cases eq : y = z
    · subst z
      simp [yes,y]
    have ne := Fin.val_ne_of_ne eq
    rw [Function.update_of_ne (show buffer i+z.val ≠ buffer i+y.val by omega)]
    simpa only [yes,true_and,show i.endpoint (!b) e ≠ z from eq,or_false] using st z
  refine ⟨m,.right data.unit (.lit (by decide) (Nat.zero_le _)) test
    (le_of_not_gt (mt indicator.pos.mp yes)) .empty data.unit,h,row,pos,?_⟩
  simpa [yes] using st

private theorem Loaded.stampAll (h : Loaded i c B m s) (row : m 24 = x.val)
    (blank : ∀ y : Fin i.u, m (buffer i+y.val) ≤ x.val) :
    ∃ n, ruralDivisions_aux_effect radix.stampAll B m (stampCost i.m) n ∧
      Loaded i c B n s ∧ n 24 = x.val ∧
      Stamped i x n (WallGraph.Adj i.graph.tail i.graph.head Set.univ x) := by
  let hit := fun (k : ℕ) (y : Fin i.u) ↦ ∃ j : Fin i.m, j.val < k ∧
    ((i.graph.tail j = x ∧ i.graph.head j = y) ∨ (i.graph.tail j = y ∧ i.graph.head j = x))
  let I := fun k v ↦ Loaded i c B v s ∧ v 24 = x.val ∧ Stamped i x v (hit k)
  have zero : I 0 m := by
    refine ⟨h,row,fun y ↦ ?_⟩
    have := blank y
    simp [hit,show m (buffer i+y.val) ≠ x.val+1 by omega,show m (buffer i+y.val) ≤ x.val+1 by omega]
  have room := h.layout.fields.data.room
  unfold limit at room
  have low := h.layout.space
  have index {k v} (g : I k v) (z : ℕ) : I k (update v 23 z) := by
    refine ⟨g.1.put (.inl rfl) _,(Function.update_of_ne (by decide) _ _).trans g.2.1,?_⟩
    intro y
    rw [Function.update_of_ne (show buffer i+y.val ≠ 23 by omega)]
    exact g.2.2 y
  have step (e : Fin i.m) v (g : I e.val v) (pos : v 23 = e.val) :
      ∃ w, ruralDivisions_aux_effect stamps B v stamps.length w ∧ w 23 = e.val ∧ I (e.val+1) w := by
    obtain ⟨u,L,hu,rx,pe,left⟩ := g.1.stamp false g.2.1 pos g.2.2
    obtain ⟨w,R,hw,sx,qe,right⟩ := hu.stamp true rx pe left
    refine ⟨_,L.seq R,qe,hw,sx,fun y ↦ ⟨(right y).1,(right y).2.trans ?_⟩⟩
    change (hit e.val y ∨ i.graph.tail e = x ∧ i.graph.head e = y) ∨
      i.graph.head e = x ∧ i.graph.tail e = y ↔ hit (e.val+1) y
    constructor
    · rintro ((⟨j,hj,eq⟩|eq)|⟨a,b⟩)
      · exact ⟨j,by omega,eq⟩
      · exact ⟨e,by omega,.inl eq⟩
      exact ⟨e,by omega,.inr ⟨b,a⟩⟩
    rintro ⟨j,hj,edge⟩
    by_cases eq : j = e
    · subst j
      exact edge.elim (fun l ↦ .inl (.inr l)) (fun r ↦ .inr ⟨r.2,r.1⟩)
    exact .inl (.inl ⟨j,by have := Fin.val_ne_of_ne eq; omega,edge⟩)
  obtain ⟨n,R,hn,rx,res⟩ := ruralDivisions_aux_effect.forEach (B := B) (r := 6)
    I (by omega) (by decide) (by omega) zero
    (fun g ↦ ⟨g.1.state.unit,g.1.layout.fields.data.edges⟩) index step
  refine ⟨_,R,hn,rx,fun y ↦ ⟨(res y).1,(res y).2.trans ?_⟩⟩
  exact ⟨fun ⟨e,_,hit⟩ ↦ ⟨e,trivial,hit⟩,fun ⟨e,_,hit⟩ ↦ ⟨e,e.isLt,hit⟩⟩

end
end radix

namespace radix

open GraphMinor.Compute

private def At (s : State) (a j v : ℕ) := (s.arrs a)[j]? = some v

private theorem At.keep {s : State} {a b k j x y : ℕ}
    (h : At s a j x) (ne : a ≠ b ∨ j ≠ k) : At (s.writeArr b k y) a j x := by
  unfold At at *
  by_cases eq : a = b
  · subst b
    rw [State.writeArr_arrs_self,List.getElem?_set]
    split <;> first | exact h | exfalso; omega
  rwa [State.writeArr_arrs_ne _ _ _ eq]

private theorem At.written {s : State} {a j v : ℕ} (hj : j < (s.arrs a).length) :
    At (s.writeArr a j v) a j v := by simp [At,List.getElem?_set,hj]

private theorem At.get {s : State} {a j v : ℕ} (h : At s a j v)
    (hj : j < (s.arrs a).length) : (s.arrs a)[j]'hj = v :=
  Option.some.inj ((List.getElem?_eq_getElem hj).symm.trans h)

private structure Shape (i : ruralDivisions_aux_instance) (s : State) : Prop where
  regs : s.regs = (initial i).regs
  left : (s.arrs 30).length = i.u
  right : (s.arrs 31).length = i.u
  total : (s.arrs 32).length = i.u*i.u

private structure Neighbours (i : ruralDivisions_aux_instance) (x : Fin i.u)
    (k : ℕ) (s : State) (l : List ℕ) : Prop where
  size : l.length ≤ k
  small : ∀ j ∈ l, j < k
  exactList : ∀ y : Fin i.u, y.val ∈ l ↔ y.val < k ∧ i.underlying.Adj x y
  unique : l.Nodup
  words : ∀ j (hj : j < l.length), At s 32 (x.val*i.u+j) (l[j]'hj)

private structure Rows (i : ruralDivisions_aux_instance) (k : ℕ) (s : State) : Prop
    extends Shape i s where
  data : ∀ x : Fin i.u, x.val < k → ∃ l, Neighbours i x i.u s l ∧
    At s 30 x.val (x.val*i.u) ∧ At s 31 x.val (x.val*i.u+l.length)

section

variable {i : ruralDivisions_aux_instance} {s : State} {k a j v : ℕ} {x y : Fin i.u}
  {l : List ℕ}

private theorem Rows.first (i : ruralDivisions_aux_instance) : Rows i 0 (initial i) :=
  ⟨⟨rfl,by simp [initial],by simp [initial],by simp [initial]⟩,by simp⟩

private theorem Rows.keep (h : Rows i k s)
    (safe : (a = 30 ∨ a = 31) ∧ k ≤ j ∨ a = 32 ∧ k*i.u ≤ j) :
    Rows i k (s.writeArr a j v) := by
  refine ⟨⟨h.regs,by rw [State.writeArr_arrs_length,h.left],
    by rw [State.writeArr_arrs_length,h.right],by rw [State.writeArr_arrs_length,h.total]⟩,?_⟩
  intro z hz
  obtain ⟨r,g,L,R⟩ := h.data z hz
  refine ⟨r,⟨g.size,g.small,g.exactList,g.unique,?_⟩,L.keep (by omega),R.keep (by omega)⟩
  intro b hb
  have le := Nat.mul_le_mul_right i.u (show z.val+1 ≤ k from hz)
  rw [Nat.add_mul,one_mul] at le
  have := g.size
  exact (g.words b hb).keep (by omega)

private theorem Rows.ready (h : Rows i i.u s) : ∃ lists,
    IsAdjList i.underlying 30 31 32 lists s := by
  choose l ok start stop using fun x ↦ h.data x x.isLt
  refine ⟨l,⟨h.left,h.right,?_⟩,fun x ↦ ⟨(ok x).small,(ok x).unique,(ok x).size,
    fun y ↦ ((ok x).exactList y).trans (and_iff_right y.isLt)⟩⟩
  intro x
  have le := Nat.mul_le_mul_right i.u (show x.val+1 ≤ i.u from x.isLt)
  rw [Nat.add_mul,one_mul] at le
  have := (ok x).size
  refine ⟨x.val*i.u,x.val*i.u+(l x).length,by rw [h.left]; exact x.isLt,
    by rw [h.right]; exact x.isLt,by rw [h.total]; omega,by omega,
    (start x).get _,(stop x).get _,by omega,fun j hj ↦ ((ok x).words j hj).get _⟩

private theorem Neighbours.empty (s : State) (x : Fin i.u) : Neighbours i x 0 s [] :=
  ⟨by simp,by simp,by simp,by simp,by simp⟩

private theorem Neighbours.skip (h : Neighbours i x y.val s l) (no : ¬ i.underlying.Adj x y) :
    Neighbours i x (y.val+1) s l := by
  refine ⟨h.size.trans (Nat.le_succ _),fun _ e ↦ (h.small _ e).trans (Nat.lt_succ_self _),
    fun z ↦ (h.exactList z).trans ?_,h.unique,h.words⟩
  by_cases eq : z = y
  · subst z; simp [no]
  have := Fin.val_ne_of_ne eq
  exact and_congr_left' (by omega)

private theorem Neighbours.add (h : Neighbours i x y.val s l) (yes : i.underlying.Adj x y)
    (size : (s.arrs 32).length = i.u*i.u) :
    Neighbours i x (y.val+1) (s.writeArr 32 (x.val*i.u+l.length) y.val) (l ++ [y.val]) := by
  have short := h.size
  refine ⟨by simp; omega,?_,?_,?_,?_⟩
  · intro z mem
    rw [List.mem_append,List.mem_singleton] at mem
    exact mem.elim (fun e ↦ (h.small _ e).trans (Nat.lt_succ_self _)) (fun eq ↦ by omega)
  · intro z
    rw [List.mem_append,List.mem_singleton,h.exactList]
    by_cases eq : z = y
    · subst z; simp [yes]
    have := Fin.val_ne_of_ne eq
    simp [this,show z.val < y.val+1 ↔ z.val < y.val by omega]
  · rw [List.nodup_append']
    exact ⟨h.unique,by simp,fun ⦃z⦄ hz mem ↦ by
      have := h.small z hz
      simp at mem
      omega⟩
  intro j hj
  by_cases lt : j < l.length
  · rw [List.getElem_append_left lt]
    exact (h.words j lt).keep (.inr (by omega))
  have eq : j = l.length := by simp at hj; omega
  subst j
  rw [List.getElem_append_right le_rfl]
  have le := Nat.mul_le_mul_right i.u (show x.val+1 ≤ i.u from x.isLt)
  rw [Nat.add_mul,one_mul] at le
  simpa using (At.written (s := s) (a := 32) (v := y.val)
    (show x.val*i.u+l.length < (s.arrs 32).length by omega))

end
end radix

namespace radix

open GraphMinor.Compute
open Function (update)
open ruralDivisions_aux_expr (lit peek)
open ruralDivisions_aux_fragment (seq)

private def Push (c : ℕ) (a : Initial) (p : ruralDivisions_aux_fragment) (e : ℕ) :=
  ∀ {i m B s r j}, Loaded i c B m s → Cursor i m → origin i ^ e ≤ B →
    a.name i m = cell r j →
    ∃ n, ruralDivisions_aux_effect p B m p.length n ∧ (∀ k, k ≤ origin i → n k = m k) ∧
      Loaded i c B n (s.writeArr r j (a.val i m))

private theorem push (c : ℕ) (pos : 0 < c) (a : Initial) : ∃ p e, Push c a p e := by
  obtain ⟨p,e,run⟩ := a.code c pos
  refine ⟨p,e,?_⟩
  intro i m B s r j h idx room key
  obtain ⟨n,R,g,w⟩ := run i m B h.layout idx h.state.lookup room
  rw [key] at g w
  exact ⟨n,R,fun _ l ↦ g.low _ (by rwa [h.layout.base]),
    h.layout.frame (g.keep h.state.toWorkspace) g.frame,h.state.write g w⟩

private def adjacentBit :=
  equalBit (peek (stampBase +ᵣ peek (lit 23))) (peek (lit 24) +ᵣ lit 1) -ᵣ
    equalBit (peek (lit 24)) (peek (lit 23))

private def addNeighbour (p : ruralDivisions_aux_fragment) :=
  chooseBy adjacentBit (seq p (ruralDivisions_aux_incr 26)) .empty

private def marked (i : ruralDivisions_aux_instance) (x : Fin i.u) (m : ℕ → ℕ) :=
  Stamped i x m (WallGraph.Adj i.graph.tail i.graph.head Set.univ x)

private def Building (i : ruralDivisions_aux_instance) (c B : ℕ) (x : Fin i.u)
    (k : ℕ) (m : ℕ → ℕ) :=
  ∃ s l, Loaded i c B m s ∧ Rows i x.val s ∧ Neighbours i x k s l ∧
    m 24 = x.val ∧ m 26 = l.length ∧ marked i x m

section

variable {i : ruralDivisions_aux_instance} {m n : ℕ → ℕ} {c B k e : ℕ} {s : State}
  {x y : Fin i.u} {p : ruralDivisions_aux_fragment}

private theorem marked.keep (h : marked i x m)
    (eq : ∀ j, buffer i ≤ j → j < output i → n j = m j) : marked i x n := by
  intro z
  rw [eq _ (by omega) (by unfold output; omega)]
  exact h z

private theorem marked.test (h : marked i x m) (l : Layout i B m) (row : m 24 = x.val)
    (pos : m 23 = y.val) :
    ∃ v, ruralDivisions_aux_expr.read B m 8 adjacentBit v ∧ (0 < v ↔ i.underlying.Adj x y) := by
  have room := l.space
  obtain ⟨le,mem⟩ := h y
  have a : ruralDivisions_aux_expr.read B m 8
      (equalBit (peek (stampBase +ᵣ peek (lit 23))) (peek (lit 24) +ᵣ lit 1))
      (indicator (m (buffer i+y.val) = x.val+1)) :=
    equalBit.read (by decide) (by omega) (by omega) (by omega)
      (fun _ _ _ ↦ .peek (.plus (l.bufferRead (by omega))
        (.peek (.lit (by omega) (by omega)) (by decide) pos) (by omega)) (.inr (by omega)) rfl)
      (fun _ _ _ ↦ .plus (.peek (.lit (by omega) (by omega)) (by decide) row)
        (.lit (by omega) (by omega)) (by omega))
  have b : ruralDivisions_aux_expr.read B m 9 (equalBit (peek (lit 24)) (peek (lit 23)))
      (indicator (x.val = y.val)) :=
    equalBit.read (by decide) (by omega) (by omega) (by omega)
      (fun _ _ _ ↦ .peek (.lit (by omega) (by omega)) (by decide) row)
      (fun _ _ _ ↦ .peek (.lit (by omega) (by omega)) (by decide) pos)
  refine ⟨_,a.minus b ((Nat.sub_le ..).trans ((indicator.le _).trans (by omega))),?_⟩
  change _ ↔ x ≠ y ∧ WallGraph.Adj i.graph.tail i.graph.head Set.univ x y
  rw [← mem,ne_eq,Fin.ext_iff]
  unfold indicator
  split <;> split <;> omega

private theorem Building.index (h : Building i c B x k m) (z : ℕ) :
    Building i c B x k (update m 23 z) := by
  obtain ⟨s,l,g,r,ok,rx,count,mark⟩ := h
  have := g.layout.space
  exact ⟨s,l,g.put (.inl rfl) _,r,ok,(Function.update_of_ne (by decide) _ _).trans rx,
    (Function.update_of_ne (by decide) _ _).trans count,
    mark.keep (fun j hj _ ↦ Function.update_of_ne (by omega) _ _)⟩

private theorem Building.enter (h : Building i c B x y.val m)
    (write : Push c .neighbor p e) (room : origin i^e ≤ B) (j : m 23 = y.val) :
    ∃ n, ruralDivisions_aux_effect (addNeighbour p) B m (addNeighbour p).length n ∧
      n 23 = y.val ∧ Building i c B x (y.val+1) n := by
  obtain ⟨s,l,g,r,ok,rx,count,mark⟩ := h
  have space := g.layout.space
  have low := origin_low i
  have short := ok.size
  obtain ⟨v,t,val⟩ := mark.test g.layout rx j
  by_cases hit : i.underlying.Adj x y
  · have idx : Cursor i m := ⟨by omega,by omega,by omega⟩
    obtain ⟨n,R,same,done⟩ := write (r := 32) (j := x.val*i.u+l.length) g idx room
      (by simp [Initial.name,rx,count])
    simp only [Initial.val,j] at done
    have n26 := (same 26 (by omega)).trans count
    have inc := ruralDivisions_aux_effect.incr (B := B) done.state.unit (by decide) (by omega)
      n26 (by omega)
    refine ⟨_,.left g.state.unit (.lit (by decide) (Nat.zero_le _)) t (val.mpr hit) (R.seq inc),
      (Function.update_of_ne (by decide) _ _).trans ((same 23 (by omega)).trans j),
      _,l ++ [y.val],done.put (.inr (.inr (.inl rfl))) _,r.keep (.inr ⟨rfl,by omega⟩),
      ok.add hit r.total,(Function.update_of_ne (by decide) _ _).trans
        ((same 24 (by omega)).trans rx),by simp,mark.keep ?_⟩
    intro a ha lt
    exact (Function.update_of_ne (by omega) _ _).trans (same a (by unfold origin; omega))
  exact ⟨_,.right g.state.unit (.lit (by decide) (Nat.zero_le _)) t
    (le_of_not_gt (mt val.mp hit)) .empty g.state.unit,j,s,l,g,r,ok.skip hit,rx,count,mark⟩

end
end radix

namespace radix

open GraphMinor.Compute
open Function (update)
open ruralDivisions_aux_expr (lit peek)
open ruralDivisions_aux_fragment (seq)

private def resetCol := ruralDivisions_aux_assign (lit 23) (lit 0)

private def resetOff := ruralDivisions_aux_assign (lit 26) (lit 0)

private def closeRow (l r : ruralDivisions_aux_fragment) :=
  seq (seq (seq resetCol l) r) (ruralDivisions_aux_incr 24)

private def outer (i : ruralDivisions_aux_instance) (c B k : ℕ) (m : ℕ → ℕ) :=
  ∃ s, Loaded i c B m s ∧ Rows i k s ∧ m 24 = k ∧ ∀ y : Fin i.u, m (buffer i+y.val) ≤ k

section

variable {i : ruralDivisions_aux_instance} {m : ℕ → ℕ} {c B e f : ℕ} {s : State}
  {x : Fin i.u} {l r p : ruralDivisions_aux_fragment}

private theorem Rows.finish {a : List ℕ} (h : Rows i x.val s) (ok : Neighbours i x i.u s a) :
    Rows i (x.val+1) ((s.writeArr 30 x.val (x.val*i.u)).writeArr 31 x.val
      (x.val*i.u+a.length)) := by
  let z := s.writeArr 30 x.val (x.val*i.u)
  have h₁ : Rows i x.val z := h.keep (.inl ⟨.inl rfl,le_rfl⟩)
  have h₂ : Rows i x.val (z.writeArr 31 x.val (x.val*i.u+a.length)) :=
    h₁.keep (.inl ⟨.inr rfl,le_rfl⟩)
  refine ⟨h₂.toShape,?_⟩
  intro y hy
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hy) with lt|eq
  · exact h₂.data y lt
  obtain rfl := Fin.ext eq
  refine ⟨a,⟨ok.size,ok.small,ok.exactList,ok.unique,?_⟩,
    (At.written (s := s) (a := 30) (j := y.val) (by rw [h.left]; exact y.isLt)).keep
      (.inl (by decide)),At.written (by rw [h₁.right]; exact y.isLt)⟩
  intro j hj
  exact ((ok.words _ hj).keep (.inl (by decide))).keep (.inl (by decide))

private theorem Building.seal (h : Building i c B x i.u m) (L : Push c .start l e)
    (R : Push c .stop r f) (a : origin i ^ e ≤ B) (b : origin i ^ f ≤ B) :
    ∃ n, ruralDivisions_aux_effect (closeRow l r) B m (closeRow l r).length n ∧
      outer i c B (x.val+1) n := by
  obtain ⟨s,list,g,prev,ok,row,count,mark⟩ := h
  have lo := origin_low i
  have space := g.layout.space
  let v := update m 23 0
  have init : ruralDivisions_aux_effect resetCol B m resetCol.length v :=
    .assign g.state.unit (.lit (by decide) (by omega)) (.lit (by decide) (Nat.zero_le _))
  have x₀ : v 24 = x.val := by simp [v,row]
  have count₀ : v 26 = list.length := by simp [v,count]
  have idx : Cursor i v := ⟨by omega,by simp [v],count₀.trans_le ok.size⟩
  obtain ⟨w,left,keep,valid⟩ := L (r := 30) (j := x.val) (g.put (.inl rfl) 0) idx a
    (by change cell 30 (v 24) = _; rw [x₀])
  change Loaded i c B w (s.writeArr 30 x.val (v 24*i.u)) at valid
  rw [x₀] at valid
  have x₁ := (keep 24 (by omega)).trans x₀
  have count₁ := (keep 26 (by omega)).trans count₀
  have idx₁ : Cursor i w := ⟨by omega,by rw [keep _ (by omega)]; exact idx.col,
    count₁.trans_le ok.size⟩
  obtain ⟨z,right,same,done⟩ := R (r := 31) (j := x.val) valid idx₁ b
    (by change cell 31 (w 24) = _; rw [x₁])
  simp only [Initial.val,x₁,count₁] at done
  have x₂ := (same 24 (by omega)).trans x₁
  have last := ruralDivisions_aux_effect.incr (B := B) done.state.unit
    (by decide) (by omega) x₂ (by omega)
  refine ⟨_,((init.seq left).seq right).seq last,_,done.put (.inr (.inl rfl)) _,
    prev.finish ok,Function.update_self ..,?_⟩
  intro y
  have high : buffer i + y.val ≤ origin i := by unfold origin output; omega
  rw [Function.update_of_ne (by omega : buffer i+y.val ≠ 24),same _ high,keep _ high]
  exact le_trans (by simp [v,show buffer i+y.val ≠ 23 by omega]) (mark y).1

private def rowCode (p l r : ruralDivisions_aux_fragment) :=
  seq (seq (seq stampAll resetOff) (ruralDivisions_aux_forEach 4 (addNeighbour p))) (closeRow l r)

private def rowPrice (p l r : ruralDivisions_aux_fragment) (u m : ℕ) :=
  stampCost m+resetOff.length+ruralDivisions_aux_forCost 4 u (addNeighbour p).length+(closeRow l r).length

private theorem outer.next {d : ℕ} (h : outer i c B x.val m)
    (write : Push c .neighbor p d) (left : Push c .start l e) (right : Push c .stop r f)
    (room : origin i^(d+e+f) ≤ B) :
    ∃ n, ruralDivisions_aux_effect (rowCode p l r) B m (rowPrice p l r i.u i.m) n ∧
      outer i c B (x.val+1) n := by
  obtain ⟨s,g,rows,row,low⟩ := h
  have large := origin_low i
  have size := g.layout.space
  have cap (a) (le : a ≤ d+e+f) :=
    (Nat.pow_le_pow_right (by omega : 0 < origin i) le).trans room
  obtain ⟨v,A,ready,pos,hits⟩ := g.stampAll row low
  have start : Building i c B x 0 (update v 26 0) :=
    ⟨s,[],ready.put (.inr (.inr (.inl rfl))) _,rows,Neighbours.empty _ _,
      (Function.update_of_ne (by decide) _ _).trans pos,by simp,
      marked.keep hits (fun j hj _ ↦ Function.update_of_ne (by omega) _ _)⟩
  have reset : ruralDivisions_aux_effect resetOff B v resetOff.length (update v 26 0) :=
    .assign ready.state.unit (.lit (by decide) (by omega)) (.lit (by decide) (by omega))
  have facts {k w} (st : Building i c B x k w) : w 2 = 1 ∧ w 4 = i.u := by
    obtain ⟨_,_,a,_⟩ := st
    exact ⟨a.state.unit,a.layout.fields.data.vertices⟩
  obtain ⟨w,L,done⟩ := ruralDivisions_aux_effect.forEach (r := 4) (B := B)
    (Building i c B x) (by omega) (by decide) (by omega) start facts
    (fun g ↦ g.index) (fun y _ z j ↦ Building.enter (y := y) z write (cap d (by omega)) j)
  obtain ⟨n,R,complete⟩ := done.seal left right (cap e (by omega)) (cap f (by omega))
  exact ⟨_,((A.seq reset).seq L).seq R,complete⟩

end
end radix

namespace radix

open GraphMinor.Compute
open ruralDivisions_aux_expr (lit peek)
open ruralDivisions_aux_fragment (seq)

private def rowsCost (p l r : ruralDivisions_aux_fragment) (u m : ℕ) :=
  ruralDivisions_aux_selectTime (peek (lit 24)) (peek (lit 4))
    (u * (rowPrice p l r u m + 1))

private theorem rowsCost_bound (p l r : ruralDivisions_aux_fragment) (u m : ℕ) :
    rowsCost p l r u m ≤ rowsCost p l r 1 1 * (u+1)*(m+u+1) := by
  have n := Nat.succ_pos (m+u)
  have step : rowPrice p l r u m + 1 ≤ (rowPrice p l r 1 1 + 1)*(m+u+1) := by
    unfold rowPrice stampCost
    simp only [Nat.add_mul]
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
      (Nat.add_le_add (ruralDivisions_aux_forBound (by omega) n) (Nat.le_mul_of_pos_right _ n))
      (ruralDivisions_aux_forBound (by omega) n)) (Nat.le_mul_of_pos_right _ n))
      (Nat.le_mul_of_pos_right _ n)
  have both (t) : t ≤ t*(u+1)*(m+u+1) :=
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans (Nat.le_mul_of_pos_right _ n)
  have inner : u*(rowPrice p l r u m + 1) ≤
      1*(rowPrice p l r 1 1 + 1)*(u+1)*(m+u+1) :=
    (Nat.mul_le_mul (Nat.le_succ _) step).trans
      (by rw [one_mul,Nat.mul_comm (u+1),Nat.mul_right_comm])
  unfold rowsCost ruralDivisions_aux_selectTime
  simp only [Nat.add_mul]
  exact Nat.add_le_add (both _) (Nat.add_le_add (both _) (Nat.add_le_add inner (both _)))

private theorem adjacencyLists (c : ℕ) (pos : 0 < c) :
    ∃ (p : ruralDivisions_aux_fragment) (e k : ℕ), ∀ (i : ruralDivisions_aux_instance) B m,
      i.labelState B (i.counts i.u) i.u m → origin i ^ e ≤ B →
      ∃ n s, ruralDivisions_aux_effect p B m (k*(i.u+1)*(i.m+i.u+1)) n ∧
        Loaded i c B n s ∧ Rows i i.u s := by
  obtain ⟨g,a,k,prepare⟩ := prepareGraph c pos
  obtain ⟨p,d,write⟩ := push c pos .neighbor
  obtain ⟨l,e,left⟩ := push c pos .start
  obtain ⟨r,f,right⟩ := push c pos .stop
  refine ⟨seq g (ruralDivisions_aux_whileLT 24 4 (rowCode p l r)),a+(d+e+f),k+rowsCost p l r 1 1,?_⟩
  intro i B m h room
  have low := origin_low i
  have cap (b) (le : b ≤ a+(d+e+f)) :=
    (Nat.pow_le_pow_right (by omega : 0 < origin i) le).trans room
  obtain ⟨z,L,loaded,idx,clear⟩ := prepare i B m h (cap _ (Nat.le_add_right ..))
  have free := loaded.reserve
  have init : outer i c B 0 z := ⟨_,loaded,Rows.first _,idx,fun y ↦
    (clear (buffer i+y.val) (by omega) (by unfold output; omega)).le⟩
  have test (j) (_ : j ≤ i.u) n (st : outer i c B j n) : n 24 < n 4 ↔ j < i.u := by
    obtain ⟨_,data,_,row,_⟩ := st
    rw [row,data.layout.fields.data.vertices]
  obtain ⟨n,R,s,ready,rows,_⟩ := ruralDivisions_aux_effect.whileLT (B := B)
    (x := 24) (y := 4) (I := outer i c B) (by decide) (by decide) (by omega) (by omega)
    loaded.state.unit i.u init test (fun j hj _ st ↦
      outer.next (x := ⟨j,hj⟩) st write left right (cap _ (Nat.le_add_left ..)))
  refine ⟨n,s,(L.seq R).mono ?_,ready,rows⟩
  rw [Nat.add_mul,Nat.add_mul]
  exact Nat.add_le_add le_rfl (rowsCost_bound ..)

end radix

namespace radix

open GraphMinor.Compute
open Function (update)
open ruralDivisions_aux_expr (lit peek)
open ruralDivisions_aux_fragment (seq)

/-- The extractor returns lists of vertex numbers. Read a single
entry into the first temporary cell, leaving both counters intact. -/
private structure PathEntry (a c : ℕ) where
  i : ruralDivisions_aux_instance
  B : ℕ
  m : ℕ → ℕ
  s : State
  data : Loaded i c B m s
  lt : m 23 < (s.arrs a).length

private def PathEntry.inputs (a c : ℕ) : Inputs (PathEntry a c) :=
  ⟨PathEntry.m,fun u ↦ u.data.layout.workspace⟩

private def PathEntry.val {a c : ℕ} (u : PathEntry a c) := (u.s.arrs a)[u.m 23]'u.lt

private def Lookup (a c : ℕ) (p : ruralDivisions_aux_fragment) (e : ℕ) :=
  ∀ {i B m s}, Loaded i c B m s → origin i^e ≤ B → ∀ lt : m 23 < (s.arrs a).length,
    ∃ n, ruralDivisions_aux_effect p B m p.length n ∧ Loaded i c B n s ∧
      (∀ j, j ≤ origin i → n j = m j) ∧
      ruralDivisions_aux_expr.read B n 8 (peek (tmp 0)) ((s.arrs a)[m 23]'lt)

private theorem lookupCode (a c : ℕ) : ∃ p e, Lookup a c p e := by
  let F := PathEntry.inputs a c
  have idx : F.Ready (fun u ↦ u.m 23) :=
    .load (a := 23) ⟨digits c,fun u ↦ u.lt.le.trans ((u.data.state.lengths a).1.le.trans
      (Nat.pow_le_pow_left u.data.state.small _))⟩ (by decide) (by decide) (fun _ ↦ rfl)
  have read : F.Ready PathEntry.val :=
    ((idx.entry a).index 0).read ⟨digits c,fun u ↦
      (u.data.state.entries a _ u.lt).1.le.trans (Nat.pow_le_pow_left u.data.state.small _)⟩
      (fun u ↦ (u.data.state.entries a _ u.lt).raw (Nat.succ_pos _))
  obtain ⟨p,k,run⟩ := read.emit 0
  refine ⟨p,k+2,?_⟩
  intro i B m s h room lt
  rw [← h.layout.base] at room
  have lo := h.state.start
  have cap := h.layout.workspace.capacity room (by omega : 2 ≤ k+2)
  have space : m 30+1 ≤ B := by nlinarith
  obtain ⟨n,R,safe,value⟩ := run ⟨i,B,m,s,h,lt⟩ B
    (h.layout.workspace.capacity room (by omega : k ≤ k+2)) m (fun _ _ ↦ rfl)
  change Clean m n 0 at safe
  change n (m 30+(2*0+1)) = (s.arrs a)[m 23]'lt at value
  have valid := h.state.clean safe
  have eq := safe.low (by omega : 30 ≤ m 30)
  exact ⟨n,R,⟨h.layout.frame valid.toWorkspace (fun _ l _ _ ↦ safe.low l),valid⟩,
    fun j hj ↦ safe.low (by rwa [h.layout.base]),
    valid.toWorkspace.peekTmp (by omega) (by decide) (by rw [eq]; exact value)⟩

private def sideStart (b : Bool) :=
  if b then stampBase +ᵣ peek (lit 4) else stampBase

private def sideSlot (i : ruralDivisions_aux_instance) (b : Bool) (y : Fin i.u) :=
  (if b then buffer i+i.u else buffer i) + y.val

private def sideAt (b : Bool) (arg : ruralDivisions_aux_expr) := sideStart b +ᵣ arg

private def eraseSide (b : Bool) :=
  ruralDivisions_aux_assign (sideAt b (peek (lit 23))) (lit 0)

private def markSide (b : Bool) :=
  ruralDivisions_aux_assign (sideAt b (peek (tmp 0))) (lit 1)

section

variable {i : ruralDivisions_aux_instance} {B a c : ℕ} {m n : ℕ → ℕ} {s : State}
  {x y : Fin i.u} {b : Bool}

private theorem sideRange (i : ruralDivisions_aux_instance) (b : Bool) (x : Fin i.u) :
    buffer i ≤ sideSlot i b x ∧ sideSlot i b x < output i := by
  unfold sideSlot output
  split <;> omega

private theorem sideApart (i : ruralDivisions_aux_instance) (b : Bool) (x y : Fin i.u) :
    sideSlot i (!b) y ≠ sideSlot i b x := by
  cases b <;> simp only [sideSlot,Bool.not_false,Bool.not_true,ite_true,Bool.false_eq_true,
    ite_false] <;> omega

private theorem Layout.locate (h : Layout i B m) (b : Bool) {j : ℕ} (le : j ≤ 17)
    {arg : ruralDivisions_aux_expr} (v : ruralDivisions_aux_expr.read B m (j+1) arg x.val) :
    ruralDivisions_aux_expr.read B m j (sideAt b arg) (sideSlot i b x) := by
  have room := h.space
  have r := (sideRange i b x).2
  unfold output at r
  refine .plus (a := _) ?_ v (show sideSlot i b x ≤ B by omega)
  cases b with
  | false => exact h.bufferRead (by omega)
  | true =>
    exact .plus (h.bufferRead (by omega)) (.peek (.lit (by omega) (by omega))
      (by decide) h.fields.data.vertices) (by omega)

private theorem Loaded.clearSide (h : Loaded i c B m s) (b : Bool) :
    ∃ n, ruralDivisions_aux_effect (ruralDivisions_aux_forEach 4 (eraseSide b)) B m
      (ruralDivisions_aux_forCost 4 i.u (eraseSide b).length) n ∧ Loaded i c B n s ∧
      (∀ y, n (sideSlot i b y) = 0) ∧
      (∀ y, n (sideSlot i (!b) y) = m (sideSlot i (!b) y)) := by
  let I (j : ℕ) (v : ℕ → ℕ) := Loaded i c B v s ∧
    (∀ y : Fin i.u, y.val < j → v (sideSlot i b y) = 0) ∧
    (∀ y, v (sideSlot i (!b) y) = m (sideSlot i (!b) y))
  have room := h.layout.space
  have index {j v} (t : I j v) (z) : I j (update v 23 z) := by
    refine ⟨t.1.put (.inl rfl) _,fun y lt ↦ ?_,fun y ↦ ?_⟩
    · exact (Function.update_of_ne (by have := sideRange i b y; omega) _ _).trans (t.2.1 y lt)
    exact (Function.update_of_ne (by have := sideRange i (!b) y; omega) _ _).trans (t.2.2 y)
  have step (x : Fin i.u) v (t : I x.val v) (idx : v 23 = x.val) :
      ∃ w, ruralDivisions_aux_effect (eraseSide b) B v (eraseSide b).length w ∧
        w 23 = x.val ∧ I (x.val+1) w := by
    have r := sideRange i b x
    have run : ruralDivisions_aux_effect (eraseSide b) B v (eraseSide b).length
        (update v (sideSlot i b x) 0) :=
      .assign t.1.state.unit (t.1.layout.locate (x := x) b (by decide)
        (.peek (.lit (by decide) (by omega)) (by decide) idx)) (.lit (by decide) (Nat.zero_le _))
    refine ⟨_,run,(Function.update_of_ne (by omega) _ _).trans idx,
      t.1.put (.inr (.inr (.inr r))) _,?_,fun y ↦
        (Function.update_of_ne (sideApart i b x y) _ _).trans (t.2.2 y)⟩
    intro y lt
    by_cases eq : y = x
    · subst y; exact Function.update_self ..
    have ne := Fin.val_ne_of_ne eq
    exact (Function.update_of_ne (by unfold sideSlot; omega) _ _).trans (t.2.1 y (by omega))
  obtain ⟨n,R,g,z,other⟩ := ruralDivisions_aux_effect.forEach (r := 4) I
    (by omega) (by decide) (by omega) ⟨h,by simp,fun _ ↦ rfl⟩
    (fun t ↦ ⟨t.1.state.unit,t.1.layout.fields.data.vertices⟩) index step
  exact ⟨n,R,g,fun y ↦ z y y.isLt,other⟩

end
end radix

namespace radix

open GraphMinor.Compute
open Function (update)
open ruralDivisions_aux_expr (lit peek)
open ruralDivisions_aux_fragment (seq)

private def seenAt (s : State) (a k z : ℕ) := ∃ j < k, At s a j z

private def Marking (i : ruralDivisions_aux_instance) (c B : ℕ) (s : State) (a : ℕ)
    (b : Bool) (m : ℕ → ℕ) (k : ℕ) (v : ℕ → ℕ) :=
  Loaded i c B v s ∧ v 24 = (s.arrs a).length ∧
    (∀ y, 0 < v (sideSlot i b y) ↔ seenAt s a k y.val) ∧
    (∀ y, v (sideSlot i (!b) y) = m (sideSlot i (!b) y))

section

variable {i : ruralDivisions_aux_instance} {B a c k e : ℕ} {m n v : ℕ → ℕ}
  {s : State} {x y : Fin i.u} {b : Bool} {p : ruralDivisions_aux_fragment}

private theorem seenAt.next (t : At s a k x.val) :
    seenAt s a (k+1) y.val ↔ y = x ∨ seenAt s a k y.val := by
  constructor
  · rintro ⟨j,hj,u⟩
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with lt|rfl
    · exact .inr ⟨_,lt,u⟩
    exact .inl (Fin.ext (Option.some.inj (u.symm.trans t)))
  rintro (rfl|⟨j,hj,u⟩)
  · exact ⟨k,Nat.lt_succ_self _,t⟩
  exact ⟨j,by omega,u⟩

private theorem Marking.index (h : Marking i c B s a b m k v) (z : ℕ) :
    Marking i c B s a b m k (update v 23 z) := by
  have room := h.1.layout.space
  refine ⟨h.1.put (.inl rfl) _,(Function.update_of_ne (by decide) _ _).trans h.2.1,
    fun y ↦ ?_,fun y ↦ ?_⟩
  · rw [Function.update_of_ne (by have := sideRange i b y; omega : sideSlot i b y ≠ 23)]
    exact h.2.2.1 y
  exact (Function.update_of_ne (by have := sideRange i (!b) y; omega) _ _).trans (h.2.2.2 y)

private theorem Marking.step (read : Lookup a c p e) (room : origin i^e ≤ B)
    (size : ∀ z ∈ s.arrs a, z < i.u) (j : Fin (s.arrs a).length)
    (h : Marking i c B s a b m j.val v) (idx : v 23 = j.val) :
    ∃ w, ruralDivisions_aux_effect (seq p (markSide b)) B v (p.length+(markSide b).length) w ∧
      w 23 = j.val ∧ Marking i c B s a b m (j.val+1) w := by
  have lt : v 23 < (s.arrs a).length := idx.symm ▸ j.isLt
  let x : Fin i.u := ⟨(s.arrs a)[v 23],size _ (List.getElem_mem lt)⟩
  have t : At s a j.val x.val := by
    unfold At
    rw [← idx]
    exact List.getElem?_eq_getElem lt
  obtain ⟨n,R,ready,same,value⟩ := read h.1 room lt
  have res := h.1.layout.space
  have low := origin_low i
  have r := sideRange i b x
  have small (d : Bool) (y : Fin i.u) : sideSlot i d y ≤ origin i :=
    (sideRange i d y).2.le.trans (by unfold origin; omega)
  have step : ruralDivisions_aux_effect (markSide b) B n (markSide b).length
      (update n (sideSlot i b x) 1) :=
    .assign ready.state.unit (ready.layout.locate (x := x) b (by decide) value)
      (.lit (by decide) (by omega))
  refine ⟨_,R.seq step,(Function.update_of_ne (by omega) _ _).trans
    ((same 23 (by omega)).trans idx),ready.put (.inr (.inr (.inr r))) _,
    (Function.update_of_ne (by omega) _ _).trans ((same 24 (by omega)).trans h.2.1),
    fun y ↦ ?_,fun y ↦ (Function.update_of_ne (sideApart i b x y) _ _).trans
      ((same _ (small _ _)).trans (h.2.2.2 y))⟩
  rw [seenAt.next t]
  by_cases eq : y = x
  · subst y; simp
  have ne := Fin.val_ne_of_ne eq
  rw [Function.update_of_ne (by unfold sideSlot; omega : sideSlot i b y ≠ sideSlot i b x),
    same _ (small _ _),h.2.2.1,or_iff_right eq]

private def sideExpr (b : Bool) := peek (sideAt b (peek (lit 23)))

private theorem Marking.finish (g : Layout i B v)
    (h : ∀ y, 0 < v (sideSlot i b y) ↔ seenAt s a (s.arrs a).length y.val) :
    i.sideRead B (output i) v (sideExpr b) (i.inList (s.arrs a)) := by
  intro n same x idx
  have r := sideRange i b x
  have room := g.space
  have t := g.fields.keep same
  have bufferVal : ruralDivisions_aux_expr.read B n 10 stampBase (buffer i) := by
    have eq : output i - 2*i.u = buffer i := by unfold output; omega
    exact eq ▸ (show ruralDivisions_aux_expr.read B n 10 stampBase (output i - 2*i.u) from
      .minus (.peek (.lit (by decide) (by omega)) (by decide) t.base)
        (.times (.lit (by decide) (by omega))
          (.peek (.lit (by decide) (by omega)) (by decide) t.data.vertices) (by omega))
        (by omega))
  have start : ruralDivisions_aux_expr.read B n 10 (sideStart b)
      (if b then buffer i+i.u else buffer i) := by
    cases b
    · exact bufferVal
    exact .plus bufferVal (.peek (.lit (by decide) (by omega)) (by decide) t.data.vertices) (by omega)
  have top := t.high
  refine ⟨v (sideSlot i b x),.peek (.plus start (.peek (.lit (by decide) (by omega))
    (by decide) idx) (show sideSlot i b x ≤ B by omega))
    (.inr (show 23 ≤ sideSlot i b x by omega))
    (same (sideSlot i b x) r.2 (by omega)),fun core ↦ ?_⟩
  rw [h x]
  change _ ↔ x.val ∈ s.arrs a ∧ x ∈ i.coreAt i.u
  rw [and_iff_left core,List.mem_iff_getElem]
  constructor
  · rintro ⟨j,hj,z⟩
    exact ⟨j,hj,z.get hj⟩
  rintro ⟨j,hj,z⟩
  exact ⟨j,hj,(List.getElem?_eq_getElem hj).trans (congrArg some z)⟩

end
end radix

namespace radix

open GraphMinor.Compute
open Function (update)
open ruralDivisions_aux_expr (lit peek)
open ruralDivisions_aux_fragment (seq)

private def capacityIndex (r : ℕ) := 2*key r 0+2+0

private def wordAt (r : ℕ) := peek (address (lit (key r 0)))

private theorem Loaded.wordAt {i : ruralDivisions_aux_instance} {B c r z : ℕ}
    {s : State} {m : ℕ → ℕ} (h : Loaded i c B m s)
    (room : origin i ^ capacityIndex r ≤ B) (value : Stored m (digits c) r z) :
    ruralDivisions_aux_expr.read B m 8 (radix.wordAt r) z := by
  rw [← h.layout.base] at room
  have addr := (capacityConst 0 r h.layout.workspace).trans room
  have low := h.state.start
  exact .peek (h.layout.workspace.addrRead addr (by decide) (.lit (by decide) (by omega)))
    (.inr (by omega)) (value.raw (Nat.succ_pos _))

private def copySide (b : Bool) (a : ℕ) (p : ruralDivisions_aux_fragment) :=
  seq (seq (ruralDivisions_aux_forEach 4 (eraseSide b)) (fetch (len a)))
    (ruralDivisions_aux_forEach 24 (seq p (markSide b)))

private def copyCost (b : Bool) (a : ℕ) (p : ruralDivisions_aux_fragment) :=
  ruralDivisions_aux_forCost 4 1 (eraseSide b).length + (fetch (len a)).length +
    ruralDivisions_aux_forCost 24 1 (p.length+(markSide b).length)

private def Copy (b : Bool) (a c : ℕ) (p : ruralDivisions_aux_fragment) (e k : ℕ) :=
  ∀ {i B m s}, Loaded i c B m s → origin i^e ≤ B → (s.arrs a).length ≤ i.u →
    (∀ z ∈ s.arrs a, z < i.u) →
    ∃ n, ruralDivisions_aux_effect p B m (k*(i.u+1)) n ∧ Loaded i c B n s ∧
      (∀ y, 0 < n (sideSlot i b y) ↔ seenAt s a (s.arrs a).length y.val) ∧
      (∀ y, n (sideSlot i (!b) y) = m (sideSlot i (!b) y))

private theorem copyCode (b : Bool) (a c : ℕ) : ∃ p e k, Copy b a c p e k := by
  obtain ⟨p,e,read⟩ := lookupCode a c
  refine ⟨copySide b a p,e+capacityIndex (len a),copyCost b a p,?_⟩
  intro i B m s h room bound size
  have lo := origin_low i
  have cap (j) (le : j ≤ e+capacityIndex (len a)) :=
    (Nat.pow_le_pow_right (by omega : 0 < origin i) le).trans room
  obtain ⟨n,L,ready,empty,keep⟩ := h.clearSide b
  have low := ready.layout.space
  let v := update n 24 (s.arrs a).length
  have R : ruralDivisions_aux_effect (fetch (len a)) B n (fetch (len a)).length v :=
    .assign ready.state.unit (.lit (by decide) (by omega))
      (ready.wordAt (cap _ (Nat.le_add_left ..)) (ready.state.lengths a))
  have start : Marking i c B s a b m 0 v := by
    refine ⟨ready.put (.inr (.inl rfl)) _,Function.update_self ..,fun y ↦ ?_,fun y ↦ ?_⟩
    · have ne : sideSlot i b y ≠ 24 := by have := sideRange i b y; omega
      simp [v,ne,empty,seenAt]
    have ne : sideSlot i (!b) y ≠ 24 := by have := sideRange i (!b) y; omega
    exact (Function.update_of_ne ne _ _).trans (keep y)
  obtain ⟨w,D,loaded,_,marks,other⟩ := ruralDivisions_aux_effect.forEach
    (r := 24) (k := (s.arrs a).length) (Marking i c B s a b m) (by omega) (by decide)
    (by omega) start (fun g ↦ ⟨g.1.state.unit,g.2.1⟩) (fun g ↦ g.index)
    (fun j _ g idx ↦ Marking.step read (cap _ (Nat.le_add_right ..)) size j g idx)
  refine ⟨w,((L.seq R).seq D).mono ?_,loaded,marks,other⟩
  rw [copyCost,Nat.add_mul,Nat.add_mul]
  have pos := Nat.succ_pos i.u
  exact Nat.add_le_add (Nat.add_le_add (ruralDivisions_aux_forBound (Nat.le_succ _) pos)
    (Nat.le_mul_of_pos_right _ pos)) (ruralDivisions_aux_forBound (bound.trans (Nat.le_succ _)) pos)

/-- Specification of the two support lists needed by the torso lifting
step of Graph Minors XIII (8.1). Only original vertices are marked. -/
private def Supports (i : ruralDivisions_aux_instance) (s : State) :=
  (s.arrs 33).length ≤ i.u ∧ (∀ z ∈ s.arrs 33, z < i.u) ∧
  (s.arrs 34).length ≤ i.u ∧ (∀ z ∈ s.arrs 34, z < i.u) ∧
  ruralDivisions_aux_reduced i.graph i.corners (i.coreAt i.u)
    (i.inList (s.arrs 33)) (i.inList (s.arrs 34))

private theorem Supports.ofPaths {i : ruralDivisions_aux_instance} {s : State}
    (p : i.underlying.Walk (i.corners 0) (i.corners 2))
    (q : i.underlying.Walk (i.corners 1) (i.corners 3))
    (hp : p.IsPath) (hq : q.IsPath) (dis : List.Disjoint p.support q.support)
    (l : s.arrs 33 = p.support.map Fin.val) (r : s.arrs 34 = q.support.map Fin.val) :
    Supports i s := by
  have small (u : List (Fin i.u)) (z) (hz : z ∈ u.map Fin.val) : z < i.u := by
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hz
    exact y.isLt
  unfold Supports
  rw [l,r,List.length_map,List.length_map]
  exact ⟨by simpa using hp.support_nodup.length_le_card,small _,
    by simpa using hq.support_nodup.length_le_card,small _,underlying.reduce p q dis⟩

private theorem supportCode (c : ℕ) :
    ∃ (p : ruralDivisions_aux_fragment) (e k : ℕ), ∀ {i B m s}, Loaded i c B m s →
      origin i^e ≤ B → Supports i s →
      ∃ n, ruralDivisions_aux_effect p B m (k*(i.u+1)) n ∧ i.maskResult 20 n := by
  obtain ⟨p,a,k,l⟩ := copyCode false 33 c
  obtain ⟨q,b,t,r⟩ := copyCode true 34 c
  refine ⟨seq (seq p q) (outputMasks (sideExpr false) (sideExpr true)),a+b,
    k+t+masksCost (sideExpr false) (sideExpr true),?_⟩
  intro i B m s h room out
  have lo := origin_low i
  have cap (j) (le : j ≤ a+b) := (Nat.pow_le_pow_right (by omega : 0 < origin i) le).trans room
  obtain ⟨u,L,g,first,_⟩ := l h (cap _ (Nat.le_add_right ..)) out.1 out.2.1
  obtain ⟨v,R,w,second,same⟩ := r g (cap _ (Nat.le_add_left ..)) out.2.2.1 out.2.2.2.1
  have one : ∀ y, 0 < v (sideSlot i false y) ↔ seenAt s 33 (s.arrs 33).length y.val := by
    intro y
    have eq : v (sideSlot i false y) = u (sideSlot i false y) := same y
    rw [eq,first y]
  obtain ⟨n,D,ok⟩ := w.layout.fields.finish (d := 20) (origin_high i)
    (Marking.finish (b := false) w.layout one) (Marking.finish (b := true) w.layout second)
    (fun j hj off ↦ w.layout.free j (by omega) (by unfold origin; omega)) out.2.2.2.2
  refine ⟨n,((L.seq R).seq D).mono ?_,ok⟩
  rw [Nat.add_mul,Nat.add_mul]

end radix

namespace radix

open GraphMinor.Compute
open Function (update)
open ruralDivisions_aux_expr (lit peek)
open ruralDivisions_aux_fragment (seq)

private def Answer (i : ruralDivisions_aux_instance) (s : State) :=
  (s.regs 35 = 1 ∧ Supports i s) ∨
    (s.regs 35 = 0 ∧ ¬ ruralDivisions_aux_cross i.graph i.corners)

private def failed := ruralDivisions_aux_assign (lit 38) (lit 0)

private theorem unpack (c : ℕ) :
    ∃ (p : ruralDivisions_aux_fragment) (e k : ℕ), ∀ {i B m s}, Loaded i c B m s →
      origin i^e ≤ B → Answer i s → i.solves 20 B m p k := by
  obtain ⟨p,d,k,emit⟩ := supportCode c
  refine ⟨chooseBy (wordAt (reg 35)) p failed,d+capacityIndex (reg 35),
    choiceTime (wordAt (reg 35)) k failed.length,?_⟩
  intro i B m s h room out
  have lo := origin_low i
  have cap (j) (le : j ≤ d+capacityIndex (reg 35)) :=
    (Nat.pow_le_pow_right (by omega : 0 < origin i) le).trans room
  have bit := h.wordAt (cap _ (Nat.le_add_left ..)) (h.state.regs 35)
  apply solves.branch h.state.unit bit (Iff.rfl : 0 < s.regs 35 ↔ 0 < s.regs 35)
  · intro active
    have yes : Supports i s := by
      rcases out with a|a
      · exact a.2
      have := a.1
      omega
    obtain ⟨n,R,success⟩ := emit h (cap _ (Nat.le_add_right ..)) yes
    exact ⟨n,R.mono (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)),success⟩
  intro inactive
  have no : ¬ ruralDivisions_aux_cross i.graph i.corners := by
    rcases out with a|a
    · have := a.1
      omega
    exact a.2
  have low := h.reserve.1
  have run : ruralDivisions_aux_effect failed B m failed.length (update m 38 0) :=
    .assign h.state.unit (.lit (by decide) (by omega)) (.lit (by decide) (Nat.zero_le _))
  exact ⟨_,run.mono ((Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))),
    (Function.update_of_ne (by decide) _ _).trans h.state.unit,.inl ⟨Function.update_self ..,no⟩⟩

/-- Use the crossing extractor for Graph Minors XIII (8.1), with
terminals in the order of the two requested pairs. The edge count
for its time estimate is that of the underlying simple graph. -/
private theorem extract (source : Shiloach80Statement) :
    ∃ (cmd : Cmd) (C c : ℕ), 0 < c ∧ ∀ {i s}, Rows i i.u s →
      ∃ u t, GraphMinor.Compute.Exec (width i c) cmd s u t ∧
        t ≤ C*(i.u+1)*(i.m+i.u+1) ∧ Answer i u := by
  obtain ⟨cmd,C,c,_,pos,run⟩ := source
  refine ⟨cmd,C,c,pos,?_⟩
  intro i s rows
  obtain ⟨l,table⟩ := rows.ready
  have ne {x y : Fin 4} (h : x ≠ y) : i.corners x ≠ i.corners y := i.distinct.ne h
  obtain ⟨u,t,exec,time,_,_,result⟩ := run i.u i.underlying l
    (i.corners 0) (i.corners 2) (i.corners 1) (i.corners 3)
    (ne (by decide)) (ne (by decide)) (ne (by decide))
    (ne (by decide)) (ne (by decide)) (ne (by decide))
    (width i c) le_rfl s table (by rw [rows.total]; exact (width_low i pos).1)
    (by rw [rows.regs]; rfl) (by rw [rows.regs]; rfl) (by rw [rows.regs]; rfl)
    (by rw [rows.regs]; rfl) (by rw [rows.regs]; rfl)
  refine ⟨u,t,exec,time.trans (Nat.mul_le_mul_left _ (by have := underlying.count i; omega)),?_⟩
  rcases result with ⟨flag,p,q,hp,hq,dis,left,right⟩|⟨flag,no⟩
  · exact .inl ⟨flag,Supports.ofPaths p q hp hq dis left right⟩
  exact .inr ⟨flag,underlying.negative no⟩

/-- The word count, the compiler slowdown and the exponents in the
address bounds are fixed before the input graph is supplied. The
two support masks retain the original labels for the lift. -/
private theorem bridge (source : Shiloach80Statement) :
    ∃ d, ruralDivisions_aux_fromLabels (fun i ↦ i.maskResult d) := by
  obtain ⟨cmd,C,c,pos,search⟩ := extract source
  obtain ⟨p,a,k,prep⟩ := adjacencyLists c pos
  obtain ⟨q,l,b,run⟩ := compile (show 0 < digits c from Nat.succ_pos _) cmd
  obtain ⟨r,e,g,post⟩ := unpack c
  refine ⟨20,seq (seq p q) r,k+l*C+g,20*(a+b+e),?_⟩
  intro i B room m bound state
  have lo := origin_low i
  have space : origin i^(a+b+e) ≤ B := by
    rw [pow_mul] at room
    exact (Nat.pow_le_pow_left (origin_high i) _).trans room
  have cap (j) (le : j ≤ a+b+e) :=
    (Nat.pow_le_pow_right (by omega : 0 < origin i) le).trans space
  obtain ⟨v,s,L,h,rows⟩ := prep i B m state (cap a (by omega))
  obtain ⟨u,t,exec,time,decision⟩ := search rows
  have work : v 30 ^ b ≤ B := by rw [h.layout.base]; exact cap b (by omega)
  obtain ⟨w,R,same,valid⟩ := run exec h.state work
  have data : Loaded i c B w u := ⟨h.layout.frame valid.toWorkspace same,valid⟩
  obtain ⟨z,D,answer⟩ := post data (cap e (by omega)) decision
  have charge : l*t ≤ l*C*(i.u+1)*(i.m+i.u+1) := by
    simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left l time
  obtain ⟨n,actual,_,agree⟩ := ((L.seq (R.mono charge)).seq D) m bound (fun _ _ ↦ rfl)
  refine ⟨n,actual.mono ?_,answer.agree agree⟩
  simp only [Nat.add_mul,le_refl]

end radix
end ruralDivisions_aux_instance

/-- Graph Minors XIII, (8.1), in the case of four specified terminals.
Both programs receive only bits and indices. The operation bound in Appendix A is
polynomial, while the random-access time is O(n_V n_E). Search is run only after
a positive test. -/
theorem ruralDivisions_aux_twoPaths :
    ∃ (test search : Program) (check find : List GraphRAM.Instruction) (a d e : ℕ),
      ∀ {u m : ℕ} (Γ : Graph (Fin u) (Fin m))
      (c : Fin 4 → Fin u), Injective c →
      graphRun test check a d e u m (ruralDivisions_aux_input Γ c)
        (fun out ↦ ∃ flag : Bool, out = .bit flag ∧ (flag = true ↔ ruralDivisions_aux_cross Γ c)) ∧
      (ruralDivisions_aux_cross Γ c → graphRun search find a d e u m (ruralDivisions_aux_input Γ c)
        (fun out ↦ ∃ P Q : Path Γ, P.between (c 0) (c 2) ∧ Q.between (c 1) (c 3) ∧
          Disjoint (Set.range P.v) (Set.range Q.v) ∧
          out = .pair (ruralDivisions_aux_pathCode P) (ruralDivisions_aux_pathCode Q))) := by
  suffices reduced : ∀ find, ruralDivisions_aux_scannedPaths find by
    obtain ⟨test,check,a,d,e,run⟩ := ruralDivisions_aux_launchPaths (reduced false)
    obtain ⟨search,find,b,d',e',seek⟩ := ruralDivisions_aux_launchPaths (reduced true)
    refine ⟨test,search,check,find,max a b,max d d',max e e',?_⟩
    intro u m Γ c inj
    let i : ruralDivisions_aux_instance := ⟨u,m,Γ,c,inj⟩
    constructor
    · refine ruralDivisions_aux_graphWiden (run i) (le_max_left _ _) (le_max_left _ _)
        (le_max_left _ _) ?_
      intro out ok
      unfold ruralDivisions_aux_instance.crossAnswer at ok
      rw [if_neg (by simp)] at ok
      exact ⟨_,ok,decide_eq_true_iff⟩
    intro yes
    refine ruralDivisions_aux_graphWiden (seek i) (le_max_right _ _) (le_max_right _ _)
      (le_max_right _ _) ?_
    intro out ok
    unfold ruralDivisions_aux_instance.crossAnswer at ok
    rw [if_pos ⟨rfl,yes⟩] at ok
    exact ok
  suffices search : ruralDivisions_aux_scannedPaths true by
    rintro (_|_)
    · exact search.decision
    exact search
  apply ruralDivisions_aux_prepareLabels (Q := fun i ↦ i.pathResult true)
  apply ruralDivisions_aux_instance.completeRoutes
  apply ruralDivisions_aux_instance.restoreRoutes
  apply ruralDivisions_aux_instance.installMasks
  exact ruralDivisions_aux_instance.radix.bridge
    GraphMinor.Compute.Crossing.shiloach80Statement_of_crossingExtractor

end Disk
end GroupOptimization.DeltaModularIP
end
