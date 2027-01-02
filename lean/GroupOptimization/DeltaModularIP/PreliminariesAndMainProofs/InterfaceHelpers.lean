import Challenges.DeltaModularIP.Shared.Slices
import GroupOptimization.DeltaModularIP.Defs
import GroupOptimization.DeltaModularIP.Shared.BoundedLoops
import GroupOptimization.DeltaModularIP.Shared.LocalPrograms

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Matrix Module GroupSFM.Machine
open scoped Classical

variable {E K : Type} [Field K] [Fintype E] {n r s : ℕ}

open Shared

section

open Interface

variable {v : ℕ}

theorem interface_aux_pack {W V A B : Type} {G : SignedGraph W A} {H : SignedGraph V B}
    {K : ℕ} (bound : H.PackingAtMost K) (f : W ↪ V) (g : A ↪ B)
    (left : ∀ e, H.left (g e) = f (G.left e))
    (right : ∀ e, H.right (g e) = f (G.right e))
    (sign : ∀ e, H.σ (g e) = G.σ e) : G.PackingAtMost K := by
  rintro ⟨C,bad,disj⟩
  let lift (c : G.Cycle) : H.Cycle := {
    length := c.length
    positive := c.positive
    vertex := c.vertex.trans f
    edge := c.edge.trans g
    follows := by
      intro i
      simpa [SignedGraph.Joins,left,right] using c.follows i }
  refine bound ⟨lift ∘ C,fun i ↦ ?_,?_⟩
  · simpa [SignedGraph.Cycle.Unbalanced,lift,sign] using bad i
  · intro i j ne
    apply Set.disjoint_left.mpr
    rintro _ ⟨s,rfl⟩ ⟨t,he⟩
    have e : (C j).vertex t = (C i).vertex s := f.injective he
    exact Set.disjoint_left.mp (disj ne) (Set.mem_range_self s) ⟨_,e⟩

end

section

open Interface GroupSFM

structure interface_aux_env (Ω : Type) where
  N : Ω → ℕ
  B : Ω → ℕ
  src : Ω → Value
  enough : ∀ i, 3 ≤ B i
  words : Time N (fun i ↦ (src i).words)
  width : ∀ i, (src i).width ≤ B i
  shape : ∀ i, ∃ a b, src i = .pair a b

variable {Ω Δ : Type} {G : interface_aux_env Ω} {W : interface_aux_env Δ}

/-- Run the same program in both cost semantics. The last parameter measures
local work. The dimension in the environment bounds total storage. -/
def interface_aux_C (G : interface_aux_env Ω) (x : Ω → Value) (s : Ω → ℕ := fun _ ↦ 0) : Prop :=
  ∃ (p : Program) (a : Ω → Cost) (c : ℕ), Time G.N (fun i ↦ (a i).time) ∧
    ∀ i, p.Exec (G.src i) (a i) (x i) ∧ (a i).calls = 0 ∧ (a i).bits ≤ G.B i ∧
      ∃ t, Operations p (G.src i) t (x i) ∧ t ≤ c * (s i + 1)

variable {x y z : Ω → Value} {s t : Ω → ℕ}

theorem interface_aux_C.congr (h : interface_aux_C G x s) (e : ∀ i, x i = y i) : interface_aux_C G y s :=
  funext e ▸ h

theorem interface_aux_C.cost (h : interface_aux_C G x s) (e : ∀ i, s i ≤ t i) : interface_aux_C G x t := by
  obtain ⟨p,a,c,ht,hp⟩ := h
  refine ⟨p,a,c,ht,fun i ↦ ?_⟩
  obtain ⟨ex,z,b,k,run,hk⟩ := hp i
  exact ⟨ex,z,b,k,run,hk.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right (e i) _))⟩

theorem interface_aux_C.free (h : interface_aux_C G x) (s : Ω → ℕ) : interface_aux_C G x s :=
  h.cost fun _ ↦ Nat.zero_le _

theorem interface_aux_C.size (h : interface_aux_C G x s) :
    Time G.N (fun i ↦ (x i).words) ∧ ∀ i, (x i).width ≤ G.B i := by
  obtain ⟨_,_,_,ht,hp⟩ := h
  exact ⟨ht.mono fun i ↦ (ProgramBounds.execSize (hp i).1).2.2.1,
    fun i ↦ (ProgramBounds.execSize (hp i).1).2.2.2.trans (hp i).2.2.1⟩

theorem interface_aux_C.pair (h : interface_aux_C G x s) (k : interface_aux_C G y s) :
    interface_aux_C G (fun i ↦ .pair (x i) (y i)) s := by
  obtain ⟨hw,hb⟩ := h.size
  obtain ⟨kw,kb⟩ := k.size
  obtain ⟨p,a,c,ht,hp⟩ := h
  obtain ⟨q,b,d,kt,hq⟩ := k
  have out := (hw.add kw).add (.const 1)
  refine ⟨.pair p q,fun i ↦ .pair (a i) (b i) (x i) (y i), c+d+1,
    ((ht.add kt).add (.const 1)).add (((((Small.const 1).add hw).add kw).add out).pow 2),fun i ↦ ?_⟩
  obtain ⟨e,z,u,m,r,le⟩ := hp i
  obtain ⟨f,w,v,n,l,lk⟩ := hq i
  refine ⟨.pair e f,by simp [Cost.pair,Cost.join,z,w],
    max_le (max_le u v) (max_le (hb i) (kb i)),_,.pair r l,?_⟩
  rw [add_mul,add_mul,one_mul]
  omega

private theorem interface_aux_prim {p : Prim} (e : ∀ i, p.eval (G.src i) = some (x i))
    (w : Time G.N (fun i ↦ (x i).words)) (b : ∀ i, (x i).width ≤ G.B i) :
    interface_aux_C G x :=
  ⟨.code (.rational (.prim p)),fun i ↦ .step (G.src i) (x i),1,
    ((G.words.add w).add (.const 1)).pow 2,fun i ↦
      ⟨.code (.rational (.prim (e i))),rfl,max_le (G.width i) (b i),_,.prim (e i),le_rfl⟩⟩

private theorem interface_aux_C.step (h : interface_aux_C G x s) (p : Prim) (e : ∀ i, p.eval (x i) = some (y i))
    (w : ∀ i, (y i).words ≤ (x i).words)
    (b : ∀ i, (y i).width ≤ max 3 (x i).width) : interface_aux_C G y s := by
  obtain ⟨hw,hb⟩ := h.size
  obtain ⟨q,a,c,ht,hq⟩ := h
  refine ⟨.comp q (.code (.rational (.prim p))),fun i ↦ (a i).join (.step (x i) (y i)),c+1,
    (ht.add (((hw.add (hw.mono w)).add (.const 1)).pow 2)).add (.const 1),fun i ↦ ?_⟩
  obtain ⟨ex,z,bx,m,r,l⟩ := hq i
  refine ⟨.comp ex (.code (.rational (.prim (e i)))),by simp [Cost.join,z,Cost.step],
    max_le bx (max_le (hb i) ((b i).trans (max_le (G.enough i) (hb i)))),_,.comp r (.prim (e i)),?_⟩
  rw [add_mul,one_mul]; omega

theorem interface_aux_C.fst (h : interface_aux_C G (fun i ↦ .pair (x i) (y i)) s) : interface_aux_C G x s :=
  h.step .fst (fun _ ↦ rfl) (fun _ ↦ by simp [Value.words]; omega)
    (fun _ ↦ (le_max_left _ _).trans (le_max_right _ _))

theorem interface_aux_C.snd (h : interface_aux_C G (fun i ↦ .pair (x i) (y i)) s) : interface_aux_C G y s :=
  h.step .snd (fun _ ↦ rfl) (fun _ ↦ by simp [Value.words]; omega)
    (fun _ ↦ (le_max_right _ _).trans (le_max_right _ _))

structure interface_aux_lift (W : interface_aux_env Δ) (G : interface_aux_env Ω) (π : Δ → Ω) : Prop where
  dim : W.N = fun i ↦ G.N (π i)
  bound : W.B = fun i ↦ G.B (π i)
  src : interface_aux_C W (fun i ↦ G.src (π i))

theorem interface_aux_C.pull {π : Δ → Ω} (h : interface_aux_C G x s) (k : interface_aux_lift W G π) :
    interface_aux_C W (fun i ↦ x (π i)) (fun i ↦ s (π i)) := by
  obtain ⟨p,a,c,ht,hp⟩ := k.src
  obtain ⟨q,b,d,kt,hq⟩ := h
  have t := kt.pull π
  rw [← k.dim] at t
  refine ⟨.comp p q,fun i ↦ (a i).join (b (π i)), c+d,(ht.add t).add (.const 1),fun i ↦ ?_⟩
  obtain ⟨e,z,u,m,r,le⟩ := hp i
  obtain ⟨f,w,v,n,l,lk⟩ := hq (π i)
  rw [k.bound] at *
  refine ⟨.comp e f,by simp [Cost.join,z,w],max_le u v,_,.comp r l,?_⟩
  simp only [add_mul,Nat.zero_add,mul_one] at *
  exact Nat.add_le_add (le.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))) lk

variable {n m : Ω → ℕ} {v : ∀ i, Fin (n i) → Value} {f g : Ω → Bool}

theorem interface_aux_C.len (h : interface_aux_C G (fun i ↦ .vec (n i) (v i)) s) :
    interface_aux_C G (fun i ↦ .idx (n i)) s :=
  h.step .len (fun _ ↦ rfl) (fun i ↦ by simp [Value.words]) (fun _ ↦ Nat.zero_le _)

theorem interface_aux_C.get {j : ∀ i, Fin (n i)}
    (h : interface_aux_C G (fun i ↦ .vec (n i) (v i)) s) (k : interface_aux_C G (fun i ↦ .idx (j i).val) s) :
    interface_aux_C G (fun i ↦ v i (j i)) s := by
  refine (h.pair k).step .get (fun i ↦ by simp [Prim.eval]) ?_ ?_
  · intro i
    have := Finset.single_le_sum (f:=fun j ↦ (v i j).words) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ (j i))
    simp only [Value.words]; omega
  · intro i
    exact le_trans (Finset.le_sup (f:=fun j ↦ (v i j).width) (Finset.mem_univ (j i)))
      ((le_max_left _ _).trans (le_max_right _ _))

theorem interface_aux_C.add (h : interface_aux_C G (fun i ↦ .idx (n i)) s) (k : interface_aux_C G (fun i ↦ .idx (m i)) s) :
    interface_aux_C G (fun i ↦ .idx (n i + m i)) s :=
  (h.pair k).step .add (fun _ ↦ rfl) (fun _ ↦ by simp only [Value.words];omega)
    (fun _ ↦ Nat.zero_le _)

theorem interface_aux_C.sub (h : interface_aux_C G (fun i ↦ .idx (n i)) s) (k : interface_aux_C G (fun i ↦ .idx (m i)) s) :
    interface_aux_C G (fun i ↦ .idx (n i - m i)) s :=
  (h.pair k).step .sub (fun _ ↦ rfl) (fun _ ↦ by simp only [Value.words];omega)
    (fun _ ↦ Nat.zero_le _)

theorem interface_aux_C.lt (h : interface_aux_C G (fun i ↦ .idx (n i)) s) (k : interface_aux_C G (fun i ↦ .idx (m i)) s) :
    interface_aux_C G (fun i ↦ .bit (decide (n i < m i))) s :=
  (h.pair k).step .lt (fun _ ↦ rfl) (fun _ ↦ by simp [Value.words]) (fun _ ↦ Nat.zero_le _)

theorem interface_aux_C.leQ {a b : Ω → ℚ} (h : interface_aux_C G (fun i ↦ .rat (a i)) s)
    (k : interface_aux_C G (fun i ↦ .rat (b i)) s) : interface_aux_C G (fun i ↦ .bit (decide (a i ≤ b i))) s :=
  (h.pair k).step .leQ (fun _ ↦ rfl) (fun _ ↦ by simp [Value.words]) (fun _ ↦ Nat.zero_le _)

theorem interface_aux_C.and (h : interface_aux_C G (fun i ↦ .bit (f i)) s) (k : interface_aux_C G (fun i ↦ .bit (g i)) s) :
    interface_aux_C G (fun i ↦ .bit (f i && g i)) s :=
  (h.pair k).step .and (fun _ ↦ rfl) (fun _ ↦ by simp [Value.words]) (fun _ ↦ Nat.zero_le _)

theorem interface_aux_C.not (h : interface_aux_C G (fun i ↦ .bit (f i)) s) :
    interface_aux_C G (fun i ↦ .bit (!f i)) s :=
  h.step .not (fun _ ↦ rfl) (fun _ ↦ le_rfl) (fun _ ↦ Nat.zero_le _)

theorem interface_aux_C.choose (h : interface_aux_C G (fun i ↦ .bit (f i)) s)
    (k : interface_aux_C G x s) (l : interface_aux_C G y s) :
    interface_aux_C G (fun i ↦ if f i then x i else y i) s := by
  obtain ⟨p,a,c,t,hp⟩ := h
  obtain ⟨q,b,d,u,hq⟩ := k
  obtain ⟨r,e,g,w,hr⟩ := l
  refine ⟨.branch p q r,fun i ↦ (a i).join (if f i then b i else e i),c+(d+g),
    (t.add ((u.add w).mono (fun i ↦ by split <;> omega))).add (.const 1),fun i ↦ ?_⟩
  obtain ⟨ex,z,bx,m,rp,lp⟩ := hp i
  dsimp only at ex rp ⊢
  cases eq : f i
  · rw [eq] at ex rp
    obtain ⟨er,zr,br,o,rr,lr⟩ := hr i
    refine ⟨.branchF ex er,by simp [Cost.join,z,zr],max_le bx br,_,.branch rp rr,?_⟩
    rw [add_mul,add_mul]; omega
  · rw [eq] at ex rp
    obtain ⟨eq',zq,bq,o,rq,lq⟩ := hq i
    refine ⟨.branchT ex eq',by simp [Cost.join,z,zq],max_le bx bq,_,.branch rp rq,?_⟩
    rw [add_mul,add_mul]; omega

theorem interface_aux_arg (G : interface_aux_env Ω) : interface_aux_C G G.src := by
  choose a b eq using G.shape
  have left : interface_aux_C G a := interface_aux_prim (p:=.fst) (fun i ↦ by rw [eq];rfl)
    (G.words.mono fun i ↦ by rw [eq,Value.words];omega)
    (fun i ↦ (le_max_left _ _).trans (by simpa only [eq,Value.width] using G.width i))
  have right : interface_aux_C G b := interface_aux_prim (p:=.snd) (fun i ↦ by rw [eq];rfl)
    (G.words.mono fun i ↦ by rw [eq,Value.words];omega)
    (fun i ↦ (le_max_right _ _).trans (by simpa only [eq,Value.width] using G.width i))
  exact (left.pair right).congr fun i ↦ (eq i).symm

theorem interface_aux_extend (G : interface_aux_env Ω) (π : Δ → Ω) (u : Δ → Value)
    (w : Time (fun i ↦ G.N (π i)) (fun i ↦ (u i).words)) (b : ∀ i, (u i).width ≤ G.B (π i)) :
    ∃ W : interface_aux_env Δ, interface_aux_lift W G π ∧ interface_aux_C W u ∧ W.N = (fun i ↦ G.N (π i)) ∧
      W.B = (fun i ↦ G.B (π i)) ∧ ∀ i, W.src i = .pair (G.src (π i)) (u i) := by
  let W : interface_aux_env Δ :=
    ⟨_,_,fun i ↦ .pair (G.src (π i)) (u i),fun i ↦ G.enough (π i),
      ((G.words.pull π).add w).add (.const 1),fun i ↦ max_le (G.width _) (b i),fun i ↦ ⟨_,_,rfl⟩⟩
  have h : interface_aux_C W (fun i ↦ .pair (G.src (π i)) (u i)) := interface_aux_arg W
  exact ⟨W,⟨rfl,rfl,h.fst⟩,h.snd,rfl,rfl,fun _ ↦ rfl⟩

theorem interface_aux_C.share (h : interface_aux_C G x s)
    (body : ∀ W : interface_aux_env Ω, interface_aux_lift W G id → interface_aux_C W x → interface_aux_C W y s) : interface_aux_C G y s := by
  obtain ⟨W,l,d,en,eb,es⟩ := interface_aux_extend G id x h.size.1 h.size.2
  obtain ⟨p,a,c,t,hp⟩ := ((interface_aux_arg G).free s).pair h
  obtain ⟨q,b,k,u,hq⟩ := body W l d
  rw [en] at u
  refine ⟨.comp p q,fun i ↦ (a i).join (b i),c+k,(t.add u).add (.const 1),fun i ↦ ?_⟩
  obtain ⟨e,z,hb,m,r,le⟩ := hp i
  obtain ⟨f,w,hc,n,v,lt⟩ := hq i
  rw [eb] at hc
  rw [es] at f v
  exact ⟨.comp e f,by simp [Cost.join,z,w],max_le hb hc,_,.comp r v,by rw [add_mul];omega⟩

theorem interface_aux_C.count (h : interface_aux_C G (fun i ↦ .idx (n i)) s) : Time G.N n :=
  h.size.1.mono fun _ ↦ Nat.le_succ _

theorem interface_aux_C.tab {d : Steps n → ℕ} (h : interface_aux_C G (fun i ↦ .idx (n i)))
    (bound : ∀ i, ∑ j : Fin (n i), (d ⟨i,j⟩ + 1) ≤ s i + 1)
    (body : ∀ W : interface_aux_env (Steps n), interface_aux_lift W G Sigma.fst →
      interface_aux_C W (fun i ↦ .idx i.2.val) → interface_aux_C W (fun i ↦ v i.1 i.2) d) :
    interface_aux_C G (fun i ↦ .vec (n i) (v i)) s := by
  have hn := h.count
  obtain ⟨W,l,data,en,eb,es⟩ := interface_aux_extend G (@Sigma.fst Ω (fun i ↦ Fin (n i)))
    (fun i ↦ .idx i.2.val) ((hn.pull Sigma.fst).mono fun i ↦ i.2.isLt) (fun _ ↦ Nat.zero_le _)
  obtain ⟨p,a,c,t,hp⟩ := h.free s
  obtain ⟨q,b,k,u,hq⟩ := body W l data
  rw [en] at u
  refine ⟨.tab p q,fun i ↦ (a i).join (.many fun j ↦ b ⟨i,j⟩),c+k,iterationTime t u hn,fun i ↦ ?_⟩
  obtain ⟨e,z,hb,m,r,le⟩ := hp i
  choose ex call bits f run time using fun j : Fin (n i) ↦ hq ⟨i,j⟩
  simp only [es] at ex run
  simp only [eb] at bits
  refine ⟨.tab e ex,by simp [Cost.join,Cost.many,z,call],max_le hb (by simp only [Cost.many]; exact Finset.sup_le fun j _ ↦ bits j),
    _,.tab r run,?_⟩
  rw [add_mul]
  exact add_le_add le ((Finset.sum_le_sum (fun j _ ↦ time j)).trans
    (by rw [← Finset.mul_sum]; exact Nat.mul_le_mul_left _ (bound i)))

theorem interface_aux_C.loop {d : Steps n → ℕ} {a : Ω → ℕ → Value}
    (h : interface_aux_C G (fun i ↦ .idx (n i))) (init : interface_aux_C G (fun i ↦ a i 0))
    (store : Time (fun i : Steps n ↦ G.N i.1) (fun i ↦ (a i.1 i.2.val).words))
    (width : ∀ i : Steps n, (a i.1 i.2.val).width ≤ G.B i.1)
    (bound : ∀ i, ∑ j : Fin (n i), (d ⟨i,j⟩ + 1) ≤ s i + 1)
    (body : ∀ W : interface_aux_env (Steps n), interface_aux_lift W G Sigma.fst →
      interface_aux_C W (fun i ↦ .idx i.2.val) → interface_aux_C W (fun i ↦ a i.1 i.2.val) →
      interface_aux_C W (fun i ↦ a i.1 (i.2.val+1)) d) :
    interface_aux_C G (fun i ↦ a i (n i)) s := by
  have hn := h.count
  obtain ⟨W,l,data,en,eb,es⟩ := interface_aux_extend G (@Sigma.fst Ω (fun i ↦ Fin (n i)))
    (fun i ↦ .pair (.idx i.2.val) (a i.1 i.2.val))
    ((((hn.pull Sigma.fst).mono (x:=fun i : Steps n ↦ i.2.val + 1) fun i ↦ i.2.isLt).add
      store).add (.const 1)) (fun i ↦ max_le (Nat.zero_le _) (width i))
  obtain ⟨p,x,c,t,hp⟩ := h.free s
  obtain ⟨q,y,k,u,hq⟩ := init.free s
  obtain ⟨r,z,g,v,hr⟩ := body W l data.fst data.snd
  rw [en] at v
  refine ⟨.loop p q r,fun i ↦ (x i).join ((y i).join (.many fun j ↦ z ⟨i,j⟩)),c+k+g,
    (t.add (iterationTime u v hn)).add (.const 1),fun i ↦ ?_⟩
  obtain ⟨e,hz,hb,m,o,le⟩ := hp i
  obtain ⟨f,kw,kb,l,j,lt⟩ := hq i
  choose ex call bits b run time using fun j : Fin (n i) ↦ hr ⟨i,j⟩
  simp only [es] at ex run
  simp only [eb] at bits
  refine ⟨.loop (y:=a i) e f ex,by simp [Cost.join,Cost.many,hz,kw,call],
    max_le hb (max_le kb (by simp only [Cost.many]; exact Finset.sup_le fun j _ ↦ bits j)),_,
    .loop (y:=a i) o j run,?_⟩
  rw [add_mul,add_mul]
  exact add_le_add (add_le_add le lt) ((Finset.sum_le_sum (fun j _ ↦ time j)).trans
    (by rw [← Finset.mul_sum]; exact Nat.mul_le_mul_left _ (bound i)))

theorem interface_aux_C.major (h : interface_aux_C G x s) (a : ℕ)
    (e : ∀ i, s i + 1 ≤ a * (t i + 1)) : interface_aux_C G x t := by
  obtain ⟨p,b,c,ht,hp⟩ := h
  refine ⟨p,b,c*a,ht,fun i ↦ ?_⟩
  obtain ⟨ex,z,b,k,run,hk⟩ := hp i
  exact ⟨ex,z,b,k,run,hk.trans (by rw [mul_assoc];exact Nat.mul_le_mul_left _ (e i))⟩

def interface_aux_units : Value := .pair (.idx 1) (.rat 1)

theorem interface_aux_C.nat (h : interface_aux_C G (fun _ ↦ interface_aux_units)) (k : ℕ) :
    interface_aux_C G (fun _ ↦ .idx k) := by
  induction k with
  | zero => exact h.fst.sub h.fst
  | succ k ih => exact ih.add h.fst

theorem interface_aux_C.bit (h : interface_aux_C G (fun _ ↦ interface_aux_units)) (b : Bool) :
    interface_aux_C G (fun _ ↦ .bit b) := by
  cases b
  · exact h.fst.lt h.fst
  · exact (h.nat 0).lt h.fst

theorem interface_aux_C.zero (h : interface_aux_C G (fun _ ↦ interface_aux_units)) :
    interface_aux_C G (fun _ ↦ .rat 0) :=
  (h.snd.pair h.snd).step .subQ (fun _ ↦ by simp [Prim.eval])
    (fun _ ↦ by decide) (fun _ ↦ by decide)

theorem interface_aux_C.minus (h : interface_aux_C G (fun _ ↦ interface_aux_units)) :
    interface_aux_C G (fun _ ↦ .rat (-1)) :=
  (h.zero.pair h.snd).step .subQ (fun _ ↦ by simp [Prim.eval])
    (fun _ ↦ by decide) (fun _ ↦ by decide)

def interface_aux_none : Value := .pair (.idx 0) (.bit false)

def interface_aux_both (x y : Value) : Value := .pair (.idx 2) (.pair x y)

theorem interface_aux_lift.trans {Γ : Type} {V : interface_aux_env Γ} {π : Δ → Ω} {ρ : Γ → Δ}
    (l : interface_aux_lift V W ρ) (k : interface_aux_lift W G π) : interface_aux_lift V G (fun i ↦ π (ρ i)) :=
  ⟨by rw [l.dim,k.dim],by rw [l.bound,k.bound],k.src.pull l⟩

def interface_aux_roll {r : ℕ} (a : Fin r → Value) : ℕ → Value
  | 0 => interface_aux_none
  | k+1 => if h : k < r then interface_aux_both (interface_aux_roll a k) (a ⟨k,h⟩) else interface_aux_none

end
end GroupOptimization.DeltaModularIP
end
