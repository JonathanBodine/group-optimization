import GroupOptimization.DeltaModularIP.Shared.ProgramBounds

/-! # Programs with a local operation bound

The wall searches charge the same program both for the word cost of an execution and for
the number of operations. For bounded registers we additionally track growth relative
to the source. When positional weights can have exponential bit length, only the first
two bounds are required.
-/

noncomputable section
namespace GroupOptimization.DeltaModularIP

open GroupSFM GroupSFM.Machine Interface
open scoped Classical

/-- The time for a first execution followed by a batch indexed by its size. -/
theorem iterationTime {Ω : Type} {N n : Ω → ℕ} {a : Ω → Cost} {b : Steps n → Cost}
    (t : Time N (fun i ↦ (a i).time))
    (u : Time (fun i : Steps n ↦ N i.1) (fun i ↦ (b i).time)) (hn : Time N n) :
    Time N (fun i ↦ ((a i).join (.many (fun j ↦ b ⟨i,j⟩))).time) :=
  (t.add ((Small.sum (f:=fun i j ↦ (b ⟨i,j⟩).time) u hn).add
    ((hn.add (.const 1)).pow 2))).add (.const 1)

namespace Disk
section

structure LocalInput (tracked : Bool) (Ω : Type) where
  N : Ω → ℕ
  src : Ω → Value
  words : Time N (fun i ↦ (src i).words)
  shape : ∀ i, ∃ a b, src i = .pair a b

variable {tracked : Bool} {Ω Δ : Type} {G : LocalInput tracked Ω} {W : LocalInput tracked Δ}

/-- Measure the increase in the largest register relative to the source.
Composition adds increases, including for successive loop states. -/
abbrev widthGrowth (G : LocalInput tracked Ω) (a : Ω → Cost) :=
  Time G.N (fun i ↦ (a i).bits - (G.src i).width)

theorem widthGrowth_comp {π : Δ → Ω} {a : Δ → Cost} {b : Ω → Cost}
    (dim : W.N = fun i ↦ G.N (π i))
    (x : widthGrowth W a) (y : widthGrowth G b)
    (out : ∀ i, (G.src (π i)).width ≤ (a i).bits) :
    widthGrowth W (fun i ↦ (a i).join (b (π i))) := by
  have h := y.pull π
  rw [← dim] at h
  apply (x.add h).mono
  intro i
  have := out i
  simp only [Cost.join]
  omega

/-- Run the same program in both cost semantics. The last parameter measures
local work. The dimension in the environment bounds total storage. -/
def LocalWork (G : LocalInput tracked Ω) (x : Ω → Value) (s : Ω → ℕ := fun _ ↦ 0) : Prop :=
  ∃ (p : Program) (a : Ω → Cost) (c : ℕ), Time G.N (fun i ↦ (a i).time) ∧
    (tracked = true → widthGrowth G a) ∧ ∀ i, p.Exec (G.src i) (a i) (x i) ∧ (a i).calls = 0 ∧
      ∃ t, Operations p (G.src i) t (x i) ∧ t ≤ c * (s i + 1)

variable {x y z : Ω → Value} {s t : Ω → ℕ}

theorem LocalWork.congr (h : LocalWork G x s) (e : ∀ i, x i = y i) : LocalWork G y s :=
  funext e ▸ h

theorem LocalWork.cost (h : LocalWork G x s) (e : ∀ i, s i ≤ t i) : LocalWork G x t := by
  obtain ⟨p,a,c,ht,bp,hp⟩ := h
  refine ⟨p,a,c,ht,bp,fun i ↦ ?_⟩
  obtain ⟨ex,z,k,run,hk⟩ := hp i
  exact ⟨ex,z,k,run,hk.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right (e i) _))⟩

theorem LocalWork.free (h : LocalWork G x) (s : Ω → ℕ) : LocalWork G x s :=
  h.cost fun _ ↦ Nat.zero_le _

theorem LocalWork.size (h : LocalWork G x s) :
    Time G.N (fun i ↦ (x i).words) := by
  obtain ⟨_,_,_,ht,_,hp⟩ := h
  exact ht.mono fun i ↦ (ProgramBounds.execSize (hp i).1).2.2.1

theorem LocalWork.pair (h : LocalWork G x s) (k : LocalWork G y s) :
    LocalWork G (fun i ↦ .pair (x i) (y i)) s := by
  have hw := h.size
  have kw := k.size
  obtain ⟨p,a,c,ht,bp,hp⟩ := h
  obtain ⟨q,b,d,kt,bq,hq⟩ := k
  have out := (hw.add kw).add (.const 1)
  refine ⟨.pair p q,fun i ↦ .pair (a i) (b i) (x i) (y i), c+d+1,
    ((ht.add kt).add (.const 1)).add (((((Small.const 1).add hw).add kw).add out).pow 2),?_,fun i ↦ ?_⟩
  · intro track
    apply ((bp track).max (bq track)).mono
    intro i
    have l := (ProgramBounds.execSize (hp i).1).2.2.2
    have r := (ProgramBounds.execSize (hq i).1).2.2.2
    simp only [Cost.pair,Cost.join,Cost.formPair,Value.width]
    omega
  obtain ⟨e,z,m,r,le⟩ := hp i
  obtain ⟨f,w,n,l,lk⟩ := hq i
  refine ⟨.pair e f,by simp [Cost.pair,Cost.join,z,w],
    _,.pair r l,?_⟩
  rw [add_mul,add_mul,one_mul]
  omega

theorem localPrim {p : Prim} (e : ∀ i, p.eval (G.src i) = some (x i))
    (w : Time G.N (fun i ↦ (x i).words)) (bound : ∀ i, (x i).width ≤ (G.src i).width) :
    LocalWork G x :=
  ⟨.code (.rational (.prim p)),fun i ↦ .step (G.src i) (x i),1,
    ((G.words.add w).add (.const 1)).pow 2,
    (fun _ ↦ (Small.const 0).mono (fun i ↦ by simp [Cost.step,max_eq_left (bound i)])),fun i ↦
      ⟨.code (.rational (.prim (e i))),rfl,_,.prim (e i),le_rfl⟩⟩

theorem LocalWork.stepExtra (h : LocalWork G x s) (p : Prim) (e : ∀ i, p.eval (x i) = some (y i))
    (w : ∀ i, (y i).words ≤ (x i).words)
    (grow : tracked = true → Time G.N (fun i ↦ (y i).width - (x i).width)) : LocalWork G y s := by
  have hw := h.size
  obtain ⟨q,a,c,ht,bq,hq⟩ := h
  refine ⟨.comp q (.code (.rational (.prim p))),fun i ↦ (a i).join (.step (x i) (y i)),c+1,
    (ht.add (((hw.add (hw.mono w)).add (.const 1)).pow 2)).add (.const 1),?_,fun i ↦ ?_⟩
  · intro track
    apply ((bq track).add (grow track)).mono
    intro i
    have h := (ProgramBounds.execSize (hq i).1).2.2.2
    simp only [Cost.join,Cost.step]
    omega
  obtain ⟨ex,z,m,r,l⟩ := hq i
  refine ⟨.comp ex (.code (.rational (.prim (e i)))),by simp [Cost.join,z,Cost.step],
    _,.comp r (.prim (e i)),?_⟩
  rw [add_mul,one_mul]; omega

theorem LocalWork.step (h : LocalWork G x s)
    (p : Prim) (e : ∀ i, p.eval (x i) = some (y i)) (w : ∀ i, (y i).words ≤ (x i).words)
    (bound : ∀ i, (y i).width ≤ (x i).width) : LocalWork G y s :=
  h.stepExtra p e w (fun _ ↦ (Small.const 0).mono fun i ↦ Nat.sub_eq_zero_of_le (bound i) |>.le)

theorem LocalWork.fst (h : LocalWork G (fun i ↦ .pair (x i) (y i)) s) : LocalWork G x s :=
  h.step .fst (fun _ ↦ rfl) (fun _ ↦ by simp [Value.words]; omega) (fun _ ↦ le_max_left _ _)

theorem LocalWork.snd (h : LocalWork G (fun i ↦ .pair (x i) (y i)) s) : LocalWork G y s :=
  h.step .snd (fun _ ↦ rfl) (fun _ ↦ by simp [Value.words]; omega) (fun _ ↦ le_max_right _ _)

structure LocalLift (W : LocalInput tracked Δ) (G : LocalInput tracked Ω) (π : Δ → Ω) : Prop where
  dim : W.N = fun i ↦ G.N (π i)
  src : LocalWork W (fun i ↦ G.src (π i))

theorem LocalWork.pull {π : Δ → Ω} (h : LocalWork G x s) (k : LocalLift W G π) :
    LocalWork W (fun i ↦ x (π i)) (fun i ↦ s (π i)) := by
  obtain ⟨p,a,c,ht,bp,hp⟩ := k.src
  obtain ⟨q,b,d,kt,bq,hq⟩ := h
  have t := kt.pull π
  rw [← k.dim] at t
  refine ⟨.comp p q,fun i ↦ (a i).join (b (π i)), c+d,(ht.add t).add (.const 1),
    (fun track ↦ widthGrowth_comp k.dim (bp track) (bq track)
      (fun i ↦ (ProgramBounds.execSize (hp i).1).2.2.2)),fun i ↦ ?_⟩
  obtain ⟨e,z,m,r,le⟩ := hp i
  obtain ⟨f,w,n,l,lk⟩ := hq (π i)
  refine ⟨.comp e f,by simp [Cost.join,z,w],_,.comp r l,?_⟩
  simp only [add_mul,Nat.zero_add,mul_one] at *
  exact Nat.add_le_add (le.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))) lk

variable {n m : Ω → ℕ} {v : ∀ i, Fin (n i) → Value} {f g : Ω → Bool}

theorem LocalWork.len (h : LocalWork G (fun i ↦ .vec (n i) (v i)) s) :
    LocalWork G (fun i ↦ .idx (n i)) s :=
  h.step .len (fun _ ↦ rfl) (fun i ↦ by simp [Value.words]) (fun _ ↦ Nat.zero_le _)

theorem LocalWork.get {j : ∀ i, Fin (n i)}
    (h : LocalWork G (fun i ↦ .vec (n i) (v i)) s) (k : LocalWork G (fun i ↦ .idx (j i).val) s) :
    LocalWork G (fun i ↦ v i (j i)) s := by
  refine (h.pair k).step .get (fun i ↦ by simp [Prim.eval]) ?_ ?_
  · intro i
    have := Finset.single_le_sum (f:=fun j ↦ (v i j).words) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ (j i))
    simp only [Value.words]; omega
  intro i
  exact (Finset.le_sup (f := fun j ↦ (v i j).width) (Finset.mem_univ (j i))).trans
    (le_max_left _ _)

theorem LocalWork.add (h : LocalWork G (fun i ↦ .idx (n i)) s) (k : LocalWork G (fun i ↦ .idx (m i)) s) :
    LocalWork G (fun i ↦ .idx (n i + m i)) s :=
  (h.pair k).step .add (fun _ ↦ rfl) (fun _ ↦ by simp only [Value.words];omega) (fun _ ↦ Nat.zero_le _)

theorem LocalWork.sub (h : LocalWork G (fun i ↦ .idx (n i)) s) (k : LocalWork G (fun i ↦ .idx (m i)) s) :
    LocalWork G (fun i ↦ .idx (n i - m i)) s :=
  (h.pair k).step .sub (fun _ ↦ rfl) (fun _ ↦ by simp only [Value.words];omega) (fun _ ↦ Nat.zero_le _)

theorem LocalWork.lt (h : LocalWork G (fun i ↦ .idx (n i)) s) (k : LocalWork G (fun i ↦ .idx (m i)) s) :
    LocalWork G (fun i ↦ .bit (decide (n i < m i))) s :=
  (h.pair k).step .lt (fun _ ↦ rfl) (fun _ ↦ by simp [Value.words]) (fun _ ↦ Nat.zero_le _)

theorem LocalWork.choose (h : LocalWork G (fun i ↦ .bit (f i)) s)
    (k : LocalWork G x s) (l : LocalWork G y s) :
    LocalWork G (fun i ↦ if f i then x i else y i) s := by
  obtain ⟨p,a,c,t,bp,hp⟩ := h
  obtain ⟨q,b,d,u,bq,hq⟩ := k
  obtain ⟨r,e,g,w,br,hr⟩ := l
  refine ⟨.branch p q r,fun i ↦ (a i).join (if f i then b i else e i),c+(d+g),
    (t.add ((u.add w).mono (fun i ↦ by split <;> omega))).add (.const 1),?_,fun i ↦ ?_⟩
  · intro track
    apply ((bp track).max ((bq track).max (br track))).mono
    intro i
    simp only [Cost.join]
    split <;> omega
  obtain ⟨ex,z,m,rp,lp⟩ := hp i
  dsimp only at ex rp ⊢
  cases eq : f i
  · rw [eq] at ex rp
    obtain ⟨er,zr,o,rr,lr⟩ := hr i
    refine ⟨.branchF ex er,by simp [Cost.join,z,zr],_,.branch rp rr,?_⟩
    rw [add_mul,add_mul]; omega
  · rw [eq] at ex rp
    obtain ⟨eq',zq,o,rq,lq⟩ := hq i
    refine ⟨.branchT ex eq',by simp [Cost.join,z,zq],_,.branch rp rq,?_⟩
    rw [add_mul,add_mul]; omega

theorem localSource (G : LocalInput tracked Ω) : LocalWork G G.src := by
  choose a b eq using G.shape
  have left : LocalWork G a := localPrim (p:=.fst) (fun i ↦ by rw [eq];rfl)
    (G.words.mono fun i ↦ by rw [eq,Value.words];omega)
    (fun i ↦ by rw [eq,Value.width];omega)
  have right : LocalWork G b := localPrim (p:=.snd) (fun i ↦ by rw [eq];rfl)
    (G.words.mono fun i ↦ by rw [eq,Value.words];omega)
    (fun i ↦ by rw [eq,Value.width];omega)
  exact (left.pair right).congr fun i ↦ (eq i).symm

theorem localExtend (G : LocalInput tracked Ω) (π : Δ → Ω) (u : Δ → Value)
    (w : Time (fun i ↦ G.N (π i)) (fun i ↦ (u i).words)) :
    ∃ W : LocalInput tracked Δ, LocalLift W G π ∧ LocalWork W u ∧ W.N = (fun i ↦ G.N (π i)) ∧
      ∀ i, W.src i = .pair (G.src (π i)) (u i) := by
  let W : LocalInput tracked Δ :=
    ⟨_,fun i ↦ .pair (G.src (π i)) (u i),
      ((G.words.pull π).add w).add (.const 1),fun i ↦ ⟨_,_,rfl⟩⟩
  have h : LocalWork W (fun i ↦ .pair (G.src (π i)) (u i)) := localSource W
  exact ⟨W,⟨rfl,h.fst⟩,h.snd,rfl,fun _ ↦ rfl⟩

theorem LocalWork.save (h : LocalWork G x s) :
    ∃ W : LocalInput tracked Ω, LocalLift W G id ∧ LocalWork W x ∧
      ∀ y, LocalWork W y s → LocalWork G y s := by
  obtain ⟨W,l,d,en,es⟩ := localExtend G id x h.size
  obtain ⟨p,a,c,t,bp,hp⟩ := ((localSource G).free s).pair h
  refine ⟨W,l,d,?_⟩
  rintro y ⟨q,b,k,u,bq,hq⟩
  rw [en] at u
  refine ⟨.comp p q,fun i ↦ (a i).join (b i),c+k,(t.add u).add (.const 1),?_,fun i ↦ ?_⟩
  · intro track
    apply widthGrowth_comp (G := W) (π := id) en.symm (bp track) (bq track)
    intro i
    rw [es]
    exact (ProgramBounds.execSize (hp i).1).2.2.2
  obtain ⟨e,z,m,r,le⟩ := hp i
  obtain ⟨f,w,n,v,lt⟩ := hq i
  rw [es] at f v
  exact ⟨.comp e f,by simp [Cost.join,z,w],_,.comp r v,by rw [add_mul];omega⟩

theorem LocalLift.trans {Λ : Type} {J : LocalInput tracked Λ} {π : Δ → Ω} {ι : Λ → Δ}
    (h : LocalLift W G π) (k : LocalLift J W ι) : LocalLift J G (π ∘ ι) :=
  ⟨by rw [k.dim,h.dim]; rfl,h.src.pull k⟩

theorem LocalWork.share (h : LocalWork G x s)
    (body : ∀ W : LocalInput tracked Ω, LocalLift W G id → LocalWork W x → LocalWork W y s) : LocalWork G y s := by
  obtain ⟨W,l,d,back⟩ := h.save
  exact back _ (body W l d)

theorem LocalWork.count (h : LocalWork G (fun i ↦ .idx (n i)) s) : Time G.N n :=
  h.size.mono fun _ ↦ Nat.le_succ _

theorem loopGrowth {k : ℕ} {initial : Cost}
    {a : ℕ → Value} {body : Fin k → Cost} (base delta : ℕ)
    (begin : (a 0).width ≤ initial.bits)
    (finish : ∀ j : Fin k, (a (j.val + 1)).width ≤ (body j).bits)
    (step : ∀ j, (body j).bits - max base (a j.val).width ≤ delta) :
    (initial.join (.many body)).bits - base ≤ initial.bits - base + k * delta := by
  have state (l : ℕ) (hl : l ≤ k) :
      (a l).width ≤ max base initial.bits + l * delta := by
    induction l with
    | zero => omega
    | succ l ih =>
      have prev := ih (by omega)
      have h := step ⟨l,hl⟩
      have out := finish ⟨l,hl⟩
      simp only [Nat.succ_mul] at h out ⊢
      omega
  have last : (Cost.many body).bits ≤ max base initial.bits + k * delta := by
    simp only [Cost.many]
    apply Finset.sup_le
    intro j _
    have h := state j.val j.isLt.le
    have f := step j
    have le := Nat.mul_le_mul_right delta j.isLt
    rw [Nat.succ_mul] at le
    omega
  simp only [Cost.join]
  omega

theorem LocalWork.tab {d : Steps n → ℕ} (h : LocalWork G (fun i ↦ .idx (n i)))
    (bound : ∀ i, ∑ j : Fin (n i), (d ⟨i,j⟩ + 1) ≤ s i + 1)
    (body : ∀ W : LocalInput tracked (Steps n), LocalLift W G Sigma.fst →
      LocalWork W (fun i ↦ .idx i.2.val) → LocalWork W (fun i ↦ v i.1 i.2) d) :
    LocalWork G (fun i ↦ .vec (n i) (v i)) s := by
  have hn := h.count
  obtain ⟨W,l,data,en,es⟩ := localExtend G (@Sigma.fst Ω (fun i ↦ Fin (n i)))
    (fun i ↦ .idx i.2.val) ((hn.pull Sigma.fst).mono fun i ↦ i.2.isLt)
  obtain ⟨p,a,c,t,bp,hp⟩ := h.free s
  obtain ⟨q,b,k,u,bq,hq⟩ := body W l data
  rw [en] at u
  refine ⟨.tab p q,fun i ↦ (a i).join (.many fun j ↦ b ⟨i,j⟩),c+k,iterationTime t u hn,?_,fun i ↦ ?_⟩
  · intro track
    specialize bq track
    unfold widthGrowth at bq
    rw [en] at bq
    have delta := Small.sup (N := G.N) (P := fun _ _ ↦ True) (n := n) (f := fun i j ↦ (b ⟨i,j⟩).bits - (W.src ⟨i,j⟩).width) bq
    apply ((bp track).max delta).mono
    intro i
    have le : (Cost.many (fun j ↦ b ⟨i,j⟩)).bits ≤ (G.src i).width +
        Finset.univ.sup (fun j ↦ (b ⟨i,j⟩).bits - (W.src ⟨i,j⟩).width) := by
      simp only [Cost.many]
      apply Finset.sup_le
      intro j hj
      have f := Finset.le_sup (f := fun j ↦ (b ⟨i,j⟩).bits - (W.src ⟨i,j⟩).width) hj
      rw [es ⟨i,j⟩] at f
      simp only [Value.width,max_eq_left (Nat.zero_le _)] at f
      omega
    simp only [Cost.join]
    omega
  obtain ⟨e,z,m,r,le⟩ := hp i
  choose ex call f run time using fun j : Fin (n i) ↦ hq ⟨i,j⟩
  simp only [es] at ex run
  refine ⟨.tab e ex,by simp [Cost.join,Cost.many,z,call],
    _,.tab r run,?_⟩
  rw [add_mul]
  exact add_le_add le ((Finset.sum_le_sum (fun j _ ↦ time j)).trans
    (by rw [← Finset.mul_sum]; exact Nat.mul_le_mul_left _ (bound i)))

theorem LocalWork.loop {d : Steps n → ℕ} {a : Ω → ℕ → Value}
    (h : LocalWork G (fun i ↦ .idx (n i))) (init : LocalWork G (fun i ↦ a i 0))
    (store : Time (fun i : Steps n ↦ G.N i.1) (fun i ↦ (a i.1 i.2.val).words))
    (bound : ∀ i, ∑ j : Fin (n i), (d ⟨i,j⟩ + 1) ≤ s i + 1)
    (body : ∀ W : LocalInput tracked (Steps n), LocalLift W G Sigma.fst →
      LocalWork W (fun i ↦ .idx i.2.val) → LocalWork W (fun i ↦ a i.1 i.2.val) →
      LocalWork W (fun i ↦ a i.1 (i.2.val+1)) d) :
    LocalWork G (fun i ↦ a i (n i)) s := by
  have hn := h.count
  obtain ⟨W,l,data,en,es⟩ := localExtend G (@Sigma.fst Ω (fun i ↦ Fin (n i)))
    (fun i ↦ .pair (.idx i.2.val) (a i.1 i.2.val))
    ((((hn.pull Sigma.fst).mono (x:=fun i : Steps n ↦ i.2.val + 1) fun i ↦ i.2.isLt).add
      store).add (.const 1))
  obtain ⟨p,x,c,t,bp,hp⟩ := h.free s
  obtain ⟨q,y,k,u,bq,hq⟩ := init.free s
  obtain ⟨r,z,g,v,br,hr⟩ := body W l data.fst data.snd
  rw [en] at v
  refine ⟨.loop p q r,fun i ↦ (x i).join ((y i).join (.many fun j ↦ z ⟨i,j⟩)),c+k+g,
    (t.add (iterationTime u v hn)).add (.const 1),?_,fun i ↦ ?_⟩
  · intro track
    specialize br track
    unfold widthGrowth at br
    rw [en] at br
    let inc (i : Ω) (j : Fin (n i)) := (z ⟨i,j⟩).bits - (W.src ⟨i,j⟩).width
    have delta := Small.sup (N := G.N) (P := fun _ _ ↦ True) (n := n) (f := inc) br
    apply ((bp track).max ((bq track).add (hn.mul delta))).mono
    intro i
    have le := loopGrowth (a := a i) (initial := y i)
      (body := fun j ↦ z ⟨i,j⟩) (G.src i).width (Finset.univ.sup (inc i))
      (ProgramBounds.execSize (hq i).1).2.2.2
      (fun j ↦ (ProgramBounds.execSize (hr ⟨i,j⟩).1).2.2.2) (by
        intro j
        have f := Finset.le_sup (f := inc i) (Finset.mem_univ j)
        unfold inc at f
        rw [es ⟨i,j⟩] at f
        simpa only [Value.width,max_eq_right (Nat.zero_le _)] using f)
    simp only [Cost.join] at le ⊢
    omega
  obtain ⟨e,hz,m,o,le⟩ := hp i
  obtain ⟨f,kw,l,j,lt⟩ := hq i
  choose ex call b run time using fun j : Fin (n i) ↦ hr ⟨i,j⟩
  simp only [es] at ex run
  refine ⟨.loop (y:=a i) e f ex,by simp [Cost.join,Cost.many,hz,kw,call],
    _,
    .loop (y:=a i) o j run,?_⟩
  rw [add_mul,add_mul]
  exact add_le_add (add_le_add le lt) ((Finset.sum_le_sum (fun j _ ↦ time j)).trans
    (by rw [← Finset.mul_sum]; exact Nat.mul_le_mul_left _ (bound i)))

def localUnits : Value := .pair (.idx 1) (.rat 1)

end

end Disk
end GroupOptimization.DeltaModularIP
