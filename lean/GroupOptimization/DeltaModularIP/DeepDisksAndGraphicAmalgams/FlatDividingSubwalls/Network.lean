import GroupOptimization.DeltaModularIP.DeepDisksAndGraphicAmalgams.FlatDividingSubwalls.Loaded
import GroupOptimization.DeltaModularIP.DeepDisksAndGraphicAmalgams.FlatDividingSubwallsHelpers
import GroupOptimization.DeltaModularIP.PlaneTopologyAndFlatWalls.Definitions.Layout

noncomputable section

namespace GroupOptimization.DeltaModularIP.Disk

open Module Function Filter GroupSFM.Machine
open scoped Classical

variable {K U E F I J O R C : Type} [Field K] {n r h : ℕ}

variable {G : Graph U E}

open PlaneWall (Sphere)

section

section

open GraphRAM

private def flatDividingSubwalls_aux_address : Instruction → ℕ
  | .one j | .load j _ | .add j _ _ | .sub j _ _ | .mul j _ _ => j
  | .branchLT _ _ _ | .store _ _ => 0

private theorem flatDividingSubwalls_aux_cleanup {code : List Instruction} {B p : ℕ} {m : flatDividingSubwalls_aux_mem} {op : Instruction}
    (read : code[p]? = some op) (bound : flatDividingSubwalls_aux_bound B m)
    (size : ∀ x ∈ code, flatDividingSubwalls_aux_address x ≤ B) (j : ℕ) (lt : B < j) :
    (step p m op).2 j = m j := by
  have le := size op (List.mem_of_getElem? read)
  cases op <;> simp only [step,flatDividingSubwalls_aux_address] at le ⊢
  all_goals try rfl
  all_goals apply Function.update_of_ne
  all_goals try omega
  rename_i a _
  exact ne_of_gt ((bound a).trans_lt lt)

private theorem flatDividingSubwalls_aux_simulateRun (code : List Instruction) :
    ∃ (A : flatDividingSubwalls_aux_blockCode) (c d : ℕ), ∀ {B M b t} {pc : ℕ → ℕ} {v : ℕ → flatDividingSubwalls_aux_mem} {m},
      2 ≤ B → flatDividingSubwalls_aux_bound B M → b ≤ B → code.length ≤ B → flatDividingSubwalls_aux_bound B m →
      pc 0 = 0 → flatDividingSubwalls_aux_frame M b code.length (pc 0) 0 (v 0) m →
      (∀ i < t, ∃ op, code[pc i]? = some op ∧ step (pc i) (v i) op = (pc (i+1),v (i+1))) →
      pc t = code.length → (∀ i ≤ t, flatDividingSubwalls_aux_bound B (v i)) →
      ∃ w, flatDividingSubwalls_aux_runs A (B^d) m (c*(t+1)) w ∧
        flatDividingSubwalls_aux_frame M b code.length code.length 0 (v t) w ∧ flatDividingSubwalls_aux_bound B w := by
  obtain ⟨A,c,d,body⟩ := flatDividingSubwalls_aux_machineStep code
  refine ⟨flatDividingSubwalls_aux_skip 20 2 (flatDividingSubwalls_aux_repeatLT 21 20 A),c+2,d+1,?_⟩
  intro B M b t pc v m pos bm bb bn bound start h steps stop safe
  have big : B ≤ B^(d+1) := Nat.le_self_pow (by omega) _
  have inc : B^d ≤ B^(d+1) := Nat.pow_le_pow_right (by omega) (by omega)
  have valid (i) (lt : i < t) : pc i < code.length := by
    obtain ⟨op,read,_⟩ := steps i lt
    exact (List.getElem?_eq_some_iff.mp read).choose
  have reach (i) (le : i ≤ t) : pc i ≤ code.length := by
    rcases le.eq_or_lt with rfl|lt
    · exact stop.le
    exact (valid i lt).le
  cases t with
  | zero =>
    have empty : code.length = 0 := stop.symm.trans start
    have skip : m 20 < m 2 := by rw [h.limit,empty,h.unit]; decide
    rw [stop] at h
    exact ⟨m,ruralDivisions_aux_runs.mono (ruralDivisions_aux_runs.skip (bound.up big) skip) (by omega),h,bound⟩
  | succ k =>
    let I (i : ℕ) (w : flatDividingSubwalls_aux_mem) := flatDividingSubwalls_aux_frame M b code.length (pc i) 0 (v i) w ∧ flatDividingSubwalls_aux_bound B w
    have run (i : ℕ) (hi : i ≤ k) (w) (hw : I i w) :
        ∃ z, flatDividingSubwalls_aux_runs A (B^(d+1)) w c z ∧ I (i+1) z := by
      obtain ⟨op,read,act⟩ := steps i (by omega)
      obtain ⟨z,r,g⟩ := body pos bm bb bn hw.1 hw.2 read act (safe _ (by omega)) (reach _ (by omega))
      exact ⟨z,flatDividingSubwalls_aux_more r inc,g⟩
    obtain ⟨w,s,g,u⟩ := ruralDivisions_aux_runs.loop (x := 21) (y := 20) (I := I) k ⟨h,bound⟩ run
      (fun _ _ _ state ↦ state.2.up big)
      (fun i hi _ state ↦ by rw [state.1.pc,state.1.limit]; exact valid _ (by omega))
      (fun _ state ↦ by rw [state.1.pc,state.1.limit,stop])
    have enter : m 2 ≤ m 20 := by rw [h.unit,h.limit]; have := valid 0 (by omega); omega
    rw [stop] at g
    exact ⟨w,ruralDivisions_aux_runs.mono (ruralDivisions_aux_runs.enter (bound.up big) enter s) (by nlinarith),g,u⟩

private def flatDividingSubwalls_aux_ramStart (l : List ℕ) (j : ℕ) := ((l.length :: l)[j]?).getD 0

-- A call costs a constant multiple of the time of the supplied code.
-- The range above the largest possible address remains available.
private theorem flatDividingSubwalls_aux_subroutine (code : List Instruction) :
    ∃ (A : flatDividingSubwalls_aux_blockCode) (c d : ℕ), ∀ {B M b t u input out src m},
      2 ≤ B → flatDividingSubwalls_aux_bound B M → b ≤ B → code.length ≤ B → flatDividingSubwalls_aux_bound B m →
      (∀ x ∈ code, flatDividingSubwalls_aux_address x ≤ B) → u ≤ B → GraphRAM.Layout input src →
      flatDividingSubwalls_aux_frame M b code.length 0 0 (flatDividingSubwalls_aux_ramStart src) m → GraphRAM.Exec code t u input out →
      ∃ w dst, flatDividingSubwalls_aux_runs A (B^d) m (c*(t+1)) w ∧ flatDividingSubwalls_aux_bound B w ∧ GraphRAM.Layout out dst ∧
        (∀ j, j < b → (j < 19 ∨ 25 < j) → w j = M j) ∧
        (∀ j, B < j → w (b+j) = 0) ∧ w b = dst.length ∧
        ∀ j : Fin dst.length, w (b+(j.val+1)) = dst.get j := by
  obtain ⟨A,c,d,sim⟩ := flatDividingSubwalls_aux_simulateRun code
  refine ⟨A,c,d,?_⟩
  intro B M b t u input out src m pos bm bb bn bound size le layout h run
  obtain ⟨l,dst,k,pc,v,src',data,lt,start,first,steps,stop,safe,len,cells⟩ := run
  obtain rfl := ruralDivisions_aux_uniqueLayout layout src'
  have init : v 0 = flatDividingSubwalls_aux_ramStart src := funext first
  have bnd (i) (key : i ≤ k) : flatDividingSubwalls_aux_bound B (v i) := fun j ↦ (safe i key j).trans le
  have frm : flatDividingSubwalls_aux_frame M b code.length (pc 0) 0 (v 0) m := by rwa [start,init]
  obtain ⟨w,r,g,u'⟩ := sim pos bm bb bn bound start frm steps stop bnd
  refine ⟨w,dst,ruralDivisions_aux_runs.mono r (Nat.mul_le_mul_left _ (Nat.succ_le_succ lt)),u',data,g.keep,
    ?_,?_,fun j ↦ (g.tape _).trans (cells j)⟩
  · intro j far
    rw [g.tape]
    suffices ∀ i ≤ k, v i j = 0 from this k le_rfl
    intro i hi
    induction i with
    | zero =>
      have low : src.length ≤ B := by
        have a := bnd 0 (Nat.zero_le _) 0
        rw [init] at a
        exact a
      rw [init,flatDividingSubwalls_aux_ramStart,List.getElem?_eq_none (by rw [List.length_cons]; omega)]
      rfl
    | succ i ih =>
      obtain ⟨op,read,act⟩ := steps i hi
      have keep := flatDividingSubwalls_aux_cleanup read (bnd i (by omega)) size j far
      rw [act] at keep
      exact keep.trans (ih (by omega))
  exact (g.tape 0).trans len

end

private def flatDividingSubwalls_aux_enterFrame (n : ℕ) (m : flatDividingSubwalls_aux_mem) :=
  let m := update m 20 (n*m 2)
  let m := update m 21 (m 2 - m 2)
  update m 25 (m 2 - m 2)

private theorem flatDividingSubwalls_aux_enterFast (n : ℕ) : flatDividingSubwalls_aux_fast (flatDividingSubwalls_aux_enterFrame n) :=
  ((flatDividingSubwalls_aux_fast.literal 20 n (by decide)).comp (flatDividingSubwalls_aux_fast.minus 21 2 2)).comp (flatDividingSubwalls_aux_fast.minus 25 2 2)

private theorem flatDividingSubwalls_aux_enterSpec {n B b : ℕ} {m : flatDividingSubwalls_aux_mem} {src : List ℕ}
    (bound : flatDividingSubwalls_aux_bound B m) (room : 25 < b) (unit : m 2 = 1) (base : m 19 = b)
    (size : n ≤ B) (tape : ∀ j, m (b+j) = flatDividingSubwalls_aux_ramStart src j) :
    flatDividingSubwalls_aux_bound B (flatDividingSubwalls_aux_enterFrame n m) ∧
      flatDividingSubwalls_aux_frame m b n 0 0 (flatDividingSubwalls_aux_ramStart src) (flatDividingSubwalls_aux_enterFrame n m) := by
  refine ⟨?_,room,by simp [flatDividingSubwalls_aux_enterFrame,unit],by simp [flatDividingSubwalls_aux_enterFrame,base],
    by simp [flatDividingSubwalls_aux_enterFrame,unit],by simp [flatDividingSubwalls_aux_enterFrame],by simp [flatDividingSubwalls_aux_enterFrame],?_,?_⟩
  · simp only [flatDividingSubwalls_aux_enterFrame,Function.update_of_ne (show 2 ≠ (20 : ℕ) by decide),
      Function.update_of_ne (show 2 ≠ (21 : ℕ) by decide),unit,mul_one,tsub_self]
    exact ruralDivisions_aux_boundedWrite (ruralDivisions_aux_boundedWrite (ruralDivisions_aux_boundedWrite bound size) (Nat.zero_le _)) (Nat.zero_le _)
  · intro j _ free
    simp [flatDividingSubwalls_aux_enterFrame,show j ≠ 20 by omega,show j ≠ 21 by omega,show j ≠ 25 by omega]
  intro j
  simp [flatDividingSubwalls_aux_enterFrame,show b+j ≠ 20 by omega,show b+j ≠ 21 by omega,
    show b+j ≠ 25 by omega,tape]

private def flatDividingSubwalls_aux_codeSpace (code : List GraphRAM.Instruction) : ℕ :=
  max code.length (code.toFinset.sup flatDividingSubwalls_aux_address)

-- The translation is uniform in the input and the base of the call.
private theorem flatDividingSubwalls_aux_call (code : List GraphRAM.Instruction) :
    ∃ (A : flatDividingSubwalls_aux_blockCode) (c d : ℕ), ∀ {B m b t u input out src},
      flatDividingSubwalls_aux_bound B m → 25 < b → m 2 = 1 → m 19 = b → flatDividingSubwalls_aux_codeSpace code ≤ B →
      u ≤ B → GraphRAM.Layout input src → (∀ j, m (b+j) = flatDividingSubwalls_aux_ramStart src j) →
      GraphRAM.Exec code t u input out →
      ∃ w dst, flatDividingSubwalls_aux_runs A (B^d) m (c*(t+1)) w ∧ flatDividingSubwalls_aux_bound B w ∧ GraphRAM.Layout out dst ∧
        (∀ j, j < b → (j < 19 ∨ 25 < j) → w j = m j) ∧
        (∀ j, B < j → w (b+j) = 0) ∧ w b = dst.length ∧
        ∀ j : Fin dst.length, w (b+(j.val+1)) = dst.get j := by
  obtain ⟨A,a,k,init⟩ := flatDividingSubwalls_aux_enterFast code.length
  obtain ⟨C,c,d,sim⟩ := flatDividingSubwalls_aux_subroutine code
  refine ⟨flatDividingSubwalls_aux_seq A C,a+c,k+d,?_⟩
  intro B m b t u input out src bound room unit base size le layout tape ex
  have bb : b ≤ B := base ▸ bound 19
  have pos : 2 ≤ B := by omega
  have len : code.length ≤ B := le_trans (le_max_left _ _) size
  have addr (x) (hx : x ∈ code) : flatDividingSubwalls_aux_address x ≤ B :=
    (Finset.le_sup (f := flatDividingSubwalls_aux_address) (List.mem_toFinset.mpr hx)).trans ((le_max_right _ _).trans size)
  obtain ⟨r,_⟩ := init pos bound (Nat.pow_le_pow_right (show 0 < B by omega) (Nat.le_add_right k d))
  obtain ⟨initial,frame⟩ := flatDividingSubwalls_aux_enterSpec bound room unit base len tape
  obtain ⟨w,dst,s,rest⟩ := sim pos bound bb len initial addr le layout frame ex
  have inc : B^d ≤ B^(k+d) := Nat.pow_le_pow_right (by omega) (by omega)
  refine ⟨w,dst,ruralDivisions_aux_runs.mono (ruralDivisions_aux_runs.seq r (flatDividingSubwalls_aux_more s inc)) ?_,rest⟩
  rw [add_mul,Nat.mul_succ a]
  omega

-- The input and the output are local to a call. Only cells 19 through 25
-- in the caller's register area may be disturbed.
def flatDividingSubwalls_aux_procedure (A : flatDividingSubwalls_aux_blockCode) (c d u m : ℕ)
    (input : Value) (accept : Value → Prop) :=
  ∀ {B M b src}, flatDividingSubwalls_aux_bound B M → 25 < b → M 2 = 1 → M 19 = b →
    (u+m+2)^d ≤ B → GraphRAM.Layout input src →
    (∀ j, M (b+j) = flatDividingSubwalls_aux_ramStart src j) →
    ∃ (w : flatDividingSubwalls_aux_mem) (dst : List ℕ) (out : Value),
      flatDividingSubwalls_aux_runs A (B^d) M (c*(u+1)*(m+u+1)) w ∧ flatDividingSubwalls_aux_bound B w ∧
      (∀ j, j < b → (j < 19 ∨ 25 < j) → w j = M j) ∧
      (∀ j, B < j → w (b+j) = 0) ∧ w b = dst.length ∧
      (∀ j : Fin dst.length, w (b+(j.val+1)) = dst.get j) ∧
      GraphRAM.Layout out dst ∧ accept out

theorem flatDividingSubwalls_aux_compileCall (q : Program) (code : List GraphRAM.Instruction) (a d e : ℕ) :
    ∃ (A : flatDividingSubwalls_aux_blockCode) (c k : ℕ), ∀ {u m input accept},
      graphRun q code a d e u m input accept → flatDividingSubwalls_aux_procedure A c k u m input accept := by
  obtain ⟨A,c,s,run⟩ := flatDividingSubwalls_aux_call code
  let n := flatDividingSubwalls_aux_codeSpace code
  refine ⟨A,c*(a+1),n+d+s,?_⟩
  rintro u m input accept ⟨_,out,_,_,_,_,_,exec,ok⟩ B M b src bound room unit base hi layout tape
  have large : 2 ≤ u+m+2 := by omega
  have le : (u+m+2)^d ≤ B := le_trans (Nat.pow_le_pow_right (by omega) (by omega)) hi
  have size : n ≤ B := le_trans (show n < 2^n from Nat.lt_two_pow_self).le
    ((Nat.pow_le_pow_left large n).trans ((Nat.pow_le_pow_right (by omega) (by omega)).trans hi))
  obtain ⟨w,dst,h,bw,l,keep,zero,len,data⟩ := run bound room unit base size le layout tape exec
  have pos := bound 2
  have inc : B^s ≤ B^(n+d+s) := Nat.pow_le_pow_right (by omega) (by omega)
  refine ⟨w,dst,out,ruralDivisions_aux_runs.mono (flatDividingSubwalls_aux_more h inc) ?_,bw,keep,zero,len,data,l,ok⟩
  rw [show c*(a+1)*(u+1)*(m+u+1) = c*(a*(u+1)*(m+u+1)+(u+1)*(m+u+1)) by ring]
  apply Nat.mul_le_mul_left
  have : 1 ≤ (u+1)*(m+u+1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  omega

def flatDividingSubwalls_aux_fit (x : Value) (n : ℕ) :=
  ∃ l, GraphRAM.Layout x l ∧ l.length ≤ n

private theorem flatDividingSubwalls_aux_fit.pair {x y : Value} {a b : ℕ} (h : flatDividingSubwalls_aux_fit x a) (k : flatDividingSubwalls_aux_fit y b) :
    flatDividingSubwalls_aux_fit (.pair x y) (1+a+b) := by
  obtain ⟨_,p,w⟩ := h
  obtain ⟨_,q,z⟩ := k
  exact ⟨_,.pair p q,by rw [List.length_cons,List.length_append]; omega⟩

private theorem flatDividingSubwalls_aux_fit.vec {b n : ℕ} {f : Fin n → Value} (h : ∀ j, flatDividingSubwalls_aux_fit (f j) b) :
    flatDividingSubwalls_aux_fit (.vec n f) (2+n*b) := by
  choose rows layout small using h
  have size {k : ℕ} (a : Fin k → List ℕ) (ha : ∀ j, (a j).length ≤ b) :
      (List.ofFn a).flatten.length ≤ k*b := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.ofFn_succ,List.flatten_cons,List.length_append,Nat.succ_mul]
      have := ih (fun j ↦ a j.succ) (fun j ↦ ha j.succ)
      have := ha 0
      omega
  exact ⟨_,.vec layout,by
    rw [List.length_cons,List.length_cons]
    have := size rows small
    omega⟩

private theorem flatDividingSubwalls_aux_fit.set {u : ℕ} (X : Set (Fin u)) :
    flatDividingSubwalls_aux_fit (setCode X) (2+u*2) := by
  let l := X.toFinset.sort (· ≤ ·)
  have length : l.length ≤ u := by
    simp only [l,Finset.length_sort]
    simpa using X.toFinset.card_le_univ
  have data : flatDividingSubwalls_aux_fit (setCode X) (2+l.length*2) :=
    flatDividingSubwalls_aux_fit.vec (f := fun j : Fin l.length ↦ .idx (l.get j).val)
      (fun _ ↦ ⟨_,.idx _,le_rfl⟩)
  obtain ⟨_,p,w⟩ := data
  exact ⟨_,p,by omega⟩

private theorem flatDividingSubwalls_aux_fit.wall {u m g : ℕ} {Γ : Graph (Fin u) (Fin m)} (H : Wall Γ g) :
    flatDividingSubwalls_aux_fit (wallCode H) (1+(2+m*2)+(2+u*5)) := by
  obtain ⟨v,eq⟩ := flatDividingSubwalls_aux_coordinates H
  rw [eq]
  exact (flatDividingSubwalls_aux_fit.set H.steps).pair (flatDividingSubwalls_aux_fit.vec (fun j ↦
    ⟨_,.pair (.idx _) (.idx _),le_rfl⟩))

def flatDividingSubwalls_aux_capacity (p t : ℕ) := 10+2*p+5*t

theorem flatDividingSubwalls_aux_fit.answer {p t h : ℕ} {i : flatDividingSubwalls_aux_inp r} {y : Value}
    (ok : flatAnswer i.H p t h y) :
    flatDividingSubwalls_aux_fit y (flatDividingSubwalls_aux_capacity p t * (i.u+i.m+1)) := by
  have bit (b : Bool) : flatDividingSubwalls_aux_fit (.bit b) 1 := ⟨_,.bit b,le_rfl⟩
  unfold flatDividingSubwalls_aux_capacity
  rcases ok with ⟨B,_,rfl⟩|⟨X,W,_,rfl⟩
  · obtain ⟨l,layout,s⟩ := (bit true).pair
      (flatDividingSubwalls_aux_fit.vec (f := fun j ↦ setCode (B j)) (fun j ↦ flatDividingSubwalls_aux_fit.set (B j)))
    exact ⟨l,layout,by nlinarith⟩
  obtain ⟨l,layout,s⟩ := (bit false).pair ((flatDividingSubwalls_aux_fit.set X).pair
    (flatDividingSubwalls_aux_fit.vec (f := fun j ↦ wallCode (W j)) (fun j ↦ flatDividingSubwalls_aux_fit.wall (W j))))
  exact ⟨l,layout,by nlinarith⟩

-- The variable part of the search starts with the three input arrays
-- and a reserved output area. The final move and both executions are uniform.
section

open Set

variable {u m : ℕ} {Γ : Graph (Fin u) (Fin m)}
  {S X Y : Set (Fin u)} {A : Set (Fin m)}

-- One forward and one backward propagation per edge. A forbidden vertex
-- is never inserted. This applies equally to an edge-deleted graph.
def flatDividingSubwalls_aux_spread (S : Set (Fin u)) (A : Set (Fin m))
    (e : Fin m) (v w : Fin u) (X : Set (Fin u)) :=
  if e ∈ A ∧ v ∈ X ∧ w ∈ S then insert w X else X

def flatDividingSubwalls_aux_round (Γ : Graph (Fin u) (Fin m)) (S : Set (Fin u))
    (A : Set (Fin m)) (X : Set (Fin u)) : ℕ → Set (Fin u)
  | 0 => X
  | j+1 =>
    let Y := flatDividingSubwalls_aux_round Γ S A X j
    if hj : j < m then
      let e := (⟨j,hj⟩ : Fin m)
      flatDividingSubwalls_aux_spread S A e (Γ.head e) (Γ.tail e) (flatDividingSubwalls_aux_spread S A e (Γ.tail e) (Γ.head e) Y)
    else Y

def flatDividingSubwalls_aux_rounds (Γ : Graph (Fin u) (Fin m)) (S : Set (Fin u))
    (A : Set (Fin m)) (X : Set (Fin u)) : ℕ → Set (Fin u)
  | 0 => X
  | k+1 => flatDividingSubwalls_aux_round Γ S A (flatDividingSubwalls_aux_rounds Γ S A X k) m

def flatDividingSubwalls_aux_reached (Γ : Graph (Fin u) (Fin m)) (S : Set (Fin u))
    (A : Set (Fin m)) (X : Set (Fin u)) :=
  {v | ∃ x ∈ X, Γ.reaches S A x v}

private theorem flatDividingSubwalls_aux_spreadInc (S : Set (Fin u)) (A : Set (Fin m))
    (e : Fin m) (v w : Fin u) (X : Set (Fin u)) : X ⊆ flatDividingSubwalls_aux_spread S A e v w X := by
  unfold flatDividingSubwalls_aux_spread
  split
  · exact subset_insert _ _
  exact Subset.rfl

private theorem flatDividingSubwalls_aux_roundMono (Γ : Graph (Fin u) (Fin m)) (S : Set (Fin u))
    (A : Set (Fin m)) (X : Set (Fin u)) : Monotone (flatDividingSubwalls_aux_round Γ S A X) := by
  apply monotone_nat_of_le_succ
  intro j
  rw [flatDividingSubwalls_aux_round]
  dsimp only
  split
  · exact (flatDividingSubwalls_aux_spreadInc _ _ _ _ _ _).trans (flatDividingSubwalls_aux_spreadInc _ _ _ _ _ _)
  exact Subset.rfl

private theorem flatDividingSubwalls_aux_roundInc (Γ : Graph (Fin u) (Fin m)) (S : Set (Fin u))
    (A : Set (Fin m)) (X : Set (Fin u)) (k : ℕ) : X ⊆ flatDividingSubwalls_aux_round Γ S A X k :=
  flatDividingSubwalls_aux_roundMono Γ S A X (Nat.zero_le k)

private theorem flatDividingSubwalls_aux_spreadSafe {e : Fin m} {v w : Fin u} (adj : Γ.joins e v w)
    (sub : Y ⊆ flatDividingSubwalls_aux_reached Γ S A X) : flatDividingSubwalls_aux_spread S A e v w Y ⊆ flatDividingSubwalls_aux_reached Γ S A X := by
  unfold flatDividingSubwalls_aux_spread
  split
  · rename_i h
    obtain ⟨x,hx,a,b,c⟩ := sub h.2.1
    exact insert_subset ⟨x,hx,a,h.2.2,c.tail ⟨b,h.2.2,e,h.1,adj⟩⟩ sub
  exact sub

private theorem flatDividingSubwalls_aux_roundSafe (sub : Y ⊆ flatDividingSubwalls_aux_reached Γ S A X) (k : ℕ) :
    flatDividingSubwalls_aux_round Γ S A Y k ⊆ flatDividingSubwalls_aux_reached Γ S A X := by
  induction k with
  | zero => exact sub
  | succ k ih =>
    rw [flatDividingSubwalls_aux_round]
    dsimp only
    split
    · exact flatDividingSubwalls_aux_spreadSafe (.inr ⟨rfl,rfl⟩) (flatDividingSubwalls_aux_spreadSafe (.inl ⟨rfl,rfl⟩) ih)
    exact ih

private theorem flatDividingSubwalls_aux_roundStep {v w : Fin u} {e : Fin m} (he : e ∈ A)
    (adj : Γ.joins e v w) (hv : v ∈ X) (hw : w ∈ S) : w ∈ flatDividingSubwalls_aux_round Γ S A X m := by
  apply flatDividingSubwalls_aux_roundMono Γ S A X (show e.val+1 ≤ m from e.isLt)
  have mem := flatDividingSubwalls_aux_roundInc Γ S A X e.val hv
  rw [flatDividingSubwalls_aux_round]
  dsimp only
  rw [dif_pos e.isLt]
  rcases adj with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · apply flatDividingSubwalls_aux_spreadInc
    rw [flatDividingSubwalls_aux_spread,if_pos ⟨he,mem,hw⟩]
    exact mem_insert _ _
  rw [flatDividingSubwalls_aux_spread,if_pos ⟨he,flatDividingSubwalls_aux_spreadInc _ _ _ _ _ _ mem,hw⟩]
  exact mem_insert _ _

theorem flatDividingSubwalls_aux_roundsFinal (Γ : Graph (Fin u) (Fin m)) {X S : Set (Fin u)}
    (A : Set (Fin m)) (inside : X ⊆ S) :
    flatDividingSubwalls_aux_rounds Γ S A X u = flatDividingSubwalls_aux_reached Γ S A X := by
  let T := flatDividingSubwalls_aux_rounds Γ S A X
  have safe (k) : T k ⊆ flatDividingSubwalls_aux_reached Γ S A X := by
    induction k with
    | zero => exact fun x hx ↦ ⟨x,hx,inside hx,inside hx,.refl⟩
    | succ _ ih => exact flatDividingSubwalls_aux_roundSafe ih m
  have mono : Monotone T := monotone_nat_of_le_succ fun k ↦ flatDividingSubwalls_aux_roundInc Γ S A (T k) m
  have fixed (k) (eq : T (k+1) = T k) : flatDividingSubwalls_aux_reached Γ S A X ⊆ T k := by
    rintro v ⟨x,hx,_,_,walk⟩
    induction walk with
    | refl => exact mono (Nat.zero_le k) hx
    | tail _ step ih =>
      obtain ⟨hv,hw,e,he,adj⟩ := step
      rw [← eq]
      exact flatDividingSubwalls_aux_roundStep he adj (ih hv) hw
  refine Subset.antisymm (safe u) ?_
  by_cases stop : ∃ k < u, T (k+1) = T k
  · obtain ⟨k,lt,eq⟩ := stop
    exact (fixed k eq).trans (mono lt.le)
  have card (k) (le : k ≤ u) : k ≤ (T k).ncard := by
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      have strict : T k ⊂ T (k+1) := Set.ssubset_iff_subset_ne.mpr
        ⟨mono (Nat.le_succ _),fun e ↦ stop ⟨k,le,e.symm⟩⟩
      exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (by omega)) (Set.ncard_lt_ncard strict))
  have full : T u = univ := Set.eq_of_subset_of_ncard_le (subset_univ _)
    (by simpa using card u le_rfl)
  change _ ⊆ T u
  rw [full]
  exact subset_univ _

end

section

open Set

variable {u m : ℕ} {Γ : Graph (Fin u) (Fin m)}
  {S X : Set (Fin u)} {A : Set (Fin m)} {M w : flatDividingSubwalls_aux_mem} {B : ℕ}

-- The display for a scan has the original endpoint array, a column of
-- allowed edges and a column of vertex states. The latter are 0 for a
-- forbidden vertex, 1 for an unvisited vertex, and 2 for a reached vertex.
def flatDividingSubwalls_aux_stateOf (S X : Set (Fin u)) (v : Fin u) : ℕ :=
  if v ∈ X then 2 else if v ∈ S then 1 else 0

structure flatDividingSubwalls_aux_network (Γ : Graph (Fin u) (Fin m)) (A : Set (Fin m))
    (B : ℕ) (M : flatDividingSubwalls_aux_mem) : Prop where
  one : M 2 = 1
  two : M 13 = 2
  width : M 12 = 5
  start : M 9 = 39
  vertices : M 4 = u
  edges : M 6 = m
  low : 39 + 5*m ≤ M 27
  edgeSpace : M 27 + m ≤ M 26
  room : M 26 + u ≤ B
  tail : ∀ e : Fin m, M (39 + 5*e.val + 2) = (Γ.tail e).val
  head : ∀ e : Fin m, M (39 + 5*e.val + 4) = (Γ.head e).val
  flags : ∀ e : Fin m, M (M 27 + e.val) = if e ∈ A then 1 else 0

structure flatDividingSubwalls_aux_visiting (M : flatDividingSubwalls_aux_mem) (S X : Set (Fin u)) (w : flatDividingSubwalls_aux_mem) : Prop where
  sub : X ⊆ S
  fixed : ∀ j, (j < 28 ∨ 34 < j) → (j < M 26 ∨ M 26 + u ≤ j) → w j = M j
  states : ∀ v : Fin u, w (M 26 + v.val) = flatDividingSubwalls_aux_stateOf S X v

theorem flatDividingSubwalls_aux_network.lo (net : flatDividingSubwalls_aux_network Γ A B M) : 39 ≤ M 26 := by
  have := net.low
  have := net.edgeSpace
  omega

theorem flatDividingSubwalls_aux_visiting.reg (h : flatDividingSubwalls_aux_visiting M S X w) (net : flatDividingSubwalls_aux_network Γ A B M)
    (j : ℕ) (lt : j < 28) : w j = M j :=
  h.fixed j (.inl lt) (.inl (lt.trans_le ((by decide : 28 ≤ 39).trans net.lo)))

private theorem flatDividingSubwalls_aux_visiting.tmp (h : flatDividingSubwalls_aux_visiting M S X w) (net : flatDividingSubwalls_aux_network Γ A B M)
    {j : ℕ} (x : ℕ) (lo : 28 ≤ j) (hi : j ≤ 34) : flatDividingSubwalls_aux_visiting M S X (update w j x) := by
  have := net.lo
  refine ⟨h.sub,?_,?_⟩
  · intro a p q
    rw [Function.update_of_ne (by omega),h.fixed a p q]
  intro v
  rw [Function.update_of_ne (by omega),h.states]

private theorem flatDividingSubwalls_aux_visiting.mark (h : flatDividingSubwalls_aux_visiting M S X w) (v : Fin u) (hv : v ∈ S) :
    flatDividingSubwalls_aux_visiting M S (insert v X) (update w (M 26 + v.val) 2) := by
  refine ⟨insert_subset hv h.sub,?_,?_⟩
  · intro a p q
    rw [Function.update_of_ne (by omega),h.fixed a p q]
  intro y
  by_cases eq : y = v
  · subst y; simp [flatDividingSubwalls_aux_stateOf]
  rw [Function.update_of_ne (fun e ↦ eq (Fin.ext (Nat.add_left_cancel e))),h.states]
  simp [flatDividingSubwalls_aux_stateOf,eq]

private def flatDividingSubwalls_aux_locate (j d : ℕ) (w : flatDividingSubwalls_aux_mem) :=
  let w := update w j (w 12 * w 28)
  let w := update w j (w 9 + w j)
  let w := update w j (w j + w d)
  let w := update w j (w (w j))
  update w j (w 26 + w j)

private theorem flatDividingSubwalls_aux_locateFast (j d : ℕ) : flatDividingSubwalls_aux_fast (flatDividingSubwalls_aux_locate j d) := by
  open flatDividingSubwalls_aux_fast in
    exact ((((times j 12 28).comp (plus j 9 j)).comp (plus j j d)).comp (load j j)).comp (plus j 26 j)

private theorem flatDividingSubwalls_aux_locateSpec (net : flatDividingSubwalls_aux_network Γ A B M) (h : flatDividingSubwalls_aux_visiting M S X w)
    (e : Fin m) (idx : w 28 = e.val) (j d : ℕ) (lo : 30 ≤ j) (hi : j ≤ 31)
    (ne : d ≠ j) (off : 2 ≤ w d) (small : w d ≤ 4) (v : Fin u)
    (read : M (39+5*e.val+w d) = v.val) :
    flatDividingSubwalls_aux_visiting M S X (flatDividingSubwalls_aux_locate j d w) ∧ flatDividingSubwalls_aux_locate j d w j = M 26 + v.val ∧
      ∀ a, a ≠ j → flatDividingSubwalls_aux_locate j d w a = w a := by
  have pos : 28 ≤ j := by omega
  have cap : j ≤ 34 := by omega
  refine ⟨((((h.tmp net _ pos cap).tmp net _ pos cap).tmp net _ pos cap).tmp net _ pos cap).tmp net _ pos cap,?_,?_⟩
  · have low := net.low
    have sep := net.edgeSpace
    have keep := h.fixed (39+5*e.val+w d) (by omega) (by omega)
    simp [flatDividingSubwalls_aux_locate,show 9 ≠ j by omega,show 26 ≠ j by omega,ne,idx,
      h.reg net 12 (by decide),h.reg net 9 (by decide),h.reg net 26 (by decide),
      net.width,net.start,show 39+5*e.val+w d ≠ j by omega,keep,read]
  intro a diff
  simp [flatDividingSubwalls_aux_locate,diff]

private def flatDividingSubwalls_aux_endpoints (w : flatDividingSubwalls_aux_mem) :=
  let w := flatDividingSubwalls_aux_locate 30 13 w
  let w := update w 32 (w 13 + w 13)
  let w := flatDividingSubwalls_aux_locate 31 32 w
  let w := update w 32 (w 27 + w 28)
  update w 32 (w (w 32))

private theorem flatDividingSubwalls_aux_endpointsFast : flatDividingSubwalls_aux_fast flatDividingSubwalls_aux_endpoints := by
  open flatDividingSubwalls_aux_fast in
    exact ((((flatDividingSubwalls_aux_locateFast 30 13).comp (plus 32 13 13)).comp
      (flatDividingSubwalls_aux_locateFast 31 32)).comp (plus 32 27 28)).comp (load 32 32)

private theorem flatDividingSubwalls_aux_endpointsSpec (net : flatDividingSubwalls_aux_network Γ A B M) (h : flatDividingSubwalls_aux_visiting M S X w)
    (e : Fin m) (idx : w 28 = e.val) :
    flatDividingSubwalls_aux_visiting M S X (flatDividingSubwalls_aux_endpoints w) ∧
      flatDividingSubwalls_aux_endpoints w 30 = M 26 + (Γ.tail e).val ∧ flatDividingSubwalls_aux_endpoints w 31 = M 26 + (Γ.head e).val ∧
      flatDividingSubwalls_aux_endpoints w 32 = (if e ∈ A then 1 else 0) ∧
      ∀ j, j ≠ 30 → j ≠ 31 → j ≠ 32 → flatDividingSubwalls_aux_endpoints w j = w j := by
  have two := (h.reg net 13 (by decide)).trans net.two
  obtain ⟨p,x,keep⟩ := flatDividingSubwalls_aux_locateSpec net h e idx 30 13 (by decide) (by decide)
    (by decide) two.ge (by omega) (Γ.tail e) (by rw [two,net.tail])
  let a := flatDividingSubwalls_aux_locate 30 13 w
  let b := update a 32 (a 13+a 13)
  have start : b 28 = e.val := by simp [b,a,keep,idx]
  have four : b 32 = 4 := by simp [b,a,keep,two]
  have f : flatDividingSubwalls_aux_visiting M S X b := p.tmp net _ (by decide) (by decide)
  obtain ⟨q,y,same⟩ := flatDividingSubwalls_aux_locateSpec net f e start 31 32 (by decide) (by decide)
    (by decide) (by omega) four.le (Γ.head e) (by rw [four,net.head])
  let v := flatDividingSubwalls_aux_locate 31 32 b
  have pos : v 27 + v 28 = M 27 + e.val := by
    rw [show v 27 = M 27 from q.reg net _ (by decide),show v 28 = b 28 from same _ (by decide),start]
  have low := net.low
  have sep := net.edgeSpace
  have value : v (M 27 + e.val) = (if e ∈ A then 1 else 0) :=
    (q.fixed _ (by omega) (by omega)).trans (net.flags e)
  let z := update v 32 (v 27 + v 28)
  change flatDividingSubwalls_aux_visiting M S X (update z 32 (z (z 32))) ∧ _
  refine ⟨(q.tmp net _ (j := 32) (by decide) (by decide)).tmp net _ (by decide) (by decide),?_⟩
  change (update z 32 (z (z 32))) 30 = _ ∧ (update z 32 (z (z 32))) 31 = _ ∧
    (update z 32 (z (z 32))) 32 = _ ∧ ∀ j, _ → _ → _ → update z 32 (z (z 32)) j = _
  refine ⟨?_,by simp [z,v,y],?_,?_⟩
  · simp [z,v,same,b,a,x]
  · simp [z,pos,show M 27 + e.val ≠ 32 by omega,value]
  intro j g i k
  simp [z,v,k,same j i,b,a,keep j g]

private def flatDividingSubwalls_aux_passMark (a b : ℕ) (w : flatDividingSubwalls_aux_mem) :=
  let w := update w 33 (w (w a))
  let w := update w 34 (w (w b))
  if w 32 < w 2 then w else
    if w 33 < w 13 then w else
      if w 34 < w 2 then w else update w (w b) (w 13)

private theorem flatDividingSubwalls_aux_passMarkFast (a b : ℕ) : flatDividingSubwalls_aux_fast (flatDividingSubwalls_aux_passMark a b) :=
  ((flatDividingSubwalls_aux_fast.load 33 a).comp (flatDividingSubwalls_aux_fast.load 34 b)).comp
    (flatDividingSubwalls_aux_fast.unless 32 2 (flatDividingSubwalls_aux_fast.unless 33 13 (flatDividingSubwalls_aux_fast.unless 34 2 (flatDividingSubwalls_aux_fast.store b 13))))

private theorem flatDividingSubwalls_aux_passMarkSpec (net : flatDividingSubwalls_aux_network Γ A B M) (h : flatDividingSubwalls_aux_visiting M S X w)
    (bound : flatDividingSubwalls_aux_bound B w) (e : Fin m) (flag : w 32 = if e ∈ A then 1 else 0)
    {a b : ℕ} (hb : b < 33) (v y : Fin u)
    (src : w a = M 26 + v.val) (dst : w b = M 26 + y.val) :
    flatDividingSubwalls_aux_visiting M S (flatDividingSubwalls_aux_spread S A e v y X) (flatDividingSubwalls_aux_passMark a b w) ∧
      flatDividingSubwalls_aux_bound B (flatDividingSubwalls_aux_passMark a b w) ∧ ∀ j < 33, flatDividingSubwalls_aux_passMark a b w j = w j := by
  let s := update w 33 (w (w a))
  let z := update s 34 (s (s b))
  have t : flatDividingSubwalls_aux_visiting M S X s := h.tmp net _ (by decide) (by decide)
  have f : flatDividingSubwalls_aux_visiting M S X z := t.tmp net _ (by decide) (by decide)
  have bs : flatDividingSubwalls_aux_bound B s := ruralDivisions_aux_boundedWrite bound (bound _)
  have bz : flatDividingSubwalls_aux_bound B z := ruralDivisions_aux_boundedWrite bs (bs _)
  have same (j : ℕ) (lt : j < 33) : z j = w j := by
    simp [z,s,lt.ne,show j ≠ 34 by omega]
  have one : z 2 = 1 := (f.reg net _ (by decide)).trans net.one
  have two : z 13 = 2 := (f.reg net _ (by decide)).trans net.two
  have x : z 33 = flatDividingSubwalls_aux_stateOf S X v := by simp [z,s,src,h.states]
  have y' : z 34 = flatDividingSubwalls_aux_stateOf S X y := by
    have pos : s b = M 26 + y.val := by simp [s,hb.ne,dst]
    simp [z,pos,t.states]
  have has : 1 ≤ flatDividingSubwalls_aux_stateOf S X y ↔ y ∈ S := by
    by_cases hy : y ∈ X
    · simp [flatDividingSubwalls_aux_stateOf,hy,h.sub hy]
    by_cases ys : y ∈ S <;> simp [flatDividingSubwalls_aux_stateOf,hy,ys]
  have got : 2 ≤ flatDividingSubwalls_aux_stateOf S X v ↔ v ∈ X := by
    by_cases hv : v ∈ X <;> by_cases vs : v ∈ S <;> simp [flatDividingSubwalls_aux_stateOf,hv,vs]
  have take : flatDividingSubwalls_aux_passMark a b w = if e ∈ A ∧ v ∈ X ∧ y ∈ S then
        update z (M 26 + y.val) 2 else z := by
    change (if z 32 < z 2 then z else if z 33 < z 13 then z else
      if z 34 < z 2 then z else update z (z b) (z 13)) = _
    rw [same 32 (by decide),flag,one,two,x,y',same b hb,dst,← got,← has]
    by_cases he : e ∈ A
    · simp only [he, ↓reduceIte, true_and]
      split_ifs <;> first | rfl | omega
    simp [he]
  rw [take,flatDividingSubwalls_aux_spread]
  split
  · rename_i ok
    have low := net.lo
    exact ⟨f.mark y ok.2.2,ruralDivisions_aux_boundedWrite bz (two ▸ bz 13),fun j hj ↦ by
      rw [Function.update_of_ne (by omega),same j hj]⟩
  exact ⟨f,bz,same⟩

private def flatDividingSubwalls_aux_scanOne (w : flatDividingSubwalls_aux_mem) :=
  let w := flatDividingSubwalls_aux_endpoints w
  let w := flatDividingSubwalls_aux_passMark 30 31 w
  let w := flatDividingSubwalls_aux_passMark 31 30 w
  update w 28 (w 28 + w 2)

private theorem flatDividingSubwalls_aux_scanOneFast : flatDividingSubwalls_aux_fast flatDividingSubwalls_aux_scanOne :=
  ((flatDividingSubwalls_aux_endpointsFast.comp (flatDividingSubwalls_aux_passMarkFast 30 31)).comp (flatDividingSubwalls_aux_passMarkFast 31 30)).comp (flatDividingSubwalls_aux_fast.plus 28 28 2)

private theorem flatDividingSubwalls_aux_scanOneSpec (net : flatDividingSubwalls_aux_network Γ A B M) (h : flatDividingSubwalls_aux_visiting M S X w)
    (bound : flatDividingSubwalls_aux_bound B w) (e : Fin m) (idx : w 28 = e.val) :
    flatDividingSubwalls_aux_visiting M S
      (flatDividingSubwalls_aux_spread S A e (Γ.head e) (Γ.tail e) (flatDividingSubwalls_aux_spread S A e (Γ.tail e) (Γ.head e) X))
      (flatDividingSubwalls_aux_scanOne w) ∧ flatDividingSubwalls_aux_bound B (flatDividingSubwalls_aux_scanOne w) ∧ flatDividingSubwalls_aux_scanOne w 28 = e.val+1 ∧
        flatDividingSubwalls_aux_scanOne w 29 = w 29 := by
  obtain ⟨p,x,y,z,keep⟩ := flatDividingSubwalls_aux_endpointsSpec net h e idx
  have space := net.room
  have low := net.lo
  have b : flatDividingSubwalls_aux_bound B (flatDividingSubwalls_aux_endpoints w) := by
    intro j
    by_cases a : j = 30
    · rw [a,x]; omega
    by_cases i : j = 31
    · rw [i,y]; omega
    by_cases k : j = 32
    · rw [k,z]; split <;> omega
    rw [keep j a i k]; exact bound j
  obtain ⟨q,c,f⟩ := flatDividingSubwalls_aux_passMarkSpec net p b e z (by decide : 31 < 33) _ _ x y
  obtain ⟨t,d,g⟩ := flatDividingSubwalls_aux_passMarkSpec net q c e ((f 32 (by decide)).trans z)
    (by decide : 30 < 33) _ _ ((f 31 (by decide)).trans y) ((f 30 (by decide)).trans x)
  let v := flatDividingSubwalls_aux_passMark 31 30 (flatDividingSubwalls_aux_passMark 30 31 (flatDividingSubwalls_aux_endpoints w))
  have same (j : ℕ) (hj : j < 30) : v j = w j :=
    (g j (by omega)).trans ((f j (by omega)).trans (keep j (by omega) (by omega) (by omega)))
  have nxt : v 28 + v 2 = e.val+1 := by
    rw [same _ (by decide),same _ (by decide),idx,h.reg net _ (by decide),net.one]
  have bm := (h.reg net 6 (by decide)).trans net.edges
  have le : v 28 + v 2 ≤ B := nxt.le.trans (Nat.le_trans e.isLt (by rw [← bm]; exact bound _))
  exact ⟨t.tmp net _ (j := 28) (by decide) (by decide),ruralDivisions_aux_boundedWrite d le,
    by change update v 28 (v 28 + v 2) 28 = _; rw [Function.update_self,nxt],by
      change update v 28 _ 29 = _
      rw [Function.update_of_ne (by decide),same _ (by decide)]⟩

end

theorem flatDividingSubwalls_aux_counted {B x y d n : ℕ} {w : flatDividingSubwalls_aux_mem} {a : flatDividingSubwalls_aux_blockCode}
    {I : ℕ → flatDividingSubwalls_aux_mem → Prop}
    (init : I 0 w)
    (shape : ∀ i ≤ n, ∀ v, I i v → flatDividingSubwalls_aux_bound B v ∧ v x = i ∧ v y = n ∧ v 2 = 1)
    (body : ∀ i < n, ∀ v, I i v → ∃ z, flatDividingSubwalls_aux_runs a B v d z ∧ I (i+1) z) :
    ∃ z, flatDividingSubwalls_aux_runs (flatDividingSubwalls_aux_skip y 2 (flatDividingSubwalls_aux_repeatLT x y a)) B w (n*(d+1)+1) z ∧ I n z := by
  obtain ⟨b,_,len,one⟩ := shape 0 (Nat.zero_le _) w init
  cases n with
  | zero =>
    have skip : w y < w 2 := by omega
    exact ⟨_,ruralDivisions_aux_runs.mono (ruralDivisions_aux_runs.skip b skip) (by omega),init⟩
  | succ k =>
    obtain ⟨z,r,ok⟩ := ruralDivisions_aux_runs.loop (x := x) (y := y) (I := I) k init (fun i hi ↦ body i (by omega))
      (fun _ lt v h ↦ (shape _ (by omega) v h).1)
      (fun i hi v h ↦ by obtain ⟨_,a,b,_⟩ := shape _ (by omega) v h; omega)
      (fun v h ↦ by obtain ⟨_,a,b,_⟩ := shape _ le_rfl v h; omega)
    exact ⟨z,ruralDivisions_aux_runs.enter b (show w 2 ≤ w y by omega) r,ok⟩

private theorem flatDividingSubwalls_aux_roundProgram :
    ∃ (C : flatDividingSubwalls_aux_blockCode) (c d : ℕ), ∀ {u m} {Γ : Graph (Fin u) (Fin m)}
      {B : ℕ} {M w : flatDividingSubwalls_aux_mem} {A : Set (Fin m)} {S X : Set (Fin u)},
      flatDividingSubwalls_aux_network Γ A B M → flatDividingSubwalls_aux_visiting M S X w → flatDividingSubwalls_aux_bound B w → w 29 < u →
      ∃ z, flatDividingSubwalls_aux_runs C (B^d) w (m*(c+1)+3) z ∧ flatDividingSubwalls_aux_bound B z ∧
        flatDividingSubwalls_aux_visiting M S (flatDividingSubwalls_aux_round Γ S A X m) z ∧ z 29 = w 29 + 1 := by
  obtain ⟨C,c,d,run⟩ := flatDividingSubwalls_aux_scanOneFast
  refine ⟨flatDividingSubwalls_aux_seq (flatDividingSubwalls_aux_op (.sub 28 2 2))
    (flatDividingSubwalls_aux_seq (flatDividingSubwalls_aux_skip 6 2 (flatDividingSubwalls_aux_repeatLT 28 6 C)) (flatDividingSubwalls_aux_op (.add 29 29 2))),c,d+1,?_⟩
  intro u m Γ B M w A S X net h b lt
  have room := net.room
  have low := net.lo
  have big : B ≤ B^(d+1) := Nat.le_self_pow (by omega) _
  have cap : B^d ≤ B^(d+1) := Nat.pow_le_pow_right (by omega) (by omega)
  have start := ruralDivisions_aux_runs.write (op := .sub 28 2 2) (j := 28) (b.up big)
    (Nat.zero_le _) (fun _ ↦ by simp [GraphRAM.step])
  let I (j : ℕ) (v : flatDividingSubwalls_aux_mem) := flatDividingSubwalls_aux_bound B v ∧ flatDividingSubwalls_aux_visiting M S (flatDividingSubwalls_aux_round Γ S A X j) v ∧
    v 28 = j ∧ v 29 = w 29
  have init : I 0 (update w 28 0) :=
    ⟨ruralDivisions_aux_boundedWrite b (Nat.zero_le _),h.tmp net _ (by decide) (by decide),by simp,by simp⟩
  have step (j) (hj : j < m) (v) (s : I j v) :
      ∃ z, flatDividingSubwalls_aux_runs C (B^(d+1)) v c z ∧ I (j+1) z := by
    obtain ⟨a,hv,idx,same⟩ := s
    obtain ⟨r,_⟩ := run (by omega) a cap
    obtain ⟨f,q,inc,keep⟩ := flatDividingSubwalls_aux_scanOneSpec net hv a ⟨j,hj⟩ idx
    refine ⟨_,r,q,?_,inc,keep.trans same⟩
    rw [flatDividingSubwalls_aux_round]
    dsimp only
    rw [dif_pos hj]
    exact f
  obtain ⟨z,r,a,hz,_,same⟩ := flatDividingSubwalls_aux_counted (x := 28) (y := 6) init
    (fun _ _ _ s ↦ ⟨s.1.up big,s.2.2.1,(s.2.1.reg net _ (by decide)).trans net.edges,
      (s.2.1.reg net _ (by decide)).trans net.one⟩) step
  have one := (hz.reg net _ (by decide : 2 < 28)).trans net.one
  have le : w 29 + 1 ≤ B := by omega
  have last := ruralDivisions_aux_runs.write (op := .add 29 29 2) (j := 29) (a.up big) (le.trans big)
    (fun _ ↦ by simp [GraphRAM.step,same,one])
  exact ⟨_,ruralDivisions_aux_runs.mono (ruralDivisions_aux_runs.seq start (ruralDivisions_aux_runs.seq r last)) (by omega),ruralDivisions_aux_boundedWrite a le,
    hz.tmp net _ (by decide) (by decide),by simp⟩

-- Reachability needs at most u sweeps, with m edge operations in each.
-- The bound B holds again at the end of each individual edge operation.
theorem flatDividingSubwalls_aux_floodProgram :
    ∃ (C : flatDividingSubwalls_aux_blockCode) (c d : ℕ), ∀ {u m} {Γ : Graph (Fin u) (Fin m)}
      {B : ℕ} {M w : flatDividingSubwalls_aux_mem} {A : Set (Fin m)} {S X : Set (Fin u)},
      flatDividingSubwalls_aux_network Γ A B M → flatDividingSubwalls_aux_visiting M S X w → flatDividingSubwalls_aux_bound B w →
      ∃ z, flatDividingSubwalls_aux_runs C (B^d) w (c*(u+1)*(m+u+1)) z ∧ flatDividingSubwalls_aux_bound B z ∧
        flatDividingSubwalls_aux_visiting M S (flatDividingSubwalls_aux_reached Γ S A X) z := by
  obtain ⟨C,c,d,run⟩ := flatDividingSubwalls_aux_roundProgram
  refine ⟨flatDividingSubwalls_aux_seq (flatDividingSubwalls_aux_op (.sub 29 2 2)) (flatDividingSubwalls_aux_skip 4 2 (flatDividingSubwalls_aux_repeatLT 29 4 C)),c+6,d+1,?_⟩
  intro u m Γ B M w A S X net h b
  have room := net.room
  have low := net.lo
  have big : B ≤ B^(d+1) := Nat.le_self_pow (by omega) _
  have cap : B^d ≤ B^(d+1) := Nat.pow_le_pow_right (by omega) (by omega)
  have start := ruralDivisions_aux_runs.write (op := .sub 29 2 2) (j := 29) (b.up big)
    (Nat.zero_le _) (fun _ ↦ by simp [GraphRAM.step])
  let I (k : ℕ) (v : flatDividingSubwalls_aux_mem) := flatDividingSubwalls_aux_bound B v ∧ flatDividingSubwalls_aux_visiting M S (flatDividingSubwalls_aux_rounds Γ S A X k) v ∧ v 29 = k
  have init : I 0 (update w 29 0) :=
    ⟨ruralDivisions_aux_boundedWrite b (Nat.zero_le _),h.tmp net _ (by decide) (by decide),by simp⟩
  have step (k) (hk : k < u) (v) (s : I k v) :
      ∃ z, flatDividingSubwalls_aux_runs C (B^(d+1)) v (m*(c+1)+3) z ∧ I (k+1) z := by
    obtain ⟨a,hv,idx⟩ := s
    obtain ⟨z,r,q,f,inc⟩ := run net hv a (by omega)
    exact ⟨_,flatDividingSubwalls_aux_more r cap,q,f,by rw [inc,idx]⟩
  obtain ⟨z,r,a,hz,_⟩ := flatDividingSubwalls_aux_counted (x := 29) (y := 4) init
    (fun _ _ _ s ↦ ⟨s.1.up big,s.2.2,(s.2.1.reg net _ (by decide)).trans net.vertices,
      (s.2.1.reg net _ (by decide)).trans net.one⟩) step
  rw [flatDividingSubwalls_aux_roundsFinal Γ A h.sub] at hz
  refine ⟨z,ruralDivisions_aux_runs.mono (ruralDivisions_aux_runs.seq start r) ?_,a,hz⟩
  calc
    _ ≤ u*((c+6)*(m+u+1))+2 := by
      rw [add_comm 1,add_assoc]
      exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (by nlinarith)) _
    _ ≤ (u+1)*((c+6)*(m+u+1)) := by rw [Nat.succ_mul]; nlinarith
    _ = _ := by ring

section

open Set

variable {u m : ℕ} {Γ : Graph (Fin u) (Fin m)}
  {S X Y : Set (Fin u)} {A : Set (Fin m)} {M w : flatDividingSubwalls_aux_mem} {B : ℕ}

def flatDividingSubwalls_aux_maskOf (M : flatDividingSubwalls_aux_mem) (Y : Set (Fin u)) :=
  39 ≤ M 35 ∧ M 35 + u ≤ M 26 ∧ ∀ i : Fin u, M (M 35+i.val) = if i ∈ Y then 1 else 0

private def flatDividingSubwalls_aux_hit (X Y : Set (Fin u)) (k : ℕ) : ℕ :=
  if ∃ i : Fin u, i.val < k ∧ i ∈ X ∧ i ∈ Y then 1 else 0

private theorem flatDividingSubwalls_aux_hitNext (X Y : Set (Fin u)) (i : Fin u) :
    flatDividingSubwalls_aux_hit X Y (i.val+1) = if i ∈ X ∧ i ∈ Y then 1 else flatDividingSubwalls_aux_hit X Y i.val := by
  have iff' : (∃ j : Fin u, j.val < i.val + 1 ∧ j ∈ X ∧ j ∈ Y) ↔
      i ∈ X ∧ i ∈ Y ∨ ∃ j : Fin u, j.val < i.val ∧ j ∈ X ∧ j ∈ Y := by
    constructor
    · rintro ⟨j,lt,h⟩
      rcases (show j.val ≤ i.val by omega).eq_or_lt with eq|less
      · exact .inl (Fin.ext eq ▸ h)
      exact .inr ⟨j,less,h⟩
    rintro (h|⟨j,lt,h⟩)
    · exact ⟨i,by omega,h⟩
    exact ⟨j,by omega,h⟩
  unfold flatDividingSubwalls_aux_hit
  by_cases both : i ∈ X ∧ i ∈ Y <;> simp only [iff',both,true_and,true_or,false_or,↓reduceIte]

private def flatDividingSubwalls_aux_checkSite (w : flatDividingSubwalls_aux_mem) :=
  let w := update w 30 (w 26 + w 28)
  let w := update w 30 (w (w 30))
  let w := update w 31 (w 35 + w 28)
  let w := update w 31 (w (w 31))
  let w := if w 30 < w 13 then w else if w 31 < w 2 then w else update w 29 (w 2 * w 2)
  update w 28 (w 28 + w 2)

private theorem flatDividingSubwalls_aux_checkSiteFast : flatDividingSubwalls_aux_fast flatDividingSubwalls_aux_checkSite := by
  open flatDividingSubwalls_aux_fast in
    exact (((((plus 30 26 28).comp (load 30 30)).comp (plus 31 35 28)).comp (load 31 31)).comp
      (flatDividingSubwalls_aux_fast.unless 30 13 (flatDividingSubwalls_aux_fast.unless 31 2 (times 29 2 2)))).comp (plus 28 28 2)

private theorem flatDividingSubwalls_aux_checkSiteSpec (net : flatDividingSubwalls_aux_network Γ A B M) (mask : flatDividingSubwalls_aux_maskOf M Y)
    (h : flatDividingSubwalls_aux_visiting M S X w) (bound : flatDividingSubwalls_aux_bound B w) (i : Fin u) (idx : w 28 = i.val)
    (flag : w 29 = flatDividingSubwalls_aux_hit X Y i.val) :
    flatDividingSubwalls_aux_bound B (flatDividingSubwalls_aux_checkSite w) ∧ flatDividingSubwalls_aux_visiting M S X (flatDividingSubwalls_aux_checkSite w) ∧
      flatDividingSubwalls_aux_checkSite w 28 = i.val+1 ∧ flatDividingSubwalls_aux_checkSite w 29 = flatDividingSubwalls_aux_hit X Y (i.val+1) := by
  obtain ⟨lo,hi,read⟩ := mask
  have room := net.room
  have big := net.lo
  have base := h.reg net 26 (by decide)
  have addr := h.fixed 35 (by decide) (by omega)
  have valY := (h.fixed (M 35+i.val) (by omega) (by omega)).trans (read i)
  let a := update w 30 (w 26 + w 28)
  let b := update a 30 (a (a 30))
  let c := update b 31 (b 35 + b 28)
  let d := update c 31 (c (c 31))
  have hv : flatDividingSubwalls_aux_visiting M S X d :=
    (((h.tmp net _ (j := 30) (by decide) (by decide)).tmp net _ (j := 30)
      (by decide) (by decide)).tmp net _ (j := 31) (by decide) (by decide)).tmp net _
        (by decide) (by decide)
  have ba : flatDividingSubwalls_aux_bound B a := ruralDivisions_aux_boundedWrite bound (by omega)
  have bb : flatDividingSubwalls_aux_bound B b := ruralDivisions_aux_boundedWrite ba (ba _)
  have bc : flatDividingSubwalls_aux_bound B c := ruralDivisions_aux_boundedWrite bb (by simp [b,a,idx,addr]; omega)
  have bd : flatDividingSubwalls_aux_bound B d := ruralDivisions_aux_boundedWrite bc (bc _)
  have s : d 30 = flatDividingSubwalls_aux_stateOf S X i := by
    simp [d,c,b,a,base,idx,show M 26+i.val ≠ 30 by omega,h.states]
  have t : d 31 = if i ∈ Y then 1 else 0 := by
    simp [d,c,b,a,addr,idx,show M 35+i.val ≠ 30 by omega,show M 35+i.val ≠ 31 by omega,valY]
  have one := (hv.reg net 2 (by decide)).trans net.one
  have two := (hv.reg net 13 (by decide)).trans net.two
  have pos : d 28 = i.val := by simp [d,c,b,a,idx]
  have old : d 29 = flatDividingSubwalls_aux_hit X Y i.val := by simp [d,c,b,a,flag]
  have got : flatDividingSubwalls_aux_stateOf S X i < 2 ↔ i ∉ X := by
    by_cases hx : i ∈ X <;> by_cases hs : i ∈ S <;> simp [flatDividingSubwalls_aux_stateOf,hx,hs]
  let v := if d 30 < d 13 then d else if d 31 < d 2 then d else update d 29 (d 2*d 2)
  have changeFlag : v = if i ∈ X ∧ i ∈ Y then update d 29 1 else d := by
    dsimp only [v]
    rw [s,t,two,one]
    simp only [got]
    by_cases hx : i ∈ X <;> by_cases hy : i ∈ Y <;> simp [hx,hy]
  have app : flatDividingSubwalls_aux_bound B v ∧ flatDividingSubwalls_aux_visiting M S X v ∧ v 28 = i.val ∧
      v 29 = flatDividingSubwalls_aux_hit X Y (i.val+1) := by
    rw [changeFlag,flatDividingSubwalls_aux_hitNext]
    split
    · exact ⟨ruralDivisions_aux_boundedWrite bd (by omega),hv.tmp net _ (by decide) (by decide),by simp [pos],by simp⟩
    exact ⟨bd,hv,pos,old⟩
  obtain ⟨bv,hv',j,f⟩ := app
  have unit := (hv'.reg net 2 (by decide)).trans net.one
  have last : v 28 + v 2 = i.val+1 := by rw [j,unit]
  exact ⟨ruralDivisions_aux_boundedWrite bv (show v 28 + v 2 ≤ B by omega),
    hv'.tmp net _ (j := 28) (by decide) (by decide),
    by change update v 28 (v 28 + v 2) 28 = _; rw [Function.update_self,last],
    by change update v 28 (v 28 + v 2) 29 = _; rw [Function.update_of_ne (by decide),f]⟩

end

private theorem flatDividingSubwalls_aux_checkProgram :
    ∃ (C : flatDividingSubwalls_aux_blockCode) (c d : ℕ), ∀ {u m} {Γ : Graph (Fin u) (Fin m)}
      {B : ℕ} {M w : flatDividingSubwalls_aux_mem} {A : Set (Fin m)} {S X Y : Set (Fin u)},
      flatDividingSubwalls_aux_network Γ A B M → flatDividingSubwalls_aux_visiting M S X w → flatDividingSubwalls_aux_bound B w → flatDividingSubwalls_aux_maskOf M Y →
      ∃ z, flatDividingSubwalls_aux_runs C (B^d) w (c*(u+1)) z ∧ flatDividingSubwalls_aux_bound B z ∧
        flatDividingSubwalls_aux_visiting M S X z ∧ (z 29 = 0 ↔ Disjoint X Y) := by
  obtain ⟨C,c,d,run⟩ := flatDividingSubwalls_aux_checkSiteFast
  refine ⟨flatDividingSubwalls_aux_seq (flatDividingSubwalls_aux_op (.sub 28 2 2)) (flatDividingSubwalls_aux_seq (flatDividingSubwalls_aux_op (.sub 29 2 2))
    (flatDividingSubwalls_aux_skip 4 2 (flatDividingSubwalls_aux_repeatLT 28 4 C))),c+3,d+1,?_⟩
  intro u m Γ B M w A S X Y net h b mask
  have room := net.room
  have low := net.lo
  have big : B ≤ B^(d+1) := Nat.le_self_pow (by omega) _
  have cap : B^d ≤ B^(d+1) := Nat.pow_le_pow_right (by omega) (by omega)
  have start := ruralDivisions_aux_runs.write (op := .sub 28 2 2) (j := 28) (b.up big)
    (Nat.zero_le _) (fun _ ↦ by simp [GraphRAM.step])
  have bv : flatDividingSubwalls_aux_bound B (update w 28 0) := ruralDivisions_aux_boundedWrite b (Nat.zero_le _)
  have reset := ruralDivisions_aux_runs.write (op := .sub 29 2 2) (j := 29) (bv.up big)
    (Nat.zero_le _) (fun _ ↦ by simp [GraphRAM.step])
  let I (j : ℕ) (v : flatDividingSubwalls_aux_mem) := flatDividingSubwalls_aux_bound B v ∧ flatDividingSubwalls_aux_visiting M S X v ∧
    v 28 = j ∧ v 29 = flatDividingSubwalls_aux_hit X Y j
  have init : I 0 (update (update w 28 0) 29 0) :=
    ⟨ruralDivisions_aux_boundedWrite bv (Nat.zero_le _),(h.tmp net _ (j := 28) (by decide) (by decide)).tmp net _
      (by decide) (by decide),by simp,by simp [flatDividingSubwalls_aux_hit]⟩
  have step (j) (hj : j < u) (v) (s : I j v) :
      ∃ z, flatDividingSubwalls_aux_runs C (B^(d+1)) v c z ∧ I (j+1) z := by
    obtain ⟨a,hv,idx,flag⟩ := s
    exact ⟨_,(run (by omega) a cap).1,flatDividingSubwalls_aux_checkSiteSpec net mask hv a ⟨j,hj⟩ idx flag⟩
  obtain ⟨z,r,a,hz,_,same⟩ := flatDividingSubwalls_aux_counted (x := 28) (y := 4) init
    (fun _ _ _ s ↦ ⟨s.1.up big,s.2.2.1,(s.2.1.reg net _ (by decide)).trans net.vertices,
      (s.2.1.reg net _ (by decide)).trans net.one⟩) step
  refine ⟨z,ruralDivisions_aux_runs.mono (ruralDivisions_aux_runs.seq start (ruralDivisions_aux_runs.seq reset r)) (by nlinarith),a,hz,?_⟩
  rw [same,Set.disjoint_iff_inter_eq_empty]
  unfold flatDividingSubwalls_aux_hit
  split
  · rename_i hit
    obtain ⟨i,_,x,y⟩ := hit
    simp [Set.nonempty_iff_ne_empty.mp (show (X ∩ Y).Nonempty from ⟨i,x,y⟩)]
  rename_i miss
  exact iff_of_true rfl (Set.eq_empty_of_forall_notMem fun i xy ↦ miss ⟨i,i.isLt,xy⟩)

section

variable {i : flatDividingSubwalls_aux_inp r} {M w : flatDividingSubwalls_aux_mem}

theorem flatDividingSubwalls_aux_loaded.network (h : flatDividingSubwalls_aux_loaded i M)
    {A : Set (Fin i.m)} (lo : flatDividingSubwalls_aux_origin i ≤ M 27) (gap : M 27 + i.m ≤ M 26)
    (flags : ∀ e : Fin i.m, M (M 27+e.val) = if e ∈ A then 1 else 0)
    {B : ℕ} (room : M 26+i.u ≤ B) : flatDividingSubwalls_aux_network i.G A B M := by
  refine ⟨h.unit,h.stride .steps,h.stride .edges,h.addr .edges,h.size .vertices,h.size .edges,
    by unfold flatDividingSubwalls_aux_origin at lo; omega,gap,room,?_,?_,flags⟩
  · intro e
    have a := flatDividingSubwalls_aux_field h .edges false e.val (.inr rfl)
    simpa [flatDividingSubwalls_aux_port.len,e.isLt,flatDividingSubwalls_aux_port.row,flatDividingSubwalls_aux_port.addr,flatDividingSubwalls_aux_offset,
      flatDividingSubwalls_aux_port.stride,add_assoc] using a
  intro e
  have a := flatDividingSubwalls_aux_field h .edges true e.val (.inl (by intro e; cases e))
  simpa [flatDividingSubwalls_aux_port.len,e.isLt,flatDividingSubwalls_aux_port.row,flatDividingSubwalls_aux_port.addr,flatDividingSubwalls_aux_offset,
    flatDividingSubwalls_aux_port.stride,add_assoc] using a

end

section

-- Append the contents of a fixed list of registers to an array. Register
-- 29 points to the next blank word and register 2 contains the index unit.
private def flatDividingSubwalls_aux_stream : List ℕ → flatDividingSubwalls_aux_mem → flatDividingSubwalls_aux_mem
  | [], M => M
  | j :: js, M =>
    let w := update M (M 29) (M j)
    flatDividingSubwalls_aux_stream js (update w 29 (w 29 + w 2))

private theorem flatDividingSubwalls_aux_streamFast (js : List ℕ) : flatDividingSubwalls_aux_fast (flatDividingSubwalls_aux_stream js) := by
  induction js with
  | nil => exact flatDividingSubwalls_aux_fast.idle
  | cons j _ ih => exact ((flatDividingSubwalls_aux_fast.store 29 j).comp (flatDividingSubwalls_aux_fast.plus 29 29 2)).comp ih

private structure flatDividingSubwalls_aux_written (M w : flatDividingSubwalls_aux_mem) (l : List ℕ) : Prop where
  pos : w 29 = M 29 + l.length
  keep : ∀ j, j ≠ 29 → (j < M 29 ∨ M 29 + l.length ≤ j) → w j = M j
  cells : ∀ i : Fin l.length, w (M 29+i.val) = l.get i

private theorem flatDividingSubwalls_aux_streamWrite (js : List ℕ) (M : flatDividingSubwalls_aux_mem) (one : M 2 = 1)
    (room : 38 < M 29) (valid : ∀ j ∈ js, j ≤ 38 ∧ j ≠ 29) :
    flatDividingSubwalls_aux_written M (flatDividingSubwalls_aux_stream js M) (js.map M) := by
  induction js generalizing M with
  | nil => exact ⟨rfl,fun _ _ _ ↦ rfl,fun i ↦ Fin.elim0 i⟩
  | cons j js ih =>
    let w := update M (M 29) (M j)
    let v := update w 29 (w 29+w 2)
    have next : v 29 = M 29+1 := by
      simp [v,w,show 29 ≠ M 29 by omega,show 2 ≠ M 29 by omega,one]
    have unit : v 2 = 1 := by simp [v,w,show 2 ≠ M 29 by omega,one]
    have a := ih v unit (by omega) (fun x hx ↦ valid _ (.tail j hx))
    have eq : js.map v = js.map M := by
      apply List.map_congr_left
      intro x hx
      obtain ⟨s,k⟩ := valid x (.tail j hx)
      simp [v,w,k,show x ≠ M 29 by omega]
    rw [eq] at a
    rw [List.map_cons,flatDividingSubwalls_aux_stream]
    change flatDividingSubwalls_aux_written M (flatDividingSubwalls_aux_stream js v) (M j :: js.map M)
    refine ⟨by rw [a.pos,next,List.length_cons]; omega,?_,?_⟩
    · intro x k z
      rw [List.length_cons] at z
      rw [a.keep x k (by omega)]
      simp [v,w,k,show x ≠ M 29 by omega]
    intro i
    refine Fin.cases ?_ (fun i ↦ ?_) i
    · simp only [Fin.val_zero,Nat.add_zero]
      rw [a.keep _ (by omega) (by omega)]
      simp [v,w,show M 29 ≠ 29 by omega]
    rw [Fin.val_succ,show M 29+(i.val+1) = v 29+i.val by omega]
    exact a.cells i

private theorem flatDividingSubwalls_aux_written.bound {B : ℕ} {M w : flatDividingSubwalls_aux_mem} {l : List ℕ}
    (h : flatDividingSubwalls_aux_written M w l) (b : flatDividingSubwalls_aux_bound B M) (endLe : M 29+l.length ≤ B)
    (small : ∀ x ∈ l, x ≤ B) : flatDividingSubwalls_aux_bound B w := by
  intro j
  by_cases key : j = 29
  · rw [key,h.pos]; exact endLe
  by_cases off : j < M 29 ∨ M 29+l.length ≤ j
  · rw [h.keep j key off]; exact b _
  let i : Fin l.length := ⟨j-M 29,by omega⟩
  have same : j = M 29+i.val := by dsimp [i]; omega
  rw [same,h.cells]
  exact small _ (List.get_mem _ _)

end

private theorem flatDividingSubwalls_aux_finish {y : flatDividingSubwalls_aux_inp r → Value} {p t h : ℕ} (build : flatDividingSubwalls_aux_can y)
    (ok : ∀ i, flatAnswer i.H p t h (y i)) :
    ∃ (q : Program) (code : List GraphRAM.Instruction) (c d e : ℕ),
      ∀ {u m : ℕ} {Γ : Graph (Fin u) (Fin m)}
      (H : Wall Γ (r+1)), fullWall H →
        graphRun q code c d e u m
          (.pair (graphCode Γ) (wallCode H)) (flatAnswer H p t h) := by
  suffices cert : flatDividingSubwalls_aux_graphRun r y by
    obtain ⟨q,code,c,d,e,run⟩ := cert
    refine ⟨q,code,c,d,e,?_⟩
    intro u m Γ H full
    let i : flatDividingSubwalls_aux_inp r := ⟨u,m,Γ,H,full⟩
    obtain ⟨a,_,exec,calls,time,bits,ops,ram,rfl⟩ := run i
    exact ⟨a,_,exec,calls,time,bits,ops,ram,ok i⟩
  -- The fixed-size construction must start from the projected index unit.
  obtain ⟨_,q,c,_,_,run⟩ := build
  refine flatDividingSubwalls_aux_unrolledRun (flatDividingSubwalls_aux_unroll c q flatDividingSubwalls_aux_initial) ?_ (fun i ↦ flatDividingSubwalls_aux_outShape (ok i))
  intro i
  obtain ⟨_,_,k,le,exec⟩ := run i
  rw [← flatDividingSubwalls_aux_initialVal i] at exec
  exact flatDividingSubwalls_aux_soundness i c q flatDividingSubwalls_aux_initial exec le

end

section

open Set

def flatDividingSubwalls_aux_sorted {u} (s : Set (Fin u)) := s.toFinset.sort (· ≤ ·)

theorem flatDividingSubwalls_aux_scode {u} (s : Set (Fin u)) (l : List (Fin u)) (h : flatDividingSubwalls_aux_sorted s = l) :
    setCode s = .vec l.length fun i ↦ .idx (l.get i).val := by
  subst l
  rfl

private def flatDividingSubwalls_aux_stepsOf (a : flatDividingSubwalls_aux_inp r) := flatDividingSubwalls_aux_sorted a.H.steps

private theorem flatDividingSubwalls_aux_nonempty (a : flatDividingSubwalls_aux_inp r) : 0 < (flatDividingSubwalls_aux_stepsOf a).length := by
  have hr := a.full.1
  let i : Point (r+1) := ⟨(2,1),by simp; split <;> omega⟩
  let j : Point (r+1) := ⟨(3,1),by simp; split <;> omega⟩
  let f : WallEdge (r+1) := ⟨(i,j),.inl rfl⟩
  let g : ↥(a.H.omittedᶜ) := ⟨f,by rw [a.full.2.2]; simp⟩
  have len : 0 < (a.H.route g).len := by
    by_contra! h
    have eq : (0 : Fin ((a.H.route g).len + 1)) = Fin.last _ := Fin.ext (by simp; omega)
    have he : a.H.vertex i = a.H.vertex j := (a.H.ends g).1.symm.trans
      ((congrArg (a.H.route g).v eq).trans (a.H.ends g).2)
    have e : i = j := a.H.vertex.injective he
    exact (by decide : (2,1) ≠ ((3,1) : ℕ × ℕ)) (congrArg Subtype.val e)
  have mem : (a.H.route g).e ⟨0,len⟩ ∈ a.H.steps := mem_iUnion.mpr ⟨g,mem_range_self _⟩
  simp only [flatDividingSubwalls_aux_stepsOf,flatDividingSubwalls_aux_sorted,Finset.length_sort]
  exact Finset.card_pos.mpr ⟨_,Set.mem_toFinset.mpr mem⟩

def flatDividingSubwalls_aux_edge (a : flatDividingSubwalls_aux_inp r) : Fin a.m := (flatDividingSubwalls_aux_stepsOf a).get ⟨0,flatDividingSubwalls_aux_nonempty a⟩

private theorem flatDividingSubwalls_aux_notLoop (a : flatDividingSubwalls_aux_inp r) : a.G.tail (flatDividingSubwalls_aux_edge a) ≠ a.G.head (flatDividingSubwalls_aux_edge a) := by
  have mem : flatDividingSubwalls_aux_edge a ∈ a.H.steps := by
    have h : flatDividingSubwalls_aux_edge a ∈ flatDividingSubwalls_aux_stepsOf a := List.get_mem _ _
    simpa [flatDividingSubwalls_aux_stepsOf,flatDividingSubwalls_aux_sorted] using h
  obtain ⟨f,hf⟩ := mem_iUnion.mp mem
  obtain ⟨i,hi⟩ := hf
  rw [← hi]
  intro eq
  have ne : (a.H.route f).v i.castSucc ≠ (a.H.route f).v i.succ :=
    (a.H.route f).v.injective.ne (by simp [Fin.ext_iff])
  rcases (a.H.route f).step i with ⟨x,y⟩|⟨x,y⟩
  · exact ne (x.symm.trans (eq.trans y))
  exact ne (y.symm.trans (eq.symm.trans x))

private theorem flatDividingSubwalls_aux_lookup : flatDividingSubwalls_aux_can (r := r) (fun a ↦ .idx (flatDividingSubwalls_aux_edge a).val) := by
  have inp : flatDividingSubwalls_aux_can (r := r) (fun a ↦ .pair (graphCode a.G) (wallCode a.H)) := flatDividingSubwalls_aux_payload
  have code : flatDividingSubwalls_aux_can (r := r) (fun a ↦ setCode a.H.steps) := by
    refine flatDividingSubwalls_aux_apply .fst (flatDividingSubwalls_aux_takeRight inp) (fun _ ↦ rfl) ?_
    intro a
    unfold wallCode
    rw [Value.words]
    exact Nat.le_add_right _ _ |>.trans (Nat.le_add_right _ _)
  refine flatDividingSubwalls_aux_first (k := fun a : flatDividingSubwalls_aux_inp r ↦ (flatDividingSubwalls_aux_stepsOf a).length)
    (v := fun a i ↦ .idx ((flatDividingSubwalls_aux_stepsOf a).get i).val) ?_ flatDividingSubwalls_aux_zero flatDividingSubwalls_aux_nonempty
  have same : (fun a : flatDividingSubwalls_aux_inp r ↦ setCode a.H.steps) =
      fun a ↦ Value.vec (flatDividingSubwalls_aux_stepsOf a).length fun i ↦ .idx ((flatDividingSubwalls_aux_stepsOf a).get i).val :=
    funext fun a ↦ flatDividingSubwalls_aux_scode _ _ rfl
  rw [← same]
  exact code

private theorem flatDividingSubwalls_aux_ends : flatDividingSubwalls_aux_can (r := r) (fun a ↦
    .pair (.idx (a.G.tail (flatDividingSubwalls_aux_edge a)).val) (.idx (a.G.head (flatDividingSubwalls_aux_edge a)).val)) := by
  have inp : flatDividingSubwalls_aux_can (r := r) (fun a ↦ .pair (graphCode a.G) (wallCode a.H)) := flatDividingSubwalls_aux_payload
  have edges : flatDividingSubwalls_aux_can (r := r) (fun a ↦ .vec a.m fun e ↦
      .pair (.idx (a.G.tail e).val) (.idx (a.G.head e).val)) :=
    flatDividingSubwalls_aux_takeRight (y := fun a : flatDividingSubwalls_aux_inp r ↦ .idx a.u) (z := fun a ↦ .vec a.m fun e ↦
      .pair (.idx (a.G.tail e).val) (.idx (a.G.head e).val)) (flatDividingSubwalls_aux_takeLeft inp)
  exact flatDividingSubwalls_aux_get (k := fun a : flatDividingSubwalls_aux_inp r ↦ a.m) (j := flatDividingSubwalls_aux_edge)
    (v := fun a e ↦ .pair (.idx (a.G.tail e).val) (.idx (a.G.head e).val)) edges flatDividingSubwalls_aux_lookup

theorem flatDividingSubwalls_aux_single {u : ℕ} (v : Fin u) :
    setCode {v} = .vec 1 (fun _ ↦ .idx v.val) := by
  rw [flatDividingSubwalls_aux_scode {v} [v] (by simp [flatDividingSubwalls_aux_sorted])]
  have same : (fun i : Fin 1 ↦ Value.idx ([v].get i).val) = (fun _ ↦ .idx v.val) := by
    funext i
    fin_cases i
    rfl
  exact congrArg (Value.vec 1) same

private theorem flatDividingSubwalls_aux_empty {u : ℕ} :
    setCode (∅ : Set (Fin u)) = .vec 0 (fun _ ↦ .idx 0) := by
  have uniq (f g : Fin 0 → Value) : f = g := funext fun i ↦ Fin.elim0 i
  rw [flatDividingSubwalls_aux_scode (∅ : Set (Fin u)) [] (by simp [flatDividingSubwalls_aux_sorted])]
  exact congrArg (Value.vec 0) (uniq (fun i ↦ .idx (([] : List (Fin u)).get i).val) _)

private theorem flatDividingSubwalls_aux_pairResult (a : flatDividingSubwalls_aux_inp r) (t h : ℕ) :
    flatAnswer a.H 2 t h (.pair (.bit true) (.vec 2 (fun i ↦ if i.val = 0 then
      .vec 1 (fun _ ↦ .idx (a.G.tail (flatDividingSubwalls_aux_edge a)).val)
      else .vec 1 (fun _ ↦ .idx (a.G.head (flatDividingSubwalls_aux_edge a)).val)))) := by
  let v (i : Fin 2) := if i.val = 0 then a.G.tail (flatDividingSubwalls_aux_edge a) else a.G.head (flatDividingSubwalls_aux_edge a)
  have inj : Injective v := by
    intro i j
    have ne := flatDividingSubwalls_aux_notLoop a
    fin_cases i <;> fin_cases j <;> simp [v,ne,ne.symm]
  refine .inl ⟨fun i ↦ {v i},⟨?_,?_,?_⟩,?_⟩
  · intro i j h
    exact disjoint_singleton.mpr (inj.ne h)
  · intro i
    refine ⟨singleton_nonempty _,?_⟩
    rintro x (rfl : x = v i) y (rfl : y = v i)
    exact ⟨rfl,rfl,.refl⟩
  · rintro ⟨⟨i,j⟩,lt⟩
    change i < j at lt
    have hi : i = 0 := Fin.ext (by simp; omega)
    have hj : j = 1 := Fin.ext (by simp; omega)
    subst i j
    exact ⟨flatDividingSubwalls_aux_edge a,_,_,rfl,rfl,.inl ⟨rfl,rfl⟩⟩
  congr 2
  funext i
  rw [flatDividingSubwalls_aux_single]
  unfold v
  split <;> rfl

end

section

open Set

theorem flatDividingSubwalls_aux_base (p t h r : ℕ) (small : p ≤ 2 ∨ t = 0) :
    ∃ (q : Program) (code : List GraphRAM.Instruction) (c d e : ℕ),
      ∀ {u m : ℕ} {Γ : Graph (Fin u) (Fin m)}
      (H : Wall Γ (r+1)), fullWall H →
        graphRun q code c d e u m
          (.pair (graphCode Γ) (wallCode H)) (flatAnswer H p t h) := by
  have empty : flatDividingSubwalls_aux_can (r := r) (fun _ ↦ .vec 0 fun _ ↦ .idx 0) :=
    flatDividingSubwalls_aux_repeat flatDividingSubwalls_aux_inputWords flatDividingSubwalls_aux_zero flatDividingSubwalls_aux_zero
  have left : flatDividingSubwalls_aux_can (r := r) (fun a ↦ .vec 1 fun _ ↦ .idx (a.G.tail (flatDividingSubwalls_aux_edge a)).val) :=
    flatDividingSubwalls_aux_repeat flatDividingSubwalls_aux_inputWords flatDividingSubwalls_aux_one (flatDividingSubwalls_aux_takeLeft flatDividingSubwalls_aux_ends)
  have uniq (f g : Fin 0 → Value) : f = g := funext fun i ↦ Fin.elim0 i
  by_cases low : p ≤ 2
  · interval_cases p
    · apply flatDividingSubwalls_aux_finish (flatDividingSubwalls_aux_pair flatDividingSubwalls_aux_true empty)
      intro a
      refine .inl ⟨fun _ ↦ ∅,⟨fun i ↦ Fin.elim0 i,fun i ↦ Fin.elim0 i,
        fun e ↦ Fin.elim0 e.val.1⟩,?_⟩
      exact congrArg (Value.pair (.bit true)) (congrArg (Value.vec 0) (uniq _ _))
    · apply flatDividingSubwalls_aux_finish (flatDividingSubwalls_aux_pair flatDividingSubwalls_aux_true (flatDividingSubwalls_aux_repeat flatDividingSubwalls_aux_inputWords flatDividingSubwalls_aux_one left))
      intro a
      let v := a.G.tail (flatDividingSubwalls_aux_edge a)
      refine .inl ⟨fun _ ↦ {v},⟨fun i j ne ↦ (ne (Subsingleton.elim i j)).elim,?_,?_⟩,?_⟩
      · intro i
        refine ⟨singleton_nonempty _,?_⟩
        rintro x (rfl : x = v) y (rfl : y = v)
        exact ⟨rfl,rfl,.refl⟩
      · intro e
        exact (e.property.ne (Subsingleton.elim _ _)).elim
      simp only [flatDividingSubwalls_aux_single,v]
    have right : flatDividingSubwalls_aux_can (r := r) (fun a ↦ .vec 1 fun _ ↦ .idx (a.G.head (flatDividingSubwalls_aux_edge a)).val) :=
      flatDividingSubwalls_aux_repeat flatDividingSubwalls_aux_inputWords flatDividingSubwalls_aux_one (flatDividingSubwalls_aux_takeRight flatDividingSubwalls_aux_ends)
    exact flatDividingSubwalls_aux_finish (flatDividingSubwalls_aux_pair flatDividingSubwalls_aux_true (flatDividingSubwalls_aux_two flatDividingSubwalls_aux_inputWords flatDividingSubwalls_aux_one left right))
      (fun a ↦ flatDividingSubwalls_aux_pairResult a t h)
  obtain rfl := small.resolve_left low
  have no : flatDividingSubwalls_aux_can (r := r) (fun _ ↦ .bit false) :=
    flatDividingSubwalls_aux_apply .not flatDividingSubwalls_aux_true (fun _ ↦ rfl) (fun _ ↦ le_rfl)
  apply flatDividingSubwalls_aux_finish (flatDividingSubwalls_aux_pair no (flatDividingSubwalls_aux_pair empty empty))
  intro a
  refine .inr ⟨∅,fun i ↦ Fin.elim0 i,⟨?_,fun i ↦ Fin.elim0 i,fun i ↦ Fin.elim0 i⟩,?_⟩
  · rw [ncard_empty]
    exact Nat.choose_pos (by omega)
  rw [flatDividingSubwalls_aux_empty]
  exact congrArg (Value.pair (.bit false)) (congrArg (Value.pair _) (congrArg (Value.vec 0) (uniq _ _)))

end

section

open Set

variable {H : Wall G r} {W : Wall G (h+1)} {A : Set E} {x y : U}

-- Graph Minors XIII (9.5). At an interior point every incident wall
-- edge is inherited by the translate, including subdivision edges.
private theorem flatDividingSubwalls_aux_pull {a b : ℕ} (ha : Even a) (hb : Even b)
    (p : Point (h+1)) (inside : 2 < p.val.1 ∧ p.val.1+1 < 2*(h+1) ∧
      1 < p.val.2 ∧ p.val.2 < h+1)
    (f : WallEdge r) (hit : f.val.1.val = (p.val.1+a,p.val.2+b) ∨
      f.val.2.val = (p.val.1+a,p.val.2+b)) :
    ∃ e : WallEdge (h+1), f.val.1.val = (e.val.1.val.1+a,e.val.1.val.2+b) ∧
      f.val.2.val = (e.val.2.val.1+a,e.val.2.val.2+b) := by
  have near (q : Point r) (eq : q = f.val.1 ∨ q = f.val.2) :
      ∃ z : Point (h+1), q.val = (z.val.1+a,z.val.2+b) := by
    have adj := f.property
    have bounds : a+2 ≤ q.val.1 ∧ q.val.1 < a+2*(h+1) ∧
        b+1 ≤ q.val.2 ∧ q.val.2 ≤ b+(h+1) := by
      simp only [Prod.ext_iff] at adj hit
      rcases eq with rfl|rfl <;> omega
    have valid : 1 ≤ q.val.1-a ∧ q.val.1-a ≤ 2*(h+1) ∧ 1 ≤ q.val.2-b ∧
        q.val.2-b ≤ h+1 ∧ (q.val.1-a,q.val.2-b) ≠ (1,1) ∧
        (q.val.1-a,q.val.2-b) ≠ (if Even (h+1) then 1 else 2*(h+1),h+1) := by
      have endcol : (if Even (h+1) then 1 else 2*(h+1)) = 1 ∨
          (if Even (h+1) then 1 else 2*(h+1)) = 2*(h+1) :=
        (ite_eq_or_eq _ _ _)
      refine ⟨by omega,by omega,by omega,by omega,fun e ↦ ?_,fun e ↦ ?_⟩ <;>
        have := congrArg Prod.fst e <;> dsimp only at this <;> omega
    exact ⟨⟨(q.val.1-a,q.val.2-b),valid⟩,Prod.ext (by dsimp; omega) (by dsimp; omega)⟩
  obtain ⟨z,hz⟩ := near _ (.inl rfl)
  obtain ⟨w,hw⟩ := near _ (.inr rfl)
  refine ⟨⟨(z,w),?_⟩,hz,hw⟩
  have adj := f.property
  simp only [Prod.ext_iff,Nat.even_iff,Nat.odd_iff] at ha hb adj hz hw ⊢
  omega

private theorem flatDividingSubwalls_aux_rim (H : Wall G r) : H.rim ⊆ H.vertices := by
  rintro x (⟨p,_,rfl⟩|⟨e,he,_⟩)
  · exact .inl ⟨p,rfl⟩
  exact .inr (mem_iUnion.mpr ⟨e,he⟩)

theorem flatDividingSubwalls_aux_incl (sub : subwall H W) : W.vertices ⊆ H.vertices := by
  obtain ⟨_,a,b,_,_,_,_,vert,route⟩ := sub
  rintro x (⟨p,rfl⟩|int)
  · obtain ⟨q,_,eq⟩ := vert p
    exact .inl ⟨q,eq.symm⟩
  obtain ⟨e,he⟩ := mem_iUnion.mp int
  obtain ⟨f,hf⟩ := route e
  exact .inr (mem_iUnion.mpr ⟨f,hf ▸ he⟩)

theorem flatDividingSubwalls_aux_on (H : Wall G r) (f : ↥(H.omittedᶜ)) :
    range (H.route f).v ⊆ H.vertices := by
  intro x hx
  by_cases hi : x ∈ (H.route f).internal
  · exact .inr (mem_iUnion.mpr ⟨f,hi⟩)
  rcases (show x ∈ {(H.route f).v 0,(H.route f).v (Fin.last _)} from
    by_contra fun hn ↦ hi ⟨hx,hn⟩) with eq|eq
  · exact .inl ⟨_,(H.ends f).1.symm.trans eq.symm⟩
  exact .inl ⟨_,(H.ends f).2.symm.trans (mem_singleton_iff.mp eq).symm⟩

theorem flatDividingSubwalls_aux_touch {f : ↥(H.omittedᶜ)} {i : Fin (H.route f).len}
    (step : G.joins ((H.route f).e i) x y) :
    x ∈ range (H.route f).v ∧ y ∈ range (H.route f).v := by
  rcases (H.route f).step i with ⟨s,t⟩|⟨s,t⟩ <;>
    rcases step with ⟨a,b⟩|⟨a,b⟩
  · exact ⟨⟨_,s.symm.trans a⟩,⟨_,t.symm.trans b⟩⟩
  · exact ⟨⟨_,t.symm.trans b⟩,⟨_,s.symm.trans a⟩⟩
  · exact ⟨⟨_,s.symm.trans a⟩,⟨_,t.symm.trans b⟩⟩
  exact ⟨⟨_,t.symm.trans b⟩,⟨_,s.symm.trans a⟩⟩

theorem flatDividingSubwalls_aux_stays (sub : subwall H W) (inner : x ∈ W.vertices \ W.rim)
    (f : ↥(H.omittedᶜ)) (hit : x ∈ range (H.route f).v) :
    ∃ e, W.route e = H.route f := by
  obtain ⟨⟨_,_,full⟩,a,b,ha,hb,_,_,vert,route⟩ := sub
  rcases inner with ⟨⟨p,rfl⟩|int,off⟩
  · obtain ⟨q,hq,eq⟩ := vert p
    have inside : 2 < p.val.1 ∧ p.val.1+1 < 2*(h+1) ∧ 1 < p.val.2 ∧ p.val.2 < h+1 := by
      have border : ¬ (p.val.2 = 1 ∨ p.val.2 = h+1 ∨ p.val.1 ≤ 2 ∨ 2*(h+1) ≤ p.val.1+1) :=
        fun h ↦ off (.inl ⟨p,h,rfl⟩)
      have bounds := p.property
      omega
    have ends : q = f.val.val.1 ∨ q = f.val.val.2 := by
      by_contra no
      refine Set.disjoint_left.mp (H.fresh f) ⟨hit,?_⟩ ⟨q,eq.symm⟩
      rw [(H.ends f).1,(H.ends f).2]
      simp only [eq,mem_insert_iff,mem_singleton_iff,H.vertex.injective.eq_iff]
      exact no
    obtain ⟨g,l,rr⟩ := flatDividingSubwalls_aux_pull ha hb p inside f.val
      (by rcases ends with e|e
          · left; rw [← e,hq]
          · right; rw [← e,hq])
    let e : ↥(W.omittedᶜ) := ⟨g,by simp [full]⟩
    have same (u : Point (h+1)) (v : Point r) (hv : v.val = (u.val.1+a,u.val.2+b)) :
        W.vertex u = H.vertex v := by
      obtain ⟨w,hw,ew⟩ := vert u
      exact ew.trans (congrArg H.vertex (Subtype.ext (hw.trans hv.symm)))
    obtain ⟨k,hk⟩ := route e
    have lk := (W.ends e).1.trans (same _ _ l)
    have rk := (W.ends e).2.trans (same _ _ rr)
    rw [hk] at lk rk
    have ke : k = f := Subtype.ext (Subtype.ext (Prod.ext
      (H.vertex.injective ((H.ends k).1.symm.trans lk))
      (H.vertex.injective ((H.ends k).2.symm.trans rk))))
    exact ⟨e,ke ▸ hk⟩
  obtain ⟨e,he⟩ := mem_iUnion.mp int
  obtain ⟨k,hk⟩ := route e
  rw [hk] at he
  have ih : x ∈ (H.route f).internal := by
    refine ⟨hit,?_⟩
    rw [(H.ends f).1,(H.ends f).2]
    rintro (rfl|eq)
    · exact disjoint_left.mp (H.fresh k) he ⟨_,rfl⟩
    exact disjoint_left.mp (H.fresh k) he ⟨_,(mem_singleton_iff.mp eq).symm⟩
  have ke : k = f := by_contra fun ne ↦ disjoint_left.mp (H.apart ne) he ih
  exact ⟨e,ke ▸ hk⟩

end

section

open Set

variable {H : Wall G r} {W W' : Wall G (h+1)} {A : Set E} {x y : U}

theorem flatDividingSubwalls_aux_widen {S T : Set U} (s : S ⊆ T) (walk : G.reaches S A x y) :
    G.reaches T A x y := by
  refine ⟨s walk.1,s walk.2.1,?_⟩
  have gen := walk.2.2
  clear walk
  induction gen with
  | refl => exact .refl
  | tail _ step ih => exact ih.tail ⟨s step.1,s step.2.1,step.2.2⟩

theorem flatDividingSubwalls_aux_block (div : dividing H W A) (hx : x ∈ W.vertices \ W.rim)
    (hy : y ∈ H.vertices \ W.vertices)
    (reach : G.reaches (insert x (insert y H.verticesᶜ)) (A \ H.steps) x y) : False := by
  obtain ⟨P,⟨a,b⟩,v,e⟩ := findingRuralCompassWithApex_aux_path reach
  refine div ⟨P,a.symm ▸ hx,b.symm ▸ hy,disjoint_left.mpr ?_,e⟩
  rintro u ⟨hu,off⟩ mem
  rw [a,b] at off
  rcases v hu with eq|eq|out
  · exact off (.inl eq)
  · exact off (.inr eq)
  exact out mem

-- A path from the interior, avoiding the perimeter, either ends on the
-- subwall or has a final excursion off the ambient wall.
theorem flatDividingSubwalls_aux_excursion (sub : subwall H W) (div : dividing H W A)
    (mem : x ∈ W.compass A) :
    x ∈ W.vertices ∨ (x ∉ H.vertices ∧ ∃ u ∈ W.vertices \ W.rim,
      G.reaches (insert u H.verticesᶜ) (A \ H.steps) u x) := by
  rcases mem with hr|⟨u,hu,_,_,walk⟩
  · exact .inl (flatDividingSubwalls_aux_rim W hr)
  induction walk with
  | refl => exact .inl hu.1
  | @tail a b _ step ih =>
    obtain ⟨ha,_,e,he,join⟩ := step
    specialize ih ha
    by_cases onH : e ∈ H.steps
    · obtain ⟨f,hf⟩ := mem_iUnion.mp onH
      obtain ⟨i,rfl⟩ := hf
      obtain ⟨first,last⟩ := flatDividingSubwalls_aux_touch (H := H) (f := f) join
      have inside := ih.resolve_right (fun h ↦ h.1 (flatDividingSubwalls_aux_on H f first))
      obtain ⟨g,hg⟩ := flatDividingSubwalls_aux_stays sub ⟨inside,ha⟩ f first
      exact .inl (flatDividingSubwalls_aux_on W g (hg.symm ▸ last))
    have prev : ∃ v ∈ W.vertices \ W.rim, G.reaches (insert v H.verticesᶜ) (A \ H.steps) v a := by
      rcases ih with hp|hp
      · exact ⟨a,⟨hp,ha⟩,mem_insert _ _,mem_insert _ _,.refl⟩
      exact hp.2
    obtain ⟨v,hv,reach⟩ := prev
    by_cases back : b ∈ H.vertices
    · left
      by_contra outside
      have rw' := flatDividingSubwalls_aux_widen (T := insert v (insert b H.verticesᶜ))
        (insert_subset_insert (subset_insert _ _)) reach
      have hb : b ∈ insert v (insert b H.verticesᶜ) := .inr (.inl rfl)
      exact flatDividingSubwalls_aux_block div hv ⟨back,outside⟩
        ⟨rw'.1,hb,rw'.2.2.tail ⟨rw'.2.1,hb,e,⟨he,onH⟩,join⟩⟩
    exact .inr ⟨back,v,hv,reach.1,.inr back,
      reach.2.2.tail ⟨reach.2.1,.inr back,e,⟨he,onH⟩,join⟩⟩

-- Graph Minors XIII (9.5), both assertions.
theorem flatDividingSubwalls_aux_meet (sub : subwall H W) (div : dividing H W A) :
    W.compass A ∩ H.vertices ⊆ W.vertices :=
  fun _ h ↦ (flatDividingSubwalls_aux_excursion sub div h.1).resolve_right fun a ↦ a.1 h.2

end

section

open Set

variable {W : Wall G (h+1)} {H : Wall G r} {A : Set E}

theorem flatDividingSubwalls_aux_divIff (sub : subwall H W) :
    dividing H W A ↔ W.compass A ∩ H.vertices ⊆ W.vertices := by
  refine ⟨flatDividingSubwalls_aux_meet sub,?_⟩
  rintro bound ⟨P,inside,outside,off,allowed⟩
  have avoid (i) : P.v i ∈ W.rimᶜ := by
    intro border
    have mem := flatDividingSubwalls_aux_rim W border
    have int : P.v i ∈ P.internal := by
      refine ⟨⟨_,rfl⟩,?_⟩
      rintro (eq|eq)
      · exact inside.2 (eq ▸ border)
      exact outside.2 ((mem_singleton_iff.mp eq) ▸ mem)
    exact disjoint_left.mp off int (flatDividingSubwalls_aux_incl sub mem)
  have walk (i) : G.reaches W.rimᶜ A (P.v 0) (P.v i) := by
    induction i using Fin.induction with
    | zero => exact ⟨avoid _,avoid _,.refl⟩
    | succ j prev =>
      exact ⟨avoid _,avoid _,prev.2.2.tail ⟨avoid _,avoid _,_,(allowed ⟨j,rfl⟩).1,P.step j⟩⟩
  exact outside.2 (bound ⟨.inr ⟨_,inside,walk _⟩,outside.1⟩)

-- Graph Minors XIII (9.5)–(9.7). A single traversal computes the
-- compass and the dividing test. The marks are retained for the cross test.
theorem flatDividingSubwalls_aux_divProgram :
    ∃ (C : flatDividingSubwalls_aux_blockCode) (c d : ℕ), ∀ {u m r h} {Γ : Graph (Fin u) (Fin m)}
      {B : ℕ} {M w : flatDividingSubwalls_aux_mem} {A : Set (Fin m)} {H : Wall Γ r} {W : Wall Γ (h+1)},
      subwall H W → flatDividingSubwalls_aux_network Γ A B M → flatDividingSubwalls_aux_visiting M W.rimᶜ (W.vertices \ W.rim) w →
      flatDividingSubwalls_aux_bound B w → flatDividingSubwalls_aux_maskOf M (H.vertices \ W.vertices) →
      ∃ z, flatDividingSubwalls_aux_runs C (B^d) w (c*(u+1)*(m+u+1)) z ∧ flatDividingSubwalls_aux_bound B z ∧
        flatDividingSubwalls_aux_visiting M W.rimᶜ (flatDividingSubwalls_aux_reached Γ W.rimᶜ A (W.vertices \ W.rim)) z ∧
        (z 29 = 0 ↔ dividing H W A) ∧
        ∀ v : Fin u, z (M 26 + v.val) ≠ 1 ↔ v ∈ W.compass A := by
  obtain ⟨F,a,d,flood⟩ := flatDividingSubwalls_aux_floodProgram
  obtain ⟨T,b,e,test⟩ := flatDividingSubwalls_aux_checkProgram
  refine ⟨flatDividingSubwalls_aux_seq F T,a+b,d+e,?_⟩
  intro u m r h Γ B M w A H W sub net data bound mask
  have room := net.room
  have low := net.lo
  have p : B^d ≤ B^(d+e) := Nat.pow_le_pow_right (by omega) (by omega)
  have q : B^e ≤ B^(d+e) := Nat.pow_le_pow_right (by omega) (by omega)
  obtain ⟨v,s,bv,hv⟩ := flood net data bound
  obtain ⟨z,t,bz,hz,flag⟩ := test net hv bv mask
  refine ⟨z,ruralDivisions_aux_runs.mono (ruralDivisions_aux_runs.seq (flatDividingSubwalls_aux_more s p) (flatDividingSubwalls_aux_more t q)) ?_,bz,hz,?_,?_⟩
  · rw [add_mul,add_mul]
    exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ (by omega)) _
  · rw [flag,flatDividingSubwalls_aux_divIff sub,Set.disjoint_left]
    constructor
    · intro off x pair
      rcases pair with ⟨border|walk,hx⟩
      · exact flatDividingSubwalls_aux_rim W border
      exact Classical.byContradiction fun notIn ↦ off walk ⟨hx,notIn⟩
    intro keep x walk outside
    exact outside.2 (keep ⟨.inr walk,outside.1⟩)
  intro x
  rw [hz.states]
  change flatDividingSubwalls_aux_stateOf W.rimᶜ _ x ≠ 1 ↔ x ∈ W.rim ∨ x ∈ flatDividingSubwalls_aux_reached Γ W.rimᶜ A (W.vertices \ W.rim)
  by_cases hit : x ∈ flatDividingSubwalls_aux_reached Γ W.rimᶜ A (W.vertices \ W.rim)
  · simp [flatDividingSubwalls_aux_stateOf,hit]
  by_cases rim : x ∈ W.rim <;> simp [flatDividingSubwalls_aux_stateOf,hit,rim]

-- Input columns for one translated test wall. The exterior column marks
-- the vertices of the full wall which are outside the translate.
end

section

open Set

variable {W : Wall G (h+1)} {A : Set E} {c : Fin 4 → U}

theorem flatDividingSubwalls_aux_corners (full : fullWall W) :
    ∃ c, W.corners c ∧ Injective c ∧ ∀ i, c i ∈ W.rim := by
  have high := full.1
  have odd : ¬Even (h+1) := by simp [Nat.even_add_one,full.2.1]
  let v : Fin 4 → ℕ × ℕ := ![(2,1),(2*(h+1),1),(2*(h+1)-1,h+1),(1,h+1)]
  have site (i : Fin 4) : ∃ p : Point (h+1), p.val = v i := by
    refine ⟨⟨v i,?_⟩,rfl⟩
    fin_cases i <;> simp [v,odd] <;> omega
  choose p hp using site
  refine ⟨fun i ↦ W.vertex (p i),fun i ↦ ⟨p i,rfl,?_⟩,?_,?_⟩
  · simp only [odd,↓reduceIte,hp,v]
  · intro i j eq
    have same := congrArg Subtype.val (W.vertex.injective eq)
    rw [hp,hp] at same
    fin_cases i <;> fin_cases j <;> simp [v] at same ⊢ <;> omega
  intro i
  refine .inl ⟨p i,?_,rfl⟩
  change (p i).val.2 = 1 ∨ (p i).val.2 = h+1 ∨ _
  rw [hp]
  fin_cases i <;> simp [v]

theorem flatDividingSubwalls_aux_unique (hc : W.corners c) {c' : Fin 4 → U} (hc' : W.corners c') :
    c = c' := by
  funext i
  obtain ⟨p,hp,eq⟩ := hc i
  obtain ⟨q,hq,eq'⟩ := hc' i
  rw [hp,hq,show p = q from Subtype.ext (eq.trans eq'.symm)]

-- For (8.1) keep the original indices. Edges outside the compass
-- become loops, which cannot be used by either of the two simple paths.
def flatDividingSubwalls_aux_mask (G : Graph U E) (B : Set E) : Graph U E :=
  ⟨G.tail,fun e ↦ if e ∈ B then G.head e else G.tail e⟩

private theorem flatDividingSubwalls_aux_maskStep {B : Set E} {x y : U} (ne : x ≠ y) (e : E) :
    (flatDividingSubwalls_aux_mask G B).joins e x y ↔ e ∈ B ∧ G.joins e x y := by
  by_cases h : e ∈ B
  · simp [Graph.joins,flatDividingSubwalls_aux_mask,h]
  simp only [Graph.joins,flatDividingSubwalls_aux_mask,h,↓reduceIte,false_and,iff_false]
  rintro (⟨a,b⟩|⟨b,a⟩) <;> exact ne (a.symm.trans b)

theorem flatDividingSubwalls_aux_incident {x y : U} {e : E} {S : Set U}
    (step : G.joins e x y) : e ∈ G.induced S ↔ x ∈ S ∧ y ∈ S := by
  rcases step with ⟨a,b⟩|⟨a,b⟩ <;> simp [Graph.induced,a,b,and_comm]

private theorem flatDividingSubwalls_aux_restrict (P : Path G) {S : Set U} (v : range P.v ⊆ S) (e : range P.e ⊆ A) :
    ∃ Q : Path (flatDividingSubwalls_aux_mask G (A ∩ G.induced S)), Q.len = P.len ∧
      (∀ x y, Q.between x y ↔ P.between x y) ∧ range Q.v = range P.v := by
  have step (i : Fin P.len) :
      (flatDividingSubwalls_aux_mask G (A ∩ G.induced S)).joins (P.e i) (P.v i.castSucc) (P.v i.succ) := by
    have ne : P.v i.castSucc ≠ P.v i.succ := P.v.injective.ne Fin.castSucc_lt_succ.ne
    exact (flatDividingSubwalls_aux_maskStep ne _).mpr ⟨⟨e ⟨_,rfl⟩,(flatDividingSubwalls_aux_incident (P.step i)).mpr
      ⟨v ⟨_,rfl⟩,v ⟨_,rfl⟩⟩⟩,P.step i⟩
  exact ⟨⟨P.len,P.v,P.e,step⟩,rfl,fun _ _ ↦ Iff.rfl,rfl⟩

private def flatDividingSubwalls_aux_describe (P : Path G) (v : U → ℕ) (e : E → ℕ) : Value :=
  .pair (.vec (P.len+1) fun i ↦ .idx (v (P.v i))) (.vec P.len fun i ↦ .idx (e (P.e i)))

private theorem flatDividingSubwalls_aux_expand {S : Set U} {x y : U} (hx : x ∈ S)
    (P : Path (flatDividingSubwalls_aux_mask G (A ∩ G.induced S))) (ends : P.between x y) :
    ∃ Q : Path G, Q.between x y ∧ range Q.v = range P.v ∧
      range Q.v ⊆ S ∧ range Q.e ⊆ A ∧ ∀ v e, flatDividingSubwalls_aux_describe P v e = flatDividingSubwalls_aux_describe Q v e := by
  have step (i : Fin P.len) :=
    (flatDividingSubwalls_aux_maskStep (P.v.injective.ne (show i.castSucc ≠ i.succ from Fin.castSucc_lt_succ.ne))
      (P.e i) (G := G) (B := A ∩ G.induced S)).mp (P.step i)
  refine ⟨⟨P.len,P.v,P.e,fun i ↦ (step i).2⟩,ends,rfl,?_,?_,fun _ _ ↦ rfl⟩
  · rintro _ ⟨i,rfl⟩
    change P.v i ∈ S
    cases i using Fin.cases with
    | zero => rwa [ends.1]
    | succ j => exact ((flatDividingSubwalls_aux_incident (step j).2).mp (step j).1.2).2
  rintro _ ⟨i,rfl⟩
  exact (step i).1.1

private theorem flatDividingSubwalls_aux_crossIff (hc : W.corners c) (rim : ∀ i, c i ∈ W.rim) :
    ruralDivisions_aux_cross (flatDividingSubwalls_aux_mask G (A ∩ G.induced (W.compass A))) c ↔ ¬ W.flat A := by
  constructor
  · rintro ⟨P,Q,hp,hq,dis⟩ flat
    obtain ⟨P',hp',eq,v,e,_⟩ := flatDividingSubwalls_aux_expand (Or.inl (rim 0)) P hp
    obtain ⟨Q',hq',eq',v',e',_⟩ := flatDividingSubwalls_aux_expand (Or.inl (rim 1)) Q hq
    exact flat ⟨c,P',Q',hc,hp',hq',by rwa [eq,eq'],union_subset v v',union_subset e e'⟩
  intro nonflat
  unfold Wall.flat at nonflat
  obtain ⟨c',P,Q,hc',hp,hq,dis,v,e⟩ := not_not.mp nonflat
  obtain rfl := flatDividingSubwalls_aux_unique hc hc'
  obtain ⟨P',_,hp',eq⟩ := flatDividingSubwalls_aux_restrict P (union_subset_iff.mp v).1 (union_subset_iff.mp e).1
  obtain ⟨Q',_,hq',eq'⟩ := flatDividingSubwalls_aux_restrict Q (union_subset_iff.mp v).2 (union_subset_iff.mp e).2
  exact ⟨P',Q',(hp' _ _).mpr hp,(hq' _ _).mpr hq,by rwa [eq,eq']⟩

end

section

open Set

-- Graph Minors XIII (9.7), the calls to (8.1). The input uses the
-- original vertex and edge numbering for both returned paths.
def flatDividingSubwalls_aux_query {u m : ℕ} {Γ : Graph (Fin u) (Fin m)}
    (W : Wall Γ (h+1)) (A : Set (Fin m)) (c : Fin 4 → Fin u) :=
  ruralDivisions_aux_input (flatDividingSubwalls_aux_mask Γ (A ∩ Γ.induced (W.compass A))) c

def flatDividingSubwalls_aux_cross (W : Wall G (h+1)) (A : Set E) (c : Fin 4 → U) (P Q : Path G) :=
  W.corners c ∧ P.between (c 0) (c 2) ∧ Q.between (c 1) (c 3) ∧
    Disjoint (range P.v) (range Q.v) ∧ range P.v ∪ range Q.v ⊆ W.compass A ∧
    range P.e ∪ range Q.e ⊆ A

theorem flatDividingSubwalls_aux_inspect :
    ∃ (d : ℕ) (test search : Program) (check find : List GraphRAM.Instruction) (a e : ℕ),
      ∀ {u m h : ℕ} {Γ : Graph (Fin u) (Fin m)}
        (W : Wall Γ (h+1)) (A : Set (Fin m)) (c : Fin 4 → Fin u), fullWall W → W.corners c →
      graphRun test check a d e u m (flatDividingSubwalls_aux_query W A c)
        (fun out ↦ ∃ flag : Bool, out = .bit flag ∧ (flag = true ↔ ¬ W.flat A)) ∧
      (¬ W.flat A → graphRun search find a d e u m (flatDividingSubwalls_aux_query W A c)
        (fun out ↦ ∃ P Q : Path Γ, flatDividingSubwalls_aux_cross W A c P Q ∧
          out = .pair (ruralDivisions_aux_pathCode P) (ruralDivisions_aux_pathCode Q))) := by
  obtain ⟨test,search,check,find,a,d,e,run⟩ := ruralDivisions_aux_twoPaths
  refine ⟨d,test,search,check,find,a,e,?_⟩
  intro u m h Γ W A c full hc
  obtain ⟨c',hc',inj,rim⟩ := flatDividingSubwalls_aux_corners full
  obtain rfl := flatDividingSubwalls_aux_unique hc hc'
  have iff' := flatDividingSubwalls_aux_crossIff (A := A) hc rim
  obtain ⟨⟨t,y,et,ct,bt,wt,op,ram,flag,code,ok⟩,paths⟩ :=
    run (flatDividingSubwalls_aux_mask Γ (A ∩ Γ.induced (W.compass A))) c inj
  refine ⟨⟨t,y,et,ct,bt,wt,op,ram,flag,code,ok.trans iff'⟩,?_⟩
  intro bad
  obtain ⟨s,z,es,cs,bs,ws,ops,ramSearch,P,Q,hp,hq,dis,out⟩ := paths (iff'.mpr bad)
  obtain ⟨P',hp',eq,v,e,enc⟩ := flatDividingSubwalls_aux_expand (Or.inl (rim 0)) P hp
  obtain ⟨Q',hq',eq',v',e',enc'⟩ := flatDividingSubwalls_aux_expand (Or.inl (rim 1)) Q hq
  refine ⟨s,z,es,cs,bs,ws,ops,ramSearch,P',Q',⟨hc,hp',hq',by rwa [eq,eq'],
    union_subset v v',union_subset e e'⟩,?_⟩
  exact out.trans (congrArg₂ Value.pair (enc Fin.val Fin.val) (enc' Fin.val Fin.val))

-- Graph Minors XIII (9.7). A compass is tested by (8.1), with the
-- original edge and vertex numbers retained in the two returned paths.
private theorem flatDividingSubwalls_aux_inspectPrograms :
    ∃ (T S : flatDividingSubwalls_aux_blockCode) (a b d e : ℕ),
      ∀ {u m h : ℕ} {Γ : Graph (Fin u) (Fin m)}
        (W : Wall Γ (h+1)) (A : Set (Fin m)) (c : Fin 4 → Fin u), fullWall W → W.corners c →
      flatDividingSubwalls_aux_procedure T a d u m (flatDividingSubwalls_aux_query W A c)
        (fun out ↦ ∃ flag : Bool, out = .bit flag ∧ (flag = true ↔ ¬ W.flat A)) ∧
      (¬ W.flat A → flatDividingSubwalls_aux_procedure S b e u m (flatDividingSubwalls_aux_query W A c)
        (fun out ↦ ∃ P Q : Path Γ, flatDividingSubwalls_aux_cross W A c P Q ∧
          out = .pair (ruralDivisions_aux_pathCode P) (ruralDivisions_aux_pathCode Q))) := by
  obtain ⟨d,test,search,check,find,a,e,inspect⟩ := flatDividingSubwalls_aux_inspect
  obtain ⟨T,k,p,t⟩ := flatDividingSubwalls_aux_compileCall test check a d e
  obtain ⟨S,l,q,s⟩ := flatDividingSubwalls_aux_compileCall search find a d e
  refine ⟨T,S,k,l,p,q,?_⟩
  intro u m h Γ W A c full hc
  obtain ⟨flag,paths⟩ := inspect W A c full hc
  exact ⟨t flag,fun bad ↦ s (paths bad)⟩

end

section

open Set

variable {u m : ℕ} {Γ : Graph (Fin u) (Fin m)}
    {S X D : Set (Fin u)} {A : Set (Fin m)} {w : flatDividingSubwalls_aux_mem} {B : ℕ}

-- Masking an edge preserves its number. State 1 is exactly the exterior
-- of the compass, so such an endpoint turns the edge into a loop.
private def flatDividingSubwalls_aux_filterEnd (a : ℕ) (w : flatDividingSubwalls_aux_mem) :=
  let w := update w 33 (w (w a))
  if w 33 < w 2 then w else if w 2 < w 33 then w else update w 32 (w 2 - w 2)

private theorem flatDividingSubwalls_aux_filterFast (a : ℕ) : flatDividingSubwalls_aux_fast (flatDividingSubwalls_aux_filterEnd a) :=
  (flatDividingSubwalls_aux_fast.load 33 a).comp
    (flatDividingSubwalls_aux_fast.unless 33 2 (flatDividingSubwalls_aux_fast.unless 2 33 (flatDividingSubwalls_aux_fast.minus 32 2 2)))

private theorem flatDividingSubwalls_aux_filterSpec (w : flatDividingSubwalls_aux_mem) (a : ℕ) (one : w 2 = 1) :
    flatDividingSubwalls_aux_filterEnd a w 32 = (if w (w a) = 1 then 0 else w 32) ∧
      ∀ j, j ≠ 32 → j ≠ 33 → flatDividingSubwalls_aux_filterEnd a w j = w j := by
  simp only [flatDividingSubwalls_aux_filterEnd,Function.update_self,
    Function.update_of_ne (by decide : 2 ≠ (33 : ℕ)),one]
  constructor
  · split_ifs <;> simp <;> omega
  intro j x y
  split_ifs <;> simp [x,y]

private def flatDividingSubwalls_aux_maskFields (w : flatDividingSubwalls_aux_mem) :=
  let w := update w 30 (w 30 - w 26)
  let w := update w 31 (w 31 - w 26)
  let w := update w 33 (w 2 - w 2)
  let w := if w 33 < w 32 then w else update w 31 (w 30 + w 33)
  update w 33 (w 2 + w 13)

private theorem flatDividingSubwalls_aux_maskFieldsFast : flatDividingSubwalls_aux_fast flatDividingSubwalls_aux_maskFields := by
  open flatDividingSubwalls_aux_fast in
    exact ((((minus 30 30 26).comp (minus 31 31 26)).comp (minus 33 2 2)).comp
      (flatDividingSubwalls_aux_fast.unless 33 32 (plus 31 30 33))).comp (plus 33 2 13)

private theorem flatDividingSubwalls_aux_maskFieldsSpec (w : flatDividingSubwalls_aux_mem) (x y : ℕ) (P : Prop) [Decidable P]
    (one : w 2 = 1) (two : w 13 = 2) (a : w 30 = w 26 + x) (b : w 31 = w 26 + y)
    (key : w 32 = if P then 1 else 0) :
    flatDividingSubwalls_aux_maskFields w 30 = x ∧ flatDividingSubwalls_aux_maskFields w 31 = (if P then y else x) ∧
      flatDividingSubwalls_aux_maskFields w 33 = 3 ∧ ∀ j, j ≠ 30 → j ≠ 31 → j ≠ 33 → flatDividingSubwalls_aux_maskFields w j = w j := by
  by_cases p : P <;> simp [flatDividingSubwalls_aux_maskFields,one,two,a,b,key,p] <;>
    intro j i k l <;> simp [i,k,l]

private def flatDividingSubwalls_aux_pairFields (w : flatDividingSubwalls_aux_mem) :=
  flatDividingSubwalls_aux_maskFields (flatDividingSubwalls_aux_filterEnd 31 (flatDividingSubwalls_aux_filterEnd 30 (flatDividingSubwalls_aux_endpoints w)))

private theorem flatDividingSubwalls_aux_pairFieldsFast : flatDividingSubwalls_aux_fast flatDividingSubwalls_aux_pairFields :=
  ((flatDividingSubwalls_aux_endpointsFast.comp (flatDividingSubwalls_aux_filterFast 30)).comp (flatDividingSubwalls_aux_filterFast 31)).comp flatDividingSubwalls_aux_maskFieldsFast

private theorem flatDividingSubwalls_aux_pairFieldsSpec (net : flatDividingSubwalls_aux_network Γ A B w)
    (vis : flatDividingSubwalls_aux_visiting w S X w) (inside : ∀ v : Fin u, w (w 26+v.val) ≠ 1 ↔ v ∈ D)
    (e : Fin m) (idx : w 28 = e.val) :
    flatDividingSubwalls_aux_pairFields w 30 = (Γ.tail e).val ∧
      flatDividingSubwalls_aux_pairFields w 31 = ((flatDividingSubwalls_aux_mask Γ (A ∩ Γ.induced D)).head e).val ∧
      flatDividingSubwalls_aux_pairFields w 33 = 3 ∧ flatDividingSubwalls_aux_pairFields w 32 ≤ 1 ∧
      ∀ j, (j < 30 ∨ 33 < j) → flatDividingSubwalls_aux_pairFields w j = w j := by
  obtain ⟨_,a,b,flag,fix⟩ := flatDividingSubwalls_aux_endpointsSpec net vis e idx
  have one := (fix 2 (by decide) (by decide) (by decide)).trans net.one
  obtain ⟨l,p⟩ := flatDividingSubwalls_aux_filterSpec (flatDividingSubwalls_aux_endpoints w) 30 one
  obtain ⟨k,q⟩ := flatDividingSubwalls_aux_filterSpec (flatDividingSubwalls_aux_filterEnd 30 (flatDividingSubwalls_aux_endpoints w)) 31
    ((p 2 (by decide) (by decide)).trans one)
  let t := flatDividingSubwalls_aux_filterEnd 31 (flatDividingSubwalls_aux_filterEnd 30 (flatDividingSubwalls_aux_endpoints w))
  have same (j) (lo : j < 32 ∨ 33 < j) : t j = flatDividingSubwalls_aux_endpoints w j :=
    (q j (by omega) (by omega)).trans (p j (by omega) (by omega))
  have keep (j) (lo : j < 30 ∨ 33 < j) : t j = w j :=
    (same j (by omega)).trans (fix j (by omega) (by omega) (by omega))
  have high := net.lo
  have key : t 32 = if e ∈ A ∩ Γ.induced D then 1 else 0 := by
    unfold t
    rw [k,p 31 (by decide) (by decide),b,p (w 26 + (Γ.head e).val) (by omega) (by omega),l,a,
      fix (w 26+(Γ.head e).val) (by omega) (by omega) (by omega),
      fix (w 26+(Γ.tail e).val) (by omega) (by omega) (by omega),flag]
    simp only [Set.mem_inter_iff,Graph.induced,Set.mem_setOf_eq,← inside]
    split_ifs <;> first | rfl | tauto
  have data := flatDividingSubwalls_aux_maskFieldsSpec t (Γ.tail e).val (Γ.head e).val (e ∈ A ∩ Γ.induced D)
    ((keep _ (by decide : 2 < 30 ∨ 33 < 2)).trans net.one)
    ((keep _ (by decide : 13 < 30 ∨ 33 < 13)).trans net.two)
    (by rw [same _ (by decide),a,keep _ (by decide)])
    (by rw [same _ (by decide),b,keep _ (by decide)]) key
  obtain ⟨x,y,z,unchanged⟩ := data
  refine ⟨x,?_,z,?_,?_⟩
  · change flatDividingSubwalls_aux_maskFields t 31 = _
    rw [y]; simp only [flatDividingSubwalls_aux_mask]; split <;> rfl
  · change flatDividingSubwalls_aux_maskFields t 32 ≤ 1
    rw [unchanged _ (by decide) (by decide) (by decide),key]
    split <;> decide
  intro j h
  exact (unchanged _ (by omega) (by omega) (by omega)).trans (keep _ h)

end

section

open Set

variable {B b : ℕ} {M v w : flatDividingSubwalls_aux_mem} {l k : List ℕ}

-- A partially written call argument. The register interval from 28 to 34
-- is temporary storage for the loop index, cursor and fields of one edge.
private structure flatDividingSubwalls_aux_batch (M w : flatDividingSubwalls_aux_mem) (b B : ℕ) (l : List ℕ) : Prop where
  bound : flatDividingSubwalls_aux_bound B w
  pos : w 29 = b+l.length
  keep : ∀ j, (j < 28 ∨ 34 < j) → (j < b ∨ b+l.length ≤ j) → w j = M j
  words : ∀ j : Fin l.length, w (b+j.val) = l.get j

private theorem flatDividingSubwalls_aux_batch.reg (a : flatDividingSubwalls_aux_batch M v b B l) (big : 38 < b)
    (j : ℕ) (lt : j < 28) : v j = M j := a.keep j (.inl lt) (.inl (by omega))

private theorem flatDividingSubwalls_aux_batch.append (a : flatDividingSubwalls_aux_batch M v b B l)
    (z : flatDividingSubwalls_aux_batch v w (v 29) B k) (lo : 38 < b) : flatDividingSubwalls_aux_batch M w b B (l ++ k) := by
  have pos := a.pos
  refine ⟨z.bound,by rw [z.pos,pos,List.length_append,add_assoc],?_,?_⟩
  · intro j free out
    rw [List.length_append] at out
    rw [z.keep j free (by omega),a.keep j free (by omega)]
  intro j
  rw [List.get_eq_getElem]
  by_cases lt : j.val < l.length
  · rw [List.getElem_append_left lt,z.keep _ (by omega) (by omega)]
    exact a.words ⟨_,lt⟩
  have hj : j.val < l.length + k.length := j.isLt.trans_eq (List.length_append ..)
  rw [List.getElem_append_right (by omega),show b+j.val = v 29+(j.val-l.length) by omega]
  exact z.words ⟨_,by omega⟩

private theorem flatDividingSubwalls_aux_batch.tick (a : flatDividingSubwalls_aux_batch M v b B l) (big : 38 < b)
    {x : ℕ} (le : x ≤ B) : flatDividingSubwalls_aux_batch M (update v 28 x) b B l := by
  refine ⟨ruralDivisions_aux_boundedWrite a.bound le,by simp [a.pos],?_,?_⟩
  · intro j free out
    rw [Function.update_of_ne (by omega),a.keep j free out]
  intro j
  rw [Function.update_of_ne (by omega),a.words]

private theorem flatDividingSubwalls_aux_batch.fromStream {js : List ℕ}
    (safe : flatDividingSubwalls_aux_bound B v) (one : v 2 = 1) (start : v 29 = b)
    (low : 38 < b) (le : b+l.length ≤ B)
    (valid : ∀ j ∈ js, j ≤ 38 ∧ j ≠ 29) (entry : js.map v = l)
    (keep : ∀ j, (j < 28 ∨ 34 < j) → v j = M j) :
    flatDividingSubwalls_aux_batch M (flatDividingSubwalls_aux_stream js v) b B l := by
  have data := flatDividingSubwalls_aux_streamWrite js v one (by omega) valid
  rw [entry] at data
  have small (x) (mem : x ∈ l) : x ≤ B := by
    rw [← entry] at mem
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem
    exact safe i
  refine ⟨data.bound safe (by omega) small,data.pos.trans (by rw [start]),?_,?_⟩
  · intro j free out
    rw [data.keep j (by omega) (by omega),keep j free]
  intro j
  rw [← start,data.cells]

end

section

open Set

variable {u m B b : ℕ} {M w : flatDividingSubwalls_aux_mem} {Γ : Graph (Fin u) (Fin m)}
    {S X D : Set (Fin u)} {A : Set (Fin m)} {l : List ℕ}

structure flatDividingSubwalls_aux_columns (Γ : Graph (Fin u) (Fin m)) (A : Set (Fin m))
    (S X D : Set (Fin u)) (B : ℕ) (M : flatDividingSubwalls_aux_mem) : Prop where
  net : flatDividingSubwalls_aux_network Γ A B M
  vis : flatDividingSubwalls_aux_visiting M S X M
  inside : ∀ v : Fin u, M (M 26 + v.val) ≠ 1 ↔ v ∈ D

private theorem flatDividingSubwalls_aux_columns.lift (p : flatDividingSubwalls_aux_columns Γ A S X D B M)
    (h : flatDividingSubwalls_aux_batch M w b B l) (fresh : M 26+u ≤ b) :
    flatDividingSubwalls_aux_columns Γ A S X D B w := by
  have low := p.net.low
  have sep := p.net.edgeSpace
  have big : 38 < b := by omega
  have reg := h.reg big
  have cell (v : Fin u) : w (w 26 + v.val) = M (M 26 + v.val) := by
    rw [reg 26 (by decide),h.keep _ (by omega) (by omega)]
  refine ⟨⟨(reg _ (by decide)).trans p.net.one,(reg _ (by decide)).trans p.net.two,
    (reg _ (by decide)).trans p.net.width,(reg _ (by decide)).trans p.net.start,
    (reg _ (by decide)).trans p.net.vertices,(reg _ (by decide)).trans p.net.edges,
    by rw [reg 27 (by decide)]; exact low,
    by rw [reg 27 (by decide),reg 26 (by decide)]; exact sep,
    by rw [reg 26 (by decide)]; exact p.net.room,?_,?_,?_⟩,
    ⟨p.vis.sub,fun _ _ _ ↦ rfl,fun v ↦ (cell v).trans (p.vis.states v)⟩,?_⟩
  · intro e
    rw [h.keep _ (by omega) (by omega),p.net.tail]
  · intro e
    rw [h.keep _ (by omega) (by omega),p.net.head]
  · intro e
    rw [reg 27 (by decide),h.keep _ (by omega) (by omega),p.net.flags]
  intro v
  rw [cell,p.inside]

private def flatDividingSubwalls_aux_record (Γ : Graph (Fin u) (Fin m)) (e : Fin m) :=
  [3,2,(Γ.tail e).val,2,(Γ.head e).val]

private def flatDividingSubwalls_aux_emitEdge (w : flatDividingSubwalls_aux_mem) :=
  let w := flatDividingSubwalls_aux_stream [33,13,30,13,31] (flatDividingSubwalls_aux_pairFields w)
  update w 28 (w 28 + w 2)

private theorem flatDividingSubwalls_aux_emitEdgeFast : flatDividingSubwalls_aux_fast flatDividingSubwalls_aux_emitEdge :=
  (flatDividingSubwalls_aux_pairFieldsFast.comp (flatDividingSubwalls_aux_streamFast [33,13,30,13,31])).comp (flatDividingSubwalls_aux_fast.plus 28 28 2)

private theorem flatDividingSubwalls_aux_emitEdgeSpec (p : flatDividingSubwalls_aux_columns Γ A S X D B M) (bound : flatDividingSubwalls_aux_bound B M)
    (e : Fin m) (idx : M 28 = e.val) (lo : 38 < M 29) (room : M 29+5 ≤ B) :
    flatDividingSubwalls_aux_batch M (flatDividingSubwalls_aux_emitEdge M) (M 29) B (flatDividingSubwalls_aux_record (flatDividingSubwalls_aux_mask Γ (A ∩ Γ.induced D)) e) ∧
      flatDividingSubwalls_aux_emitEdge M 28 = e.val+1 := by
  let f := flatDividingSubwalls_aux_pairFields M
  obtain ⟨a,c,d,k,h⟩ := flatDividingSubwalls_aux_pairFieldsSpec p.net p.vis p.inside e idx
  have small : u ≤ B := p.net.vertices ▸ bound 4
  have safe : flatDividingSubwalls_aux_bound B f := by
    intro j
    change flatDividingSubwalls_aux_pairFields M j ≤ B
    by_cases eq : j < 30 ∨ 33 < j
    · rw [h j eq]; exact bound _
    have : 30 ≤ j := by omega
    have : j ≤ 33 := by omega
    interval_cases j <;> omega
  have one : f 2 = 1 := (h 2 (by decide)).trans p.net.one
  have two : f 13 = 2 := (h 13 (by decide)).trans p.net.two
  let L := flatDividingSubwalls_aux_record (flatDividingSubwalls_aux_mask Γ (A ∩ Γ.induced D)) e
  let v := flatDividingSubwalls_aux_stream [33,13,30,13,31] f
  have data : [33,13,30,13,31].map f = L := by
    change [f 33,f 13,f 30,f 13,f 31] = [3,2,(Γ.tail e).val,2,((flatDividingSubwalls_aux_mask Γ (A ∩ Γ.induced D)).head e).val]
    exact congrArg₂ List.cons d (congrArg₂ List.cons two
      (congrArg₂ List.cons a (congrArg₂ List.cons two (congrArg (fun x ↦ [x]) c))))
  have first : flatDividingSubwalls_aux_batch M v (M 29) B L :=
    flatDividingSubwalls_aux_batch.fromStream safe one (h 29 (by decide)) lo room
      (by simp <;> omega) data (fun j eq ↦ h j (by omega))
  have next : v 28 + v 2 = e.val+1 := by
    have prev := flatDividingSubwalls_aux_streamWrite [33,13,30,13,31] f one
      (by rw [show f 29 = M 29 from h _ (by decide)]; exact lo) (by simp <;> omega)
    have start : f 29 = M 29 := h _ (by decide)
    have pos : v 28 = f 28 := prev.keep _ (by decide) (by omega)
    rw [pos,show f 28 = M 28 from h _ (by decide),first.reg lo 2 (by decide),p.net.one,idx]
  have cap := (p.net.edges ▸ bound 6 : m ≤ B)
  exact ⟨first.tick lo (show v 28 + v 2 ≤ B by omega),by
    change update v 28 (v 28 + v 2) 28 = _
    rw [Function.update_self,next]⟩

end

section

open Set

variable {u m : ℕ}

private def flatDividingSubwalls_aux_rowsOf (Γ : Graph (Fin u) (Fin m)) (k : ℕ) :=
  ((List.ofFn (flatDividingSubwalls_aux_record Γ)).take k).flatten

private theorem flatDividingSubwalls_aux_rowsStep (Γ : Graph (Fin u) (Fin m)) (e : Fin m) :
    flatDividingSubwalls_aux_rowsOf Γ (e.val+1) = flatDividingSubwalls_aux_rowsOf Γ e.val ++ flatDividingSubwalls_aux_record Γ e := by
  unfold flatDividingSubwalls_aux_rowsOf
  rw [List.take_succ_eq_append_getElem (by simpa using e.isLt)]
  simp

private theorem flatDividingSubwalls_aux_rowsSize (Γ : Graph (Fin u) (Fin m)) (k : ℕ) (le : k ≤ m) :
    (flatDividingSubwalls_aux_rowsOf Γ k).length = 5*k := by
  induction k with
  | zero => simp [flatDividingSubwalls_aux_rowsOf]
  | succ k ih =>
    rw [flatDividingSubwalls_aux_rowsStep Γ ⟨k,le⟩,List.length_append,ih (by omega),Nat.mul_succ]
    rfl

private theorem flatDividingSubwalls_aux_rowsAll (Γ : Graph (Fin u) (Fin m)) :
    flatDividingSubwalls_aux_rowsOf Γ m = (List.ofFn (flatDividingSubwalls_aux_record Γ)).flatten := by
  unfold flatDividingSubwalls_aux_rowsOf
  rw [List.take_of_length_le (by simp)]

private theorem flatDividingSubwalls_aux_maskLoop :
    ∃ (C : flatDividingSubwalls_aux_blockCode) (c d : ℕ), ∀ {u m} {Γ : Graph (Fin u) (Fin m)}
      {B b : ℕ} {M w : flatDividingSubwalls_aux_mem} {A : Set (Fin m)} {S X D : Set (Fin u)} {l : List ℕ},
      flatDividingSubwalls_aux_columns Γ A S X D B M → M 26+u ≤ b → flatDividingSubwalls_aux_batch M w b B l →
      w 28 = 0 → w 29+5*m ≤ B →
      ∃ z, flatDividingSubwalls_aux_runs C (B^d) w (m*(c+1)+1) z ∧
        flatDividingSubwalls_aux_batch M z b B (l ++ (List.ofFn (flatDividingSubwalls_aux_record (flatDividingSubwalls_aux_mask Γ (A ∩ Γ.induced D)))).flatten) := by
  obtain ⟨C,c,d,run⟩ := flatDividingSubwalls_aux_emitEdgeFast
  refine ⟨flatDividingSubwalls_aux_skip 6 2 (flatDividingSubwalls_aux_repeatLT 28 6 C),c,d+1,?_⟩
  intro u m Γ B b M w A S X D l p fresh h start room
  let Δ := flatDividingSubwalls_aux_mask Γ (A ∩ Γ.induced D)
  have low := p.net.lo
  have big : 38 < b := by omega
  have base := h.pos
  have inc : B ≤ B^(d+1) := Nat.le_self_pow (by omega) _
  have cap : B^d ≤ B^(d+1) := Nat.pow_le_pow_right (by omega) (by omega)
  let I (j : ℕ) (v : flatDividingSubwalls_aux_mem) := flatDividingSubwalls_aux_batch M v b B (l ++ flatDividingSubwalls_aux_rowsOf Δ j) ∧ v 28 = j
  have init : I 0 w := ⟨by simpa [flatDividingSubwalls_aux_rowsOf] using h,start⟩
  have step (j) (hj : j < m) (v) (s : I j v) :
      ∃ z, flatDividingSubwalls_aux_runs C (B^(d+1)) v c z ∧ I (j+1) z := by
    obtain ⟨a,eq⟩ := s
    have pos := a.pos
    rw [List.length_append,flatDividingSubwalls_aux_rowsSize Δ j hj.le] at pos
    obtain ⟨data,idx⟩ := flatDividingSubwalls_aux_emitEdgeSpec (p.lift a fresh) a.bound ⟨j,hj⟩ eq (by omega) (by omega)
    refine ⟨_,(run (by omega) a.bound cap).1,?_,idx⟩
    rw [flatDividingSubwalls_aux_rowsStep Δ ⟨j,hj⟩,← List.append_assoc]
    exact a.append data big
  obtain ⟨z,r,t,_⟩ := flatDividingSubwalls_aux_counted (x := 28) (y := 6) init
    (fun _ _ _ s ↦ ⟨s.1.bound.up inc,s.2,
      (s.1.reg big 6 (by decide)).trans p.net.edges,
      (s.1.reg big 2 (by decide)).trans p.net.one⟩) step
  exact ⟨z,r,by simpa only [flatDividingSubwalls_aux_rowsAll,Δ] using t⟩

end

section

open Set

variable {B u m : ℕ} {Γ : Graph (Fin u) (Fin m)} {A : Set (Fin m)}
    {M : flatDividingSubwalls_aux_mem}

private def flatDividingSubwalls_aux_headerList (u m : ℕ) : List ℕ := [5*m+16,3,3,2,u,4,m]

private def flatDividingSubwalls_aux_headRegs (M : flatDividingSubwalls_aux_mem) :=
  let M := update M 29 (M 19 - M 14)
  let M := update M 30 (16 * M 2)
  let M := update M 31 (M 12 * M 6)
  let M := update M 30 (M 31 + M 30)
  let M := update M 31 (M 2 + M 13)
  update M 32 (M 13 + M 13)

private def flatDividingSubwalls_aux_header (M : flatDividingSubwalls_aux_mem) :=
  let M := flatDividingSubwalls_aux_stream [30,31,31,13,4,32,6] (flatDividingSubwalls_aux_headRegs M)
  update M 28 (M 2 - M 2)

private theorem flatDividingSubwalls_aux_headerFast : flatDividingSubwalls_aux_fast flatDividingSubwalls_aux_header := by
  open flatDividingSubwalls_aux_fast in
    have reg : flatDividingSubwalls_aux_fast flatDividingSubwalls_aux_headRegs :=
      (((((minus 29 19 14).comp (literal 30 16 (by decide))).comp
        (times 31 12 6)).comp (plus 30 31 30)).comp (plus 31 2 13)).comp (plus 32 13 13)
    exact (reg.comp (flatDividingSubwalls_aux_streamFast [30,31,31,13,4,32,6])).comp (minus 28 2 2)

private theorem flatDividingSubwalls_aux_headerSpec (net : flatDividingSubwalls_aux_network Γ A B M)
    (bound : flatDividingSubwalls_aux_bound B M) (zero : M 14 = 0) (fresh : M 26 + u ≤ M 19)
    (room : M 19 + (5*m+17) ≤ B) :
    flatDividingSubwalls_aux_batch M (flatDividingSubwalls_aux_header M) (M 19) B (flatDividingSubwalls_aux_headerList u m) ∧ flatDividingSubwalls_aux_header M 28 = 0 := by
  let v := flatDividingSubwalls_aux_headRegs M
  have high := net.lo
  have pos : v 29 = M 19 := by simp [v,flatDividingSubwalls_aux_headRegs,zero]
  have val : v 30 = 5*m+16 := by simp [v,flatDividingSubwalls_aux_headRegs,net.width,net.edges,net.one]
  have three : v 31 = 3 := by simp [v,flatDividingSubwalls_aux_headRegs,net.one,net.two]
  have four : v 32 = 4 := by simp [v,flatDividingSubwalls_aux_headRegs,net.two]
  have fixed (j) (hj : j < 29 ∨ 32 < j) : v j = M j := by
    simp [v,flatDividingSubwalls_aux_headRegs,show j ≠ 29 by omega,show j ≠ 30 by omega,
      show j ≠ 31 by omega,show j ≠ 32 by omega]
  have safe : flatDividingSubwalls_aux_bound B v := by
    intro j
    by_cases g : j < 29 ∨ 32 < j
    · rw [fixed _ g]; exact bound _
    have : 29 ≤ j := by omega
    have : j ≤ 32 := by omega
    interval_cases j <;> omega
  have a : [30,31,31,13,4,32,6].map v = flatDividingSubwalls_aux_headerList u m := by
    simp [flatDividingSubwalls_aux_headerList,val,three,four,fixed 13 (by decide),fixed 4 (by decide),
      fixed 6 (by decide),net.two,net.vertices,net.edges]
  have h := flatDividingSubwalls_aux_batch.fromStream safe ((fixed 2 (by decide)).trans net.one) pos (by omega)
    (by simp [flatDividingSubwalls_aux_headerList]; omega) (by simp <;> omega) a
    (M := M) (fun j hj ↦ fixed j (by omega))
  unfold flatDividingSubwalls_aux_header
  simp only [tsub_self]
  exact ⟨h.tick (by omega) (Nat.zero_le _),by simp⟩

end

section

open Set

variable {B u m : ℕ} {M : flatDividingSubwalls_aux_mem} {c : Fin 4 → Fin u}

def flatDividingSubwalls_aux_terminals (M : flatDividingSubwalls_aux_mem) (c : Fin 4 → Fin u) :=
  M 0 = (c 0).val ∧ M 16 = (c 1).val ∧ M 17 = (c 2).val ∧ M 18 = (c 3).val

private def flatDividingSubwalls_aux_trailerList (c : Fin 4 → Fin u) : List ℕ :=
  [4,4,2,(c 0).val,2,(c 1).val,2,(c 2).val,2,(c 3).val]

private def flatDividingSubwalls_aux_trailer (M : flatDividingSubwalls_aux_mem) :=
  flatDividingSubwalls_aux_stream [30,30,13,0,13,16,13,17,13,18] (update M 30 (M 13 + M 13))

private theorem flatDividingSubwalls_aux_trailerFast : flatDividingSubwalls_aux_fast flatDividingSubwalls_aux_trailer :=
  (flatDividingSubwalls_aux_fast.plus 30 13 13).comp (flatDividingSubwalls_aux_streamFast [30,30,13,0,13,16,13,17,13,18])

private theorem flatDividingSubwalls_aux_trailerSpec (bound : flatDividingSubwalls_aux_bound B M)
    (one : M 2 = 1) (two : M 13 = 2) (args : flatDividingSubwalls_aux_terminals M c)
    (lo : 38 < M 29) (room : M 29 + 10 ≤ B) :
    flatDividingSubwalls_aux_batch M (flatDividingSubwalls_aux_trailer M) (M 29) B (flatDividingSubwalls_aux_trailerList c) := by
  obtain ⟨h₀,h₁,h₂,h₃⟩ := args
  unfold flatDividingSubwalls_aux_trailer
  refine flatDividingSubwalls_aux_batch.fromStream (js := [30,30,13,0,13,16,13,17,13,18])
    (v := update M 30 (M 13 + M 13)) (ruralDivisions_aux_boundedWrite bound (by omega))
    (by simp [one]) (by simp) lo room (by simp) ?_ ?_
  · simp [flatDividingSubwalls_aux_trailerList,h₀,h₁,h₂,h₃,two]
  intro j hj
  rw [Function.update_of_ne (by omega)]

private theorem flatDividingSubwalls_aux_requestLayout (Γ : Graph (Fin u) (Fin m)) (c : Fin 4 → Fin u) :
    ∃ l, GraphRAM.Layout (ruralDivisions_aux_input Γ c) l ∧
      (flatDividingSubwalls_aux_headerList u m ++ (List.ofFn (flatDividingSubwalls_aux_record Γ)).flatten) ++ flatDividingSubwalls_aux_trailerList c =
        l.length :: l := by
  have ends : GraphRAM.Layout (.vec 4 fun j ↦ .idx (c j).val) (flatDividingSubwalls_aux_trailerList c) := by
    have h := GraphRAM.Layout.vec (f := fun j ↦ .idx (c j).val)
      (a := fun j ↦ [2,(c j).val]) (fun j ↦ .idx _)
    simpa [List.ofFn_succ,flatDividingSubwalls_aux_trailerList] using h
  have edges : GraphRAM.Layout (.vec m fun e ↦ .pair (.idx (Γ.tail e).val) (.idx (Γ.head e).val))
      (4 :: m :: (List.ofFn (flatDividingSubwalls_aux_record Γ)).flatten) :=
    .vec (a := flatDividingSubwalls_aux_record Γ) (fun e ↦ .pair (.idx _) (.idx _))
  refine ⟨_,.pair (.pair (.idx u) edges) ends,?_⟩
  have sz : (List.ofFn (flatDividingSubwalls_aux_record Γ)).flatten.length = 5*m := by
    simpa only [flatDividingSubwalls_aux_rowsAll] using flatDividingSubwalls_aux_rowsSize Γ m le_rfl
  simp [flatDividingSubwalls_aux_headerList,flatDividingSubwalls_aux_trailerList,sz]

private theorem flatDividingSubwalls_aux_batch.tape {w : flatDividingSubwalls_aux_mem} {b : ℕ} {l : List ℕ}
    (h : flatDividingSubwalls_aux_batch M w b B (l.length :: l)) (big : 38 < b)
    (zero : ∀ j, b ≤ j → M j = 0) (j : ℕ) :
    w (b+j) = flatDividingSubwalls_aux_ramStart l j := by
  unfold flatDividingSubwalls_aux_ramStart
  by_cases lt : j < (l.length :: l).length
  · rw [List.getElem?_eq_getElem lt]
    exact h.words ⟨j,lt⟩
  rw [List.getElem?_eq_none (by omega),h.keep _ (by omega) (by omega),zero _ (by omega)]
  rfl

end

section

open Set

-- In the call of (8.1) a single scan suffices to translate the state
-- array into the graph of the compass with its four ordered terminals.
private theorem flatDividingSubwalls_aux_queryProgram :
    ∃ (C : flatDividingSubwalls_aux_blockCode) (a d : ℕ), ∀ {u m h B} {Γ : Graph (Fin u) (Fin m)}
      {S X : Set (Fin u)} {M : flatDividingSubwalls_aux_mem} (W : Wall Γ (h+1))
      (A : Set (Fin m)) (c : Fin 4 → Fin u),
      flatDividingSubwalls_aux_columns Γ A S X (W.compass A) B M → flatDividingSubwalls_aux_bound B M → M 14 = 0 →
      M 26+u ≤ M 19 → M 19 + (5*m+17) ≤ B → flatDividingSubwalls_aux_terminals M c →
      ∃ w src, flatDividingSubwalls_aux_runs C (B^d) M (a*(m+1)) w ∧ GraphRAM.Layout (flatDividingSubwalls_aux_query W A c) src ∧
        flatDividingSubwalls_aux_batch M w (M 19) B (src.length :: src) := by
  obtain ⟨P,s,d,first⟩ := flatDividingSubwalls_aux_headerFast
  obtain ⟨Q,t,e,loop⟩ := flatDividingSubwalls_aux_maskLoop
  obtain ⟨R,v,f,last⟩ := flatDividingSubwalls_aux_trailerFast
  refine ⟨flatDividingSubwalls_aux_seq (flatDividingSubwalls_aux_seq P Q) R,s+(t+1)+1+v,d+e+f,?_⟩
  intro u m h B Γ S X M W A c p bound zero fresh room args
  let Δ := flatDividingSubwalls_aux_mask Γ (A ∩ Γ.induced (W.compass A))
  have low := p.net.lo
  have big : 38 < M 19 := by omega
  obtain ⟨header,start⟩ := flatDividingSubwalls_aux_headerSpec p.net bound zero fresh room
  have hpos : flatDividingSubwalls_aux_header M 29 = M 19 + 7 := header.pos
  obtain ⟨w,run,data⟩ := loop p fresh header start (by omega)
  have sz : (List.ofFn (flatDividingSubwalls_aux_record Δ)).flatten.length = 5*m := by
    simpa only [flatDividingSubwalls_aux_rowsAll] using flatDividingSubwalls_aux_rowsSize Δ m le_rfl
  have pos := data.pos
  change w 29 = M 19 + (flatDividingSubwalls_aux_headerList u m ++ (List.ofFn (flatDividingSubwalls_aux_record Δ)).flatten).length at pos
  rw [List.length_append,sz,show (flatDividingSubwalls_aux_headerList u m).length = 7 by rfl] at pos
  have terms : flatDividingSubwalls_aux_terminals w c := by
    unfold flatDividingSubwalls_aux_terminals
    rw [data.reg big 0 (by decide),data.reg big 16 (by decide),
      data.reg big 17 (by decide),data.reg big 18 (by decide)]
    exact args
  have endData := flatDividingSubwalls_aux_trailerSpec data.bound ((data.reg big _ (by decide)).trans p.net.one)
    ((data.reg big _ (by decide)).trans p.net.two) terms (by omega) (by omega)
  obtain ⟨src,layout,eq⟩ := flatDividingSubwalls_aux_requestLayout Δ c
  have final := data.append endData big
  rw [eq] at final
  refine ⟨_,src,?_,layout,final⟩
  have cap (k) (hk : k ≤ d+e+f) : B^k ≤ B^(d+e+f) :=
    Nat.pow_le_pow_right (by omega) hk
  have r₁ := (first (by omega) bound (cap d (by omega))).1
  have r₂ := flatDividingSubwalls_aux_more run (cap e (by omega))
  have r₃ := (last (by omega) data.bound (cap f (by omega))).1
  apply ruralDivisions_aux_runs.mono (ruralDivisions_aux_runs.seq (ruralDivisions_aux_runs.seq r₁ r₂) r₃)
  rw [Nat.mul_succ (s+(t+1)+1+v) m,mul_comm m]
  have := Nat.mul_le_mul_right m (show t+1 ≤ s+(t+1)+1+v by omega)
  omega

end

section

open Set

structure flatDividingSubwalls_aux_returned (M w : flatDividingSubwalls_aux_mem) (B : ℕ) (dst : List ℕ) : Prop where
  bound : flatDividingSubwalls_aux_bound B w
  keep : ∀ j, j < M 19 → (j < 19 ∨ 25 < j) → (j < 28 ∨ 34 < j) → w j = M j
  clear : ∀ j, B < j → w (M 19 + j) = 0
  len : w (M 19) = dst.length
  entry : ∀ j : Fin dst.length, w (M 19 + (j.val+1)) = dst.get j

def flatDividingSubwalls_aux_survey {u m h} {Γ : Graph (Fin u) (Fin m)}
    (C : flatDividingSubwalls_aux_blockCode) (a d : ℕ) (W : Wall Γ (h+1)) (A : Set (Fin m)) (c : Fin 4 → Fin u)
    (accept : Value → Prop) :=
  ∀ {S X : Set (Fin u)} {B M},
    flatDividingSubwalls_aux_columns Γ A S X (W.compass A) B M → flatDividingSubwalls_aux_bound B M → M 14 = 0 →
    M 26+u ≤ M 19 → M 19 + (5*m+17) ≤ B → flatDividingSubwalls_aux_terminals M c →
    (∀ j, M 19 ≤ j → M j = 0) → (u+m+2)^d ≤ B →
    ∃ w dst out, flatDividingSubwalls_aux_runs C (B^d) M (a*(u+1)*(m+u+1)) w ∧
      flatDividingSubwalls_aux_returned M w B dst ∧ GraphRAM.Layout out dst ∧ accept out

theorem flatDividingSubwalls_aux_surveyProgram :
    ∃ (build : flatDividingSubwalls_aux_blockCode) (k f : ℕ), ∀ {u m h} {Γ : Graph (Fin u) (Fin m)}
      {C : flatDividingSubwalls_aux_blockCode} {a d} (W : Wall Γ (h+1)) (A : Set (Fin m)) (c : Fin 4 → Fin u) {accept},
      flatDividingSubwalls_aux_procedure C a d u m (flatDividingSubwalls_aux_query W A c) accept →
      flatDividingSubwalls_aux_survey (flatDividingSubwalls_aux_seq build C) (k+a) (f+d) W A c accept := by
  obtain ⟨build,k,f,query⟩ := flatDividingSubwalls_aux_queryProgram
  refine ⟨build,k,f,?_⟩
  intro u m h Γ C a d W A c accept call S X B M p bound zero fresh room args blank large
  have low := p.net.lo
  have big : 38 < M 19 := by omega
  have wide : (u+m+2)^d ≤ B :=
    le_trans (Nat.pow_le_pow_right (by omega) (by omega)) large
  obtain ⟨v,src,r,layout,data⟩ := query W A c p bound zero fresh room args
  obtain ⟨w,dst,out,s,bw,keep,clear,len,entries,outLayout,ok⟩ :=
    call data.bound (by omega) ((data.reg big 2 (by decide)).trans p.net.one)
      (data.reg big 19 (by decide)) wide layout (data.tape big blank)
  have r' := flatDividingSubwalls_aux_more r (show B^f ≤ B^(f+d) from Nat.pow_le_pow_right (by omega) (by omega))
  have s' := flatDividingSubwalls_aux_more s (show B^d ≤ B^(f+d) from Nat.pow_le_pow_right (by omega) (by omega))
  refine ⟨w,dst,out,ruralDivisions_aux_runs.mono (ruralDivisions_aux_runs.seq r' s') ?_,
    ⟨bw,?_,clear,len,entries⟩,outLayout,ok⟩
  · rw [add_mul,add_mul]
    have km : k*(m+1) ≤ k*(u+1)*(m+u+1) :=
      Nat.mul_le_mul (Nat.le_mul_of_pos_right k (by omega)) (by omega)
    exact Nat.add_le_add km le_rfl
  intro j hj free stable
  exact (keep _ hj free).trans (data.keep _ stable (.inl hj))

-- Graph Minors XIII (9.7). The test and the positive search have
-- separate code and use the same masked graph and terminal convention.
private theorem flatDividingSubwalls_aux_surveyBoth :
    ∃ (T R : flatDividingSubwalls_aux_blockCode) (a b d e : ℕ),
      ∀ {u m h : ℕ} {Γ : Graph (Fin u) (Fin m)}
        (W : Wall Γ (h+1)) (A : Set (Fin m)) (c : Fin 4 → Fin u), fullWall W → W.corners c →
      flatDividingSubwalls_aux_survey T a d W A c
        (fun out ↦ ∃ flag : Bool, out = .bit flag ∧ (flag = true ↔ ¬ W.flat A)) ∧
      (¬ W.flat A → flatDividingSubwalls_aux_survey R b e W A c
        (fun out ↦ ∃ P Q : Path Γ, flatDividingSubwalls_aux_cross W A c P Q ∧
          out = .pair (ruralDivisions_aux_pathCode P) (ruralDivisions_aux_pathCode Q))) := by
  obtain ⟨T,R,a,b,d,e,runs⟩ := flatDividingSubwalls_aux_inspectPrograms
  obtain ⟨prefixCode,k,f,prep⟩ := flatDividingSubwalls_aux_surveyProgram
  refine ⟨flatDividingSubwalls_aux_seq prefixCode T,flatDividingSubwalls_aux_seq prefixCode R,k+a,k+b,f+d,f+e,?_⟩
  intro u m h Γ W A c full corners
  obtain ⟨test,search⟩ := runs W A c full corners
  exact ⟨prep W A c test,fun bad ↦ prep W A c (search bad)⟩

end

section

open Set

variable {u m B : ℕ} {Γ : Graph (Fin u) (Fin m)} {A : Set (Fin m)}
    {S X D : Set (Fin u)} {M w : flatDividingSubwalls_aux_mem}

theorem flatDividingSubwalls_aux_columns.ofVisit (net : flatDividingSubwalls_aux_network Γ A B M) (vis : flatDividingSubwalls_aux_visiting M S X w)
    (inside : ∀ v : Fin u, w (M 26 + v.val) ≠ 1 ↔ v ∈ D) :
    flatDividingSubwalls_aux_columns Γ A S X D B w := by
  have reg := vis.reg net
  have low := net.low
  have gap := net.edgeSpace
  have base := reg 26 (by decide)
  have flag := reg 27 (by decide)
  refine ⟨⟨(reg _ (by decide)).trans net.one,(reg _ (by decide)).trans net.two,
    (reg _ (by decide)).trans net.width,(reg _ (by decide)).trans net.start,
    (reg _ (by decide)).trans net.vertices,(reg _ (by decide)).trans net.edges,
    by rw [flag]; exact low,by rw [flag,base]; exact gap,by rw [base]; exact net.room,
    ?_,?_,?_⟩,⟨vis.sub,fun _ _ _ ↦ rfl,?_⟩,?_⟩
  · intro e
    exact (vis.fixed _ (by omega) (by omega)).trans (net.tail e)
  · intro e
    exact (vis.fixed _ (by omega) (by omega)).trans (net.head e)
  · intro e
    rw [flag,vis.fixed _ (by omega) (by omega),net.flags]
  · intro v
    rw [base,vis.states]
  intro v
  rw [base,inside]

private theorem flatDividingSubwalls_aux_visiting.save (net : flatDividingSubwalls_aux_network Γ A B M) (vis : flatDividingSubwalls_aux_visiting M S X w) :
    flatDividingSubwalls_aux_visiting (update M 36 (w 29)) S X (update w 36 (w 29)) := by
  have := net.lo
  refine ⟨vis.sub,?_,?_⟩
  · intro j free out
    by_cases eq : j = 36
    · simp [eq]
    simp only [Function.update_of_ne eq]
    exact vis.fixed _ free (by simpa using out)
  intro v
  simp only [show update M 36 (w 29) 26 = M 26 by simp]
  rw [Function.update_of_ne (by omega),vis.states]

private theorem flatDividingSubwalls_aux_network.save (net : flatDividingSubwalls_aux_network Γ A B M) (x : ℕ) :
    flatDividingSubwalls_aux_network Γ A B (update M 36 x) := by
  have low := net.low
  refine ⟨net.one,net.two,net.width,net.start,net.vertices,net.edges,net.low,
    net.edgeSpace,net.room,?_,?_,?_⟩
  · intro e
    rw [Function.update_of_ne (by omega),net.tail]
  · intro e
    rw [Function.update_of_ne (by omega),net.head]
  intro e
  rw [show update M 36 x 27 = M 27 by simp,Function.update_of_ne (by omega),net.flags]

end

section

open Set

-- Start with the seed, allowed edges and outside mask of a single subwall.
-- Cells 36 and 37 hold the dividing verdict and the address of the reply bit.
structure flatDividingSubwalls_aux_readyWall {u m r h} {Γ : Graph (Fin u) (Fin m)}
    (H : Wall Γ r) (W : Wall Γ (h+1)) (A : Set (Fin m)) (c : Fin 4 → Fin u)
    (B : ℕ) (M : flatDividingSubwalls_aux_mem) : Prop where
  net : flatDividingSubwalls_aux_network Γ A B M
  bound : flatDividingSubwalls_aux_bound B M
  zero : M 14 = 0
  seed : flatDividingSubwalls_aux_visiting M W.rimᶜ (W.vertices \ W.rim) M
  mask : flatDividingSubwalls_aux_maskOf M (H.vertices \ W.vertices)
  args : flatDividingSubwalls_aux_terminals M c
  fresh : M 26 + u ≤ M 19
  room : M 19 + (5*m+17) ≤ B
  pointer : M 37 = M 19+1
  blank : ∀ j, M 19 ≤ j → M j = 0

structure flatDividingSubwalls_aux_checkedWall {u m r h} {Γ : Graph (Fin u) (Fin m)}
    (H : Wall Γ r) (W : Wall Γ (h+1)) (A : Set (Fin m)) (B : ℕ)
    (M z : flatDividingSubwalls_aux_mem) : Prop where
  bound : flatDividingSubwalls_aux_bound B z
  keep : ∀ j, j < M 19 → (j < 19 ∨ 25 < j) → (j < 28 ∨ 34 < j) → j ≠ 36 →
    (j < M 26 ∨ M 26+u ≤ j) → z j = M j
  clear : ∀ j, M 19+B < j → z j = 0
  compass : ∀ v : Fin u, z (M 26 + v.val) ≠ 1 ↔ v ∈ W.compass A
  div : z 36 = 0 ↔ dividing H W A
  flat : z (z 37) = 0 ↔ W.flat A

end

section

open Set

-- From the seeded columns the same scan finds the compass and decides
-- division. Store that verdict before using the cursor for the cross test.
theorem flatDividingSubwalls_aux_checkWall :
    ∃ (C : flatDividingSubwalls_aux_blockCode) (a d : ℕ), ∀ {u m h r B} {Γ : Graph (Fin u) (Fin m)}
      {H : Wall Γ r} {W : Wall Γ (h+1)} {A : Set (Fin m)} {c : Fin 4 → Fin u} {M},
      subwall H W → W.corners c → flatDividingSubwalls_aux_readyWall H W A c B M → (u+m+2)^d ≤ B →
      ∃ z, flatDividingSubwalls_aux_runs C (B^d) M (a*(u+1)*(m+u+1)) z ∧ flatDividingSubwalls_aux_checkedWall H W A B M z := by
  obtain ⟨F,f,g,div⟩ := flatDividingSubwalls_aux_divProgram
  obtain ⟨T,_,a,_,d,_,test⟩ := flatDividingSubwalls_aux_surveyBoth
  refine ⟨flatDividingSubwalls_aux_seq (flatDividingSubwalls_aux_seq F (flatDividingSubwalls_aux_op (.add 36 29 14))) T,f+1+a,g+1+d,?_⟩
  intro u m h r B Γ H W A c M sub hc ready large
  have low := ready.net.lo
  have fresh := ready.fresh
  have room := ready.room
  have cap (k : ℕ) (le : k ≤ g+1+d) : B^k ≤ B^(g+1+d) :=
    Nat.pow_le_pow_right (by omega) le
  obtain ⟨v,run,bv,vis,flag,inside⟩ :=
    div sub ready.net ready.seed ready.bound ready.mask
  have reg := vis.reg ready.net
  have zero : v 14 = 0 := (reg 14 (by decide)).trans ready.zero
  let w := update v 36 (v 29)
  have save : flatDividingSubwalls_aux_runs (flatDividingSubwalls_aux_op (.add 36 29 14)) B v 1 w :=
    ruralDivisions_aux_runs.write bv (bv 29) (fun _ ↦ by simp [GraphRAM.step,zero,w])
  have cols := flatDividingSubwalls_aux_columns.ofVisit (ready.net.save (v 29)) (vis.save ready.net)
    (D := W.compass A) (fun x ↦ by
      rw [show update M 36 (v 29) 26 = M 26 by simp,Function.update_of_ne (by omega)]
      exact inside x)
  have base : w 19 = M 19 := reg _ (by decide)
  have addr : w 26 = M 26 := reg _ (by decide)
  have args : flatDividingSubwalls_aux_terminals w c := by
    unfold flatDividingSubwalls_aux_terminals
    rw [show w 0 = M 0 from reg 0 (by decide),show w 16 = M 16 from reg 16 (by decide),
      show w 17 = M 17 from reg 17 (by decide),show w 18 = M 18 from reg 18 (by decide)]
    exact ready.args
  have clear (j) (hj : w 19 ≤ j) : w j = 0 := by
    unfold w
    rw [Function.update_of_ne (by omega),vis.fixed _ (by omega) (by omega),ready.blank _ (by omega)]
  have wide : (u+m+2)^d ≤ B := le_trans (Nat.pow_le_pow_right (by omega) (by omega)) large
  obtain ⟨z,dst,out,survey,ret,layout,bit,rfl,verdict⟩ :=
    (test W A c sub.1 hc).1 (M := w) cols (ruralDivisions_aux_boundedWrite bv (bv 29)) zero
      (by rw [base,addr]; exact fresh) (by rw [base]; exact room) args clear wide
  have inc : B ≤ B^(g+1+d) := Nat.le_self_pow (by omega) _
  have total := ruralDivisions_aux_runs.seq (ruralDivisions_aux_runs.seq (flatDividingSubwalls_aux_more run (cap g (by omega)))
    (flatDividingSubwalls_aux_more save inc)) (flatDividingSubwalls_aux_more survey (cap d (by omega)))
  have kept (j) (hj : j < M 19) (free : j < 19 ∨ 25 < j) (tmp : j < 28 ∨ 34 < j) :
      z j = w j := ret.keep j (by omega) free tmp
  refine ⟨z,ruralDivisions_aux_runs.mono total ?_,ret.bound,?_,?_,?_,?_,?_⟩
  · rw [add_mul,add_mul,add_mul,add_mul,one_mul]
    have : 1 ≤ (u+1)*(m+u+1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
    omega
  · intro j a b c d e
    rw [kept j a b c,show w j = v j from Function.update_of_ne d _ _,vis.fixed j c e]
  · intro j hj
    have e := ret.clear (j-w 19) (by omega)
    rwa [Nat.add_sub_of_le (by omega)] at e
  · intro x
    rw [kept _ (by omega) (by omega) (by omega)]
    unfold w
    rw [Function.update_of_ne (by omega)]
    exact inside x
  · rw [kept 36 (by omega) (by decide) (by decide),show w 36 = v 29 by simp [w]]
    exact flag
  have pt : z 37 = w 19+1 := by
    rw [kept 37 (by omega) (by decide) (by decide),base]
    exact (vis.fixed 37 (by decide) (by omega)).trans ready.pointer
  have eq := ruralDivisions_aux_uniqueLayout layout (.bit bit)
  subst dst
  have hit : z (w 19 + 1) = bit.toNat := ret.entry ⟨0,by simp⟩
  rw [pt,hit]
  cases bit <;> simp at verdict ⊢ <;> exact verdict

end

section

-- Fix the answer after the search, with neither the answer nor a
-- memory bound supplied to the code as additional input.
def flatDividingSubwalls_aux_accepted (p t h : ℕ) (i : flatDividingSubwalls_aux_inp r) (m : flatDividingSubwalls_aux_mem) :=
  ∃ out l, flatAnswer i.H p t h out ∧ GraphRAM.Layout out l ∧
    flatDividingSubwalls_aux_staged l (flatDividingSubwalls_aux_capacity p t) i m

theorem flatDividingSubwalls_aux_acceptRun {p t h : ℕ}
    (code : flatDividingSubwalls_aux_schedule r (flatDividingSubwalls_aux_clean (flatDividingSubwalls_aux_capacity p t)) (flatDividingSubwalls_aux_accepted p t h)) :
    ∃ y, flatDividingSubwalls_aux_graphRun r y ∧ ∀ i, flatAnswer i.H p t h (y i) := by
  obtain ⟨A,c,d,run⟩ := (flatDividingSubwalls_aux_cleanPass _).schedule.seq code
  have bounds (i : flatDividingSubwalls_aux_inp r) : ∃ n, flatDividingSubwalls_aux_origin i ≤ n ∧ flatDividingSubwalls_aux_bound n (flatDividingSubwalls_aux_inputMemory i) :=
    ⟨flatDividingSubwalls_aux_origin i + 2*(r+1),by omega,flatDividingSubwalls_aux_inputBound i (by omega) (by omega)⟩
  have initial (i : flatDividingSubwalls_aux_inp r) := Nat.find_spec (bounds i)
  choose w trace safe result using fun i ↦
    run i (initial i).1 (initial i).2 (show flatDividingSubwalls_aux_begin i (flatDividingSubwalls_aux_inputMemory i) from rfl)
  unfold flatDividingSubwalls_aux_accepted at result
  choose out l ok layout data using result
  have stage : flatDividingSubwalls_aux_schedule r flatDividingSubwalls_aux_begin (fun i ↦ flatDividingSubwalls_aux_staged (l i) (flatDividingSubwalls_aux_capacity p t) i) := by
    refine ⟨A,c,d,?_⟩
    intro i n m lo b pre
    change m = flatDividingSubwalls_aux_inputMemory i at pre
    subst m
    have up := Nat.pow_le_pow_left (Nat.find_min' (bounds i) ⟨lo,b⟩) d
    exact ⟨w i,flatDividingSubwalls_aux_more (trace i) up,(safe i).up up,data i⟩
  have length (i) : (l i).length ≤ flatDividingSubwalls_aux_capacity p t * (i.u+i.m+1) := by
    obtain ⟨_,b,w⟩ := flatDividingSubwalls_aux_fit.answer (ok i)
    rwa [ruralDivisions_aux_uniqueLayout (layout i) b]
  have endPass := (flatDividingSubwalls_aux_movePass length).seq (flatDividingSubwalls_aux_endPass l)
  exact ⟨out,(stage.seq endPass.schedule).run layout (fun i ↦ flatDividingSubwalls_aux_outShape (ok i)),ok⟩

end

section

variable {p t : ℕ} {P Q R : flatDividingSubwalls_aux_inp r → flatDividingSubwalls_aux_mem → Prop}

theorem flatDividingSubwalls_aux_schedule.strengthen (a : flatDividingSubwalls_aux_schedule r P R)
    (pre : ∀ i m, Q i m → P i m) : flatDividingSubwalls_aux_schedule r Q R := by
  obtain ⟨C,c,d,run⟩ := a
  refine ⟨C,c,d,?_⟩
  intro i n m lo b h
  exact run i lo b (pre i _ h)

theorem flatDividingSubwalls_aux_schedule.weaken (a : flatDividingSubwalls_aux_schedule r P Q)
    (post : ∀ i m, Q i m → R i m) : flatDividingSubwalls_aux_schedule r P R := by
  obtain ⟨C,c,d,run⟩ := a
  refine ⟨C,c,d,?_⟩
  intro i n m lo b h
  obtain ⟨z,s,bz,e⟩ := run i lo b h
  exact ⟨z,s,bz,post i z e⟩

theorem flatDividingSubwalls_aux_schedule.restrict (a : flatDividingSubwalls_aux_schedule r P Q) (F : flatDividingSubwalls_aux_inp r → Prop) :
    flatDividingSubwalls_aux_schedule r (fun i m ↦ P i m ∧ F i) (fun i m ↦ Q i m ∧ F i) := by
  obtain ⟨C,c,d,run⟩ := a
  refine ⟨C,c,d,?_⟩
  intro i n m lo b h
  obtain ⟨z,s,bz,e⟩ := run i lo b h.1
  exact ⟨z,s,bz,e,h.2⟩

private theorem flatDividingSubwalls_aux_accepted.restore {i : flatDividingSubwalls_aux_inp r} {m}
    (ok : flatDividingSubwalls_aux_accepted p t h i m) : m 2 = 1 ∧ flatDividingSubwalls_aux_accepted p t h i (update m 3 2) := by
  obtain ⟨v,l,f,a,z⟩ := ok
  refine ⟨z.unit,v,l,f,a,z.unit,z.base,z.pos,z.apart,?_⟩
  intro j
  have := z.apart
  rw [Function.update_of_ne (by omega),z.words]

-- A failed test runs the right branch and raises the flag above the
-- unit. This skips the other branch even if the right branch used the flag.
theorem flatDividingSubwalls_aux_schedule.branch (one : ∀ i M, P i M → M 2 = 1)
    (yes : flatDividingSubwalls_aux_schedule r (fun i M ↦ P i M ∧ M 3 = 0) (flatDividingSubwalls_aux_accepted p t h))
    (no : flatDividingSubwalls_aux_schedule r (fun i M ↦ P i M ∧ M 3 ≠ 0) (flatDividingSubwalls_aux_accepted p t h)) :
    flatDividingSubwalls_aux_schedule r P (flatDividingSubwalls_aux_accepted p t h) := by
  obtain ⟨A,a,d,left⟩ := yes
  obtain ⟨C,c,e,right⟩ := no
  let F := flatDividingSubwalls_aux_seq C (flatDividingSubwalls_aux_op (.add 3 2 2))
  refine ⟨flatDividingSubwalls_aux_seq (flatDividingSubwalls_aux_skip 3 2 F) (flatDividingSubwalls_aux_skip 2 3 A),a+c+3,d+e+1,?_⟩
  intro i n m lo b pre
  have unit := one i m pre
  have size : 2 ≤ n := by unfold flatDividingSubwalls_aux_origin at lo; omega
  have inc : n ≤ n^(d+e+1) := Nat.le_self_pow (by omega) _
  have bound := b.up inc
  have room : 3 ≤ 3*(i.u+1)*(i.m+i.u+1) :=
    le_trans (Nat.le_mul_of_pos_right _ (by omega)) (Nat.le_mul_of_pos_right _ (by omega))
  by_cases hit : m 3 = 0
  · obtain ⟨w,r,bw,ok⟩ := left i lo b ⟨pre,hit⟩
    have cap : n^d ≤ n^(d+e+1) := Nat.pow_le_pow_right (by omega) (by omega)
    have first := ruralDivisions_aux_runs.skip (a := F) bound (show m 3 < m 2 by omega)
    have last := ruralDivisions_aux_runs.enter bound (show m 3 ≤ m 2 by omega) (flatDividingSubwalls_aux_more r cap)
    refine ⟨w,ruralDivisions_aux_runs.mono (ruralDivisions_aux_runs.seq first last) ?_,bw.up cap,ok⟩
    simp only [add_mul]
    omega
  obtain ⟨w,r,bw,ok⟩ := right i lo b ⟨pre,hit⟩
  have cap : n^e ≤ n^(d+e+1) := Nat.pow_le_pow_right (by omega) (by omega)
  have wide := bw.up cap
  obtain ⟨unit',ans⟩ := ok.restore
  have two : 2 ≤ n^(d+e+1) := size.trans inc
  have set := ruralDivisions_aux_runs.write (op := .add 3 2 2) (j := 3) wide two
    (fun _ ↦ by simp [GraphRAM.step,unit'])
  have lastBound := ruralDivisions_aux_boundedWrite (j := 3) wide two
  have first := ruralDivisions_aux_runs.enter bound (show m 2 ≤ m 3 by omega) (ruralDivisions_aux_runs.seq (flatDividingSubwalls_aux_more r cap) set)
  have last := ruralDivisions_aux_runs.skip (a := A) lastBound (show update w 3 2 2 < update w 3 2 3 by simp [unit'])
  refine ⟨_,ruralDivisions_aux_runs.mono (ruralDivisions_aux_runs.seq first last) ?_,lastBound,ans⟩
  simp only [add_mul]
  omega

end
end GroupOptimization.DeltaModularIP.Disk
end
