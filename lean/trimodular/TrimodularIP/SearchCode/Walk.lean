import TrimodularIP.SearchCode.Binary
import TrimodularIP.SearchCode.Grid

/-!
# The finite walk as a counted integer-machine loop

The register pair either stores an answer or a rounded grid point. No
iteration reads an answer as a cut. The body does no further query work
after halting. We derive a common size bound for all these registers from
the grid denominator and the time bound on a single invocation.
-/

noncomputable section
namespace GroupOptimization.TrimodularIP.Margin.Code

open GroupSFM.Machine GroupConstrainedIP
variable {k : ℕ}

def encode : Reply k Value → Value
  | .inl a => withResult a
  | .inr y => .pair (.bit false) (.rats y)

def output : Option Value → Value
  | some a => withResult a
  | none => noResult

def finish : Reply k Value → Option Value
  | .inl a => some a
  | .inr _ => none

def move (y : Query k) : Reply k Value → Reply k Value
  | .inl a => .inl a
  | .inr b => .inr (step y b)

def advance (f : Query k → Reply k Value) : Reply k Value → Reply k Value
  | .inl a => .inl a
  | .inr y => move y (f y)

def state (f : Query k → Reply k Value) (j : ℕ) := (advance f)^[j] (.inr 0)

theorem finish_walk (f : Query k → Reply k Value) (j : ℕ) (y : Query k) :
    finish ((advance f)^[j] (.inr y)) = walk f j y := by
  induction j generalizing y with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply,advance,walk]
    cases h : f y with
    | inl a =>
      rw [move,Function.iterate_fixed (show advance f (.inl a) = .inl a from rfl)]
      rfl
    | inr b => exact ih _

theorem state_spec (f : Query k → Reply k Value) (j : ℕ) :
    (∃ y, OnGrid y ∧ state f j = .inr y) ∨
      ∃ y a, OnGrid y ∧ state f j = .inl a ∧ f y = .inl a := by
  induction j with
  | zero => exact .inl ⟨0,fun _ ↦ ⟨0,Nat.zero_le _,by simp⟩,rfl⟩
  | succ j ih =>
    have e : state f (j+1) = advance f (state f j) := Function.iterate_succ_apply' ..
    have active (y : Query k) (hy : OnGrid y) (he : state f j = .inr y) :
        (∃ z, OnGrid z ∧ state f (j+1) = .inr z) ∨
          ∃ z a, OnGrid z ∧ state f (j+1) = .inl a ∧ f z = .inl a := by
      rw [e,he,advance]
      cases h : f y with
      | inl a => exact .inr ⟨y,a,hy,rfl,h⟩
      | inr b => exact .inl ⟨_,step_grid y b,rfl⟩
    rcases ih with ⟨y,hy,he⟩ | ⟨y,a,hy,he,h⟩
    · exact active _ hy he
    exact .inr ⟨y,a,hy,by rw [e,he]; rfl,h⟩

section
variable {Ω : Type} {K : Ω → ℕ} {x : Ω → Value}
  {f : ∀ u, Query (K u) → Reply (K u) Value}

def Grid (K : Ω → ℕ) := (u : Ω) × {y : Query (K u) // OnGrid y}

def TimedStep (x : Ω → Value) (f : ∀ u, Query (K u) → Reply (K u) Value) :=
  Binary (fun i : Grid K ↦ .pair (x i.1) (.rats i.2.1))
    (fun i ↦ encode (f i.1 i.2.1))

theorem state_size (hf : TimedStep x f) (hk : Time (fun u ↦ size (x u)) K)
    (j : Ω → ℕ) :
    Time (fun i : Steps j ↦ size (x i.1)) (fun i ↦ size (encode (state (f i.1) i.2.val))) := by
  obtain ⟨d,hd⟩ := (Binary.sized hf).bound
  let N := fun u ↦ size (x u)
  let g := fun u ↦ K u + K u + 1 + (mesh (K u) + mesh (K u) + 4)
  have hm : Time N (fun u ↦ mesh (K u)) := (Small.const 64).mul (hk.pow 4)
  have hg : Time N g := ((hk.add hk).add (.const 1)).add ((hm.add hm).add (.const 4))
  have bound (u) (y : Query (K u)) (hy : OnGrid y) : size (.rats y) ≤ g u := by
    rw [size,Value.rats_words]
    exact Nat.add_le_add_left (grid_width hy) _
  have ht : Time N (fun u ↦ (size (x u) + g u + 1 + 2)^d) :=
    (((Small.base.add hg).add (.const 1)).add (.const 2)).pow d
  refine (((hg.add (.const 2)).max ht).pull Sigma.fst).mono fun i ↦ ?_
  rcases state_spec (f i.1) i.2.val with ⟨y,hy,e⟩ | ⟨y,a,hy,e,h⟩
  · rw [e,encode]
    apply le_max_of_le_left
    have := bound i.1 y hy
    simp only [size,Value.words,Value.width] at *
    omega
  rw [e,← h]
  exact le_max_of_le_right ((hd ⟨i.1,y,hy⟩).trans
    (Nat.pow_le_pow_left (Nat.add_le_add_right ((size_pair ..).trans
      (Nat.add_le_add_right (Nat.add_le_add_left (bound _ _ hy) _) _)) _) _))

theorem encode_parts {r : ∀ u, Reply (K u) Value}
    (h : Binary x (fun u ↦ encode (r u))) :
    Binary x (fun u ↦ .pair (.bit (decide ((r u).isLeft = true)))
      ((r u).elim id Value.rats)) :=
  h.congr fun u ↦ by cases r u <;> rfl

theorem encode_right {r : ∀ u, Reply (K u) Value}
    (h : Binary x (fun u ↦ encode (r u))) (hr : ∀ u, ¬(r u).isLeft = true) :
    ∃ y : ∀ u, Query (K u), (∀ u, r u = .inr (y u)) ∧
      Binary x (fun u ↦ .rats (y u)) := by
  have e (u) : ∃ y, r u = .inr y := by
    specialize hr u
    cases e : r u <;> simp [e] at *
  choose y he using e
  exact ⟨y,he,(encode_parts h).snd.congr fun u ↦ by rw [he]; rfl⟩

theorem moveCode {r : ∀ u, Reply (K u) Value} {y : ∀ u, Query (K u)}
    (seed : Binary x (fun _ ↦ Seed.seed true)) (pos : ∀ u, 0 < K u)
    (hy : Binary x (fun u ↦ .rats (y u))) (h : Binary x (fun u ↦ encode (r u))) :
    Binary x (fun u ↦ encode (move (y u) (r u))) := by
  apply Binary.split (encode_parts h).fst
  · exact (h.pull Subtype.val).congr fun i ↦ by
      have hi := i.2
      cases e : r i.1 <;> simp [e,move] at *
  obtain ⟨a,ha,hc⟩ := encode_right (h.pull (Subtype.val (p := fun u ↦ ¬(r u).isLeft = true)))
    (fun i ↦ i.2)
  have hu := seed.pull (Subtype.val (p := fun u ↦ ¬(r u).isLeft = true))
  refine (Binary.map hu ((hy.pull Subtype.val).pair hc)
    (fun D g ↦ (Run.no D).both (stepCode g.fst g.snd (fun i ↦ pos i.1)))).congr fun i ↦ ?_
  rw [ha i]
  rfl

theorem advanceCode {r : ∀ u, Reply (K u) Value} (hf : TimedStep x f)
    (seed : Binary x (fun _ ↦ Seed.seed true)) (pos : ∀ u, 0 < K u)
    (hgrid : ∀ u y, r u = .inr y → OnGrid y)
    {src : Ω → Value} (hx : Binary src x) (hr : Binary src (fun u ↦ encode (r u))) :
    Binary src (fun u ↦ encode (advance (f u) (r u))) := by
  apply Binary.split (encode_parts hr).fst
  · exact (hr.pull Subtype.val).congr fun i ↦ by
      have hi := i.2
      cases e : r i.1 <;> simp [e,advance] at *
  let π := Subtype.val (p := fun u ↦ ¬(r u).isLeft = true)
  obtain ⟨y,hy,hc⟩ := encode_right (hr.pull π) (fun i ↦ i.2)
  let idx := fun i ↦ (⟨π i, y i, hgrid (π i) (y i) (hy i)⟩ : Grid K)
  have one := ((hx.pull π).pair hc).seq (Binary.pull hf idx)
  have arg := Binary.arg (fun i ↦ .pair (Seed.seed true) (.rats (y i)))
    (fun i ↦ encode (f (π i) (y i)))
  have out := moveCode (r := fun i ↦ f (π i) (y i)) arg.fst.fst
    (fun i ↦ pos (π i)) arg.fst.snd arg.snd
  refine ((((hx.pull π).seq (seed.pull π)).pair hc).pair one).seq out |>.congr fun i ↦ ?_
  rw [hy i]
  rfl

theorem outputCode {r : ∀ u, Reply (K u) Value}
    (seed : Binary x (fun _ ↦ Seed.seed true)) (h : Binary x (fun u ↦ encode (r u))) :
    Binary x (fun u ↦ output (finish (r u))) := by
  refine Binary.map seed (encode_parts h) fun D g ↦ ?_
  refine (g.fst.ite g ((Run.no D).both (.no D))).congr fun u ↦ ?_
  cases r u <;> rfl

theorem walkCode (hf : TimedStep x f) (seed : Binary x (fun _ ↦ Seed.seed true))
    (hk : Binary x (fun u ↦ .idx (K u))) (pos : ∀ u, 0 < K u) :
    Binary x (fun u ↦ output (walk (f u) (32 * K u ^ 4 + 1) 0)) := by
  let j := fun u ↦ 32 * K u ^ 4 + 1
  have count : Binary x (fun u ↦ .idx (j u)) :=
    Binary.map seed hk fun D a ↦ ((Run.const D 32).mul (fourth a)).add (.one D)
  have init : Binary x (fun u ↦ encode (state (f u) 0)) :=
    Binary.map seed hk fun D a ↦ (Run.no D).both (a.vector fun F _ _ ↦ Run.zeroQ F)
  let r := fun i : Steps j ↦ state (f i.1) i.2.val
  have hgrid (i : Steps j) (y) (e : r i = .inr y) : OnGrid y := by
    rcases state_spec (f i.1) i.2.val with ⟨a,ha,h⟩ | ⟨_,_,_,h,_⟩
    · exact Sum.inr.inj (h.symm.trans e) ▸ ha
    cases h.symm.trans e
  have out : Binary x (fun u ↦ encode (state (f u) (j u))) := by
    refine Binary.loop (v := fun u t ↦ encode (state (f u) t)) count init
      (state_size hf (Program.indexBound hk) j) ?_
    have arg := Binary.arg (fun i : Steps j ↦ x i.1)
      (fun i ↦ .pair (.idx i.2.val) (encode (r i)))
    have hf' : TimedStep (fun i : Steps j ↦ x i.1) (fun i ↦ f i.1) :=
      Binary.pull hf (fun i : Grid (fun i : Steps j ↦ K i.1) ↦ ⟨i.1.1,i.2⟩)
    refine (advanceCode hf' (seed.pull Sigma.fst) (fun i ↦ pos i.1)
      hgrid arg.fst arg.snd.snd).congr fun i ↦ ?_
    exact congrArg encode (Function.iterate_succ_apply' ..).symm
  exact (outputCode seed out).congr fun u ↦ congrArg output (finish_walk ..)

end
end GroupOptimization.TrimodularIP.Margin.Code
