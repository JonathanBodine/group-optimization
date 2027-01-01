import GeneralDeltaIP.Paper4.Patch

/-! # Soundness of any completed sequence of failed wing tests -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S4.Pruning

open Binary DisplayTree Cap Saturation
open scoped Classical

variable {n m k D b w : ℕ} {A : Tree n m k} {u : Fin m}
  {O V : Rational n} {U : DisplayTree.Space n} {s : Actions k}

inductive Trace (A : Tree n m k) (u : Fin m) :
    Rational n → DisplayTree.Space n → Actions k → Prop
  | done {V : Rational n} {U : DisplayTree.Space n} (ok : ∀ j, A.meets u j → clean V U (↑(A.away u j))) : Trace A u V U []
  | more {V : Rational n} {U : DisplayTree.Space n} {j : Fin k} {p : Bool} {s : Actions k} (inc : A.meets u j) (fail : bad V U (A.away u j) p)
      (tail : Trace A u (remove V (A.away u j) p) (remove U (A.away u j) p) s) :
      Trace A u V U ((j,p)::s)

theorem Trace.bounds (h : Trace A u V U s) :
    s.length ≤ budget V U ∧
    rho (A.follow u V s) ≤ rho V ∧
    reserve (A.follow u V s) (A.follow u U s) ≤ reserve V U ∧
    ∀ j, A.meets u j → clean (A.follow u V s) (A.follow u U s) (↑(A.away u j)) := by
  induction h with
  | done ok => exact ⟨Nat.zero_le _,le_rfl,le_rfl,ok⟩
  | more _ fail _ ih =>
    obtain ⟨cap,le,lt⟩ := decrease fail
    exact ⟨Nat.succ_le_of_lt (ih.1.trans_lt lt),ih.2.1.trans cap,ih.2.2.1.trans le,ih.2.2.2⟩

variable {K : Type} [Field K]

def erased (A : Tree n m k) (u : Fin m) (s : Actions k) (M : Submodule K (Fin n → K)) :=
  ∀ i, ¬ A.lives u s i → ∀ x ∈ M, x i = 0

theorem erased_step {M : Submodule K (Fin n → K)} (h : erased A u s M) (j p) :
    erased A u (s ++ [(j,p)]) (remove M (A.away u j) p) := by
  intro i hn x hx
  obtain ⟨⟨z,hz,_,e⟩,zero⟩ := remove_mem.mp hx
  by_cases hi : i ∈ A.away u j
  · exact zero i hi
  rw [← e i hi]
  exact h i (fun l ↦ hn (lives_append.mpr ⟨l,hi⟩)) z hz

private theorem erased_slice {M : Submodule K (Fin n → K)} (h : erased A u s M)
    {j} (mem : j ∈ s.map Prod.fst) (p : Bool) : slice M (↑(A.away u j)) p = ⊥ := by
  apply eq_bot_iff.mpr
  intro x hx
  have proj : x ∈ project M (↑(A.away u j)) := by
    cases p
    · exact hx
    exact sectionSpace_le_project _ _ hx
  obtain ⟨y,hy,rfl⟩ := mem_project.mp proj
  rw [Submodule.mem_bot]
  exact funext fun i ↦ h i (fun l ↦ l j mem i.2) y hy

structure History (A : Tree n m k) (u : Fin m) (O : Rational n) (w : ℕ)
    (V : Rational n) (U : DisplayTree.Space n) (s : Actions k) : Prop where
  unique : (s.map Prod.fst).Nodup
  incident : ∀ j ∈ s.map Prod.fst, A.meets u j
  rat : erased A u s V
  bin : erased A u s U
  restored : ∃ R, A.restored u s O V R ∧ codimSum O R ≤ 2 * s.length * w

theorem History.start (A : Tree n m k) (u : Fin m) (O : Rational n) (w : ℕ)
    (U : DisplayTree.Space n) : History A u O w O U [] :=
  ⟨by simp,by simp,by simp [erased,Tree.lives],by simp [erased,Tree.lives],
    O,restored_empty A u O,by simp [codimSum_self]⟩

theorem History.more (h : History A u O w V U s) {j p}
    (wide : cutOrder O (↑(A.away u j)) ≤ w)
    (inc : A.meets u j) (fail : bad V U (A.away u j) p) :
    History A u O w (remove V (A.away u j) p) (remove U (A.away u j) p) (s ++ [(j,p)]) := by
  have fresh : j ∉ s.map Prod.fst := by
    intro mem
    apply fail
    rw [erased_slice h.rat mem,erased_slice h.bin mem]
    refine ⟨rho_bot,?_⟩
    rw [← Submodule.finrank_eq_zero,finrank_modTwo,finrank_bot]
  have free : ∀ i ∈ A.away u j, A.lives u s i := by
    intro i hi l hl
    exact apart inc (h.incident l hl) (fun e ↦ fresh (e ▸ hl)) hi
  refine ⟨?_,?_,erased_step h.rat j p,erased_step h.bin j p,?_⟩
  · rw [List.map_append]
    exact List.nodup_append'.mpr ⟨h.unique,by simp,by simpa using fresh⟩
  · simpa [or_imp,forall_and] using And.intro h.incident inc
  obtain ⟨R,hr,cost⟩ := h.restored
  refine ⟨_,restored_step hr free p,(patch_bound _ _ _ _).trans ?_⟩
  apply (Nat.add_le_add (Nat.mul_le_mul_left 2 wide) cost).trans
  simp only [List.length_append,List.length_cons,List.length_nil]
  exact le_of_eq (by ring)

theorem Trace.history (h : Trace A u V U s) (wide : ∀ j, cutOrder O (↑(A.away u j)) ≤ w)
    {past : Actions k} (prior : History A u O w V U past) :
    History A u O w (A.follow u V s) (A.follow u U s) (past ++ s) := by
  induction h generalizing past with
  | done _ => simpa [Tree.follow] using prior
  | more inc fail _ ih =>
    simpa [Tree.follow] using ih (prior.more (wide _) inc fail)

private theorem square (D : ℕ) : Nat.log 2 D ≤ (Nat.log 2 D)^2 := Nat.le_self_pow (by decide) _

theorem enough (cap : rho V ≤ D) (near : codimSum (modTwo V) U ≤ b) : budget V U ≤ limit D b := by
  have := Nat.log_mono_right (b := 2) cap
  have := square D
  unfold budget limit
  omega

theorem Trace.sound (h : Trace A u V U s) (cap : rho V ≤ D)
    (near : codimSum (modTwo V) U ≤ b) (ord : ∀ j, cutOrder U (↑(A.side j)) ≤ 2)
    (ready : A.center V u) :
    A.pruned D b V U u s (A.follow u V s) (A.follow u U s) := by
  obtain ⟨len,cap',cost,ok⟩ := h.bounds
  have count := len.trans (enough cap near)
  have done : History A u V (width D b) (A.follow u V s) (A.follow u U s) s := by
    simpa using h.history (away_order cap near ord u) (.start _ _ _ _ _)
  refine ⟨ready,count,done.unique,done.incident,rfl,rfl,cap',?_,fun j inc _ ↦ ok j inc,?_⟩
  · have := Nat.log_mono_right (b := 2) cap
    have := square D
    unfold reserve at cost
    omega
  obtain ⟨R,eq,le⟩ := done.restored
  exact ⟨R,eq,(distance_le_codimSum _ _).trans
    (le.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ count)))⟩

end GroupOptimization.GeneralDeltaIP.Paper.S4.Pruning
