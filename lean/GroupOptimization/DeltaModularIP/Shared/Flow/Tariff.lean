import GroupOptimization.DeltaModularIP.Shared.Flow.EqualityGeometry
import Mathlib.Data.Int.Interval

/-! # Geometric decay for approximate residual optimization -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Cone.Moves

open Finset Matrix
open scoped Classical

variable {n m : ℕ} (f : Fin m → Dart (Fin n)) (c x : Fin m → ℤ)
    (step : (Fin m → ℤ) → Fin m → ℤ)

def path : ℕ → Fin m → ℤ
  | 0 => 0
  | t+1 => step (path t)

theorem path_good (h : ∀ x, good f x → Progress f c x (step x)) (t : ℕ) :
    good f (path step t) := by
  induction t with
  | zero => simp [good,bits,flux,path]
  | succ t ih => exact (h _ ih).feasible

theorem cost_bound (hx : bits x) : |c ⬝ᵥ x| ≤ Gain.norm c := by
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i _ ↦ ?_)
  rcases hx i with h|h <;> simp [h]

private theorem halve {g : ℕ → ℤ} (mono : Antitone g)
    (dec : ∀ j, g j ≤ (m : ℤ) * (g j - g (j+1))) (t : ℕ)
    (pos : 0 < g (t + (m+1))) : 2 * g (t + (m+1)) ≤ g t := by
  let e := t + (m+1)
  have bound (j : ℕ) (hj : t+j ≤ e) :
      (j : ℤ) * g e ≤ m * (g t - g (t+j)) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.cast_succ,add_mul,one_mul,← Nat.add_assoc]
      have h := (mono (show t+j ≤ e by omega)).trans (dec (t+j))
      linarith [ih (by omega)]
  have total := bound (m+1) le_rfl
  push_cast at total
  by_contra! bad
  dsimp [e] at *
  linarith [mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg m)
    (show g t - 2*g (t+(m+1)) ≤ 0 from by omega)]

theorem path_best (h : ∀ x, good f x → Progress f c x (step x)) (k : ℕ)
    (bound : (2 * (Gain.norm c).natAbs).size ≤ k) (y : Fin m → ℤ) (hy : good f y) :
    c ⬝ᵥ path step ((m+1)*k) ≤ c ⬝ᵥ y := by
  let g (t : ℕ) := c ⬝ᵥ path step t - c ⬝ᵥ y
  have mono : Antitone g := antitone_nat_of_succ_le fun t ↦
    sub_le_sub (h _ (path_good f c step h t)).decrease le_rfl
  have dec (j : ℕ) : g j ≤ (m : ℤ) * (g j - g (j+1)) := by
    unfold g
    rw [sub_sub_sub_cancel_right]
    exact (h _ (path_good f c step h j)).gap _ hy
  have growth (l : ℕ) (pos : 0 < g ((m+1)*l)) :
      (2 : ℤ)^l * g ((m+1)*l) ≤ 2 * Gain.norm c := by
    induction l with
    | zero =>
      simp only [pow_zero,one_mul,Nat.mul_zero,g,path,dotProduct_zero]
      linarith [(abs_le.mp (cost_bound c y hy.1)).1,Gain.norm_nonneg c]
    | succ l ih =>
      rw [Nat.mul_succ] at pos ⊢
      have d := halve mono dec _ pos
      rw [pow_succ,mul_assoc]
      exact (mul_le_mul_of_nonneg_left d (by positivity)).trans (ih (by omega))
  by_contra! bad
  have pos : 0 < g ((m+1)*k) := sub_pos.mpr bad
  have small : 2 * Gain.norm c < (2 : ℤ)^k := by
    have h : ((2 * (Gain.norm c).natAbs : ℕ) : ℤ) < ((2 ^ k : ℕ) : ℤ) := by
      exact_mod_cast Nat.size_le.mp bound
    simpa [abs_of_nonneg (Gain.norm_nonneg c)] using h
  exact (not_le_of_gt small) ((le_mul_of_one_le_right (by positivity) pos).trans (growth k pos))

theorem compare (y : Fin m → ℤ) (hx : bits x) (hy : bits y) :
    Pricing.weights c ⬝ᵥ x ≤ Pricing.weights c ⬝ᵥ y ↔ c ⬝ᵥ x ≤ c ⬝ᵥ y := by
  have h : (∑ j, |(y - x) j|) < ((m + 1 : ℕ) : ℤ) := by
    calc
      _ ≤ ∑ _j : Fin m, (1 : ℤ) := by
        refine sum_le_sum fun j _ ↦ ?_
        have := hx j
        have := hy j
        rw [Pi.sub_apply,abs_le]
        omega
      _ < _ := by simp
  have he := (Pricing.weights_spec c).2 (y - x) h
  rwa [dotProduct_sub, dotProduct_sub, sub_nonneg, sub_nonneg] at he

end GroupOptimization.DeltaModularIP.Shared.Flow.Cone.Moves

end

/-! # Two identical copies coupled by signed links

Each copy sends its prescribed divergence through the same set of links.
The construction has no loops, even for a single vertex.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Cone.Moves

open Finset Matrix
open scoped Classical

open Stable

abbrev Vertex (n : ℕ) := Fin n ⊕ Fin n
abbrev Edge (n m : ℕ) := Fin m ⊕ Fin m ⊕ (Fin n × Fin m)

def vertices (n : ℕ) := (Numbering.fin n).sum (Numbering.fin n)

def edges (n m : ℕ) := (Numbering.fin m).sum
  ((Numbering.fin m).sum ((Numbering.fin n).prod (Numbering.fin m)))

variable {n m : ℕ} (f : Fin m → Dart (Fin n)) (d : Fin n → ℤ)

def embed {V W : Type} (u : V → W) (h : Function.Injective u) (e : Dart V) : Dart W where
  tail := (u e.tail.1,e.tail.2)
  head := (u e.head.1,e.head.2)
  diff := mt (@h _ _) e.diff

theorem embed_val {V W : Type} (u : V → W) (h : Function.Injective u) (e : Dart V) (v : V) :
    (embed u h e).val (u v) = e.val v := by
  simp [Dart.val,atom,embed,h.eq_iff]

def link (i : Fin n) : Dart (Vertex n) where
  tail := (.inl i,decide (d i < 0))
  head := (.inr i,decide (0 ≤ d i))
  diff := by simp

def double : Edge n m → Dart (Vertex n)
  | .inl e => embed Sum.inl Sum.inl_injective (f e)
  | .inr (.inl e) => embed Sum.inr Sum.inr_injective (f e)
  | .inr (.inr a) => link d a.1

def sign (a : ℤ) : ℤ := if a < 0 then 1 else -1

theorem link_left (i j : Fin n) :
    (link d i).val (.inl j) = if j = i then sign (d i) else 0 := by
  simp [link,Dart.val,atom,sgn,sign]

theorem link_right (i j : Fin n) :
    (link d i).val (.inr j) = if j = i then sign (d i) else 0 := by
  by_cases h : d i < 0
  · simp [link,Dart.val,atom,sgn,sign,h,not_le.mpr h,neg_ite]
  simp [link,Dart.val,atom,sgn,sign,h,not_lt.mp h,neg_ite]

def first (z : Edge n m → ℤ) (i : Fin m) := z (.inl i)
def second (z : Edge n m → ℤ) (i : Fin m) := z (.inr (.inl i))
def both (z : Edge n m → ℤ) (i : Fin n × Fin m) := z (.inr (.inr i))

theorem left (z : Edge n m → ℤ) (j : Fin n) :
    flux (double f d) z (.inl j) = flux f (first z) j +
      (∑ k : Fin m, both z (j,k)) * sign (d j) := by
  rw [flux_apply,Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_prod_type,flux_apply]
  have off (e : Dart (Fin n)) :
      (embed (Sum.inr : Fin n → Vertex n) Sum.inr_injective e).val (.inl j) = 0 := by
    simp [embed,Dart.val,atom]
  simp [Values,double,embed_val,off,link_left,mul_ite,first,both,sum_mul]

theorem right (z : Edge n m → ℤ) (j : Fin n) :
    flux (double f d) z (.inr j) = flux f (second z) j +
      (∑ k : Fin m, both z (j,k)) * sign (d j) := by
  rw [flux_apply,Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_prod_type,flux_apply]
  have off (e : Dart (Fin n)) :
      (embed (Sum.inl : Fin n → Vertex n) Sum.inl_injective e).val (.inr j) = 0 := by
    simp [embed,Dart.val,atom]
  simp [Values,double,embed_val,off,link_right,mul_ite,second,both,sum_mul]

end GroupOptimization.DeltaModularIP.Shared.Flow.Cone.Moves

end

/-! # A unit penalty larger than the objective diameter pins the links -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Cone.Moves

open Finset Matrix
open scoped Classical

variable {n m : ℕ} (f : Fin m → Dart (Fin n)) (d : Fin n → ℤ) (c x : Fin m → ℤ)

def target (u : Fin n × Fin m) : ℤ := if (u.2.val : ℤ) < |d u.1| then 1 else 0

def liftWord : Edge n m → ℤ := Sum.elim x (Sum.elim x (target d))

theorem lift_bits (hx : bits x) : bits (liftWord d x) := by
  rintro (i|i|u)
  · exact hx i
  · exact hx i
  simp only [liftWord,Sum.elim_inr,target]
  split <;> simp

theorem demand_bound (hx : bits x) (j : Fin n) : |flux f x j| ≤ m := by
  rw [flux_apply]
  refine (abs_sum_le_sum_abs ..).trans ?_
  calc
    _ ≤ ∑ _ : Fin m, (1 : ℤ) := by
      refine sum_le_sum fun i _ ↦ ?_
      rcases hx i with h|h
      · simp [h]
      by_cases a : j = (f i).tail.1
      · simp [h,Values,Dart.val,atom,a,(f i).diff,sgn_abs]
      by_cases b : j = (f i).head.1 <;> simp [h,Values,Dart.val,atom,a,b,Ne.symm (f i).diff,sgn_abs]
    _ = _ := by simp

theorem target_sum (j : Fin n) (h : |d j| ≤ m) :
    (∑ k : Fin m, target d (j,k)) * sign (d j) = -d j := by
  have e : (range m).filter (fun k : ℕ ↦ (k : ℤ) < |d j|) = range |d j|.toNat := by
    ext k
    simp only [mem_filter,mem_range]
    omega
  unfold target
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ if (k : ℤ) < |d j| then (1 : ℤ) else 0),
    sum_boole,e,card_range,Int.toNat_of_nonneg (abs_nonneg _)]
  unfold sign
  split <;> simp <;> omega

theorem lift_flux (hx : bits x) (h : flux f x = d) : flux (double f d) (liftWord d x) = 0 := by
  have aux (j) : flux f x j + (∑ k : Fin m, target d (j,k)) * sign (d j) = 0 := by
    rw [h,target_sum d j (by rw [← h]; exact demand_bound f x hx j),add_neg_cancel]
  ext (j|j)
  · rw [left]
    exact aux j
  rw [right]
  exact aux j

def fee := 2 * Gain.norm c + 1

def toll (u : Fin n × Fin m) := if (u.2.val : ℤ) < |d u.1| then -fee c else fee c

def weights : Edge n m → ℤ := Sum.elim c (Sum.elim 0 (toll d c))

theorem total (z : Edge n m → ℤ) :
    weights d c ⬝ᵥ z = c ⬝ᵥ first z + toll d c ⬝ᵥ both z := by
  simp [dotProduct,Fintype.sum_sum_type,weights,first,both]

theorem violation {z : Fin n × Fin m → ℤ} (hz : bits z) (bad : z ≠ target d) :
    fee c ≤ toll d c ⬝ᵥ z - toll d c ⬝ᵥ target d := by
  obtain ⟨u,hu⟩ := Function.ne_iff.mp bad
  rw [← dotProduct_sub]
  have bound (i) :
      toll d c i * (z - target (m := m) d) i = if z i = target d i then 0 else fee c := by
    rcases hz i with h|h <;> simp only [Pi.sub_apply,h,toll,target] <;> split <;> simp
  have pos : 0 ≤ fee c := by unfold fee; have := Gain.norm_nonneg c; omega
  refine le_trans ?_ (single_le_sum (s := univ) (f := fun i ↦ toll d c i * (z - target (m := m) d) i)
    (fun i _ ↦ by rw [bound]; split <;> simp [pos]) (mem_univ u))
  rw [bound,ite_eq_right hu]

theorem project (z : Edge n m → ℤ) (hz : bits z) (hf : flux (double f d) z = 0)
    (opt : ∀ w, bits w → flux (double f d) w = 0 → weights d c ⬝ᵥ z ≤ weights d c ⬝ᵥ w) :
    Optimal f d c (first z) (flux f (first z) = d) := by
  have bx : bits (first z) := fun j ↦ hz (.inl j)
  refine ⟨fun h ↦ ⟨bx,h⟩,?_⟩
  intro y by' hy
  have cmp := opt _ (lift_bits d y by') (lift_flux f d y by' hy)
  rw [total,total] at cmp
  change c ⬝ᵥ first z + toll d c ⬝ᵥ both z ≤ c ⬝ᵥ y + toll d c ⬝ᵥ target d at cmp
  have eq : both z = target d := by
    by_contra bad
    have hn := violation d c (z := both z) (fun u ↦ hz (.inr (.inr u))) bad
    unfold fee at hn
    have := abs_le.mp (cost_bound c _ bx)
    have := abs_le.mp (cost_bound c _ by')
    omega
  rw [eq] at cmp
  refine ⟨?_,by omega⟩
  ext j
  have he := congrFun hf (.inl j)
  have hd : |d j| ≤ m := by rw [← hy]; exact demand_bound f y by' j
  rw [left,eq,target_sum d j hd,Pi.zero_apply] at he
  omega

end GroupOptimization.DeltaModularIP.Shared.Flow.Cone.Moves

end

/-! # One residual optimization call and binary update -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Cone.Moves

open Finset Matrix
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates
open TrimodularIP.Margin TrimodularIP.Program

variable {Ω : Type} {src : Ω → Value} {E : Env Ω} {n m : Ω → ℕ}
    {f : ∀ i, Fin (m i) → Dart (Fin (n i))}
    {c x z : ∀ i, Fin (m i) → ℤ}

private theorem orientCode (g : SP E (fun i ↦ graphCode (f i)))
    (hx : SP E (fun i ↦ .integerVector (x i))) :
    SP E (fun i ↦ graphCode (orient (f i) (x i))) := by
  refine g.fst.both (hx.len.vec fun D l k ↦ ?_)
  have row := (g.snd.pull l).line (i := fun u ↦ u.2) k
  have zero := ((hx.pull l).entry k).eqQ (Run.zeroQ D)
  refine (g.fst.pull l).vector fun _ t j ↦ ?_
  have a := (row.pull t).entry j
  refine ((zero.pull t).ite a a.negQ).congr fun i ↦ ?_
  by_cases h : x i.1.1 i.1.2 = 0 <;> simp [change,h]

private theorem priceCode (hc : SP E (fun i ↦ .integerVector (c i)))
    (hx : SP E (fun i ↦ .integerVector (x i))) :
    SP E (fun i ↦ .integerVector (price (c i) (x i))) := by
  refine hx.len.vector fun D l k ↦ ?_
  have a := (hc.pull l).entry k
  refine ((((hx.pull l).entry k).eqQ (Run.zeroQ D)).ite a a.negQ).congr fun i ↦ ?_
  by_cases h : x i.1 i.2 = 0 <;> simp [price,h]

private theorem toggleCode (hx : SP E (fun i ↦ .integerVector (x i)))
    (hz : SP E (fun i ↦ .integerVector (z i))) :
    SP E (fun i ↦ .integerVector (toggle (x i) (z i))) := by
  refine hx.len.vector fun D l k ↦ ?_
  have a := (hz.pull l).entry k
  refine ((((hx.pull l).entry k).eqQ (Run.zeroQ D)).ite a ((Run.oneQ D).subQ a)).congr fun i ↦ ?_
  by_cases h : x i.1 i.2 = 0 <;> simp [toggle,h]

abbrev Auxiliary (m : Ω → ℕ) := Σ i, Fin (m i) → ℤ

def query (src : Ω → Value) (m : Ω → ℕ) (i : Auxiliary m) :=
  Value.pair (src i.1) (.integerVector i.2)

theorem update (step : Step) (seed : Binary src (fun _ ↦ Seed.seed true))
    (g : Binary src (fun i ↦ graphCode (f i)))
    (hc : Binary src (fun i ↦ .integerVector (c i))) :
    ∃ next : ∀ i, (Fin (m i) → ℤ) → Fin (m i) → ℤ,
      Binary (query src m) (fun i ↦ .integerVector (next i.1 i.2)) ∧
      ∀ i x, good (f i) x → Progress (f i) (c i) x (next i x) := by
  have arg : Binary (query src m) (query src m) := Binary.arg _ _
  have unit := arg.fst.seq (seed.pull Sigma.fst)
  have graph := arg.fst.seq (g.pull Sigma.fst)
  have cost := arg.fst.seq (hc.pull Sigma.fst)
  have gf := Binary.map unit (graph.pair arg.snd) fun _ h ↦ orientCode h.fst h.snd
  have cf := Binary.map unit (cost.pair arg.snd) fun _ h ↦ priceCode h.fst h.snd
  obtain ⟨z,hz,h⟩ := step unit.finish gf.finish cf.finish
  refine ⟨fun i x ↦ toggle x (z ⟨i,x⟩),?_,fun i x hx ↦ progress _ _ _ _ hx (h ⟨i,x⟩)⟩
  exact Binary.map unit (arg.snd.pair (bitData_iff.mp hz)) fun _ e ↦ toggleCode e.fst e.snd

end GroupOptimization.DeltaModularIP.Shared.Flow.Cone.Moves

end

/-! # Binary circulation optimization with one bit per arc as state -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Cone.Moves

open Finset Matrix
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates
open TrimodularIP.Margin TrimodularIP.Program

variable {Ω : Type} {src : Ω → Value} {E : Env Ω} {n m : Ω → ℕ}
    {f : ∀ i, Fin (m i) → Dart (Fin (n i))}
    {c x z : ∀ i, Fin (m i) → ℤ}

private theorem bitsTime {N : Ω → ℕ} (len : Time N m) (hx : ∀ i, bits (x i)) :
    Time N (fun i ↦ size (.integerVector (x i))) := by
  have words : Time N (fun i ↦ (Value.integerVector (x i)).words) := by
    simp only [Value.integerVector,Value.rats_words]
    exact (len.add len).add (.const 1)
  refine words.add ((Small.const 3).mono fun i ↦ Value.rats_width fun j ↦ ?_)
  rcases hx i j with h | h <;> rw [h] <;> decide

private theorem power (k : ℕ) (len : SP E (fun i ↦ .idx (m i))) :
    SP E (fun i ↦ .idx ((m i)^k)) := by
  induction k with
  | zero => simpa using Run.one E
  | succ k ih => simpa only [pow_succ] using ih.mul len

private theorem loop {next : ∀ i, (Fin (m i) → ℤ) → Fin (m i) → ℤ}
    (seed : Binary src (fun _ ↦ Seed.seed true))
    (len : Binary src (fun i ↦ .idx (m i)))
    (count : Binary src (fun i ↦ .idx (n i)))
    (run : Binary (query src m) (fun i ↦ .integerVector (next i.1 i.2)))
    (hx : ∀ i t, bits (path (next i) t)) :
    Binary src (fun i ↦ .integerVector (path (next i) (n i))) := by
  let v := fun i t ↦ Value.integerVector (path (next i) t)
  refine Binary.loop (v := v) count ?_ ?_ ?_
  · refine Binary.map seed len fun _ h ↦ h.vector fun D _ _ ↦ ?_
    exact (Run.zeroQ D).congr fun _ ↦ by simp [path]
  · exact bitsTime ((indexBound len).pull Sigma.fst) fun i ↦ hx i.1 i.2.val
  let arg := Binary.arg (fun i : Steps n ↦ src i.1)
    (fun i ↦ .pair (.idx i.2.val) (v i.1 i.2.val))
  exact (arg.fst.pair arg.snd.snd).seq
    (run.pull (fun i : Steps n ↦ ⟨i.1,path (next i.1) i.2.val⟩))

theorem circulation (step : Step) (seed : Binary src (fun _ ↦ Seed.seed true))
    (g : Binary src (fun i ↦ graphCode (f i)))
    (hc : Binary src (fun i ↦ .integerVector (c i))) :
    ∃ x : ∀ i, Fin (m i) → ℤ, Binary src (fun i ↦ .integerVector (x i)) ∧
      ∀ i, good (f i) (x i) ∧ ∀ y, good (f i) y → c i ⬝ᵥ x i ≤ c i ⬝ᵥ y := by
  obtain ⟨k,hk⟩ := Gain.FiberCost.degree
  let w := fun i ↦ Pricing.weights (c i)
  let t := fun i ↦ (m i + 1) * (m i + 2)^k
  have len := Binary.map seed hc fun _ h ↦ h.len
  have count : Binary src (fun i ↦ .idx (t i)) :=
    Binary.map seed len fun D h ↦ (h.add (Run.one D)).mul (power k (h.add (Run.const D 2)))
  obtain ⟨next,run,h⟩ := update step seed g (Gain.FiberCost.compress seed hc)
  have ok (i j) := path_good (f i) (w i) (next i) (h i) j
  refine ⟨fun i ↦ path (next i) (t i),loop seed len count run (fun i j ↦ (ok i j).1),
    fun i ↦ ⟨ok i _,fun y hy ↦ ?_⟩⟩
  exact (compare _ _ _ (ok i _).1 hy.1).mp
    (path_best (f i) (w i) (next i) (h i) _ (hk _ (c i)) _ hy)

end GroupOptimization.DeltaModularIP.Shared.Flow.Cone.Moves

end

/-! # Numbering the doubled instance and reading the first copy -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Cone.Moves

open Finset Matrix
open scoped Classical

variable {n m : ℕ} (f : Fin m → Dart (Fin n)) (d : Fin n → ℤ) (c : Fin m → ℤ)

def graph (i : Fin (edges n m).n) : Dart (Fin (vertices n).n) :=
  embed (vertices n).e.symm (vertices n).e.symm.injective (double f d ((edges n m).e i))

def pack (z : Edge n m → ℤ) (i : Fin (edges n m).n) := z ((edges n m).e i)

def unpack (z : Fin (edges n m).n → ℤ) (i : Edge n m) := z ((edges n m).e.symm i)

theorem graph_value (i : Fin (edges n m).n) (j : Fin (vertices n).n) :
    Values (graph f d) i j = Values (double f d) ((edges n m).e i) ((vertices n).e j) := by
  simpa only [Values,graph,Equiv.symm_apply_apply] using
    embed_val (vertices n).e.symm (vertices n).e.symm.injective
      (double f d ((edges n m).e i)) ((vertices n).e j)

theorem pack_cost (x z : Edge n m → ℤ) : pack x ⬝ᵥ pack z = x ⬝ᵥ z :=
  (edges n m).e.sum_comp (fun i ↦ x i * z i)

theorem pack_flux (z : Edge n m → ℤ) (j : Fin (vertices n).n) :
    flux (graph f d) (pack z) j = flux (double f d) z ((vertices n).e j) := by
  simp only [flux_apply,graph_value,pack]
  exact (edges n m).e.sum_comp (fun i ↦ z i * Values (double f d) i ((vertices n).e j))

theorem pack_good (z : Edge n m → ℤ) :
    good (graph f d) (pack z) ↔ bits z ∧ flux (double f d) z = 0 := by
  constructor
  · rintro ⟨b,h⟩
    refine ⟨fun i ↦ ?_,?_⟩
    · simpa [pack] using b ((edges n m).e.symm i)
    ext j
    simpa only [pack_flux,Equiv.apply_symm_apply,Pi.zero_apply] using
      congrFun h ((vertices n).e.symm j)
  rintro ⟨b,h⟩
  refine ⟨fun i ↦ b _,?_⟩
  ext j
  rw [pack_flux,h]
  rfl

theorem recover (z : Fin (edges n m).n → ℤ)
    (hz : good (graph f d) z)
    (opt : ∀ y, good (graph f d) y → pack (weights d c) ⬝ᵥ z ≤ pack (weights d c) ⬝ᵥ y) :
    Optimal f d c (first (unpack (n := n) (m := m) z))
      (flux f (first (unpack (n := n) (m := m) z)) = d) := by
  have eq : z = pack (unpack (n := n) (m := m) z) := by ext; simp [pack,unpack]
  rw [eq,pack_good] at hz
  refine project f d c _ hz.1 hz.2 ?_
  intro y by' hy
  have h := opt (pack y) ((pack_good f d y).mpr ⟨by',hy⟩)
  rwa [eq,pack_cost,pack_cost] at h

end GroupOptimization.DeltaModularIP.Shared.Flow.Cone.Moves

end

/-! # Reading and writing the two copies in row-major order -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Cone.Moves

open Finset Matrix
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates
open TrimodularIP.Margin TrimodularIP.Program

variable {Ω : Type} {src : Ω → Value} {E : Env Ω} {n m : Ω → ℕ}
    {f : ∀ i, Fin (m i) → Dart (Fin (n i))}
    {c x z : ∀ i, Fin (m i) → ℤ}
open Stable NumberLP

variable {d : ∀ i, Fin (n i) → ℤ}

theorem edgeTable (a : ∀ i, Edge (n i) (m i) → Value)
    (len : SP E (fun i ↦ .idx (m i)))
    (one : SP E (fun i ↦ .vec (m i) fun j ↦ a i (.inl j)))
    (two : SP E (fun i ↦ .vec (m i) fun j ↦ a i (.inr (.inl j))))
    (extra : SP E (fun i ↦ .vec (n i) fun j ↦ .vec (m i) fun k ↦ a i (.inr (.inr (j,k))))) :
    SP E (fun i ↦ (edges (n i) (m i)).table (a i)) := by
  let M := fun i ↦ Numbering.fin (m i)
  let N := fun i ↦ Numbering.fin (n i)
  refine sumTable M (fun i ↦ (M i).sum ((N i).prod (M i))) a one ?_
  refine sumTable M (fun i ↦ (N i).prod (M i)) (fun i j ↦ a i (.inr j)) two ?_
  exact prodTable N M (fun i u ↦ a i (.inr (.inr u))) len extra

theorem vertexTable (a : ∀ i, Vertex (n i) → Value)
    (one : SP E (fun i ↦ .vec (n i) fun j ↦ a i (.inl j)))
    (two : SP E (fun i ↦ .vec (n i) fun j ↦ a i (.inr j))) :
    SP E (fun i ↦ (vertices (n i)).table (a i)) :=
  sumTable (fun i ↦ Numbering.fin (n i)) (fun i ↦ Numbering.fin (n i)) a one two

theorem feeCode (h : SP E (fun i ↦ .integerVector (c i))) :
    SP E (fun i ↦ .rat (fee (c i))) := by
  have a : SP E (fun i ↦ .rats (fun j ↦ |(c i j : ℚ)|)) :=
    h.len.vector fun _ l j ↦ ((h.pull l).entry j).absQ
  have b := a.sumQArray
  exact ((b.addQ b).addQ (Run.oneQ E)).congr fun _ ↦ by simp [fee,Gain.norm,two_mul]

theorem weightsCode (hd : SP E (fun i ↦ .integerVector (d i)))
    (hc : SP E (fun i ↦ .integerVector (c i))) :
    SP E (fun i ↦ .integerVector (pack (weights (d i) (c i)))) := by
  refine edgeTable (fun i j ↦ .rat (weights (d i) (c i) j)) hc.len hc ?_ ?_
  · refine hc.len.vec fun D _ _ ↦ ?_
    exact (Run.zeroQ D).congr fun _ ↦ by simp [weights]
  refine hd.len.vec fun _ l j ↦ (hc.len.pull l).vec fun _ r k ↦ ?_
  have test := k.castQ.ltQ (((hd.pull l).entry j).absQ.pull r)
  have a := (feeCode hc).pull (r.trans l)
  refine (test.ite a.negQ a).congr fun i ↦ ?_
  by_cases h : (i.2.val : ℤ) < |d i.1.1 i.1.2|
  · have ht : (i.2.val : ℚ) < |(d i.1.1 i.1.2 : ℚ)| := by exact_mod_cast h
    simp [ht,weights,toll,h]
  have ht : ¬ (i.2.val : ℚ) < |(d i.1.1 i.1.2 : ℚ)| := by exact_mod_cast h
  simp [ht,weights,toll,h]

theorem firstCode {y : ∀ i, Fin (edges (n i) (m i)).n → ℤ}
    (len : SP E (fun i ↦ .idx (m i))) (h : SP E (fun i ↦ .integerVector (y i))) :
    SP E (fun i ↦ .integerVector (first (unpack (n := n i) (m := m i) (y i)))) := by
  refine len.vector fun _ l j ↦ ?_
  exact (h.pull l).entry (j := fun i : Steps m ↦
    (edges (n i.1) (m i.1)).e.symm (.inl i.2)) j

end GroupOptimization.DeltaModularIP.Shared.Flow.Cone.Moves

end

/-! # The doubled incidence matrix and the final balance test -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Cone.Moves

open Finset Matrix
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates
open TrimodularIP.Margin TrimodularIP.Program

variable {Ω : Type} {src : Ω → Value} {E : Env Ω} {n m : Ω → ℕ}
    {f : ∀ i, Fin (m i) → Dart (Fin (n i))}
    {c x z : ∀ i, Fin (m i) → ℤ}
open Stable NumberLP

variable {d : ∀ i, Fin (n i) → ℤ}

private theorem linkCode {u : ∀ i, Fin (n i)} (hd : SP E (fun i ↦ .integerVector (d i)))
    (key : SP E (fun i ↦ .idx (u i).val)) :
    SP E (fun i ↦ (vertices (n i)).table fun j ↦ .rat ((link (d i) (u i)).val j)) := by
  have a := (hd.entry key).ltQ (Run.zeroQ E)
  have v : SP E (fun i ↦ .rat (sign (d i (u i)))) := by
    refine (a.ite (Run.oneQ E) (Run.oneQ E).negQ).congr fun i ↦ ?_
    by_cases h : d i (u i) < 0
    · have ht : (d i (u i) : ℚ) < 0 := by exact_mod_cast h
      simp [ht,sign,h]
    have ht : ¬ (d i (u i) : ℚ) < 0 := by exact_mod_cast h
    simp [ht,sign,h]
  have row : SP E (fun i ↦ .vec (n i) fun j ↦
      .rat ((if j = u i then sign (d i (u i)) else 0 : ℤ))) := by
    refine hd.len.vec fun D l j ↦ ?_
    refine ((j.eqFin (key.pull l)).ite (v.pull l) (Run.zeroQ D)).congr fun i ↦ ?_
    by_cases h : i.2 = u i.1 <;> simp [h]
  refine vertexTable _ ?_ ?_
  · simpa only [link_left] using row
  simpa only [link_right] using row

private theorem rawCode (g : SP E (fun i ↦ graphCode (f i)))
    (hd : SP E (fun i ↦ .integerVector (d i))) :
    SP E (fun i ↦ (edges (n i) (m i)).table fun e ↦ (vertices (n i)).table
      fun j ↦ .rat (Values (double (f i) (d i)) e j)) := by
  refine edgeTable _ g.snd.len ?_ ?_ ?_
  · refine g.snd.len.vec fun _ l k ↦ vertexTable _ ?_ ?_
    · have row := (g.snd.pull l).line (i := fun i ↦ i.2) k
      simpa only [Values,double,embed_val,Value.integerVector,Value.rats,of_apply] using row
    exact (g.fst.pull l).vec fun D _ _ ↦ (Run.zeroQ D).congr fun _ ↦
      by simp [double,Values,Dart.val,atom,embed]
  · refine g.snd.len.vec fun _ l k ↦ vertexTable _ ?_ ?_
    · exact (g.fst.pull l).vec fun D _ _ ↦ (Run.zeroQ D).congr fun _ ↦
        by simp [double,Values,Dart.val,atom,embed]
    have row := (g.snd.pull l).line (i := fun i ↦ i.2) k
    simpa only [Values,double,embed_val,Value.integerVector,Value.rats,of_apply] using row
  refine hd.len.vec fun _ l k ↦ (g.snd.len.pull l).vec fun _ r _ ↦ ?_
  exact (linkCode (hd.pull l) k).pull r

theorem graphCodeDouble (g : SP E (fun i ↦ graphCode (f i)))
    (hd : SP E (fun i ↦ .integerVector (d i))) :
    SP E (fun i ↦ graphCode (graph (f i) (d i))) := by
  have mat : SP E (fun i ↦ .integerMatrix (Matrix.of (Values (graph (f i) (d i))))) := by
    simpa only [Value.integerMatrix,Value.integerVector,Value.rats,Numbering.table,
      of_apply,graph_value] using rawCode g hd
  exact (g.fst.add g.fst).both mat

theorem checkCode (g : SP E (fun i ↦ graphCode (f i)))
    (hd : SP E (fun i ↦ .integerVector (d i))) (hx : SP E (fun i ↦ .integerVector (x i))) :
    SP E (fun i ↦ .bit (decide (flux (f i) (x i) = d i))) := by
  refine (hd.len.all (R := fun i j ↦ flux (f i) (x i) j = d i j) ?_).iff
    (fun _ ↦ funext_iff.symm)
  intro D l j
  have arr : SP D (fun i : Steps n ↦ .rats (fun k ↦
      (x i.1 k : ℚ) * Values (f i.1) k i.2)) := by
    refine (hx.len.pull l).vector fun _ r k ↦ ?_
    have row := (g.snd.pull (r.trans l)).line (i := fun i ↦ i.2) k
    have a := row.entry (j := fun i : Steps (fun i : Steps n ↦ m i.1) ↦ i.1.2) (j.pull r)
    exact ((hx.pull (r.trans l)).entry k).mulQ a
  refine (arr.sumQArray.eqQ ((hd.pull l).entry j)).iff fun i ↦ ?_
  rw [flux_apply]
  norm_cast

end GroupOptimization.DeltaModularIP.Shared.Flow.Cone.Moves

end

/-! # From residual improvement to optimization with prescribed balances -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Cone

open Moves GroupSFM GroupSFM.Machine GroupConstrainedIP TrimodularIP.Margin
open scoped Classical

theorem fromStep :
    open Finset Matrix in
    Step → Optimize := by
  intro step Ω src n m f d c hs hg hd hc
  have seed : Binary src (fun _ ↦ Seed.seed true) := bitData_iff.mp hs
  have g := bitData_iff.mp hg
  have b := bitData_iff.mp hd
  have p := bitData_iff.mp hc
  have graph := Binary.map seed (g.pair b) fun _ a ↦ graphCodeDouble a.fst a.snd
  have cost := Binary.map seed (b.pair p) fun _ a ↦ weightsCode a.fst a.snd
  obtain ⟨z,hz,ok⟩ := circulation step seed graph cost
  let x := fun i ↦ first (unpack (n := n i) (m := m i) (z i))
  have hx : Binary src (fun i ↦ .integerVector (x i)) :=
    Binary.map seed (p.pair hz) fun _ a ↦ firstCode (n := n) (m := m) a.fst.len a.snd
  have flag := Binary.map seed ((g.pair b).pair hx) fun _ a ↦ checkCode a.fst.fst a.fst.snd a.snd
  refine ⟨fun i ↦ flux (f i) (x i) = d i,x,bitData_iff.mpr ?_,
    fun i ↦ recover _ _ _ _ (ok i).1 (ok i).2⟩
  refine (flag.pair hx).congr fun i ↦ ?_
  by_cases h : flux (f i) (x i) = d i <;> simp [h]

end GroupOptimization.DeltaModularIP.Shared.Flow.Cone

end

/-! # Reading the rate, individual edge charges and private heights -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Cone.Tariff

open Finset Matrix
open scoped Classical

open FiniteLP

variable {V I : Type} [LinearOrder V] [Fintype V] [Fintype I]
  {f : I → Dart V} {c : I → ℤ} {trial : Bool} {Z : Witness (Row I) (Col V I)}

structure Control (f : I → Dart V) (x : Col V I → ℤ) : Prop where
  diag : ∀ i, charge x i i ≤ 0
  gap : ∀ i, -charge x i i ≤ level x i (low (f i)) - level x i (high (f i))
  other : ∀ i j, i ≠ j →
    |level x i (low (f j)) - level x i (high (f j))| ≤ charge x i j

variable {x : Col V I → ℤ}

omit [Fintype I] [Fintype V] in
theorem control_iff :
    Control f x ↔ ∀ i j d, slope i j d * (level x i (low (f j)) - level x i (high (f j))) +
      factor i j d * charge x i j ≤ 0 := by
  constructor
  · intro h i j d
    by_cases e : i = j
    · subst j
      have a := h.diag i
      have b := h.gap i
      cases d <;> simp [slope,factor] <;> omega
    have a := abs_le.mp (h.other i j e)
    cases d <;> simp [slope,factor,e,sgn] <;> omega
  intro h
  constructor
  · intro i
    simpa [slope,factor] using h i i false
  · intro i
    have a := h i i true
    simp [slope,factor] at a
    omega
  intro i j ne
  have a := h i j true
  have b := h i j false
  simp [slope,factor,ne,sgn] at a b
  exact abs_le.mpr (by constructor <;> omega)

def lhs (f : I → Dart V) (x : Col V I → ℤ) (j : I) :=
  rate x + (Values f j ⬝ᵥ price x + ∑ i, charge x i j)

theorem primal_iff (r : ℤ) :
    (model f c trial).A *ᵥ x ≤ r • (model f c trial).b ↔
    (rate x ≤ 0 ∧ (trial = false → rate x = 0)) ∧
    Control f x ∧ ∀ j, lhs f x j ≤ r * c j := by
  rw [control_iff]
  constructor
  · intro h
    have a := h (.inl true)
    have b := h (.inl false)
    rw [cap_int] at a b
    refine ⟨?_,?_,?_⟩
    · cases trial <;> simp [cap,model] at a b ⊢ <;> omega
    · intro i j d
      have k := h (.inr (.inr (i,j,d)))
      rw [bound_int] at k
      simpa [model] using k
    intro i
    have k := h (.inr (.inl i))
    rw [main_int] at k
    exact k
  rintro ⟨⟨a,b⟩,h,w⟩ (d|j|⟨i,j,d⟩)
  · rw [cap_int]
    cases d <;> cases trial <;> simp [cap,model] at b ⊢ <;> omega
  · rw [main_int]
    exact w j
  rw [bound_int]
  simpa [model] using h i j d

theorem probe (h : (model f c true).Cert Z) (hx : Control f x) (r : rate x ≤ 0) :
    (Z.q:ℤ) * rate x ≤ usage Z.y ⬝ᵥ lhs f x := by
  have eq : (Z.q:ℤ) * rate x = Z.y ⬝ᵥ ((model f c true).A *ᵥ x) := by
    rw [dotProduct_mulVec,← mulVec_transpose,h.dual,smul_dotProduct,smul_eq_mul,obj_int]
    rfl
  rw [eq,dotProduct,Fintype.sum_sum_type,Fintype.sum_sum_type]
  have neg (i : Row I) (hi : ((model f c true).A *ᵥ x) i ≤ 0) :
      Z.y i * ((model f c true).A *ᵥ x) i ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (h.nonneg _) hi
  refine (add_le_of_nonpos_left (sum_nonpos fun d _ ↦ neg _ ?_)).trans
    ((add_le_of_nonpos_right (sum_nonpos fun b _ ↦ neg _ ?_)).trans ?_)
  · rw [cap_int]
    simpa [cap]
  · obtain ⟨i,j,d⟩ := b
    rw [bound_int]
    exact control_iff.mp hx i j d
  exact (sum_congr rfl fun j _ ↦ by rw [main_int]; rfl).le

end GroupOptimization.DeltaModularIP.Shared.Flow.Cone.Tariff

end

/-! # Dual probes for balances and the individual cut inequalities -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Cone.Tariff

open Finset Matrix
open scoped Classical

open FiniteLP

variable {V I : Type} [LinearOrder V] [Fintype V] [Fintype I]
  {f : I → Dart V} {c : I → ℤ} {trial : Bool} {Z : Witness (Row I) (Col V I)}

theorem bare (h : (model f c true).Cert Z) (p : V → ℤ) (r : ℤ) (hr : r ≤ 0) :
    (Z.q:ℤ) * r ≤ r * gain (usage Z.y) + p ⬝ᵥ flux f (usage Z.y) := by
  have w := probe (x := point r p 0 0) h
    ⟨fun _ ↦ le_rfl,fun _ ↦ by simp [charge,level,point],fun _ _ _ ↦ by simp [charge,level,point]⟩ hr
  rw [dot_flux,gain,Finset.mul_sum,← sum_add_distrib]
  refine w.trans (sum_le_sum fun i _ ↦ ?_)
  simp [lhs,rate,point,charge,dotProduct_comm (Values f i)]
  ring_nf
  exact le_rfl

theorem usage_flow (h : (model f c true).Cert Z) : flux f (usage Z.y) = 0 := by
  let y := flux f (usage Z.y)
  have a := bare h (-y) 0 le_rfl
  rw [mul_zero,zero_mul,zero_add,neg_dotProduct] at a
  apply dotProduct_self_eq_zero.mp
  exact le_antisymm (neg_nonneg.mp a) (sum_nonneg fun _ _ ↦ mul_self_nonneg _)

theorem usage_bound (h : (model f c true).Cert Z) : gain (usage Z.y) ≤ Z.q := by
  simpa using bare h 0 (-1) (by decide)

def flag (S : Finset V) (v : V) : ℤ := if v ∈ S then 1 else 0

omit [Fintype V] in
theorem cross_axis (S : Finset V) (d : Dart V) :
    crosses S d ↔ ¬(low d ∈ S ↔ high d ∈ S) := by
  rcases le_total d.tail.1 d.head.1 with a|a
  · simp [crosses,low,high,min_eq_left a,max_eq_right a]
  simp [crosses,low,high,min_eq_right a,max_eq_left a,iff_comm]

omit [Fintype V] in
theorem flag_abs (S : Finset V) (d : Dart V) :
    |flag S (low d) - flag S (high d)| = if crosses S d then 1 else 0 := by
  rw [cross_axis]
  by_cases a : low d ∈ S <;> by_cases b : high d ∈ S <;> simp [flag,a,b]

def bill (S : Finset V) (f : I → Dart V) (e j : I) : ℤ :=
  (if crosses S (f j) then 1 else 0) - if j = e then 2 else 0

theorem cut_probe (h : (model f c true).Cert Z) (S : Finset V) (e : I)
    (lo : low (f e) ∈ S) (hi : high (f e) ∉ S) :
    2 * usage Z.y e ≤ load f (usage Z.y) S := by
  let x := point 0 (0 : V → ℤ) (fun i ↦ if i = e then flag S else 0)
    (fun i ↦ if i = e then bill S f e else 0)
  have he : crosses S (f e) := by simp [cross_axis,lo,hi]
  have val (j) : lhs f x j = bill S f e j := by
    have hz : price x = 0 := rfl
    rw [lhs,hz,dotProduct_zero]
    simp [x,point,charge,rate,ite_apply]
  have ok : Control f x := by
    constructor
    · intro i
      by_cases a : i = e <;> simp [x,point,charge,a,bill,he]
    · intro i
      by_cases a : i = e <;> simp [x,point,charge,level,a,bill,he,flag,lo,hi]
    intro i j ne
    by_cases a : i = e
    · subst i
      simp [x,point,charge,level,bill,ne.symm,flag_abs]
    simp [x,point,charge,level,a]
  have test := probe h ok le_rfl
  rw [show rate x = 0 from rfl,mul_zero,dotProduct] at test
  simp_rw [val] at test
  simp [bill,mul_sub,mul_ite,sum_sub_distrib] at test
  rw [mul_comm]
  exact test

theorem usage_ok (h : (model f c true).Cert Z) : Feasible f (usage Z.y) := by
  refine ⟨fun i ↦ h.nonneg (.inr (.inl i)),usage_flow h,?_⟩
  intro S e hit
  rw [cross_axis] at hit
  by_cases a : low (f e) ∈ S
  · exact cut_probe h S e a fun b ↦ hit (iff_of_true a b)
  have eq : load f (usage Z.y) Sᶜ = load f (usage Z.y) S := by
    apply sum_congr rfl
    intro j _
    have t : crosses Sᶜ (f j) ↔ crosses S (f j) := by simp [crosses]; tauto
    simp [t]
  rw [← eq]
  exact cut_probe h Sᶜ e (by simp [a]) (by simp; tauto)

end GroupOptimization.DeltaModularIP.Shared.Flow.Cone.Tariff

end

/-! # Decomposing the private heights into individual cuts -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Cone.Tariff

open Finset Matrix
open scoped Classical

open FiniteLP

variable {V I : Type} [LinearOrder V] [Fintype V] [Fintype I]
  {f : I → Dart V} {c : I → ℤ} {trial : Bool} {Z : Witness (Row I) (Col V I)}

variable {x : Col V I → ℤ}

def height (x : Col V I → ℤ) (i : I) := -charge x i i

def cut (x : Col V I → ℤ) (i : I) (a : ℤ) : Finset V :=
  univ.filter fun v ↦ a ≤ level x i v

def band (f : I → Dart V) (x : Col V I → ℤ) (i : I) :=
  let l := level x i (high (f i))
  Ioc l (l + height x i)

omit [Fintype V] [Fintype I] in
theorem band_size (h : Control f x) (i : I) :
    ((band f x i).card : ℤ) = height x i := by
  have := h.diag i
  simp [band,height,Int.card_Ioc]
  omega

omit [Fintype I] in
theorem cut_ends (h : Control f x) {i : I} {a : ℤ} (ha : a ∈ band f x i) :
    low (f i) ∈ cut x i a ∧ high (f i) ∉ cut x i a := by
  have := h.gap i
  simp [cut]
  simp [band,height] at ha
  omega

omit [Fintype I] in
theorem cut_cross (h : Control f x) {i : I} {a : ℤ} (ha : a ∈ band f x i) :
    crosses (cut x i a) (f i) := by
  obtain ⟨p,q⟩ := cut_ends h ha
  simp [cross_axis,p,q]

omit [Fintype I] in
theorem bill_sum (h : Control f x) (i j : I) :
    ∑ a ∈ band f x i, bill (cut x i a) f i j ≤ charge x i j := by
  by_cases e : j = i
  · subst j
    have eq : ∑ a ∈ band f x i, bill (cut x i a) f i i =
        ∑ _a ∈ band f x i, (-1 : ℤ) :=
      sum_congr rfl fun a ha ↦ by simp [bill,cut_cross h ha]
    rw [eq,sum_const,nsmul_eq_mul,band_size h]
    simp [height]
  let l := level x i (low (f j))
  let r := level x i (high (f j))
  let B := (band f x i).filter (fun a ↦ crosses (cut x i a) (f j))
  have bound : B ⊆ Ioc (min l r) (max l r) := by
    intro a ha
    have neq := (cross_axis _ _).mp (mem_filter.mp ha).2
    rw [mem_Ioc]
    simp [cut] at neq
    unfold l r
    omega
  have card : (B.card : ℤ) ≤ |l-r| := by
    have b := card_le_card bound
    rw [Int.card_Ioc] at b
    have := abs_le.mp (le_refl |l-r|)
    have := abs_nonneg (l-r)
    omega
  have sum : ∑ a ∈ band f x i, bill (cut x i a) f i j = B.card := by
    calc
      _ = ∑ _ ∈ B, (1:ℤ) := by
        unfold B
        rw [sum_filter]
        simp [bill,e]
      _ = _ := by simp
  rw [sum]
  exact card.trans (h.other i j (Ne.symm e))

omit [LinearOrder V] [Fintype V] in
theorem bill_cost (f : I → Dart V) (S : Finset V) (i : I) (z : I → ℤ) :
    bill S f i ⬝ᵥ z = load f z S - 2*z i := by
  simp [bill,load,dotProduct,sub_mul,ite_mul,sum_sub_distrib]

theorem bill_lower {z : I → ℤ} (h : Control f x) (nn : ∀ i, 0 ≤ z i) (i : I) :
    ∑ a ∈ band f x i, (load f z (cut x i a) - 2*z i) ≤ charge x i ⬝ᵥ z := by
  simp_rw [← bill_cost]
  rw [← sum_dotProduct]
  apply sum_le_sum
  intro j _
  rw [Finset.sum_apply]
  exact mul_le_mul_of_nonneg_right (bill_sum h i j) (nn j)

end GroupOptimization.DeltaModularIP.Shared.Flow.Cone.Tariff

end

/-! # The minimum price per flipped edge -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Cone.Tariff

open Finset Matrix
open scoped Classical

open FiniteLP

variable {V I : Type} [LinearOrder V] [Fintype V] [Fintype I]
  {f : I → Dart V} {c : I → ℤ} {trial : Bool} {Z : Witness (Row I) (Col V I)}

variable {x : Col V I → ℤ} {z : I → ℤ}

omit [LinearOrder V] in
theorem total_lhs (f : I → Dart V) (x : Col V I → ℤ) (z : I → ℤ) :
    z ⬝ᵥ lhs f x = rate x * gain z + price x ⬝ᵥ flux f z + ∑ i, charge x i ⬝ᵥ z := by
  rw [dot_flux,gain,mul_sum]
  simp_rw [dotProduct_comm (charge x _)]
  unfold lhs
  simp_rw [dotProduct_comm (Values f _)]
  unfold dotProduct
  simp_rw [mul_add, sum_add_distrib, mul_sum]
  rw [add_assoc]
  congr 1
  · exact sum_congr rfl fun i _ ↦ mul_comm _ _
  congr 1
  rw [sum_comm]

theorem total_bound (hc : Control f x) (hz : Feasible f z) :
    rate x * gain z ≤ z ⬝ᵥ lhs f x := by
  rw [total_lhs,hz.flow,dotProduct_zero,add_zero]
  refine le_add_of_nonneg_right (sum_nonneg ?_)
  intro i _
  exact le_trans (sum_nonneg fun a ha ↦ sub_nonneg.mpr (hz.cut _ _ (cut_cross hc ha)))
    (bill_lower hc hz.nonneg i)

theorem dual_bound (H : (model f c trial).Cert Z) (h : Feasible f z) :
    rate Z.x * gain z ≤ (Z.p:ℤ) * (c ⬝ᵥ z) := by
  obtain ⟨_,ctl,main⟩ := (primal_iff _).mp H.primal
  refine (total_bound ctl h).trans ?_
  rw [dotProduct_comm z]
  unfold dotProduct
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro i _
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (main i) (h.nonneg i)

theorem optimalDensity :
    ∀ {V I : Type} [LinearOrder V] [Fintype V] [Fintype I] (f : I → Dart V) (c : I → ℤ)
      (Z : Witness (Row I) (Col V I)), (model f c true).Cert Z →
      Density f c (usage Z.y) Z.p (rate Z.x) := by
  intro V I _ _ _ f c Z H
  have feas := usage_ok H
  have bound := usage_bound H
  have sign := ((primal_iff _).mp H.primal).1.1
  have tight := H.tight
  rw [obj_int,rhs,ite_eq_left rfl] at tight
  have eq : (Z.p:ℤ) * (c ⬝ᵥ usage Z.y) = rate Z.x * gain (usage Z.y) := by
    refine le_antisymm ?_ (dual_bound H feas)
    rw [← tight,mul_comm]
    exact mul_le_mul_of_nonpos_left bound sign
  refine ⟨by exact_mod_cast H.pos,sign,fun y b h ↦ dual_bound H (binaryValid f y b h),feas,eq,?_⟩
  intro neg
  have eq' := mul_right_cancel₀ neg.ne (show (Z.q:ℤ) * rate Z.x = gain (usage Z.y) * rate Z.x by
    rw [tight,eq,mul_comm])
  rw [← eq']
  exact_mod_cast H.denom

end GroupOptimization.DeltaModularIP.Shared.Flow.Cone.Tariff

end

/-! # Exposing a binary direction through each positive dual component -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Cone.Tariff

open Finset Matrix
open scoped Classical

open Stable.Box

variable {V : Type} {m : ℕ} {p a : ℤ} {z x y w : Fin m → ℤ} {D : Fin m → Dart V}

def extract (z : Fin m → ℤ) (a : ℤ) : Fin m → ℤ :=
  fun i ↦ if a < 0 ∧ 0 < z i then 1 else 0

theorem marked [Fintype V] (h : Density D w z p a) {i : Fin m} (pos : 0 < z i) :
    ∃ x, within z x ∧ bits x ∧ flux D x = 0 ∧ x i = 1 ∧ p * (w ⬝ᵥ x) = a * gain x := by
  by_contra no
  let v : Fin m → ℤ := fun j ↦ if j = i then 1 else 0
  let r := p • w - a • ((fun _ ↦ (1:ℤ)) : Fin m → ℤ) - v
  have cost (x : Fin m → ℤ) : r ⬝ᵥ x = p * (w ⬝ᵥ x) - a * gain x - x i := by
    unfold r
    rw [sub_dotProduct,sub_dotProduct,smul_dotProduct,smul_dotProduct,smul_eq_mul,smul_eq_mul]
    simp [dotProduct,v,gain,ite_mul]
  have cert : localPrice D z r := by
    intro x sub hx flow
    rw [cost]
    have le := h.compare x hx flow
    rcases hx i with u|u
    · omega
    have ne : p * (w ⬝ᵥ x) ≠ a * gain x := fun eq ↦ no ⟨x,sub,hx,flow,u,eq⟩
    omega
  have b := cutCone _ _ _ h.feasible cert
  rw [cost,h.tight] at b
  omega

theorem mass_bound (hx : bits x) : 0 ≤ gain x ∧ gain x ≤ m := by
  have lo (i) : 0 ≤ x i := by rcases hx i with h|h <;> omega
  have hi (i) : x i ≤ 1 := by rcases hx i with h|h <;> omega
  exact ⟨sum_nonneg fun i _ ↦ lo i,(sum_le_sum fun i _ ↦ hi i).trans (by simp)⟩

theorem mass_pos (hx : bits x) {i} (h : x i = 1) : 0 < gain x := by
  have lo (i) : 0 ≤ x i := by rcases hx i with h'|h' <;> omega
  exact lt_of_lt_of_le (by omega : 0 < x i) (single_le_sum (fun j _ ↦ lo j) (mem_univ i))

theorem scaled_bits (hx : bits x) (hy : bits y) : restricts m (gain x • y) := by
  have mg := mass_bound hx
  intro i
  rcases hy i with h|h <;> simp [h,abs_of_nonneg mg.1]
  omega

theorem unique (hx : bits x) (hy : bits y) (hp : 0 < p)
    (u : p * (tilt m w ⬝ᵥ x) = a * gain x) (v : p * (tilt m w ⬝ᵥ y) = a * gain y)
    (px : 0 < gain x) (py : 0 < gain y) : x = y := by
  have eq : gain y • x = gain x • y := by
    refine (gridDigits m w).1 _ _ (scaled_bits hy hx) (scaled_bits hx hy) ?_
    rw [dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul]
    apply mul_left_cancel₀ hp.ne'
    rw [mul_left_comm, u, mul_left_comm p, v]
    ring
  funext i
  have t := congrFun eq i
  rcases hx i with u|u <;> rcases hy i with v|v <;> simp [u,v] at t ⊢ <;> omega

theorem choose [Fintype V] (h : Density D (tilt m w) z p a) (neg : a < 0) :
    let x := extract z a
    bits x ∧ flux D x = 0 ∧ 0 < gain x ∧ p * (tilt m w ⬝ᵥ x) = a * gain x := by
  obtain ⟨i,pos⟩ : ∃ i, 0 < z i := by
    by_contra! no
    exact (h.detects neg).not_ge (sum_nonpos fun j _ ↦ no j)
  obtain ⟨x,sub,hx,flow,ix,eq⟩ := marked h pos
  have px := mass_pos hx ix
  suffices extract z a = x by simpa only [this] using And.intro hx (And.intro flow (And.intro px eq))
  funext j
  rcases (h.feasible.nonneg j).eq_or_lt with g|g
  · simp [extract,sub j g.symm,← g]
  obtain ⟨y,_,hy,_,jy,eq'⟩ := marked h g
  have xy := unique hx hy h.scale eq eq' px (mass_pos hy jy)
  simp [extract,neg,g,xy,jy]

theorem unit_bound (h : bits x) : restricts m x := by
  intro i
  have := i.isLt
  rcases h i with u|u <;> simp [u]
  omega

theorem restore (h : restricts m x) (k : restricts m y)
    (le : tilt m w ⬝ᵥ x ≤ tilt m w ⬝ᵥ y) : w ⬝ᵥ x ≤ w ⬝ᵥ y :=
  le_of_not_gt fun gt ↦ le.not_gt ((gridDigits m w).2 y x k h gt)

theorem average [Fintype V] (h : Density D (tilt m w) z p a) (hx : bits x)
    (eq : p * (tilt m w ⬝ᵥ x) = a * gain x)
    (hy : bits y) (flow : flux D y = 0) :
    gain y * (w ⬝ᵥ x) ≤ gain x * (w ⬝ᵥ y) := by
  have hi := mul_le_mul_of_nonneg_left (h.compare y hy flow) (mass_bound hx).1
  rw [← smul_eq_mul,← smul_eq_mul,← dotProduct_smul,← dotProduct_smul]
  apply restore (scaled_bits hy hx) (scaled_bits hx hy)
  rw [dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul]
  apply le_of_mul_le_mul_left _ h.scale
  rw [mul_left_comm p,eq,mul_left_comm p]
  simpa only [mul_assoc,mul_left_comm,mul_comm] using hi

theorem improving [Fintype V] (h : Density D (tilt m w) z p a) :
    bits (extract z a) ∧ flux D (extract z a) = 0 ∧ w ⬝ᵥ extract z a ≤ 0 ∧
      ∀ y, bits y → flux D y = 0 → (m:ℤ) * (w ⬝ᵥ extract z a) ≤ w ⬝ᵥ y := by
  have zero : restricts m (0 : Fin m → ℤ) := by intro i; simp
  rcases h.sign.eq_or_lt with ha|ha
  · have eq : extract z a = 0 := by funext; simp [extract,ha]
    rw [eq,dotProduct_zero,mul_zero]
    refine ⟨fun _ ↦ .inl rfl,by simp [flux],le_rfl,?_⟩
    intro y hy flow
    rw [← dotProduct_zero w]
    refine restore zero (unit_bound hy) ?_
    rw [dotProduct_zero]
    apply le_of_mul_le_mul_left _ h.scale
    rw [mul_zero]
    simpa [ha] using h.compare y hy flow
  obtain ⟨b,f,pos,eq⟩ := choose h ha
  have nonpos : w ⬝ᵥ extract z a ≤ 0 := by
    rw [← dotProduct_zero w]
    refine restore (unit_bound b) zero ?_
    apply le_of_mul_le_mul_left _ h.scale
    rw [eq,dotProduct_zero,mul_zero]
    exact mul_nonpos_of_nonpos_of_nonneg ha.le pos.le
  refine ⟨b,f,nonpos,?_⟩
  intro y hy flow
  rcases le_total 0 (w ⬝ᵥ y) with lo|lo
  · exact (mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg _) nonpos).trans lo
  calc
    _ ≤ gain y * (w ⬝ᵥ extract z a) :=
      mul_le_mul_of_nonpos_right (mass_bound hy).2 nonpos
    _ ≤ gain (extract z a) * (w ⬝ᵥ y) := average h b eq hy flow
    _ ≤ _ := by simpa using mul_le_mul_of_nonpos_right (show 1 ≤ gain (extract z a) by omega) lo

end GroupOptimization.DeltaModularIP.Shared.Flow.Cone.Tariff

end

/-! # Both auxiliary programs have bounded objectives and small matrices -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Cone.Tariff

open Finset Matrix
open scoped Classical

open FiniteLP

variable {V I : Type} [LinearOrder V] [Fintype V] [Fintype I]
  {f : I → Dart V} {c : I → ℤ} {trial : Bool} {Z : Witness (Row I) (Col V I)}

private theorem scaled {W J : Type} [Fintype J] {P : Problem W J}
    {r : ℤ} (pos : 0 < r) {x : J → ℤ} (ok : P.A *ᵥ x ≤ r • P.b) :
    ∃ y : J → ℚ, P.A.map (Int.castRingHom ℚ) *ᵥ y ≤ (fun i ↦ (P.b i : ℚ)) := by
  refine ⟨fun j ↦ (x j : ℚ) / r, fun i ↦ ?_⟩
  have h : ∑ j, P.A i j * x j ≤ r * P.b i := ok i
  simp only [mulVec,dotProduct,Matrix.map_apply,Int.coe_castRingHom,← mul_div_assoc,
    ← Finset.sum_div]
  rw [div_le_iff₀ (show (0:ℚ) < r by exact_mod_cast pos),mul_comm (P.b i : ℚ)]
  exact_mod_cast h

theorem no_ray (f : I → Dart V) (c : I → ℤ) (trial : Bool)
    (x : Col V I → ℚ) (h : (model f c trial).A.map (Int.castRingHom ℚ) *ᵥ x ≤ 0) :
    (Int.castRingHom ℚ ∘ (model f c trial).c) ⬝ᵥ x ≤ 0 := by
  rw [objective]
  split
  · have ht := h (.inl true)
    rw [cap_row] at ht
    simpa [cap] using ht
  apply sum_nonpos
  intro i _
  have hi := h (.inr (.inr (i,i,false)))
  rw [bound_row] at hi
  simpa [factor,slope] using hi

theorem trial_ok (f : I → Dart V) (c : I → ℤ) : (model f c true).Ok := by
  let t := -(∑ i, |c i|)
  have nn : t ≤ 0 := neg_nonpos.mpr (sum_nonneg fun _ _ ↦ abs_nonneg _)
  let x := point t (0 : V → ℤ) (0 : I → V → ℤ) (0 : I → I → ℤ)
  have ctl : Control f x := by
    constructor <;> intros <;> simp [x,point,level,charge]
  refine ⟨scaled (r := 1) (x := x) (by norm_num) ((primal_iff _).mpr
    ⟨⟨nn,by simp⟩,ctl,?_⟩),no_ray f c true⟩
  intro i
  have h := single_le_sum (f := fun i ↦ |c i|) (fun _ _ ↦ abs_nonneg _) (mem_univ i)
  have p : price x = 0 := rfl
  rw [lhs,p,dotProduct_zero]
  simpa [x,point,rate,charge] using
    (show t ≤ c i from (neg_le_neg h).trans (neg_abs_le _))

theorem final_ok (f : I → Dart V) (c : I → ℤ)
    (loc : ∀ x, bits x → flux f x = 0 → 0 ≤ c ⬝ᵥ x) : (model f c false).Ok := by
  obtain ⟨Z,h⟩ := optimalPair (model f c true) (trial_ok f c)
  obtain ⟨pos,sign,_,valid,tight,live⟩ := optimalDensity f c Z h
  have zero : rate Z.x = 0 := by
    refine sign.antisymm (le_of_not_gt ?_)
    intro neg
    have bound := cutCone _ _ c valid (fun x _ ↦ loc x)
    exact (mul_neg_of_neg_of_pos neg (live neg)).not_ge (tight ▸ mul_nonneg pos.le bound)
  obtain ⟨_,ctl,main⟩ := (primal_iff _).mp h.primal
  exact ⟨scaled pos ((primal_iff _).mpr ⟨⟨sign,fun _ ↦ zero⟩,ctl,main⟩),no_ray f c false⟩

omit [Fintype V] [Fintype I] in
theorem small (f : I → Dart V) (c : I → ℤ) (b : Bool) : (model f c b).Small 2 := by
  rintro (d|j|⟨i,j,d⟩) (k|v|⟨l,v⟩|⟨l,k⟩)
  all_goals
    apply Nat.size_le.mpr
    simp only [model, Matrix.of_apply, entry, cap, Values, Dart.val, Pi.sub_apply,
      atom, sgn, u, slope, factor, axis]
    first | decide | split_ifs <;> norm_num

theorem auxiliary :
    ∀ {V I : Type} [LinearOrder V] [Fintype V] [Fintype I] (f : I → Dart V) (c : I → ℤ),
      (model f c true).Ok ∧
      ((∀ x, bits x → flux f x = 0 → 0 ≤ c ⬝ᵥ x) → (model f c false).Ok) ∧
      ∀ trial, (model f c trial).Small 2 := fun f c ↦ ⟨trial_ok f c,final_ok f c,small f c⟩

end GroupOptimization.DeltaModularIP.Shared.Flow.Cone.Tariff

end

/-! # Numbering the two auxiliary linear programs -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Cone.Tariff

open Finset Matrix
open scoped Classical

open Stable GroupSFM GroupSFM.Machine GroupConstrainedIP TrimodularIP.Margin

variable {Ω : Type} {E : Env Ω} {n m : Ω → ℕ} {src : Ω → Value}
  {f : ∀ i, Fin (m i) → Dart (Fin (n i))} {c : ∀ i, Fin (m i) → ℤ}

def rN (m : ℕ) : Stable.Numbering (Row (Fin m)) :=
  Numbering.binary.sum ((Numbering.fin m).sum ((Numbering.fin m).prod
    ((Numbering.fin m).prod Numbering.binary)))

def cN (n m : ℕ) : Stable.Numbering (Col (Fin n) (Fin m)) :=
  (Numbering.fin 1).sum ((Numbering.fin n).sum (((Numbering.fin m).prod (Numbering.fin n)).sum
    ((Numbering.fin m).prod (Numbering.fin m))))

theorem colsCode (a : ∀ i, Col (Fin (n i)) (Fin (m i)) → Value)
    (hn : SP E (fun i ↦ .idx (n i))) (hm : SP E (fun i ↦ .idx (m i)))
    (r : SP E (fun i ↦ a i (.inl 0)))
    (p : SP E (fun i ↦ .vec (n i) fun v ↦ a i (.inr (.inl v))))
    (l : SP E (fun i ↦ .vec (m i) fun j ↦ .vec (n i) fun v ↦ a i (.inr (.inr (.inl (j,v))))))
    (b : SP E (fun i ↦ .vec (m i) fun j ↦ .vec (m i) fun k ↦ a i (.inr (.inr (.inr (j,k)))))) :
    SP E (fun i ↦ (cN (n i) (m i)).table (a i)) := by
  let L := fun i ↦ (Numbering.fin (m i)).prod (Numbering.fin (n i))
  let B := fun i ↦ (Numbering.fin (m i)).prod (Numbering.fin (m i))
  refine NumberLP.sumTable (fun _ ↦ Numbering.fin 1)
    (fun i ↦ (Numbering.fin (n i)).sum ((L i).sum (B i))) a ?_ ?_
  · exact (Run.one E).vec fun _ h _ ↦ (r.pull h).congr fun i ↦ by
      rw [show (Numbering.fin 1).e i.2 = 0 from Subsingleton.elim _ _]
  refine NumberLP.sumTable (fun i ↦ Numbering.fin (n i)) (fun i ↦ (L i).sum (B i))
    (fun i j ↦ a i (.inr j)) p ?_
  refine NumberLP.sumTable L B (fun i j ↦ a i (.inr (.inr j))) ?_ ?_
  · exact NumberLP.prodTable (fun i ↦ Numbering.fin (m i)) (fun i ↦ Numbering.fin (n i))
      (fun i j ↦ a i (.inr (.inr (.inl j)))) hn l
  exact NumberLP.prodTable (fun i ↦ Numbering.fin (m i)) (fun i ↦ Numbering.fin (m i))
    (fun i j ↦ a i (.inr (.inr (.inr j)))) hm b

theorem rowsCode (a : ∀ i, Row (Fin (m i)) → Value)
    (hm : SP E (fun i ↦ .idx (m i)))
    (r : SP E (fun i ↦ Numbering.binary.table fun b ↦ a i (.inl b)))
    (p : SP E (fun i ↦ .vec (m i) fun j ↦ a i (.inr (.inl j))))
    (t : SP E (fun i ↦ .vec (m i) fun j ↦ .vec (m i) fun k ↦
      Numbering.binary.table fun b ↦ a i (.inr (.inr (j,k,b))))) :
    SP E (fun i ↦ (rN (m i)).table (a i)) := by
  let M := fun i ↦ Numbering.fin (m i)
  let T := fun i ↦ (M i).prod Numbering.binary
  refine NumberLP.sumTable (fun _ ↦ Numbering.binary)
    (fun i ↦ (M i).sum ((M i).prod (T i))) a r ?_
  refine NumberLP.sumTable M (fun i ↦ (M i).prod (T i))
    (fun i j ↦ a i (.inr j)) p ?_
  refine NumberLP.prodTable M T (fun i j ↦ a i (.inr (.inr j)))
    (hm.mul (Run.const E 2)) ?_
  have table : SP E (fun i ↦ .vec (m i) fun j ↦ (T i).table fun k ↦
      a i (.inr (.inr (j,k)))) := by
    refine hm.vec fun D h j ↦ ?_
    exact NumberLP.prodTable (E := D) (fun i ↦ M i.1) (fun _ ↦ Numbering.binary)
      (fun i k ↦ a i.1 (.inr (.inr (i.2,k)))) (Run.const D 2) ((t.pull h).get j)
  exact table

end GroupOptimization.DeltaModularIP.Shared.Flow.Cone.Tariff

end

/-! # Orienting a signed column using just its two nonzero entries -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Cone.Tariff

open Finset Matrix
open scoped Classical

open Stable GroupSFM GroupSFM.Machine GroupConstrainedIP TrimodularIP.Margin

variable {Ω : Type} {E : Env Ω} {n m : Ω → ℕ} {src : Ω → Value}
  {f : ∀ i, Fin (m i) → Dart (Fin (n i))} {c : ∀ i, Fin (m i) → ℤ}

theorem endpoints {V : Type} [LinearOrder V] (d : Dart V) :
    low d < high d ∧ ∀ v, d.val v ≠ 0 ↔ v = low d ∨ v = high d := by
  have diff := d.diff
  have supp : ∀ v, d.val v ≠ 0 ↔ v = d.tail.1 ∨ v = d.head.1 := by
    intro v
    by_cases h : v = d.tail.1
    · cases s : d.tail.2 <;> simp [h,Dart.val,atom,diff,sgn,s]
    by_cases g : v = d.head.1
    · cases s : d.head.2 <;> simp [Dart.val,atom,g,diff.symm,sgn,s]
    simp [Dart.val,atom,h,g]
  rcases lt_or_gt_of_ne diff with h|h
  · simp only [low,high,min_eq_left h.le,max_eq_right h.le,supp,h,and_self,iff_self,implies_true]
  simp [low,high,min_eq_right h.le,max_eq_left h.le,supp,h,or_comm]

theorem axis_ite {V : Type} [LinearOrder V] (d : Dart V) (v : V) :
    axis d v = if d.val v = 0 then 0 else if ∃ w, w < v ∧ d.val w ≠ 0 then -1 else 1 := by
  obtain ⟨lt,h⟩ := endpoints d
  by_cases g : d.val v = 0
  · have k := mt (h v).mpr (not_not.mpr g)
    simp [axis,u,g,Ne.symm (not_or.mp k).1,Ne.symm (not_or.mp k).2]
  rw [ite_eq_right g]
  rcases (h v).mp g with rfl|rfl
  · have ne : ¬∃ w, w < low d ∧ d.val w ≠ 0 := by
      rintro ⟨w,k,l⟩
      rcases (h w).mp l with rfl|rfl <;> order
    simp [axis,u,lt.ne',ne]
  rw [ite_eq_left ⟨low d,lt,(h _).mpr (.inl rfl)⟩]
  simp [axis,u,lt.ne]

theorem axisCode {d : ∀ i, Dart (Fin (n i))} {v : ∀ i, Fin (n i)}
    (a : SP E (fun i ↦ .integerVector (d i).val)) (p : SP E (fun i ↦ .idx (v i).val)) :
    SP E (fun i ↦ .rat (axis (d i) (v i))) := by
  have first := (a.entry p).eqQ (Run.zeroQ E)
  have prev := a.len.any (R := fun i w ↦ w < v i ∧ (d i).val w ≠ 0) fun D h j ↦
    ((j.lt (p.pull h)).conj ((((a.pull h).entry j).eqQ (Run.zeroQ D)).neg)).iff
      fun _ ↦ by simp only [Int.cast_eq_zero]; rfl
  refine (first.ite (Run.zeroQ E) (prev.ite (Run.oneQ E).negQ (Run.oneQ E))).congr fun i ↦ ?_
  rw [axis_ite]
  simp [apply_ite Value.rat]

theorem boolCode {s : Ω → Bool} (key : SP E (fun i ↦ Numbering.binary.key (s i))) :
    SP E (fun i ↦ .bit (decide (s i = true))) :=
  (key.eqFin (WalkLP.side true)).iff fun _ ↦ Numbering.binary.e.symm.injective.eq_iff

end GroupOptimization.DeltaModularIP.Shared.Flow.Cone.Tariff

end

/-! # Computing the comparison and orientation coefficients -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Cone.Tariff

open Finset Matrix
open scoped Classical

open Stable GroupSFM GroupSFM.Machine GroupConstrainedIP TrimodularIP.Margin

variable {Ω : Type} {E : Env Ω} {n m : Ω → ℕ} {src : Ω → Value}
  {f : ∀ i, Fin (m i) → Dart (Fin (n i))} {c : ∀ i, Fin (m i) → ℤ}

variable {j k : ∀ i, Fin (m i)} {b : Ω → Bool}

theorem slopeCode (p : SP E (fun i ↦ .idx (j i).val))
    (q : SP E (fun i ↦ .idx (k i).val)) (r : SP E (fun i ↦ Numbering.binary.key (b i))) :
    SP E (fun i ↦ .rat (slope (j i) (k i) (b i))) := by
  have yes := boolCode r
  have one := Run.oneQ E
  refine ((p.eqFin q).ite (yes.ite one.negQ (Run.zeroQ E)) (yes.ite one one.negQ)).congr
    fun i ↦ ?_
  by_cases h : j i = k i <;> cases b i <;> simp [slope,sgn,h]

theorem factorCode (p : SP E (fun i ↦ .idx (j i).val))
    (q : SP E (fun i ↦ .idx (k i).val)) (r : SP E (fun i ↦ Numbering.binary.key (b i))) :
    SP E (fun i ↦ .rat (factor (j i) (k i) (b i))) := by
  have one := Run.oneQ E
  refine (((p.eqFin q).conj (boolCode r).neg).ite one one.negQ).congr fun i ↦ ?_
  by_cases h : j i = k i <;> cases b i <;> simp [factor,h]

theorem capCode (trial : Bool) (r : SP E (fun i ↦ Numbering.binary.key (b i))) :
    SP E (fun i ↦ .rat (cap trial (b i))) := by
  have one := Run.oneQ E
  cases trial
  · refine ((boolCode r).ite one one.negQ).congr fun i ↦ ?_
    cases b i <;> simp [cap]
  exact one.congr fun _ ↦ by simp [cap]

theorem pairCode {v w : ∀ i, Fin (m i)} (p : SP E (fun i ↦ .idx (j i).val))
    (q : SP E (fun i ↦ .idx (k i).val)) (r : SP E (fun i ↦ .idx (v i).val))
    (s : SP E (fun i ↦ .idx (w i).val)) :
    SP E (fun i ↦ .rat (u (j i,k i) (v i,w i))) := by
  refine (((p.eqFin r).conj (q.eqFin s)).ite (Run.oneQ E) (Run.zeroQ E)).congr fun i ↦ ?_
  simp [u,apply_ite Value.rat]

theorem bandRow (trial : Bool) (a : SP E (fun i ↦ graphCode (f i)))
    (p : SP E (fun i ↦ .idx (j i).val)) (q : SP E (fun i ↦ .idx (k i).val))
    (r : SP E (fun i ↦ Numbering.binary.key (b i))) :
    SP E (fun i ↦ (cN (n i) (m i)).table fun t ↦
      .rat (entry (f i) trial (.inr (.inr (j i,k i,b i))) t)) := by
  have hn : SP E (fun i ↦ .idx (n i)) := a.fst
  have hm : SP E (fun i ↦ .idx (m i)) := a.snd.len
  refine colsCode (fun i t ↦ .rat (entry (f i) trial (.inr (.inr (j i,k i,b i))) t))
    hn hm ((Run.zeroQ E).congr fun _ ↦ by simp [entry])
    (hn.vec fun D _ _ ↦ (Run.zeroQ D).congr fun _ ↦ by simp [entry]) ?_ ?_
  · have dir : SP E (fun i ↦ .integerVector (f i (k i)).val) := a.snd.get q
    refine hm.vec fun _ l x ↦ (hn.pull l).vec fun _ t v ↦ ?_
    have unit := Relax.CoreCode.unitCode (p.pull l) x
    have prod := ((slopeCode p q r).pull l).mulQ unit
    refine ((prod.pull t).mulQ (axisCode ((dir.pull l).pull t) v)).congr fun i ↦ ?_
    simp only [entry,Int.cast_mul]
    rfl
  refine hm.vec fun _ l x ↦ (hm.pull l).vec fun _ t y ↦ ?_
  have unit := pairCode ((p.pull l).pull t) ((q.pull l).pull t) (x.pull t) y
  exact ((((factorCode p q r).pull l).pull t).mulQ unit).congr fun _ ↦ by simp [entry]

end GroupOptimization.DeltaModularIP.Shared.Flow.Cone.Tariff

end

/-! # Reading the graph to construct the rectangular constraint matrix -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Cone.Tariff

open Finset Matrix
open scoped Classical

open Stable GroupSFM GroupSFM.Machine GroupConstrainedIP TrimodularIP.Margin

variable {Ω : Type} {E : Env Ω} {n m : Ω → ℕ} {src : Ω → Value}
  {f : ∀ i, Fin (m i) → Dart (Fin (n i))} {c : ∀ i, Fin (m i) → ℤ}

theorem balanceRow (trial : Bool) {j : ∀ i, Fin (m i)}
    (a : SP E (fun i ↦ graphCode (f i))) (p : SP E (fun i ↦ .idx (j i).val)) :
    SP E (fun i ↦ (cN (n i) (m i)).table fun t ↦
      .rat (entry (f i) trial (.inr (.inl (j i))) t)) := by
  have hn : SP E (fun i ↦ .idx (n i)) := a.fst
  have hm : SP E (fun i ↦ .idx (m i)) := a.snd.len
  refine colsCode (fun i t ↦ .rat (entry (f i) trial (.inr (.inl (j i))) t))
    hn hm ((Run.oneQ E).congr fun _ ↦ by simp [entry]) (a.snd.get p) ?_ ?_
  · exact hm.vec fun _ l _ ↦ (hn.pull l).vec fun D _ _ ↦
      (Run.zeroQ D).congr fun _ ↦ by simp [entry]
  exact hm.vec fun _ l _ ↦ (hm.pull l).vec fun _ t k ↦
    Relax.CoreCode.unitCode ((p.pull l).pull t) k

theorem rateRow (trial : Bool) {b : Ω → Bool} (a : SP E (fun i ↦ graphCode (f i)))
    (p : SP E (fun i ↦ Numbering.binary.key (b i))) :
    SP E (fun i ↦ (cN (n i) (m i)).table fun t ↦
      .rat (entry (f i) trial (.inl (b i)) t)) := by
  have hn : SP E (fun i ↦ .idx (n i)) := a.fst
  have hm : SP E (fun i ↦ .idx (m i)) := a.snd.len
  exact colsCode (fun i t ↦ .rat (entry (f i) trial (.inl (b i)) t))
    hn hm (capCode trial p)
    (hn.vec fun D _ _ ↦ (Run.zeroQ D).congr fun _ ↦ by simp [entry])
    (hm.vec fun _ l _ ↦ (hn.pull l).vec fun D _ _ ↦
      (Run.zeroQ D).congr fun _ ↦ by simp [entry])
    (hm.vec fun _ l _ ↦ (hm.pull l).vec fun D _ _ ↦
      (Run.zeroQ D).congr fun _ ↦ by simp [entry])

theorem matrixCode (trial : Bool) (a : SP E (fun i ↦ graphCode (f i))) :
    SP E (fun i ↦ (rN (m i)).table fun r ↦ (cN (n i) (m i)).table fun t ↦
      .rat (entry (f i) trial r t)) := by
  have hm : SP E (fun i ↦ .idx (m i)) := a.snd.len
  refine rowsCode (fun i r ↦ (cN (n i) (m i)).table fun t ↦ .rat (entry (f i) trial r t))
    hm ?_ (hm.vec fun _ l j ↦ balanceRow trial (a.pull l) j) ?_
  · exact (Run.const E Numbering.binary.n).vec fun D h b ↦
      rateRow trial (a.pull h) (WalkLP.atKey (E := D) (fun _ ↦ Numbering.binary) b)
  exact hm.vec fun _ l j ↦ (hm.pull l).vec fun D h k ↦
    (Run.const D Numbering.binary.n).vec fun F r b ↦
      bandRow trial (((a.pull l).pull h).pull r) ((j.pull h).pull r) (k.pull r)
        (WalkLP.atKey (E := F) (fun _ ↦ Numbering.binary) b)

end GroupOptimization.DeltaModularIP.Shared.Flow.Cone.Tariff

end

/-! # Solving either compact LP with the shared integer LP program -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Cone.Tariff

open Finset Matrix
open scoped Classical

open Stable GroupSFM GroupSFM.Machine GroupConstrainedIP TrimodularIP.Margin

variable {Ω : Type} {E : Env Ω} {n m : Ω → ℕ} {src : Ω → Value}
  {f : ∀ i, Fin (m i) → Dart (Fin (n i))} {c : ∀ i, Fin (m i) → ℤ}

theorem rhsCode (trial : Bool) (f : ∀ i, Fin (m i) → Dart (Fin (n i)))
    (a : SP E (fun i ↦ .integerVector (c i))) :
    SP E (fun i ↦ (rN (m i)).weights (model (f i) (c i) trial).b) := by
  refine rowsCode (fun i r ↦ .rat ((model (f i) (c i) trial).b r))
    a.len ?_ a ?_
  · exact (Run.const E Numbering.binary.n).vec fun D _ _ ↦
      (Run.zeroQ D).congr fun _ ↦ by simp [model]
  exact a.len.vec fun _ l _ ↦ (a.len.pull l).vec fun D _ _ ↦
    (Run.const D Numbering.binary.n).vec fun F _ _ ↦ (Run.zeroQ F).congr fun _ ↦ by simp [model]

theorem objectiveCode (trial : Bool) (c : ∀ i, Fin (m i) → ℤ)
    (a : SP E (fun i ↦ graphCode (f i))) :
    SP E (fun i ↦ (cN (n i) (m i)).weights (model (f i) (c i) trial).c) := by
  have hn : SP E (fun i ↦ .idx (n i)) := a.fst
  have hm : SP E (fun i ↦ .idx (m i)) := a.snd.len
  refine colsCode (fun i t ↦ .rat ((model (f i) (c i) trial).c t))
    hn hm ?_ (hn.vec fun D _ _ ↦ (Run.zeroQ D).congr fun _ ↦ by simp [model])
    (hm.vec fun _ l _ ↦ (hn.pull l).vec fun D _ _ ↦
      (Run.zeroQ D).congr fun _ ↦ by simp [model]) ?_
  · cases trial
    · exact (Run.zeroQ E).congr fun _ ↦ by simp [model]
    exact (Run.oneQ E).congr fun _ ↦ by simp [model]
  refine hm.vec fun _ l x ↦ (hm.pull l).vec fun D h y ↦ ?_
  cases trial
  · exact Relax.CoreCode.unitCode (x.pull h) y
  exact (Run.zeroQ D).congr fun _ ↦ by simp [model]

theorem solve (trial : Bool) (seed : Binary src (fun _ ↦ Seed.seed true))
    (graph : Binary src (fun i ↦ graphCode (f i)))
    (w : Binary src (fun i ↦ .integerVector (c i)))
    (ok : ∀ i, (model (f i) (c i) trial).Ok) :
    ∃ Z : ∀ i, FiniteLP.Witness (Row (Fin (m i))) (Col (Fin (n i)) (Fin (m i))),
      (∀ i, (model (f i) (c i) trial).Cert (Z i)) ∧
      Binary src (fun i ↦ Value.pair (.pair (.rat (Z i).p) ((cN (n i) (m i)).weights (Z i).x))
        (.pair (.rat (Z i).q) ((rN (m i)).weights (Z i).y))) := by
  have mat := Binary.map seed graph fun _ a ↦ matrixCode trial a
  have rhs := Binary.map seed w fun _ a ↦ rhsCode trial f a
  have obj := Binary.map seed graph fun _ a ↦ objectiveCode trial c a
  exact NumberLP.solve (fun i ↦ rN (m i)) (fun i ↦ cN (n i) (m i))
    (fun i ↦ model (f i) (c i) trial) 2 (seed.pair (mat.pair (rhs.pair obj)))
    (fun i ↦ small (f i) (c i) trial) ok

end GroupOptimization.DeltaModularIP.Shared.Flow.Cone.Tariff

end

/-! # Decoding the exposed direction in the original edge order -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Cone.Tariff

open Finset Matrix
open scoped Classical

open Stable GroupSFM GroupSFM.Machine GroupConstrainedIP TrimodularIP.Margin

variable {Ω : Type} {E : Env Ω} {n m : Ω → ℕ} {src : Ω → Value}
  {f : ∀ i, Fin (m i) → Dart (Fin (n i))} {c : ∀ i, Fin (m i) → ℤ}

theorem readKey {I : Ω → Type} (L : ∀ i, Stable.Numbering (I i)) {x : ∀ i, I i → ℤ}
    (j : ∀ i, I i) (val : SP E (fun i ↦ (L i).weights (x i)))
    (key : SP E (fun i ↦ (L i).key (j i))) :
    SP E (fun i ↦ .rat (x i (j i))) :=
  (val.entry (j := fun i ↦ (L i).e.symm (j i)) key).congr fun i ↦
    by simp only [Equiv.apply_symm_apply]

theorem rateCode {x : ∀ i, Col (Fin (n i)) (Fin (m i)) → ℤ}
    (v : SP E (fun i ↦ (cN (n i) (m i)).weights (x i))) :
    SP E (fun i ↦ .rat (rate (x i) : ℤ)) :=
  readKey (fun i ↦ cN (n i) (m i)) (fun _ ↦ .inl 0) v (Run.zero E)

theorem usageCode {y : ∀ i, Row (Fin (m i)) → ℤ} (hm : SP E (fun i ↦ .idx (m i)))
    (v : SP E (fun i ↦ (rN (m i)).weights (y i))) :
    SP E (fun i ↦ .integerVector (usage (y i))) := by
  refine hm.vector fun D l j ↦ ?_
  exact readKey (E := D) (fun i ↦ rN (m i.1)) (fun i ↦ .inr (.inl i.2)) (v.pull l)
    ((Run.const D 2).add j)

theorem extractCode {a : Ω → ℤ} {z : ∀ i, Fin (m i) → ℤ}
    (r : SP E (fun i ↦ .rat (a i))) (p : SP E (fun i ↦ .integerVector (z i))) :
    SP E (fun i ↦ .integerVector (extract (z i) (a i))) := by
  refine p.len.vector fun D l j ↦ ?_
  have zero := Run.zeroQ D
  have yes := (((r.pull l).ltQ zero).conj (zero.ltQ ((p.pull l).entry j)))
  exact (yes.ite (Run.oneQ D) zero).congr fun i ↦ by simp [extract,apply_ite Value.rat]

end GroupOptimization.DeltaModularIP.Shared.Flow.Cone.Tariff

end

/-! # Solving arbitrary signed binary transshipments -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Cone

open Finset Matrix
open scoped Classical

open Tariff Stable GroupSFM GroupSFM.Machine GroupConstrainedIP TrimodularIP.Margin

theorem step : Step := by
  intro Ω src n m f c hs hg hc
  have seed : Binary src (fun _ ↦ Seed.seed true) := bitData_iff.mp hs
  have graph := bitData_iff.mp hg
  have w := bitData_iff.mp hc
  have tilted := Binary.map seed w fun _ a ↦ Box.tiltCode a.len a
  obtain ⟨Z,h,z⟩ := Tariff.solve true seed graph tilted (fun i ↦ trial_ok _ _)
  have use := Binary.map seed (w.pair z.snd.snd) fun _ a ↦ usageCode a.fst.len a.snd
  have r := Binary.map seed z.fst.snd fun _ a ↦ rateCode a
  refine ⟨fun i ↦ extract (usage (Z i).y) (rate (Z i).x),bitData_iff.mpr ?_,?_⟩
  · exact Binary.map seed (r.pair use) fun _ a ↦ extractCode a.fst a.snd
  exact fun i ↦ improving (optimalDensity _ _ _ (h i))

theorem optimize : Optimize := fromStep step

end GroupOptimization.DeltaModularIP.Shared.Flow.Cone

end

/-! # A signed potential supported on a balanced shore -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Cone.Tariff

open Finset Matrix
open scoped Classical

open FiniteLP

variable {V I : Type} [LinearOrder V] [Fintype V] [Fintype I]
  {f : I → Dart V} {c : I → ℤ} {trial : Bool} {Z : Witness (Row I) (Col V I)}

variable {S : Finset V} {e : I}

omit [LinearOrder V] [Fintype I] in
theorem shore_potential (h : balanced f S) :
    ∃ p : V → ℤ, ∀ j, |Values f j ⬝ᵥ p| = if crosses S (f j) then 1 else 0 := by
  obtain ⟨η,sign,b⟩ := h
  unfold Signs at sign
  let p := fun v ↦ if v ∈ S then η v else 0
  refine ⟨p,fun j ↦ ?_⟩
  rw [dotProduct_comm,Values,Dart.val,dotProduct_sub,dot_atom,dot_atom]
  have val (x : State V) : |sgn x.2| = 1 := by cases x.2 <;> simp [sgn]
  by_cases u : (f j).tail.1 ∈ S
  · by_cases v : (f j).head.1 ∈ S
    · have eq := b j ⟨u,v⟩
      rw [Values,Dart.val,dotProduct_sub,dot_atom,dot_atom] at eq
      simp only [p,ite_eq_left u,ite_eq_left v,eq]
      simp [crosses,u,v]
    simp [p,crosses,u,v,abs_mul,sign,val]
  by_cases v : (f j).head.1 ∈ S <;> simp [p,crosses,u,v,abs_mul,sign,val]

omit [Fintype I] in
theorem absorb (h : balanced f S ∨ balanced f Sᶜ) (cross : crosses S (f e)) :
    ∃ p : V → ℤ, ∀ j, Values f j ⬝ᵥ p ≤ bill S f e j := by
  obtain ⟨p,hp⟩ : ∃ p : V → ℤ, ∀ j, |Values f j ⬝ᵥ p| = if crosses S (f j) then 1 else 0 := by
    rcases h with h|h
    · exact shore_potential h
    obtain ⟨p,hp⟩ := shore_potential h
    refine ⟨p,fun j ↦ ?_⟩
    have t : crosses Sᶜ (f j) ↔ crosses S (f j) := by simp [crosses]; tauto
    rw [hp,t]
  have edge := hp e
  rw [ite_eq_left cross] at edge
  by_cases eq : Values f e ⬝ᵥ p = 1
  · refine ⟨-p,fun j ↦ ?_⟩
    rw [dotProduct_neg,bill]
    by_cases h : j = e
    · subst j
      simp [eq,cross]
    rw [ite_eq_right h,sub_zero,← hp]
    exact neg_le_abs _
  refine ⟨p,fun j ↦ ?_⟩
  rw [bill]
  by_cases h : j = e
  · subst j
    rw [ite_eq_left cross,ite_eq_left rfl]
    rw [((abs_eq (by decide : (0:ℤ) ≤ 1)).mp edge).resolve_left eq]
    decide
  rw [ite_eq_right h,sub_zero,← hp]
  exact le_abs_self _

end GroupOptimization.DeltaModularIP.Shared.Flow.Cone.Tariff

end

/-! # Removing a unit of height without increasing other gradients -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Cone.Tariff

open Finset Matrix
open scoped Classical

open FiniteLP

variable {V I : Type} [LinearOrder V] [Fintype V] [Fintype I]
  {f : I → Dart V} {c : I → ℤ} {trial : Bool} {Z : Witness (Row I) (Col V I)}

variable {x : Col V I → ℤ} {e : I} {a : ℤ}

def lower (f : I → Dart V) (x : Col V I → ℤ) (e : I) (a : ℤ) (p : V → ℤ) :=
  point (rate x) (price x + p)
    (fun i ↦ if i = e then level x e - flag (cut x e a) else level x i)
    (fun i ↦ if i = e then charge x e - bill (cut x e a) f e else charge x i)

omit [Fintype I] in
theorem gradient (x : Col V I → ℤ) (e : I) (a : ℤ) (d : Dart V) :
    |(level x e - flag (cut x e a)) (low d) - (level x e - flag (cut x e a)) (high d)| =
    |level x e (low d) - level x e (high d)| -
      if crosses (cut x e a) d then 1 else 0 := by
  rw [cross_axis]
  simp only [Pi.sub_apply,flag,cut,mem_filter,mem_univ,true_and,abs_eq_max_neg]
  split_ifs <;> omega

omit [Fintype I] in
theorem lower_control (h : Control f x) (pos : 0 < height x e)
    (lo : low (f e) ∈ cut x e a) (hi : high (f e) ∉ cut x e a) (p : V → ℤ) :
    Control f (lower f x e a p) := by
  have he : crosses (cut x e a) (f e) := by simp [cross_axis,lo,hi]
  constructor
  · intro i
    by_cases eq : i = e
    · subst i
      simp [lower,point,charge,bill,he]
      unfold height charge at pos
      omega
    simpa [lower,point,charge,eq] using h.diag i
  · intro i
    by_cases eq : i = e
    · subst i
      have g := h.gap e
      unfold level charge at g
      simp [lower,point,charge,level,bill,he,flag,lo,hi]
      omega
    simpa [lower,point,charge,level,eq] using h.gap i
  intro i j ne
  by_cases eq : i = e
  · subst i
    have d := sub_le_sub (h.other e j ne)
      (le_refl (if crosses (cut x e a) (f j) then (1:ℤ) else 0))
    rw [← gradient] at d
    simpa [lower,point,charge,level,bill,ne.symm] using d
  simpa [lower,point,charge,level,eq] using h.other i j ne

end GroupOptimization.DeltaModularIP.Shared.Flow.Cone.Tariff

end

/-! # A balanced shore contradicts optimality of the secondary program -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Cone.Tariff

open Finset Matrix
open scoped Classical

open FiniteLP

variable {V I : Type} [LinearOrder V] [Fintype V] [Fintype I]
  {f : I → Dart V} {c : I → ℤ} {trial : Bool} {Z : Witness (Row I) (Col V I)}

variable {x : Col V I → ℤ} {e : I} {a : ℤ} {p : V → ℤ}

omit [Fintype I] in
theorem lower_charge (f : I → Dart V) (x : Col V I → ℤ) (e : I) (a : ℤ)
    (p : V → ℤ) (i j : I) :
    charge (lower f x e a p) i j =
      charge x i j - if i = e then bill (cut x e a) f e j else 0 := by
  by_cases eq : i = e <;> simp [lower,charge,point,eq]

theorem lower_objective (hit : crosses (cut x e a) (f e)) (p : V → ℤ) :
    (∑ i, charge (lower f x e a p) i i) = (∑ i, charge x i i) + 1 := by
  simp_rw [lower_charge]
  rw [sum_sub_distrib]
  simp [bill,hit]

theorem lower_lhs (cost : ∀ j, Values f j ⬝ᵥ p ≤ bill (cut x e a) f e j) (j : I) :
    lhs f (lower f x e a p) j ≤ lhs f x j := by
  have eq : price (lower f x e a p) = price x + p := rfl
  simp only [lhs,eq,dotProduct_add,lower_charge,sum_sub_distrib]
  rw [sum_ite_eq',ite_eq_left (mem_univ _)]
  change rate x + _ ≤ _
  linarith [cost j]

theorem maximal {A B : Type} [Fintype A] [Fintype B] {L : Problem A B}
    {Y : Witness A B} (h : L.Cert Y) (w : B → ℤ)
    (ok : L.A *ᵥ w ≤ (Y.p:ℤ) • L.b) : L.c ⬝ᵥ w ≤ L.c ⬝ᵥ Y.x := by
  apply le_of_mul_le_mul_left _ (show 0 < (Y.q:ℤ) by exact_mod_cast h.denom)
  rw [h.tight,← smul_eq_mul,← smul_dotProduct,← h.dual,mulVec_transpose,← dotProduct_mulVec,
    dotProduct_comm Y.y,← smul_eq_mul,← smul_dotProduct]
  exact sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (ok i) (h.nonneg i)

theorem both_hard (H : (model f c false).Cert Z)
    (pos : 0 < height Z.x e) (hit : crosses (cut Z.x e a) (f e)) :
    ¬balanced f (cut Z.x e a) ∧ ¬balanced f (cut Z.x e a)ᶜ := by
  obtain ⟨r,ctl,main⟩ := (primal_iff _).mp H.primal
  have lo : low (f e) ∈ cut Z.x e a ∧ high (f e) ∉ cut Z.x e a := by
    have := ctl.gap e
    have bad := (cross_axis _ _).mp hit
    simp [cut] at bad ⊢
    unfold height at pos
    omega
  apply not_or.mp
  intro b
  obtain ⟨p,hp⟩ := absorb b hit
  have bound := maximal H (lower f Z.x e a p) ((primal_iff _).mpr
    ⟨r,lower_control ctl pos lo.1 lo.2 p,fun j ↦ (lower_lhs hp j).trans (main j)⟩)
  simp only [obj_int,Bool.false_eq_true,ite_false,lower_objective hit] at bound
  omega

end GroupOptimization.DeltaModularIP.Shared.Flow.Cone.Tariff

end

/-! # Listing only attained thresholds and bounding all coordinate losses -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Cone.Tariff

open Finset Matrix
open scoped Classical

open FiniteLP

variable {V I : Type} [LinearOrder V] [Fintype V] [Fintype I]
  {f : I → Dart V} {c : I → ℤ} {trial : Bool} {Z : Witness (Row I) (Col V I)}

variable {x : Col V I → ℤ} {e : I} {a : ℤ} {z : I → ℤ}

def report (f : I → Dart V) (Z : Witness (Row I) (Col V I)) : Report V I where
  scale := Z.p
  price := price Z.x
  loss := height Z.x
  shore := fun i v ↦ cut Z.x i (level Z.x i v)
  active := fun i v ↦ 0 < height Z.x i ∧ crosses (cut Z.x i (level Z.x i v)) (f i)

omit [Fintype I] in
theorem representative (ctl : Control f x) (ha : a ∈ band f x e) :
    ∃ v, cut x e (level x e v) = cut x e a := by
  obtain ⟨v,hv,least⟩ := (cut x e a).exists_min_image (level x e) ⟨_,(cut_ends ctl ha).1⟩
  refine ⟨v,Finset.ext fun w ↦ ?_⟩
  exact ⟨fun h ↦ mem_filter.mpr ⟨mem_univ w,
    (mem_filter.mp hv).2.trans (mem_filter.mp h).2⟩,
    fun h ↦ mem_filter.mpr ⟨mem_univ w,least w h⟩⟩

theorem pointwise (H : (model f c false).Cert Z) (j : I) :
    price Z.x ⬝ᵥ Values f j ≤ (Z.p:ℤ) * c j + height Z.x j := by
  obtain ⟨r,ctl,main⟩ := (primal_iff _).mp H.primal
  have e := main j
  rw [lhs,r.2 rfl,zero_add,dotProduct_comm,← add_sum_erase _ _ (mem_univ j)] at e
  have nn : 0 ≤ ∑ i ∈ univ.erase j, charge Z.x i j := by
    refine sum_nonneg fun i hi ↦ ?_
    exact (abs_nonneg _).trans (ctl.other i j (mem_erase.mp hi).1)
  unfold height
  linarith

theorem charge_cover (H : (model f c false).Cert Z) (b : bits z) (flow : flux f z = 0)
    (no : ¬∃ i v, (report f Z).active i v ∧ load f z ((report f Z).shore i v) ≤ 2) (i : I) :
    2 * height Z.x i ≤ charge Z.x i ⬝ᵥ z := by
  have ctl := ((primal_iff _).mp H.primal).2.1
  have valid := binaryValid f z b flow
  have eq : 2 * height Z.x i = ∑ _ ∈ band f Z.x i, (2:ℤ) := by
    rw [sum_const,nsmul_eq_mul,band_size ctl,mul_comm]
  rw [eq]
  refine le_trans (sum_le_sum fun a ha ↦ ?_) (bill_lower ctl valid.nonneg i)
  have big : ¬ load f z (cut Z.x i a) ≤ 2 := by
    obtain ⟨v,h⟩ := representative ctl ha
    have pos : 0 < height Z.x i := by
      rw [← band_size ctl]
      exact_mod_cast Finset.card_pos.mpr ⟨a,ha⟩
    intro small
    refine no ⟨i,v,⟨pos,?_⟩,?_⟩
    · rw [h]
      exact cut_cross ctl ha
    simpa [report,h] using small
  have := load_even flow (cut Z.x i a)
  have := b i
  omega

theorem report_cover (H : (model f c false).Cert Z) (z : I → ℤ) (b : bits z) (flow : flux f z = 0) :
    2 * ∑ i, height Z.x i ≤ (Z.p:ℤ) * (c ⬝ᵥ z) ∨
      ∃ i v, (report f Z).active i v ∧ load f z ((report f Z).shore i v) ≤ 2 := by
  obtain ⟨r,_,main⟩ := (primal_iff _).mp H.primal
  refine or_iff_not_imp_right.mpr fun no ↦ ?_
  rw [Finset.mul_sum]
  refine le_trans (sum_le_sum fun i _ ↦ charge_cover H b flow no i) ?_
  have eq := total_lhs f Z.x z
  rw [r.2 rfl,flow,dotProduct_zero,zero_mul,zero_add,zero_add,dotProduct_comm] at eq
  rw [← eq]
  change lhs f Z.x ⬝ᵥ z ≤ (Z.p:ℤ) * (c ⬝ᵥ z)
  rw [← smul_eq_mul,← smul_dotProduct]
  exact sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (main i)
    ((binaryValid f z b flow).nonneg i)

theorem report_valid (H : (model f c false).Cert Z) : (report f Z).Valid f c := by
  have ctl := ((primal_iff _).mp H.primal).2.1
  constructor
  · change 0 < (Z.p:ℤ)
    exact_mod_cast H.pos
  · intro i
    change 0 ≤ -charge Z.x i i
    exact neg_nonneg.mpr (ctl.diag i)
  · exact pointwise H
  · intro i v a
    exact both_hard (e := i) (a := level Z.x i v) H a.1 a.2
  · exact report_cover H

end GroupOptimization.DeltaModularIP.Shared.Flow.Cone.Tariff

end

/-! # Decoding the price vector, edge losses and the individual cut masks -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Cone.Tariff

open Finset Matrix
open scoped Classical

open Stable GroupSFM GroupSFM.Machine GroupConstrainedIP TrimodularIP.Margin

variable {Ω : Type} {E : Env Ω} {n m : Ω → ℕ} {src : Ω → Value}
  {f : ∀ i, Fin (m i) → Dart (Fin (n i))} {c : ∀ i, Fin (m i) → ℤ}

variable {x : ∀ i, Col (Fin (n i)) (Fin (m i)) → ℤ} {e : ∀ i, Fin (m i)}

theorem priceCode (hn : SP E (fun i ↦ .idx (n i)))
    (z : SP E (fun i ↦ (cN (n i) (m i)).weights (x i))) :
    SP E (fun i ↦ .integerVector (price (x i))) := by
  refine hn.vector fun D h v ↦ ?_
  exact readKey (E := D) (fun i ↦ cN (n i.1) (m i.1)) (fun i ↦ .inr (.inl i.2))
    (z.pull h) ((Run.one D).add v)

theorem heightCode (hn : SP E (fun i ↦ .idx (n i))) (hm : SP E (fun i ↦ .idx (m i)))
    (z : SP E (fun i ↦ (cN (n i) (m i)).weights (x i))) :
    SP E (fun i ↦ .integerVector (height (x i))) := by
  refine hm.vector fun D h j ↦ ?_
  have key := (Run.one D).add ((hn.pull h).add
    (((hm.mul hn).pull h).add ((hm.pull h).packIndex j j)))
  have val := readKey (E := D) (fun i ↦ cN (n i.1) (m i.1))
    (fun i ↦ .inr (.inr (.inr (i.2,i.2)))) (z.pull h) key
  exact val.negQ.congr fun _ ↦ by simp [height,charge]

theorem levelCode (hn : SP E (fun i ↦ .idx (n i)))
    (z : SP E (fun i ↦ (cN (n i) (m i)).weights (x i)))
    (j : SP E (fun i ↦ .idx (e i).val)) :
    SP E (fun i ↦ .integerVector (level (x i) (e i))) := by
  refine hn.vector fun D h v ↦ ?_
  exact readKey (E := D) (fun i ↦ cN (n i.1) (m i.1))
    (fun i ↦ .inr (.inr (.inl (e i.1,i.2)))) (z.pull h)
    ((Run.one D).add ((hn.pull h).add ((hn.pull h).packIndex (j.pull h) v)))

theorem cutCode {v : ∀ i, Fin (n i)} (table : SP E (fun i ↦ .integerVector (level (x i) (e i))))
    (key : SP E (fun i ↦ .idx (v i).val)) :
    SP E (fun i ↦ .mask (cut (x i) (e i) (level (x i) (e i) (v i)))) := by
  refine table.len.mask fun _ h w ↦ ?_
  exact (((table.entry key).pull h).leQ ((table.pull h).entry w)).iff fun _ ↦ by simp [cut]

end GroupOptimization.DeltaModularIP.Shared.Flow.Cone.Tariff

end

/-! # Detecting crossings from the support of a column -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Cone.Tariff

open Finset Matrix
open scoped Classical

open Stable GroupSFM GroupSFM.Machine GroupConstrainedIP TrimodularIP.Margin

variable {Ω : Type} {E : Env Ω} {n m : Ω → ℕ} {src : Ω → Value}
  {f : ∀ i, Fin (m i) → Dart (Fin (n i))} {c : ∀ i, Fin (m i) → ℤ}

theorem crosses_iff {V : Type} [LinearOrder V] (S : Finset V) (d : Dart V) :
    crosses S d ↔ (∃ v, d.val v ≠ 0 ∧ v ∈ S) ∧ (∃ v, d.val v ≠ 0 ∧ v ∉ S) := by
  have p := (endpoints d).2
  rw [cross_axis]
  simp only [p,or_and_right,exists_or,exists_eq_left]
  tauto

theorem hitCode {d : ∀ i, Dart (Fin (n i))} {S : ∀ i, Finset (Fin (n i))}
    (a : SP E (fun i ↦ .integerVector (d i).val)) (s : SP E (fun i ↦ .mask (S i))) :
    SP E (fun i ↦ .bit (decide (crosses (S i) (d i)))) := by
  have w := a.len.any (R := fun i v ↦ (d i).val v ≠ 0 ∧ v ∈ S i)
    fun D h j ↦ ((((a.pull h).entry j).eqQ (Run.zeroQ D)).neg.conj ((s.pull h).mem j)).iff
      fun _ ↦ by simp
  have u := a.len.any (R := fun i v ↦ (d i).val v ≠ 0 ∧ v ∉ S i)
    fun D h j ↦ ((((a.pull h).entry j).eqQ (Run.zeroQ D)).neg.conj ((s.pull h).mem j).neg).iff
      fun _ ↦ by simp
  exact (w.conj u).iff fun _ ↦ (crosses_iff _ _).symm

end GroupOptimization.DeltaModularIP.Shared.Flow.Cone.Tariff

end

/-! # Computing the signed price certificate without expanding integer heights -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Cone.Tariff

open Finset Matrix
open scoped Classical

open Stable GroupSFM GroupSFM.Machine GroupConstrainedIP TrimodularIP.Margin

variable {Ω : Type} {E : Env Ω} {n m : Ω → ℕ} {src : Ω → Value}
  {f : ∀ i, Fin (m i) → Dart (Fin (n i))} {c : ∀ i, Fin (m i) → ℤ}

theorem reportCode {Z : ∀ i, FiniteLP.Witness (Row (Fin (m i))) (Col (Fin (n i)) (Fin (m i)))}
    (a : SP E (fun i ↦ graphCode (f i)))
    (z : SP E (fun i ↦ .pair (.rat (Z i).p) ((cN (n i) (m i)).weights (Z i).x))) :
    SP E (fun i ↦ (report (f i) (Z i)).encode) := by
  have hn : SP E (fun i ↦ .idx (n i)) := a.fst
  have hm : SP E (fun i ↦ .idx (m i)) := a.snd.len
  have height := heightCode hn hm z.snd
  have κ : SP E (fun i ↦ .rat ((report (f i) (Z i)).scale)) :=
    z.fst.congr fun _ ↦ by simp [report]
  suffices SP E (fun i ↦ .vec (m i) fun e ↦ .vec (n i) fun v ↦
      .pair (.bit (decide ((report (f i) (Z i)).active e v)))
        (.mask ((report (f i) (Z i)).shore e v))) from
    (κ.both (priceCode hn z.snd)).both (height.both this)
  refine hm.vec fun D h j ↦ ?_
  have column : SP D (fun i ↦ .integerVector (f i.1 i.2).val) := (a.snd.pull h).get j
  have pos := ((Run.zeroQ D).ltQ ((height.pull h).entry j))
  have levels := levelCode (hn.pull h) (z.snd.pull h) j
  refine (hn.pull h).vec fun _ l v ↦ ?_
  have set := cutCode (levels.pull l) v
  have gate := (pos.pull l).conj (hitCode (column.pull l) set)
  refine Run.both (P := fun _ _ ↦ True) ?_ set
  exact gate.iff fun _ ↦ by simp [report]

end GroupOptimization.DeltaModularIP.Shared.Flow.Cone.Tariff

end

/-! # A polynomial list of unbalanced cuts for nonnegative binary prices -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Cone

open Finset Matrix
open scoped Classical

open Tariff GroupSFM GroupSFM.Machine GroupConstrainedIP TrimodularIP.Margin

theorem certificates :
    ∀ {Ω : Type} {src : Ω → Value} {n m : Ω → ℕ}
      {f : ∀ i, Fin (m i) → Dart (Fin (n i))} {c : ∀ i, Fin (m i) → ℤ},
      BitData src (fun _ ↦ .pair (.idx 1) (.rat 1)) →
      BitData src (fun i ↦ graphCode (f i)) → BitData src (fun i ↦ .integerVector (c i)) →
      (∀ i z, bits z → flux (f i) z = 0 → 0 ≤ c i ⬝ᵥ z) →
      ∃ t : ∀ i, Report (Fin (n i)) (Fin (m i)),
        BitData src (fun i ↦ (t i).encode) ∧ ∀ i, (t i).Valid (f i) (c i) := by
  intro Ω src n m f c hs hg hc loc
  have seed : Binary src (fun _ ↦ Seed.seed true) := bitData_iff.mp hs
  have graph := bitData_iff.mp hg
  obtain ⟨Z,h,z⟩ := Tariff.solve false seed graph (bitData_iff.mp hc)
    (fun i ↦ final_ok _ _ (loc i))
  refine ⟨fun i ↦ report (f i) (Z i),bitData_iff.mpr ?_,fun i ↦ report_valid (h i)⟩
  exact Binary.map seed (graph.pair z.fst) fun _ a ↦ reportCode (Z := Z) a.fst a.snd

end GroupOptimization.DeltaModularIP.Shared.Flow.Cone

end

/-! # Single-edge variations of the inverse adjacency matrix -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Equality

open Matrix Finset GainGraphs
open scoped Classical

variable {V I : Type} {δ : I ⊕ V → Var V I}

theorem basis_exists (V I : Type) : ∃ δ : I ⊕ V → Var V I, Basis δ := by
  obtain ⟨d,h⟩ := exists_liftsPDeriv V I
  exact ⟨d,fun e j ↦ by simp [variableAt,h e,MvPolynomial.pderiv_X,Pi.single_apply,eq_comm]⟩

theorem derive_const (d : Var V I) (z : ℂ) : d (fieldConst V I z) = 0 := by
  change d (algebraMap ℂ (Fn V I) z) = 0
  simp

variable [Fintype V] [Fintype I]

theorem derive_generic (d : Var V I) (f : I → Dart V) (c : I ⊕ V → ℂ) :
    (generic f c).map d = adjacency f (fun e ↦ d (variableAt e) * fieldConst V I (c e)) := by
  rw [generic_eq]
  ext x y
  simp only [Matrix.map_apply,adjacency,Matrix.sum_apply,alt,of_apply,map_sum,map_sub,map_mul]
  apply sum_congr rfl
  intro e _
  have eq : d (variableAt e * fieldConst V I (c e)) =
      d (variableAt e) * fieldConst V I (c e) := by
    simp [Derivation.leibniz,derive_const,mul_comm]
  unfold variableAt fieldConst at eq
  split_ifs <;> simp [eq,variableAt,fieldConst]

theorem partial_generic (basis : Basis δ) (f : I → Dart V)
    (c : I ⊕ V → ℂ) (e : I ⊕ V) :
    (generic f c).map (δ e) = alt (leftEnd f e) (rightEnd f e) (fieldConst V I (c e)) := by
  rw [derive_generic,adjacency,sum_eq_single e]
  · simp [basis e]
  · intro j _ ne
    ext
    simp [basis e,Ne.symm ne,alt]
  simp

variable {K U : Type} [Field K] [Fintype U]

theorem skew_inverse [DecidableEq U] (A : Matrix U U K) (sk : Aᵀ = -A) (unit : IsUnit A.det) :
    (A⁻¹)ᵀ = -A⁻¹ := by
  rw [Matrix.transpose_nonsing_inv,sk]
  exact Matrix.inv_eq_left_inv (by simp [A.nonsing_inv_mul unit])

theorem wrap_alt (A : Matrix U U K) (sk : Aᵀ = -A) (x y : U) (c : K) :
    -(A * alt x y c * A) = c • wedge (A.col x) (A.col y) := by
  ext i j
  have e (a b) : A a b = -A b a := congrArg (fun N ↦ N b a) sk
  have aux (v) : (A * alt x y c) i v =
      A i x * (if y = v then c else 0) - A i y * (if x = v then c else 0) := by
    simp [Matrix.mul_apply,alt,ite_and,mul_sub,mul_ite,sum_sub_distrib]
  rw [Matrix.neg_apply,Matrix.mul_apply]
  simp only [aux,sub_mul,Finset.sum_sub_distrib]
  simp [mul_ite,ite_mul,wedge,vecMulVec_apply,e x j,e y j]
  ring

theorem partial_inv (basis : Basis δ) (f : I → Dart V)
    (c : I ⊕ V → ℂ) (one : ∀ v, c (.inr v) = 1) (e : I ⊕ V) :
    (inv f c).map (δ e) = fieldConst V I (c e) •
      wedge ((inv f c).col (leftEnd f e)) ((inv f c).col (rightEnd f e)) := by
  rw [inv,derive_inv _ _ (generic_unit f c one),partial_generic basis]
  exact wrap_alt _ (skew_inverse _ (generic_skew f c) (generic_unit f c one)) _ _ _

end GroupOptimization.DeltaModularIP.Shared.Flow.Equality

end

/-! # The normalization is fixed by every edge derivative -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Equality

open Matrix Finset Module GainGraphs
open scoped Classical

variable {K U : Type} [Field K] [Fintype U]

theorem rank_wedge (x y : U → K) : (wedge x y).rank ≤ 2 := by
  have le : space (wedge x y) ≤ plane K x y := by
    rintro _ ⟨u,rfl⟩
    exact wedge_in x y u
  exact (Submodule.finrank_mono le).trans (dim_plane x y)

private theorem fixed [Algebra ℂ K] (A B : Matrix U U K) (s : K)
    (d : Derivation ℂ K K) (n : ℕ) (low : (s • A - B).rank ≤ n)
    (a : (A.map d).rank ≤ 2) (b : (B.map d).rank ≤ 2)
    (big : 2*n + 4 < A.rank) : d s = 0 := by
  by_contra ne
  have eq : d s • A = (s • A - B).map d - (s • A.map d - B.map d) := by
    rw [derive_sub,derive_scale]
    abel
  have bound := derive_rank d (s • A - B)
  have r := rank_diff ((s • A - B).map d) (s • A.map d - B.map d)
  rw [← eq] at r
  have q := (rank_diff (s • A.map d) (B.map d)).trans
    (Nat.add_le_add ((rank_scale _ _).trans a) b)
  have u := rank_scale (d s • A) (d s)⁻¹
  rw [inv_smul_smul₀ ne] at u
  omega

theorem scaleFixed :
    ∀ {V I G : Type} [Fintype V] [Fintype I] [AddCommGroup G] {w n : ℕ}
      (f : I → Dart V) (γ : I → G) (τ : Terminals V w) (j : AddChar G ℂ)
      (s : Fn V I) (δ : I ⊕ V → Var V I),
      Basis δ → s ≠ 0 → (defect f γ τ j s).rank ≤ n →
      2*n+4 < (principal (response f γ τ 1) false).rank → ∀ e, δ e s = 0 := by
  intro V I G _ _ _ w n f γ τ j s δ basis _ low big e
  have lim (i : AddChar G ℂ) :
      ((principal (response f γ τ i) false).map (δ e)).rank ≤ 2 := by
    let H := hole τ ∘ Prod.mk false
    apply (rank_submatrix_le ((inv f (twist γ i)).map (δ e)) H H).trans
    rw [partial_inv basis _ _ (baseline γ i)]
    exact (rank_scale _ _).trans (rank_wedge _ _)
  refine fixed _ _ s (δ e) n ?_ (lim 1) (lim j) big
  have eq : s • principal (response f γ τ 1) false - principal (response f γ τ j) false =
      principal (defect f γ τ j s) false := by
    ext
    simp [principal,defect,residual_apply,scale]
  rw [eq]
  exact (rank_submatrix_le _ _ _).trans low

end GroupOptimization.DeltaModularIP.Shared.Flow.Equality

end

/-! # Variations supported on an incident star -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Equality

open Matrix Finset
open scoped Classical

variable {K U J : Type} [Field K] [Algebra ℂ K]

def Pivot (d : Derivation ℂ K K) (P : Matrix U J K) (A : Matrix J J K) (x : J)
    (v : U → K) :=
  ∀ i, ∃ a : K, (P.map d).col i = a • P.col x - (A i x) • v

structure Swing (d : Derivation ℂ K K) (P Q : Matrix U J K) (A B : Matrix J J K)
    (Z : Matrix U U K) (s : K) (x : J) (v u : U → K) : Prop where
  left : Pivot d P A x v
  right : Pivot d Q B x u
  turn : Z.map d = s • wedge (P.col x) v - wedge (Q.col x) u

end GroupOptimization.DeltaModularIP.Shared.Flow.Equality

end

/-! # Turning a single edge and combining incident turns -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Equality

open Matrix Finset GainGraphs
open scoped Classical

variable {K U J : Type} [Field K] [Algebra ℂ K] {d e : Derivation ℂ K K}
  {P Q : Matrix U J K} {A B : Matrix J J K} {Z : Matrix U U K}
  {s : K} {x : J} {u v a b : U → K}

theorem Pivot.combine (h : Pivot d P A x v) (k : Pivot e P A x a) (c : K) :
    Pivot (d + c • e) P A x (v + c • a) := by
  intro i
  obtain ⟨r,hr⟩ := h i
  obtain ⟨t,ht⟩ := k i
  refine ⟨r + c*t,?_⟩
  have eq : (P.map (d + c • e)).col i = (P.map d).col i + c • (P.map e).col i := by
    ext; simp
  rw [eq,hr,ht]
  ext
  simp
  ring

theorem Swing.combine (h : Swing d P Q A B Z s x v u) (k : Swing e P Q A B Z s x a b)
    (c : K) : Swing (d + c • e) P Q A B Z s x (v + c • a) (u + c • b) := by
  refine ⟨h.left.combine k.left c,h.right.combine k.right c,?_⟩
  have eq : Z.map (d + c • e) = Z.map d + c • Z.map e := by ext; simp
  rw [eq,h.turn,k.turn]
  ext
  simp [wedge,vecMulVec_apply]
  ring

theorem Swing.rule [Fintype U] (h : Swing d P Q A B Z s x v u) (sk : Zᵀ = -Z) :
    Rule (space Z) s (P.col x) v (Q.col x) u := by
  intro z hz
  rw [← h.turn]
  exact derive_project d Z sk z hz

variable {V : Type} {w : ℕ} (τ : Terminals V w)

theorem scale_fixed (ds : d s = 0) (b : Bool) : d (scale s b) = 0 := by
  cases b <;> simp [scale,ds]

private theorem pivot_of (M : Matrix (State V) (State V) K)
    (ds : d s = 0) (x y : State V) (c : K)
    (der : M.map d = c • wedge (M.col x) (M.col y)) :
    Pivot d (expose τ M s) M x (c • (expose τ M s).col y) := by
  intro i
  refine ⟨c * M i y,?_⟩
  ext z
  have entry := congrArg (fun N ↦ N (hole τ z) i) der
  simp [wedge,vecMulVec_apply] at entry
  simp [expose,Derivation.leibniz,scale_fixed ds,entry]
  ring

private theorem turn_of (M N : Matrix (State V) (State V) K) (ds : d s = 0)
    (x y : State V) (c : K)
    (m : M.map d = wedge (M.col x) (M.col y))
    (n : N.map d = c • wedge (N.col x) (N.col y)) :
    Swing d (expose τ M 1) (expose τ N s) M N
      (residual (M.submatrix (hole τ) (hole τ)) (N.submatrix (hole τ) (hole τ)) s) s x
      ((expose τ M 1).col y) (c • (expose τ N s).col y) := by
  refine ⟨?_,pivot_of τ N ds x y c n,?_⟩
  · simpa using pivot_of τ M (show d 1 = 0 by simp) x y 1 (by simpa using m)
  ext i j
  have dm := congrArg (fun T ↦ T (hole τ i) (hole τ j)) m
  have dn := congrArg (fun T ↦ T (hole τ i) (hole τ j)) n
  simp [wedge,vecMulVec_apply] at dm dn
  simp [residual_apply,wedge,vecMulVec_apply,expose,Derivation.leibniz,ds,scale_fixed ds,dm,dn]
  simp only [show ∀ b, scale (1:K) b = 1 by simp [scale]]
  ring

theorem edgeSwing :
    ∀ {V I G : Type} [Fintype V] [Fintype I] [AddCommGroup G] {w : ℕ}
      (f : I → Dart V) (γ : I → G) (τ : Terminals V w) (j : AddChar G ℂ)
      (s : Fn V I) (δ : I ⊕ V → Var V I), Basis δ → (∀ e, δ e s = 0) →
      ∀ e, let P := plain f τ
           let Q := colored f γ τ j s
           Swing (δ e) P Q (inv f (fun _ ↦ 1)) (inv f (twist γ j)) (defect f γ τ j s) s
             (leftEnd f e) (P.col (rightEnd f e)) (char V I j (charge γ e) • Q.col (rightEnd f e)) ∧
           Swing (-(δ e)) P Q (inv f (fun _ ↦ 1)) (inv f (twist γ j)) (defect f γ τ j s) s
             (rightEnd f e) (P.col (leftEnd f e)) (char V I j (charge γ e) • Q.col (leftEnd f e)) := by
  intro V I G _ _ _ w f γ τ j s δ basis fixed e
  have h := partial_inv basis f (twist γ 1) (baseline γ 1) e
  have k := partial_inv basis f (twist γ j) (baseline γ j) e
  have iden : twist γ (1 : AddChar G ℂ) (V := V) = fun _ ↦ 1 := by ext; simp [twist]
  rw [iden,show fieldConst V I 1 = 1 by simp [fieldConst],one_smul] at h
  simp only [defect,response,iden]
  constructor
  · exact turn_of τ _ _ (fixed e) _ _ _ h k
  apply turn_of τ _ _ (by simp [fixed e])
  · ext i j
    have t := congrArg (fun T ↦ T i j) h
    simp [wedge,vecMulVec_apply] at t ⊢
    rw [t,neg_sub]
  ext i l
  have t := congrArg (fun T ↦ T i l) k
  simp [wedge,vecMulVec_apply] at t ⊢
  rw [t]
  change -(char V I j (charge γ e) * _) = _
  ring

end GroupOptimization.DeltaModularIP.Shared.Flow.Equality

end

/-! # Mixing on a reference pair -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Equality

open Matrix Finset Module
open scoped Classical

variable {K V U I : Type} [Field K] [Fintype U]

structure Representation (P Q : Matrix U (State V) K) (Z : Matrix U U K)
    (x : State V) (a b : K) (c : U → K) : Prop where
  free : Independent (space Z) (P.col x) (P.col (mate x))
  eqn : Q.col x = a • P.col x + b • P.col (mate x) + Z *ᵥ c

def Mixed (P Q : Matrix U (State V) K) (Z : Matrix U U K) (x : State V) :=
  ∃ a b c, Representation P Q Z x a b c ∧ b ≠ 0

def touches (f : I → Dart V) (v : V) (i : I) :=
  (f i).tail.1 = v ∨ (f i).head.1 = v

def active [Fintype V] (f : I → Dart V) (δ : I ⊕ V → Var V I) (b : Fn V I) :=
  univ.filter fun v ↦ ∃ i, touches f v i ∧ δ (.inl i) b ≠ 0

end GroupOptimization.DeltaModularIP.Shared.Flow.Equality

end

/-! # Infinitesimal obstruction to an independent incident pair -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Equality

open Matrix Finset
open scoped Classical

variable {K U V : Type} [Field K] {W : Submodule K (U → K)} {u v t r : U → K}

theorem Independent.extend (h : Independent W u v) (k : Independent (W ⊔ plane K u v) t r) :
    Independent (W ⊔ plane K t r) u v := by
  intro a b m
  obtain ⟨x,hx,y,hy,e⟩ := Submodule.mem_sup.mp m
  obtain ⟨c,d,rfl⟩ := plane_mem.mp hy
  have mem : c • t + d • r ∈ W ⊔ plane K u v := by
    rw [show c • t + d • r = a • u + b • v - x by rw [← e]; abel]
    exact Submodule.sub_mem _ (Submodule.mem_sup_right (plane_mem.mpr ⟨_,_,rfl⟩))
      (Submodule.mem_sup_left hx)
  obtain ⟨rfl,rfl⟩ := k _ _ mem
  apply h
  rw [← e]
  simpa

theorem dependent_mem (no : ¬ Independent W u v) (out : u ∉ W) :
    v ∈ W ⊔ Submodule.span K {u} := by
  unfold Independent at no
  push Not at no
  obtain ⟨a,b,m,ne⟩ := no
  have nz : b ≠ 0 := by
    intro e
    rw [e,zero_smul,add_zero] at m
    exact out (smul_out (fun eq ↦ ne eq e) m)
  rw [add_comm] at m
  exact solve_mem (Submodule.mem_sup_left m) nz
    (Submodule.mem_sup_right (Submodule.subset_span (by simp)))

variable [Fintype U] [Algebra ℂ K] {P Q : Matrix U (State V) K} {Z : Matrix U U K}
  {A B : Matrix (State V) (State V) K} {x y : State V}
  {s a b : K} {c : U → K} {d e : Derivation ℂ K K}

theorem Representation.derive (h : Representation P Q Z x a b c) (d : Derivation ℂ K K) :
    (Q.map d).col x = d a • P.col x + d b • P.col (mate x) +
      (a • (P.map d).col x + b • (P.map d).col (mate x)) +
      Z.map d *ᵥ c + Z *ᵥ (d ∘ c) := by
  have eq := congrArg (d ∘ ·) h.eqn
  ext i
  have z := congrFun (derive_vec d Z c) i
  have q := congrFun eq i
  simp only [Function.comp_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Matrix.col_apply,
    map_add,Derivation.leibniz,Matrix.map_apply] at q z ⊢
  rw [q,z]
  ring

omit [Fintype U] in
theorem Pivot.in_plane (h : Pivot d P A x v) (i) :
    (P.map d).col i ∈ plane K (P.col x) v := by
  obtain ⟨a,e⟩ := h i
  rw [e]
  exact Submodule.sub_mem _ (Submodule.smul_mem _ _ plane_left)
    (Submodule.smul_mem _ _ plane_right)

private theorem change_zero (rep : Representation P Q Z x a b c)
    (h : Swing d P Q A B Z s y v u) (sk : Zᵀ = -Z) (ns : s ≠ 0)
    (free : Independent (space Z ⊔ plane K (P.col x) (P.col (mate x))) (P.col y) v) :
    d b = 0 := by
  let R := space Z ⊔ plane K (P.col y) v
  have same : R = space Z ⊔ plane K (Q.col y) u :=
    wedgePlane _ _ _ _ _ _ ns (h.rule sk) (free.mono le_sup_left)
  have pv (i) : (P.map d).col i ∈ R := Submodule.mem_sup_right (h.left.in_plane i)
  have qu : (Q.map d).col x ∈ R := same.symm ▸ Submodule.mem_sup_right (h.right.in_plane x)
  have z : Z.map d *ᵥ c ∈ R := by
    rw [h.turn,sub_mulVec,smul_mulVec]
    apply R.sub_mem
    · exact R.smul_mem _ (Submodule.mem_sup_right (wedge_in _ _ _))
    rw [same]
    exact Submodule.mem_sup_right (wedge_in _ _ _)
  rw [rep.derive d] at qu
  have z0 : Z *ᵥ (d ∘ c) ∈ R := Submodule.mem_sup_left (show _ ∈ space Z from ⟨_,rfl⟩)
  have p := R.add_mem (R.smul_mem a (pv x)) (R.smul_mem b (pv (mate x)))
  exact (rep.free.extend free _ _ ((R.add_mem_iff_left p).mp
    ((R.add_mem_iff_left z).mp ((R.add_mem_iff_left z0).mp qu)))).2

theorem change_block (rep : Representation P Q Z x a b c) (sk : Zᵀ = -Z) (ns : s ≠ 0)
    (h : Swing d P Q A B Z s y v u) (k : Swing e P Q A B Z s y t r) (live : d b ≠ 0) :
    ¬Independent (space Z ⊔ plane K (P.col x) (P.col (mate x))) (P.col y) t := by
  intro free
  have zero := change_zero rep k sk ns free
  have no := mt (change_zero rep h sk ns) live
  have diff : (d + (1:K) • e) b ≠ 0 := by simp [zero,live]
  have no' := mt (change_zero rep (h.combine k 1) sk ns) diff
  have a := dependent_mem no free.left
  have b := dependent_mem no' free.left
  have sub := Submodule.sub_mem _ b a
  rw [one_smul,add_sub_cancel_left] at sub
  exact free.swap.out sub

end GroupOptimization.DeltaModularIP.Shared.Flow.Equality

end

/-! # Effects of varying the variables incident to an isolated set -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Equality

open Matrix Finset Module
open scoped Classical

variable {V I : Type}

def trim (f : I → Dart V) (X : Finset V) (c : I ⊕ V → ℂ) : I ⊕ V → ℂ
  | .inl i => if (f i).tail.1 ∈ X ∨ (f i).head.1 ∈ X then 0 else c (.inl i)
  | .inr v => c (.inr v)

def Arrives [Fintype V] (f : I → Dart V) (S : Finset (State V)) (X : Finset V) :=
  Access (inside f (univ \ X)) S ∅

def Isolated (f : I → Dart V) (S : Finset (State V)) (X Y : Finset V) :=
  ∀ y, Access (directed f) S (both X) y →
    Access (directed f) S (both X) (mate y) → y.1 ∉ Y

def Varies (f : I → Dart V) (Y : Finset V) (d : Var V I) :=
  (∀ v, d (variableAt (.inr v)) = 0) ∧
  ∀ i, d (variableAt (.inl i)) ≠ 0 → (f i).tail.1 ∈ Y ∨ (f i).head.1 ∈ Y

end GroupOptimization.DeltaModularIP.Shared.Flow.Equality

end

/-! # Bounding jointly independent mixed pairs -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Equality

open Matrix Finset Module
open scoped Classical

variable {K U V : Type} [Field K] [Fintype U]

def hull (W : Submodule K (U → K)) (P : Matrix U (State V) K) (A : Finset (State V)) :=
  W ⊔ Submodule.span K {p | ∃ x ∈ A, p = P.col x ∨ p = P.col (mate x)}

def Joint (W : Submodule K (U → K)) (P : Matrix U (State V) K) (A : Finset (State V)) :=
  ∀ B ⊆ A, ∀ x ∈ A, x ∉ B → Independent (hull W P B) (P.col x) (P.col (mate x))

def stockBound (n p : ℕ) := (p+1)*(2*(20*guardCost (n+2+p) p)+1)

end GroupOptimization.DeltaModularIP.Shared.Flow.Equality

end

/-! # Multiplicative data on the surviving walks -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Equality

open Matrix Finset
open scoped Classical

variable {V I G : Type} [AddCommGroup G] {w : ℕ}

def LiveAt (f : I → Dart V) (τ : Terminals V w) (X : Finset V) :=
  Access (directed f) (univ.image τ) (both X)

def Transmit (f : I → Dart V) (γ : I → G) (τ : Terminals V w)
    (X : Finset V) (j : AddChar G ℂ) (s : Fn V I) (m : State V → Fn V I) :=
  (∀ x, LiveAt f τ X x → LiveAt f τ X (mate x) → m x * m (mate x) = s) ∧
  (∀ i, LiveAt f τ X (f i).tail → LiveAt f τ X (mate (f i).head) →
    m (f i).tail * (char V I j (γ i) * m (mate (f i).head)) = s) ∧
  (∀ i, LiveAt f τ X (τ i) → LiveAt f τ X (mate (τ i)) → m (τ i) = scale s i.1)

end GroupOptimization.DeltaModularIP.Shared.Flow.Equality

end
