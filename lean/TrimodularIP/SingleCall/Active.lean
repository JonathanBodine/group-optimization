import TrimodularIP.SingleCall.Plan
import TrimodularIP.Timing.Empty
import TrimodularIP.Compression.Timed

/-! # Proposition 2.3. The active branch issues exactly one query. -/

noncomputable section
namespace GroupOptimization.TrimodularIP.SingleCall

open Matrix Polyhedra IP GroupConstrainedIP Certificates GroupSFM GroupSFM.Machine Circuits
open Program Short Short.Translation Short.Basis
open scoped Classical

theorem window_size {m n r : ℕ} (hn : 1 ≤ n) (hm : n ≤ m) (hr : r ≤ m * (6*n)) :
    m+r ≤ 7*m*n ∧ n+r ≤ 7*m*n := by
  have h : m ≤ m*n := by simpa using Nat.mul_le_mul_left m hn
  have e : 7*m*n = m*n + m*(6*n) := by ring
  omega

variable {Ω : Type} {E : Env Ω} {I : Ω → TrimodularIP.Instance}
    {U : ∀ i, Mat ℤ (I i).n (I i).n} {x : Ω → Value}

theorem activeCall
    (u : Act E (fun _ ↦ Seed.seed true))
    (hU : Act E (fun i ↦ .integerMatrix (U i)))
    (hA : Act E (fun i ↦ .integerMatrix ((I i).A * U i)))
    (hb : Act E (fun i ↦ .integerVector (I i).b))
    (hw : Act E (fun i ↦ .integerVector (transformed (U i) (I i).c)))
    (hx : Act E x) (hn : ∀ i, 1 ≤ (I i).n)
    (hu : ∀ i, Normalizes (I i).A (U i))
    (hp : ∀ i, Prepared ((I i).A * U i) (I i).b (transformed (U i) (I i).c) (x i))
    (he : ∀ i, status (x i) ≠ 0) :
    Once E (fun i ↦ 7 * (I i).m * (I i).n) (fun i ↦ acceptable (I i)) := by
  choose y z d v eq pr ray using fun i ↦ active (hp i) (he i)
  have hr := actCongr hx eq
  have hd := mapAct u (hr.pair hw) fun _ h ↦
    activeCode (d := d) (v := v) (y := y) (z := z) h.fst h.snd

  obtain ⟨c,t,hc,ht,hcost,hpres⟩ := compressAct timedCompression u hd.snd hn
  let M := fun i ↦ (I i).A * U i
  let n := fun i ↦ (I i).n
  let S := fun i ↦ window (M i) (I i).b (v i).val
  let s := fun i ↦ 6 * n i
  let k := fun i ↦ (S i).k
  let p := fun i ↦ parent (k i) (s i)
  let r := fun i ↦ (slots (k i) (s i)).card
  have bounds := fun i j ↦ window_bounds (hn i) (pr i).feasible (hu i).small j
  have hk : ∀ i j, k i j ≤ s i := fun i j ↦ (bounds i j).2
  obtain ⟨hs,hl,hk'⟩ := windowAct u hA hb hr.snd hk
  have hp' : Act E (fun i ↦ .indices fun j ↦ (p i j).val) := by
    refine mapAct u (hk'.pair hc.len) fun D x ↦ ?_
    exact parentCode x.fst ((Run.const D 6).mul x.snd)
  have hx := encodeAct (S := S) (p := p) u hA hl hk' hp' hc

  let q := fun i ↦ (⟨(I i).m + r i,n i + r i,ordered (S i) (p i),Strip.pad (r i) (c i)⟩ : Query)
  refine ⟨fun i ↦ some (q i), (hc.len.bool true).pair hx, ?_, ?_, ?_⟩
  · intro i
    have valid : (ordered (S i) (p i)).Admissible := UnitBox.reindex_admissible _ _
      ((S i).admissible (p i) (hu i).full (hu i).minors)
    have hm : n i ≤ (I i).m := by
      have e := rank_le_card_height (overQ (M i))
      rw [rank_of_full (hu i).full,Fintype.card_fin] at e
      exact e
    have dim := window_size (hn i) hm (slots_bound (k i) (s i))
    exact ⟨dim.1,dim.2,rank_of_full valid.1,rank_minors valid.1 valid.2⟩
  · have hdim := indexBound hc.len
    have hwidth := ((ht.add ((Small.const 6).mul hdim)).add (.const 3)).add (.const 3)
    exact ((Small.const 0).max hwidth).mono fun i ↦ max_le_max le_rfl
      (packed_width (S := S i) (p := p i) (hu i).small (fun j ↦ (bounds i j).1) (hcost i))
  intro Δ D π access out hv hreply
  choose o he ho using fun j ↦ unpack_reply (S := S (π j)) (p := p (π j))
    (w := c (π j)) (hreply j)
  let a := fun j ↦ (o j).map fun z ↦ shift (v (π j)).val + Strip.restrict z
  have unit := access.act u
  have ha : Act D (fun j ↦ vectorReply (a j)) :=
    mapAct unit ((access.act (hs.pair hp'.len)).pair (actCongr hv he)) fun _ h ↦
      translateCode (x := o) h.fst.snd h.fst.fst h.snd
  have hout := mapAct unit ((access.act hU).pair (ha.pair (access.act hd.fst))) fun _ h ↦
    restoreCode (U := fun j ↦ U (π j)) (a := a) (d := fun j ↦ d (π j)) h.fst h.snd.fst h.snd.snd
  refine ⟨_,hout,fun j ↦ ⟨_,rfl,restore_correct (I := I (π j))
    (hu (π j)).unit (ray (π j)) ?_⟩⟩
  exact (pr (π j)).box_answer (hn (π j)) (hu (π j)).small (hu (π j)).block
    (column_count (k (π j)) (s (π j)) (hk (π j))) (hpres (π j)) (ho j)

end GroupOptimization.TrimodularIP.SingleCall
