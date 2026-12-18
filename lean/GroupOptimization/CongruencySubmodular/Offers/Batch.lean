import GroupOptimization.CongruencySubmodular.Offers.Queries

namespace GroupOptimization.CongruencySubmodular.Offers

open GroupSFM GroupSFM.Machine GroupSFM.Machine.Seed GroupOptimization.Positive

variable {n h N B : ℕ} {L : Finset (Finset (Fin n))} {f : Finset (Fin n) → ℚ}

def opts (n h : ℕ) := pairs (List.finRange n) h
def q (n h : ℕ) := (opts n h).length
abbrev ReplyVec (n h : ℕ) := Fin (q n h) → Batch n

def replies (b : ReplyVec n h) := Value.vec (q n h) fun i ↦ receipt (b i)
def transcript (b : ReplyVec n h) := (List.ofFn b).map decodeBatch
def valid (L : Finset (Finset (Fin n))) (f : Finset (Fin n) → ℚ) (b : ReplyVec n h) :=
  ∀ i, good L f ((opts n h).get i) (b i)
def volume (n h : ℕ) := q n h * rowSize n + q n h + 1
def cost (n h : ℕ) := 1+(3+q n h*(8+rowCost n+1)+2)+2

theorem replies_size (b : ReplyVec n h) : (replies b).words ≤ volume n h := by
  have w : ∑ i, (receipt (b i)).words ≤ q n h * rowSize n := by
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ receipt_size (b i))
  simp only [replies,Value.words,volume]
  omega

theorem replies_list (b : ReplyVec n h) : replies b = .list receipt (List.ofFn b) := by
  apply Value.vec_eq List.length_ofFn.symm
  intro i j he
  simp only [List.get_eq_getElem,List.getElem_ofFn]
  exact congrArg (fun k ↦ receipt (b k)) (Fin.ext he)

theorem workAt {h₀ : ℕ} (allow : h ≤ h₀) (x : Value) (hw : (x.pair (.list askRow (opts n h))).words ≤ N)
    (hb : (x.pair (.list askRow (opts n h))).width ≤ B)
    (hn : rowSize n ≤ N) (ho : volume n h ≤ N) :
    Probe (oracleCall L f h₀) N B (x.pair (.list askRow (opts n h))) collect
      (valid L f) (fun b : ReplyVec n h ↦ x.pair (replies b)) (cost n h) ((n+1)^(2*h+1)) := by
  have hx : x.width ≤ B := (le_max_left _ _).trans hb
  have hw' : x.words + (Value.list askRow (opts n h)).words + 1 ≤ N := hw
  have first := Probe.pure (c := oracleCall L f h₀) (left_short hw hb) hx
  have body (i : Fin (q n h)) :
      Probe (oracleCall L f h₀) N B (.pair (x.pair (.list askRow (opts n h))) (.idx i.val))
        (question.comp answer) (good L f ((opts n h).get i)) receipt (8+rowCost n+1) (1+n*1) := by
    have hm := (opts n h).get_mem i
    have hs := (Value.list_mem (enc := askRow) hm).1
    obtain ⟨hp,hq⟩ := List.mem_product.mp hm
    exact Probe.pre (question_short hw hb i) (answer_run _ ((choices_card hp).trans allow)
      ((choices_card hq).trans allow) (hs.trans (by omega)) hn)
  have tests := Probe.tab (by unfold volume at ho; omega : q n h ≤ N) (count_short hw hb) body
  have both := first.pair tests (by
    intro _ _ b _
    have w : (Value.vec (q n h) fun i ↦ receipt (b i)).words ≤ N := (replies_size b).trans ho
    omega)
  have eq : (n+1)^(2*h+1) = 0 + q n h * (1+n*1) := by
    simp only [q,opts,pairs_length,List.length_finRange,pow_succ,zero_add,mul_one,add_comm 1 n]
  rw [eq]
  intro post out
  exact both post fun v hv ↦ out v.2 hv.2

theorem work (x : Value) (hw : (x.pair (.list askRow (opts n h))).words ≤ N)
    (hb : (x.pair (.list askRow (opts n h))).width ≤ B)
    (hn : rowSize n ≤ N) (ho : volume n h ≤ N) :
    Probe (oracleCall L f h) N B (x.pair (.list askRow (opts n h))) collect
      (valid L f) (fun b : ReplyVec n h ↦ x.pair (replies b)) (cost n h) ((n+1)^(2*h+1)) :=
  workAt le_rfl x hw hb hn ho

theorem coverage (hL : RingFamily L) (hf : SubmodularOn L f) {b : ReplyVec n h}
    (hb : valid L f b) : Sound L f (transcript b) ∧
      ∀ X, Listed h L f X → some (X,f X) ∈ transcript b := by
  have least (i : Fin (q n h)) :
      LeastAnswer (pin L ((opts n h).get i).1 ((opts n h).get i).2) f (decodeBatch (b i)) :=
    recover_correct hL.closed hf (hb i).1 (hb i).2
  constructor
  · intro X z hz
    obtain ⟨a,ha,he⟩ := List.mem_map.mp hz
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
    have u := (least i).answer
    rw [he] at u
    exact ⟨(mem_pin.mp u.1.1).1,u.2⟩
  · rintro X ⟨P,Q,_,hp,hq,hs⟩
    have hm : (P,Q) ∈ opts n h := mem_pairs (fun _ ↦ by simp) hp hq
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp hm
    refine List.mem_map.mpr ⟨_,List.mem_ofFn.mpr ⟨i,rfl⟩,?_⟩
    have u := least i
    rw [hi] at u
    exact u.unique ⟨⟨hs.1.1,fun _ hx ↦ hs.1.2 hx⟩,
      fun Y hy hle ↦ hs.2 ⟨hy,fun _ hx ↦ hle.trans (hs.1.2 hx)⟩⟩

end GroupOptimization.CongruencySubmodular.Offers
