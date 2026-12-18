import GroupOptimization.CongruencySubmodular.Offers.Replies
import GroupOptimization.CongruencySubmodular.Offers.Probe

namespace GroupOptimization.CongruencySubmodular.Offers

open GroupSFM GroupSFM.Machine GroupSFM.Machine.Seed

variable {n h N B : ℕ} {L : Finset (Finset (Fin n))} {f : Finset (Fin n) → ℚ}

def masks (a : Pins (Fin n)) : Value := .pair (.mask a.1) (.mask a.2)

def askRow (a : Pins (Fin n)) : Value :=
  .pair (masks a) (.vec n fun i ↦ masks (testPins a (some i)))

def question := (left.comp right).pair right |>.comp (.prim .get)
def count := right.comp (.prim .len)
def answer : Code := .pair (left.comp .ask) (.tab count (question.comp .ask))
def collect : Code := .pair left (.tab count (question.comp answer))

theorem reply_size (x : Slot n) : (Value.minimumReply x).words ≤ 2*n+5 := by
  rcases x with _|⟨X,z⟩ <;> simp [Value.minimumReply,Value.ofList,Value.words]; omega

def rowSize (n : ℕ) := 2*n+5 + (n*(2*n+5)+n+1) + 1

theorem receipt_size (b : Batch n) : (receipt b).words ≤ rowSize n := by
  have h : ∑ i, (Value.minimumReply (b.2 i)).words ≤ n * (2*n+5) := by
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ reply_size (b.2 i))
  have := reply_size b.1
  simp only [receipt,Value.words,rowSize]
  omega

theorem row_le (n : ℕ) : 2*n+5 ≤ rowSize n := by unfold rowSize; omega

theorem qwidth (a : Pins (Fin n)) : (masks a).width = 0 := by simp [masks,Value.width]

theorem left_short {x y : Value} (hw : (x.pair y).words ≤ N) (hb : (x.pair y).width ≤ B) :
    Short silent N B (x.pair y) left x 1 := by
  simp only [Value.words,Value.width] at hw hb
  apply Short.prim rfl <;> (try simp only [Value.words,Value.width]) <;> omega

theorem right_short {x y : Value} (hw : (x.pair y).words ≤ N) (hb : (x.pair y).width ≤ B) :
    Short silent N B (x.pair y) right y 1 := by
  simp only [Value.words,Value.width] at hw hb
  apply Short.prim rfl <;> (try simp only [Value.words,Value.width]) <;> omega

private theorem extract {x y : Value} (hw : (x.pair y).words ≤ N)
    (hb : (x.pair y).width ≤ B) : y.words ≤ N ∧ y.width ≤ B := by
  simp only [Value.words,Value.width] at hw hb
  omega

private theorem length_step {w : Fin n → Value} (hw : (Value.vec n w).words ≤ N)
    (hb : (Value.vec n w).width ≤ B) :
    Short silent N B (.vec n w) (.prim .len) (.idx n) 1 := by
  have hn : n ≤ N := (Nat.le_trans (Nat.le_add_left n _) (Nat.le_succ _)).trans hw
  exact .prim rfl (by rw [Value.words]; omega) hb (Nat.zero_le _)

theorem count_short {x : Value} {w : Fin n → Value} (hw : (x.pair (.vec n w)).words ≤ N)
    (hb : (x.pair (.vec n w)).width ≤ B) :
    Short silent N B (x.pair (.vec n w)) count (.idx n) (1+1+1) := by
  unfold count
  obtain ⟨a,b⟩ := extract hw hb
  exact (right_short hw hb).comp (length_step a b)

private theorem indexed {x y : Value} (hw : (x.pair y).words ≤ N) (hb : (x.pair y).width ≤ B)
    (k : ℕ) (hk : k ≤ N) :
    Short silent N B (.pair (x.pair y) (.idx k)) ((left.comp right).pair right)
      (.pair y (.idx k)) 6 := by
  let src := x.pair y
  simp only [Value.words,Value.width] at hw hb
  have a : Short silent N B (.pair src (.idx k)) left src 1 := by
    apply Short.prim rfl <;> simp only [src,Value.words,Value.width] <;> omega
  have b : Short silent N B src right y 1 := by
    apply Short.prim rfl <;> (try simp only [src,Value.words,Value.width]) <;> omega
  have d : Short silent N B (.pair src (.idx k)) right (.idx k) 1 := by
    apply Short.prim rfl <;> simp only [src,Value.words,Value.width] <;> omega
  have t := (a.comp b).pair d (by simp only [Value.words]; omega) (by omega) (Nat.zero_le _)
  have tt := t.mono (by decide : 1+1+1+1+2 ≤ 6)
  exact tt

private theorem get_step {w : Fin n → Value} (hw : (Value.vec n w).words ≤ N)
    (hb : (Value.vec n w).width ≤ B) (i : Fin n) :
    Short silent N B (.pair (.vec n w) (.idx i.val)) (.prim .get) (w i) 1 := by
  have hv := Finset.single_le_sum (f := fun j ↦ (w j).words) (fun _ _ ↦ Nat.zero_le _)
    (Finset.mem_univ i)
  have hi := Finset.le_sup (f := fun j ↦ (w j).width) (Finset.mem_univ i)
  refine .prim (by simp [Prim.eval,i.isLt]) ?_ (max_le hb (Nat.zero_le _)) (hi.trans hb)
  simp only [Value.words] at hw ⊢
  omega

theorem question_short {x : Value} {w : Fin n → Value} (hw : (x.pair (.vec n w)).words ≤ N)
    (hb : (x.pair (.vec n w)).width ≤ B) (i : Fin n) :
    Short silent N B (.pair (x.pair (.vec n w)) (.idx i.val)) question (w i) 8 := by
  unfold question
  obtain ⟨a,b⟩ := extract hw hb
  have hn : n ≤ N := by simp only [Value.words] at a; omega
  have t := (indexed hw hb i.val (i.isLt.le.trans hn)).comp (get_step a b i)
  have tt := t.mono (by decide : 6+1+1 ≤ 8)
  exact tt

private theorem injective : Function.Injective (@Value.mask n) := by
  intro A B he
  unfold Value.mask at he
  injection he with _ h
  ext i
  simpa using congrFun h i

def legal (L : Finset (Finset (Fin n))) (f : Finset (Fin n) → ℚ) (a : Pins (Fin n)) (b : Slot n) :=
  OptimalReply (pin L a.1 a.2) f b

theorem ask (a : Pins (Fin n)) (hp : a.1.card ≤ h) (hq : a.2.card ≤ h+1)
    (hn : rowSize n ≤ N) :
    Probe (oracleCall L f h) N B (masks a) .ask (legal L f a) Value.minimumReply 1 1 := by
  intro post out
  constructor
  · have ex : ∃ b, Answer (pin L a.1 a.2) f b := by
      by_cases he : (pin L a.1 a.2).Nonempty
      · obtain ⟨X,hx,hm⟩ := Finset.exists_min_image _ f he
        exact ⟨some (X,f X),⟨hx,fun _ hy ↦ hm _ hy⟩,rfl⟩
      · exact ⟨none,Finset.not_nonempty_iff_eq_empty.mp he⟩
    obtain ⟨b,hb⟩ := ex
    exact ⟨_,_,a.1,a.2,b,rfl,⟨hp,hq,hb⟩,rfl,rfl⟩
  · rintro _ _ ⟨P,Q,b,e,⟨_,_,hb⟩,rfl,rfl⟩
    obtain ⟨e₁,e₂⟩ := Value.pair.inj e
    obtain rfl := injective e₁
    obtain rfl := injective e₂
    apply out b
    · rcases b with _|⟨X,z⟩
      · exact hb
      · exact ⟨⟨hb.1.1,fun _ hy ↦ hb.1.2 hy⟩,hb.2⟩
    constructor
    · have := row_le n
      have := reply_size b
      rw [one_mul]
      apply Nat.pow_le_pow_left
      simp [masks,Value.words]
      omega
    · rfl
    · simp [Cost.answer,Cost.step,qwidth]
    · exact le_max_right .. 

def good (L : Finset (Finset (Fin n))) (f : Finset (Fin n) → ℚ) (a : Pins (Fin n)) (b : Batch n) :=
  legal L f a b.1 ∧ ∀ i, legal L f (testPins a (some i)) (b.2 i)

def rowCost (n : ℕ) := 3+(3+n*10+2)+2

theorem answer_run (a : Pins (Fin n)) (hp : a.1.card ≤ h) (hq : a.2.card ≤ h)
    (hw : (askRow a).words ≤ N) (hn : rowSize n ≤ N) :
    Probe (oracleCall L f h) N B (askRow a) answer (good L f a) receipt (rowCost n) (1+n*1) := by
  have hb : (askRow a).width ≤ B := by simp [askRow,Value.width,qwidth]
  have sz := row_le n
  have first := Probe.pre (left_short hw hb) (ask (B := B) (L := L) (f := f) a hp (hq.trans (by omega)) hn)
  have body (i : Fin n) : Probe (oracleCall L f h) N B (.pair (askRow a) (.idx i.val))
      (question.comp .ask) (legal L f (testPins a (some i))) Value.minimumReply 10 1 := by
    have r := ask (B := B) (L := L) (f := f) (testPins a (some i)) hp
      ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ hq)) hn
    exact Probe.pre (question_short hw hb i) r
  have tests := Probe.tab (by omega : n ≤ N) (count_short hw hb) body
  apply first.pair tests
  intro u _ v _
  have := receipt_size (u,v)
  simp only [receipt,Value.words] at this
  simp only [Value.words]
  omega

end GroupOptimization.CongruencySubmodular.Offers
