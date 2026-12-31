import GeneralDeltaIP.FlowEqualityGeometry.Band
import GeneralDeltaIP.FlowEqualityGeometry.Schedule

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Equality.Geometry

open Finset GainGraphs DirectedPaths
open scoped Classical

variable {V I G : Type} [AddCommGroup G] {f : I → Dart V} {γ : I → G}
    {R X : Finset V} {x y z : State V} {a b : G} {A B : Set V} {E F : Set I}
    {w h p l t n : ℕ}

namespace Window

variable {r c top bot z : ℕ} {wrap : Bool} {M : Stage f γ R l r c wrap}
    (W : Window M top bot z w) {i m : ℕ} {S T : Finset (Fin w)}

def charge (i : ℕ) (S : Finset (Fin w)) := ∑ j ∈ S, atom (W.key i j)

def gap (i m : ℕ) (d : I) := W.allowed d ∧ i < W.date d ∧ W.date d ≤ i+m

theorem still (lo : top ≤ i) (hi : i < bot) (S : Finset (Fin w)) :
    Packet f γ (W.charge i S - W.charge (i+1) S)
      (fun d ↦ W.gap i 1 d ∧ ∃ j ∈ S, W.channel d = z+j.val) := by
  induction S using Finset.induction_on with
  | empty => simp only [charge,sum_empty,sub_zero]; exact Packet.none
  | @insert j S ne ih =>
    have eq : W.charge i (insert j S) - W.charge (i+1) (insert j S) =
        (atom (W.key i j)-atom (W.key (i+1) j)) + (W.charge i S-W.charge (i+1) S) := by
      simp only [charge,sum_insert ne];abel
    rw [eq]
    refine (W.one lo hi j j (fun _ ↦ rfl)).add ih ?_ ?_ ?_
    · rintro d ⟨_,_,l,r⟩ ⟨_,k,hk,e⟩
      have same : k = j := Fin.ext (by omega)
      exact ne (same ▸ hk)
    · rintro d ⟨a,e,l,r⟩
      exact ⟨⟨a,by omega,by omega⟩,j,mem_insert_self ..,by omega⟩
    rintro d ⟨a,k,hk,e⟩
    exact ⟨a,k,mem_insert_of_mem hk,e⟩

theorem jump (lo : top ≤ i) (hi : i+1 < bot) (go : Jump S T) :
    Packet f γ (W.charge i S - W.charge (i+1) T) (W.gap i 1) := by
  cases go with
  | stay S => exact (W.still lo (by omega) S).mono fun _ h ↦ h.1
  | cross S j k clear =>
    have hj : j ∉ S := by intro h; have := clear _ h;omega
    have hk : k ∉ S := by intro h; have := clear _ h;omega
    have eq : W.charge i (insert j S) - W.charge (i+1) (insert k S) =
        (atom (W.key i j)-atom (W.key (i+1) k)) + (W.charge i S-W.charge (i+1) S) := by
      simp only [charge,sum_insert hj,sum_insert hk];abel
    rw [eq]
    refine (W.one lo (by omega) j k (by omega)).add (W.still lo (by omega) S) ?_ ?_ (fun _ h ↦ h.1)
    · rintro d ⟨_,_,l,r⟩ ⟨_,u,hu,e⟩
      have := clear _ hu
      omega
    rintro d ⟨a,e,_⟩
    exact ⟨a,by omega,by omega⟩

theorem paste {U : Finset (Fin w)}
    (p : Packet f γ (W.charge i S - W.charge (i+m) T) (W.gap i m))
    (q : Packet f γ (W.charge (i+m) T - W.charge (i+m+n) U) (W.gap (i+m) n)) :
    Packet f γ (W.charge i S - W.charge (i+(m+n)) U) (W.gap i (m+n)) := by
  rw [← Nat.add_assoc,← sub_add_sub_cancel _ (W.charge (i+m) T)]
  refine p.add q ?_ ?_ ?_
  · rintro d ⟨_,_,h⟩ ⟨_,k,_⟩; omega
  · rintro d ⟨a,e,k⟩;exact ⟨a,e,by omega⟩
  rintro d ⟨a,e,k⟩;exact ⟨a,by omega,by omega⟩

theorem plan (lo : top ≤ i) (hi : i+m < bot) (go : Plan m S T) :
    Packet f γ (W.charge i S - W.charge (i+m) T) (W.gap i m) := by
  induction go generalizing i with
  | empty => rw [Nat.add_zero,sub_self];exact Packet.none
  | single h => exact W.jump lo hi h
  | @seq a b S T U _ _ p q =>
    exact W.paste (p lo (by omega)) (q (by omega) (by omega))

private theorem side (P : Finset (Port w)) (d : Bool) :
    ∃ S : Finset (Fin w), S.card = (P.filter fun j ↦ j.1 = d).card ∧
    ∑ j ∈ P.filter (fun j ↦ j.1 = d), atom (W.port j) =
    if d then W.charge bot S else -W.charge top S := by
  let Q := P.filter fun j ↦ j.1 = d
  have inj : Set.InjOn Prod.snd (↑Q : Set (Port w)) := fun _ h _ k eq ↦
    Prod.ext ((mem_filter.mp h).2.trans (mem_filter.mp k).2.symm) eq
  refine ⟨Q.image Prod.snd,card_image_of_injOn inj,?_⟩
  unfold charge
  rw [sum_image inj,sum_image inj]
  cases d
  · rw [ite_eq_right_of_eq_false _ _ (by simp),← sum_neg_distrib]
    apply sum_congr rfl
    intro i hi
    have h := (mem_filter.mp hi).2
    simp only [port,h,Bool.false_eq_true,ite_false]
    generalize W.key top i.2 = x
    obtain ⟨v,b⟩ := x
    funext u
    cases b <;> by_cases h : u = v <;> simp [atom,mate,sgn,h]
  rw [ite_eq_left rfl]
  exact sum_congr rfl fun i hi ↦ by simp only [port,(mem_filter.mp hi).2,ite_eq_left]

theorem protect (height : bot = top + (w+w+1)) (h : ℕ) :
    Protected f γ R W.bulk W.port h := by
  intro P equal _
  obtain ⟨T,ht,ct⟩ := W.side P true
  obtain ⟨S,hs,cs⟩ := W.side P false
  have same : S.card = T.card := by simpa [hs,ht] using equal.symm
  have path := W.plan (i := top) le_rfl (by omega : top+(w+w) < bot) (Plan.link same)
  have last := W.still (i := top+(w+w)) (by omega) (by omega) T
  have net := (W.paste path (last.mono (fun _ q ↦ q.1))).mono (fun _ q ↦ q.1)
  rw [← height] at net
  have eq : (∑ j ∈ P,atom (W.port j)) = W.charge bot T + -W.charge top S := by
    rw [← sum_filter_add_sum_filter_not P (fun i ↦ i.1 = true),ct]
    simp only [Bool.not_eq_true]
    simpa using congrArg (W.charge bot T + ·) cs
  rw [eq, show -(W.charge bot T + -W.charge top S) = W.charge top S - W.charge bot T by abel]
  exact net

end Window

end GroupOptimization.GeneralDeltaIP.Flow.Equality.Geometry
