module

public import GroupOptimization.Digraph.ButterflyMinor
import GroupOptimization.Combinatorics.PairRamsey
import GroupOptimization.Digraph.Menger
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Nodup

/-! # Closing a fence with exterior returns -/

@[expose] public section

namespace GroupOptimization.FenceClosure

open GroupOptimization.DirectedPaths Relation

universe u
variable {V : Type u} {D : Digraph V}

/-- The two arguments of the return relation are the bottom and top column, respectively. -/
def Board (m n : ℕ) (horizontal : ℕ → Prop) (ret : Fin n → Fin n → Prop) :
    Digraph (Fin m × Fin n) where
  Adj x y :=
    (x.2 = y.2 ∧ x.1.val + 1 = y.1.val) ∨
    (x.1 = y.1 ∧ horizontal x.1.val ∧
      ((x.1.val % 2 = 0 ∧ x.2.val + 1 = y.2.val) ∨
       (x.1.val % 2 = 1 ∧ y.2.val + 1 = x.2.val))) ∨
    (x.1.val + 1 = m ∧ y.1.val = 0 ∧ ret x.2 y.2)

/-- Concatenate consecutive routes over an indexed interval. -/
private theorem along {m : ℕ} {A : Set V} (f : Fin m → V) {a b : Fin m} (hab : a ≤ b)
    (step : ∀ i j : Fin m, a ≤ i → j ≤ b → i.val + 1 = j.val → Route D A (f i) (f j)) :
    Route D A (f a) (f b) := by
  obtain ⟨b,hb⟩ := b
  induction b with
  | zero =>
    have he : a = ⟨0,hb⟩ := Fin.ext (Nat.eq_zero_of_le_zero hab)
    subst a
    exact .refl
  | succ b ih =>
    rcases lt_or_eq_of_le hab with h | h
    · let k : Fin m := ⟨b, by omega⟩
      have hak : a ≤ k := Nat.le_of_lt_succ h
      have hkb : k ≤ (⟨b+1,hb⟩ : Fin m) := Nat.le_succ _
      exact (ih k.isLt hak (fun i j hai hj he ↦ step i j hai (hj.trans hkb) he)).trans
        (step k _ hak le_rfl rfl)
    · rw [h]

private theorem alongRev {m : ℕ} {A : Set V} (f : Fin m → V) {a b : Fin m} (hab : b ≤ a)
    (step : ∀ i j : Fin m, i ≤ a → b ≤ j → j.val + 1 = i.val → Route D A (f i) (f j)) :
    Route D A (f a) (f b) := by
  have h := along (D := D) (A := A) (fun i : Fin m ↦ f i.rev)
    (a := a.rev) (b := b.rev) (Fin.rev_le_rev.mpr hab) (by
      intro i j hai hj he
      apply step
      · simpa using Fin.rev_le_rev.mpr hai
      · simpa using Fin.rev_le_rev.mpr hj
      · simp only [Fin.val_rev]; omega)
  simpa using h

private theorem boardDown {m n : ℕ} {hor : ℕ → Prop} {ret : Fin n → Fin n → Prop}
    {A : Set (Fin m × Fin n)} (c : Fin n) {a b : Fin m} (hab : a ≤ b)
    (inc : ∀ i : Fin m, a < i → i ≤ b → (i,c) ∈ A) :
    Route (Board m n hor ret) A (a,c) (b,c) :=
  along (fun i ↦ (i,c)) hab fun i j hai hj he ↦
    .single ⟨Or.inl ⟨rfl, he⟩, inc _ (lt_of_le_of_lt hai (Fin.mk_lt_mk.mpr (by omega))) hj⟩

private theorem boardAcross {m n : ℕ} {hor : ℕ → Prop} {ret : Fin n → Fin n → Prop}
    {A : Set (Fin m × Fin n)} (i : Fin m) (hi : hor i.val) {a b : Fin n}
    (dir : a = b ∨ (i.val % 2 = 0 ∧ a ≤ b) ∨ (i.val % 2 = 1 ∧ b ≤ a))
    (inc : ∀ j : Fin n, min a b ≤ j → j ≤ max a b → (i,j) ∈ A) :
    Route (Board m n hor ret) A (i,a) (i,b) := by
  rcases dir with rfl | ⟨hp, hab⟩ | ⟨hp, hba⟩
  · exact .refl
  · apply along (fun j ↦ (i,j)) hab
    intro j k haj hkb he
    have hjk : j ≤ k := Fin.mk_le_mk.mpr (by omega)
    exact .single ⟨Or.inr (Or.inl ⟨rfl,hi,Or.inl ⟨hp,he⟩⟩),
      inc k ((min_le_left ..).trans (haj.trans hjk)) (hkb.trans (le_max_right ..))⟩
  · apply alongRev (fun j ↦ (i,j)) hba
    intro j k hja hbk he
    have hkj : k ≤ j := Fin.mk_le_mk.mpr (by omega)
    exact .single ⟨Or.inr (Or.inl ⟨rfl,hi,Or.inr ⟨hp,he⟩⟩),
      inc k ((min_le_right ..).trans hbk) ((hkj.trans hja).trans (le_max_left ..))⟩

private def inputCol {d n : ℕ} (a b : Fin d → Fin n) (m r : ℕ) (h : Fin d) : ℕ :=
  if r ≤ 2*h.val + 1 then a h else if m-2-2*h.val < r then b h else h.val

private def outputCol {d n : ℕ} (a b : Fin d → Fin n) (m r : ℕ) (h : Fin d) : ℕ :=
  if r < 2*h.val + 1 then a h else if m-2-2*h.val ≤ r then b h else h.val

private theorem rank_le {d n : ℕ} {f : Fin d → Fin n} (hf : StrictMono f) (i : Fin d) :
    i.val ≤ (f i).val := by
  obtain ⟨i,hi⟩ := i
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    have hi' : i < d := by omega
    exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih hi') (hf (show (⟨i,hi'⟩ : Fin d) < ⟨i+1,hi⟩ from Nat.lt_succ_self i)))

/-- On each row the track occupies the interval between its entering and leaving columns.
Left shifts happen in increasing track order, right shifts in decreasing track order. -/
private theorem trackModel {m n d p : ℕ} {ret : Fin n → Fin n → Prop}
    (a b : Fin d → Fin n) (ha : StrictMono a) (hb : StrictMono b)
    (hm : 4*d + p + 2 ≤ m) (even : m % 2 = 0) :
    Nonempty (InModel (Board m n (fun _ ↦ True) ret)
      (Board m d (fun r ↦ 2*d ≤ r ∧ r < 2*d+p) (fun i j ↦ ret (b i) (a j)))) := by
  have amin (h : Fin d) : h.val ≤ (a h).val := rank_le ha h
  have bmin (h : Fin d) : h.val ≤ (b h).val := rank_le hb h
  let ent (r : Fin m) (h : Fin d) : Fin n :=
    ⟨inputCol a b m r h, by unfold inputCol; split <;> (try split) <;> first | exact (a h).isLt | exact (b h).isLt | exact (amin h).trans_lt (a h).isLt⟩
  let out (r : Fin m) (h : Fin d) : Fin n :=
    ⟨outputCol a b m r h, by unfold outputCol; split <;> (try split) <;> first | exact (a h).isLt | exact (b h).isLt | exact (amin h).trans_lt (a h).isLt⟩
  let bag (x : Fin m × Fin d) : Set (Fin m × Fin n) := {z | z.1 = x.1 ∧
    min (ent x.1 x.2).val (out x.1 x.2).val ≤ z.2.val ∧
    z.2.val ≤ max (ent x.1 x.2).val (out x.1 x.2).val}
  have disj (r : Fin m) (h k : Fin d) (hlt : h < k) :
      max (ent r h).val (out r h).val < min (ent r k).val (out r k).val := by
    have hak : (a h).val < (a k).val := ha hlt
    have hbk : (b h).val < (b k).val := hb hlt
    have hhk : h.val < k.val := hlt
    have := amin h; have := amin k; have := bmin h; have := bmin k
    have := h.isLt; have := k.isLt
    dsimp only [ent,out,inputCol,outputCol]
    by_cases htop : r.val < 2*d
    · have lo (z : Fin d) : r.val < m-2-2*z.val := by have := z.isLt; omega
      simp only [not_le.mpr (lo _), not_lt.mpr (lo _).le, ite_false]
      split_ifs <;> omega
    · have lo (z : Fin d) : 2*z.val+1 < r.val := by have := z.isLt; omega
      simp only [not_le.mpr (lo _), not_lt.mpr (lo _).le, ite_false]
      split_ifs <;> omega
  have mid (r : Fin m) (h : Fin d) (hl : 2*d ≤ r.val) (hr : r.val < 2*d+p) :
      (ent r h).val = h.val ∧ (out r h).val = h.val := by
    have := h.isLt
    dsimp only [ent,out,inputCol,outputCol]
    split_ifs <;> omega
  have across (r : Fin m) (h : Fin d) :
      Route (Board m n (fun _ ↦ True) ret) (bag (r,h)) (r,ent r h) (r,out r h) := by
    apply boardAcross r trivial
    · have := h.isLt; have := amin h; have := bmin h
      simp only [Fin.ext_iff, Fin.le_iff_val_le_val]
      dsimp only [ent,out,inputCol,outputCol]
      split_ifs <;> omega
    · intro j hl hr; exact ⟨rfl,hl,hr⟩
  refine ⟨{bag := bag, root := fun x ↦ (x.1,out x.1 x.2), mem := fun _ ↦
    ⟨rfl,min_le_right ..,le_max_right ..⟩, unique := ?_, route := ?_}⟩
  · rintro z ⟨r,h⟩ ⟨s,k⟩ ⟨hr,l₁,u₁⟩ ⟨hs,l₂,u₂⟩
    change z.1 = r at hr
    change z.1 = s at hs
    obtain rfl := hr.symm.trans hs
    rcases lt_trichotomy h k with hh | rfl | hk
    · exact ((disj r h k hh).not_ge (l₂.trans u₁)).elim
    · rfl
    · exact ((disj r k h hk).not_ge (l₁.trans u₂)).elim
  · rintro ⟨r,h⟩ ⟨s,k⟩ (⟨rfl,he⟩ | ⟨rfl,⟨hl,hr⟩,dir⟩ | ⟨hl,hs,hret⟩)
    · have eq : out r h = ent s h := by
        apply Fin.ext
        change r.val+1 = s.val at he
        dsimp only [out,ent,inputCol,outputCol]
        split_ifs <;> omega
      exact (ReflTransGen.single ⟨Or.inl ⟨eq,he⟩,
        show (s,ent s h) ∈ bag (s,h) from ⟨rfl,min_le_left ..,le_max_left ..⟩⟩).trans (across s h)
    · have h₁ := (mid r h hl hr).2
      have h₂ := (mid r k hl hr).2
      apply ReflTransGen.single
      refine ⟨Or.inr (Or.inl ⟨rfl,trivial,?_⟩),rfl,min_le_right ..,le_max_right ..⟩
      rcases dir with ⟨hp,he⟩ | ⟨hp,he⟩
      · exact Or.inl ⟨hp, by simpa only [h₁,h₂] using he⟩
      · exact Or.inr ⟨hp, by simpa only [h₁,h₂] using he⟩
    · have ho : out r h = b h := by
        apply Fin.ext
        have := h.isLt
        change r.val+1=m at hl
        dsimp [out,outputCol]; split_ifs <;> omega
      have hi : ent s k = a k := by
        apply Fin.ext
        change s.val=0 at hs
        dsimp [ent,inputCol]; split_ifs <;> omega
      exact (ReflTransGen.single ⟨Or.inr (Or.inr ⟨hl,hs,by simpa only [ho,hi] using hret⟩),
        show (s,ent s k) ∈ bag (s,k) from ⟨rfl,min_le_left ..,le_max_left ..⟩⟩).trans (across s k)

/-- Middle rows become successive ring positions. A second, private track may be
needed on the return from the last position to the first. -/
private theorem ringModel {m d t : ℕ} (ht : 1 ≤ t) (hd : t ≤ d) (hm : 4*d + 2*t + 2 ≤ m)
    (ret : Fin d → Fin d → Prop) (mate : Fin t → Fin d)
    (hmate : Function.Injective mate)
    (sep : ∀ h, mate h ≠ Fin.castLE hd h → ∀ k, mate h ≠ Fin.castLE hd k)
    (go : ∀ h, ret (Fin.castLE hd h) (mate h))
    (back : ∀ h, ret (mate h) (Fin.castLE hd h)) :
    Nonempty (InModel (Board m d (fun r ↦ 2*d ≤ r ∧ r < 2*d+2*t) ret) (CylindricalGrid t)) := by
  let board := Board m d (fun r ↦ 2*d ≤ r ∧ r < 2*d+2*t) ret
  let col := Fin.castLE hd
  have cinj : Function.Injective col := fun _ _ he ↦ Fin.ext (congrArg (Fin.val (n := d)) he)
  let row (j : Fin (2*t)) : Fin m := ⟨2*d+j.val, by have := j.isLt; omega⟩
  let zero : Fin m := ⟨0,by omega⟩
  let last : Fin m := ⟨m-1,by omega⟩
  let bag (x : Fin t × Fin (2*t)) : Set (Fin m × Fin d) := {z |
    (z.2 = col x.1 ∧ (z.1 = row x.2 ∨ (x.2.val = 0 ∧ (z.1.val ≤ 2*d ∨ 2*d+2*t ≤ z.1.val)))) ∨
    (x.2.val = 0 ∧ mate x.1 ≠ col x.1 ∧ z.2 = mate x.1)}
  have mem (h : Fin t) (j : Fin (2*t)) : (row j,col h) ∈ bag (h,j) := Or.inl ⟨rfl,Or.inl rfl⟩
  refine ⟨{
    bag := bag
    root := fun x ↦ (row x.2,col x.1)
    mem := fun x ↦ mem x.1 x.2
    unique := ?_
    route := ?_}⟩
  · rintro ⟨r,c⟩ ⟨h,i⟩ ⟨k,j⟩ hx hy
    change (_ ∧ (_ ∨ (_ ∧ _))) ∨ (_ ∧ _ ∧ _) at hx hy
    rcases hx with ⟨hc, hx⟩ | ⟨hi, hn, hc⟩ <;>
      rcases hy with ⟨hc', hy⟩ | ⟨hj, hn', hc'⟩
    · obtain rfl := cinj (hc.symm.trans hc')
      refine congrArg (Prod.mk h) (Fin.ext ?_)
      have hi := i.isLt; have hj := j.isLt
      change r = row i ∨ (i.val=0 ∧ (r.val ≤ 2*d ∨ 2*d+2*t ≤ r.val)) at hx
      change r = row j ∨ (j.val=0 ∧ (r.val ≤ 2*d ∨ 2*d+2*t ≤ r.val)) at hy
      rcases hx with hx | hx <;> rcases hy with hy | hy
      · exact Nat.add_left_cancel (congrArg Fin.val (hx.symm.trans hy))
      · have := congrArg Fin.val hx; dsimp [row] at this; omega
      · have := congrArg Fin.val hy; dsimp [row] at this; omega
      · omega
    · exact (sep k hn' h (hc'.symm.trans hc)).elim
    · exact (sep h hn k (hc.symm.trans hc')).elim
    · exact Prod.ext (hmate (hc.symm.trans hc')) (Fin.ext (hi.trans hj.symm))
  · rintro ⟨h,i⟩ ⟨k,j⟩ (⟨rfl,he⟩ | ⟨rfl,dir⟩)
    · change j.val = (i.val+1) % (2*t) at he
      by_cases hlt : i.val+1 < 2*t
      · rw [Nat.mod_eq_of_lt hlt] at he
        exact .single ⟨Or.inl ⟨rfl, by change 2*d+i.val+1=2*d+j.val; omega⟩, mem ..⟩
      · have hil : i.val+1 = 2*t := by have := i.isLt; omega
        have hj : j.val=0 := by rw [he,hil,Nat.mod_self]
        have tail : Route board (bag (h,j)) (row i,col h) (last,col h) := by
          apply boardDown _ (show (row i).val ≤ last.val by dsimp [row,last]; omega)
          intro r hr _
          exact Or.inl ⟨rfl,Or.inr ⟨hj,Or.inr (by change 2*d+2*t ≤ r.val; change 2*d+i.val < r.val at hr; omega)⟩⟩
        have initial : Route board (bag (h,j)) (zero,col h) (row j,col h) := by
          apply boardDown _ (Nat.zero_le _)
          intro r _ hr
          exact Or.inl ⟨rfl,Or.inr ⟨hj,Or.inl (by change r.val ≤ 2*d; change r.val ≤ 2*d+j.val at hr; omega)⟩⟩
        have jump (a b : Fin d) (hab : ret a b) : board.Adj (last,a) (zero,b) :=
          Or.inr (Or.inr ⟨by change m-1+1=m; omega,rfl,hab⟩)
        have mzero : (zero,col h) ∈ bag (h,j) :=
          Or.inl ⟨rfl,Or.inr ⟨hj,Or.inl (Nat.zero_le _)⟩⟩
        by_cases eq : mate h = col h
        · exact tail.trans (initial.head ⟨jump _ _ (by simpa only [eq] using go h),mzero⟩)
        · have other (r : Fin m) : (r,mate h) ∈ bag (h,j) := Or.inr ⟨hj,eq,rfl⟩
          have mid : Route board (bag (h,j)) (zero,mate h) (last,mate h) :=
            boardDown _ (Nat.zero_le _) fun _ _ _ ↦ other _
          exact tail.trans ((mid.head ⟨jump _ _ (go h),other _⟩).trans
            (initial.head ⟨jump _ _ (back h),mzero⟩))
    · apply ReflTransGen.single
      refine ⟨Or.inr (Or.inl ⟨rfl,⟨by change 2*d ≤ 2*d+i.val; omega,
        by change 2*d+i.val<2*d+2*t; have := i.isLt; omega⟩,?_⟩), mem ..⟩
      rcases dir with ⟨hp,he⟩ | ⟨hp,he⟩
      · exact Or.inl ⟨by change (2*d+i.val)%2=0; change i.val%2=0 at hp; omega,he⟩
      · exact Or.inr ⟨by change (2*d+i.val)%2=1; change i.val%2=1 at hp; omega,he⟩

private theorem sortFn {m : ℕ} {β : Type*} [LinearOrder β] (f : Fin m → β)
    (hf : Function.Injective f) : ∃ e : Equiv.Perm (Fin m), StrictMono (f ∘ e) := by
  classical
  let s := Finset.univ.image f
  have hc : s.card = m := by simp [s, Finset.card_image_of_injective _ hf]
  let e := s.orderIsoOfFin hc
  let g : Fin m ≃ s := Equiv.ofBijective (fun i => (⟨f i, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩ : s))
    ⟨fun i j h => hf (congrArg Subtype.val h), by
      rintro ⟨x,hx⟩
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
      exact ⟨i,rfl⟩⟩
  refine ⟨e.toEquiv.trans g.symm, ?_⟩
  have he (i) : f (g.symm (e i)) = (e i).val := congrArg Subtype.val (g.apply_symm_apply _)
  intro i j hij
  change f (g.symm (e i)) < f (g.symm (e j))
  rw [he,he]
  exact e.strictMono hij

private theorem sample {q d : ℕ} (S : Finset (Fin q)) (hs : d ≤ S.card) :
    ∃ f : Fin d ↪o Fin q, ∀ i, f i ∈ S := by
  obtain ⟨T, sub, hT⟩ := Finset.exists_subset_card_eq hs
  exact ⟨T.orderEmbOfFin hT, fun i ↦ sub (T.orderEmbOfFin_mem hT i)⟩

private theorem boardModel {m n q t : ℕ} (ht : 1 ≤ t) (hm : 10*t+2 ≤ m) (even : m%2=0)
    (ret : Fin n → Fin n → Prop) (top bot : Fin q → Fin n)
    (it : Function.Injective top) (ib : Function.Injective bot) (hr : ∀ i, ret (bot i) (top i))
    (hq : (t-1)*(2*t-1) < q) :
    Nonempty (InModel (Board m n (fun _ ↦ True) ret) (CylindricalGrid t)) := by
  obtain ⟨e, he⟩ := sortFn top it
  rcases erdosSzekeres (Fin n) q (t-1) (2*t-1) (bot ∘ e) (ib.comp e.injective) hq with
    ⟨S, hs, asc⟩ | ⟨S, hs, desc⟩
  · obtain ⟨f, hf⟩ := sample S (show t ≤ S.card by omega)
    let a := top ∘ e ∘ f
    let b := bot ∘ e ∘ f
    have ha : StrictMono a := he.comp f.strictMono
    have hb : StrictMono b := fun i j hij ↦ asc (hf i) (hf j) (f.strictMono hij)
    obtain ⟨M⟩ := trackModel (ret := ret) (p := 2*t) a b ha hb (by omega) even
    obtain ⟨N⟩ := ringModel ht (le_refl t) (by omega : 4*t+2*t+2 ≤ m)
      (fun i j ↦ ret (b i) (a j)) id Function.injective_id
      (fun h hn ↦ (hn rfl).elim) (fun h ↦ hr (e (f h))) (fun h ↦ hr (e (f h)))
    exact ⟨M.comp N⟩
  · obtain ⟨f, hf⟩ := sample S (show 2*t ≤ S.card by omega)
    let a := top ∘ e ∘ f
    let b := bot ∘ e ∘ f ∘ Fin.rev
    have ha : StrictMono a := he.comp f.strictMono
    have hb : StrictMono b := fun i j hij ↦ desc (hf j.rev) (hf i.rev)
      (f.strictMono (Fin.rev_lt_rev.mpr hij))
    have htd : t ≤ 2*t := by omega
    let mate (h : Fin t) := (Fin.castLE htd h).rev
    obtain ⟨M⟩ := trackModel (ret := ret) (p := 2*t) a b ha hb (by omega) even
    obtain ⟨N⟩ := ringModel ht htd (by omega : 4*(2*t)+2*t+2 ≤ m)
      (fun i j ↦ ret (b i) (a j)) mate
      (by intro i j heq; exact Fin.ext (congrArg (Fin.val (n := 2*t)) (Fin.rev_inj.mp heq)))
      (by
        intro h _ k heq
        have hval := congrArg Fin.val heq
        simp only [mate,Fin.val_rev,Fin.val_castLE] at hval
        have := h.isLt; have := k.isLt; omega)
      (fun h ↦ hr _) (fun h ↦ by simpa [a,b,mate] using hr (e (f (Fin.castLE htd h))))
    exact ⟨M.comp N⟩

private abbrev pos [DecidableEq V] (P : DirPath D) (v : V) := P.verts.idxOf v

private theorem pos_get [DecidableEq V] (P : DirPath D) (a : Fin P.verts.length) :
    pos P (P.verts.get a) = a := List.get_idxOf P.nodup a

private theorem lookup [DecidableEq V] {P : DirPath D} {x : V} (hx : x ∈ P.verts) :
    P.verts.get ⟨pos P x, List.idxOf_lt_length_of_mem hx⟩ = x := List.idxOf_get _

private theorem at_arc (P : DirWalk D) (k : ℕ) (hk : k+1 < P.verts.length) :
    P.HasArc P.verts[k] P.verts[k+1] := by
  have h : k < (P.verts.zip P.verts.tail).length := by
    simp only [List.length_zip, List.length_tail, lt_min_iff]
    omega
  simpa only [DirWalk.HasArc, List.getElem_zip, List.getElem_tail] using List.getElem_mem h

private theorem infix_offset [DecidableEq V] {I P : DirPath D} (h : I.IsSubpath P) :
    ∃ d, (∀ x ∈ I.verts, pos P x = d + pos I x) ∧ d + I.verts.length ≤ P.verts.length := by
  obtain ⟨a,b,he⟩ := h
  refine ⟨a.length, ?_, by rw [← he]; simp⟩
  intro x hx
  have hdis := (List.nodup_append.mp (he ▸ P.nodup)).1.disjoint
  have hpre : x ∉ a := fun ha => hdis ha hx
  unfold pos
  rw [← he, List.idxOf_append_of_mem (List.mem_append_right _ hx),
    List.idxOf_append_of_notMem hpre]

private theorem unique_row {n : ℕ} (H : Linkage D n) {i k : Fin n} {v : V}
    (hi : v ∈ (H.paths i).verts) (hk : v ∈ (H.paths k).verts) : i = k :=
  Classical.byContradiction fun h => H.disjoint h hi hk

private theorem ordered_pos [DecidableEq V] {P A B : DirPath D}
    (h : PrecedesOn P A B) {v w : V} (hv : v ∈ P.verts) (hw : w ∈ P.verts)
    (ha : v ∈ A.verts) (hb : w ∈ B.verts) : pos P v < pos P w :=
  h _ _ ((lookup hv).symm ▸ ha) ((lookup hw).symm ▸ hb)

private theorem pos_inj [DecidableEq V] {P : DirPath D} {x y : V}
    (hx : x ∈ P.verts) (_hy : y ∈ P.verts) (h : pos P x = pos P y) : x = y :=
  (List.idxOf_inj hx).1 h

private theorem start_pos [DecidableEq V] (P : DirPath D) : pos P P.start = 0 := by
  simpa [DirWalk.start, List.head_eq_getElem] using
    pos_get P ⟨0, List.length_pos_iff.mpr P.nonempty⟩

private theorem finish_pos [DecidableEq V] (P : DirPath D) :
    pos P P.finish = P.verts.length - 1 := by
  have hp := List.length_pos_iff.mpr P.nonempty
  simpa [DirWalk.finish, List.getLast_eq_getElem] using
    pos_get P ⟨P.verts.length-1, by omega⟩

private theorem start_mem (P : DirPath D) : P.start ∈ P.verts := List.head_mem _
private theorem finish_mem (P : DirPath D) : P.finish ∈ P.verts := List.getLast_mem _

private theorem on_bounds [DecidableEq V] {I P : DirPath D} (sub : I.IsSubpath P)
    {x : V} (hx : x ∈ I.verts) : pos P I.start ≤ pos P x ∧ pos P x ≤ pos P I.finish := by
  obtain ⟨d,hh,_⟩ := infix_offset sub
  rw [hh _ (start_mem I),hh _ hx,hh _ (finish_mem I),start_pos,finish_pos]
  have := List.idxOf_lt_length_of_mem hx
  change I.verts.idxOf x < I.verts.length at this
  unfold pos
  omega

private theorem walkInterval {B : Digraph V} {A : Set V} (P : DirWalk D)
    {i j : Fin P.verts.length} (hij : i ≤ j)
    (edge : ∀ k l : Fin P.verts.length, i ≤ k → l ≤ j → k.val+1=l.val →
      B.Adj (P.verts.get k) (P.verts.get l) ∧ P.verts.get l ∈ A) :
    Route B A (P.verts.get i) (P.verts.get j) :=
  along _ hij fun k l hk hl he ↦ .single (edge k l hk hl he)

private theorem pathInterval [DecidableEq V] {B : Digraph V} {A : Set V} (P : DirPath D)
    {x y : V} (hx : x ∈ P.verts) (hy : y ∈ P.verts) (hxy : pos P x ≤ pos P y)
    (edge : ∀ u v, P.toDirWalk.HasArc u v → u ∈ P.verts → v ∈ P.verts →
      pos P x ≤ pos P u → pos P u + 1 = pos P v → pos P v ≤ pos P y → B.Adj u v ∧ v ∈ A) :
    Route B A x y := by
  rw [← lookup hx, ← lookup hy]
  apply walkInterval P.toDirWalk hxy
  rintro ⟨k,hk⟩ ⟨l,hl⟩ hki hlj he
  change k+1=l at he
  subst l
  apply edge _ _ (at_arc _ _ hl) (List.get_mem ..) (List.get_mem ..)
  · rw [show pos P P.verts[k] = k from pos_get P ⟨k,hk⟩]; exact hki
  · rw [show pos P P.verts[k] = k from pos_get P ⟨k,hk⟩, show pos P P.verts[k+1] = k+1 from pos_get P ⟨_,hl⟩]
  · rw [show pos P P.verts[k+1] = k+1 from pos_get P ⟨_,hl⟩]; exact hlj

structure Stops (P : DirPath D) (I : Type*) where
  mark : I → DirPath D
  onPath : ∀ i, (mark i).IsSubpath P
  rank : I → ℕ
  inj : Function.Injective rank
  before : ∀ i j, rank i < rank j → PrecedesOn P (mark i) (mark j)

namespace Stops

variable {I : Type*} {P : DirPath D} [DecidableEq V] (T : Stops P I)

private def slot (i : I) : Set V := {v | v ∈ P.verts ∧
  (∃ j, pos P (T.mark j).start ≤ pos P v) ∧ pos P v ≤ pos P (T.mark i).finish ∧
  ∀ j, T.rank j < T.rank i → pos P (T.mark j).finish < pos P v}

private theorem prior {i j : I} (h : T.rank i < T.rank j) {x y : V}
    (hx : x ∈ (T.mark i).verts) (hy : y ∈ (T.mark j).verts) : pos P x < pos P y :=
  ordered_pos (T.before _ _ h) ((T.onPath _).sublist.subset hx) ((T.onPath _).sublist.subset hy) hx hy

private theorem slot_mark {x : V} {i : I} (hx : x ∈ (T.mark i).verts) : x ∈ T.slot i := by
  have hb := on_bounds (T.onPath i) hx
  exact ⟨(T.onPath _).sublist.subset hx,⟨i,hb.1⟩,hb.2,fun _ h ↦ T.prior h (finish_mem _) hx⟩

private theorem unique {x : V} {i j : I} (hi : x ∈ T.slot i) (hj : x ∈ T.slot j) : i=j := by
  rcases lt_trichotomy (T.rank i) (T.rank j) with h | h | h
  · exact ((hj.2.2.2 i h).not_ge hi.2.2.1).elim
  · exact T.inj h
  · exact ((hi.2.2.2 j h).not_ge hj.2.2.1).elim

private theorem route {G : Digraph V} (arc : ∀ {u v}, P.toDirWalk.HasArc u v → G.Adj u v)
    {i j : I} (consec : T.rank i + 1 = T.rank j) :
    Route G (T.slot j) (T.mark i).finish (T.mark j).finish := by
  have hij : T.rank i < T.rank j := by omega
  apply pathInterval P ((T.onPath i).sublist.subset (finish_mem _))
    ((T.onPath j).sublist.subset (finish_mem _)) (T.prior hij (finish_mem _) (finish_mem _)).le
  intro u v huv _ hv hu hp hlim
  have hx : pos P (T.mark i).finish < pos P v := by omega
  refine ⟨arc huv,hv,⟨i,(on_bounds (T.onPath i) (finish_mem _)).1.trans hx.le⟩,hlim,?_⟩
  intro k hk
  rcases lt_or_ge (T.rank k) (T.rank i) with hl | hl
  · exact (T.prior hl (finish_mem _) (finish_mem _)).trans hx
  · have := T.inj (show T.rank k = T.rank i by omega)
    simpa only [this] using hx

end Stops

variable {r c m n : ℕ}

/-- Row and column embeddings for the protected rectangle. -/
structure Window (r c m n : ℕ) where
  row : Fin m ↪o Fin r
  col : Fin n ↪o Fin c
  parity : ∀ i, (row i).val%2 = i.val%2

private def shiftEmb (o : ℕ) {n N : ℕ} (h : o+n ≤ N) : Fin n ↪o Fin N where
  toFun i := ⟨o+i.val,by have := i.isLt; omega⟩
  inj' := fun _ _ he ↦ Fin.ext (Nat.add_left_cancel (congrArg Fin.val he))
  map_rel_iff' := by intro a b; change o+a.val ≤ o+b.val ↔ a.val ≤ b.val; omega

namespace Window

variable (L : Window r c m n) (F : AlternatingFence D r c)

private abbrev contact (i : Fin m) (j : Fin n) := F.contact (L.row i) (L.col j)

private def vertical (c' : Fin c) : Stops (F.cols.paths c') (Fin m) where
  mark i := F.contact (L.row i) c'
  onPath _ := F.onCol .. 
  rank i := i.val
  inj := Fin.val_injective
  before _ _ h := F.colOrder _ _ _ (L.row.strictMono h)

private def horizontal (i : Fin m) : Stops (F.rows.paths (L.row i)) (Fin n) where
  mark j := L.contact F i j
  onPath _ := F.onRow ..
  rank j := if i.val%2=0 then j.val else j.rev.val
  inj := by split <;> intro a b h
            · exact Fin.ext h
            · exact Fin.rev_inj.mp (Fin.ext h)
  before a b h := by
    by_cases hp : i.val%2=0
    · simp only [hp,ite_true] at h
      simpa only [L.parity,hp,ite_true] using F.rowOrder (L.row i) _ _ (L.col.strictMono h)
    · simp only [hp,ite_false] at h
      have hba : b < a := Fin.rev_lt_rev.mp h
      simpa only [L.parity,hp,ite_false] using F.rowOrder (L.row i) _ _ (L.col.strictMono hba)

private def cell [DecidableEq V] (ij : Fin m × Fin n) : Set V :=
  (L.horizontal F ij.1).slot ij.2 ∪ (L.vertical F (L.col ij.2)).slot ij.1

private theorem cell_contact [DecidableEq V] {ij : Fin m × Fin n} {x : V}
    (hx : x ∈ (L.contact F ij.1 ij.2).verts) : x ∈ L.cell F ij :=
  Or.inl ((L.horizontal F _).slot_mark hx)

private theorem cell_unique [DecidableEq V] {a b : Fin m × Fin n} {v : V}
    (ha : v ∈ L.cell F a) (hb : v ∈ L.cell F b) : a=b := by
  have cross {i k : Fin m} {j l : Fin n} (hh : v ∈ (L.horizontal F i).slot j)
      (hv : v ∈ (L.vertical F (L.col l)).slot k) : i = k ∧ j = l := by
    have hx := F.allCommon (L.row i) (L.col l) v hh.1 hv.1
    exact ⟨(L.vertical F _).unique ((L.vertical F _).slot_mark hx) hv,
      (L.horizontal F _).unique hh ((L.horizontal F _).slot_mark hx)⟩
  obtain ⟨i,j⟩ := a
  obtain ⟨k,l⟩ := b
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · obtain rfl : i=k := L.row.injective (unique_row _ ha.1 hb.1)
    exact Prod.ext rfl ((L.horizontal F _).unique ha hb)
  · exact Prod.ext (cross ha hb).1 (cross ha hb).2
  · exact (Prod.ext (cross hb ha).1 (cross hb ha).2).symm
  · obtain rfl : j=l := L.col.injective (unique_row _ ha.1 hb.1)
    exact Prod.ext ((L.vertical F _).unique ha hb) rfl

private def core [DecidableEq V] : Set V := {v | ∃ ij, v ∈ L.cell F ij}

end Window

private def raw {s : ℕ} (F : AlternatingFence D r c) (W : Fin s → DirWalk D) : Digraph V where
  Adj x y := F.arcGraph.Adj x y ∨ ∃ i, (W i).HasArc x y

private theorem arc_ends (P : DirWalk D) {x y : V} (hh : P.HasArc x y) :
    x ∈ P.verts ∧ y ∈ P.verts := by
  have mem := List.of_mem_zip hh
  exact ⟨mem.1,List.mem_of_mem_tail mem.2⟩

private theorem raw_mem {s : ℕ} {F : AlternatingFence D r c} {W : Fin s → DirWalk D}
    {x y : V} (e : (raw F W).Adj x y) :
    (F.UsesVertex x ∨ ∃ i, x ∈ (W i).verts) ∧ (F.UsesVertex y ∨ ∃ i, y ∈ (W i).verts) := by
  rcases e with (⟨i,e⟩ | ⟨i,e⟩) | ⟨i,e⟩
  · have h := arc_ends _ e
    exact ⟨Or.inl (Or.inl ⟨i,h.1⟩),Or.inl (Or.inl ⟨i,h.2⟩)⟩
  · have h := arc_ends _ e
    exact ⟨Or.inl (Or.inr ⟨i,h.1⟩),Or.inl (Or.inr ⟨i,h.2⟩)⟩
  · have h := arc_ends _ e
    exact ⟨Or.inr ⟨i,h.1⟩,Or.inr ⟨i,h.2⟩⟩

private def intoUnion {s : ℕ} {F : AlternatingFence D r c} {W : Fin s → DirWalk D}
    {U : Type*} {H : Digraph U} (M : InModel (raw F W) H)
    (used : ∀ i, F.UsesVertex (M.root i) ∨ ∃ k, M.root i ∈ (W k).verts) :
    InModel (F.withReturns W) H where
  bag i := {x | x.val ∈ M.bag i}
  root i := ⟨_,used i⟩
  mem i := M.mem i
  unique h k := M.unique h k
  route := by
    intro a b hab
    have lift {x y : V} (h : Route (raw F W) (M.bag b) x y)
        (hx : F.UsesVertex x ∨ ∃ k, x ∈ (W k).verts)
        (hy : F.UsesVertex y ∨ ∃ k, y ∈ (W k).verts) :
        Route (F.withReturns W) {z | z.val ∈ M.bag b} ⟨x,hx⟩ ⟨y,hy⟩ := by
      induction h with
      | refl => exact .refl
      | tail _ h ih => exact (ih (raw_mem h.1).1).tail h
    exact lift (M.route hab) (used _) (used _)

private theorem walkNeighbor (P : DirWalk D) {v : V} (hv : v ∈ P.verts) :
    (v = P.start ∨ ∃ u, D.Adj u v) ∧ (v = P.finish ∨ ∃ u, D.Adj v u) := by
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hv
  constructor
  · cases i with
    | zero => exact Or.inl (by simp [DirWalk.start,List.head_eq_getElem])
    | succ i => exact Or.inr ⟨_,List.isChain_iff_getElem.mp P.chain i hi⟩
  · by_cases h : i+1 < P.verts.length
    · exact Or.inr ⟨_,List.isChain_iff_getElem.mp P.chain i h⟩
    · exact Or.inl (by simp only [DirWalk.finish,List.getLast_eq_getElem]; congr 1; omega)

namespace Window

variable (L : Window r c m n) (F : AlternatingFence D r c) (hm : 1 < m)

private abbrev first : Fin m := ⟨0,by omega⟩
private abbrev last : Fin m := ⟨m-1,by omega⟩
private abbrev top (j : Fin n) := (L.contact F (first hm) j).start
private abbrev bottom (j : Fin n) := (L.contact F (last hm) j).finish

private theorem disjointPorts [DecidableEq V] (i j : Fin n) : L.bottom F hm i ≠ L.top F hm j := by
  intro hh
  have hu := (F.onCol (L.row (last hm)) (L.col i)).sublist.subset (finish_mem _)
  have hv := (F.onCol (L.row (first hm)) (L.col j)).sublist.subset (start_mem _)
  have eq : L.col i = L.col j := unique_row _ hu (show L.bottom F hm i ∈ _ by rw [hh]; exact hv)
  obtain rfl := L.col.injective eq
  have hlt : (first hm).val < (last hm).val := by dsimp [first,last]; omega
  have h := (L.vertical F (L.col i)).prior (i := first hm) (j := last hm) hlt
    (start_mem _) (finish_mem _)
  exact h.ne (congrArg (pos (F.cols.paths (L.col i))) hh.symm)

private def exterior [DecidableEq V] (G : Digraph V) : Digraph V where
  Adj x y := G.Adj x y ∧ (x ∉ L.core F ∨ ∃ j, x = L.bottom F hm j) ∧
    (y ∉ L.core F ∨ ∃ j, y = L.top F hm j)

private theorem boardOfLinkage [DecidableEq V] {s q : ℕ} (W : Fin s → DirWalk D)
    (U : Linkage (L.exterior F hm (raw F W)) q)
    (a b : Fin q → Fin n) (bot : ∀ i, (U.paths i).start = L.bottom F hm (b i))
    (top : ∀ i, (U.paths i).finish = L.top F hm (a i)) :
    Nonempty (InModel (F.withReturns W)
      (Board m n (fun _ ↦ True) (fun x y ↦ ∃ i, b i = x ∧ a i = y))) := by
  let root (x : Fin m × Fin n) := (L.contact F x.1 x.2).finish
  let added (x : Fin m × Fin n) : Set V := {v | x.1 = first hm ∧
    ∃ i, a i = x.2 ∧ v ∈ (U.paths i).verts ∧ v ≠ (U.paths i).start}
  let bag (x : Fin m × Fin n) := L.cell F x ∪ added x
  have ends (i : Fin q) {v : V} (hv : v ∈ (U.paths i).verts) (hs : v ≠ (U.paths i).start)
      (hc : v ∈ L.core F) : v = (U.paths i).finish := by
    obtain ⟨hi,ho⟩ := walkNeighbor _ hv
    obtain ⟨_,ei⟩ := hi.resolve_left hs
    obtain ⟨j,hj⟩ := ei.2.2.resolve_left (not_not_intro hc)
    apply ho.resolve_right
    rintro ⟨w,ee⟩
    obtain ⟨k,hk⟩ := ee.2.1.resolve_left (not_not_intro hc)
    exact L.disjointPorts F hm k j (hk.symm.trans hj)
  have mixed {x y : Fin m × Fin n} {v : V} (hx : v ∈ L.cell F x) (hy : v ∈ added y) : x=y := by
    obtain ⟨hy, i, hia, hv, hs⟩ := hy
    have eq := (ends i hv hs ⟨x,hx⟩).trans (top i)
    have own : v ∈ L.cell F (first hm,a i) := eq ▸ L.cell_contact F (start_mem _)
    exact (L.cell_unique F hx own).trans (Prod.ext hy.symm hia)
  let M : InModel (raw F W) (Board m n (fun _ ↦ True) (fun x y ↦ ∃ i, b i=x ∧ a i=y)) := {
    bag := bag
    root := root
    mem := fun x ↦ Or.inl (L.cell_contact F (finish_mem _))
    unique := by
      rintro z x y (hx | hx) (hy | hy)
      · exact L.cell_unique F hx hy
      · exact mixed hx hy
      · exact (mixed hy hx).symm
      · obtain ⟨hx,i,hai,hvi,_⟩ := hx
        obtain ⟨hy,j,haj,hvj,_⟩ := hy
        obtain rfl := unique_row U hvi hvj
        exact Prod.ext (hx.trans hy.symm) (hai.symm.trans haj)
    route := by
      rintro ⟨r',j⟩ ⟨k,l⟩ (⟨rfl,he⟩ | ⟨rfl,_,dir⟩ | ⟨hl,hz,i,hb,ha⟩)
      · exact Route.mono ((L.vertical F (L.col j)).route
          (G := raw F W) (fun h ↦ Or.inl (Or.inr ⟨_,h⟩)) he) fun _ h ↦ Or.inl (Or.inr h)
      · have eq : (L.horizontal F r').rank j + 1 = (L.horizontal F r').rank l := by
          rcases dir with ⟨hp,he⟩ | ⟨hp,he⟩
          · simpa [horizontal,hp] using he
          · change r'.val%2=1 at hp
            change l.val+1=j.val at he
            simp only [horizontal,show ¬ r'.val%2=0 by omega,ite_false,Fin.val_rev]
            have := j.isLt; have := l.isLt; omega
        exact Route.mono ((L.horizontal F r').route
          (G := raw F W) (fun h ↦ Or.inl (Or.inl ⟨_,h⟩)) eq) fun _ h ↦ Or.inl (Or.inl h)
      · have er : r' = last hm := Fin.ext (by change r'.val+1=m at hl; change r'.val=m-1; omega)
        have ek : k = first hm := Fin.ext hz
        subst r'; subst k
        change b i = j at hb
        change a i = l at ha
        subst j; subst l
        have route : Route (raw F W) (bag (first hm,a i)) (U.paths i).start (U.paths i).finish := by
          let P := U.paths i
          apply pathInterval P (start_mem _) (finish_mem _) (by rw [start_pos]; omega)
          intro u v hh _ hv hu he _
          have adj : (L.exterior F hm (raw F W)).Adj u v := by
            obtain ⟨e,hel,eq⟩ := List.mem_iff_getElem.mp hh
            change e < (P.verts.zip P.verts.tail).length at hel
            simp only [List.length_zip,List.length_tail,lt_min_iff] at hel
            simp only [List.getElem_zip,List.getElem_tail,Prod.mk.injEq] at eq
            obtain ⟨rfl,rfl⟩ := eq
            exact List.isChain_iff_getElem.mp P.chain _ (by omega)
          exact ⟨adj.1,Or.inr ⟨rfl,i,rfl,hv,fun heq ↦ by
            change v=P.start at heq; rw [heq,start_pos] at he; omega⟩⟩
        rw [bot,top] at route
        apply route.trans
        let C := L.contact F (first hm) (a i)
        apply pathInterval (F.cols.paths (L.col (a i)))
          ((F.onCol ..).sublist.subset (start_mem C)) ((F.onCol ..).sublist.subset (finish_mem C))
          (on_bounds (F.onCol ..) (finish_mem C)).1
        intro u v huv _ hv hu he hl
        refine ⟨Or.inl (Or.inr ⟨_,huv⟩),Or.inl (Or.inr ⟨hv,⟨first hm,by change pos (F.cols.paths (L.col (a i))) C.start ≤ pos (F.cols.paths (L.col (a i))) v; omega⟩,hl,?_⟩)⟩
        intro z less
        exact (Nat.not_lt_zero z.val less).elim }
  exact ⟨intoUnion M fun x ↦ Or.inl (Or.inl ⟨L.row x.1,(F.onRow (L.row x.1) (L.col x.2)).sublist.subset (finish_mem (L.contact F x.1 x.2))⟩)⟩

end Window

namespace Window

variable [DecidableEq V] (L : Window r c m n) (F : AlternatingFence D r c) (hm : 1 < m)

private theorem colPrior {i k : Fin r} {j : Fin c} (h : i < k) {u v : V}
    (hu : u ∈ (F.contact i j).verts) (hv : v ∈ (F.contact k j).verts) :
    pos (F.cols.paths j) u < pos (F.cols.paths j) v :=
  ordered_pos (F.colOrder _ _ _ h) ((F.onCol ..).sublist.subset hu) ((F.onCol ..).sublist.subset hv) hu hv

private theorem offColumn {j : Fin c} {v : V} (hv : v ∈ (F.cols.paths j).verts)
    (outside : (∀ i : Fin m, ∀ z ∈ (F.contact (L.row i) j).verts,
      pos (F.cols.paths j) v < pos (F.cols.paths j) z) ∨
      (∀ i : Fin m, ∀ z ∈ (F.contact (L.row i) j).verts,
      pos (F.cols.paths j) z < pos (F.cols.paths j) v)) : v ∉ L.core F := by
  rintro ⟨⟨i,k⟩, hh | hc⟩
  · have h := F.allCommon _ _ _ hh.1 hv
    rcases outside with ho | ho <;> exact (ho i v h).false
  · obtain rfl : j = L.col k := unique_row _ hv hc.1
    rcases outside with ho | ho
    · obtain ⟨l,hl⟩ := hc.2.1
      exact (ho l _ (start_mem _)).not_ge hl
    · exact (ho i _ (finish_mem _)).not_ge hc.2.2.1

private theorem above {j : Fin c} {v : V} (hv : v ∈ (F.cols.paths j).verts)
    (h : pos (F.cols.paths j) v < pos (F.cols.paths j) (F.contact (L.row (first hm)) j).start) :
    v ∉ L.core F := by
  apply L.offColumn F hv (Or.inl ?_)
  intro i z hz
  by_cases he : i = first hm
  · subst i; exact lt_of_lt_of_le h (on_bounds (F.onCol ..) hz).1
  · have hi : first hm < i := Fin.mk_lt_mk.mpr (by
      have : i.val ≠ 0 := fun e ↦ he (Fin.ext e); change 0 < i.val; omega)
    exact h.trans (colPrior F (L.row.strictMono hi) (start_mem _) hz)

private theorem below {j : Fin c} {v : V} (hv : v ∈ (F.cols.paths j).verts)
    (h : pos (F.cols.paths j) (F.contact (L.row (last hm)) j).finish < pos (F.cols.paths j) v) :
    v ∉ L.core F := by
  apply L.offColumn F hv (Or.inr ?_)
  intro i z hz
  by_cases he : i = last hm
  · subst i; exact lt_of_le_of_lt (on_bounds (F.onCol ..) hz).2 h
  · have hi : i < last hm := Fin.mk_lt_mk.mpr (by
      have : i.val ≠ m-1 := fun e ↦ he (Fin.ext e); have := i.isLt; change i.val < m-1; omega)
    exact (colPrior F (L.row.strictMono hi) hz (finish_mem _)).trans h

private theorem externalRow {k : Fin r} {v : V} (hv : v ∈ (F.rows.paths k).verts)
    (h : (∀ i, k < L.row i) ∨ (∀ i, L.row i < k)) : v ∉ L.core F := by
  rintro ⟨⟨i,j⟩,hr | hc⟩
  · have he := unique_row _ hv hr.1
    rcases h with h | h
    · exact (h i).ne he
    · exact (h i).ne' he
  · have hm' := F.allCommon _ _ _ hv hc.1
    rcases h with h | h
    · obtain ⟨l,hl⟩ := hc.2.1
      exact (colPrior F (h l) hm' (start_mem _)).not_ge hl
    · exact (colPrior F (h i) (finish_mem _) hm').not_ge hc.2.2.1

private theorem core_subset_box {s i₀ j₀ : ℕ}
    (hr : ∀ i, (L.row i).val ∈ Set.Ico i₀ (i₀+2*s))
    (hc : ∀ j, (L.col j).val ∈ Set.Ico j₀ (j₀+s)) :
    L.core F ⊆ CroppedBox F s i₀ j₀ := by
  have hull {P : DirPath D} {T : Set V} {x a b : V}
      (ha : a ∈ P.verts) (hx : x ∈ P.verts) (hb : b ∈ P.verts)
      (hax : pos P a ≤ pos P x) (hxb : pos P x ≤ pos P b) (hat : a ∈ T) (hbt : b ∈ T) :
      x ∈ contactHull P T :=
    ⟨⟨_,List.idxOf_lt_length_of_mem ha⟩,⟨_,List.idxOf_lt_length_of_mem hx⟩,
      ⟨_,List.idxOf_lt_length_of_mem hb⟩,hax,hxb,by rwa [lookup ha],lookup hx,by rwa [lookup hb]⟩
  rintro x ⟨⟨i,j⟩,hh | hv⟩
  · obtain ⟨k,hk⟩ := hh.2.1
    exact Or.inl ⟨_,hr i,hull ((F.onRow ..).sublist.subset (start_mem _)) hh.1
      ((F.onRow ..).sublist.subset (finish_mem _)) hk hh.2.2.1
      ⟨_,hc k,(F.onCol ..).sublist.subset (start_mem _)⟩
      ⟨_,hc j,(F.onCol ..).sublist.subset (finish_mem _)⟩⟩
  · obtain ⟨k,hk⟩ := hv.2.1
    exact Or.inr ⟨_,hc j,hull ((F.onCol ..).sublist.subset (start_mem _)) hv.1
      ((F.onCol ..).sublist.subset (finish_mem _)) hk hv.2.2.1
      ⟨_,hr k,(F.onRow ..).sublist.subset (start_mem _)⟩
      ⟨_,hr i,(F.onRow ..).sublist.subset (finish_mem _)⟩⟩

end Window

private theorem missed {k b : ℕ} (X : Finset V) (bad : V → Finset (Fin k))
    (bound : ∀ v ∈ X, (bad v).card ≤ b) (hk : X.card*b < k) :
    ∃ i, ∀ v ∈ X, i ∉ bad v := by
  classical
  have hc := Finset.card_biUnion_le_card_mul X bad b bound
  obtain ⟨i,_,hi⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show (X.biUnion bad).card < (Finset.univ : Finset (Fin k)).card by simpa using hc.trans_lt hk)
  exact ⟨i,fun v hv h ↦ hi (Finset.mem_biUnion.mpr ⟨v,hv,h⟩)⟩

private theorem onePath {k N : ℕ} (U : Linkage D N) (f : Fin k → Fin N) (hf : Function.Injective f)
    (v : V) [DecidableEq V] :
    (Finset.univ.filter fun i ↦ v ∈ (U.paths (f i)).verts).card ≤ 1 := by
  apply Finset.card_le_one_iff.mpr
  intro i j hi hj
  exact hf (unique_row _ (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2)

private theorem cleanPath {k N : ℕ} (U : Linkage D N) (f : Fin k → Fin N) (hf : Function.Injective f)
    (X : Finset V) (hx : X.card < k) : ∃ i, (U.paths (f i)).toDirWalk.Avoids X := by
  classical
  obtain ⟨i,hi⟩ := missed X (fun v ↦ Finset.univ.filter fun i ↦ v ∈ (U.paths (f i)).verts)
    (fun v _ ↦ onePath U f hf v) (by simpa using hx)
  exact ⟨i,fun v hv hh ↦ hi v hh (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv⟩)⟩

private theorem cleanReturn [DecidableEq V] {s : ℕ} (F : AlternatingFence D r c)
    (W : Fin s → DirWalk D) (a b : Fin s → Fin c) (ia : Function.Injective a)
    (ib : Function.Injective b) (cong : CongestionAtMost W 9) (X : Finset V)
    (hx : X.card*11 < s) : ∃ i, (W i).Avoids X ∧
      (F.cols.paths (a i)).toDirWalk.Avoids X ∧ (F.cols.paths (b i)).toDirWalk.Avoids X := by
  let w (v : V) := Finset.univ.filter fun i ↦ v ∈ (W i).verts
  let c (f : Fin s → Fin _) (v : V) := Finset.univ.filter fun i ↦ v ∈ (F.cols.paths (f i)).verts
  obtain ⟨i,hi⟩ := missed X (fun v ↦ w v ∪ c a v ∪ c b v) (b := 11) (by
    intro v _
    have hw : (w v).card ≤ 9 := cong v
    have ha : (c a v).card ≤ 1 := onePath F.cols a ia v
    have hb : (c b v).card ≤ 1 := onePath F.cols b ib v
    have := Finset.card_union_le (w v) (c a v)
    have := Finset.card_union_le (w v ∪ c a v) (c b v)
    omega) hx
  refine ⟨i,?_,?_,?_⟩ <;> intro v hv hh <;> apply hi v hh
  · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv⟩))
  · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv⟩))
  · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv⟩)

private theorem avoiding_of_route {G : Digraph V} {X : Finset V} {u v : V}
    (hu : u ∉ X) (p : Route G {x | x ∉ X} u v) : WalkAvoiding G u v X := by
  obtain ⟨l,hn,hc,hs,ht⟩ := List.exists_isChain_ne_nil_of_relationReflTransGen p
  exact ⟨⟨l,hn,hc.imp fun _ _ e ↦ e.1⟩,hs,ht,hc.induction (fun x ↦ x ∉ X) _ (fun {_ _} e _ ↦ e.2) (fun _ ↦ hs ▸ hu)⟩

private theorem walkRoute {B : Digraph V} {A : Set V} (P : DirWalk D)
    (ok : ∀ u v, P.HasArc u v → u ∈ P.verts → v ∈ P.verts → B.Adj u v ∧ v ∈ A) :
    Route B A P.start P.finish := by
  have len := List.length_pos_iff.mpr P.nonempty
  let first : Fin P.verts.length := ⟨0,len⟩
  let last : Fin P.verts.length := ⟨P.verts.length-1,by omega⟩
  have h : Route B A (P.verts.get first) (P.verts.get last) := by
    apply walkInterval P (Nat.zero_le _)
    rintro ⟨k,hk⟩ ⟨l,hl⟩ _ _ he
    change k+1=l at he
    subst l
    exact ok _ _ (at_arc _ _ hl) (List.get_mem ..) (List.get_mem ..)
  simpa [first,last,DirWalk.start,DirWalk.finish,List.head_eq_getElem,List.getLast_eq_getElem] using h

namespace Window

variable [DecidableEq V] (L : Window r c m n) (F : AlternatingFence D r c) (hm : 1 < m)
variable {s : ℕ} (W : Fin s → DirWalk D) (X : Finset V)

private abbrev safeRoute := Route (L.exterior F hm (raw F W)) {v | v ∉ X}

private theorem lowerRoute {j : Fin c} {x y : V} (clean : (F.cols.paths j).toDirWalk.Avoids X)
    (hx : x ∈ (F.cols.paths j).verts) (hy : y ∈ (F.cols.paths j).verts)
    (hxy : pos (F.cols.paths j) x ≤ pos (F.cols.paths j) y)
    (hfrom : pos (F.cols.paths j) (F.contact (L.row (last hm)) j).finish ≤ pos (F.cols.paths j) x)
    (depart : x ∉ L.core F ∨ ∃ k, x = L.bottom F hm k) :
    L.safeRoute F hm W X x y := by
  apply pathInterval _ hx hy hxy
  intro u v huv hu hv hxu he _
  have hvs := L.below F hm hv (show _ < pos (F.cols.paths j) v by omega)
  refine ⟨⟨Or.inl (Or.inr ⟨j,huv⟩),?_,Or.inl hvs⟩,clean v hv⟩
  rcases lt_or_eq_of_le hxu with hl | he
  · exact Or.inl (L.below F hm hu (hfrom.trans_lt hl))
  · exact pos_inj hx hu he ▸ depart

private theorem upperRoute {j : Fin c} {x y : V} (clean : (F.cols.paths j).toDirWalk.Avoids X)
    (hx : x ∈ (F.cols.paths j).verts) (hy : y ∈ (F.cols.paths j).verts)
    (hxy : pos (F.cols.paths j) x ≤ pos (F.cols.paths j) y)
    (to_ : pos (F.cols.paths j) y ≤ pos (F.cols.paths j) (F.contact (L.row (first hm)) j).start)
    (arrive : y ∉ L.core F ∨ ∃ k, y = L.top F hm k) :
    L.safeRoute F hm W X x y := by
  apply pathInterval _ hx hy hxy
  intro u v huv hu hv _ he hvy
  have hus := L.above F hm hu (show pos (F.cols.paths j) u < _ by omega)
  refine ⟨⟨Or.inl (Or.inr ⟨j,huv⟩),Or.inl hus,?_⟩,clean v hv⟩
  rcases lt_or_eq_of_le hvy with hl | he
  · exact Or.inl (L.above F hm hv (hl.trans_le to_))
  · rw [pos_inj hv hy he]; exact arrive

private theorem rowRoute (k : Fin r) (a b : Fin c) (clean : (F.rows.paths k).toDirWalk.Avoids X)
    (side : (∀ i, k < L.row i) ∨ (∀ i, L.row i < k))
    (hp : k.val%2 = if a ≤ b then 0 else 1) :
    L.safeRoute F hm W X (F.contact k a).finish (F.contact k b).finish := by
  have mem (j : Fin c) := (F.onRow k j).sublist.subset (finish_mem _)
  apply pathInterval _ (mem a) (mem b)
  · rcases lt_trichotomy a b with h | rfl | h
    · rw [ite_eq_left h.le] at hp
      have pre := F.rowOrder k a b h
      rw [ite_eq_left hp] at pre
      exact (ordered_pos pre (mem _) (mem _) (finish_mem _) (finish_mem _)).le
    · exact le_rfl
    · rw [ite_eq_right h.not_ge] at hp
      have pre := F.rowOrder k b a h
      rw [ite_eq_right (show k.val%2 ≠ 0 by omega)] at pre
      exact (ordered_pos pre (mem _) (mem _) (finish_mem _) (finish_mem _)).le
  · intro u v huv hu hv _ _ _
    exact ⟨⟨Or.inl (Or.inl ⟨k,huv⟩),Or.inl (L.externalRow F hu side),
      Or.inl (L.externalRow F hv side)⟩,clean v hv⟩

end Window

namespace Window

variable [DecidableEq V] (L : Window r c m n) (F : AlternatingFence D r c) (hm : 1 < m)
variable {s : ℕ} (W : Fin s → DirWalk D)

/-- A clean transfer row below the rectangle connects a bottom port to an actual
column end. A clean transfer row above connects an actual start to a top port. -/
private theorem bridge {X : Finset V} (j : Fin n) (b a : Fin c) (w : Fin s)
    (start : (W w).start = (F.cols.paths b).finish)
    (finish : (W w).finish = (F.cols.paths a).start)
    (out : ∀ v ∈ (W w).verts, v ∉ L.core F) (cw : (W w).Avoids X)
    (cj : (F.cols.paths (L.col j)).toDirWalk.Avoids X)
    (cb : (F.cols.paths b).toDirWalk.Avoids X) (ca : (F.cols.paths a).toDirWalk.Avoids X)
    (low high : Fin r) (cl : (F.rows.paths low).toDirWalk.Avoids X)
    (ch : (F.rows.paths high).toDirWalk.Avoids X)
    (hl : ∀ i, L.row i < low) (hh : ∀ i, high < L.row i)
    (pl : low.val%2 = if L.col j ≤ b then 0 else 1)
    (ph : high.val%2 = if a ≤ L.col j then 0 else 1) :
    WalkAvoiding (L.exterior F hm (raw F W)) (L.bottom F hm j) (L.top F hm j) X := by
  have cm (k : Fin r) (z : Fin c) := (F.onCol k z).sublist.subset (finish_mem _)
  have botmem := cm (L.row (last hm)) (L.col j)
  have topmem := (F.onCol (L.row (first hm)) (L.col j)).sublist.subset (start_mem _)
  have lorder (z : Fin c) := colPrior F (hl (last hm)) (j := z) (finish_mem _) (finish_mem _)
  have horder (z : Fin c) := colPrior F (hh (first hm)) (j := z) (finish_mem _) (start_mem _)
  have e₁ := L.lowerRoute F hm W X cj botmem (cm low _) (lorder _).le le_rfl (Or.inr ⟨j,rfl⟩)
  have e₂ := L.rowRoute F hm W X low (L.col j) b cl (Or.inr hl) pl
  have e₃ := L.lowerRoute F hm W X cb (cm low _) (finish_mem _)
    (by rw [finish_pos]; have := List.idxOf_lt_length_of_mem (cm low b); unfold pos; omega)
    (lorder b).le (Or.inl (L.below F hm (cm low _) (lorder _)))
  have e₄ : L.safeRoute F hm W X (W w).start (W w).finish :=
    walkRoute _ fun u v huv hu hv ↦ ⟨⟨Or.inr ⟨w,huv⟩,Or.inl (out u hu),Or.inl (out v hv)⟩,cw v hv⟩
  rw [start,finish] at e₄
  have e₅ := L.upperRoute F hm W X ca (start_mem _) (cm high _) (by rw [start_pos]; omega)
    (horder a).le (Or.inl (L.above F hm (cm high _) (horder _)))
  have e₆ := L.rowRoute F hm W X high a (L.col j) ch (Or.inl hh) ph
  have e₇ := L.upperRoute F hm W X cj (cm high _) topmem (horder _).le le_rfl (Or.inr ⟨j,rfl⟩)
  exact avoiding_of_route (cj _ botmem) (e₁.trans (e₂.trans (e₃.trans (e₄.trans (e₅.trans (e₆.trans e₇))))))

/-- Both endpoint sets have distinct vertices because they lie on distinct columns. -/
private theorem port_maps {q : ℕ} {G : Digraph V} (U : Linkage G q)
    (bs : U.starts ⊆ Finset.univ.image (L.bottom F hm))
    (ts : U.ends ⊆ Finset.univ.image (L.top F hm)) :
    ∃ a b : Fin q → Fin n, Function.Injective a ∧ Function.Injective b ∧
      (∀ i, (U.paths i).start = L.bottom F hm (b i)) ∧
      (∀ i, (U.paths i).finish = L.top F hm (a i)) := by
  have pick {f : Fin q → V} {g : Fin n → V}
      (h : Finset.univ.image f ⊆ Finset.univ.image g) (i : Fin q) : ∃ j, f i = g j := by
    obtain ⟨j,_,hh⟩ := Finset.mem_image.mp (h (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
    exact ⟨j,hh.symm⟩
  choose b hb using pick bs
  choose a ha using pick ts
  refine ⟨a,b,?_,?_,hb,ha⟩
  · intro i j he
    have eq := (ha i).trans ((congrArg (L.top F hm) he).trans (ha j).symm)
    exact unique_row U (finish_mem _) (show (U.paths i).finish ∈ _ by rw [eq]; exact finish_mem _)
  · intro i j he
    have eq := (hb i).trans ((congrArg (L.bottom F hm) he).trans (hb j).symm)
    exact unique_row U (start_mem _) (show (U.paths i).start ∈ _ by rw [eq]; exact start_mem _)

end Window

/-- Among q pairs of buffer rows, a row of either specified parity survives a deletion
of fewer than q vertices. -/
private theorem cleanRow [DecidableEq V] (F : AlternatingFence D r c) {q o p : ℕ}
    (bound : o+2*q ≤ r) (even : o%2=0) (par : p < 2) (X : Finset V) (hx : X.card < q) :
    ∃ k : Fin r, o ≤ k.val ∧ k.val < o+2*q ∧ k.val%2=p ∧ (F.rows.paths k).toDirWalk.Avoids X := by
  let f (i : Fin q) : Fin r := ⟨o+2*i.val+p,by have := i.isLt; omega⟩
  have inj : Function.Injective f := by
    intro i j he
    apply Fin.ext
    have eq := congrArg Fin.val he
    change o+2*i.val+p = o+2*j.val+p at eq
    omega
  obtain ⟨i,hi⟩ := cleanPath F.rows f inj X hx
  have := i.isLt
  exact ⟨f i,by dsimp [f]; omega,by dsimp [f]; omega,by dsimp [f]; omega,hi⟩

private theorem interior_mem (W : DirWalk D) {x : V} (hx : x ∈ W.verts)
    (hs : x ≠ W.start) (he : x ≠ W.finish) : x ∈ W.verts.tail.dropLast := by
  obtain ⟨l,hn,hc⟩ := W
  cases l with
  | nil => exact (hn rfl).elim
  | cons a l =>
    have hl := (List.mem_cons.mp hx).resolve_left hs
    apply List.mem_dropLast_of_mem_of_ne_getLast hl
    change x ≠ (a :: l).getLast hn at he
    rwa [List.getLast_cons (List.ne_nil_of_mem hl)] at he

private theorem grid_loopless (t : ℕ) (x : Fin t × Fin (2*t)) :
    ¬ (CylindricalGrid t).Adj x x := by
  rintro (⟨_,he⟩ | ⟨_,⟨_,he⟩ | ⟨_,he⟩⟩)
  · have := x.2.isLt
    by_cases h : x.2.val+1 < 2*t
    · rw [Nat.mod_eq_of_lt h] at he; omega
    · rw [show x.2.val+1 = 2*t by omega,Nat.mod_self] at he; omega
  · omega
  · omega

private def returnCount (t : ℕ) := (t-1)*(2*t-1)+1
private def middleHeight (t : ℕ) := 10*t+2
private def fenceSize (t : ℕ) := 11*returnCount t + middleHeight t + 4

/-- Use a smaller protected rectangle inside the supplied square. After fewer than
q deletions, at most eleven return indices per deleted vertex lose their walk, their
bottom column, or their top column. A clean walk and two clean transfer rows establish
the exterior set-Menger condition between actual contact endpoints of the rectangle. -/
private theorem close [Fintype V] [DecidableEq V] {t : ℕ} (ht : 1 ≤ t)
    (F : AlternatingFence D r c) (i₀ j₀ : ℕ) (par : i₀%2=0)
    (room : i₀+2*fenceSize t ≤ r) (width : j₀+fenceSize t ≤ c)
    (W : Fin (fenceSize t) → DirWalk D)
    (endpoints : ∀ i, (W i).start ∈ F.cols.ends ∧ (W i).finish ∈ F.cols.starts)
    (ib : Function.Injective fun i ↦ (W i).start) (ia : Function.Injective fun i ↦ (W i).finish)
    (cong : CongestionAtMost W 9)
    (avoid : (∀ i, ∀ x ∈ (W i).verts.tail.dropLast, ¬ F.UsesVertex x) ∨
      (∀ i, ∀ x ∈ (W i).verts, x ∉ CroppedBox F (fenceSize t) i₀ j₀)) :
    HasButterflyMinor (F.withReturns W) (CylindricalGrid t) := by
  let q := returnCount t
  let m := middleHeight t
  have hq : 1 ≤ q := Nat.le_add_left _ _
  have hm : 1 < m := by dsimp [m,middleHeight]; omega
  have size : fenceSize t = 11*q+m+4 := rfl
  let L : Window r c m q := {
    row := shiftEmb (i₀+2*q) (by omega)
    col := shiftEmb j₀ (by omega)
    parity := by intro i; change (i₀+2*q+i.val)%2=i.val%2; omega }
  have row (i : Fin m) : (L.row i).val = i₀+2*q+i.val := rfl
  have col (j : Fin q) : (L.col j).val = j₀+j.val := rfl
  have sub := L.core_subset_box F (s := fenceSize t) (i₀ := i₀) (j₀ := j₀)
    (by intro i; change i₀ ≤ (L.row i).val ∧ (L.row i).val < i₀+2*fenceSize t
        rw [row]; have := i.isLt; omega)
    (by intro j; change j₀ ≤ (L.col j).val ∧ (L.col j).val < j₀+fenceSize t
        rw [col]; have := j.isLt; omega)
  have sup : L.core F ⊆ {v | F.UsesVertex v} := by
    rintro v ⟨ij,hh | hv⟩
    · exact Or.inl ⟨_,hh.1⟩
    · exact Or.inr ⟨_,hv.1⟩
  have chooseB (i) : ∃ j, (W i).start = (F.cols.paths j).finish := by
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp (endpoints i).1
    exact ⟨j,hj.symm⟩
  have chooseA (i) : ∃ j, (W i).finish = (F.cols.paths j).start := by
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp (endpoints i).2
    exact ⟨j,hj.symm⟩
  choose b hb using chooseB
  choose a ha using chooseA
  have ib' : Function.Injective b := fun i j h ↦ ib ((hb i).trans ((h ▸ hb j).symm))
  have ia' : Function.Injective a := fun i j h ↦ ia ((ha i).trans ((h ▸ ha j).symm))
  let B := Finset.univ.image (L.bottom F hm)
  let T := Finset.univ.image (L.top F hm)
  obtain ⟨U,ubs,uts⟩ := (setMenger (L.exterior F hm (raw F W)) B T q).2 (by
    intro X hx
    obtain ⟨j,cj⟩ := cleanPath F.cols L.col L.col.injective X hx
    obtain ⟨w,cw,ca,cb⟩ := cleanReturn F W a b ia' ib' cong X (by omega)
    let pl := if L.col j ≤ b w then 0 else 1
    let ph := if a w ≤ L.col j then 0 else 1
    obtain ⟨high,_,hhi,highpar,ch⟩ := cleanRow F (o := i₀) (p := ph) (by omega) par
      (by dsimp [ph]; split <;> decide) X hx
    obtain ⟨low,hlo,_,lowpar,cl⟩ := cleanRow F (o := i₀+2*q+m) (p := pl) (by omega)
      (by dsimp [m,middleHeight]; omega) (by dsimp [pl]; split <;> decide) X hx
    have hl (i : Fin m) : L.row i < low := Fin.mk_lt_mk.mpr (by have := i.isLt; omega)
    have hh (i : Fin m) : high < L.row i := Fin.mk_lt_mk.mpr (by omega)
    refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ j),
      _, Finset.mem_image_of_mem _ (Finset.mem_univ j),
      L.bridge F hm W j (b w) (a w) w (hb w) (ha w) ?_ cw cj cb ca low high cl ch hl hh lowpar highpar⟩
    intro v hv
    rcases avoid with clean | clean
    · by_cases hs : v = (W w).start
      · rw [hs,hb]
        apply L.below F hm (finish_mem _)
        have lead := Window.colPrior F (hl (Window.last hm)) (j := b w) (finish_mem _) (finish_mem _)
        apply lt_of_lt_of_le lead
        rw [finish_pos]
        have bound := List.idxOf_lt_length_of_mem ((F.onCol low (b w)).sublist.subset (finish_mem _))
        unfold pos; omega
      by_cases he : v = (W w).finish
      · rw [he,ha]
        apply L.above F hm (start_mem _)
        have lead := Window.colPrior F (hh (Window.first hm)) (j := a w) (finish_mem _) (start_mem _)
        exact lt_of_le_of_lt (by rw [start_pos]; exact Nat.zero_le _) lead
      exact fun h ↦ clean w v (interior_mem _ hv hs he) (sup h)
    · exact fun h ↦ clean w v hv (sub h))
  obtain ⟨tops,bots,it,ibot,starts,ends⟩ := L.port_maps F hm U ubs uts
  obtain ⟨M⟩ := L.boardOfLinkage F hm W U tops bots starts ends
  obtain ⟨N⟩ := boardModel ht (le_refl (middleHeight t))
    (by dsimp [middleHeight]; omega)
    (fun x y ↦ ∃ i, bots i=x ∧ tops i=y) tops bots it ibot (fun i ↦ ⟨i,rfl,rfl⟩)
    (Nat.lt_succ_self _)
  exact (M.comp N).hasButterflyMinor (grid_loopless t)

end GroupOptimization.FenceClosure
