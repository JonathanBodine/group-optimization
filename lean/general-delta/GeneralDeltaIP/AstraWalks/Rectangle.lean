import GeneralDeltaIP.AstraWalks.Strips

/-! # Extracting edge-disjoint words from a uniform rectangle of contacts -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Trails
open GeneralDeltaIP.Flow Finset
open scoped Classical

variable {V I U E : Type} {f : I → Dart V} {g : E → Dart U} {a b q : ℕ}


theorem orderBy {J : Type} [Fintype J] {m : ℕ} (size : Fintype.card J = m)
    (z : J → ℕ) (inj : Function.Injective z) : ∃ r : Fin m → J, StrictMono (z ∘ r) := by
  let F := univ.image z
  have n : F.card = m := (card_image_of_injective _ inj).trans (card_univ.trans size)
  choose r _ h using fun i ↦ mem_image.mp (F.orderEmbOfFin_mem n i)
  exact ⟨r,fun i j lt ↦ by simpa only [Function.comp_apply,h] using (F.orderEmbOfFin n).strictMono lt⟩

theorem increasing {m : ℕ} (X : Fin m → Finset ℕ) (ne : ∀ i, (X i).Nonempty)
    (a : ∀ i, Interval (X i)) (d : Pairwise fun i j ↦ Disjoint (X i) (X j)) :
    ∃ p : Fin m → Fin m, ∀ i j, i < j → Before (X (p i)) (X (p j)) := by
  choose z hz using ne
  have inj : Function.Injective z := by
    intro i j e
    by_contra n
    exact disjoint_left.mp (d n) (hz i) (e.symm ▸ hz j)
  obtain ⟨p,h⟩ := orderBy (Fintype.card_fin m) z inj
  exact ⟨p,fun i j lt ↦ (a _).order (a _) (d (fun e ↦
    (h lt).ne (congrArg z e))) (hz _) (hz _) (h lt)⟩

theorem orient_comm (r : Bool) (x y : State V) : x = orient r y ↔ y = orient r x := by
  cases r
  · exact eq_comm
  constructor <;> intro h <;> simp [h,orient,twin]

namespace Tour

variable {S : Finset I} {T : Tour f S}

def Touch (T : Tour f S) (r : Bool) (A B : Finset ℕ) :=
  ∃ i ∈ A, ∃ j ∈ B, T.x i = orient r (T.x j)

theorem Touch.symm {r : Bool} {A B : Finset ℕ} (h : T.Touch r A B) : T.Touch r B A := by
  obtain ⟨i,u,j,v,l⟩ := h
  exact ⟨j,v,i,u,(orient_comm ..).mp l⟩

private theorem corners {A B C D : Finset ℕ} (r : Bool)
    (h₁ : T.Touch r A C) (h₂ : T.Touch r B D) (h₃ : T.Touch r A D) (h₄ : T.Touch r B C) :
    ∃ i ∈ A, ∃ j ∈ B, ∃ k ∈ C, ∃ l ∈ D,
      T.x i = T.x l ∧ T.x j = T.x k ∨ T.x i = mate (T.x k) ∧ T.x j = mate (T.x l) := by
  cases r
  · obtain ⟨i,a,l,d,u⟩ := h₃
    obtain ⟨j,b,k,c,v⟩ := h₄
    exact ⟨i,a,j,b,k,c,l,d,.inl ⟨u,v⟩⟩
  obtain ⟨i,a,k,c,u⟩ := h₁
  obtain ⟨j,b,l,d,v⟩ := h₂
  exact ⟨i,a,j,b,k,c,l,d,.inr ⟨u,v⟩⟩

theorem rectangle (w : FewWords f a) (r : Bool)
    (X Y : Fin (2*(a+1)) → Finset ℕ)
    (x : ∀ i, Interval (X i)) (y : ∀ i, Interval (Y i))
    (dx : Pairwise fun i j ↦ Disjoint (X i) (X j))
    (dy : Pairwise fun i j ↦ Disjoint (Y i) (Y j))
    (sy : ∀ i, Y i ⊆ range S.card)
    (lt : ∀ i j, Before (X i) (Y j)) (touch : ∀ i j, T.Touch r (X i) (Y j)) : False := by
  obtain ⟨p,px⟩ := increasing X (fun i ↦ (touch i 0).imp fun _ h ↦ h.1) x dx
  obtain ⟨q,qy⟩ := increasing Y (fun j ↦ (touch 0 j).symm.imp fun _ h ↦ h.1) y dy
  let u (i : Fin (a+1)) : Fin (2*(a+1)) := ⟨2*i.val,by omega⟩
  let v (i : Fin (a+1)) : Fin (2*(a+1)) := ⟨2*i.val+1,by omega⟩
  have uv (i) : u i < v i := Nat.lt_succ_self _
  have vu {i j} (h : i < j) : v i < u j := by
    change 2*i.val+1 < 2*j.val
    omega
  choose i hi j hj k hk l hl c using fun m ↦ corners r
    (touch (p (u m)) (q (u m))) (touch (p (v m)) (q (v m)))
    (touch (p (u m)) (q (v m))) (touch (p (v m)) (q (u m)))
  have ij (m) := px _ _ (uv m) _ (hi m) _ (hj m)
  have kl (m) := qy _ _ (uv m) _ (hk m) _ (hl m)
  have jk (m n) := lt _ _ _ (hj m) _ (hk n)
  have last (m) := (mem_range.mp (sy _ (hl m))).le
  have mid (m) := (jk m m).le.trans ((kl m).le.trans (last m))
  let Z m := T.slab (i m) (j m) ∪ T.slab (k m) (l m)
  have good (m) : Word f (Z m) := T.linked (ij m) (kl m) (mid m) (last m)
    (T.slab_disjoint (jk m m).le (last m) (mid m)) (c m)
  have dis {m n} (h : m < n) : Disjoint (Z m) (Z n) := by
    have a := px _ _ (vu h) _ (hj m) _ (hi n)
    have b := qy _ _ (vu h) _ (hl m) _ (hk n)
    exact disjoint_union_left.mpr ⟨disjoint_union_right.mpr
      ⟨T.slab_disjoint a.le (mid n) (mid m),T.slab_disjoint (jk m n).le (last n) (mid m)⟩,
      disjoint_union_right.mpr ⟨(T.slab_disjoint (jk n m).le (last m) (mid n)).symm,
        T.slab_disjoint b.le (last n) (last m)⟩⟩
  have small := w Z good (fun _ _ ne ↦ (lt_or_gt_of_ne ne).elim dis fun h ↦ (dis h).symm)
  simp at small

end Tour
end GroupOptimization.GeneralDeltaIP.AstraWalks.Trails
