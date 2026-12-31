import GeneralDeltaIP.FlowEqualityGeometry.Prefix

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Equality.Geometry

open Finset GainGraphs DirectedPaths
open scoped Classical

variable {V I G : Type} [AddCommGroup G] {f : I → Dart V} {γ : I → G}
    {R X : Finset V} {x y z : State V} {a b : G} {A B : Set V} {E F : Set I}
    {w h p l t n : ℕ}

variable {s r c : ℕ} {wrap : Bool}

theorem fiber {C : Type} [Fintype C] (f : Fin s → C) (sz : Fintype.card C * n < s) :
    ∃ e : Fin n ↪o Fin s, ∀ i j, f (e i) = f (e j) := by
  obtain ⟨z,_,many⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to (f := f)
    (s := univ) (t := univ) (fun _ _ ↦ mem_univ _) (n := n)
    (by simpa using sz)
  obtain ⟨S,sub,card⟩ := exists_subset_card_eq many.le
  exact ⟨S.orderEmbOfFin card,fun i j ↦
    (mem_filter.mp (sub (S.orderEmbOfFin_mem card i))).2.trans
      (mem_filter.mp (sub (S.orderEmbOfFin_mem card j))).2.symm⟩

def span (h r c : ℕ) := let u := h*r+1; u+(h*(h*(h*h)))^u*c+1

def pre (i : Fin s) : Fin (2*s) := ⟨2*i.val,by omega⟩
def post (i : Fin s) : Fin (2*s) := ⟨2*i.val+1,by omega⟩

abbrev Ink (G : Type) := G × G × G × G

omit [AddCommGroup G] in
theorem rectangle [Fintype G] (bound : Fintype.card G ≤ h) (size : span h r c ≤ s)
    (rc : 0 < c) (color : Fin s → Fin s → Ink G) :
    ∃ (a : Fin r ↪o Fin s) (b : Fin c ↪o Fin s),
      (∀ i j k, color (a i) (b j) = color (a i) (b k)) ∧
      (∀ i k j, (color (a i) (b j)).1 = (color (a k) (b j)).1) := by
  let u := h*r+1
  have sz : u+(h*(h*(h*h)))^u*c+1 ≤ s := size
  have us : u ≤ s := by omega
  let t := Fin.castLEOrderEmb us
  let col (j : Fin s) (i : Fin u) := color (t i) j
  have ncol : Fintype.card (Fin u → Ink G)*c < s := by
    rw [Fintype.card_fun,Fintype.card_fin]
    have less : Fintype.card (Ink G) ≤ h*(h*(h*h)) := by
      simp only [Ink,Fintype.card_prod]
      exact Nat.mul_le_mul bound (Nat.mul_le_mul bound (Nat.mul_le_mul bound bound))
    exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left less u)).trans_lt (by omega)
  obtain ⟨b,same⟩ := fiber col ncol
  let j₀ := b ⟨0,rc⟩
  obtain ⟨a,eq⟩ := fiber (fun i ↦ (color (t i) j₀).1)
    (show Fintype.card G*r < u from Nat.lt_succ_of_le (Nat.mul_le_mul_right _ bound))
  refine ⟨a.trans t,b,fun i j k ↦ congrFun (same j k) (a i),fun i k j ↦ ?_⟩
  exact (congrArg Prod.fst (congrFun (same j ⟨0,rc⟩) (a i))).trans
    ((eq i k).trans (congrArg Prod.fst (congrFun (same ⟨0,rc⟩ j) (a k))))

def slice (R : Finset V) (row col : V → ℕ) (a b j k : ℕ) :=
  {v | v ∈ R ∧ a < row v ∧ row v ≤ b ∧ min j k ≤ col v ∧ col v ≤ max j k}

namespace Deck

variable (M : Deck f γ R l s wrap)

theorem shade [Fintype G] (bound : Fintype.card G ≤ h) (size : span h r c ≤ s)
    (rc : 0 < c) :
    ∃ (a : Fin r ↪o Fin s) (b : Fin c ↪o Fin s),
      ∀ i u : Fin r, i < u → ∀ j k : Fin c,
      Track f γ (slice R M.row M.col (post (a i)).val (post (a u)).val (b j).val (b k).val)
        (M.root (post (a i),b j)) (M.root (post (a u),b k)) 0 := by
  choose z vertical using M.vertical
  choose x right using fun i ↦ M.right (pre i) (by simp [pre])
  choose y left using fun i ↦ M.left (post i) (by simp [post])
  let ink i j : Ink G := (z j (post i),z j (pre i),x i j,y i j)
  obtain ⟨a,b,cols,rows⟩ := rectangle bound size rc ink
  refine ⟨a,b,fun i u lt j k ↦ ?_⟩
  have small : post (a i) < pre (a u) := by
    have := a.strictMono lt
    simp only [Fin.lt_def,post,pre] at *; omega
  have before : pre (a u) < post (a u) := by exact Nat.lt_succ_self _
  have up := small.trans before
  have low : (post (a i)).val < (pre (a u)).val := small
  have hi : (pre (a u)).val < (post (a u)).val := before
  have root : M.row (M.root (post (a i),b j)).1 = (post (a i)).val := M.row_root _
  have sx : M.col (M.root (post (a i),b j)).1 = (b j).val := M.col_root _
  have row : z (b j) (post (a i)) = z (b j) (post (a u)) := rows i u j
  have col := cols u j k
  simp only [ink,Prod.mk.injEq] at col
  rcases lt_trichotomy j k with lt|eq|gt
  · have smaller : (b j).val < (b k).val := b.strictMono lt
    have t := vertical (b j) _ _ small
    have q := right (a u) _ _ (b.strictMono lt)
    have z₁ := vertical (b k) _ _ before
    have join := t.trans q (C := {v | v ∈ R ∧ (post (a i)).val < M.row v ∧
        M.row v ≤ (pre (a u)).val ∧ (b j).val ≤ M.col v ∧ M.col v ≤ (b k).val}) (by
      rintro v (rfl|⟨_,_,_,eq⟩) ⟨_,_,h,_⟩ <;> omega)
      (by rintro v ⟨r,l,h,t⟩; exact ⟨r,l,h,by omega,by omega⟩)
      (by rintro v ⟨r,m,l,h⟩; exact ⟨r,by omega,by omega,l.le,h⟩)
    have eq : z (b j) (pre (a u)) - z (b j) (post (a i)) +
        (x (a u) (b k)-x (a u) (b j)) + (z (b k) (post (a u))-z (b k) (pre (a u))) = 0 := by
      rw [row,col.1,col.2.1,col.2.2.1]; abel
    rw [← eq]
    refine join.trans z₁ ?_ ?_ ?_
    · rintro v (rfl|⟨_,_,_,_⟩) ⟨_,_,_⟩ <;> omega
    · rintro v ⟨r,l,h,t,g⟩; exact ⟨r,l,by omega,by omega,by omega⟩
    rintro v ⟨r,l,h,t⟩; exact ⟨r,by omega,h,by omega,by omega⟩
  · subst k
    have t := vertical (b j) _ _ up
    rw [row,sub_self] at t
    exact t.mono (by rintro v ⟨r,l,h,t⟩; exact ⟨r,l,h,by omega,by omega⟩)
  · have t := vertical (b j) _ _ up
    have q := left (a u) _ _ (b.strictMono gt)
    have eq : z (b j) (post (a u))-z (b j) (post (a i)) +
        (y (a u) (b k)-y (a u) (b j)) = 0 := by rw [row,col.2.2.2]; abel
    rw [← eq]
    refine t.trans q ?_ ?_ ?_
    · rintro v (rfl|⟨_,_,_,eq⟩) ⟨_,_,_,h⟩ <;> omega
    · rintro v ⟨r,l,h,t⟩; exact ⟨r,l,h,by omega,by omega⟩
    rintro v ⟨r,m,l,h⟩; exact ⟨r,by omega,by omega,by omega,by omega⟩

end Deck

end GroupOptimization.GeneralDeltaIP.Flow.Equality.Geometry
