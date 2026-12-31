import GeneralDeltaIP.FlowGlue.Shore

/-! # Conservation on a shore of a gadget with no crossing flip -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Tables.Glue

open Finset Matrix GroupSFM GroupSFM.Machine FlowPrivate Terminals ResiduePatterns
open FlowScalar Cone Terrain.Sorted.Farm
open scoped Classical

variable {n s : ℕ} {G : Type} [AddCommGroup G]
    {A : Fin s → Path n} {T : Fin s → Menu G} {D : Fin s → Gadget}
variable {r : ℕ} {x y : Pick T} {u v : E D → ℤ} {d : Fin n → ℤ}

private theorem test_net (D : Gadget) (z : Fin D.m → ℤ) (f : Fin (3+D.n) → ℤ)
    (hz : D.Allowed z) :
    ∑ k : Fin 3, f (k.castAdd D.n) * (D.key z k - D.base k) =
      ∑ j, (f (D.head j) - f (D.tail j)) * z j := by
  have eq : ∑ k, f k * net D.tail D.head z k =
      ∑ j, (f (D.head j) - f (D.tail j)) * z j := by
    simp only [net,Finset.mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun j _ ↦ ?_
    simp [inc,FlowScalar.unit,sub_mul,mul_sub,ite_mul,mul_ite,sum_sub_distrib]
  rw [Fin.sum_univ_add] at eq
  simpa [hz.2,Gadget.key] using eq

variable {S : Finset (V n D)} {p : Setup A D} {i : Fin s}

def quiet (p : Setup A D) (u v : E D → ℤ) (S : Finset (V n D)) (i : Fin s) :=
  ∀ j, crosses S (Moves.orient p.graph u (addr D i j)) → part v i j = part u i j

theorem quiet.flip (z : quiet p u v S i) : quiet p u v Sᶜ i := by
  intro j hj
  exact z j (by simp only [crosses,mem_compl] at *; tauto)

omit [AddCommGroup G] in
theorem quiet.many (hu : Realizes D T u x) (hv : Realizes D T v y)
    (z : quiet p u v S i) (h : touches A T x y (project S) i) :
    2 ≤ (univ.filter fun k ↦ (place A D i k).1 ∈ S).card := by
  let f (k : Fin (3+(D i).n)) : ℤ := if (slot A D i k).1 ∈ S then 1 else 0
  have eq : ∑ j, (f ((D i).head j) - f ((D i).tail j)) * part v i j =
      ∑ j, (f ((D i).head j) - f ((D i).tail j)) * part u i j := by
    refine sum_congr rfl fun j _ ↦ ?_
    by_cases b : (slot A D i ((D i).head j)).1 ∈ S ↔ (slot A D i ((D i).tail j)).1 ∈ S
    · simp [f,b]
    have cross : crosses S (Moves.orient p.graph u (addr D i j)) := by
      by_cases e : u (addr D i j) = 0 <;>
        simp [crosses,Moves.orient,e,Setup.localArc,Moves.reverse,b]
      exact fun e ↦ b e.symm
    rw [z j cross]
  rw [← test_net _ _ _ (hv i).1,← test_net _ _ _ (hu i).1,(hv i).2,(hu i).2] at eq
  simp only [f,first,ite_mul,one_mul,zero_mul,← sum_filter] at eq
  obtain ⟨k,w,a,e,m,b⟩ := h
  let J := univ.filter fun j ↦ (place A D i j).1 ∈ S
  have mem : k ∈ J := mem_filter.mpr ⟨mem_univ _,by simpa [place,e] using mem_project.mp m⟩
  by_contra! small
  have one : J = {k} := eq_singleton_iff_unique_mem.mpr
    ⟨mem,fun _ hi ↦ card_le_one.mp (show J.card ≤ 1 from Nat.le_of_lt_succ small) _ hi _ mem⟩
  dsimp [J] at one
  rw [one,sum_singleton,sum_singleton] at eq
  omega

omit [AddCommGroup G] in
theorem quiet.unsplit (hu : Realizes D T u x) (hv : Realizes D T v y)
    (z : quiet p u v S i) : i ∉ splitTables A T x y (project S) := by
  intro bad
  obtain ⟨l,r⟩ := (mem_filter.mp bad).2
  rw [← project_compl] at r
  have left := z.many hu hv l
  have right := z.flip.many hu hv r
  simp only [mem_compl] at right
  have eq := card_filter_add_card_filter_not (s := univ) (fun k ↦ (place A D i k).1 ∈ S)
  simp only [card_univ,Fintype.card_fin] at eq
  omega

omit [AddCommGroup G] in
theorem split_bound (p : Setup A D) (hu : Realizes D T u x) (hv : Realizes D T v y)
    (S : Finset (V n D)) :
    ((splitTables A T x y (project S)).card : ℤ) ≤
      load (Moves.orient p.graph u) (Moves.toggle u v) S := by
  let F := splitTables A T x y (project S)
  let c (e) := if crosses S (Moves.orient p.graph u e) then Moves.toggle u v e else 0
  have ge (e) : 0 ≤ c e := by
    have := Moves.toggle_bits u v hv.binary e
    unfold c
    split <;> omega
  rw [load,edges D]
  have value : (F.card:ℤ) = ∑ i, if i ∈ F then (1:ℤ) else 0 := by simp
  rw [value]
  refine sum_le_sum fun i _ ↦ ?_
  split
  · rename_i hi
    have ne : ¬ quiet p u v S i := fun z ↦ z.unsplit hu hv hi
    unfold quiet at ne
    push Not at ne
    obtain ⟨j,b,neq⟩ := ne
    have one : 1 ≤ c (addr D i j) := by
      unfold part at neq
      have := hu.binary (addr D i j)
      have := hv.binary (addr D i j)
      unfold c
      rw [ite_eq_left b]
      unfold Moves.toggle
      split <;> omega
    exact one.trans (single_le_sum (f := fun j ↦ c (addr D i j)) (fun _ _ ↦ ge _) (mem_univ j))
  exact sum_nonneg fun j _ ↦ ge _

end GroupOptimization.GeneralDeltaIP.Flow.Tables.Glue
