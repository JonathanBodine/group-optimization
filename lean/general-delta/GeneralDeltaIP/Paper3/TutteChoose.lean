import GeneralDeltaIP.Paper3.TuttePivot

/-!
# Selecting two columns redundant for the connectivity of the rows
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

namespace Tutte

open Binary Relations Function Matrix
open Module (finrank)
open scoped Classical


variable {I J K : Type} {A T : Matrix I J ℤ} {B : Matrix I J (ZMod 2)}
    {a b x y : I} {e f c d : J}

open Polyhedra

private theorem realize {V : Type} [Fintype V] {n : ℕ} (e : Fin n ≃ V)
    (x : V → ZMod 2) (h : Nat.card (support x) ≤ 2) :
    ∃ a b : Fin (n+1), ∀ j : Fin n,
      (((if b = j.succ then 1 else 0) - (if a = j.succ then 1 else 0) : ℤ) : ZMod 2) =
        x (e j) := by
  rw [Nat.card_coe_set_eq] at h
  have read (j) : x j = if j ∈ support x then 1 else 0 := by
    have binary : ∀ t : ZMod 2, t ≠ 0 → t = 1 := by decide
    by_cases hz : x j = 0
    · simp [support,hz]
    simp [support,binary _ hz]
  have one : (-1 : ZMod 2) = 1 := by decide
  interval_cases hcard : (support x).ncard
  · refine ⟨0,0,fun j ↦ ?_⟩
    rw [read, ((Set.ncard_eq_zero).mp hcard)]
    simp
  · obtain ⟨u,hu⟩ := Set.ncard_eq_one.mp hcard
    refine ⟨0,(e.symm u).succ,fun j ↦ ?_⟩
    rw [read,hu]
    simp [Ne.symm (Fin.succ_ne_zero j),Equiv.symm_apply_eq]
    rw [show u = e j ↔ e j = u from eq_comm]
  obtain ⟨u,v,ne,hu⟩ := Set.ncard_eq_two.mp hcard
  refine ⟨(e.symm v).succ,(e.symm u).succ,fun j ↦ ?_⟩
  rw [read,hu]
  by_cases a : u = e j
  · have b : v ≠ e j := by rw [← a]; exact ne.symm
    simp [Equiv.symm_apply_eq,a,b]
  by_cases b : v = e j
  · simp [Equiv.symm_apply_eq,a,b,one]
  simp [Equiv.symm_apply_eq,a,b,Ne.symm a,Ne.symm b]


theorem sparse_columns [Fintype I] [Fintype J]
    (small : ∀ j, (support (B.col j)).ncard ≤ 2) : Signable B := by
  let e := (Fintype.equivFin I).symm
  let t := Fintype.equivFin J
  choose a b arc using fun i ↦ realize e (B.col i) (by
    rw [Nat.card_coe_set_eq]; exact small i)
  let G : Digraph (Fintype.card I + 1) (Fintype.card J) := ⟨a ∘ t.symm,b ∘ t.symm⟩
  refine ⟨_,(incidence_tu G).submatrix (Fin.succ ∘ e.symm) t,?_⟩
  ext i j
  simp only [G,red_apply,Digraph.incidence,submatrix_apply,Function.comp_apply,Equiv.symm_apply_apply]
  simpa using arc j (e.symm i)

def Fixed (B : Matrix I J (ZMod 2)) (S : Set J) (p : Bits I) :=
  ∀ j ∈ S, ∀ i, B i j ≠ 0 → ∀ l, B l j ≠ 0 → p i = p l

def colors (B : Matrix I J (ZMod 2)) (S : Set J) : Space I where
  carrier := {p | Fixed B S p}
  zero_mem' := fun _ _ _ _ _ _ ↦ rfl
  add_mem' := by
    intro p q h g j s i u l v
    exact congrArg₂ (· + ·) (h j s i u l v) (g j s i u l v)
  smul_mem' := by
    intro r p h j s i u l v
    exact congrArg (r • ·) (h j s i u l v)

def Controls (B : Matrix I J (ZMod 2)) (D : Set J) :=
  ∀ p, Fixed B D p → Fixed B Set.univ p

def ordinary (e f : J) := {j | j ≠ e ∧ j ≠ f}

theorem increase [Fintype I] [Fintype J] (B : Matrix I J (ZMod 2)) (S : Set J) :
    ∃ D, Controls B D ∧
      D.ncard + finrank (ZMod 2) (colors B D) ≤ S.ncard + finrank (ZMod 2) (colors B S) := by
  by_cases done : Controls B S
  · exact ⟨S,done,le_rfl⟩
  unfold Controls at done
  push Not at done
  obtain ⟨p,ok,bad⟩ := done
  unfold Fixed at bad
  push Not at bad
  obtain ⟨j,_,i,nz,l,live,ne⟩ := bad
  have off : j ∉ S := fun jin ↦ ne (ok j jin i nz l live)
  have less : colors B (insert j S) < colors B S := by
    refine lt_of_le_not_ge (fun _ h j' m ↦ h j' (Set.mem_insert_of_mem _ m)) ?_
    intro h
    exact ne (h (show p ∈ colors B S from ok) _ (Set.mem_insert _ _) i nz l live)
  have lt := Submodule.finrank_lt_finrank_of_lt less
  obtain ⟨D,h,bound⟩ := increase B (insert j S)
  rw [Set.ncard_insert_of_notMem off] at bound
  exact ⟨D,h,by omega⟩
termination_by finrank (ZMod 2) (colors B S)
decreasing_by exact lt

theorem one_large [Fintype I] (h : 2 < (support (B.col c)).ncard) :
    finrank (ZMod 2) (colors B {c}) + 2 ≤ Fintype.card I := by
  let S := support (B.col c)
  have many : ¬ S.Subsingleton := fun u ↦ (by
    have hi : S.ncard ≤ 1 := Set.ncard_le_one_iff_subsingleton.mpr u
    change 2 < S.ncard at h
    omega)
  obtain ⟨i,hi,j,hj,ne⟩ := Set.not_subsingleton_iff.mp many
  obtain ⟨l,hl,off⟩ := Set.not_subset.mp (show ¬ S ⊆ {i,j} from by
    intro sub
    have le := Set.ncard_le_ncard sub
    rw [Set.ncard_pair ne] at le
    exact h.not_ge le)
  let Q : Space I := LinearMap.ker ((LinearMap.proj i : Bits I →ₗ[ZMod 2] ZMod 2) - LinearMap.proj j)
  have iff (p : Bits I) : p ∈ Q ↔ p i = p j := by simp [Q,sub_eq_zero]
  have high : Q < ⊤ := by
    apply lt_top_iff_ne_top.mpr
    intro eq
    have hx := (iff (Pi.single i 1)).mp (eq.symm ▸ Submodule.mem_top)
    simp [ne.symm] at hx
  have low : colors B {c} < Q := by
    refine lt_of_le_not_ge (fun p hp ↦ (iff p).mpr (hp c rfl i hi j hj)) ?_
    intro le
    have nil : i ≠ l := fun eq ↦ off (.inl eq.symm)
    have njl : j ≠ l := fun eq ↦ off (.inr eq.symm)
    have hp := le ((iff (Pi.single l 1)).mpr (by simp [nil,njl]))
    have eq := hp c rfl i hi l hl
    simp [nil] at eq
  have u := Submodule.finrank_lt_finrank_of_lt high
  have v := Submodule.finrank_lt_finrank_of_lt low
  rw [finrank_top,Module.finrank_pi] at u
  omega

theorem choose_pair [Fintype I] [Fintype J] (wide : Fintype.card I ≤ Fintype.card J)
    (bad : ¬ Signable B) : ∃ e f, e ≠ f ∧ Controls B (ordinary e f) := by
  have large := mt sparse_columns bad
  push Not at large
  obtain ⟨c,h⟩ := large
  obtain ⟨D,control,bound⟩ := increase B {c}
  rw [Set.ncard_singleton] at bound
  have lim := one_large h
  have pos : 0 < finrank (ZMod 2) (colors B D) := by
    rw [← show finrank (ZMod 2) (⊥ : Space I) = 0 by simp]
    apply Submodule.finrank_lt_finrank_of_lt
    apply bot_lt_iff_ne_bot.mpr
    intro eq
    have one : (1 : Bits I) ∈ colors B D := fun _ _ _ _ _ _ ↦ rfl
    rw [eq,Submodule.mem_bot] at one
    obtain ⟨i,_⟩ := (Set.ncard_pos (Set.toFinite _)).mp (show 0 < (support (B.col c)).ncard by omega)
    exact one_ne_zero (show (1 : ZMod 2) = 0 from congrFun one i)
  have many : ¬ (Dᶜ).Subsingleton := by
    intro sub
    have := Set.ncard_le_one_iff_subsingleton.mpr sub
    have total := Set.ncard_add_ncard_compl D
    rw [Nat.card_eq_fintype_card] at total
    omega
  obtain ⟨e,he,f,hf,ne⟩ := Set.not_subsingleton_iff.mp many
  exact ⟨e,f,ne,fun p hp ↦ control p (fun j m ↦ hp j
    ⟨fun eq ↦ he (eq ▸ m),fun eq ↦ hf (eq ▸ m)⟩)⟩

end Tutte

end GroupOptimization.GeneralDeltaIP.Paper.S3
