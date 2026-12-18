import GroupOptimization.Minimization.Sums

/-!
# Programs for vertex masks

Membership, subset and disjointness tests here operate on dense bit vectors. These
programs do not enumerate the powerset.
-/

namespace GroupOptimization.GroupSFM.Machine

@[simp] theorem Value.mask_words {n : ℕ} (s : Finset (Fin n)) :
    (mask s).words = n + n + 1 := by simp [mask, words]

@[simp] theorem Value.mask_width {n : ℕ} (s : Finset (Fin n)) :
    (mask s).width = 0 := by simp [mask, width]

variable {Ω : Type*} {E : Env Ω} {n k : Ω → ℕ} {P Q : Ω → ℕ → Prop}
variable {X Y : ∀ u, Finset (Fin (n u))} {i : ∀ u, Fin (n u)}

theorem Storage.masks {s : ∀ u, ℕ → Finset (Fin (n u))} (hn : Time E.N n)
    {I : Ω → ℕ → ℕ → Prop} :
    Storage E k (fun u j ↦ .mask (s u j)) I := by
  constructor <;> simp only [Value.mask_words, Value.mask_width]
  · exact (((hn.add hn).add (.const 1)).pull Sigma.fst)
  · exact .const 0

namespace Run

theorem mask (count : Run E (fun u ↦ .idx (n u)) P)
    (body : ∀ D : Env (Steps n), Lift D E Sigma.fst → SP D (fun j ↦ .idx j.2.val) →
      SP D (fun j ↦ .bit (decide (j.2 ∈ X j.1)))) :
    SP E (fun u ↦ .mask (X u)) :=
  count.vec body

theorem mem (hx : Run E (fun u ↦ .mask (X u)) P)
    (hi : Run E (fun u ↦ .idx (i u).val) Q) :
    SP E (fun u ↦ .bit (decide (i u ∈ X u))) :=
  hx.get (i := i) hi

theorem empty (count : Run E (fun u ↦ .idx (n u)) P) :
    SP E (fun u ↦ .mask (∅ : Finset (Fin (n u)))) := by
  refine count.mask fun D _ _ ↦ (no D).congr ?_
  intro j; simp

theorem univ (count : Run E (fun u ↦ .idx (n u)) P) :
    SP E (fun u ↦ .mask (Finset.univ : Finset (Fin (n u)))) := by
  refine count.mask fun D _ _ ↦ (yes D).congr ?_
  intro j; simp

theorem union (hx : Run E (fun u ↦ .mask (X u)) P)
    (hy : Run E (fun u ↦ .mask (Y u)) Q) :
    SP E (fun u ↦ .mask (X u ∪ Y u)) := by
  refine hx.len.mask fun D l hj ↦ ?_
  exact (((hx.pull l).mem hj).disj ((hy.pull l).mem hj)).iff fun _ ↦ Finset.mem_union.symm

theorem inter (hx : Run E (fun u ↦ .mask (X u)) P)
    (hy : Run E (fun u ↦ .mask (Y u)) Q) :
    SP E (fun u ↦ .mask (X u ∩ Y u)) := by
  refine hx.len.mask fun D l hj ↦ ?_
  exact (((hx.pull l).mem hj).conj ((hy.pull l).mem hj)).iff fun _ ↦ Finset.mem_inter.symm

theorem insert (hx : Run E (fun u ↦ .mask (X u)) P)
    (hi : Run E (fun u ↦ .idx (i u).val) Q) :
    SP E (fun u ↦ .mask (insert (i u) (X u))) := by
  refine hx.len.mask fun D l hj ↦ ?_
  exact ((hj.eqFin (hi.pull l)).disj ((hx.pull l).mem hj)).iff fun _ ↦ Finset.mem_insert.symm

theorem erase (hx : Run E (fun u ↦ .mask (X u)) P)
    (hi : Run E (fun u ↦ .idx (i u).val) Q) :
    SP E (fun u ↦ .mask ((X u).erase (i u))) := by
  refine hx.len.mask fun D l hj ↦ ?_
  exact ((hj.eqFin (hi.pull l)).neg.conj ((hx.pull l).mem hj)).iff fun _ ↦
    Finset.mem_erase.symm

theorem subset (hx : Run E (fun u ↦ .mask (X u)) P)
    (hy : Run E (fun u ↦ .mask (Y u)) Q) :
    SP E (fun u ↦ .bit (decide (X u ⊆ Y u))) := by
  have h := hx.len.all (R := fun u i ↦ i ∈ X u → i ∈ Y u)
    fun D l hj ↦ ((hx.pull l).mem hj).imp ((hy.pull l).mem hj)
  exact h.iff fun _ ↦ ⟨fun f _ ↦ f _, fun f _ h ↦ f h⟩

theorem disjoint (hx : Run E (fun u ↦ .mask (X u)) P)
    (hy : Run E (fun u ↦ .mask (Y u)) Q) :
    SP E (fun u ↦ .bit (decide (Disjoint (X u) (Y u)))) := by
  have h := hx.len.all (R := fun u i ↦ i ∈ X u → i ∉ Y u)
    fun D l hj ↦ ((hx.pull l).mem hj).imp ((hy.pull l).mem hj).neg
  exact h.iff fun _ ↦ Finset.disjoint_left.symm

theorem card (hx : Run E (fun u ↦ .mask (X u)) P) : SP E (fun u ↦ .idx (X u).card) := by
  have h := hx.len.sumIdx (x := fun u i ↦ if i ∈ X u then 1 else 0)
    fun D l hj ↦ (((hx.pull l).mem hj).ite (one D) (zero D)).congr fun _ ↦ by split <;> rfl
  exact h.congr fun u ↦ by simp

end Run

end GroupOptimization.GroupSFM.Machine
