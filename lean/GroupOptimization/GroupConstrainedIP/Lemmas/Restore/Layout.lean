import GroupOptimization.GroupConstrainedIP.Lemmas.Restore.Stars

noncomputable section
namespace GroupOptimization.GroupConstrainedIP.Restore

open Polyhedra Matrix StarRefinement Assembly Signed Finset
open scoped Classical

variable {m n p v k l : ℕ} {A : Mat ℤ p n} {K : Graph v n}
  {f : Fin m → Fin n} {T : Fin k → Fin 3 ↪ Fin m}

structure Layout (l : ℕ) (A : Mat ℤ p n) (K : Graph v n) (f : Fin m → Fin n)
    (T : Fin k → Fin 3 ↪ Fin m) where
  core : CographicPiece A K
  onto : Function.Surjective f
  center : Fin l ↪ Fin v
  node : Fin k → Fin l
  used : Function.Surjective node
  edge : Fin l → Fin 3 ↪ Fin n
  tri : ∀ z, Triangle A (univ.image (edge z))
  star : ∀ z i, i ∈ Set.range (edge z) ↔ K.head i = center z ∨ K.tail i = center z
  reorder : Fin k → Equiv.Perm (Fin 3)
  atEdge : ∀ i j, f (T i (reorder i j)) = edge (node i) j
  disjoint : Pairwise fun i j ↦ Disjoint (Set.range (T i)) (Set.range (T j))

namespace Layout

variable (L : Layout l A K f T)

def old : (Fin k × Fin 3) ↪ Fin m where
  toFun a := T a.1 (L.reorder a.1 a.2)
  inj' := by
    rintro ⟨i,a⟩ ⟨j,b⟩ h
    change T i (L.reorder i a) = T j (L.reorder j b) at h
    by_cases e : i = j
    · subst j
      exact Prod.ext rfl ((L.reorder i).injective ((T i).injective h))
    exact (Set.disjoint_left.mp (L.disjoint e) ⟨_,h⟩ ⟨_,rfl⟩).elim

abbrev Free := {a : Fin m // a ∉ Set.range L.old}
abbrev Label := L.Free ⊕ (Fin l × Fin 3)
abbrev Batch (z : Fin l) := {i : Fin k // L.node i = z}
abbrev Pairs (z : Fin l) := Option (L.Batch z) × Fin 3

def all : L.Free ⊕ (Fin k × Fin 3) ≃ Fin m :=
  (Equiv.sumComm _ _).trans ((Equiv.sumCongr (Equiv.ofInjective L.old L.old.injective)
    (Equiv.refl _)).trans (Equiv.sumCompl (fun a ↦ a ∈ Set.range L.old)))

/-- Index free copies and copies in each batch in increasing order, so the
same enumeration is available to the program constructing the bags. -/
def loose := univ.filter fun a ↦ a ∉ Set.range L.old

def group (z : Fin l) :=
  univ.filter fun i ↦ L.node i = z

abbrev r := L.loose.card + l * 3
abbrev s (z : Fin l) :=
  ((L.group z).card+1)*3

def freeMap :
    L.Free ≃ Fin L.loose.card :=
  (Equiv.subtypeEquivRight (q := fun a ↦ a ∈ L.loose)
    (fun _ ↦ by simp [loose])).trans
    (L.loose.orderIsoOfFin rfl).toEquiv.symm

def groupMap (z : Fin l) :
    L.Batch z ≃ Fin (L.group z).card :=
  (Equiv.subtypeEquivRight (q := fun a ↦ a ∈ L.group z)
    (fun _ ↦ by simp [group])).trans
    ((L.group z).orderIsoOfFin rfl).toEquiv.symm

def root : L.Label ≃ Fin L.r :=
  (Equiv.sumCongr L.freeMap finProdFinEquiv).trans finSumFinEquiv

def leaf (z : Fin l) : L.Pairs z ≃ Fin (L.s z) :=
  (Equiv.prodCongr ((L.groupMap z).optionCongr.trans
    (finSuccEquiv _).symm) (Equiv.refl _)).trans finProdFinEquiv

def fresh (z : Fin l) : Fin 3 ↪ Fin L.r :=
  ⟨fun j ↦ L.root (.inr (z,j)),fun _ _ h ↦ (Prod.mk.inj (Sum.inr.inj (L.root.injective h))).2⟩

theorem fresh_eq (z : Fin l) (j : Fin 3) : L.fresh z j = L.root (.inr (z,j)) := rfl

def key (a : Fin L.r) : Fin n := Sum.elim (fun i ↦ f i.val) (fun b ↦ L.edge b.1 b.2) (L.root.symm a)

@[simp] theorem key_free (i : L.Free) : L.key (L.root (.inl i)) = f i.val := by simp [key]
@[simp] theorem key_fresh (z j) : L.key (L.fresh z j) = L.edge z j := by simp [key,fresh_eq]

theorem key_surj : Function.Surjective L.key := by
  intro a
  obtain ⟨b,rfl⟩ := L.onto a
  obtain ⟨b,rfl⟩ := L.all.surjective b
  rcases b with i|⟨i,j⟩
  · exact ⟨_,L.key_free i⟩
  exact ⟨_,(L.key_fresh (L.node i) j).trans (L.atEdge i j).symm⟩

def tagged (a : Fin L.r) (u : Fin v) :=
  ∃ z j, L.fresh z j = a ∧ L.center z = u

theorem pins : Pins K L.key L.tagged := by
  refine ⟨L.key_surj,?_,?_,?_,?_⟩
  · rintro _ _ ⟨z,j,rfl,rfl⟩
    rw [key_fresh,or_comm]
    exact (L.star _ _).mp ⟨_,rfl⟩
  · rintro _ _ _ ⟨z,i,rfl,rfl⟩ ⟨w,j,h,rfl⟩
    rw [fresh_eq,fresh_eq] at h
    exact congrArg L.center (Prod.mk.inj (Sum.inr.inj (L.root.injective h))).1.symm
  · rintro _ _ _ ⟨z,i,rfl,rfl⟩ ⟨w,j,rfl,he⟩ h
    obtain rfl := L.center.injective he
    rw [key_fresh,key_fresh] at h
    exact congrArg (L.fresh _) ((L.edge _).injective h)
  · rintro _ ⟨_,z,i,rfl,rfl⟩ a ha
    obtain ⟨j,rfl⟩ := (L.star z _).mpr ha.symm
    exact ⟨_,⟨z,j,rfl,rfl⟩,L.key_fresh z j⟩

structure Main where
  w : ℕ
  D : Graph w L.r
  con : D.Connected
  simple : D.Loopless
  projects : ∀ x : Vec Binary L.r, Kernel (.cographic w D) x ↔ Kernel (.cographic v K) (total L.key x)
  markers : ∀ z, ∃ u, Star K D A L.key (L.fresh z) u

end Layout
end GroupOptimization.GroupConstrainedIP.Restore
