import GeneralDeltaChallenges.FabricRegular
import GeneralDeltaIP.FabricBasic.Results
import GeneralDeltaIP.Sum.Regular

/-! # Independent regular bags

Allow nodes one at a time. At each step the new node reads its own
summand and all other nodes keep reading the old one.
-/

namespace GroupOptimization.GeneralDeltaIP.Fabric

open Finset Binary Replication GroupConstrainedIP Assembly Packing
open PortChart (Bin)
open scoped Classical

variable {n b k : ℕ} {S : SignedTree n b k} {p : Bool}

private noncomputable def activeBags (S : SignedTree n b k) (p : Bool) (A : Finset (Fin b)) :=
  ⨅ v, (if v ∈ A then bag S p v else ⊥).comap (atNode S v)

private theorem mem_active {A : Finset (Fin b)} {x : Words S} :
    x ∈ activeBags S p A ↔ ∀ v, atNode S v x ∈ (if v ∈ A then bag S p v else ⊥) := by
  simp only [activeBags, Submodule.mem_iInf, Submodule.mem_comap]

private theorem addNode (A : Finset (Fin b)) (u : Fin b)
    (old : Regular (activeBags S p A)) (node : Regular (bag S p u)) :
    Regular (activeBags S p (insert u A)) := by
  let pick : Site S → Site S ⊕ Fin (S.cols u) :=
    fun s ↦ if h : s.1 = u then .inr (h ▸ s.2) else .inl s
  have here (w : Site S ⊕ Fin (S.cols u) → Bin) :
      atNode S u (Replication.read Bin pick w) = w ∘ Sum.inr := by
    funext i
    simp [atNode,pick]
  have away (w : Site S ⊕ Fin (S.cols u) → Bin) (v : Fin b) (ne : v ≠ u) :
      atNode S v (Replication.read Bin pick w) = atNode S v (w ∘ Sum.inl) := by
    funext i
    simp [atNode,pick,ne]
  suffices activeBags S p (insert u A) =
      copies (directSum (activeBags S p A) (bag S p u)) pick by
    rw [this]
    exact Replication.regular pick (old.directSum node)
  ext x
  rw [mem_active, mem_copies]
  constructor
  · intro hx
    let y : Words S := fun s ↦ if s.1 = u then 0 else x s
    have hy : y ∈ activeBags S p A := by
      apply mem_active.mpr
      intro v
      by_cases ne : v = u
      · have zero : atNode S v y = 0 := by funext i; simp [atNode,y,ne]
        rw [zero]
        exact Submodule.zero_mem _
      have same : atNode S v y = atNode S v x := by funext i; simp [atNode,y,ne]
      rw [same]
      simpa [ne] using hx v
    have hu : atNode S u x ∈ bag S p u := by simpa using hx u
    let w := Sum.elim y (atNode S u x)
    refine ⟨w, mem_directSum.mpr ⟨hy,hu⟩, ?_⟩
    funext ⟨v,i⟩
    by_cases ne : v = u
    · subst v
      exact congrFun (here w) i
    exact (congrFun (away w v ne) i).trans (by simp [atNode,w,y,ne])
  rintro ⟨w,hw,rfl⟩ v
  obtain ⟨left,right⟩ := mem_directSum.mp hw
  by_cases ne : v = u
  · subst v
    simpa only [here, mem_insert_self, ↓reduceIte] using right
  rw [away w v ne]
  simpa [ne] using mem_active.mp left v

theorem independent : Independent := by
  intro n b k S p reg
  have step (A : Finset (Fin b)) : Regular (activeBags S p A) := by
    induction A using Finset.induction_on with
    | empty =>
      have zero : activeBags S p ∅ = ⊥ := by
        apply le_bot_iff.mp
        intro x hx
        rw [Submodule.mem_bot]
        funext ⟨v,i⟩
        have hv : atNode S v x = 0 := by simpa using mem_active.mp hx v
        exact congrFun hv i
      rw [zero]
      exact regular_bot
    | @insert u A _ ih => exact addNode A u ih (reg u)
  have full : activeBags S p univ = allBags S p := by
    ext x
    simp [mem_active,mem_bags]
  exact full ▸ step univ

end GroupOptimization.GeneralDeltaIP.Fabric
