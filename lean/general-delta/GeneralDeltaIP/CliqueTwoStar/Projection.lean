import GeneralDeltaChallenges.CliqueStars
import GeneralDeltaIP.CliqueChart.Results
import GeneralDeltaIP.Binary.Projection

/-! # The prescribed center and leaves form a basis on the star labels -/

namespace GroupOptimization.GeneralDeltaIP.Clique.Star

open Module Binary Replication

variable {κ : Type} {m : ℕ} {U : Submodule (ZMod 2) (κ → ZMod 2)}
    {a x : κ} {r q : Fin m → κ}

def labels (a x : κ) (r q : Fin m → κ) : Set κ :=
  {j | j = a ∨ j = x ∨ j ∈ Set.range r ∨ j ∈ Set.range q}

def center (a x : κ) (r q : Fin m → κ) : labels a x r q := ⟨a,.inl rfl⟩
def long (a x : κ) (r q : Fin m → κ) : labels a x r q := ⟨x,.inr (.inl rfl)⟩
def leaves (a x : κ) (r q : Fin m → κ) (i : Fin m) : labels a x r q :=
  ⟨r i,.inr (.inr (.inl ⟨i,rfl⟩))⟩
def pairs (a x : κ) (r q : Fin m → κ) (i : Fin m) : labels a x r q :=
  ⟨q i,.inr (.inr (.inr ⟨i,rfl⟩))⟩

def basis (a x : κ) (r q : Fin m → κ) : Fin (m+1) → labels a x r q :=
  Fin.cons (center a x r q) (leaves a x r q)

theorem basis_succ (a x : κ) (r q : Fin m → κ) (i : Fin m) :
    basis a x r q i.succ = leaves a x r q i := Fin.cons_succ _ _ _

theorem read (h : StarChart U a x r q) :
    finrank (ZMod 2) (project U (labels a x r q)) = m + 1 ∧
      (project U (labels a x r q)).map (Replication.read (ZMod 2) (basis a x r q)) = ⊤ := by
  let W := project U (labels a x r q)
  let f := (Replication.read (ZMod 2) (basis a x r q)).comp W.subtype
  have surj : Function.Surjective f := by
    intro y
    obtain ⟨z,hz,ha,hr⟩ := h.1 (y 0) (fun i ↦ y i.succ)
    refine ⟨⟨restrictCoords (ZMod 2) _ z,mem_project.mpr ⟨z,hz,rfl⟩⟩,?_⟩
    funext i
    change z (basis a x r q i) = _
    cases i using Fin.cases with
    | zero => exact ha
    | succ i => rw [basis_succ]; exact hr i
  have ker : LinearMap.ker f = ⊥ := by
    apply eq_bot_iff.mpr
    rintro ⟨w,hw⟩ zero
    obtain ⟨z,hz,rfl⟩ := mem_project.mp hw
    have val (i) : z (basis a x r q i) = 0 := congrFun (LinearMap.mem_ker.mp zero) i
    have ha : z a = 0 := val 0
    have hr (i : Fin m) : z (r i) = 0 := by
      have eq := val i.succ
      rw [basis_succ] at eq
      exact eq
    rw [Submodule.mem_bot]
    apply Subtype.ext
    funext j
    change z j = 0
    obtain ⟨j,hj⟩ := j
    change z j = 0
    rcases hj with rfl|rfl|⟨i,rfl⟩|⟨i,rfl⟩
    · exact ha
    · obtain ⟨t,ht⟩ := h.2.2
      simp [ht z hz,ha,hr]
    · exact hr i
    simp [h.2.1 z hz,ha,hr]
  refine ⟨?_,top_unique ?_⟩
  · have dim := (LinearEquiv.ofBijective f ⟨LinearMap.ker_eq_bot.mp ker,surj⟩).finrank_eq
    rwa [finrank_pi,Fintype.card_fin] at dim
  intro y _
  obtain ⟨z,eq⟩ := surj y
  exact ⟨z,z.property,eq⟩

end GroupOptimization.GeneralDeltaIP.Clique.Star
