import GeneralDeltaIP.Paper3.SubwallCompose

/-!
# Installing the first grid model by assigning private subdivision vertices
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

namespace Subwall

open Binary Relations Function Saturation Cap Replication
open Module (finrank)
open scoped Classical

variable {E V I J : Type} {U W : Space E} {L : Submodule ℚ (E → ℚ)}
    {S T : Set E} {a b : E → V} {m n r : ℕ}

open Grid WallGraph Interior

open Wall Subdivision

variable {R : I → Set V} {l h : J → I}

theorem enlarge (G : Model a b S l h R) : Model a b Set.univ l h R := by
  refine ⟨G.live,G.apart,fun i ↦ (G.tied i).more (Set.subset_univ _),?_⟩
  intro e
  obtain ⟨x,hx,y,hy,j,_,hit⟩ := G.crosses e
  exact ⟨x,hx,y,hy,j,Set.mem_univ _,hit⟩

theorem smaller_model {R : Vertex n → Set V} (G : Model a b Set.univ left right R)
    (fit : m ≤ n) : ∃ R', Model a b Set.univ (left : Edge m → Vertex m) right R' :=
  ⟨_,enlarge (local_model G (show 0 + m ≤ n by omega))⟩

theorem identity_model (a b : E → V) :
    Model a b Set.univ a b (fun i ↦ {i}) := by
  refine ⟨fun i ↦ ⟨i,rfl⟩,fun _ _ _ hx hy ↦ Eq.trans (Eq.symm hx) hy,?_,?_⟩
  · intro i q _
    rintro x rfl y rfl
    rfl
  intro e
  exact ⟨a e,rfl,b e,rfl,e,Set.mem_univ _,Or.inl ⟨rfl,rfl⟩⟩

def owner (a : E → V) (d : E → ℕ) : Nodes V d → V :=
  Sum.elim id (fun i ↦ a i.1)

def part (a : E → V) (d : E → ℕ) (x : V) := {v | owner a d v = x}

theorem owns (a : E → V) (d : E → ℕ) (j : Steps d) :
    source a d j ∈ part a d (a j.1) := by
  obtain ⟨e,i⟩ := j
  cases i using Fin.cases <;> simp [part,owner,source]

theorem subdivide (a b : E → V) (d : E → ℕ) :
    Model (source a d) (target b d) Set.univ a b (part a d) := by
  constructor
  · exact fun x ↦ ⟨Sum.inl x,rfl⟩
  · exact fun _ _ _ hx hy ↦ Eq.trans (Eq.symm hx) hy
  · intro x q same
    have piece (e : E) (he : a e = x) (j : Fin (d e)) :
        q (.inr ⟨e,j⟩) = q (.inl x) := by
      have step (i : Fin (d e)) :
          q (source a d ⟨e,i.castSucc⟩) = q (.inr ⟨e,i⟩) := by
        have src : source a d ⟨e,i.castSucc⟩ ∈ part a d x :=
          he ▸ owns a d ⟨e,i.castSucc⟩
        have eq : target b d ⟨e,i.castSucc⟩ = .inr ⟨e,i⟩ := by simp [target]
        exact same _ src _ he ⟨⟨e,i.castSucc⟩,Set.mem_univ _,Or.inl ⟨rfl,eq⟩⟩
      generalize eq : j.val = k
      induction k generalizing j with
      | zero =>
        have z : j.castSucc = 0 := Fin.ext eq
        rw [← step,z]
        simp [source,he]
      | succ k ih =>
        let t : Fin (d e) := ⟨k,by omega⟩
        have s : j.castSucc = t.succ := Fin.ext eq
        rw [← step,s]
        simpa [source] using ih t rfl
    have const (v) (hv : v ∈ part a d x) : q v = q (.inl x) := by
      rcases v with z|⟨e,j⟩
      · exact congrArg (fun p ↦ q (.inl p)) (show z = x from hv)
      exact piece e hv j
    exact fun _ hx _ hy ↦ (const _ hx).trans (const _ hy).symm
  intro e
  let j : Steps d := ⟨e,Fin.last _⟩
  exact ⟨_,owns a d j,.inl (b e),rfl,j,Set.mem_univ _,Or.inl ⟨rfl,by simp [j,target]⟩⟩

theorem expand (G : Model a b Set.univ l h R) (d : E → ℕ) :
    ∃ P, Model (source a d) (target b d) Set.univ l h P :=
  ⟨_,combine (subdivide a b d) G (subdivide a b d).tied
    (fun i _ ↦ (subdivide a b d).crosses i)⟩

end Subwall

end GroupOptimization.GeneralDeltaIP.Paper.S3
