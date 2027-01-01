import GeneralDeltaChallenges.Paper3WallProgramResult
import GeneralDeltaIP.Paper3.WallProgramExtract

/-! # Physical branch masks directly from the listed path endpoints -/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3.Subwall.Program

open Matrix GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

open WallGraph GeneralDeltaIP.Wall Replication Relations Function OddPivot


open Grid Interior Subdivision

namespace Input

variable {G : Host} {n r h : ℕ}

def cell {m : ℕ} (wall : Bool) (p : Vertex m) (z : ℕ × ℕ) :=
  if wall then
    (z.1 = 2*p.1.val+2 ∨ z.1 = 2*p.1.val+2+1) ∧ z.2 = p.2.val+2
  else z.1 = p.1.val ∧ z.2 = p.2.val

def incident {v m : ℕ} (wall : Bool) (p : Vertex m) (z : Fin v) (j : Row v) :=
  (j.tail = z ∧ cell wall p j.start) ∨
  (j.head = z ∧ if j.pos = j.last then cell wall p j.stop else cell wall p j.start)

def ListData.bag {m : ℕ} (L : ListData G n) (p : Vertex m) :=
  {z | ∃ i, incident L.wall p z (L.rows i)}

variable {I V : Type} {a b : I → V} {m : ℕ}
    {M : Mapping G.a G.b Set.univ a b} {e : Fin n ≃ Subdivision.Steps M.d}

theorem push (M : Mapping G.a G.b Set.univ a b) (e : Fin n ≃ Subdivision.Steps M.d)
    {R : Vertex m → Set (Nodes V M.d)}
    (g : Model (source a M.d) (target b M.d) Set.univ left right R) :
    Model (G.a ∘ M.steps ∘ e) (G.b ∘ M.steps ∘ e) Set.univ left right
      (fun p ↦ M.nodes '' R p) := by
  have lift (x y) (edge : Adj (source a M.d) (target b M.d) Set.univ x y) :
      Adj (G.a ∘ M.steps ∘ e) (G.b ∘ M.steps ∘ e) Set.univ (M.nodes x) (M.nodes y) := by
    obtain ⟨j,_,hit⟩ := edge
    obtain ⟨i,rfl⟩ := e.surjective j
    refine ⟨i,Set.mem_univ _,?_⟩
    rcases hit with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact M.reads _
    exact (M.reads _).symm
  refine ⟨fun p ↦ (g.live p).image M.nodes,?_,?_,?_⟩
  · rintro p q _ ⟨x,hx,rfl⟩ ⟨y,hy,eq⟩
    exact g.apart p q x hx (M.vertices eq ▸ hy)
  · rintro p w same _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    exact g.tied p (w ∘ M.nodes)
      (fun u hu v hv h ↦ same _ ⟨_,hu,rfl⟩ _ ⟨_,hv,rfl⟩ (lift _ _ h)) x hx y hy
  intro i
  obtain ⟨x,hx,y,hy,h⟩ := g.crosses i
  exact ⟨_,⟨_,hx,rfl⟩,_,⟨_,hy,rfl⟩,lift _ _ h⟩

def present (a b : I → V) (v : V) := ∃ i, a i = v ∨ b i = v

theorem covered (a b : I → V) (d : I → ℕ) (x : Nodes V d)
    (h : present a b (owner a d x)) :
    ∃ j, source a d j = x ∨ target b d j = x := by
  rcases x with v|⟨i,j⟩
  · obtain ⟨i,s|t⟩ := h
    · exact ⟨⟨i,0⟩,.inl (by simpa [source,owner] using s)⟩
    exact ⟨⟨i,Fin.last _⟩,.inr (by simpa [target,owner] using t)⟩
  exact ⟨⟨i,j.castSucc⟩,.inr (by simp [target])⟩

theorem headOwner (a b : I → V) (d : I → ℕ) (j : Subdivision.Steps d) :
    owner a d (target b d j) = if j.2.val = d j.1 then b j.1 else a j.1 := by
  obtain ⟨i,j⟩ := j
  cases j using Fin.lastCases
  · simp [target,owner]
  rename_i j
  simp [target,owner,j.isLt.ne]

theorem installation (M : Mapping G.a G.b Set.univ a b)
    (e : Fin n ≃ Subdivision.Steps M.d) (wall : Bool) (addr : V → ℕ × ℕ)
    {R : Vertex m → Set V} (g : Model a b Set.univ left right R)
    (hit : ∀ p x, x ∈ R p → present a b x)
    (spec : ∀ p x, cell wall p (addr x) ↔ x ∈ R p) :
    let L := records G wall addr M e
    Model (G.a ∘ L.f) (G.b ∘ L.f) Set.univ left right (L.bag (m := m)) := by
  let S := subdivide a b M.d
  have h := push M e (combine S g S.tied (fun i _ ↦ S.crosses i))
  let L := records G wall addr M e
  have read (p : Vertex m) (z : Fin G.v) (i : Fin n) :
      incident L.wall p z (L.rows i) ↔
        (M.nodes (source a M.d (e i)) = z ∧ owner a M.d (source a M.d (e i)) ∈ R p) ∨
        (M.nodes (target b M.d (e i)) = z ∧ owner a M.d (target b M.d (e i)) ∈ R p) := by
    have src : owner a M.d (source a M.d (e i)) = a (e i).1 := owns _ _ _
    simp only [incident,L,records,src,headOwner,spec]
    split <;> rfl
  have eq : (L.bag : Vertex m → Set (Fin G.v)) =
      (fun p ↦ M.nodes '' merged (part a M.d) (R p)) := by
    ext p z
    constructor
    · rintro ⟨i,t⟩
      rcases (read p z i).mp t with ⟨s,b⟩|⟨s,b⟩ <;> exact ⟨_,⟨_,b,rfl⟩,s⟩
    rintro ⟨x,⟨v,hv,own⟩,rfl⟩
    have inR : owner a M.d x ∈ R p := (show owner a M.d x = v from own).symm ▸ hv
    obtain ⟨j,t⟩ := covered a b M.d x (hit p _ inR)
    obtain ⟨i,rfl⟩ := e.surjective j
    refine ⟨i,(read p _ i).mpr ?_⟩
    rcases t with rfl|rfl
    · exact .inl ⟨rfl,inR⟩
    exact .inr ⟨rfl,inR⟩
  change Model (G.a ∘ L.f) (G.b ∘ L.f) Set.univ left right (L.bag (m := m))
  rw [eq]
  exact h

end Input

end GroupOptimization.GeneralDeltaIP.Paper.S3.Subwall.Program
