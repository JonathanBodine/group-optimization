import GeneralDeltaIP.AstraDisk.BlockModel
import GeneralDeltaIP.TrackChoices.Results

/-! # Independent cuts including marks internal to subdivided edges -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Function Wall Tracks BoxGrid Subdivision
open scoped Classical

namespace Switching

variable {r n c l u b t x y : ℕ} {P Q : Site r} {X Y : Set (Site r)}
    {i j k : Grid.Vertex n}
    {I : Type} {S : I → Site r} {L R : I → Grid.Vertex n}
    {F : I → Bool → Site r → Prop} {d e : I}
    {D : Link r → ℕ} {v : I → Mark D}

lemma isolated (far : spreadWall (owner D ∘ v) (2000*(c+2))) :
    Isolated (lo r) (hi r) D v := by
  have step (e : Link r) := (wallSteps r _ _).mp ⟨e,rfl,rfl⟩
  constructor
  · intro e h
    have a := step e
    rw [h] at a
    omega
  intro e i j a b
  have h (k : I) (u : Touch (lo r) (hi r) D e (v k)) :
      (owner D ∘ v) k = lo r e ∨ (owner D ∘ v) k = hi r e := by
    rcases u with u|u|⟨j,u⟩ <;> simp [u,owner]
  by_contra ne
  have n := far i j ne
  have := step e
  unfold Gap at n
  rcases h i a with w|w <;> rcases h j b with z|z <;> rw [w,z] at n <;> omega

structure Plan (S : I → Site r) (L R : I → Grid.Vertex n) (F : I → Bool → Site r → Prop)
    (D : Link r → ℕ) (v : I → Mark D) (d : I) (a : Bool → Bool)
    (w : Bool → Grid.Vertex n) : Prop where
  diff : w true ≠ w false
  bound : ∀ s, closeTo (S d) (w s)
  direct : ∀ x, v d = Sum.inl x → ∀ s, optionAt S L R F d (a s) = w s
  stable : ∀ e (j : Fin (D e)), v d = Sum.inr ⟨e,j⟩ → ∀ s, a s = a false
  ends : ∀ e (j : Fin (D e)), v d = Sum.inr ⟨e,j⟩ →
    optionAt S L R F d (a false) = w true ∧
    select S L R F (fun _ ↦ false) (hi r e) = w false

namespace Batch

variable (g : Batch r n c S L R F) (own : S = owner D ∘ v)
include g own

lemma plan (d : I) : ∃ a w, Plan S L R F D v d a w := by
  cases e : v d with
  | inl x =>
    refine ⟨id,optionAt S L R F d,g.different d,fun _ ↦ g.small (pick.mem _),
      fun _ _ _ ↦ rfl,?_,?_⟩ <;> simp [e]
  | inr t =>
    let z := select S L R F (fun _ ↦ false) (hi r t.1)
    have ne : ∃ b, optionAt S L R F d b ≠ z := by
      by_cases h : optionAt S L R F d true = z
      · exact ⟨false,fun k ↦ g.different d (h.trans k.symm)⟩
      exact ⟨true,h⟩
    obtain ⟨b,nb⟩ := ne
    have k : S d = lo r t.1 := by simp [own,e,owner]
    refine ⟨fun _ ↦ b,fun s ↦ if s then optionAt S L R F d b else z,
      nb,?_,?_,fun _ _ _ _ ↦ rfl,?_⟩
    · rintro (_|_)
      · exact g.neighbor (fun _ ↦ false) t.1 k
      exact g.small (pick.mem _)
    · simp [e]
    intro u j m
    have eq : t = ⟨u,j⟩ := Sum.inr.inj (e.symm.trans m)
    exact ⟨rfl,by simp [z,eq]⟩

lemma choose :
    ∃ (q : (I → Bool) → Site r → Grid.Vertex n) (w : I → Bool → Grid.Vertex n),
      (∀ a, Switch.Model (lo r) (hi r) Interior.left Interior.right (q a)) ∧
      (∀ d, w d true ≠ w d false) ∧ (∀ d a, closeTo (S d) (w d a)) ∧
      MatchEnds (lo r) (hi r) D v q w := by
  choose a w plan using g.plan own
  let q := fun b : I → Bool ↦ select S L R F (fun d ↦ a d (b d))
  have iso := isolated (show spreadWall (owner D ∘ v) (2000*(c+2)) from own ▸ g.far)
  refine ⟨q,w,fun _ ↦ g.model _,fun d ↦ (plan d).diff,fun d ↦ (plan d).bound,?_,?_,?_⟩
  · intro b P off
    apply g.constantAt
    intro d k
    rw [own,comp_apply] at k
    cases e : v d with
    | inl x =>
      have eq : P = x := by simpa [e,owner] using k
      exact (off ⟨d,e.trans (congrArg Sum.inl eq.symm)⟩).elim
    | inr t => exact (plan d).stable t.1 t.2 e _
  · intro b d P m
    have eq : S d = P := by simp [own,m,owner]
    rw [← eq]
    exact (g.reads _ d).trans ((plan d).direct P m _)
  intro b d e j m
  have eq : S d = lo r e := by simp [own,m,owner]
  have no (k) (z : hi r e = S k) : False := by
    have same : d = k := by
      by_contra ne
      have s := (wallSteps r _ _).mp ⟨e,rfl,rfl⟩
      have f := g.far d k ne
      rw [eq,← z] at f
      unfold Gap at f
      omega
    subst k
    exact iso.1 e (eq.symm.trans z.symm)
  right
  obtain ⟨u,t⟩ := (plan d).ends e j m
  constructor
  · rw [← eq]
    exact (g.reads _ d).trans (by rw [(plan d).stable e j m]; exact u)
  exact (g.constantAt (fun k z ↦ (no k z).elim)).trans t

end Batch

end Switching

end GroupOptimization.GeneralDeltaIP.Astra.Disk
