import GeneralDeltaChallenges.Surface
import GeneralDeltaIP.TransportSphere.Results

/-! # Orthogonality on the selected physical labels and both boundary cycles -/

namespace GroupOptimization.GeneralDeltaIP.Surface

open Relations Binary WallGraph PairRepair Transport Angular
open scoped Classical

variable {E V F I J : Type} {m n : ℕ}

private def pack (H : Set E) (z : Bits E) (s : Bits I) (t : Bits J) :
    Bits (↥H ⊕ (I ⊕ J)) := Sum.elim (z ∘ Subtype.val) (Sum.elim s t)

private theorem unpack (H : Set E) (w : Bits (↥H ⊕ (I ⊕ J))) :
    ∃ z s t, pack H z s t = w := by
  refine ⟨Function.extend (Subtype.val : H → E) (w ∘ Sum.inl) 0,
    fun i ↦ w (.inr (.inl i)),fun j ↦ w (.inr (.inr j)),?_⟩
  funext e
  rcases e with e | (i | j)
  · exact Subtype.val_injective.extend_apply (w ∘ Sum.inl) 0 e
  · rfl
  rfl

private theorem test_balance [Fintype E] (a b : E → V) (H : Set E)
    (p : Fin (m+1) → V) (y : Fin (n+1) → V) (z : Bits E)
    (s : Bits (Fin (m+1))) (t : Bits (Fin (n+1))) :
    balanced a b H p y z s t ↔ pack H z s t ∈ dual
      (graph (starts (Terrace.sub a H) (Sum.elim p y))
        (ends (Terrace.sub b H) (Sum.elim p y) (after m) (after n))) := by
  have phys (x : Bits V) :
      Clique.cuts (Terrace.sub a H) (Terrace.sub b H) x ⬝ᵥ (z ∘ Subtype.val) =
        word a b H x ⬝ᵥ z := by
    change _ = H.indicator (Clique.cuts a b x) ⬝ᵥ z
    rw [dotProduct,dotProduct]
    refine Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ ?_ ?_
    · intro e out
      rw [Set.indicator_of_notMem (show e ∉ H from fun he ↦ out ⟨⟨e,he⟩,rfl⟩),zero_mul]
    intro e
    rw [Set.indicator_of_mem e.property]
    rfl
  have eval (x : Bits V) :
      Clique.cuts (starts (Terrace.sub a H) (Sum.elim p y))
        (ends (Terrace.sub b H) (Sum.elim p y) (after m) (after n)) x ⬝ᵥ pack H z s t =
      word a b H x ⬝ᵥ z + (cyclic m (x ∘ p) ⬝ᵥ s + cyclic n (x ∘ y) ⬝ᵥ t) := by
    rw [← phys x,dotProduct,Fintype.sum_sum_type,Fintype.sum_sum_type]
    rfl
  rw [mem_dual]
  constructor
  · rintro h _ ⟨x,rfl⟩
    exact (eval x).trans (h x)
  intro h x
  exact (eval x).symm.trans (h _ ⟨x,rfl⟩)

private theorem test_read (c d : E → F) (H : Set E) (q : I → F) (r : J → F)
    (z : Bits E) (s : Bits I) (t : Bits J) :
    reads c d H q r z s t ↔ pack H z s t ∈
      graph (faces (Terrace.sub c H) (Sum.elim q r)) (caps I J (Terrace.sub d H)) := by
  constructor
  · rintro ⟨f,u,v,hz,hs,ht⟩
    refine ⟨Sum.elim f (fun b ↦ if b then v else u),?_⟩
    funext e
    rcases e with e | (i | j)
    · exact hz e.val e.property
    · exact hs i
    exact ht j
  rintro ⟨g,eq⟩
  exact ⟨g ∘ Sum.inl,g (.inr false),g (.inr true),fun e he ↦ congrFun eq (.inl ⟨e,he⟩),
    fun i ↦ congrFun eq (.inr (.inl i)),fun j ↦ congrFun eq (.inr (.inr j))⟩

theorem atlasTest : AtlasTest := by
  intro E V F _ _ _ m n a b H p y c d q r
  constructor
  · intro data
    constructor
    · apply (sphereDual _ _ _ _).mpr
      rw [← dual_dual (graph _ _)]
      apply congrArg dual
      ext w
      obtain ⟨z,s,t,rfl⟩ := unpack H w
      rw [← test_balance,← test_read]
      exact data.law z s t
    intro x f same
    obtain ⟨z,edges,marks⟩ := data.localFaces x f (fun e he ↦ same ⟨e,he⟩)
    exact ⟨z,fun e ↦ edges e.val e.property,marks⟩
  intro atlas
  constructor
  · intro z s t
    rw [test_balance,test_read,(sphereDual _ _ _ _).mp atlas.sphere,dual_dual]
  intro x f same
  obtain ⟨z,edges,marks⟩ := atlas.fan x f (fun e ↦ same e.val e.property)
  exact ⟨z,fun e he ↦ edges ⟨e,he⟩,marks⟩

end GroupOptimization.GeneralDeltaIP.Surface
