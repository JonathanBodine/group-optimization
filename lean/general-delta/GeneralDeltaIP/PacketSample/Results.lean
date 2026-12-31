import GeneralDeltaChallenges.PacketSample
import GeneralDeltaIP.TrackRamsey.Results

/-! # Removing collisions from homogeneous samples -/

namespace GroupOptimization.GeneralDeltaIP.Packet

open Function Border Track
open scoped Classical

theorem cleanUp : CleanUp := by
  intro J C t q large cq same
  let u : Fin t := ⟨0,by omega⟩
  let v : Fin t := ⟨1,by omega⟩
  let w : Fin t := ⟨2,by omega⟩
  have cross (i j : Fin t) (ij : i < j) (a b : J) : q i a ≠ q j b := by
    intro eq
    have h₁ := (same i j u v ij (by simp [u,v,Fin.lt_def]) a b).mp eq
    have h₂ := (same i j u w ij (by simp [u,w,Fin.lt_def]) a b).mp eq
    have vw : v < w := by simp [v,w,Fin.lt_def]
    exact vw.ne (cq.2 b (h₁.symm.trans h₂))
  rintro ⟨i,a⟩ ⟨j,b⟩ eq
  rcases lt_trichotomy i j with lt | rfl | gt
  · exact (cross i j lt a b eq).elim
  · exact Prod.ext rfl (cq.1 i eq)
  exact (cross j i gt b a eq.symm).elim

private noncomputable def collisions {I R : Type} {m : ℕ} (p : Fin m → I → R)
    (i j : Fin m) (a b : I) : Bool := decide (p i a = p j b)

private theorem extract {I R : Type} {m t : ℕ} (e : Fin t ↪o Fin m) (large : 3 ≤ t)
    {p : Fin m → I → R} (cp : clean p)
    (same : ∀ i j u v, i < j → u < v →
      collisions p (e i) (e j) = collisions p (e u) (e v)) :
    Injective (uncurry (p ∘ e)) := by
  apply cleanUp _ large ⟨fun i ↦ cp.1 (e i),fun a ↦ (cp.2 a).comp e.injective⟩
  intro i j u v ij uv a b
  simpa [collisions] using congrFun (congrFun (same i j u v ij uv) a) b

theorem sample : Sample := by
  intro I J _ _ h k t large
  let Extra := (I → I → Bool) × (J → J → Bool)
  obtain ⟨n,select⟩ := uniform (I := I) (J := J) h (k * Fintype.card Extra) t (by omega)
  refine ⟨n,?_⟩
  intro R C S T L _ _ _ m hs ht small big A p q col good cp cq
  let color (i j : Fin m) : L × Extra := (col i j,collisions p i j,collisions q i j)
  have count : Fintype.card (L × Extra) ≤ k * Fintype.card Extra := by
    rw [Fintype.card_prod]
    exact Nat.mul_le_mul_right _ small
  obtain ⟨e,B,recurs,same⟩ := select hs ht count big A p q color
  have ip := extract e large cp fun i j u v ij uv ↦
    congrArg (fun c ↦ c.2.1) (same i j u v ij uv)
  have iq := extract e large cq fun i j u v ij uv ↦
    congrArg (fun c ↦ c.2.2) (same i j u v ij uv)
  exact ⟨e,B,recurs,uniformValid A B _ _ good ip iq recurs,ip,iq,
    fun i j u v ij uv ↦ congrArg Prod.fst (same i j u v ij uv)⟩

end GroupOptimization.GeneralDeltaIP.Packet
