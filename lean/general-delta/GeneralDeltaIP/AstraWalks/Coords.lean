import GeneralDeltaIP.AstraWalks.SignsLP
import GeneralDeltaIP.BitPrograms.Results

/-! # Coordinates and block tables of the signed potential program -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Trails
open GeneralDeltaIP.Flow Finset
open scoped Classical

variable {V I U E : Type} {f : I → Dart V} {g : E → Dart U} {a b q : ℕ}

namespace Balance

open Matrix

namespace Code

open GroupSFM GroupSFM.Machine GroupConstrainedIP Stable TrimodularIP.Margin

variable {Ω : Type} {E : Env Ω} {J : Ω → Job}


def cols (J : Job) : Stable.Numbering (Col (Fin J.m) (Fin J.n)) :=
  (Numbering.fin J.m).sum ((Numbering.fin J.n).prod (Numbering.fin J.n))

def rows (J : Job) : Stable.Numbering (Row (Fin J.m) (Fin J.n)) :=
  let G := (Numbering.fin J.n).prod (Numbering.fin J.m)
  (Numbering.fin J.m).sum ((Numbering.fin J.n).sum (G.sum G))

theorem size (h : SP E (fun i ↦ (J i).data)) : SP E (fun i ↦ .idx (cols (J i)).n) :=
  h.snd.len.add (h.fst.mul h.fst)

theorem tab (h : SP E (fun i ↦ (J i).data))
    (f : ∀ i, Row (Fin (J i).m) (Fin (J i).n) → Value)
    (a : SP E (fun i ↦ .vec (J i).m fun e ↦ f i (.inl e)))
    (b : SP E (fun i ↦ .vec (J i).n fun v ↦ f i (.inr (.inl v))))
    (p : SP E (fun i ↦ .vec (J i).n fun v ↦ .vec (J i).m fun e ↦ f i (.inr (.inr (.inl (v,e))))))
    (q : SP E (fun i ↦ .vec (J i).n fun v ↦ .vec (J i).m fun e ↦ f i (.inr (.inr (.inr (v,e)))))) :
    SP E (fun i ↦ (rows (J i)).table (f i)) := by
  let M i := Numbering.fin (J i).m
  let N i := Numbering.fin (J i).n
  let G i := (N i).prod (M i)
  refine NumberLP.sumTable M (fun i ↦ (N i).sum ((G i).sum (G i))) f a ?_
  refine NumberLP.sumTable N (fun i ↦ (G i).sum (G i)) (fun i x ↦ f i (.inr x)) b ?_
  refine NumberLP.sumTable G G (fun i x ↦ f i (.inr (.inr x))) ?_ ?_
  · exact NumberLP.prodTable N M (fun i x ↦ f i (.inr (.inr (.inl x)))) h.snd.len p
  exact NumberLP.prodTable N M (fun i x ↦ f i (.inr (.inr (.inr x)))) h.snd.len q

theorem edgeKey {e : ∀ i, Fin (J i).m} (a : SP E (fun i ↦ .idx (e i).val)) :
    SP E (fun i ↦ (cols (J i)).key (.inl (e i))) := a

theorem coord (h : SP E (fun i ↦ (J i).data)) {u v : ∀ i, Fin (J i).n}
    (a : SP E (fun i ↦ .idx (u i).val)) (b : SP E (fun i ↦ .idx (v i).val)) :
    SP E (fun i ↦ (cols (J i)).key (.inr (u i,v i))) :=
  h.snd.len.add (h.fst.packIndex a b)

theorem unitAt {x : ∀ i, Col (Fin (J i).m) (Fin (J i).n)}
    {k : ∀ i, Fin (cols (J i)).n}
    (a : SP E (fun i ↦ (cols (J i)).key (x i))) (b : SP E (fun i ↦ .idx (k i).val)) :
    SP E (fun i ↦ .rat (unit (x i) ((cols (J i)).e (k i)) : ℚ)) := by
  refine ((a.eqFin b).iteQ (Run.oneQ E) (Run.zeroQ E)).congr fun i ↦ ?_
  simp [unit,Equiv.symm_apply_eq]

theorem sign {b : Ω → Bool} (a : SP E (fun i ↦ .bit (b i))) :
    SP E (fun i ↦ .rat (sgn (b i) : ℚ)) := by
  have d : SP E (fun i ↦ .bit (decide (b i = true))) := a.congr fun _ ↦ by simp
  exact (d.iteQ (Run.oneQ E) (Run.oneQ E).negQ).congr fun i ↦ by simp [sgn]

theorem positive {v : ∀ i, Fin (J i).n} {e : ∀ i, Fin (J i).m} {k : ∀ i, Fin (cols (J i)).n}
    (h : SP E (fun i ↦ (J i).data)) (p : SP E (fun i ↦ .idx (v i).val))
    (q : SP E (fun i ↦ .idx (e i).val)) (r : SP E (fun i ↦ .idx (k i).val)) :
    SP E (fun i ↦ .rat (slope (J i).graph (v i) (e i) ((cols (J i)).e (k i)) : ℚ)) := by
  have d := h.snd.get (i := e) q
  have x := unitAt (coord h p d.fst.fst) r
  have y := unitAt (coord h p d.snd.fst) r
  exact (((sign d.fst.snd).mulQ x).subQ ((sign d.snd.snd).mulQ y)).congr
    fun i ↦ by simp [slope]

end Code
end Balance
end GroupOptimization.GeneralDeltaIP.AstraWalks.Trails
