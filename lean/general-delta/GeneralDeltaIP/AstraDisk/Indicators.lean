import GeneralDeltaIP.AstraDisk.Marks

/-! # Coordinates of the dual walk determine the sides of a cycle -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Function Relations
open scoped Classical

namespace Book

variable {E V F : Type} {a b : E → V} {c d : E → F}
    {i j : Port E} {A : List (Port E)} {z : Plane} {x : F}
    {L : List (Record E F)}
    {S : Set E} {U W C : Set Sphere} {n : ℕ} {t : ℝ}

open _root_.GroupOptimization.GeneralDeltaIP.Astra.Disk.Rings

lemma on_port (j : Jordan (curve A a b S)) (s : Splits (curve A a b S)ᶜ U W)
    (h : i.1 ∈ S) (l : marker U (loc A i)) (r : marker U (loc A i+1)) : False := by
  apply opposite j s.region (upper_above A a b (owner a b i)) (lower_below A i.1)
    (t := (loc A i : ℝ)) (bend_sub h)
  · intro d p k
    exact (before_port s (n := loc A i) ⟨by linarith,by linarith⟩).mpr l
  intro d p k
  apply (before_port s (n := loc A i+1) ?_).mpr r
  push_cast
  exact ⟨by linarith,by linarith⟩

def partitionBy (c d : E → F) (f : F → Prop) (S : Set E) :=
  ∀ e, e ∉ S ↔ (f (c e) ↔ f (d e))

variable {f : F → Prop} {s : Record E F}
    {K M : List (Record E F)} {y : F}

lemma pass (h : Fold a b A) (j : Jordan (curve A a b S))
    (u : Splits (curve A a b S)ᶜ U W) (q : partitionBy c d f S)
    (m : sound (c ∘ Prod.fst) (d ∘ Prod.fst) s) (l : marker U (loc A s.key) ↔ f s.src) :
    marker U (loc A s.key+1) ↔ f s.dst := by
  have p : s.key.1 ∉ S ↔ (f s.src ↔ f s.dst) := by
    rcases pairCases m with ⟨e,g⟩|⟨e,g⟩
    · rw [e,g]; exact q _
    rw [e,g,iff_comm (a := f ((d ∘ Prod.fst) s.key))]
    exact q _
  by_cases k : s.key.1 ∈ S
  case neg => exact (off_port h u k).2.symm.trans (l.trans (p.mp k))
  have no := on_port j u k
  have yes := on_port j u.symm k
  rw [marker_other u, marker_other u] at yes
  have diff := mt p.mpr (not_not.mpr k)
  tauto

lemma follow (h : Fold a b (names L)) (j : Jordan (curve (names L) a b S))
    (u : Splits (curve (names L) a b S)ᶜ U W) (q : partitionBy c d f S)
    (k : Trail (c ∘ Prod.fst) (d ∘ Prod.fst) L x x) (init : marker U 0 ↔ f x)
    (eq : K ++ M = L) (t : Thread K x y) : marker U K.length ↔ f y := by
  induction K using List.reverseRecOn generalizing M y with
  | nil =>
    obtain rfl : x = y := t
    exact init
  | append_singleton K s ih =>
    rw [List.append_assoc,List.singleton_append] at eq
    obtain ⟨_,p,rfl,rfl⟩ := Thread.append.mp t
    have step := k.step s (by rw [← eq]; simp)
    have pos : loc (names L) s.key = K.length := by
      rw [← eq]; apply marked_pos; rw [eq]; exact k.unique
    have prev := ih eq p
    have next := pass h j u q step (by rw [pos]; exact prev)
    rw [pos] at next
    simpa using next

end Book

end GroupOptimization.GeneralDeltaIP.Astra.Disk
