import GeneralDeltaIP.FlowEquality.Transmit
import GeneralDeltaIP.FlowEquality.Words

/-! # Telescoping the multiplicative potential along port walks -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Equality

open GainGraphs Finset
open scoped Classical

variable {V I G : Type} [AddCommGroup G] {w : ℕ} {f : I → Dart V} {γ : I → G}
  {τ : Terminals V w} {X : Finset V} {j : AddChar G ℂ} {s : Fn V I}
  {m : State V → Fn V I} {x y : State V}

private theorem across (law : Transmit f γ τ X j s m) (ns : s ≠ 0)
    (i : I) (edge : (f i).Goes x y) (a : LiveAt f τ X x)
    (b : LiveAt f τ X (mate y)) (v : LiveAt f τ X y) :
    LiveAt f τ X (mate x) ∧ m y = char V I j (γ i) * m x := by
  have eq := law.1 y v b
  have ne : m (mate y) ≠ 0 := right_ne_zero_of_mul (eq.symm ▸ ns)
  refine ⟨.step b ((shows f).2 ⟨i,edge⟩) (fun h ↦ a.out (by simpa [mate] using h)),?_⟩
  apply mul_right_cancel₀ ne
  rw [eq]
  rcases edge with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · simpa only [mul_assoc,mul_comm,mul_left_comm] using (law.2.1 i a b).symm
  rw [mate_twice] at b ⊢
  simpa only [mul_assoc,mul_comm,mul_left_comm] using (law.2.1 i b a).symm

private theorem through (law : Transmit f γ τ X j s m) (ns : s ≠ 0)
    (L : List (I × Bool)) (h : Follows (gainLift f γ) x L y)
    (ok : ∀ e ∈ L, (gainLift f γ).head e ∉ both X)
    (a : LiveAt f τ X x) (b : LiveAt f τ X (mate y)) :
    LiveAt f τ X y ∧ LiveAt f τ X (mate x) ∧
      m y = char V I j (L.map (gainLift f γ).gain).sum * m x := by
  induction L generalizing x with
  | nil =>
    obtain rfl : x = y := h
    exact ⟨a,b,by simp⟩
  | cons e L ih =>
    obtain ⟨rfl,h⟩ := h
    have v : LiveAt f τ X ((gainLift f γ).head e) :=
      .step a ⟨_,reading f γ e⟩ (ok e List.mem_cons_self)
    obtain ⟨p,q,t⟩ := ih h (fun i hi ↦ ok _ (List.mem_cons_of_mem _ hi)) v
    obtain ⟨r,eq⟩ := across law ns _ (reading f γ e) a q v
    refine ⟨p,r,?_⟩
    rw [t,eq,List.map_cons,List.sum_cons,char_add]
    change _ = char V I j (γ e.1) * _ * _
    ring

private theorem passage (law : Transmit f γ τ X j s m) (ns : s ≠ 0)
    {d e : Bool} {g : G} (h : Passage f γ τ X d e g) :
    scale s e * (char V I j g * scale s d) = s := by
  obtain ⟨u,v,W,start,finish,free,rfl⟩ := h
  have a : LiveAt f τ X W.start :=
    .start (mem_image.mpr ⟨_,mem_univ _,start.symm⟩) (free _ (start_mem_verts _))
  have b : LiveAt f τ X (mate W.finish) :=
    .start (mem_image.mpr ⟨(e,v),mem_univ _,by rw [finish,mate_twice]⟩)
      (fun h ↦ free _ (finish_mem_verts _) (by simpa [mate] using h))
  obtain ⟨p,q,t⟩ := through law ns W.arcs W.follows (fun i hi ↦ free _ (head_mem_verts W hi)) a b
  have eq := law.1 (mate W.finish) b (by rw [mate_twice]; exact p)
  rw [mate_twice,t] at eq
  rw [start] at a q eq
  rw [finish,mate_twice] at b eq
  rw [finish] at p
  rw [law.2.2 _ a q,law.2.2 _ b p] at eq
  exact eq

theorem propagation : Propagation := by
  intro V I G _ w f γ τ j X s m ns law
  let H : AddSubgroup G := {
    carrier := {g | char V I j g = 1}
    zero_mem' := char_zero V I j
    add_mem' := fun {a b} ha hb ↦ by
      change char V I j (a+b) = 1
      rw [char_add,show char V I j a = 1 from ha,show char V I j b = 1 from hb,mul_one]
    neg_mem' := fun {a} ha ↦ by
      have eq := char_add V I j (-a) a
      rwa [neg_add_cancel,char_zero,show char V I j a = 1 from ha,mul_one,eq_comm] at eq }
  suffices h : detected f γ τ X ≤ H from fun _ m ↦ h m
  rw [detected,AddSubgroup.closure_le]
  rintro g (ab|⟨a,b,aa,bb,rfl⟩)
  · have eq := passage law ns ab
    change char V I j g = 1
    apply mul_right_cancel₀ ns
    simpa [scale] using eq
  have u := passage law ns aa
  have v := passage law ns bb
  simp [scale] at u v
  change char V I j (a+b) = 1
  rw [char_add,v]
  exact mul_left_cancel₀ ns (by rw [u,mul_one])

end GroupOptimization.GeneralDeltaIP.Flow.Equality
