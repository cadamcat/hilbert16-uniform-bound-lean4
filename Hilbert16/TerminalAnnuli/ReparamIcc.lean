import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.TerminalAnnuli.ClockReparam
/-!
# Clock reparametrization on a closed time interval

A passage known only on a closed interval, with two-sided derivatives at its
ends, extends by its first-order Taylor polynomials beyond both ends. The
extension is differentiable everywhere, so the open-interval clock
reparametrization applies and gives a state function of the clock with the
prescribed derivative at every clock value of the closed interval.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Set Filter
open scoped Topology

/-- The clamp of a time to a closed interval. -/
def clampTime (α β s : ℝ) : ℝ := max α (min s β)

theorem clampTime_of_lt {α β s : ℝ} (_hαβ : α ≤ β) (hs : s < α) : clampTime α β s = α := by
  simp only [clampTime]
  exact max_eq_left (le_trans (min_le_left _ _) hs.le)

theorem clampTime_of_gt {α β s : ℝ} (hαβ : α ≤ β) (hs : β < s) : clampTime α β s = β := by
  simp only [clampTime, min_eq_right hs.le]
  exact max_eq_right hαβ

theorem clampTime_of_mem {α β s : ℝ} (hs : s ∈ Icc α β) : clampTime α β s = s := by
  simp only [clampTime, min_eq_left hs.2]
  exact max_eq_right hs.1

/-- First-order extension beyond both ends of a closed interval. -/
def linExt (f f' : ℝ → ℝ) (α β : ℝ) (s : ℝ) : ℝ :=
  if s < α then f α + (s - α) * f' α else if β < s then f β + (s - β) * f' β else f s

theorem linExt_of_mem {f f' : ℝ → ℝ} {α β s : ℝ} (hs : s ∈ Icc α β) :
    linExt f f' α β s = f s := by
  simp only [linExt, not_lt.mpr hs.1, not_lt.mpr hs.2, ite_false]

theorem linExt_hasDerivAt {f f' : ℝ → ℝ} {α β : ℝ} (hαβ : α < β)
    (hf : ∀ s ∈ Icc α β, HasDerivAt f (f' s) s) (s : ℝ) :
    HasDerivAt (linExt f f' α β) (f' (clampTime α β s)) s := by
  have haff : ∀ (c d : ℝ) (s : ℝ), HasDerivAt (fun x => f c + (x - c) * d) d s := by
    intro c d s
    simpa using ((hasDerivAt_id s).sub_const c).mul_const d |>.const_add (f c)
  rcases lt_trichotomy s α with hs | hs | hs
  · rw [clampTime_of_lt hαβ.le hs]
    apply (haff α (f' α) s).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds hs] with x hx
    simp [linExt, show x < α from hx]
  · subst hs
    rw [clampTime_of_mem (left_mem_Icc.mpr hαβ.le)]
    have h1 : HasDerivWithinAt (linExt f f' s β) (f' s) (Iic s) s := by
      apply (haff s (f' s) s).hasDerivWithinAt.congr_of_mem _ (mem_Iic.mpr le_rfl)
      intro x hx
      rcases lt_or_eq_of_le (mem_Iic.mp hx) with hx | hx
      · simp [linExt, hx]
      · subst hx; simp [linExt, hαβ.not_gt]
    have h2 : HasDerivWithinAt (linExt f f' s β) (f' s) (Icc s β) s :=
      (hf s (left_mem_Icc.mpr hαβ.le)).hasDerivWithinAt.congr_of_mem
        (fun x hx => linExt_of_mem hx) (left_mem_Icc.mpr hαβ.le)
    apply (h1.union h2).hasDerivAt
    apply Filter.mem_of_superset (Iio_mem_nhds hαβ)
    intro x hx
    rcases le_or_gt x s with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h.le, (show x < β from hx).le⟩
  · rcases lt_trichotomy s β with ht | ht | ht
    · rw [clampTime_of_mem ⟨hs.le, ht.le⟩]
      apply (hf s ⟨hs.le, ht.le⟩).congr_of_eventuallyEq
      filter_upwards [Ioo_mem_nhds hs ht] with x hx
      exact linExt_of_mem ⟨hx.1.le, hx.2.le⟩
    · subst ht
      rw [clampTime_of_mem (right_mem_Icc.mpr hαβ.le)]
      have h1 : HasDerivWithinAt (linExt f f' α s) (f' s) (Ici s) s := by
        apply (haff s (f' s) s).hasDerivWithinAt.congr_of_mem _ (mem_Ici.mpr le_rfl)
        intro x hx
        rcases lt_or_eq_of_le (mem_Ici.mp hx) with hx | hx
        · simp [linExt, hx, not_lt.mpr (hαβ.trans hx).le]
        · subst hx; simp [linExt, not_lt.mpr hαβ.le]
      have h2 : HasDerivWithinAt (linExt f f' α s) (f' s) (Icc α s) s :=
        (hf s (right_mem_Icc.mpr hαβ.le)).hasDerivWithinAt.congr_of_mem
          (fun x hx => linExt_of_mem hx) (right_mem_Icc.mpr hαβ.le)
      apply (h1.union h2).hasDerivAt
      apply Filter.mem_of_superset (Ioi_mem_nhds hαβ)
      intro x hx
      rcases le_or_gt s x with h | h
      · exact Or.inl h
      · exact Or.inr ⟨(show α < x from hx).le, h.le⟩
    · rw [clampTime_of_gt hαβ.le ht]
      apply (haff β (f' β) s).congr_of_eventuallyEq
      filter_upwards [Ioi_mem_nhds ht] with x hx
      have hxα : ¬ x < α := not_lt.mpr (hαβ.trans (show β < x from hx)).le
      simp [linExt, hxα, show β < x from hx]

/-- Reparametrization by a regular clock known on a closed interval. -/
theorem clock_reparam_Icc {θ v θ' G : ℝ → ℝ} {α β : ℝ} (hαβ : α < β)
    (hθ : ∀ s ∈ Icc α β, HasDerivAt θ (θ' s) s) (hθ0 : ∀ s ∈ Icc α β, θ' s ≠ 0)
    (hv : ∀ s ∈ Icc α β, HasDerivAt v (G s * θ' s) s) :
    ∃ W : ℝ → ℝ, (StrictMonoOn θ (Icc α β) ∨ StrictAntiOn θ (Icc α β)) ∧
      (∀ s ∈ Icc α β, W (θ s) = v s) ∧
      ∀ s ∈ Icc α β, HasDerivAt W (G s) (θ s) := by
  set θe := linExt θ θ' α β with hθe
  set ve := linExt v (fun s => G s * θ' s) α β with hve
  have hθe' : ∀ s, HasDerivAt θe (θ' (clampTime α β s)) s := linExt_hasDerivAt hαβ hθ
  have hve' : ∀ s, HasDerivAt ve (G (clampTime α β s) * θ' (clampTime α β s)) s :=
    linExt_hasDerivAt (f' := fun s => G s * θ' s) hαβ hv
  have hclampmem : ∀ s, clampTime α β s ∈ Icc α β := fun s =>
    ⟨le_max_left _ _, max_le hαβ.le (min_le_right _ _)⟩
  have hlt : α - 1 < β + 1 := by linarith
  obtain ⟨ψ, hmono, hleft, hder⟩ := clock_reparam (θ := θe) (v := ve)
    (θ' := fun s => θ' (clampTime α β s)) (G := fun s => G (clampTime α β s)) hlt
    (fun s _ => hθe' s) (fun s _ => hθ0 _ (hclampmem s)) (fun s _ => hve' s)
  have hsub : Icc α β ⊆ Ioo (α - 1) (β + 1) := fun s hs =>
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have heqθ : EqOn θe θ (Icc α β) := fun s hs => linExt_of_mem hs
  refine ⟨fun ϑ => ve (ψ ϑ), ?_, ?_, ?_⟩
  · rcases hmono with h | h
    · exact Or.inl ((h.mono hsub).congr heqθ)
    · exact Or.inr ((h.mono hsub).congr heqθ)
  · intro s hs
    show ve (ψ (θ s)) = v s
    rw [← heqθ hs, hleft s (hsub hs)]
    exact linExt_of_mem hs
  · intro s hs
    have h := hder s (hsub hs)
    rw [heqθ hs, clampTime_of_mem hs] at h
    exact h

#print axioms linExt_hasDerivAt
#print axioms clock_reparam_Icc

end Hilbert16.TerminalAnnuli
