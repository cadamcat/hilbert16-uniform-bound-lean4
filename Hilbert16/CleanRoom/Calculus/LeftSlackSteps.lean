import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.LeftSlackControl
import Hilbert16.CleanRoom.Calculus.Targets
/-! # Common far thresholds read a whole number of steps before a column

With a left slack below the backstep, a common far threshold is read one step before the columns past the working
anchors where one more common far threshold is ready. Repeating the step reads it any fixed number of steps before, at
the columns which lie that many steps past the working anchors.
Source: `02-flags.tex:305–336`; `04-calculus.tex:34–77,223–241,663–713`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LeftSlack

open Hilbert16.Blueprint

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {c : ℝ}

/-- A common far threshold is read `N` steps before the columns which lie `N` steps past the working anchors, where one
more common far threshold is ready. Source: `02-flags.tex:305–336`; `04-calculus.tex:34–77,223–241`. -/
theorem far_ready_before_steps (nonneg : 0 ≤ c) (short : c < R.backstep)
    (gaps : ∀ (t : Fin m) (h : t.val + 1 < m), LeftControlled A c (gapOf t ⟨t.val + 1, h⟩))
    (far : RateThreshold m) (common : CommonFar A far) (N : ℕ) :
    ∃ H : RateThreshold m, CommonFar A H ∧ ∀ i u, (A.test i).workingAnchor + N * c ≤ u →
      H.Ready (A.test i).path u → far.Ready (A.test i).path (u - N * c) := by
  induction N with
  | zero => exact ⟨far, common, fun i u _ ready => by simpa using ready⟩
  | succ N ih =>
    obtain ⟨H, commonH, back⟩ := ih
    obtain ⟨H', commonH', step⟩ := far_ready_before short gaps H commonH
    refine ⟨H', commonH', fun i u late ready => ?_⟩
    have split : ((N + 1 : ℕ) : ℝ) * c = N * c + c := by push_cast; ring
    rw [split] at late
    have steps : 0 ≤ (N : ℝ) * c := mul_nonneg (Nat.cast_nonneg N) nonneg
    have h := back i (u - c) (by linarith) (step i u (by linarith) ready)
    have shift : u - ((N + 1 : ℕ) : ℝ) * c = u - c - N * c := by push_cast; ring
    rw [shift]
    exact h

/-- A common far threshold is read `N` steps before the columns which lie more than `N` steps and one past the cuts, where
one more common far threshold is ready. The steps stay past the cut, so the length reads only the steps.
Source: `02-flags.tex:305–336`; `04-calculus.tex:34–77,223–241`. -/
theorem far_ready_before_steps_cut (nonneg : 0 ≤ c) (short : c < R.backstep)
    (gaps : ∀ (t : Fin m) (h : t.val + 1 < m), LeftControlled A c (gapOf t ⟨t.val + 1, h⟩))
    (far : RateThreshold m) (common : CommonFar A far) (N : ℕ) :
    ∃ H : RateThreshold m, CommonFar A H ∧ ∀ i u, (A.test i).geometry.commonStart + N * c + 1 < u →
      H.Ready (A.test i).path u → far.Ready (A.test i).path (u - N * c) := by
  induction N with
  | zero => exact ⟨far, common, fun i u _ ready => by simpa using ready⟩
  | succ N ih =>
    obtain ⟨H, commonH, back⟩ := ih
    obtain ⟨H', commonH', step⟩ := far_ready_before_cut short gaps H commonH
    refine ⟨H', commonH', fun i u late ready => ?_⟩
    have split : ((N + 1 : ℕ) : ℝ) * c = N * c + c := by push_cast; ring
    rw [split] at late
    have steps : 0 ≤ (N : ℝ) * c := mul_nonneg (Nat.cast_nonneg N) nonneg
    have past : Past A c i u := past_of_cut (by rw [max_eq_left nonneg]; linarith)
    have h := back i (u - c) (by linarith) (step i u past ready)
    have shift : u - ((N + 1 : ℕ) : ℝ) * c = u - c - N * c := by push_cast; ring
    rw [shift]
    exact h

#print axioms far_ready_before_steps
#print axioms far_ready_before_steps_cut

end Hilbert16.CleanRoom.LeftSlack
