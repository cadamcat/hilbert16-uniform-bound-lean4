import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.PowerAnnuli.Additive.BKernel.Defs
import Hilbert16.PowerAnnuli.PowerLayout
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.ActualMiddleExpressions
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.FractionSelection
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.SegmentPoint
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.CenterSource
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.ReanchoredPoint
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.ReanchoredTransfer
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.SourceKernel
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBMiddleReference
import Hilbert16.TerminalModels.BoundedActionTime
/-! # Original action coordinates inside the reanchored source kernel

The source action inverse and all full profiles agree with the original
ones throughout the same segment, before comparing the two solutions.
Source: 06-additive.tex:62–86; 10-terminal.tex:890–945,973–1029.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.AdditiveBActionNormalization
open Set Hilbert16.Blueprint Hilbert16.PowerAnnuli Hilbert16.TerminalModels

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec} (C : AdditiveBCertificate K S)
  {xseq : ℕ → Space a} (D : InfiniteRatioCenterData C xseq) (Q : ResidualSourceKernel D.spec)

/-- The source action inverse is the original inverse with its action
origin translated. Neither solution nor a new state estimate is used. -/
theorem reanchored_source_action_point {x : Space a} (hx : x ∈ K.domain)
    {s h u : ℝ} (hs : 0 ≤ s) (hu : 0 ≤ u) :
    additiveBActionPoint Q.certificate (reanchoredPoint (S := S) C x s h) u =
      additiveBActionPoint C x (s + u) := by
  have hl : Q.certificate.layout (reanchoredPoint (S := S) C x s h) =
      reanchoredLayout C x s h := by
    rw [Q.layout]
    exact reanchoredPoint_layout (S := S) C x s h
  unfold additiveBActionPoint
  rw [hl]
  change additiveBActionPoint C x s * boundedActionTime
    ((C.layout x).2.2.1 * (C.layout x).1 / additiveBActionPoint C x s,
      u / additiveBActionPoint C x s) 1 = _
  have hv := action_point_positive C hx hs
  have hq := (additiveB_admitted_action_ratio C hx).1
  have hδ : (C.layout x).2.2.1 * (C.layout x).1 / additiveBActionPoint C x s =
      (C.layout x).2.2.1 / (additiveBActionPoint C x s / (C.layout x).1) := by
    field_simp
  rw [hδ]
  have hf := action_point_fraction C hx hs hu (show (0 : ℝ) ≤ 1 by norm_num)
  simp only [mul_one] at hf
  exact hf.symm

theorem reanchored_source_action_length (x : Space a) (s h : ℝ) :
    additiveBActionLength Q.certificate (reanchoredPoint (S := S) C x s h) = h := by
  have hl : Q.certificate.layout (reanchoredPoint (S := S) C x s h) =
      reanchoredLayout C x s h := by
    rw [Q.layout]
    exact reanchoredPoint_layout (S := S) C x s h
  unfold additiveBActionLength
  rw [hl]
  change additiveBActionPoint C x s + h - additiveBActionPoint C x s = h
  ring

/-- The exact signed source profiles agree at every nonnegative action
coordinate of the retained original segment. -/
theorem reanchored_source_action_profiles {x : Space a} (hx : x ∈ K.domain)
    {s h u : ℝ} (hs : 0 ≤ s) (hh : 0 ≤ h) (hu : 0 ≤ u) :
    let y := reanchoredPoint (S := S) C x s h
    let (q', Q', δ', χ', e', d', _, _) := Q.certificate.layout y
    let w := additiveBActionPoint Q.certificate y u
    let (q, Q₀, δ, χ, e, d, _, _) := C.layout x
    let v := additiveBActionPoint C x (s + u)
    slowProfiles S.slow q' Q' w χ' = slowProfiles S.slow q Q₀ v χ ∧
      additiveLeftProfiles S.left S.leftPower q' δ' w e' =
        additiveLeftProfiles S.left S.leftPower q δ v e ∧
      additiveRightProfiles S.right S.rightPower q' Q' δ' w d' =
        additiveRightProfiles S.right S.rightPower q Q₀ δ v d := by
  have hl : Q.certificate.layout (reanchoredPoint (S := S) C x s h) =
      reanchoredLayout C x s h := by
    rw [Q.layout]
    exact reanchoredPoint_layout (S := S) C x s h
  dsimp only
  rw [hl, reanchored_source_action_point C D Q hx hs hu]
  exact reanchored_profiles C hx hs hh _ (action_point_positive C hx (add_nonneg hs hu))

end Hilbert16.RawPackets.AdditiveBActionNormalization
