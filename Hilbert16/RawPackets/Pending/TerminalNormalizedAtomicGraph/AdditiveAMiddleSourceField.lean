import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.AdditiveKernel.Certificate
import Hilbert16.BoxKernels.AdditiveKernel.Layout
import Hilbert16.BoxKernels.AdditiveKernel.Room
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddlePhysicalEndpoints
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAPhysicalDecay
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAPhysicalSegmentField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAPhysicalState
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveARecenteredSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveMiddleClockIdentities
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveMiddleProfiles
/-! # The same full physical field for old and source middle trajectories -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec} (C : AdditiveACertificate K S)

def additiveAMiddlePoint (A : ℝ) (x : Space a) (t : ℝ) : ℝ :=
  additiveASegmentPoint S (additiveMiddleInner A (C.layout x).1) (additiveAMiddlePhysicalOuter C A x) t

def additiveAMiddleState (A : ℝ) (x : Space a) (t : ℝ) : ℝ :=
  additiveAPhysicalState C x (additiveAMiddlePoint C A x t)

def additiveAMiddleField (A : ℝ) (x : Space a) : ℝ × ℝ → ℝ :=
  additiveASegmentField S (C.layout x).1 (C.layout x).2.1 (C.layout x).2.2.1
    (C.layout x).2.2.2.1 (C.layout x).2.2.2.2.2
    (additiveMiddleInner A (C.layout x).1) (additiveAMiddlePhysicalOuter C A x)

def additiveAMiddleFieldDomain (A : ℝ) (x : Space a) : Set (ℝ × ℝ) :=
  additiveASegmentFieldDomain S (C.layout x).1 (C.layout x).2.1
    (C.layout x).2.2.2.1 (C.layout x).2.2.2.2.2
    (additiveMiddleInner A (C.layout x).1) (additiveAMiddlePhysicalOuter C A x)

theorem additiveAMiddleField_analytic {x : Space a} (hx : x ∈ K.domain) (A : ℝ) :
    AnalyticOnNhd ℝ (additiveAMiddleField C A x) (additiveAMiddleFieldDomain C A x) := by
  have hq := (additiveAAction_admitted C hx).1
  have hQ : 0 < (C.layout x).2.1 := by
    have hh : 4 * (C.layout x).1 < (C.layout x).2.1 := ((C.admitted x).mp hx).2.1
    linarith only [hq, hh]
  exact additiveASegmentField_analytic S _ _ _ _ _ _ _ hq hQ

variable {η₀ : Space S.ordinaryDimension} {hη₀ : ‖η₀ - S.parameterCenter‖ ≤ C.parameterSlack}
    (Q : AdditiveAMiddleSource (additiveARecenteredSpec S η₀ C.parameterSlack C.parameterSlack_small hη₀))

theorem additiveAMiddleArguments_clock_guard (A : ℝ) (x : Space a) (v : ℝ)
    (hy : additiveAMiddleArguments C Q A x v ∈ Q.room.kernel.domain) :
    4 * additiveMiddleInner A (C.layout x).1 <
      additiveMiddleOuter A (C.layout x).1 (C.layout x).2.1 (C.layout x).2.2.1 := by
  exact ((Q.admitted_layout _ _ _ _ _ _).mp hy).2.1

theorem additiveAMiddlePoint_bounds {x : Space a} (hx : x ∈ K.domain)
    (A : ℝ) (hA : 1 < A) (v : ℝ)
    (hy : additiveAMiddleArguments C Q A x v ∈ Q.room.kernel.domain)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    0 < additiveAMiddlePoint C A x t ∧
      additiveAMiddlePoint C A x t ∈ Icc (C.layout x).1 (C.outerEndpoint x) := by
  have hq := (additiveAAction_admitted C hx).1
  have hq' : 0 < additiveMiddleInner A (C.layout x).1 := mul_pos (zero_lt_one.trans hA) hq
  have hguard := additiveAMiddleArguments_clock_guard C Q A x v hy
  have hp := additiveAMiddlePhysicalOuter_spec C hx A hA (by linarith only [hguard, hq'])
  have hpoint := additiveASegmentPoint_mem S _ _ hp.1.le ht
  have hqq' : (C.layout x).1 < additiveMiddleInner A (C.layout x).1 := by
    dsimp only [additiveMiddleInner]
    nlinarith only [hq, hA]
  exact ⟨hq'.trans_le hpoint.1, (hqq'.le.trans hpoint.1), hpoint.2.trans hp.2.1.le⟩

theorem additiveAMiddlePoint_profiles {x : Space a} (hx : x ∈ K.domain)
    (A : ℝ) (hA : 1 < A) (v : ℝ)
    (hy : additiveAMiddleArguments C Q A x v ∈ Q.room.kernel.domain)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    slowProfiles S.slow (additiveMiddleInner A (C.layout x).1)
      (additiveMiddleOuter A (C.layout x).1 (C.layout x).2.1 (C.layout x).2.2.1)
      (additiveAMiddlePoint C A x t) (additiveAMiddleTuple C A x v).2.2.2.1 =
      slowProfiles S.slow (C.layout x).1 (C.layout x).2.1 (additiveAMiddlePoint C A x t)
        (C.layout x).2.2.2.1 := by
  have hq := (additiveAAction_admitted C hx).1
  have hq' : 0 < additiveMiddleInner A (C.layout x).1 := mul_pos (zero_lt_one.trans hA) hq
  have hguard := additiveAMiddleArguments_clock_guard C Q A x v hy
  have hQ' : 0 < additiveMiddleOuter A (C.layout x).1 (C.layout x).2.1 (C.layout x).2.2.1 := by
    linarith only [hguard, hq']
  have hQ : 0 < (C.layout x).2.1 := by
    have hh : 4 * (C.layout x).1 < (C.layout x).2.1 := ((C.admitted x).mp hx).2.1
    linarith only [hq, hh]
  exact additiveReanchoredSlow_identity S.slow _ _ _ _ _ _ hq hQ hq' hQ'
    (additiveAMiddlePoint_bounds C Q hx A hA v hy ht).1

/-- The new source field equals the full old physical field. The
reanchored profiles and logarithmic damping agree identically, not only
at reference anchors. Source: 10-terminal.tex:890–945. -/
theorem additiveA_middle_source_field {x : Space a} (hx : x ∈ K.domain)
    (A : ℝ) (hA : 1 < A) (v : ℝ)
    (hy : additiveAMiddleArguments C Q A x v ∈ Q.room.kernel.domain)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (z : ℝ)
    (hz : (additiveAMiddleArguments C Q A x v, t, z) ∈ Q.room.kernel.stateDomain) :
    Q.room.kernel.field (additiveAMiddleArguments C Q A x v, t, z) =
      additiveAMiddleField C A x (t, z) := by
  let y := additiveAMiddleArguments C Q A x v
  let w := if S.sign = -1 then (Q.room.certificate.layout y).1 + t *
    (Q.room.certificate.outerEndpoint y - (Q.room.certificate.layout y).1)
    else Q.room.certificate.outerEndpoint y - t *
      (Q.room.certificate.outerEndpoint y - (Q.room.certificate.layout y).1)
  have hf := Q.room.certificate.field_identity y t z hz hy
  have hl : Q.room.certificate.layout y = additiveAMiddleTuple C A x v :=
    additiveAMiddleArguments_layout C Q A x v
  have he : Q.room.certificate.outerEndpoint y = additiveAMiddlePhysicalOuter C A x :=
    additiveAMiddleArguments_endpoint C Q hx A hA v hy
  change Q.room.kernel.field (y, t, z) = (-S.sign) *
    (Q.room.certificate.outerEndpoint y - (Q.room.certificate.layout y).1) *
    (S.sign * (1 + (Q.room.certificate.layout y).2.2.1 * (Q.room.certificate.layout y).1 / w) * z +
      S.field.realValue (Fin.append (Fin.append (slowProfiles S.slow (Q.room.certificate.layout y).1
        (Q.room.certificate.layout y).2.1 w
        (Q.room.certificate.layout y).2.2.2.1) (fun _ : Fin 1 => z))
        (Q.room.certificate.layout y).2.2.2.2.2) / w) at hf
  dsimp only [w] at hf
  rw [hl, he] at hf
  change Q.room.kernel.field (y, t, z) = (-S.sign) *
    (additiveAMiddlePhysicalOuter C A x - additiveMiddleInner A (C.layout x).1) *
    (S.sign * (1 + additiveMiddleDelta A (C.layout x).2.2.1 *
      additiveMiddleInner A (C.layout x).1 / additiveAMiddlePoint C A x t) * z +
      S.field.realValue (Fin.append (Fin.append (slowProfiles S.slow
        (additiveMiddleInner A (C.layout x).1)
        (additiveMiddleOuter A (C.layout x).1 (C.layout x).2.1 (C.layout x).2.2.1)
        (additiveAMiddlePoint C A x t) (additiveAMiddleTuple C A x v).2.2.2.1)
        (fun _ : Fin 1 => z)) (C.layout x).2.2.2.2.2) / additiveAMiddlePoint C A x t) at hf
  rw [additiveMiddleDelta_inner A _ _ (zero_lt_one.trans hA).ne',
    additiveAMiddlePoint_profiles C Q hx A hA v hy ht] at hf
  exact hf

end Hilbert16.RawPackets
