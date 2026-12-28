import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.AdditiveKernel.Certificate
import Hilbert16.BoxKernels.AdditiveKernel.Layout
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddlePhysicalEndpoints
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleSourceField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAPhysicalDecay
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAPhysicalSegmentField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveARecenteredSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveMiddleClockIdentities
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveMiddleProfiles
/-! # The source middle trajectory in the full original analytic domain -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint

/-- The SAME canonical source supplies analytic field room along its own
trajectory. No small-state-domain assertion about the old trajectory is
needed for analytic uniqueness. Source: 10-terminal.tex:890–945,973–1029. -/
theorem additiveA_middle_source_domain {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec}
    (C : AdditiveACertificate K S)
    {η₀ : Space S.ordinaryDimension} {hη₀ : ‖η₀ - S.parameterCenter‖ ≤ C.parameterSlack}
    (Q : AdditiveAMiddleSource (additiveARecenteredSpec S η₀ C.parameterSlack C.parameterSlack_small hη₀))
    {x : Space a} (hx : x ∈ K.domain) (A : ℝ) (hA : 1 < A) (v : ℝ)
    (hy : additiveAMiddleArguments C Q A x v ∈ Q.room.kernel.domain)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (z : ℝ) (hz : |z| < S.stateRadius) :
    (t, z) ∈ additiveAMiddleFieldDomain C A x := by
  let y := additiveAMiddleArguments C Q A x v
  have hl : Q.room.certificate.layout y = additiveAMiddleTuple C A x v :=
    additiveAMiddleArguments_layout C Q A x v
  have he : Q.room.certificate.outerEndpoint y = additiveAMiddlePhysicalOuter C A x :=
    additiveAMiddleArguments_endpoint C Q hx A hA v hy
  have hlohi : additiveMiddleInner A (C.layout x).1 < additiveAMiddlePhysicalOuter C A x := by
    have hh : (Q.room.certificate.layout y).1 < Q.room.certificate.outerEndpoint y :=
      (Q.room.certificate.endpoint y hy).1
    simpa only [hl, he, additiveAMiddleTuple] using hh
  have hw : additiveAMiddlePoint C A x t ∈
      Icc (Q.room.certificate.layout y).1 (Q.room.certificate.outerEndpoint y) := by
    rw [hl, he]
    exact additiveASegmentPoint_mem S _ _ hlohi.le ht
  have hmem := additiveA_original_physical_argument_mem Q.room.certificate
    (additiveA_numerical_working_room Q.room) hy hw z hz
  rw [hl] at hmem
  change complexify (Fin.append (Fin.append (slowProfiles S.slow
      (additiveMiddleInner A (C.layout x).1)
      (additiveMiddleOuter A (C.layout x).1 (C.layout x).2.1 (C.layout x).2.2.1)
      (additiveAMiddlePoint C A x t) (additiveAMiddleTuple C A x v).2.2.2.1)
      (fun _ : Fin 1 => z)) (C.layout x).2.2.2.2.2) ∈ S.field.domain at hmem
  rw [additiveAMiddlePoint_profiles C Q hx A hA v hy ht] at hmem
  exact ⟨(additiveAMiddlePoint_bounds C Q hx A hA v hy ht).1, hmem⟩

end Hilbert16.RawPackets
