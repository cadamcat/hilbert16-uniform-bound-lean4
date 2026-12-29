import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.ConcreteAdditiveAMiddle
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveMiddleFixedScale
/-! # A concrete plan on the original infinite-ratio middle source

The middle library is chosen before the cut. Its concrete plan stays with
that library; the cohort field is only the projection stored on the source.
Source: 10-terminal.tex:316–330,890–945,973–1029;
11-counting.tex:724–778,838–871; 04-calculus.tex:95–158.
-/

noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.BoxKernels
open scoped Topology

theorem additiveA_layout_inner_clock {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec}
    (C : AdditiveACertificate K S) (x : Space a) :
    (PrimitiveCertificate.additiveA S C).clock 0 x = (C.layout x).1 := by
  simp [PrimitiveCertificate.clock]

theorem additiveA_layout_clock_ratio {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec}
    (C : AdditiveACertificate K S) (x : Space a) :
    (PrimitiveCertificate.additiveA S C).clock 1 x /
        (PrimitiveCertificate.additiveA S C).clock 0 x =
      (C.layout x).2.1 / (C.layout x).1 := by
  simp [PrimitiveCertificate.clock]

theorem additiveA_layout_outer_clock {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec}
    (C : AdditiveACertificate K S) (x : Space a) :
    (PrimitiveCertificate.additiveA S C).clock 1 x = (C.layout x).2.1 := by
  simp [PrimitiveCertificate.clock]

def additiveA_outer_linear {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec}
    (C : AdditiveACertificate K S) : Space a →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ _).comp
    ((ContinuousLinearMap.snd ℝ ℝ _).comp C.layout.toContinuousLinearMap)

theorem additiveA_outer_linear_eval {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec}
    (C : AdditiveACertificate K S) (x : Space a) :
    additiveA_outer_linear C x = (C.layout x).2.1 := rfl

theorem additiveA_remaining_outer_diverges {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec}
    (C : AdditiveACertificate K S) (sequence : ℕ → Space a)
    (h : ∀ c : ℝ, Tendsto (fun n => (PrimitiveCertificate.additiveA S C).clock 1 (sequence n) -
      c * (PrimitiveCertificate.additiveA S C).clock 0 (sequence n)) atTop atTop) :
    Tendsto (fun n => additiveA_outer_linear C (sequence n)) atTop atTop := by
  have h0 := h 0
  simp only [zero_mul, sub_zero] at h0
  have houter : Tendsto (fun n => (C.layout (sequence n)).2.1) atTop atTop :=
    h0.congr' (Filter.Eventually.of_forall fun n => additiveA_layout_outer_clock C (sequence n))
  exact houter.congr' (Filter.Eventually.of_forall fun n =>
    (additiveA_outer_linear_eval C (sequence n)).symm)

end Hilbert16.RawPackets
