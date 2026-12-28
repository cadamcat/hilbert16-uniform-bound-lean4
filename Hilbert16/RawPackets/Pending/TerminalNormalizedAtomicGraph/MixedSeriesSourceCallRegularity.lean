import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWFieldRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSeriesArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSeriesDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSourceExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedRationalCharges
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedSeriesSourceExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedSeriesStripExpressions
import Hilbert16.TerminalAnnuli.LayerField
import Hilbert16.TerminalAnnuli.LayerKernel
/-! # Independent source argument regularity with preceding primitive calls -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Hilbert16.Blueprint

/-- The ordinary first operation and bounded exponential guard give
regularity of every independent source argument at once. No source
admission or graph identity is needed for this finite formula.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:724–778. -/
theorem mixedSeriesSourceExpressions_calls_regular
    {a b calls : ℕ} {K : ScalarKernel a} {S : MixedSpec} (C : MixedCertificate K S)
    (N : MixedChargeNormalization S) (P : Fin calls → PrimitiveCall b) (ι : Fin a ↪ Fin b) (v A : ℝ)
    (L : BoundedAnalyticOperation a) (z : Space b)
    (hL : (C.layout (fun j => z (ι j))).1 ≠ 0)
    (hq : N.clock (C.layout (fun j => z (ι j))).1 ≠ 0)
    (hs : |(A/N.clock (C.layout (fun j => z (ι j))).1)*
      (C.layout (fun j => z (ι j))).2.1| < 1)
    (hb : mixedIntegerSeriesLeft C N A (fun j => z (ι j)) ∈ Metric.ball L.center L.radius) :
    ∀ j, (mixedSeriesSourceExpressions C N P ι v A L j).RegularAt z :=
  mixedSeriesStateExpressions_regular C N P ι v A _ z hq
    (mixedSeriesFirstValueExpression_regular C N P ι A L z hL hq hs hb)

/-- A copied endpoint supplies its regularity guards by equality of the
entire independent tuple. This keeps the finite source formula abstract
from the construction of that tuple. Source: 10-terminal.tex:890–945. -/
theorem mixedSeriesSourceExpressions_calls_regular_of_copy
    {a b calls : ℕ} {K : ScalarKernel a} {S : MixedSpec} (C : MixedCertificate K S)
    (N : MixedChargeNormalization S) (P : Fin calls → PrimitiveCall b) (ι : Fin a ↪ Fin b) (v A : ℝ)
    (L : BoundedAnalyticOperation a) (z : Space b) (y : Space a)
    (hy : (fun j => z (ι j)) = y)
    (hcut : y ∈ mixedIntegerSeriesCutDomain C N A)
    (hb : mixedIntegerSeriesLeft C N A y ∈ Metric.ball L.center L.radius)
    (hs : |(A/N.clock (C.layout y).1)*(C.layout y).2.1| < 1) :
    ∀ j, (mixedSeriesSourceExpressions C N P ι v A L j).RegularAt z := by
  apply mixedSeriesSourceExpressions_calls_regular C N P ι v A L z
  · rw [hy]; exact (mixedIntegerSeriesCutDomain_length C N A hcut).ne'
  · rw [hy]; exact hcut.1.ne'
  · rw [hy]; exact hs
  · rw [hy]; exact hb

/-- Full endpoint-domain admission supplies the guards before any
concrete coordinate construction is unfolded.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:724–778. -/
theorem mixedSeriesSourceExpressions_calls_regular_of_domain
    {a b calls : ℕ} {K : ScalarKernel a} {S : MixedSpec} (C : MixedCertificate K S)
    {v : ℝ} {ξ : Space (mixedBoundedWParameterCount S)} (R : MixedBoundedWFieldRoom S v ξ)
    (N : MixedChargeNormalization S) (Q : MixedIntegerSource R N) (P : Fin calls → PrimitiveCall b) (ι : Fin a ↪ Fin b)
    (A : ℝ) (op : Bool → BoundedAnalyticOperation a) (z : Space b) (y : Space a)
    (hy : (fun j => z (ι j)) = y) (had : y ∈ mixedIntegerSeriesDomain C R N Q A op)
    (hs : |(A/N.clock (C.layout y).1)*(C.layout y).2.1| < 1) :
    ∀ j, (mixedSeriesSourceExpressions C N P ι v A (op true) j).RegularAt z :=
  mixedSeriesSourceExpressions_calls_regular_of_copy C N P ι v A (op true) z y hy had.1.1.1 had.1.1.2 hs

end Hilbert16.RawPackets
