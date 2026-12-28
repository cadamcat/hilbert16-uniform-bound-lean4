import Hilbert16.AdditiveA.Pending.InnerClockLimit
import Hilbert16.AdditiveA.Pending.TerminalAnalytic
import Hilbert16.AdditiveA.TerminalArray
import Hilbert16.AdditiveA.TerminalPositive
import Hilbert16.AdditiveA.TerminalSummable
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
/-!
# Regularity of the additive terminal arrays

Along the saturated reference flag of a chart, a later participating node of a
primary clock is negligible against its leading node, so the unit part `Θ` of
every primary clock is strictly positive and its powers are summable. A bounded
inner clock stays beyond the threshold, the bounded arguments stay in the closed
input box, and admissible coefficient functions are analytic there. The small
arguments of the expansion are strictly positive and all other formal factors
involve only nodes after the leading node of the outer clock, at which the
charge shift has a positive exponent; at each charge finitely many prefactors
occur, so the coefficient-weighted terminal families are summable.

Source: `06-additive.tex:1185–1252,1394–1434`; `02-flags.tex:17–49`.
-/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open Hilbert16.Retest (CoefficientArray FlagExponent PrefixLeftFinite)
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec} {C : AdditiveACertificate K S}

/-- Admissible terminal data are regular on every admitted substitution. -/
theorem additiveA_terminal_regular {X : AdditiveATerminalData a} (hX : X.Admissible C)
    (G : PrimitiveFlagMap (.additiveA S C) D) (word : List (Fin a)) :
    AdditiveATerminalRegular X G word where
  unit_summable := fun _ r _ => primaryUnitPart_summable (G.primary r)
  inner_positive := fun _ hv =>
    lt_of_lt_of_le (zero_lt_one.trans C.threshold_large) (additiveA_innerClock_limit G hv)
  large_summable := fun _ hr sign => additiveA_large_summable hX G hr word sign
  bounded_summable := fun _ hv sign => additiveA_bounded_summable hX G hv word sign
  large_analytic := fun _ _ sign p => (additiveA_terminal_analytic hX G word sign).1 p
  bounded_analytic := fun _ hv sign p => (additiveA_terminal_analytic hX G word sign).2 hv p

end Hilbert16.AdditiveA
