import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Division
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaResult
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.NormalizationSizes
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Threshold
import Hilbert16.CleanRoom.Tools.RecursionOrder
import Hilbert16.CleanRoom.Tools.VisibleOrderOne
import Hilbert16.CleanRoom.Unit
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Visibility and sign selection for the normalized simple zero -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.InductionCases

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}

/-- The order-one quotient tends to zero but is visible whenever
the distinguished scalar is visible. The sign of its nonzero values
can then be fixed by a cofinal selection. -/
theorem signed_normalization : SignedNormalization source := by
  intro calculus X i δ order seen
  obtain ⟨nz,g,an,coeff,lower,top⟩ := order
  obtain ⟨ok,pos,can,⟨L⟩,normalized,actual⟩ := X.leading_normalization calculus i nz
  let R := (X.history.packet (X.division i nz)).get ok
  have res := X.history.packet_result _ (Option.some_get ok).symm
  have vanish : g X.b = 0 := by
    simpa only [iteratedFDeriv_zero_apply] using lower 0 Nat.zero_lt_one (0 : Space X.n)
  have t := limit_at_anchors (P := X.field) (A := X.anchors) res.1 L true
  rw [normalized true, coeff true] at t
  change Tendsto _ _ (𝓝 (g X.b : ℂ)) at t
  rw [vanish, Complex.ofReal_zero] at t
  have real := (Complex.continuous_re.tendsto 0).comp t
  change Tendsto _ atTop (𝓝 (0 : ℝ)) at real
  have lim : Tendsto (normalizedSamples X i nz) atTop (𝓝 0) := by
    refine real.congr' ?_
    filter_upwards [PacketFormula.result_tail X.slots X.anchors res] with a ha
    exact res.2.2.1 ha
  have bound : ∀ᶠ a in atTop, |X.samples i a| ≤ |normalizedSamples X i nz a| := by
    filter_upwards [PacketFormula.result_tail X.slots X.anchors res,
      monomial_eventually_le X.field X.anchors (X.first_nonnegative i nz)] with a ha hb
    have fact : X.samples i a = X.leadingSize i nz a * normalizedSamples X i nz a := by
      exact (actual _ ha).trans (congrArg (X.leadingSize i nz a * ·) (res.2.2.1 ha))
    rw [fact, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) hb
  obtain ⟨e,he,hseen⟩ := seen
  have vis : Visible δ (normalizedSamples X i nz) :=
    ⟨e,he,(hseen.and bound).mono fun _ h => h.1.trans h.2⟩
  obtain ⟨sign,s,hs,signed⟩ :=
    Hilbert16.EliminationCharts.signed_nonzero_subsequence _ vis.nonzero
  exact ⟨nz,s,hs,sign,lim,signed,vis.reindex s hs⟩

/-- Only the actual signed promotion remains after the numerical
selection. -/
theorem simple_visible_of_promotion (origin : RootCertificate P A)
    (promote : DirectSignedPromotion origin) : SimpleVisible origin :=
  simple_visible_of_signed_promotion origin signed_normalization promote

#print axioms signed_normalization
#print axioms simple_visible_of_promotion

end Hilbert16.CleanRoom.InductionCases
