import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.Charge.Chart
import Hilbert16.MixedLayers.Charge.Pending.LeadTransition.RetainedCharge
import Hilbert16.MixedLayers.Charge.Plan
import Hilbert16.MixedLayers.Charge.RawJet
import Hilbert16.MixedLayers.ComparablePresentation
import Hilbert16.OneRateLayers.FlagChart
/-! # Finitely many nonnegative charges below the leading cutoff -/

noncomputable section

namespace Hilbert16.MixedLayers.ChargeLeadTransition

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {G : MixedTreeCoefficients S} {c₀ : ℝ} {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

/-- The nonnegative charges below the leading cutoff form a finite set independent of the input. -/
theorem low_charges_finite (X : MixedChargeChart G c₀ word A) (array : PairedArray m n b)
    (R' : PacketRequest m n k b) (t : TransitionRequest m)
    (ht : t ∈ (X.plan array R').working.transitions)
    (hj : t.band = mixedLeadNode A) (hpre : t.prefixValues = 0) :
    {ν : ℝ | ν ∈ X.chargeSet ∧ 0 ≤ ν ∧ ν < (max 0 t.budget + 1) / mixedLeadCoeff A}.Finite := by
  classical
  let terms := ((X.plan array R').truncation t ht).terms
  apply (terms.image (fun c => c / mixedLeadCoeff A)).finite_toSet.subset
  rintro ν ⟨hmem, hnn, hlt⟩
  apply Finset.mem_image.mpr
  refine ⟨ν * mixedLeadCoeff A, charge_retained X array R' t ht hj hpre ν hnn hmem hlt, ?_⟩
  exact mul_div_cancel_right₀ ν (mixedLeadCoeff_pos A).ne'

/-- The low-charge sum is an ordinary finite sum over its nonnegative charges. -/
theorem low_chargeSum_eq_sum (X : MixedChargeChart G c₀ word A) (N : ℝ) (charges : Finset ℝ)
    (hcharges : ∀ ν, ν ∈ charges ↔ ν ∈ X.chargeSet ∧ 0 ≤ ν ∧ ν < N)
    (x : ComplexSpace (n + k)) :
    (∑ᶠ ν ∈ {ν : ℝ | ν ∈ X.chargeSet ∧ ν < N},
      (if hν : 0 ≤ ν then (X.pres ν hν).chargePart x else 0)) =
    ∑ ν ∈ charges, (if hν : 0 ≤ ν then (X.pres ν hν).chargePart x else 0) := by
  classical
  apply finsum_mem_eq_sum_of_inter_support_eq
  ext ν
  simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Finset.mem_coe, hcharges,
    Function.mem_support]
  by_cases hν : 0 ≤ ν
  · simp only [hν, true_and]
  · simp [hν]

end Hilbert16.MixedLayers.ChargeLeadTransition
