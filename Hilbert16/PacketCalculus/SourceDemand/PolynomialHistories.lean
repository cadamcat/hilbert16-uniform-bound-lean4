import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.Eval
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.OfRestrictionSmaller
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketCentralOperation
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.LooseRequestControls
import Hilbert16.Blueprint.FlagCalculus.LooseSourceTuples
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.LabelGrowthShape
import Hilbert16.Blueprint.Systems
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.PolyAssemblyBase
import Hilbert16.PacketCalculus.PolyAvailability
import Hilbert16.PacketCalculus.PolynomialNextRequest
import Hilbert16.PacketCalculus.PreparedEvaluation
import Hilbert16.PacketCalculus.SourceDemand.CanonicalRequests
import Hilbert16.PacketCalculus.SourceDemand.CapSensitivity
import Hilbert16.PacketCalculus.SourceDemand.Pending.RestrictCapsGrowthExtension
import Hilbert16.PacketCalculus.SourceDemand.Pending.RestrictCapsSelf
import Hilbert16.PacketCalculus.SourceDemand.PolynomialPlan
import Hilbert16.PacketCalculus.SourceDemand.PolynomialRequests
import Hilbert16.PacketCalculus.SourceDemand.PolynomialResponse
/-!
# Actual base histories of captured polynomial families

The original base packet produces the anchor family at the actual
restricted base request. Polynomial histories retain those same base
histories and apply the map at the previously captured control demand.
Source: 03-separation.tex:1148–1166,1211–1287; 04-calculus.tex:288–310,704–794.
-/

noncomputable section

namespace Hilbert16.PacketCalculus.SourceDemand

open Hilbert16.Blueprint Set

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {s : ℕ}

/-- Produce the actual base families and their polynomial histories together
at the captured demand, retaining profiles, affine constraints and growth. -/
theorem polyCapturedProducedHistories (A : PacketTuple C s)
    (evalMap : ∀ i, LooseEvaluationMap C (A.core i)) (p : PacketPolynomial s) (D : PacketData C)
    (R : PacketRequest m n k b)
    (T : PacketTargets (polyOrdinaryTerminalCore A p)
      (polyCapturedPreparedPlan A evalMap p D R).working)
    (pd : ℕ) (Mc : Fin pd → Fin n → ℝ)
    (hT : ∀ q, OrdinaryConstraint b Mc (fun j => (T.point q (Fin.castAdd k j) : ℂ))) :
    ∃ (I_C : IndependentAnchorTests
        (T.ofRestrictionSmaller (polyOrdinaryCentralOperation A p).restriction
          (show (polyCapturedPreparedPlan A evalMap p D R).working.ordinary.smaller ⊆
            (D.plan (polyCapturedBaseRequest A evalMap p D R)).working.ordinary.smaller
            from Set.Subset.rfl))
        (D.plan (polyCapturedBaseRequest A evalMap p D R)).comparisons)
      (history : ℕ → PolyHistory A evalMap p D),
      Nonempty (OrdinaryAnchorProfileData I_C) ∧
      (∀ q z, OrdinaryConstraint b Mc ((I_C.family.test q).ordinary.value z)) ∧
      Nonempty (DifferentiatedPacketBounds I_C.family I_C.evaluation) ∧
      Nonempty (UniformAnchorGeometry I_C) ∧ I_C.family.UniformForwardThresholds ∧
      (∀ q (i : Fin m) (u : ℝ), (I_C.family.test q).geometry.commonStart < u →
        (I_C.family.test q).path.referenceLog i u ≤
          D.uniform_forward_anchors.rateConstant * (I_C.family.test q).path.rate i u) ∧
      (∀ L : PacketRequest m n k b, L.GrowthExtension (polyCapturedBaseRequest A evalMap p D R) →
        PacketLabelGrowth I_C.family I_C.evaluation L (D.uniform_forward_anchors.growthBound L)) ∧
      ∀ q, (history q).request = polyDemandCapture A p D R ∧
        (D.availability.state (history q).baseHistory).request =
          (D.plan (polyCapturedBaseRequest A evalMap p D R)).working ∧
        HEq ((D.availability.state (history q).baseHistory).family.test ()) (I_C.family.test q) ∧
        ((D.availability.state (history q).baseHistory).evaluation ()).lift =
          (I_C.evaluation q).lift ∧
        ∀ L : PacketRequest m n k b,
          L.GrowthExtension (polyCapturedBaseRequest A evalMap p D R) →
          PacketLabelGrowth (D.availability.state (history q).baseHistory).family
            (D.availability.state (history q).baseHistory).evaluation L
            (D.uniform_forward_anchors.growthBound L) := by
  let U := withUniformCaps R 1 zero_lt_one
  let base := polyCapturedBaseRequest A evalMap p D R
  let prep := polyPrep A evalMap p D U
  let prepActual := restrictCaps prep R.maximumJoinEpsilon R.maximumJoinEpsilon_positive
  have hExt : prepActual.GrowthExtension base :=
    restrictCaps_growthExtension (polyPrepared_growthExtension_base A evalMap p D U)
      R.maximumJoinEpsilon R.maximumJoinEpsilon_positive
  have hK : D.uniform_forward_anchors.growthBound prepActual =
      D.uniform_forward_anchors.growthBound prep :=
    D.uniform_forward_anchors.growthBound_sameShape prepActual prep ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨I_C, hProfile, hsub, hB, hG, hU, hrate, hgrowth, history_C, hh⟩ :=
    D.uniform_forward_anchors.subspace_produce pd Mc base
      (T.ofRestrictionSmaller (polyOrdinaryCentralOperation A p).restriction
        (show (polyCapturedPreparedPlan A evalMap p D R).working.ordinary.smaller ⊆
          (D.plan base).working.ordinary.smaller from Set.Subset.rfl)) hT
  let history : ℕ → PolyHistory A evalMap p D := fun q =>
    { request := polyDemandCapture A p D R
      zeros := listsFixedZeros_polyControlWorking A p D (withUniformCaps R 1 zero_lt_one)
      baseHistory := history_C q
      prep_refines := by
        rw [(hh q).1, polyDemandPrep_eq]
        exact (restrictCaps_refines_self _ R.maximumJoinEpsilon
          R.maximumJoinEpsilon_positive).trans (D.plan base).refines
      joins_eq := by
        rw [(hh q).1]
        exact (D.availability.initial_joins base).trans
          ((polyOrdinaryEvaluationMap (polySourceTuple A evalMap) p).controlsLoose
            (polyDemandCapture A p D R)).retainedJoins
      growth := by
        rw [polyDemandPrep_eq]
        have hg := (hh q).2.2.2 prepActual hExt
        rw [hK] at hg
        exact PacketLabelGrowth.raiseSideWeight
          (PacketLabelGrowth.of_sameShape (L := prep) (L' := prepActual)
            ⟨rfl, rfl, rfl, rfl⟩ hg) }
  exact ⟨I_C, history, hProfile, hsub, hB, hG, hU, hrate, hgrowth,
    fun q => ⟨rfl, (hh q).1, (hh q).2.1, (hh q).2.2.1, (hh q).2.2.2⟩⟩

end Hilbert16.PacketCalculus.SourceDemand
