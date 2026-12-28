import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.Normalization.Nonempty
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SeparationResults
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PacketTargetValues
import Hilbert16.CleanRoom.Calculus.PreparedRouteFrozenLimit
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledBounds
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledLeadingDivision
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootStart
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedProducts
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.Calculus.ZeroTargets
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.NormalizationSizes
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.EliminationCharts.PacketReferenceTargets
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The leading exponent of a bounded quotient on a scheduled graph -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.Retest
open Hilbert16.CleanRoom.PacketFormula Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open Hilbert16.EliminationCharts
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}

def scheduledSamples (X : ScheduledPreparedEndpoint source) (i : Fin (X.d + 1)) (a : ℕ) :=
  (X.slots i).value (X.anchors.point a)

/-- Separation transfers eventual nonvanishing of the hit samples to
the formal paired data. Source: `05-elimination.tex:593–597,687–690`. -/
theorem scheduled_nonzero_data (X : ScheduledPreparedEndpoint source)
    (i : Fin (X.d + 1)) (nonzero : ∀ᶠ a in atTop, scheduledSamples X i a ≠ 0) :
    ¬ (X.slots i).core.tree.array.IsZero := by
  intro zero
  let W := packetRestriction_regime_tail (X.chain.rawReady.2.2.1 i) X.anchors 0
    (fun a => (X.chain.rawReady.2.2.2 i).symm.subset (X.anchors.admissible a))
  obtain ⟨R, _, hR⟩ := realZeroSeparation (X.chain.rawReady.1.complex i).choose zero
    (PacketRequest.nonempty X.m X.n X.k X.b).some
  have vanishes : ∀ᶠ a in atTop, (X.slots i).value (W.point a) = 0 := by
    apply packetRegime_eventually_of_targets W R (fun x => (X.slots i).value x = 0)
    intro targets
    exact (hR targets).mono fun a ha =>
      PacketTargets.value_zero_of_centralValue_zero (P := X.slots i) targets a ha
  have impossible : ∀ᶠ _ : ℕ in atTop, False := by
    filter_upwards [nonzero, vanishes] with a ha hz
    change (X.slots i).value (X.anchors.point (a + 0)) = 0 at hz
    rw [add_zero] at hz
    exact ha hz
  exact impossible.exists.choose_spec

/-- A bounded monomial division with a nonzero limit on the selected
hits identifies its exponent as the first paired exponent of the scalar.
It also reads the common leading germ of both sides. Source:
`04-calculus.tex:197–205`; `05-elimination.tex:691–706,790–800,818–869`. -/
theorem scheduled_leading_of_bounded_quotient (formation : ScheduledPreparedFormationOn source)
    (E : ScheduledPreparedEndpoint source) (i : Fin (E.d + 1)) (η : FlagExponent E.m)
    (bounded : BoundedNear E.anchors.point E.b
      (value E.slots (.mul (.base i) (.monomial (-exponentCoordinates E.m η)))))
    {u : ℝ} (nonzero : u ≠ 0)
    (limit : Tendsto (fun a => scheduledSamples E i a / (E.slots 0).monomial η (E.anchors.point a))
      atTop (𝓝 u)) :
    FirstPairedExponent (E.slots i).core η ∧
      ∃ (g : Space E.n → ℝ) (an : AnalyticAt ℝ g E.b),
        (∀ s, ((E.slots i).core.tree.array s).coeff η = realCoefficientGerm g an) ∧ g E.b = u := by
  have hitNonzero : ∀ᶠ a in atTop, scheduledSamples E i a ≠ 0 := by
    have divided := limit.eventually (isOpen_ne.mem_nhds nonzero)
    exact divided.mono fun a ha zero => ha (by rw [zero, zero_div])
  obtain ⟨ν, first⟩ := first_paired_exponent (E.slots i).core
    (scheduled_nonzero_data E i hitNonzero)
  obtain ⟨read, order, coeff⟩ := ScheduledPreparedFormationOn.shift_read formation E i ν η first
  obtain ⟨L⟩ := read.ordinary_limit (read.positive_of_bound bounded)
  have tends := OrdinaryPacketLimit.tendsto_of_frozen (A := E.anchors) L
    read.restriction read.value_on_result E.anchors.point id strictMono_id E.anchors.ordinary_converges
    (fun _ => rfl)
  have tends' : Tendsto (fun a => scheduledSamples E i a / (E.slots 0).monomial η (E.anchors.point a))
      atTop (𝓝 (L.value E.b)) := by
    refine tends.congr fun a => ?_
    simp only [scheduledSamples, value, PacketFormula.eval,
      RealPacketField.monomial, div_eq_mul_inv, ← Real.exp_neg, Pi.neg_apply, neg_mul,
      Finset.sum_neg_distrib, neg_neg]
  have valueEq := tendsto_nhds_unique tends' limit
  have unit : L.value E.b ≠ 0 := valueEq.trans_ne nonzero
  have atZero : ((read.next.fields read.slot).core.tree.array true).coeff 0 ≠ 0 := by
    intro h
    rw [L.zero_coefficient] at h
    have eq : ((fun t => (L.value t : ℂ)) : Germ (𝓝 E.b) ℂ) =
        ((fun _ : Space E.n => (0 : ℂ)) : Germ (𝓝 E.b) ℂ) := congrArg Subtype.val h
    exact unit (Complex.ofReal_injective ((Germ.coe_eq.mp eq).self_of_nhds.trans Complex.ofReal_zero.symm))
  have same : ν - η = 0 := by
    rcases lt_trichotomy (ν - η) 0 with lt | eq | gt
    · obtain ⟨s, hs⟩ := order.1
      exact (hs (read.positive_of_bound bounded s (ν - η) lt)).elim
    · exact eq
    · exact (atZero (order.2 true 0 gt)).elim
  have leading (s : Bool) : ((E.slots i).core.tree.array s).coeff ν = realCoefficientGerm L.value L.analytic_at := by
    rw [same] at coeff
    exact (coeff s).symm.trans (L.zero_coefficient s)
  have exactExponent : ν = η := sub_eq_zero.mp same
  subst η
  exact ⟨first, L.value, L.analytic_at, leading, valueEq⟩

#print axioms scheduled_nonzero_data
#print axioms scheduled_leading_of_bounded_quotient

end Hilbert16.CleanRoom.Route
