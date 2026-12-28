import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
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
import Hilbert16.ExactZeroCharts.ComplexJetCauchy
import Hilbert16.MixedLayers.Charge.Chart
import Hilbert16.MixedLayers.Charge.Pending.LeadTransition.ChargeAnalytic
import Hilbert16.MixedLayers.Charge.Pending.LeadTransition.LocalIdentity
import Hilbert16.MixedLayers.Charge.Pending.LeadTransition.LowCharges
import Hilbert16.MixedLayers.Charge.Plan
import Hilbert16.MixedLayers.Charge.RawJet
import Hilbert16.MixedLayers.Charge.TransitionDefs
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.ComparablePresentation
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerRawDefs
/-! # Cauchy bounds for the leading charge remainder -/

noncomputable section

namespace Hilbert16.MixedLayers.ChargeLeadTransition

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {G : MixedTreeCoefficients S} {c₀ : ℝ} {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

/-- At the centre of an analytic ball, a jet of order `q` costs the inverse `q`th power of a
radius share of size `r / (q + 1)`. -/
theorem jet_bound_at_centre {d : ℕ} {f : ComplexSpace d → ℂ} {x : ComplexSpace d}
    {r M : ℝ} (hr : 0 < r) (hana : AnalyticOnNhd ℂ f (Metric.ball x r))
    (hbnd : ∀ y ∈ Metric.ball x r, ‖f y‖ ≤ M) (wd : List (ComplexDerivativeSlot d)) :
    ‖complexIndependentJet wd f x‖ ≤ M / (r / ((wd.length : ℝ) + 1)) ^ wd.length := by
  have hden : (0 : ℝ) < (wd.length : ℝ) + 1 := by positivity
  have hδ : 0 < r / ((wd.length : ℝ) + 1) := div_pos hr hden
  apply ExactZeroCharts.complexIndependentJet_bound_of_ball hana hbnd wd hδ
  apply Metric.mem_ball_self
  have hshare : ((wd.length : ℝ) + 1) * (r / ((wd.length : ℝ) + 1)) = r := by
    field_simp
  nlinarith

/-- A uniform bound on the continued charge remainder gives the transition's jet bound. The
terminal coefficient identity is required only near the centre. -/
theorem transition_jet_bound_of_ball (X : MixedChargeChart G c₀ word A)
    (array : PairedArray m n b) (R' : PacketRequest m n k b) (t : TransitionRequest m)
    (ht : t ∈ (X.plan array R').working.transitions) (harray : array = X.array)
    (hpres : ¬ labelAbsent (X.jet array).tree t.sign ⟨t.band.castSucc, t.prefixValues⟩)
    (hj : t.band = mixedLeadNode A) (hpre : t.prefixValues = 0)
    (x : ComplexSpace (n + k)) (r M : ℝ) (hr : 0 < r)
    (hx : complexOrdinaryPart x ∈ X.planRoom array
      (buildInitialSourcePlan ((X.jet array).toCore X.nodes_pos) R').toPlannedPacketRequest.working)
    (hchild : ∀ c ∈ ((X.plan array R').truncation t ht).terms, ∀ hν : 0 ≤ c / mixedLeadCoeff A,
      x ∈ (X.pres (c / mixedLeadCoeff A) hν).extractDomain (t.band.val + 1))
    (hcentral : Metric.ball x r ⊆ mixedCentralDomain X.passage X.data)
    (hroot : ∀ ν (hν : 0 ≤ ν), ν ∈ X.chargeSet →
      ν < (max 0 t.budget + 1) / mixedLeadCoeff A →
        Metric.ball x r ⊆ (X.pres ν hν).extractDomain 0)
    (hbnd : ∀ y ∈ Metric.ball x r,
      ‖mixedComplexJet X.passage C word (X.data.point y) -
        ∑ᶠ ν ∈ {ν : ℝ | ν ∈ X.chargeSet ∧ ν < (max 0 t.budget + 1) / mixedLeadCoeff A},
          (if hν : 0 ≤ ν then (X.pres ν hν).chargePart y else 0)‖ ≤ M)
    (wd : List (ComplexDerivativeSlot (n + k))) :
    ‖complexIndependentJet wd
      (X.transitionFun array t ((X.plan array R').truncation t ht).terms) x‖ ≤
        M / (r / ((wd.length : ℝ) + 1)) ^ wd.length := by
  classical
  let low := {ν : ℝ | ν ∈ X.chargeSet ∧ 0 ≤ ν ∧
    ν < (max 0 t.budget + 1) / mixedLeadCoeff A}
  have hfin : low.Finite := low_charges_finite X array R' t ht hj hpre
  have hcharges : ∀ ν, ν ∈ hfin.toFinset ↔ ν ∈ X.chargeSet ∧ 0 ≤ ν ∧
      ν < (max 0 t.budget + 1) / mixedLeadCoeff A := fun ν => hfin.mem_toFinset
  have hana := remainder_analyticOnNhd X _ hfin.toFinset hcharges (Metric.ball x r)
    hcentral hroot
  rw [transition_jet_eq_chargeSum X array R' t ht harray hpres hj hpre x hx hchild wd]
  exact jet_bound_at_centre hr hana hbnd wd

end Hilbert16.MixedLayers.ChargeLeadTransition
