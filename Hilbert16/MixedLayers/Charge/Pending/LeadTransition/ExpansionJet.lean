import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedLibraryBounds
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedTreeLibrarySize
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientBox
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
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
import Hilbert16.MixedLayers.Charge.Chart
import Hilbert16.MixedLayers.Charge.Pending.LeadTransition.RemainderJet
import Hilbert16.MixedLayers.Charge.Plan
import Hilbert16.MixedLayers.Charge.RawJet
import Hilbert16.MixedLayers.Charge.TransitionDefs
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.ComparableDomain
import Hilbert16.MixedLayers.ComparablePassage
import Hilbert16.MixedLayers.ComparablePresentation
import Hilbert16.MixedLayers.Rooms
import Hilbert16.OneRateLayers.ChartRestriction
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerRawDefs
/-! # The charge expansion at its planned detuning radius -/

noncomputable section

namespace Hilbert16.MixedLayers.ChargeLeadTransition

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {G : MixedTreeCoefficients S} {c₀ : ℝ} {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

/-- The planned detuning radius is the radius of the expansion witness at the leading cutoff.
The multiplicative bound can be chosen nonnegative. -/
theorem expansion_at_detuningRadius (X : MixedChargeChart G c₀ word A) (t : TransitionRequest m) :
    ∃ K₁ L₀ : ℝ, 0 ≤ K₁ ∧ ∀ x ∈ mixedCentralDomain X.passage X.data,
      (∀ ν (hν : 0 ≤ ν), ν ∈ X.chargeSet →
        ν < (max 0 t.budget + 1) / mixedLeadCoeff A → x ∈ (X.pres ν hν).extractDomain 0) →
      L₀ ≤ ((X.data.point x).1.1).re →
      ‖(X.data.point x).1.1‖ ≤ ((X.data.point x).1.1).re ^ 2 →
      ‖(X.data.point x).1.2 - (c₀ : ℂ) * (X.data.point x).1.1‖ ≤
        X.detuningRadius t * ‖(X.data.point x).1.1‖ →
      |((X.data.point x).1.2 - (c₀ : ℂ) * (X.data.point x).1.1).re| ≤
        X.detuningRadius t * ((X.data.point x).1.1).re →
      ‖mixedComplexJet X.passage C word (X.data.point x) -
        ∑ᶠ ν ∈ {ν : ℝ | ν ∈ X.chargeSet ∧ ν < (max 0 t.budget + 1) / mixedLeadCoeff A},
          (if hν : 0 ≤ ν then (X.pres ν hν).chargePart x else 0)‖ ≤
        K₁ * Real.exp (-(((max 0 t.budget + 1) / mixedLeadCoeff A -
          1 / (8 * mixedLeadCoeff A)) * ((X.data.point x).1.1).re)) := by
  let E := X.expansion ((max 0 t.budget + 1) / mixedLeadCoeff A)
    (1 / (8 * mixedLeadCoeff A)) 2
    (div_pos one_pos (mul_pos (by norm_num) (mixedLeadCoeff_pos A)))
  refine ⟨max 0 E.choose, max 0 E.choose_spec.choose, le_max_left _ _, ?_⟩
  intro x hx hroot hlarge hpower hdet hredet
  have hxbase : x ∈ mixedCentralDomain X.passage X.baseData :=
    ⟨((X.baseData.mem_restrict_ordinaryDomain X.radius X.radius_pos).mp hx.1).1, hx.2⟩
  have hbound := E.choose_spec.choose_spec.choose_spec.2 x hxbase hroot
    ((le_max_right _ _).trans hlarge) hpower
    (hdet.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _)))
    (hredet.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) ((le_max_left _ _).trans hlarge)))
  exact hbound.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)

/-- The expansion and the local charge identity reduce every transition jet to clock and domain
estimates on a ball, with half a unit of exponential decay reserved for its Cauchy cost. -/
theorem transition_jet_bound_of_expansion_ball (X : MixedChargeChart G c₀ word A)
    (array : PairedArray m n b) (R' : PacketRequest m n k b) (t : TransitionRequest m)
    (ht : t ∈ (X.plan array R').working.transitions) (harray : array = X.array)
    (hpres : ¬ labelAbsent (X.jet array).tree t.sign ⟨t.band.castSucc, t.prefixValues⟩)
    (hj : t.band = mixedLeadNode A) (hpre : t.prefixValues = 0) :
    ∃ K₁ L₀ : ℝ, 0 ≤ K₁ ∧ ∀ (x : ComplexSpace (n + k)) (r s : ℝ), 0 < r →
      complexOrdinaryPart x ∈ X.planRoom array
        (buildInitialSourcePlan ((X.jet array).toCore X.nodes_pos) R').toPlannedPacketRequest.working →
      (∀ c ∈ ((X.plan array R').truncation t ht).terms, ∀ hν : 0 ≤ c / mixedLeadCoeff A,
        x ∈ (X.pres (c / mixedLeadCoeff A) hν).extractDomain (t.band.val + 1)) →
      Metric.ball x r ⊆ mixedCentralDomain X.passage X.data →
      (∀ ν (hν : 0 ≤ ν), ν ∈ X.chargeSet → ν < (max 0 t.budget + 1) / mixedLeadCoeff A →
        Metric.ball x r ⊆ (X.pres ν hν).extractDomain 0) →
      (∀ y ∈ Metric.ball x r,
        L₀ ≤ ((X.data.point y).1.1).re ∧
        ‖(X.data.point y).1.1‖ ≤ ((X.data.point y).1.1).re ^ 2 ∧
        ‖(X.data.point y).1.2 - (c₀ : ℂ) * (X.data.point y).1.1‖ ≤
          X.detuningRadius t * ‖(X.data.point y).1.1‖ ∧
        |((X.data.point y).1.2 - (c₀ : ℂ) * (X.data.point y).1.1).re| ≤
          X.detuningRadius t * ((X.data.point y).1.1).re ∧
        (t.budget + 1 / 2) * s ≤
          ((max 0 t.budget + 1) / mixedLeadCoeff A - 1 / (8 * mixedLeadCoeff A)) *
            ((X.data.point y).1.1).re) →
      ∀ wd : List (ComplexDerivativeSlot (n + k)),
        ‖complexIndependentJet wd
          (X.transitionFun array t ((X.plan array R').truncation t ht).terms) x‖ ≤
          (K₁ * Real.exp (-(t.budget + 1 / 2) * s)) /
            (r / ((wd.length : ℝ) + 1)) ^ wd.length := by
  obtain ⟨K₁, L₀, hK₁, hbound⟩ := expansion_at_detuningRadius X t
  refine ⟨K₁, L₀, hK₁, ?_⟩
  intro x r s hr hx hchild hcentral hroot hclock wd
  apply transition_jet_bound_of_ball X array R' t ht harray hpres hj hpre x r
    (K₁ * Real.exp (-(t.budget + 1 / 2) * s)) hr hx hchild hcentral hroot _ wd
  intro y hy
  obtain ⟨hlarge, hpower, hdet, hredet, hdecay⟩ := hclock y hy
  have hnorm := hbound y (hcentral hy) (fun ν hν hmem hlt => hroot ν hν hmem hlt hy)
    hlarge hpower hdet hredet
  refine hnorm.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hK₁)
  linarith

end Hilbert16.MixedLayers.ChargeLeadTransition
