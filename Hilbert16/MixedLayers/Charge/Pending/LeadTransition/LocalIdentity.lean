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
import Hilbert16.MixedLayers.Charge.Chart
import Hilbert16.MixedLayers.Charge.Pending.LeadTransition.FiniteSum
import Hilbert16.MixedLayers.Charge.Plan
import Hilbert16.MixedLayers.Charge.RawJet
import Hilbert16.MixedLayers.Charge.TransitionDefs
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.ComparablePresentation
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.Pending.ExtractDomainOpen
import Hilbert16.OneRateLayers.Pending.OrdinaryPreimageOpen
/-! # Local transition and jet identities at the leading node -/

noncomputable section

namespace Hilbert16.MixedLayers.ChargeLeadTransition

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {G : MixedTreeCoefficients S} {c₀ : ℝ} {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

/-- Independent jets agree near any point where their underlying functions agree near that point. -/
theorem jet_eventuallyEq {d : ℕ} {f g : ComplexSpace d → ℂ} {x : ComplexSpace d}
    (hfg : f =ᶠ[nhds x] g) (wd : List (ComplexDerivativeSlot d)) :
    complexIndependentJet wd f =ᶠ[nhds x] complexIndependentJet wd g := by
  induction wd with
  | nil => exact hfg
  | cons slot wd ih =>
    filter_upwards [ih.fderiv (𝕜 := ℝ)] with y hy
    simp only [complexIndependentJet]
    rw [hy]

/-- The leading transition agrees locally with the passage minus the low-charge sum. Only the
centre must lie in the plan room; no uniform ball inside a terminal coefficient component is needed. -/
theorem transition_eventuallyEq_chargeSum (X : MixedChargeChart G c₀ word A)
    (array : PairedArray m n b) (R' : PacketRequest m n k b) (t : TransitionRequest m)
    (ht : t ∈ (X.plan array R').working.transitions) (harray : array = X.array)
    (hpres : ¬ labelAbsent (X.jet array).tree t.sign ⟨t.band.castSucc, t.prefixValues⟩)
    (hj : t.band = mixedLeadNode A) (hpre : t.prefixValues = 0) (x : ComplexSpace (n + k))
    (hx : complexOrdinaryPart x ∈ X.planRoom array
      (buildInitialSourcePlan ((X.jet array).toCore X.nodes_pos) R').toPlannedPacketRequest.working)
    (hdom : ∀ c ∈ ((X.plan array R').truncation t ht).terms, ∀ hν : 0 ≤ c / mixedLeadCoeff A,
      x ∈ (X.pres (c / mixedLeadCoeff A) hν).extractDomain (t.band.val + 1)) :
    X.transitionFun array t ((X.plan array R').truncation t ht).terms =ᶠ[nhds x]
      (fun y => mixedComplexJet X.passage C word (X.data.point y) -
        ∑ᶠ ν ∈ {ν : ℝ | ν ∈ X.chargeSet ∧ ν < (max 0 t.budget + 1) / mixedLeadCoeff A},
          (if hν : 0 ≤ ν then (X.pres ν hν).chargePart y else 0)) := by
  classical
  let terms := ((X.plan array R').truncation t ht).terms
  have hedom : ∀ᶠ y in nhds x, ∀ c ∈ terms, ∀ hν : 0 ≤ c / mixedLeadCoeff A,
      y ∈ (X.pres (c / mixedLeadCoeff A) hν).extractDomain (t.band.val + 1) := by
    apply (Filter.eventually_all_finset terms).mpr
    intro c hc
    by_cases hν : 0 ≤ c / mixedLeadCoeff A
    · filter_upwards [((X.pres _ hν).isOpen_extractDomain (t.band.val + 1)).mem_nhds
        (hdom c hc hν)] with y hy
      intro hν'
      exact hy
    · exact Filter.Eventually.of_forall fun y hν' => False.elim (hν hν')
  have heplan : ∀ᶠ y in nhds x, complexOrdinaryPart y ∈ X.planRoom array
      (buildInitialSourcePlan ((X.jet array).toCore X.nodes_pos) R').toPlannedPacketRequest.working :=
    (isOpen_complexOrdinaryPreimage (X.isOpen_planRoom array _)).mem_nhds hx
  filter_upwards [hedom, heplan] with y hyd hyp
  apply transition_eq_chargeSum X array R' t ht harray hpres hj hpre y (Or.inr hyp)
  intro c hc ν hν hνeq
  subst ν
  exact hyd c hc hν

/-- The transition jets may be computed from the continued passage-minus-charge formula. -/
theorem transition_jet_eq_chargeSum (X : MixedChargeChart G c₀ word A)
    (array : PairedArray m n b) (R' : PacketRequest m n k b) (t : TransitionRequest m)
    (ht : t ∈ (X.plan array R').working.transitions) (harray : array = X.array)
    (hpres : ¬ labelAbsent (X.jet array).tree t.sign ⟨t.band.castSucc, t.prefixValues⟩)
    (hj : t.band = mixedLeadNode A) (hpre : t.prefixValues = 0) (x : ComplexSpace (n + k))
    (hx : complexOrdinaryPart x ∈ X.planRoom array
      (buildInitialSourcePlan ((X.jet array).toCore X.nodes_pos) R').toPlannedPacketRequest.working)
    (hdom : ∀ c ∈ ((X.plan array R').truncation t ht).terms, ∀ hν : 0 ≤ c / mixedLeadCoeff A,
      x ∈ (X.pres (c / mixedLeadCoeff A) hν).extractDomain (t.band.val + 1))
    (wd : List (ComplexDerivativeSlot (n + k))) :
    complexIndependentJet wd (X.transitionFun array t ((X.plan array R').truncation t ht).terms) x =
      complexIndependentJet wd (fun y => mixedComplexJet X.passage C word (X.data.point y) -
        ∑ᶠ ν ∈ {ν : ℝ | ν ∈ X.chargeSet ∧ ν < (max 0 t.budget + 1) / mixedLeadCoeff A},
          (if hν : 0 ≤ ν then (X.pres ν hν).chargePart y else 0)) x :=
  (jet_eventuallyEq (transition_eventuallyEq_chargeSum X array R' t ht harray hpres hj hpre x hx hdom)
    wd).eq_of_nhds

end Hilbert16.MixedLayers.ChargeLeadTransition
