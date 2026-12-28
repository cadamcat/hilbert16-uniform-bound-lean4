import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.RealLiftAnchorHistories
import Hilbert16.Blueprint.Pending.RealLiftRebase
import Hilbert16.Blueprint.RealLiftAvailabilityCopies
import Hilbert16.Blueprint.RealLiftDataCopies
import Hilbert16.Blueprint.RealLiftDifferentiatedCopies
import Hilbert16.Blueprint.RealLiftGrowthCopies
import Hilbert16.Blueprint.RealLiftReselection
import Hilbert16.Blueprint.Systems
/-! # Forward family clauses with reselected physical determinations -/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

private def SelectedHistoryFamily.reselectRealLift
    (C : PacketCore Tag F n b) (L : Space (n + k) → Tag)
    (hL : Set.EqOn L C.realLift C.realDomain)
    {plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R}
    {V : PacketAvailability C plan} {rateConstant : ℝ}
    {R : PacketRequest m n k b} (S : SelectedHistoryFamily V rateConstant R) :
    SelectedHistoryFamily (V.reselectRealLift C L hL plan) rateConstant R where
  family := S.family
  evaluation := fun q => (S.evaluation q).reselectRealLift C L hL
  bounds := S.bounds.reselectRealLift C L hL
  history := S.history
  request := S.request
  tests := by
    intro q
    simpa [PacketAvailability.reselectRealLift, PacketPathState.reselectRealLift] using S.tests q
  lifts := by
    intro q
    simpa [PacketAvailability.reselectRealLift, PacketPathState.reselectRealLift,
      PacketEvaluation.reselectRealLift] using S.lifts q
  forward := S.forward
  clock_split := S.clock_split
  controls := S.controls
  anchors_far := S.anchors_far
  rate := S.rate

private theorem SelectedHistoryFamily.exact_reselectRealLift
    (C : PacketCore Tag F n b) (L : Space (n + k) → Tag)
    (hL : Set.EqOn L C.realLift C.realDomain)
    {plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R}
    {V : PacketAvailability C plan} {rateConstant : ℝ}
    {R : PacketRequest m n k b} (S : SelectedHistoryFamily V rateConstant R)
    (hS : S.Exact) : (S.reselectRealLift C L hL).Exact := by
  intro q
  obtain ⟨B, hB⟩ := hS q
  refine ⟨B.reselectRealLift C L hL, ?_⟩
  show PacketPathState.reselectRealLift C L hL (V.state (S.history q)) = _
  rw [hB]; rfl

private theorem selectedHistoryFamily_reselect_certified
    (C : PacketCore Tag F n b) (L : Space (n + k) → Tag)
    (hL : Set.EqOn L C.realLift C.realDomain)
    {plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R}
    {V : PacketAvailability C plan} (U : UniformForwardAnchorProduction C plan V)
    {R : PacketRequest m n k b} (S : SelectedHistoryFamily V U.rateConstant R)
    (hS : U.certified R S) :
    U.TransportCertificate (V' := V.reselectRealLift C L hL plan) id U.rateConstant
      U.growthBound R (S.reselectRealLift C L hL) := by
  constructor
  · refine ⟨R, S, ?_, hS⟩
    constructor
    · intro q
      rfl
    · constructor
      · intro e he
        exact ⟨e, he, rfl⟩
      · intro e he
        exact ⟨e, he, rfl⟩
  · intro Q hQ
    exact (U.certified_growth R S hS Q hQ).reselectRealLift C L hL

private def PacketRegimeWitness.toOriginalRealLift
    (C : PacketCore Tag F n b) (L : Space (n + k) → Tag)
    (hL : Set.EqOn L C.realLift C.realDomain)
    (A : PacketRegimeWitness (C.reselectRealLift L hL)) : PacketRegimeWitness C where
  point := A.point
  admissible := A.admissible
  ordinary_converges := A.ordinary_converges
  flag := A.flag
  flag_saturated := A.flag_saturated
  flag_scale := A.flag_scale
  flag_background := A.flag_background

private theorem selectedHistoryFamily_request_eq_of_image
    (C : PacketCore Tag F n b) (L : Space (n + k) → Tag)
    (hL : Set.EqOn L C.realLift C.realDomain)
    {plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R}
    {V : PacketAvailability C plan} {rateConstant : ℝ}
    {R R' : PacketRequest m n k b}
    (S : SelectedHistoryFamily V rateConstant R)
    (S' : SelectedHistoryFamily (V.reselectRealLift C L hL plan) rateConstant R')
    (hh : ∀ q, S'.history q = S.history q) : R' = R := by
  calc
    R' = ((V.reselectRealLift C L hL plan).state (S'.history 0)).request := (S'.request 0).symm
    _ = (V.state (S.history 0)).request := by rw [hh 0]; rfl
    _ = R := S.request 0

private theorem selectedHistoryFamily_test_eq_of_image
    (C : PacketCore Tag F n b) (L : Space (n + k) → Tag)
    (hL : Set.EqOn L C.realLift C.realDomain)
    {plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R}
    {V : PacketAvailability C plan} {rateConstant : ℝ}
    {R : PacketRequest m n k b}
    (S : SelectedHistoryFamily V rateConstant R)
    (S' : SelectedHistoryFamily (V.reselectRealLift C L hL plan) rateConstant R)
    (hh : ∀ q, S'.history q = S.history q) (q : ℕ) : S'.family.test q = S.family.test q := by
  apply eq_of_heq
  have hmid : HEq (((V.reselectRealLift C L hL plan).state (S'.history q)).family.test ())
      (((V.state (S.history q)).family.test ())) := by
    rw [hh q]
    rfl
  exact (S'.tests q).symm.trans (hmid.trans (S.tests q))

private theorem selectedHistoryFamily_lift_eq_of_image
    (C : PacketCore Tag F n b) (L : Space (n + k) → Tag)
    (hL : Set.EqOn L C.realLift C.realDomain)
    {plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R}
    {V : PacketAvailability C plan} {rateConstant : ℝ}
    {R : PacketRequest m n k b}
    (S : SelectedHistoryFamily V rateConstant R)
    (S' : SelectedHistoryFamily (V.reselectRealLift C L hL plan) rateConstant R)
    (hh : ∀ q, S'.history q = S.history q) (q : ℕ) :
    (S'.evaluation q).lift = (S.evaluation q).lift := by
  calc
    (S'.evaluation q).lift =
        (((V.reselectRealLift C L hL plan).state (S'.history q)).evaluation ()).lift :=
      (S'.lifts q).symm
    _ = (((V.state (S.history q)).evaluation ())).lift := by
      rw [hh q]
      rfl
    _ = (S.evaluation q).lift := S.lifts q

private theorem selectedHistoryFamily_growthAt_reselect
    (C : PacketCore Tag F n b) (L : Space (n + k) → Tag)
    (hL : Set.EqOn L C.realLift C.realDomain)
    {plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R}
    {V : PacketAvailability C plan} {rateConstant : ℝ}
    {R : PacketRequest m n k b} (S : SelectedHistoryFamily V rateConstant R)
    (R₀ : PacketRequest m n k b) (growthBound : PacketRequest m n k b → ℝ)
    (hS : S.GrowthAt R₀ growthBound) :
    (S.reselectRealLift C L hL).GrowthAt R₀ growthBound := by
  intro Q hQ
  obtain ⟨h1, h2⟩ := hS Q hQ
  exact ⟨h1.reselectRealLift C L hL, fun q => (h2 q).reselectRealLift C L hL⟩

/-- The family clauses survive the reselection of the real lift.
Source: 03-separation.tex:91–105,1148–1166,1211–1299,1335–1374. -/
theorem UniformForwardAnchorProduction.reselectRealLift_forwardFamilies (C : PacketCore Tag F n b)
    (L : Space (n + k) → Tag) (hL : Set.EqOn L C.realLift C.realDomain)
    {plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R}
    {V : PacketAvailability C plan} (U : UniformForwardAnchorProduction C plan V) :
    ForwardFamilyClauses (V.reselectRealLift C L hL plan) U.rateConstant U.growthBound
      (U.TransportCertificate (V' := V.reselectRealLift C L hL plan) id U.rateConstant
        U.growthBound) := by
  refine ⟨?_, ?_, ?_, UniformForwardAnchorProduction.reselectRealLift_rebase C L hL U⟩
  · intro R T hT R' hLater held hOrd hRoom background
    obtain ⟨⟨R₀, S, hImage, hS⟩, -⟩ := hT
    have hR : R = R₀ := selectedHistoryFamily_request_eq_of_image C L hL S T (fun q => hImage.1 q)
    subst hR
    have hhist : ∀ q, T.history q = S.history q := fun q => hImage.1 q
    have htest : ∀ q, T.family.test q = S.family.test q :=
      fun q => selectedHistoryFamily_test_eq_of_image C L hL S T hhist q
    obtain ⟨R'', hRef, hLater'', hFit, hJoins, hCollar, minShift, hmin0, hback, hAt⟩ :=
      U.forward_families.successors R S hS R' hLater held hOrd hRoom background
    refine ⟨R'', hRef, hLater'', hFit, hJoins, hCollar, minShift, hmin0, hback, ?_⟩
    intro shift hshift
    obtain ⟨Sb, hExact, hStart, hSucc, hExp, hClock, hPhase, hCertSb, hGrowthSb⟩ :=
      hAt shift hshift
    refine ⟨Sb.reselectRealLift C L hL, SelectedHistoryFamily.exact_reselectRealLift C L hL Sb hExact,
      hStart, ?_, ?_, hClock, hPhase, selectedHistoryFamily_reselect_certified C L hL U Sb hCertSb,
      selectedHistoryFamily_growthAt_reselect C L hL Sb R' U.growthBound hGrowthSb⟩
    · intro q
      obtain ⟨hPath, hAnchor, hLift, hJ⟩ := hSucc q
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [htest q]; exact hPath
      · rw [htest q]; exact hAnchor
      · rw [selectedHistoryFamily_lift_eq_of_image C L hL S T hhist q]; exact hLift
      · rw [htest q]; exact hJ
    · intro e he
      obtain ⟨t, ht, het⟩ := hImage.2.2 e he
      obtain ⟨u, hu, htu⟩ := hExp t ht
      exact ⟨u, hu, het.trans htu⟩
  · intro K hK hKb A p M R₀ hR₀
    obtain ⟨room, hopen, hb, hroom⟩ :=
      U.forward_families.probes K hK hKb (A.toOriginalRealLift C L hL) p M R₀ hR₀
    refine ⟨room, hopen, hb, fun t ht hM => ?_⟩
    obtain ⟨R₁, R, S, targets, lead, hG1, hG2, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11,
      hCert, hGrowth, hVOP, c13⟩ := hroom t ht hM
    exact ⟨R₁, R, S.reselectRealLift C L hL, targets.ofOriginalRealLift C L hL, lead, hG1, hG2,
      c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11,
      selectedHistoryFamily_reselect_certified C L hL U S hCert,
      selectedHistoryFamily_growthAt_reselect C L hL S R₁ U.growthBound hGrowth, hVOP, c13⟩
  · intro p M R T hT
    obtain ⟨σ, lead, S, hMono, hLead, hLeadFar, hAnchor, hInput, hLift, hSlow, hConstraint,
      hCert, hGrowth, hVOP⟩ :=
      U.forward_families.aimed p M R (T.toOriginalRealLift C L hL) hT
    exact ⟨σ, lead, S.reselectRealLift C L hL, hMono, hLead, hLeadFar, hAnchor, hInput, hLift,
      hSlow, hConstraint, selectedHistoryFamily_reselect_certified C L hL U S hCert,
      selectedHistoryFamily_growthAt_reselect C L hL S R U.growthBound hGrowth, hVOP⟩


end Hilbert16.Blueprint
