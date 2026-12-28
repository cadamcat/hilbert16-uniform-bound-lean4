import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RealLiftAvailabilityCopies
import Hilbert16.Blueprint.RealLiftDataCopies
import Hilbert16.Blueprint.RealLiftDifferentiatedCopies
import Hilbert16.Blueprint.RealLiftGrowthCopies
import Hilbert16.Blueprint.RealLiftReselection
import Hilbert16.Blueprint.Systems
/-! # Same-path rebase of a production with a reselected real lift -/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The selected family with the reselected real lift in its evaluations; its family,
histories, request and differentiated bounds are those of the given family. -/
private def SelectedHistoryFamily.reselectRealLiftRebase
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
  tests := fun q => S.tests q
  lifts := fun q => S.lifts q
  forward := S.forward
  clock_split := S.clock_split
  controls := S.controls
  anchors_far := S.anchors_far
  rate := S.rate

private theorem SelectedHistoryFamily.exact_reselectRealLiftRebase
    (C : PacketCore Tag F n b) (L : Space (n + k) → Tag)
    (hL : Set.EqOn L C.realLift C.realDomain)
    {plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R}
    {V : PacketAvailability C plan} {rateConstant : ℝ}
    {R : PacketRequest m n k b} (S : SelectedHistoryFamily V rateConstant R)
    (hS : S.Exact) : (S.reselectRealLiftRebase C L hL).Exact := by
  intro q
  obtain ⟨B, hB⟩ := hS q
  refine ⟨B.reselectRealLift C L hL, ?_⟩
  show PacketPathState.reselectRealLift C L hL (V.state (S.history q)) = _
  rw [hB]; rfl

private theorem selectedHistoryFamily_reselectRebase_certified
    (C : PacketCore Tag F n b) (L : Space (n + k) → Tag)
    (hL : Set.EqOn L C.realLift C.realDomain)
    {plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R}
    {V : PacketAvailability C plan} (U : UniformForwardAnchorProduction C plan V)
    {R : PacketRequest m n k b} (S : SelectedHistoryFamily V U.rateConstant R)
    (hS : U.certified R S) :
    U.TransportCertificate (V' := V.reselectRealLift C L hL plan) id U.rateConstant
      U.growthBound R (S.reselectRealLiftRebase C L hL) := by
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

private theorem selectedHistoryFamily_reselectRebase_growthAt
    (C : PacketCore Tag F n b) (L : Space (n + k) → Tag)
    (hL : Set.EqOn L C.realLift C.realDomain)
    {plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R}
    {V : PacketAvailability C plan} {rateConstant : ℝ}
    {R : PacketRequest m n k b} (S : SelectedHistoryFamily V rateConstant R)
    (R₀ : PacketRequest m n k b) (growthBound : PacketRequest m n k b → ℝ)
    (hS : S.GrowthAt R₀ growthBound) :
    (S.reselectRealLiftRebase C L hL).GrowthAt R₀ growthBound := by
  intro Q hQ
  obtain ⟨h1, h2⟩ := hS Q hQ
  exact ⟨h1.reselectRealLift C L hL, fun q => (h2 q).reselectRealLift C L hL⟩

private theorem selectedHistoryFamily_reselectRebase_test_eq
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
      ((V.state (S.history q)).family.test ()) := by
    rw [hh q]
    rfl
  exact (S'.tests q).symm.trans (hmid.trans (S.tests q))

private theorem selectedHistoryFamily_reselectRebase_lift_eq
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

/-- The same-path rebase clause of a production with a reselected real lift.
Source: 03-separation.tex:91–98,106–112,1211–1287,1335–1354; 04-calculus.tex:46–77. -/
theorem UniformForwardAnchorProduction.reselectRealLift_rebase (C : PacketCore Tag F n b)
    (L : Space (n + k) → Tag) (hL : Set.EqOn L C.realLift C.realDomain)
    {plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R}
    {V : PacketAvailability C plan} (U : UniformForwardAnchorProduction C plan V) :
    CertifiedRebaseClause (V.reselectRealLift C L hL plan) U.rateConstant U.growthBound
      (U.TransportCertificate (V' := V.reselectRealLift C L hL plan) id U.rateConstant
        U.growthBound) := by
  intro R S hT R' hLater held hval hfit background
  obtain ⟨⟨R₀, S₀, hImage, hS₀⟩, -⟩ := hT
  have hh : ∀ q, S.history q = S₀.history q := fun q => hImage.1 q
  have hR : R = R₀ := by
    calc
      R = ((V.reselectRealLift C L hL plan).state (S.history 0)).request := (S.request 0).symm
      _ = (V.state (S₀.history 0)).request := by rw [hh 0]; rfl
      _ = R₀ := S₀.request 0
  subst hR
  have htest : ∀ q, S.family.test q = S₀.family.test q :=
    fun q => selectedHistoryFamily_reselectRebase_test_eq C L hL S₀ S hh q
  obtain ⟨R'', hRef, hLater'', hFit'', hJoins, hCollar, minShift, hmin0, hback, hAt⟩ :=
    U.forward_families.rebase R S₀ hS₀ R' hLater held
      (fun q sign j z hz => by
        rw [← htest q] at hz ⊢
        exact hval q sign j z hz) hfit background
  refine ⟨R'', hRef, hLater'', hFit'', hJoins, hCollar, minShift, hmin0, hback, ?_⟩
  intro shift hshift
  obtain ⟨Sb, hExact, hStart, hSucc, hExp, hClock, hPhase, hCertSb, hGrowthSb⟩ :=
    hAt shift hshift
  refine ⟨Sb.reselectRealLiftRebase C L hL,
    SelectedHistoryFamily.exact_reselectRealLiftRebase C L hL Sb hExact, hStart, ?_, ?_,
    hClock, hPhase, selectedHistoryFamily_reselectRebase_certified C L hL U Sb hCertSb,
    selectedHistoryFamily_reselectRebase_growthAt C L hL Sb R' U.growthBound hGrowthSb⟩
  · intro q
    obtain ⟨hPath, hAnchor, hLift, hJ⟩ := hSucc q
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [htest q]; exact hPath
    · rw [htest q]; exact hAnchor
    · rw [selectedHistoryFamily_reselectRebase_lift_eq C L hL S₀ S hh q]; exact hLift
    · rw [htest q]; exact hJ
  · intro e he
    obtain ⟨t, ht, het⟩ := hImage.2.2 e he
    obtain ⟨u, hu, htu⟩ := hExp t ht
    exact ⟨u, hu, het.trans htu⟩

end Hilbert16.Blueprint
