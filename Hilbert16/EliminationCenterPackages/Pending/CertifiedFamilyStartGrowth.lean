import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PacketStartRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
import Hilbert16.PacketCalculus.Pending.PolyForwardFamilies.Growth
/-! # Growth of certified families after later angular starts -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.EliminationCenterPackages

open Hilbert16.Blueprint Hilbert16.OneRateLayers.PathSupply
  Hilbert16.PacketCalculus.PolyForwardFamilies

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}
  {plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R}
  {V : PacketAvailability C plan}

/-- The source certificate gives growth on the family, and the retained
availability gives it on every member state. Shape invariance keeps the
original request-level constant when numerical controls are raised.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,288–304. -/
theorem certifiedFamily_growthAt_of_availability
    (U : UniformForwardAnchorProduction C plan V)
    (states : AvailabilityLabelGrowth V U.growthBound)
    {R : PacketRequest m n k b} (S : SelectedHistoryFamily V U.rateConstant R)
    (certified : U.certified R S) (Z : PacketRequest m n k b) (refines : Z.Refines R) :
    S.GrowthAt Z U.growthBound := by
  intro L hL
  have hrefines := hL.refines.trans refines
  refine ⟨growth_from_refines U S.family S.evaluation hrefines
    (U.certified_growth R S certified), ?_⟩
  intro q
  apply states (S.history q) L
  rw [S.request q]
  exact hrefines

/-- Choose the later starts with the source's original selector. The same
selected family's certified growth and the availability's state estimates
supply full growth at every request refined by its working request.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,288–304. -/
theorem certifiedFamilyStartRestrictions_with_growth
    (U : UniformForwardAnchorProduction C plan V)
    (cuts : CertifiedFamilyStartRestrictions U)
    (states : AvailabilityLabelGrowth V U.growthBound)
    (R : PacketRequest m n k b) (S : SelectedHistoryFamily V U.rateConstant R)
    (s anchor : ℕ → ℝ) (certified : U.certified R S)
    (hs : ∀ i, (S.family.test i).geometry.commonStart ≤ s i)
    (ha : ∀ i, (S.family.test i).workingAnchor ≤ anchor i)
    (hback : ∀ i, s i = anchor i - R.backstep) :
    ∃ S' : SelectedHistoryFamily V U.rateConstant R,
      U.certified R S' ∧
      (∀ i, PacketTestStartRestriction (S.family.test i) (S'.family.test i)
        (s i) (anchor i)) ∧
      (∀ i, (S'.evaluation i).lift = (S.evaluation i).lift) ∧
      S'.family.threshold = S.family.threshold ∧
      ∀ Z : PacketRequest m n k b, Z.Refines R → S'.GrowthAt Z U.growthBound := by
  obtain ⟨S', cert, tests, lifts, threshold⟩ := cuts R S s anchor certified hs ha hback
  exact ⟨S', cert, tests, lifts, threshold,
    fun Z hZ => certifiedFamily_growthAt_of_availability U states S' cert Z hZ⟩

end Hilbert16.EliminationCenterPackages
