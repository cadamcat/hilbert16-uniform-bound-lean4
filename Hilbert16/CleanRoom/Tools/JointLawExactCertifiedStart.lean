import Hilbert16.Blueprint.FlagCalculus.PacketStartRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Tools.JointLawCofinalTransportCertificate
import Hilbert16.FramePolynomial.Pending.LabelGrowthReindex
import Hilbert16.OrdinaryPacketPackages.Pending.CoordinateStartRestrictionTransport.Family
import Hilbert16.OrdinaryPacketPackages.Pending.RestrictedSourceRetention
/-! # Exact certified histories at prescribed later starts -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Filter
open Hilbert16.OrdinaryPacketPackages.CoordinateStartRestrictionTransport

variable {Tag Tag' : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {K : PacketCore Tag' F n b}
  {nativePlan : ∀ R, PlannedPacketRequest C R} {plan : ∀ R, PlannedPacketRequest K R}
  {V₀ : PacketAvailability C nativePlan} {V : PacketAvailability K plan}
  {R requested : PacketRequest m n k b} {rate : ℝ}

/-- Restrict a transported certified family using the literal restricted
state of every member. Its original source certificate, growth and
comparison expressions still serve all the selected histories.
Source: 03-separation.tex:91–112,142–147,191–205,1211–1287,1335–1392;
04-calculus.tex:34–77,95–122. -/
theorem exactFamily_on_startRestriction_with_certificate
    (base : V.History → V₀.History) (growth : PacketRequest m n k b → ℝ)
    (S : SelectedHistoryFamily V rate R)
    (certificate : SelectedHistoryFamily V rate R → Prop) (labels : S.LabelGrowth growth)
    (certify : ∀ T, (∀ q, base (T.history q) = base (S.history q)) →
      T.family.threshold = S.family.threshold → T.LabelGrowth growth → certificate T)
    (grows : S.GrowthAt requested growth)
    {start anchor : ℕ → ℝ} (Q : PacketFamilyStartRestriction S.family S.evaluation S.bounds start anchor)
    (laterStart : ∀ q, (S.family.test q).geometry.commonStart ≤ start q)
    (laterAnchor : ∀ q, (S.family.test q).workingAnchor ≤ anchor q)
    (backstep : ∀ q, start q = anchor q - R.backstep)
    (history : ℕ → V.History) (projected : ∀ q, base (history q) = base (S.history q))
    (recorded : ∀ q, V.state (history q) =
      ⟨R, Q.controlled.family.reindex (fun _ => q), fun _ => Q.evaluation q,
        Q.differentiated.bounds.reindex (fun _ => q)⟩) :
    ∃ S' : SelectedHistoryFamily V rate R,
      certificate S' ∧ S'.Exact ∧ S'.StartFloor ∧ S'.GrowthAt requested growth ∧
      (∀ q, PacketTestStartRestriction (S.family.test q) (S'.family.test q) (start q) (anchor q)) ∧
      (∀ q, (S'.evaluation q).lift = (S.evaluation q).lift) ∧ S'.family.threshold = S.family.threshold := by
  have requests (q : ℕ) : (V.state (history q)).request = R := by rw [recorded q]
  have tests (q : ℕ) : HEq ((V.state (history q)).family.test ()) (Q.controlled.family.test q) := by
    rw [recorded q]
    rfl
  have lifts (q : ℕ) : ((V.state (history q)).evaluation ()).lift = (Q.evaluation q).lift := by rw [recorded q]
  let moved := restrictedFamily S Q laterStart laterAnchor backstep history requests tests lifts
  have newCert : certificate moved := certify moved projected Q.controlled.threshold
    (fun L support => Q.growth L _ (labels L support))
  refine ⟨moved, newCert, fun q => ⟨Q.differentiated.bounds.reindex (fun _ => q), recorded q⟩, ?_, ?_,
    Q.controlled.tests, fun q => (Q.agreement q).lifts, Q.controlled.threshold⟩
  · refine Eventually.of_forall fun q => ?_
    change (Q.controlled.family.test q).workingAnchor - R.backstep - 2 ≤
      (Q.controlled.family.test q).geometry.commonStart
    rw [(Q.controlled.family.test q).geometry_backstep]
    linarith
  · intro L extension
    have keep := Q.growth L _ ((grows L extension).1)
    refine ⟨keep, fun q => ?_⟩
    change PacketLabelGrowth (V.state (history q)).family (V.state (history q)).evaluation L (growth L)
    have exactGrowth := congrArg (fun state : PacketPathState K =>
      PacketLabelGrowth state.family state.evaluation L (growth L)) (recorded q)
    exact exactGrowth.mpr (Hilbert16.FramePolynomial.framePolyLabelGrowth_reindex Q.controlled.family Q.evaluation
      (fun _ : Unit => q) L _ keep)

#print axioms exactFamily_on_startRestriction_with_certificate
end Hilbert16.CleanRoom.JointGrowth
