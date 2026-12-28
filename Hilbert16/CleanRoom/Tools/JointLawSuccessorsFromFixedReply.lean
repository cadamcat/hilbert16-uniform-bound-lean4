import Hilbert16.Blueprint.FlagCalculus.PacketStartRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.PacketStartRestriction
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Tools.JointLawAngularStartReadback
import Hilbert16.CleanRoom.Tools.JointLawExactCertifiedStart
import Hilbert16.CleanRoom.Tools.JointLawReplyStartTransfer
import Hilbert16.CleanRoom.Tools.JointLawRoomComparisonReadback
/-! # Certified successors from one fixed reply -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.OrdinaryPacketPackages.CoordinateStartRestrictionTransport

variable {Tag Tag' : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {K : PacketCore Tag' F n b}
  {nativePlan : ∀ R, PlannedPacketRequest C R} {plan : ∀ R, PlannedPacketRequest K R}
  {V₀ : PacketAvailability C nativePlan} {V : PacketAvailability K plan}
  {R Q requested : PacketRequest m n k b} {rate : ℝ}

/-- Choose one common shift after the fixed reply is available. Every
greater shift can use its later-start restriction, with the same exact
source histories and the bounds already paid by that reply.
Source: 03-separation.tex:91–112,142–147,191–205,1211–1287,1335–1392;
04-calculus.tex:34–77,95–122. -/
theorem selectedSuccessors_from_fixed_reply_with_certificate
    (base : V.History → V₀.History) (growth : PacketRequest m n k b → ℝ)
    (old : SelectedHistoryFamily V rate R) (reply : SelectedHistoryFamily V rate Q)
    (certificate : SelectedHistoryFamily V rate Q → Prop) (labels : reply.LabelGrowth growth)
    (certify : ∀ T, (∀ q, base (T.history q) = base (reply.history q)) →
      T.family.threshold = reply.family.threshold → T.LabelGrowth growth → certificate T)
    (grows : reply.GrowthAt requested growth)
    (delay : ∃ c : ℝ, ∀ q, (reply.family.test q).workingAnchor ≤ (old.family.test q).workingAnchor + c)
    (path : ∀ q, SamePacketPath (old.family.test q) (reply.family.test q))
    (lifts : ∀ q, (reply.evaluation q).lift = (old.evaluation q).lift)
    (joins : ∀ q sign j, j ∈ R.retainedJoins →
      (reply.family.test q).geometry.epsilon j = (old.family.test q).geometry.epsilon j ∧
      (∀ u, ((reply.family.test q).geometry.room sign j).start < u →
        ((old.family.test q).geometry.room sign j).start < u →
        ((reply.family.test q).geometry.room sign j).good u = ((old.family.test q).geometry.room sign j).good u) ∧
      ∀ z ∈ ((reply.family.test q).geometry.room sign j).collar,
        ((old.family.test q).geometry.room sign j).start < z.re →
          z ∈ ((old.family.test q).geometry.room sign j).collar)
    (expressions : ExpressionsKept old.family reply.family)
    (clock : ∃ t ∈ reply.family.threshold.comparisons, t.1 = RateExpression.sinceAnchor)
    (phase : UniformHorizontalPhase reply.family)
    (store : ∀ {start anchor : ℕ → ℝ}
      (cut : PacketFamilyStartRestriction reply.family reply.evaluation reply.bounds start anchor),
      (∀ q, (reply.family.test q).geometry.commonStart ≤ start q) →
      (∀ q, (reply.family.test q).workingAnchor ≤ anchor q) → (∀ q, start q = anchor q - Q.backstep) →
      ∃ history : ℕ → V.History,
        (∀ q, base (history q) = base (reply.history q)) ∧
        ∀ q, V.state (history q) = ⟨Q, cut.controlled.family.reindex (fun _ => q), fun _ => cut.evaluation q,
          cut.differentiated.bounds.reindex (fun _ => q)⟩) :
    ∃ minShift : ℝ, 0 ≤ minShift ∧ Q.backstep ≤ R.backstep + minShift ∧
      ∀ shift : ℝ, minShift ≤ shift →
      ∃ S : SelectedHistoryFamily V rate Q, S.Exact ∧ S.StartFloor ∧ old.Successor shift S ∧
        ExpressionsKept old.family S.family ∧
        (∃ t ∈ S.family.threshold.comparisons, t.1 = RateExpression.sinceAnchor) ∧
        UniformHorizontalPhase S.family ∧ certificate S ∧ S.GrowthAt requested growth ∧
        RoomComparisonReadback reply.family S.family := by
  obtain ⟨c, covers⟩ := delay
  let minimum := max 0 (max c (Q.backstep - R.backstep))
  have payment : Q.backstep ≤ R.backstep + minimum := by
    have allowance : Q.backstep - R.backstep ≤ minimum := (le_max_right _ _).trans (le_max_right _ _)
    linarith
  refine ⟨minimum, le_max_left _ _, payment, fun shift allowed => ?_⟩
  let anchor (q : ℕ) := (old.family.test q).workingAnchor + shift
  let start (q : ℕ) := anchor q - Q.backstep
  have laterAnchor (q : ℕ) : (reply.family.test q).workingAnchor ≤ anchor q := by
    have enough : c ≤ shift := (le_max_left _ _).trans ((le_max_right _ _).trans allowed)
    have prior := covers q
    dsimp [anchor]
    linarith
  have laterStart (q : ℕ) : (reply.family.test q).geometry.commonStart ≤ start q := by
    rw [(reply.family.test q).geometry_backstep]
    exact sub_le_sub_right (laterAnchor q) _
  obtain ⟨cut⟩ := packet_start_restriction_proof K Q ℕ reply.family reply.evaluation reply.bounds
    start anchor laterStart laterAnchor (fun _ => rfl)
  obtain ⟨history, projected, recorded⟩ := store cut laterStart laterAnchor (fun _ => rfl)
  obtain ⟨S, cert, exactStates, floor, growthAt, tests, marks, threshold⟩ :=
    exactFamily_on_startRestriction_with_certificate base growth reply certificate labels certify grows cut laterStart laterAnchor
      (fun _ => rfl) history projected recorded
  refine ⟨S, exactStates, floor, successor_of_reply_startRestriction old reply S shift path lifts joins tests laterStart marks,
    ?_, ?_, uniformHorizontalPhase_of_startRestriction tests phase, cert, growthAt,
    roomComparisonReadback_of_startRestriction tests threshold⟩
  · intro e present
    obtain ⟨t, member, same⟩ := expressions e present
    exact ⟨t, threshold.symm ▸ member, same⟩
  · exact threshold.symm ▸ clock

#print axioms selectedSuccessors_from_fixed_reply_with_certificate
end Hilbert16.CleanRoom.JointGrowth
