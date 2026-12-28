import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.OrdinaryDerivativeTaylorData
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PlannedCuts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.GrowthDemand
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.LabelGrowthShape
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularSelectedCutoffReply
import Hilbert16.CleanRoom.Calculus.ChartCarried
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.ScheduledGapReply
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListAnswers
import Hilbert16.CleanRoom.Calculus.ScheduledSideRestriction
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawWorkingCuts
import Hilbert16.RequestRooms.AngularRooms
/-! # Cutoff replies after increasing the side weight

Choose the side weight after the working backstep. Every admitted
family at the new weight also meets the original request, with the
same enlarged backstep for its earlier reference.
Source: `03-separation.tex:91–147,174–205`, `04-calculus.tex:46–77,795–869`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Set Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates
open Hilbert16.CleanRoom.RateFamilyPreparation Hilbert16.CleanRoom.RateFamily

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C K : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {G : PacketRequest m n k b → ℝ}
  {w : ℝ} {V : ServedChart C} {Y : Fin v → FrameAtom C}
  {g : Fin v → PacketRequest m n k b → ℝ} {D : PreparedListAnswerData V Y g}

def _root_.Hilbert16.CleanRoom.JointGrowth.WorkingCuts.onSide (cuts : WorkingCuts K R) (w : ℝ) : WorkingCuts K (R.raiseSideWeight w) :=
  { cuts with }

set_option maxHeartbeats 1500000 in
theorem ScalarReplyWithCutoffs.onSide {cuts : WorkingCuts K R}
    {seed : ∀ i, PacketFlagEvaluation K (A.test i)} {source join : ℝ}
    (shape : ∀ P Q, P.SameGrowthShape Q → G P = G Q)
    (paid : ∀ i, w ≤ (A.test i).geometry.sideWeight)
    (reply : ScalarReplyWithCutoffs A cuts seed G source join) :
    ScalarReplyWithCutoffs (SideRestriction.family A paid) (cuts.onSide w)
      (fun i => SideRestriction.flag paid i (seed i)) G source join := by
  obtain ⟨O, price, cutoff, same, planned, growth, H, common, targets, losses⟩ := reply
  have old : ∀ i, w ≤ (O.family.test i).geometry.sideWeight := by rw [same]; exact paid
  obtain ⟨ready, controlled⟩ := SideRestriction.forward paid O same targets losses
  refine ⟨SideRestriction.response paid O same, price, ?_, ?_, planned, ?_, H, common, ready, controlled⟩
  · intro s
    exact cutoff (SideRestriction.originalIndex old s)
  · change SideRestriction.family O.family old = _
    congr 1
  intro Q refines
  let L : PacketRequest m n k b := { Q with
    minimumSideWeight := R.minimumSideWeight
    minimumSideWeight_positive := R.minimumSideWeight_positive }
  have le : L.Refines R := by
    obtain ⟨labels, joins, words, uses, _, angles, transitions, normalizations,
      jet, taylor, backstep, small, large, domains⟩ := refines
    exact ⟨labels, joins, words, uses, le_rfl, angles, transitions, normalizations,
      jet, taylor, backstep, small, large, domains⟩
  have eq : L.SameGrowthShape Q := ⟨rfl, rfl, rfl, rfl⟩
  exact SideRestriction.labelGrowth old
    (PacketLabelGrowth.of_sameShape eq.symm ((shape _ _ eq) ▸ growth L le))

def originalSide (A : ControlledPacketTests F b (R.raiseSideWeight w) ι) :
    ControlledPacketTests F b R ι :=
  { A with test := fun i =>
    { A.test i with side_weight_guard := (le_max_left R.minimumSideWeight w).trans (A.test i).side_weight_guard } }

set_option maxHeartbeats 1900000 in
theorem PreparedListAnswerData.gapCutoffsOnSide (shape : ∀ e R Q, R.SameGrowthShape Q → g e R = g e Q)
    (e : Fin v) (x : D.Answer) (active : D.On x univ)
    (O : OrdinaryRoom n b) (inside : O.larger ⊆ ((D.working x).member e).ordinary.larger)
    {angles : Fin m → ℝ} (low : ∀ j, 0 < angles j) (w : ℝ) :
    let Z := ((((D.working x).member e).lowerAngles angles low).withRoom O).raiseSideWeight w
    ∃ cuts : WorkingCuts (Y e).core Z,
      ∀ (ι : Type) (B : ControlledPacketTests F b (Z.familyAdmission (D.reserve x) (D.reserve_nonnegative x)) ι),
        B.InAngularRooms → ChartCarries V.chart V.power B →
        let A := B.weaken (Z.refines_familyAdmission (D.reserve_nonnegative x)) rfl
        ∀ seed : ∀ i, PacketFlagEvaluation (Y e).core (A.test i), ScalarReplyWithCutoffs A cuts seed (g e) 0 0 := by
  intro Z
  let W := (((D.working x).member e).lowerAngles angles low).withRoom O
  obtain ⟨cuts, reply⟩ := gapCutoffs (D := D) shape e x active O inside low
  refine ⟨cuts.onSide w, ?_⟩
  intro I B angular held A seed
  let B₀ := originalSide (R := W.familyAdmission (D.reserve x) (D.reserve_nonnegative x)) (w := w) B
  let A₀ := B₀.weaken (W.refines_familyAdmission (D.reserve_nonnegative x)) rfl
  let flags (i : I) : PacketFlagEvaluation (Y e).core (A₀.test i) := { seed i with }
  have pay : ChartCarries V.chart V.power B₀ :=
    ⟨held.tuned, held.side_power, held.references, held.taylor⟩
  have paid (i) : w ≤ (A₀.test i).geometry.sideWeight :=
    (le_max_right W.minimumSideWeight w).trans (A.test i).side_weight_guard
  obtain ⟨params, le, rooms⟩ := angular
  have inside₀ : B₀.InAngularRooms :=
    ⟨params, (le_max_left W.minimumSideWeight w).trans le, rooms⟩
  exact ScalarReplyWithCutoffs.onSide (shape e) paid (reply I B₀ inside₀ pay flags)

#print axioms ScalarReplyWithCutoffs.onSide
#print axioms PreparedListAnswerData.gapCutoffsOnSide

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
