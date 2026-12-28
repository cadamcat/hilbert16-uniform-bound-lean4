import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.BranchPointReads
import Hilbert16.CleanRoom.Calculus.CoreSquare
import Hilbert16.CleanRoom.Calculus.PreparedBeforeData
import Hilbert16.CleanRoom.Calculus.PreparedBeforeFringe
import Hilbert16.CleanRoom.Calculus.PreparedWindowBranchReadPlan
import Hilbert16.CleanRoom.Calculus.PreparedWindowComparisonAtCut
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.WideSquare
import Hilbert16.CleanRoom.Calculus.WindowBandReads
import Hilbert16.CleanRoom.Calculus.WindowSideReads
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
/-! # Selected native services for the two sheet word sets
Source: 03-separation.tex:91–147,191–205; 04-calculus.tex:34–77,795–855.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint

variable {Tag T₀ : Type} {m n n₀ k q : ℕ} {F : FlagSignature m k} {b : Space n} {b₀ : Space n₀} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {C₀ : PacketCore T₀ F n₀ b₀}

/-- The two native services at one scheduled old request. Their leads fit
the span and start shift already fixed for the word set. -/
structure PreparedWindowBranchServices {S : RealSquarePacketSystem P} {W : WideChart S.context}
    (mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag) (order : ℕ) (power weight₀ power₀ outer span step : ℝ)
    (Q : PacketRequest m (n + q) k (Fin.append b u)) where
  equationSide : ℝ
  equationBack : ℝ
  equationLead : ℝ
  equationJoins : Fin m → ℝ
  equationJets : ℕ
  equationRoom : Set (ComplexSpace (n + q))
  equationOpen : IsOpen equationRoom
  equationBase : complexify (Fin.append b u) ∈ equationRoom
  equationAngles : ∀ j, 0 < equationJoins j ∧ (j ∈ Q.retainedJoins → Q.maximumJoinEpsilon j ≤ 16 * equationJoins j)
  equationReads : JointWindowBandReadsIn W.chart mark order power (fun c => S.tuple.core c) Q
    equationSide equationBack equationJoins equationJets equationRoom equationLead
  sideWeight : ℝ
  sideLead : ℝ
  sideBackstep : ℝ
  sideJets : ℕ
  sideRoom : Set (ComplexSpace (n + q))
  sideOpen : IsOpen sideRoom
  sideBase : complexify (Fin.append b u) ∈ sideRoom
  sideReads : WindowInsideSideIn W.chart mark order power weight₀ power₀ outer Q.maximumJoinEpsilon
    sideWeight sideLead sideJets sideBackstep sideRoom
  sideFits : Q.backstep ≤ sideBackstep
  equationBackFits : equationBack ≤ step
  sideLeadFits : sideLead ≤ step
  equationSpan : equationLead < span
  sideSpan : sideLead < span

/-- Use the native services for the actual word request, with one reserve
chosen before its backstep. Each selected response is read at its own angles. -/
theorem preparedWindowBranchSchedule_of_selectedServices
    {S : RealSquarePacketSystem P} {W : WideChart S.context} (X : WideSquare S W)
    (anchors : PacketRegimeWitness C₀) (room : CoreRoom X.square) (B : RealOrdinaryBranch room.problem)
    {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {order J : ℕ} (orders : order ≤ J)
    {power weight₀ power₀ outer span step : ℝ} (span0 : 0 < span) (step0 : 0 ≤ step)
    (words paidOrder : ℕ) (held : Finset (Fin m)) (cap : Fin m → ℝ) (cap0 : ∀ j, 0 < cap j)
    (select : ∀ (β : ℝ) {angles : Fin m → ℝ} (positive : ∀ j, 0 < angles j), (∀ j, angles j ≤ cap j) →
      Nonempty (PreparedWindowBranchServices (S := S) (W := W) mark order power weight₀ power₀ outer span step
        (windowWordRequest m k (Fin.append b u) words paidOrder β held positive))) :
    PreparedWindowBranchSchedule X room B mark J power weight₀ power₀ outer words held := by
  have enough : span + step + 1 < span + step + 2 := by linarith
  refine ⟨cap, cap0, span + step + 2, paidOrder, by positivity, fun β angles positive below => ?_⟩
  obtain ⟨services⟩ := select β positive below
  exact exists_preparedWindowBranchReadAt X anchors room B orders
    (windowWordRequest m k (Fin.append b u) words paidOrder β held positive) span0 step0 enough services.equationReads
    services.equationOpen services.equationBase services.equationAngles services.sideReads services.sideOpen
    services.sideBase services.sideFits services.equationBackFits services.sideLeadFits services.equationSpan services.sideSpan

#print axioms preparedWindowBranchSchedule_of_selectedServices

end Hilbert16.CleanRoom
