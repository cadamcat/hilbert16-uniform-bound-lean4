import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AnalyticCompiler.OperationData
import Hilbert16.CleanRoom.Calculus.MarkedContinuation
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticCore
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticListRule
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticReplyInputs
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.ScheduledAnalyticAnswer
import Hilbert16.CleanRoom.Calculus.ScheduledAnalyticData
import Hilbert16.CleanRoom.Calculus.ScheduledAnalyticInitial
import Hilbert16.CleanRoom.Calculus.ScheduledFloorData
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListAnswers
import Hilbert16.CleanRoom.Calculus.ScheduledRequestAngles
import Hilbert16.CleanRoom.Calculus.ScheduledSettledFloors
import Hilbert16.CleanRoom.Calculus.ScheduledTrackedData
import Hilbert16.CleanRoom.Calculus.ScheduledTrackedWindows
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawListRule
/-! # Initial selection with the analytic reservation attached

Record the outcome of the window comparison on the chosen active
occurrence. The common precision and finite order bound are the same
ones used on the earlier operands.
Source: `03-separation.tex:91–147`, `04-calculus.tex:34–77,407–432,494–537`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PositiveAnalytic

open Set Hilbert16.Blueprint Hilbert16.CleanRoom.JointGrowth
open Hilbert16.CleanRoom.JointGrowth.ReserveDraft Hilbert16.CleanRoom.Series
open Hilbert16.AnalyticOperations (ZeroCoefficientData RegularOperation)

variable {Tag : Type} {m n k v s w : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {T : PacketTuple C s} {coeff : ∀ i, ZeroCoefficientData (T.core i)}
  {Y : Fin v → FrameAtom C} {V : ServedChart C} {G : Fin v → PacketRequest m n k b → ℝ}
  (c₀ : Fin v) (input : Fin s → Fin v) (H : RegularOperation T coeff) (rm : Room T H.domain)
  (free : rm.free = C.freeDomain) (S : PreparedListAnswerData V Y G)
  (shape : ∀ e P Q, P.SameGrowthShape Q → G e P = G e Q) (place : Fin w → Option (Fin v))
  (isContext : (Y c₀).core = C) (isInput : ∀ e, (Y (input e)).core = T.core e)
  (ordinary : C.ordinaryDomain ⊆ rm.ordinary)
  (marks : ∀ e, TerminalMarksFree (T.core e).toPacketAtlas)
  (backgrounds : ∀ e l, TerminalMarksFree ((T.core e).backgroundAtlas l))
  (positive : ∀ e, (T.core e).tree.array.IsPositive)
  {good : PacketRequest m n k b → Prop}

local notation "settled" => S.settle shape
local notation "dataAt" => scheduledAnalyticData c₀ input H rm free (settled) place
  isContext isInput ordinary marks backgrounds positive
local notation "record" => (fun e R => place e = none → good R)
local notation "recordedData" => PreparedListAnswerData.tracked (dataAt) record

set_option maxHeartbeats 2600000 in
theorem scheduledTrackedInitial (floors : S.UniformFloors)
    (windows : TrackedWindows c₀ input H rm V G good) (R : PacketRequest m n k b) :
    ∃ (cls : ScheduledInitialClass (recordedData) R) (r : ℝ) (pos : 0 < r),
      cls.SelectsWhen False (fun a => (recordedData).FullFloor a univ r pos) := by
  obtain ⟨ceiling, room, bound, model, credit, r, cap, opened, centre, nonneg, r0, serve⟩ :=
    scheduledAnalyticInitialSelection c₀ input H rm S shape place floors windows R
  let cls : ScheduledInitialClass (recordedData) R :=
    ⟨ceiling, cap, room, opened, centre, bound, model, credit, nonneg, by
      intro Q same under
      obtain ⟨a, W, on, common, advance, joins, wide, jet, taylor, fixed, reserve, _, kept⟩ := serve Q same under
      exact ⟨a, W, ⟨on, fun e _ _ => kept e⟩, common, advance, joins, wide, jet, taylor, fixed, reserve⟩⟩
  refine ⟨cls, min r 1 / 2, half_pos (lt_min r0 one_pos), ?_⟩
  intro Q same under
  obtain ⟨a, W, on, common, advance, joins, wide, jet, taylor, fixed, reserve, floor, kept⟩ := serve Q same under
  refine ⟨a, W, ⟨on, fun e _ _ => kept e⟩, common, advance, joins, wide, jet, taylor, fixed, reserve, fun _ => ?_⟩
  subst r
  exact (scheduledAnalyticData_floor c₀ input H rm free (settled) place isContext isInput ordinary
    marks backgrounds positive a univ).tracked record

#print axioms scheduledTrackedInitial

end Hilbert16.CleanRoom.PositiveAnalytic
