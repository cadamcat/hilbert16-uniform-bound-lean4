import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AnalyticCompiler.OperationData
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticCore
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticLiteralReply
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticPreparedAppend
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticReplyInputs
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticSettledContour
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.ScheduledAnalyticWindows
import Hilbert16.CleanRoom.Calculus.ScheduledBandwiseWindows
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawListRule
import Hilbert16.CleanRoom.Tools.JointLawMemberDemands
/-! # Fitting an analytic occurrence while preserving the held bands

Only the final side weight uses the full inventory in addition to
the word window and the costs of the separate bands. The fitted
answer records the latter bounds on all of its angles.
Source: `03-separation.tex:91–147,191–205`, `04-calculus.tex:34–77,407–432,494–537,540–605`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PositiveAnalytic

open Set Hilbert16.Blueprint Hilbert16.CleanRoom.JointGrowth
open Hilbert16.AnalyticOperations (ZeroCoefficientData RegularOperation)

variable {Tag : Type} {m n k v s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {T : PacketTuple C s} {coeff : ∀ i, ZeroCoefficientData (T.core i)}
  {V : ServedChart C} {N : ℕ} {G : Fin v → PacketRequest m n k b → ℝ}
  (c₀ : Fin v) (input : Fin s → Fin v) (H : RegularOperation T coeff) (rm : Room T H.domain)

structure BandwiseFit (V : ServedChart C) (G : Fin v → PacketRequest m n k b → ℝ) (N : ℕ) where
  zone : Set (ComplexSpace n)
  cap : Fin m → ℝ
  cost : TransitionRequest m → ℝ
  bound : ℕ
  reserve : ℝ
  reserve0 : 0 ≤ reserve
  opened : IsOpen zone
  centre : Blueprint.complexify b ∈ zone
  cap0 : ∀ j, 0 < cap j
  cost0 : ∀ t, 0 < cost t
  fit : ∀ O Q : PacketRequest m n k b, Q.derivatives.sup List.length ≤ N →
    (∀ j ∈ O.retainedJoins, O.maximumJoinEpsilon j ≤ bandwiseCap cap cost Q j) →
    bound ≤ O.jetOrder → bound ≤ O.taylorOrder → closure O.ordinary.larger ⊆ zone →
    ∃ (side : ℝ) (angle : Fin m → ℝ) (pos : ∀ j, 0 < angle j),
      let W := settledControls O side angle pos
      (∀ j, W.maximumJoinEpsilon j ≤ bandwiseCap cap cost Q j) ∧
      PreparedAnalyticOccurrenceFit (V := V) (G := G) c₀ input H rm W Q reserve reserve0

theorem BandwiseWindowsAt.fitted {zone : Set (ComplexSpace n)} {cap : Fin m → ℝ}
    {cost : TransitionRequest m → ℝ} (windows : BandwiseWindowsAt H V N zone cap cost) :
    ∃ f : BandwiseFit c₀ input H rm V G N, f.zone = zone ∧ f.cap = cap ∧ f.cost = cost := by
  obtain ⟨bound, reserve, reserve0, opened, centre, pos, cost0, use⟩ := windows
  refine ⟨⟨zone, cap, cost, bound, reserve, reserve0, opened, centre, pos, cost0, ?_⟩, rfl, rfl, rfl⟩
  intro O Q words held jet taylor inside
  obtain ⟨W, before, later, back, capped, read⟩ := use O Q words held jet taylor
  let weight := analyticSideWeight H rm (fun o => Option.elim o c₀ input) G Q
  let D := W.raiseSideWeight weight
  have raised : W.Refines D := (W.growthExtension_raiseSideWeight weight).refines
  have fixed : W.SameBeforeCeiling D :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have advance : LaterRequestExtension O D := ⟨later.1.trans raised, later.2⟩
  refine ⟨D.minimumSideWeight, D.maximumJoinEpsilon, D.maximumJoinEpsilon_positive, ?_⟩
  rw [settledControls_eq_of_later (before.trans fixed) advance back]
  exact ⟨capped, le_max_right _ _, D.ordinary.larger, subset_rfl,
    read D (refines_iff.mp raised).1 back.le ((closure_mono (refines_iff.mp advance.1).1.larger).trans inside)⟩

theorem BandwiseWindows.fitted (windows : BandwiseWindows H V N) :
    Nonempty (BandwiseFit c₀ input H rm V G N) := by
  obtain ⟨_, _, _, atOrder⟩ := windows
  obtain ⟨fit, _⟩ := BandwiseWindowsAt.fitted (G := G) c₀ input H rm atOrder
  exact ⟨fit⟩

theorem BandwiseFit.windows (fits : ∀ N, Nonempty (BandwiseFit c₀ input H rm V G N)) :
    AnalyticWindows c₀ input H rm V G := by
  intro base ask
  obtain ⟨F⟩ := fits (ask.derivatives.sup List.length)
  refine ⟨F.zone, bandwiseCap F.cap F.cost ask, F.bound, F.reserve, F.reserve0, F.opened, F.centre,
    bandwiseCap_positive F.cap0 F.cost0 ask, ?_⟩
  intro O Q _ same words held jet taylor inside
  have guard (j) (hj : j ∈ O.retainedJoins) : O.maximumJoinEpsilon j ≤ bandwiseCap F.cap F.cost Q j := by
    unfold bandwiseCap
    rw [analyticBandCeiling_band F.cost Q ask j (fun t _ => by rw [same.transitions])]
    exact held j hj
  obtain ⟨side, angle, pos, _, paid⟩ := F.fit O Q (by rw [words]) guard jet taylor inside
  exact ⟨side, angle, pos, paid⟩

#print axioms BandwiseWindows.fitted
#print axioms BandwiseFit.windows

end Hilbert16.CleanRoom.PositiveAnalytic
