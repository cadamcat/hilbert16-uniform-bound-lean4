import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.BackstepRequests
import Hilbert16.Blueprint.FlagCalculus.CutRestriction
import Hilbert16.Blueprint.FlagCalculus.OrdinaryDerivativeTaylorData
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorData
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RetainedSourceRoomPreparation
import Hilbert16.CleanRoom.Calculus.WindowFrame
import Hilbert16.CleanRoom.Calculus.WindowServingReads
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.RequestRooms.AngularRoomsControls
/-! # Reading a served trial at its shorter cut

The trial is first served on the longer interval. Cutting the actual
family on the left retains its marked input, Taylor data and references
at the trial point.
Source: `02-flags.tex:288–322`; `04-calculus.tex:34–77,795–812`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {near : Set (ComplexSpace n)} {order : ℕ} {power : ℝ}
  {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {W : PacketRequest m n k b}
  {n₀ : ℕ} {b₀ : Space n₀} {R : PacketRequest m n₀ k b₀} {ι : Type}
  {A : ControlledPacketTests F b₀ R ι} {X : WindowFrameTrials C near order A}
  {reserve : ℝ} {reserve0 : 0 ≤ reserve}

private theorem strip_test_weaken_eq (O : StripTests n b ι) {low high : ℕ} (same : low = high)
    (bound : low ≤ high) (i : ι) : (O.test high i).weaken bound = O.test low i := by
  subst high
  rfl

local notation "Long" => W.withBackstep (W.backstep + reserve) (le_add_of_nonneg_right reserve0)

/-- Read a selected trial with weaker controls at the same angles and
orders. The side and collar of its actual geometry are retained. -/
def WindowFrameServing.atRefinedCut {Q : PacketRequest m n k b}
    (S : WindowFrameServing C mark power Q X)
    (fit : W.Refines Q) (angles : Q.maximumJoinEpsilon = W.maximumJoinEpsilon)
    (jets : W.jetOrder = Q.jetOrder) (taylor : W.taylorOrder = Q.taylorOrder)
    (late : ∀ i, (S.actual.test i).workingAnchor - W.backstep < (X.point i).re) :
    WindowFrameServing C mark power W X := by
  let B := S.actual.weaken fit taylor
  have earlier (i : ι) : (S.actual.test i).workingAnchor - Q.backstep ≤ (B.test i).workingAnchor - W.backstep :=
    sub_le_sub_left fit.2.2.2.2.2.2.2.2.2.2.1 _
  have sub (i : ι) (sign : Bool) (j : Fin m) :
      ((B.test i).geometry.room sign j).domain ⊆ ((S.actual.test i).geometry.room sign j).domain :=
    fun _ h => (S.actual.test i).weaken_domain_subset fit h
  refine {
    actual := B
    free_log := S.free_log
    anchor := S.anchor
    marks := S.marks
    free_reference := S.free_reference
    joins := fun i => (S.joins i).trans angles
    side_power := S.side_power
    buffers := S.buffers
    ordinary := ?_
    started := fun i => (S.started i).trans ((S.actual.test i).commonStart_le_weakenCut fit)
    before := late
    references := fun i t past => S.references i t ((earlier i).trans_lt past)
    logarithm_eq := S.logarithm_eq
    rate_eq := S.rate_eq
    usable := fun i => ⟨(S.actual.test i).mem_weaken_domain fit (S.usable i).1 (late i), (S.usable i).2⟩
    clear := S.clear
    threshold_rateGap := S.threshold_rateGap
    ready := S.ready
    angular := ControlledPacketTests.InAngularRooms.of_refines fit (fun _ => rfl) S.angular
    taylor := ?_
    seed := fun i => PacketFlagEvaluation.onRetainedSubrooms (S.seed i) rfl (sub i) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
    lifts := S.lifts
    real_lift := fun i sign t past => S.real_lift i sign t ((earlier i).trans_lt past)
    growth := S.growth
    growth_pos := S.growth_pos
    grows := S.grows }
  · intro i
    change (S.actual.test i).ordinary.weaken fit.2.2.2.2.2.2.2.2.1 = X.tests.test W.jetOrder i
    rw [S.ordinary i]
    exact strip_test_weaken_eq X.tests jets _ i
  · obtain ⟨D⟩ := S.taylor
    exact ⟨{
      constant := D.constant
      constant_positive := D.constant_positive
      smallJets := D.smallJets
      real_jet_bound := fun i j a ha t inside past => D.real_jet_bound i j a (ha.trans_eq taylor) t inside ((earlier i).trans past)
      positive_jet_small := fun L i j a ha0 ha t inside past window =>
        D.positive_jet_small L i j a ha0 (ha.trans_eq taylor) t inside ((earlier i).trans past) window
      comparison := by
        intro i sign j l t v inside past
        have h := D.comparison i sign j l t v (sub i sign j inside) ((earlier i).trans past)
        simpa only [taylor, B, ControlledPacketTests.weaken, PacketTest.weaken, OrdinaryTest.weaken] using h }⟩

/-- At the literal shorter cut all selected trial points still have the
same serving, with the longer serving available as its reference. -/
def WindowFrameServing.atReadingCut (S : WindowFrameServing C mark power Long X)
    (fit : W.Refines Long) (late : ∀ i, (S.actual.test i).workingAnchor - W.backstep < (X.point i).re) :
    WindowFrameServing C mark power W X :=
  S.atRefinedCut fit rfl rfl rfl late

/-- The selected strip can be viewed from a later start at or before
the actual serving. The target and the family remain the same. -/
def WindowFrameServing.later (S : WindowFrameServing C mark power W X)
    (start : ι → ℝ) (old : ∀ i, X.start i ≤ start i) (before : ∀ i, start i < (X.point i).re)
    (held : ∀ i, start i ≤ (S.actual.test i).geometry.commonStart) :
    WindowFrameServing C mark power W (X.later start old before) :=
  { S with started := held }

#print axioms WindowFrameServing.atRefinedCut
#print axioms WindowFrameServing.atReadingCut

end Hilbert16.CleanRoom
