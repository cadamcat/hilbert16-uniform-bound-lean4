import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ColumnLaw
import Hilbert16.CleanRoom.Calculus.RateFamilyPreparation
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.ListedLawDefs.ColumnLaw
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.Tools.JointLawListRateFamily
import Hilbert16.CleanRoom.Tools.JointLawRateBounds
/-! # List replies on prescribed column windows

A reply on the shorter windows used to choose the common column pays
the same reply on the longer windows of a finite request. The
evaluation, bounds and numerical threshold are shared.
Source: `03-separation.tex:149–205`; `04-calculus.tex:101–127,223–241`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Set Hilbert16.Blueprint Hilbert16.CleanRoom.RateFamilyPreparation

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {ι : Type}

/-- The literal reading and good-window condition for the selected joint
estimates at the specified width. -/
def ListReplyWithinAt (W : ListRequest m n k v b) (A : ControlledPacketTests F b W.controls ι)
    (L : Fin v → FrameAtom C) (cuts : ∀ e, WorkingCuts (L e).core (W.member e))
    (seed : ∀ e i, PacketFlagEvaluation (L e).core ((A.withItems (W.items e)).test i))
    (G : Fin v → PacketRequest m n k b → ℝ)
    (Good : (Bool → Fin m → Tag) → Option (Fin m) → Set (Space (n + k))) (width : ℝ)
    (J : OwnEstimates W A L) : Prop :=
    (∀ e i, (J.evaluation e i).lift = (seed e i).lift) ∧
    (∀ e i c word z, z ∈ (J.evaluation e i).cutoffDomain c → z ∈ (seed e i).cutoffDomain c →
      ((J.evaluation e i).cutoff c).jet word z = ((seed e i).cutoff c).jet word z) ∧
    (∀ e t ht, ((J.bounds e).transition t ht).truncation = (cuts e).truncation t ht) ∧
    (∀ e l sign j t ht matchAt, ((J.bounds e).background_transition l sign j t ht matchAt).truncation =
      (cuts e).backgroundTruncation l sign j t ht matchAt) ∧
    (∀ e Q, Q.Refines (W.member e) → PacketLabelGrowth (A.withItems (W.items e)) (J.evaluation e) Q (G e Q)) ∧
    ∃ far : RateThreshold m, CommonFar A far ∧
      (∀ i z, ForwardTarget A far i z → J.threshold.Ready (A.test i).path z.re) ∧
      ∀ e i (u : ℝ), (A.test i).geometry.commonStart < u → ForwardTarget A far i u →
        GoodWindows (A.test i) W.controls.collarWindowConstant (Icc (u - width) (u + width))
          (packetRealSourcePath (A.test i)) (Good (seed e i).lift) u →
        SafeColumn (J.evaluation e i) (J.bounds e).threshold (J.bounds e).constant u

/-- A joint reply whose sufficient good-window condition uses the
chosen width. Its estimates find a common column on the entire safe
interval of the original controls. -/
def ListReplyWithin (W : ListRequest m n k v b) (A : ControlledPacketTests F b W.controls ι)
    (L : Fin v → FrameAtom C) (cuts : ∀ e, WorkingCuts (L e).core (W.member e))
    (seed : ∀ e i, PacketFlagEvaluation (L e).core ((A.withItems (W.items e)).test i))
    (G : Fin v → PacketRequest m n k b → ℝ)
    (Good : (Bool → Fin m → Tag) → Option (Fin m) → Set (Space (n + k))) (width : ℝ) : Prop :=
  ∃ J : OwnEstimates W A L, ListReplyWithinAt W A L cuts seed G Good width J

variable {W : ListRequest m n k v b} {A : ControlledPacketTests F b W.controls ι} {L : Fin v → FrameAtom C}
  {cuts : ∀ e, WorkingCuts (L e).core (W.member e)}
  {seed : ∀ e i, PacketFlagEvaluation (L e).core ((A.withItems (W.items e)).test i)}
  {G : Fin v → PacketRequest m n k b → ℝ} {Good : (Bool → Fin m → Tag) → Option (Fin m) → Set (Space (n + k))}
  {width larger : ℝ}

/-- The shorter sufficient windows can be read from longer ones. -/
theorem ListReplyWithin.of_le (reply : ListReplyWithin W A L cuts seed G Good width) (le : width ≤ larger) :
    ListReplyWithin W A L cuts seed G Good larger := by
  obtain ⟨J, lifts, cutoff, chosen, background, grows, far, numerical, ready, columns⟩ := reply
  refine ⟨J, lifts, cutoff, chosen, background, grows, far, numerical, ready, ?_⟩
  intro e i u after target windows
  exact columns e i u after target (windows.times_mono fun x hx =>
    ⟨(sub_le_sub_left le u).trans hx.1, by linarith [hx.2]⟩)

/-- The native shorter windows pay the public reply. -/
theorem ListReplyWithin.full (reply : ListReplyWithin W A L cuts seed G Good width)
    (le : width ≤ W.controls.safeIntervalLength) : ListReply W A L cuts seed G Good :=
  reply.of_le le

/-- Adding the other family comparisons leaves the shorter column
windows, planned truncations and evaluated packets unchanged. -/
theorem ListReplyWithin.of_rates {H : RateThreshold m} {rates : CommonFar A H} {growth : OrdinaryRoomGrowth A.test H}
    (reply : ListReplyWithin W (rateGapInput A H rates growth) L cuts seed G Good width) :
    ListReplyWithin W A L cuts seed G Good width := by
  obtain ⟨J, lift, cutoff, chosen, background, grows, far, numerical, ready, columns⟩ := reply
  have target {i : ι} {z : ℂ} (h : ForwardTarget A
      ⟨(rateGapInput A H rates growth).threshold.comparisons ++ far.comparisons⟩ i z) :
      ForwardTarget (rateGapInput A H rates growth) far i z := by
    obtain ⟨base, late⟩ := (RateThreshold.ready_append (rateGapInput A H rates growth).threshold far).mp h.2.2
    exact ⟨h.1, RateThreshold.Ready.rateReady base, late⟩
  exact ⟨namedEstimates J, lift, cutoff, chosen, background,
    fun e Q small => namedGrowth (A := A.withItems (W.items e)) (G := H) (rates := rates) (growth := growth)
      (grows e Q small), ⟨(rateGapInput A H rates growth).threshold.comparisons ++ far.comparisons⟩,
    rates_append numerical, fun i z h => ready i z (target h), fun e i u after h good => columns e i u after (target h) good⟩

#print axioms ListReplyWithin.full
#print axioms ListReplyWithin.of_rates

end Hilbert16.CleanRoom.JointGrowth
