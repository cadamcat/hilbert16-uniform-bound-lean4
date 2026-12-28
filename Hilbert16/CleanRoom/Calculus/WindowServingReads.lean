import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorData
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularBandReads
import Hilbert16.CleanRoom.Calculus.ChartBarrier
import Hilbert16.CleanRoom.Calculus.ChartCarried
import Hilbert16.CleanRoom.Calculus.ChartFrame
import Hilbert16.CleanRoom.Calculus.ExplicitFreePath
import Hilbert16.CleanRoom.Calculus.RootChartServed
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TrialBandReads
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.WindowFrame
import Hilbert16.CleanRoom.Calculus.WindowRoomService
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.RequestRooms.AngularRooms
/-! # Receipts at served anchor-window trials -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.ImplicitRoots
open scoped Topology

section Explicit

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
  {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {power : ℝ} {near : Set (ComplexSpace n)} {order : ℕ}
  {W : PacketRequest m n k b} {n₁ : ℕ} {b₁ : Space n₁} {R₁ : PacketRequest m n₁ k b₁} {ι : Type}
  {A : ControlledPacketTests F b₁ R₁ ι} {X : WindowFrameTrials C near order A}

/-- A served member is explicit from its working start when its reference member is explicit down to a cut at most that
start, after the start of the reference, and the served path starts no later.
Source: `02-flags.tex:288–336,429–487`; `04-calculus.tex:795–855`. -/
theorem WindowFrameServing.explicit (S : WindowFrameServing C mark power W X) {i : ι} {cut : ℝ}
    (explicit : ExplicitPath (A.test i).path cut) (start : (S.actual.test i).path.start ≤ (A.test i).path.start)
    (started : (A.test i).path.start ≤ cut) (later : cut ≤ (S.actual.test i).workingAnchor - W.backstep) :
    ExplicitPath (S.actual.test i).path ((S.actual.test i).workingAnchor - W.backstep) :=
  (explicit.of_same (S.free_log i) (S.anchor i) ((S.marks i).trans explicit.free_marks) start started).mono later

end Explicit

section Reads

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}

section Serving

variable {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {power : ℝ} {near : Set (ComplexSpace n)} {order : ℕ}
  {W : PacketRequest m n k b} {n₁ : ℕ} {b₁ : Space n₁} {R₁ : PacketRequest m n₁ k b₁}
  {ι : Type} {A : ControlledPacketTests F b₁ R₁ ι} {X : WindowFrameTrials C near order A}

/-- The input of a served test at the point of its trial. -/
theorem WindowFrameServing.input_point (S : WindowFrameServing C mark power W X) (i : ι) :
    (S.actual.test i).input (X.point i) = X.input i := by
  simp only [PacketTest.input, WindowFrameTrials.input, S.free_log i, S.ordinary i, X.tests.test_value]

/-- A trial point above the lower edge of a collar of the reference is above the good contour of the served test. -/
theorem WindowFrameServing.above (S : WindowFrameServing C mark power W X) (i : ι) (p : Fin m)
    (over : ((A.test i).geometry.room (X.sign i) p).good (X.point i).re -
      ((A.test i).geometry.room (X.sign i) p).collarWidth (X.point i).re < signedHeight (X.sign i) (X.point i)) :
    ((S.actual.test i).geometry.room (X.sign i) p).good (X.point i).re < signedHeight (X.sign i) (X.point i) := by
  have started : ((S.actual.test i).geometry.room (X.sign i) p).start < (X.point i).re := by
    rw [(S.actual.test i).geometry.common_start]
    exact S.before i
  linarith [S.clear i p over, ((S.actual.test i).geometry.room (X.sign i) p).collar_positive _ started]

/-- A trial point stays above the good contour of the previous band in the rooms of the served test. -/
theorem WindowFrameServing.clearPoint (S : WindowFrameServing C mark power W X) (i : ι) :
    ClearPoint (S.actual.test i) (X.sign i) (X.band i) (X.point i) := by
  refine ⟨?_, X.upward i, S.usable i, fun h => ?_⟩
  · rw [← (S.actual.test i).geometry_backstep]
    exact S.before i
  · refine S.above i _ ?_
    have room := (X.usable i).1
    rw [← (A.test i).geometry.entering_boundary (X.sign i) (X.band i) h (X.point i).re
      (((A.test i).geometry.common_start _ _) ▸ room.1)]
    exact room.2.1

/-- A far reference column is a target of the served test. -/
theorem WindowFrameServing.target_of_ready (S : WindowFrameServing C mark power W X) {late : RateThreshold m}
    (common : CommonFar S.actual late) (i : ι) (ready : late.Ready (A.test i).path (X.point i).re) :
    ForwardTarget S.actual late i (X.point i) := by
  refine ⟨(S.actual.test i).geometry_backstep.symm.le.trans (S.before i).le, S.ready i, fun e he => ?_⟩
  have same := (common e he).eval_congr (P := (A.test i).path) (Q := (S.actual.test i).path)
    (u := (X.point i).re) fun l => ⟨S.logarithm_eq i l, S.rate_eq i l⟩
  exact (ready e he).trans_eq same.symm

/-- The real determination of the chart is that of the first band of every path of a far trial.
Source: `04-calculus.tex:95–109,223–241`. -/
theorem WindowFrameServing.firstBand_mark (S : WindowFrameServing C mark power W X) (i : ι) (sign : Bool) :
    mark (A.test i).path.freeLog sign C.firstBand =
      C.realLift (freePathInput (A.test i).path (X.tests.reference i) (X.point i).re) := by
  have past : (S.actual.test i).workingAnchor - W.backstep < (X.point i).re := by
    rw [← (S.actual.test i).geometry_backstep]
    exact S.before i
  have h := S.real_lift i sign (X.point i).re past
  rw [S.lifts i] at h
  rw [h]
  congr 1
  funext j
  refine Fin.addCases (fun l => ?_) (fun l => ?_) j
  · simp only [packetRealSourcePath, freePathInput, Fin.append_left, S.ordinary i, X.tests.test_reference]
  · simp only [packetRealSourcePath, freePathInput, Fin.append_right, S.free_log i]

end Serving

/-- A served member follows the explicit rules down to its own cut when its reference does down to its cut and the free
reference logarithms of the reference increase after its start: the trials start after the cut of the reference, and the
served member starts after the trials.
Source: `02-flags.tex:286–336`; `04-calculus.tex:46–57,795–855`. -/
theorem WindowFrameServing.explicitRules {C : PacketCore Tag F n b} {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {power : ℝ}
    {near : Set (ComplexSpace n)} {order : ℕ} {W : PacketRequest m n k b} {n₁ : ℕ} {b₁ : Space n₁}
    {R₁ : PacketRequest m n₁ k b₁} {ι : Type} {A : ControlledPacketTests F b₁ R₁ ι} {X : WindowFrameTrials C near order A}
    (S : WindowFrameServing C mark power W X) (i : ι)
    (explicit : ExplicitRulesTo (A.test i).path ((A.test i).workingAnchor - R₁.backstep))
    (rising : ∀ l, MonotoneOn ((A.test i).path.referenceLog (F.freeNode l)) (Ioi (A.test i).path.start)) :
    ExplicitRulesTo (S.actual.test i).path ((S.actual.test i).workingAnchor - W.backstep) := by
  refine (explicit.of_freeMarks (S.free_log i) (S.anchor i) (S.marks i) (S.free_reference i) rising
    (A.test i).path_backstep).mono ?_
  rw [← (S.actual.test i).geometry_backstep]
  exact (X.start_after i).trans (S.started i)

/-- A serving of trials serves every part of them. -/
def WindowFrameServing.reindex {C : PacketCore Tag F n b} {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {power : ℝ}
    {near : Set (ComplexSpace n)} {order : ℕ} {W : PacketRequest m n k b} {n₁ : ℕ} {b₁ : Space n₁}
    {R₁ : PacketRequest m n₁ k b₁} {ι κ ν : Type} {A : ControlledPacketTests F b₁ R₁ ι} {X : WindowFrameTrials C near order A}
    {index : κ → ι} (S : WindowFrameServing C mark power W (X.reindex index)) (g : ν → κ) :
    WindowFrameServing C mark power W (X.reindex fun a => index (g a)) where
  actual := S.actual.reindex g
  free_log a := S.free_log (g a)
  anchor a := S.anchor (g a)
  marks a := S.marks (g a)
  free_reference a := S.free_reference (g a)
  joins a := S.joins (g a)
  side_power a := S.side_power (g a)
  buffers a := S.buffers (g a)
  ordinary a := S.ordinary (g a)
  started a := S.started (g a)
  before a := S.before (g a)
  references a := S.references (g a)
  logarithm_eq a := S.logarithm_eq (g a)
  rate_eq a := S.rate_eq (g a)
  usable a := S.usable (g a)
  clear a := S.clear (g a)
  threshold_rateGap := S.threshold_rateGap
  ready a := S.ready (g a)
  angular := S.angular.elim fun p h => ⟨p, h.1, fun a => h.2 (g a)⟩
  taylor := S.taylor.map fun T => {
    constant := T.constant
    constant_positive := T.constant_positive
    smallJets := T.smallJets
    real_jet_bound := fun a => T.real_jet_bound (g a)
    positive_jet_small := fun L a => T.positive_jet_small L (g a)
    comparison := fun a => T.comparison (g a) }
  seed a := S.seed (g a)
  lifts a := S.lifts (g a)
  real_lift a := S.real_lift (g a)
  growth := S.growth
  growth_pos := S.growth_pos
  grows a := S.grows (g a)

/-- A served family over an explicit reference family is explicit from its working starts, when the served paths start
no later. Source: `02-flags.tex:288–336,429–487`; `04-calculus.tex:795–855`. -/
theorem WindowFrameServing.explicitAll {Tag : Type} {C : PacketCore Tag F n b}
    {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {power : ℝ} {near : Set (ComplexSpace n)} {order : ℕ}
    {W : PacketRequest m n k b} {n₁ : ℕ} {b₁ : Space n₁} {R₁ : PacketRequest m n₁ k b₁} {κ : Type}
    {A : ControlledPacketTests F b₁ R₁ κ} {X : WindowFrameTrials C near order A} (S : WindowFrameServing C mark power W X)
    (explicit : ∀ i, ExplicitPath (A.test i).path ((A.test i).workingAnchor - R₁.backstep))
    (start : ∀ i, (S.actual.test i).path.start ≤ (A.test i).path.start) :
    ∀ i, ExplicitPath (S.actual.test i).path ((S.actual.test i).workingAnchor - W.backstep) := by
  intro i
  refine S.explicit (explicit i) (start i) (A.test i).path_backstep ?_
  rw [← (S.actual.test i).geometry_backstep]
  exact (X.start_after i).trans (S.started i)

/-- A served member of a family over paths which follow the explicit rules down to their cut is carried by the chart
at the power of the service.
Source: `04-calculus.tex:46–77,663–694,795–855`. -/
theorem WindowFrameServing.chartCarries {C : PacketCore Tag F n b} {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag}
    {power : ℝ} {near : Set (ComplexSpace n)} {order : ℕ} {W : PacketRequest m n k b} {n₁ : ℕ} {b₁ : Space n₁}
    {R₁ : PacketRequest m n₁ k b₁} {ι : Type} {A : ControlledPacketTests F b₁ R₁ ι} {X : WindowFrameTrials C near order A}
    (S : WindowFrameServing C mark power W X)
    (explicit : ∀ i, ExplicitRulesTo (A.test i).path ((A.test i).workingAnchor - R₁.backstep))
    (rising : ∀ i l, MonotoneOn ((A.test i).path.referenceLog (F.freeNode l)) (Set.Ioi (A.test i).path.start)) :
    ChartCarries C power S.actual :=
  ⟨fun i => S.explicitRules i (explicit i) (rising i), fun i => (S.side_power i).le, S.references, S.taylor⟩

theorem WindowFrameServing.background_jets {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {power : ℝ} {near : Set (ComplexSpace n)}
    {order : ℕ} {W : PacketRequest m n k b} {n₁ : ℕ} {b₁ : Space n₁} {R₁ : PacketRequest m n₁ k b₁} {ι : Type}
    {A : ControlledPacketTests F b₁ R₁ ι} {X : WindowFrameTrials C near order A} (S : WindowFrameServing C mark power W X) (i : ι)
    (l : Fin m) {a : ℕ} (small : a ≤ order) :
    realJet a (fun t => ((S.actual.test i).path.referenceBackground t l : ℂ)) (X.point i).re =
      realJet a (fun t => ((A.test i).path.referenceBackground t l : ℂ)) (X.point i).re := by
  have past : (S.actual.test i).workingAnchor - W.backstep < (X.point i).re := by
    rw [← (S.actual.test i).geometry_backstep]
    exact S.before i
  have input (t : ℝ) : packetRealSourcePath (S.actual.test i) t =
      freePathInput (A.test i).path (X.tests.reference i) t := by
    funext j
    refine Fin.addCases (fun l => ?_) (fun l => ?_) j
    · simp only [packetRealSourcePath, freePathInput, Fin.append_left, S.ordinary i, X.tests.test_reference]
    · simp only [packetRealSourcePath, freePathInput, Fin.append_right, S.free_log i]
  have germ : (fun t => ((S.actual.test i).path.referenceBackground t l : ℂ)) =ᶠ[𝓝 (X.point i).re]
      fun t => (C.realBackgroundFunction (freePathInput (A.test i).path (X.tests.reference i) t) l : ℂ) := by
    filter_upwards [Ioi_mem_nhds past] with t ht
    rw [(S.references i t ht).2, input t]
  rw [← X.background_jets i l a small]
  simp only [realJet, ← iteratedDeriv_eq_iterate]
  exact germ.iteratedDeriv_eq a

end Reads


end Hilbert16.CleanRoom
