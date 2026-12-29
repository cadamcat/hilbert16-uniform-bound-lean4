import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.Pending.PacketStartRestriction
import Hilbert16.CleanRoom.Calculus.ChartFrame
import Hilbert16.CleanRoom.Calculus.ReservedWindowPreparedProduction
/-! # Restriction of the selected working histories to later starts -/

noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Filter Set Hilbert16.Blueprint Hilbert16.OneRateLayers.PathSupply
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {near : Set (ComplexSpace n)}
  {growth : PacketRequest m n k b → ℝ} {R : PacketRequest m n k b} {ι : Type}

/-- The selected ordinary strip, angular parameters and differentiated
estimates serve after a restriction of the existing evaluated family.
Source: `03-separation.tex:91–112`; `04-calculus.tex:46–77,95–127`. -/
theorem WindowTrackedFamily.of_startRestriction
    {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    {B : DifferentiatedPacketBounds A E} {s anchor : ι → ℝ}
    (held : WindowTrackedFamily V near growth A E)
    (Q : PacketFamilyStartRestriction A E B s anchor)
    (hs : ∀ i, (A.test i).geometry.commonStart ≤ s i)
    (ha : ∀ i, (A.test i).workingAnchor ≤ anchor i) :
    WindowTrackedFamily V near growth Q.controlled.family Q.evaluation := by
  let cut := Q.controlled
  have after (i : ι) : (A.test i).workingAnchor - R.backstep ≤ (cut.family.test i).workingAnchor - R.backstep :=
    sub_le_sub_right ((ha i).trans (cut.tests i).anchor.ge) _
  obtain ⟨O, box, whole, refs, compact, inside, maps, ordinary, started, slow⟩ := held.strips
  obtain ⟨p, low, high, powers⟩ := held.power
  refine ⟨⟨O, box, ?_, ?_, compact, inside, maps, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_,
    ⟨p, low, high, fun i => (cut.tests i).sidePower.trans (powers i)⟩,
    fun L fit => Q.growth L _ (held.labels L fit)⟩
  · intro i
    rw [(cut.tests i).path]
    exact whole i
  · intro i t past
    change packetRealSourcePath (cut.family.test i) t ∈ V.chart.realDomain ∧
      (cut.family.test i).path.referenceBackground t =
        V.chart.realBackgroundFunction (packetRealSourcePath (cut.family.test i) t)
    simpa only [packetRealSourcePath, (cut.tests i).path, (cut.tests i).ordinary] using
      refs i t ((after i).trans_lt past)
  · intro i
    rw [(cut.tests i).ordinary]
    exact ordinary i
  · exact fun i => (started i).trans (after i)
  · have anchors : (fun i => (cut.family.test i).path.anchor) = fun i => (A.test i).path.anchor :=
      funext fun i => congrArg (·.anchor) (cut.tests i).path
    rw [anchors]
    exact slow.later after
  · intro i
    rw [(cut.tests i).path]
    exact (held.explicit i).mono (after i)
  · obtain ⟨angles, enough, rooms⟩ := held.angular
    refine ⟨angles, enough, fun i => ?_⟩
    let move := cut.tests i
    obtain ⟨epsilon, side, upper, buffer, lower⟩ := rooms i
    have starts (sign : Bool) (j : Fin m) :
        ((A.test i).geometry.room sign j).start ≤ ((cut.family.test i).geometry.room sign j).start :=
      ((A.test i).geometry.common_start sign j).trans_le
        ((hs i).trans ((move.start.symm.trans ((cut.family.test i).geometry.common_start sign j).symm).le))
    refine ⟨fun j => (congrFun move.epsilon j).trans (epsilon j), move.sideWeight.trans side, ?_, ?_, ?_⟩
    · intro sign j u past
      obtain ⟨_, _, side, upperEq, _, width⟩ := move.rooms sign j
      have rate := congrArg (fun path : FreePath F => path.rate j u) move.path
      have reference := congrArg (fun path : FreePath F => path.referenceLog j u) move.path
      rw [side, upperEq, width, move.constant, rate, reference, move.bufferPower]
      exact upper sign j u ((starts sign j).trans_lt past)
    · rw [move.sidePower, move.bufferPower]
      exact buffer
    · intro sign j first u past
      have rate := congrArg (fun path : FreePath F => path.rate j u) move.path
      rw [rate, (move.rooms sign j).1]
      exact lower sign j first u ((starts sign j).trans_lt past)
  · obtain ⟨T⟩ := held.taylor
    refine ⟨⟨T.constant, T.constant_positive, T.smallJets, ?_, ?_, ?_⟩⟩
    · intro i j a ha' u hu bound
      rw [(cut.tests i).ordinary] at hu ⊢
      exact T.real_jet_bound i j a ha' u hu ((after i).trans bound)
    · intro L i j a a0 ha' u hu bound close
      rw [(cut.tests i).ordinary] at hu ⊢
      rw [(cut.tests i).path] at close
      exact T.positive_jet_small L i j a a0 ha' u hu ((after i).trans bound) close
    · intro i sign j q u z hz bound
      rw [(cut.tests i).domains] at hz
      rw [(cut.tests i).ordinary]
      exact T.comparison i sign j q u z hz.1 ((after i).trans bound)
  · intro i
    rw [(Q.agreement i).lifts, (cut.tests i).path]
    exact held.lifts i

end Hilbert16.CleanRoom.JointGrowth

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Filter Hilbert16.Blueprint Hilbert16.OneRateLayers.PathSupply
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {near : Set (ComplexSpace n)}
  {growth : PacketRequest m n k b → ℝ}

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
