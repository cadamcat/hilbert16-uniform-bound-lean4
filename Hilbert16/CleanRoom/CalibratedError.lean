import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AmbientError
import Hilbert16.CleanRoom.AnchorTests
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FreePath
import Hilbert16.CleanRoom.InputComparison
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.LowerError
import Hilbert16.CleanRoom.PowerMove
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.ReadFormula
import Hilbert16.CleanRoom.ReplaySites
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SelectedWidthLimit
import Hilbert16.CleanRoom.TrackAmbientHit
import Hilbert16.CleanRoom.TrackGrowth
import Hilbert16.CleanRoom.TrackPrefix
import Hilbert16.CleanRoom.TrackedRegime
import Hilbert16.CleanRoom.WidthContraction
/-! # The transverse error of a calibrated thickness lift

The projected anchors have all the free inputs of the completed
center. Both readings approach the same ambient anchors. The
calibrated ratio therefore makes the transverse discrepancy a
contraction in the full ambient distance.
Source: `05-elimination.tex:319–332,345–352,383–400`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r order accuracy pw radius : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {V : Segment X I E} {time : ℕ → ℕ} {ρ : ℕ → ℝ}

theorem ambient_width_contract (calculus : Packages.FormulaPacketClosure source)
    (p : CommonInputs D E R.mode.fresh)
    (ht : Tendsto time atTop atTop)
    (clock : ∀ i, I.indexAt E V.earlier i = R.referenceIndex (time i))
    (aligned : ∀ᶠ i in atTop, p.project (E.anchors.point i) = D.anchors.point (time i))
    {u : ℕ → ℝ} {a : ℝ} (limit : Tendsto u atTop (𝓝 a)) :
    ∀ᶠ i in atTop, dist (R.hitScale (time i) * u i)
        (R.width.current I (V.atStart (E.anchors.point i)) ^ R.mode.power * u i) ≤
      dist (R.ambientHit (time i)) (V.atStart (E.anchors.point i)) / 2 := by
  let x := V.atStart ∘ E.anchors.point
  let y := R.ambientHit ∘ time
  have tr : Tracks I.anchors.point I.b x (I.indexAt E V.earlier) := V.earlier.tracks_anchors
  have inside : ∀ᶠ i in atTop, x i ∈ I.field.core.realDomain :=
    Eventually.of_forall fun i => V.earlier.inside _ (E.anchors.admissible i)
  have fixed : ∀ᶠ i in atTop, y i ∈ frozenSlice id x i := by
    have old := R.augmented.2.2.2.1.trans C.earlier
    obtain ⟨hk, _⟩ := Endpoint.inputAt_free old
    filter_upwards [aligned] with i hi j
    have eq := congrFun hi (Fin.natAdd D.n (Fin.cast hk j))
    rw [CommonInputs.project, Fin.append_right, Fin.cast_cast] at eq
    change R.ambientHit (time i) (Fin.natAdd I.n j) =
      I.inputAt E V.earlier (E.anchors.point i) (Fin.natAdd I.n j)
    rw [R.ambientHit_free, old.read_free hk, V.earlier.read_free V.sameFree]
    exact eq.symm
  have near : Tendsto (fun i => y i - x i) atTop (𝓝 0) := by
    have left := (R.ambientHit_tracks.tendsto_sub I.anchors.ordinary_converges).comp ht
    have right := tr.tendsto_sub I.anchors.ordinary_converges
    have both := left.sub right
    rw [sub_zero] at both
    refine both.congr fun i => ?_
    simp only [Function.comp_apply, clock, sub_sub_sub_cancel_right]
    rfl
  exact R.regular.contract calculus R.power_pos tr inside fixed near limit

theorem calibrated_error (calculus : Packages.FormulaPacketClosure source)
    {d l : ℕ} {u : Space 1} {a : Space l} {t : ThicknessFloor d l I.m I.k}
    (mode : R.mode = .thickness a u t) (cal : R.Calibrated)
    (p : CommonInputs D E R.mode.fresh) (keep : p.retains)
    (ht : Tendsto time atTop atTop)
    (clock : ∀ i, I.indexAt E V.earlier i = R.referenceIndex (time i))
    (aligned : ∀ᶠ i in atTop, p.project (E.anchors.point i) = D.anchors.point (time i))
    (equation : ∀ᶠ i in atTop,
      V.atStart (E.anchors.point i) (Fin.castAdd I.k (Fin.cast R.augmented.1.symm (Fin.last J.n))) =
        R.width.current I (V.atStart (E.anchors.point i)) ^ R.mode.power *
          R.calibratedParameter (time i))
    (estimate : R.inputsAtAnchor V D E ρ radius order accuracy)
    (lim : Tendsto (V.hitScale ρ) atTop (𝓝 0)) (pos : ∀ᶠ i in atTop, 0 < V.hitScale ρ i)
    (lt : pw < accuracy) :
    PowerMove (V.atStart ∘ E.anchors.point) (R.ambientHit ∘ time) (V.hitScale ρ) pw := by
  obtain ⟨proj, lower, move⟩ := estimate.lower_error p keep aligned lim pos lt
  refine ambient_error_of_contraction proj lower move pos ?_
  have bound := ambient_width_contract (V := V) calculus p ht clock aligned
    ((calibrated_parameter_limit mode cal).comp ht)
  filter_upwards [bound, ht.eventually (R.hitScale_limits calculus).1, equation] with i hi hp he
  have exactRatio : R.hitScale (time i) * R.calibratedParameter (time i) =
      R.physicalWidth (R.referenceIndex (time i)) := by
    rw [calibratedParameter, mode]
    exact mul_div_cancel₀ _ (ne_of_gt hp)
  rw [he, ← exactRatio]
  exact hi

#print axioms ambient_width_contract
#print axioms calibrated_parameter_limit
#print axioms calibrated_error

end Hilbert16.CleanRoom.LiftRequest
