import Hilbert16.Blueprint.Elimination.NearJets
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaResult
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.OrdinaryLimit
import Hilbert16.CleanRoom.RawFormation
import Hilbert16.CleanRoom.ReadFormula
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.RegimeNear
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.TrackAmbientHit
import Hilbert16.CleanRoom.TrackGrowth
import Hilbert16.CleanRoom.TrackPrefix
import Hilbert16.CleanRoom.TrackedRegime
import Hilbert16.CleanRoom.Unit
import Hilbert16.CleanRoom.UnitModeration
import Hilbert16.CleanRoom.WidthScale
/-! # The width at the selected center and at the physical hit

The regular unit has the same positive limit along the transported
points. The monomial decays by its strict order at these inputs. This
uses no relative comparison with the width at the earlier anchors.
Source: `05-elimination.tex:48–58,178–182,233–252,389–400,1009–1012`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.EliminationCharts

variable {T : Type} {m k n e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r}

theorem Width.Regular.vanishes_tracking (calculus : Packages.FormulaPacketClosure source)
    {w : StageWidth I} (reg : w.Regular I) {t : ℕ → Space (I.n + I.k)} {s : ℕ → ℕ}
    (tr : Tracks I.anchors.point I.b t s) (inside : ∀ᶠ i in atTop, t i ∈ I.field.core.realDomain) :
    (∀ᶠ i in atTop, 0 < w.current I (t i)) ∧ Tendsto (w.current I ∘ t) atTop (𝓝 0) := by
  obtain ⟨ok, result, _⟩ := (calculus.1 I).1 w.unit reg.1
  obtain ⟨c, hc, lim⟩ := reg.2.2
  have unit := I.history.tendsto_value_tracking w.unit ok (result.2.2.2 reg.2.1) result.1
    tr inside (lim.comp tr.1)
  have mono : Tendsto (fun i => I.field.monomial (exponentOfCoordinates I.m w.exponent) (t i))
      atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    exact tr.test inside (fun x => dist (I.field.monomial (exponentOfCoordinates I.m w.exponent) x)
      0 < ε) fun V => Metric.tendsto_nhds.mp (strict_monomial_decay I.field V w.strict) ε hε
  constructor
  · filter_upwards [unit.eventually (lt_mem_nhds hc)] with i hi
    rw [current_product]
    exact mul_pos hi (Real.exp_pos _)
  · have eq := unit.mul mono
    rw [mul_zero] at eq
    exact eq.congr fun i => (current_product I w _).symm

namespace LiftRequest

variable (R : LiftRequest X I L)

variable {R} in
theorem calibrated_parameter_limit {d l : ℕ} {u : Space 1} {a : Space l}
    {t : ThicknessFloor d l I.m I.k} (mode : R.mode = .thickness a u t)
    (cal : R.Calibrated) : Tendsto R.calibratedParameter atTop (𝓝 (u 0)) := by
  have eq : R.calibratedParameter = fun i => R.physicalWidth (R.referenceIndex i) / R.hitScale i := by
    funext i
    rw [calibratedParameter, mode]
  rw [eq]
  rw [Calibrated, mode] at cal
  exact cal

/-- Use the prescribed ratio exactly in the calibrated case. -/
def openingParameter (u : ℝ) : ℕ → ℝ := by
  classical
  exact if R.Calibrated then R.calibratedParameter else fun _ => u

theorem openingParameter_limit {d l : ℕ} {u : Space 1} {a : Space l}
    {t : ThicknessFloor d l I.m I.k} (mode : R.mode = .thickness a u t) :
    Tendsto (R.openingParameter (u 0)) atTop (𝓝 (u 0)) := by
  unfold openingParameter
  split
  · exact calibrated_parameter_limit mode ‹R.Calibrated›
  · exact tendsto_const_nhds

theorem openingParameter_eq (cal : R.Calibrated) (u : ℝ) :
    R.openingParameter u = R.calibratedParameter := by
  rw [openingParameter, if_pos cal]

theorem power_pos : 0 < R.mode.power := by
  cases h : R.mode with
  | thickness b u t => exact t.positive
  | promotion => exact Nat.one_pos

theorem selected_width_limits (calculus : Packages.FormulaPacketClosure source) :
    (∀ᶠ i in atTop, 0 < R.referenceWidth i) ∧ Tendsto R.referenceWidth atTop (𝓝 0) := by
  have g := R.augmented.2.2.2.1.trans C.earlier
  have tr := g.tracks_anchors
  have dom : ∀ᶠ i in atTop, I.inputAt D g (D.anchors.point i) ∈ I.field.core.realDomain :=
    Eventually.of_forall fun i => g.inside _ (D.anchors.admissible i)
  have result := R.regular.vanishes_tracking calculus tr dom
  rw [Endpoint.inputAt_trans R.augmented.2.2.2.1 C.earlier] at result
  exact result

theorem reference_scale (calculus : Packages.FormulaPacketClosure source) :
    (∀ᶠ i in atTop, 0 < R.referenceTransverse i ∧ R.referenceTransverse i ≤ 1) ∧
      Tendsto R.referenceTransverse atTop (𝓝 0) := by
  obtain ⟨pos, lim⟩ := R.selected_width_limits calculus
  have decay := lim.pow R.mode.power
  rw [zero_pow R.power_pos.ne'] at decay
  exact ⟨(pos.mono fun _ h => pow_pos h R.mode.power).and (decay.eventually (ge_mem_nhds one_pos)), decay⟩

theorem selected_scale {W : Endpoint source} (h : I.Earlier W)
    {time : ℕ → ℕ} (clock : ∀ i, I.indexAt W h i = R.referenceIndex (time i)) :
    R.ambientReferenceTransverse ∘ I.indexAt W h = R.referenceTransverse ∘ time := by
  funext i
  simp only [Function.comp_apply, clock, ambientReferenceTransverse_at]

theorem ambientHit_inside : ∀ᶠ i in atTop, R.ambientHit i ∈ I.field.core.realDomain := by
  have ordinary := R.ambientHit_tracks.2.1
  filter_upwards [ordinary.eventually
    (I.field.core.ordinaryDomain_open.mem_nhds I.field.core.ordinary_contains)] with i hi
  have g := R.augmented.2.2.2.1.trans C.earlier
  have mem := g.inside _ (D.anchors.admissible i)
  have free := ((I.field.core.real_domain_product _).mp mem).2
  refine (I.field.core.real_domain_product _).mpr ⟨hi, ?_⟩
  convert free using 1
  exact funext (R.ambientHit_free i)

theorem hitScale_limits (calculus : Packages.FormulaPacketClosure source) :
    (∀ᶠ i in atTop, 0 < R.hitScale i) ∧ Tendsto R.hitScale atTop (𝓝 0) := by
  obtain ⟨pos, lim⟩ := R.regular.vanishes_tracking calculus R.ambientHit_tracks R.ambientHit_inside
  have decay := lim.pow R.mode.power
  rw [zero_pow R.power_pos.ne'] at decay
  exact ⟨pos.mono fun _ h => pow_pos h _, decay⟩

end LiftRequest

#print axioms Width.Regular.vanishes_tracking
#print axioms LiftRequest.openingParameter_limit
#print axioms LiftRequest.openingParameter_eq
#print axioms LiftRequest.power_pos
#print axioms LiftRequest.selected_scale
#print axioms LiftRequest.reference_scale
#print axioms LiftRequest.selected_width_limits
#print axioms LiftRequest.ambientHit_inside
#print axioms LiftRequest.hitScale_limits

end Hilbert16.CleanRoom
