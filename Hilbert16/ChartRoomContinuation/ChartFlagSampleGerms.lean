import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.ChartRoomContinuation.ChartFrameSelectedSample
/-! # Flag germs at matching inputs on a common chart frame -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Filter Set Hilbert16.Blueprint Hilbert16.OneRateLayers
open scoped Topology
open private chartLogarithms_same_germ from Hilbert16.ChartRoomContinuation.ChartFrameSelectedSample

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : RealFlagCoordinates F n b} {E : FlagChartExtension C}
  {core : PacketCore (FlagLift F) F n b} {R S : PacketRequest m n k b}
  {old : PacketTest F n b R} {next : PacketTest F n b S}

private theorem logarithm_rep {regular : FlagChartRegular E} {l : Fin m}
    {g : LiftedFunction (FlagLift F) (n + k)} (formula : g = flagFrameLogarithm E regular l)
    {tag : FlagLift F} {x : ComplexSpace (n + k)} (r : RepresentativeAt g tag x) :
    x ∈ flagLogDomain E tag ∧ g.value r.representative = fun y => flagLogarithms E tag y l := by
  subst g
  have tagEq : r.representative = tag := r.same_lift
  change x ∈ flagLogDomain E tag ∧ (fun y => flagLogarithms E r.representative y l) = _
  exact ⟨tagEq ▸ r.contains, congrArg (fun lift y => flagLogarithms E lift y l) tagEq⟩

private theorem freeLog_at_sample {regular : FlagChartRegular E}
    (formula : core.logarithm = fun _ _ i => flagFrameLogarithm E regular i)
    {Q : PacketRequest m n k b} {t : PacketTest F n b Q} (ev : PacketEvaluation core t)
    (sign : Bool) (j : Fin m) {z : ℂ} (inside : z ∈ (t.geometry.room sign j).domain) (v : Fin k) :
    flagLogarithms E (ev.lift sign j) (t.input z) (F.freeNode v) = t.path.freeLog z v := by
  let l := F.freeNode v
  obtain ⟨r, jets⟩ := (ev.logarithm sign j l).sample_representative inside
  have tag := ev.logarithm_lift sign j l
  obtain ⟨_, value⟩ := logarithm_rep (congrFun (congrFun (congrFun formula sign) j) l) r
  have identity := jets []
  rw [value] at identity
  change (ev.logarithm sign j l).jet [] z =
    flagLogarithms E ((ev.logarithm sign j l).lift) (t.input z) l at identity
  calc
    flagLogarithms E (ev.lift sign j) (t.input z) l =
        flagLogarithms E ((ev.logarithm sign j l).lift) (t.input z) l :=
      congrArg (fun lift => flagLogarithms E lift (t.input z) l) tag.symm
    _ = (ev.logarithm sign j l).jet [] z := identity.symm
    _ = t.path.freeLog z v := (ev.logarithm_identity sign j l z inside).trans
      ((t.geometry.determination sign j).free_identity z
        (t.geometry.domain_inside sign j inside) v)

/-- Two evaluations in the same frame preserve the logarithm germ at a
common independent input with matching free logarithms.
Source: `04-calculus.tex:141–158,223–241,663–694`. -/
theorem chartSample_logarithmGerm {regular : FlagChartRegular E}
    (formula : core.logarithm = fun _ _ i => flagFrameLogarithm E regular i)
    (Ev : PacketEvaluation core old) (V' : PacketEvaluation core next)
    {z : ℂ} (input : old.input z = next.input z) (free : old.path.freeLog z = next.path.freeLog z)
    (sign : Bool) (j l : Fin m) (oldRoom : z ∈ (old.geometry.room sign j).domain)
    (newRoom : z ∈ (next.geometry.room sign j).domain)
    (r : RepresentativeAt (core.logarithm sign j l) (Ev.logarithm sign j l).lift (old.input z))
    (s : RepresentativeAt (core.logarithm sign j l) (V'.logarithm sign j l).lift (next.input z)) :
    (core.logarithm sign j l).value r.representative =ᶠ[𝓝 (old.input z)]
      (core.logarithm sign j l).value s.representative := by
  have rule := congrFun (congrFun (congrFun formula sign) j) l
  obtain ⟨oldDomain, oldRep⟩ := logarithm_rep rule r
  obtain ⟨newDomain, newRep⟩ := logarithm_rep rule s
  rw [oldRep, newRep]
  change (fun y => flagLogarithms E ((Ev.logarithm sign j l).lift) y l) =ᶠ[𝓝 (old.input z)]
    (fun y => flagLogarithms E ((V'.logarithm sign j l).lift) y l)
  rw [Ev.logarithm_lift, V'.logarithm_lift]
  have domOld : old.input z ∈ flagLogDomain E (Ev.lift sign j) :=
    Ev.logarithm_lift sign j l ▸ oldDomain
  have domNew : next.input z ∈ flagLogDomain E (V'.lift sign j) :=
    V'.logarithm_lift sign j l ▸ newDomain
  refine chartLogarithms_same_germ E domOld (input.symm ▸ domNew) (fun v => ?_) l
  rw [freeLog_at_sample formula Ev sign j oldRoom, input,
    freeLog_at_sample formula V' sign j newRoom, free]

/-- The band background is a single function of the ordinary input,
independent of its two retained marks.
Source: `04-calculus.tex:141–158,223–241`. -/
theorem chartSample_backgroundGerm {regular : FlagChartRegular E}
    (frame : core.backgroundAtlas = flagFrameBackgroundAtlas E regular)
    (sign : Bool) (j l : Fin m) (r s : (core.background sign j l).Representative) :
    (core.background sign j l).value r = (core.background sign j l).value s := by
  revert r s
  rw [core.background_raw_identity, frame]
  intro r s
  rfl

#print axioms chartSample_logarithmGerm
#print axioms chartSample_backgroundGerm

end Hilbert16.FramePolynomial.ChartRoomAssembly
