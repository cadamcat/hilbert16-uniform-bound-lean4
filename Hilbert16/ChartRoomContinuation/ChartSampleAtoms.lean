import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.ChartRoomContinuation.ChartFlagSampleGerms
import Hilbert16.ChartRoomContinuation.PayloadSampleBackgrounds
import Hilbert16.ChartRoomContinuation.SampleRawGerms
/-! # The finite atoms of a selected sample in a common frame -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Filter Set Hilbert16.Blueprint Hilbert16.OneRateLayers
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : RealFlagCoordinates F n b} {E : FlagChartExtension C}
  {core : PacketCore (FlagLift F) F n b} {R S : PacketRequest m n k b}
  {old : PacketTest F n b R} {next : PacketTest F n b S}

/-- At the unchanged independent input of a chart sample, background,
cutoff and logarithm atoms keep their original germs. The main raw atoms
need only their local representatives at the selected evaluation's marks.
Source: `04-calculus.tex:90–158,223–241,663–694,795–817`. -/
theorem chartSample_evaluation_of_rawGerms {regular : FlagChartRegular E}
    (frame : core.backgroundAtlas = flagFrameBackgroundAtlas E regular)
    (logarithm : core.logarithm = fun _ _ i => flagFrameLogarithm E regular i)
    (Ev : PacketEvaluation core old) (base : PacketEvaluation core next)
    (atoms : List (PacketAtom core)) {z : ℂ}
    (tested : z ∈ next.ordinary.domain ∩ next.path.domain)
    (input : old.input z = next.input z) (free : old.path.freeLog z = next.path.freeLog z)
    (bands : ∀ sign j, z ∈ (old.geometry.room sign j).domain → z ∈ (next.geometry.room sign j).domain)
    (copies : RawSampleGerms Ev base atoms z) :
    ∃ V' : PacketEvaluation core next, V'.lift = base.lift ∧
      ∀ a : PacketAtom core, a ∈ atoms → z ∈ a.domain Ev →
        z ∈ a.domain V' ∧
        ∀ (r : RepresentativeAt a.function (a.evaluation Ev).lift (old.input z))
          (s : RepresentativeAt a.function (a.evaluation V').lift (next.input z)),
          a.function.value r.representative =ᶠ[𝓝 (old.input z)] a.function.value s.representative := by
  obtain ⟨raw, liftRaw, _, _, _, rawSample⟩ :=
    packetSample_extendRawAndCutoffs Ev base atoms tested input copies
  obtain ⟨V', liftBg, unchanged, bgSample⟩ :=
    chartSample_extendBackgroundRaws regular frame Ev raw tested input
  refine ⟨V', liftBg.trans liftRaw, ?_⟩
  have kept (a : PacketAtom core) (belongs : a ∈ atoms) (inside : z ∈ a.domain Ev)
      (kind : (∃ (s : Bool) (α : PacketLabel m), a = .raw s α) ∨ ∃ c : core.Cutoff, a = .cutoff c)
      (other : ∀ l s α, a ≠ .backgroundRaw l s α) :
      z ∈ a.domain V' ∧
        ∀ (r : RepresentativeAt a.function (a.evaluation Ev).lift (old.input z))
          (s : RepresentativeAt a.function (a.evaluation V').lift (next.input z)),
          a.function.value r.representative =ᶠ[𝓝 (old.input z)] a.function.value s.representative := by
    obtain ⟨dom, angle⟩ := unchanged a other
    obtain ⟨present, germs⟩ := rawSample a belongs kind inside
    refine ⟨dom.symm ▸ present, fun r s => ?_⟩
    exact germs r ⟨s.representative, s.contains, s.same_lift.trans angle⟩
  intro a belongs inside
  cases a with
  | raw sign α =>
      exact kept _ belongs inside (Or.inl ⟨sign, α, rfl⟩) (by intro l s β h; cases h)
  | cutoff c =>
      exact kept _ belongs inside (Or.inr ⟨c, rfl⟩) (by intro l s β h; cases h)
  | backgroundRaw l sign α => exact bgSample l sign α inside
  | background sign j l =>
      exact ⟨bands sign j inside, fun r s => Filter.EventuallyEq.of_eq
        (chartSample_backgroundGerm frame sign j l r.representative s.representative)⟩
  | logarithm sign j l =>
      refine ⟨bands sign j inside, fun r s => ?_⟩
      exact chartSample_logarithmGerm logarithm Ev V' input free sign j l inside
        (bands sign j inside) r s

#print axioms chartSample_evaluation_of_rawGerms

end Hilbert16.FramePolynomial.ChartRoomAssembly
