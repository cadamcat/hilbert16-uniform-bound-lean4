import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.AmbientSourceCoverage
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.PathSupply.ChartEvaluation
/-! # Raw and cutoff representatives at a retained chart sample -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Filter Set Hilbert16.Blueprint Hilbert16.OneRateLayers
open Hilbert16.OneRateLayers.PathSupply
open scoped Topology

variable {a m n k : ℕ} {K : ScalarKernel a} {F : FlagSignature m k} {b : Space n}
  {model : PrimitiveCertificate K} {C : RealFlagCoordinates F n b}
  {A : PrimitiveFlagMap model C} {word : List (Fin a)} {E : FlagChartExtension C}
  {V : Set (Space k)} {R S : PacketRequest m n k b}
  {old : PacketTest F n b R} {next : PacketTest F n b S}

private def coveredInputs {Tag : Type} (g : LiftedFunction Tag (n + k))
    (t : PacketTest F n b S) (tag : Tag) : Set ℂ :=
  {z | z ∈ t.ordinary.domain ∩ t.path.domain ∧ Nonempty (RepresentativeAt g tag (t.input z))}

private theorem coveredInputs_open {Tag : Type} (g : LiftedFunction Tag (n + k))
    (t : PacketTest F n b S) (tag : Tag) : IsOpen (coveredInputs g t tag) :=
  representativeAt_isOpen_setOf g tag (t.ordinary.domain_open.inter t.path.domain_open)
    (input_continuousOn t)

private def coveredEvaluation {Tag : Type} (g : LiftedFunction Tag (n + k))
    (t : PacketTest F n b S) (tag : Tag) : LiftedEvaluation g (coveredInputs g t tag) t.input :=
  g.evaluationOfPointCoverage _ (coveredInputs_open g t tag) t.input
    ((input_continuousOn t).mono (fun _ hx => hx.1)) tag (fun _ hx => hx.2)

private theorem rawGerm_of_copies {Tag : Type} {g : LiftedFunction Tag (n + k)}
    (copies : ∀ tag (r : g.Representative), ∃ s : g.Representative,
      g.tag s = tag ∧ g.domain s = g.domain r ∧ g.value s = g.value r)
    {x : ComplexSpace (n + k)} {tag tag' : Tag}
    (r : RepresentativeAt g tag x) (s : RepresentativeAt g tag' x) :
    g.value r.representative =ᶠ[𝓝 x] g.value s.representative := by
  obtain ⟨p, mark, dom, value⟩ := copies tag' r.representative
  have inside : x ∈ g.domain p := dom.symm ▸ r.contains
  rw [← value]
  filter_upwards [(g.domain_open p).mem_nhds inside,
    (g.domain_open s.representative).mem_nhds s.contains] with y yp ys
  exact g.overlap p s.representative (mark.trans s.same_lift.symm) ⟨yp, ys⟩

/-- Extend the frame's raw and cutoff evaluations on the tested input domain.
At a sample with unchanged complex input, the retained raw copies and cutoff
representatives supply the original atom germs. The flag and background
evaluations of the prepared test are retained.
Source: `04-calculus.tex:90–122,141–158,223–241,663–673`. -/
theorem chartFrameSample_rawAndCutoff (P : ChartFramePacket A word E V)
    (copies : ∀ sign α, let g := P.core.raw sign α
      ∀ tag (r : g.Representative), ∃ s : g.Representative,
        g.tag s = tag ∧ g.domain s = g.domain r ∧ g.value s = g.value r)
    (Ev : PacketEvaluation P.core old) (base : PacketEvaluation P.core next)
    {z : ℂ} (tested : z ∈ next.ordinary.domain ∩ next.path.domain)
    (input : old.input z = next.input z) :
    ∃ V' : PacketEvaluation P.core next,
      V'.lift = base.lift ∧
      V'.terminalLift = base.terminalLift ∧
      V'.backgroundRawDomain = base.backgroundRawDomain ∧
      V'.coverageThreshold = base.coverageThreshold ∧
      (∀ a : PacketAtom P.core, (∃ (sign : Bool) (label : PacketLabel m), a = .raw sign label) ∨
        (∃ c : P.core.Cutoff, a = .cutoff c) →
        z ∈ a.domain Ev → z ∈ a.domain V' ∧
        ∀ (r : RepresentativeAt a.function ((a.evaluation Ev).lift) (old.input z))
          (s : RepresentativeAt a.function ((a.evaluation V').lift) (next.input z)),
          a.function.value r.representative =ᶠ[𝓝 (old.input z)] a.function.value s.representative) ∧
      (ChartFrameBackgroundEvaluation E P.regular base →
        ChartFrameBackgroundEvaluation E P.regular V') := by
  let rawDomain (sign : Bool) (α : PacketLabel m) :=
    coveredInputs (P.core.raw sign α) next (base.raw sign α).lift
  have keeps (sign : Bool) (α : PacketLabel m) (sign' : Bool) (j : Fin m)
      {w : ℂ} (hw : w ∈ (next.geometry.room sign' j).domain)
      (hraw : w ∈ base.domain sign α) : w ∈ rawDomain sign α := by
    obtain ⟨r, _⟩ := (base.raw sign α).sample_representative hraw
    exact ⟨⟨(next.room_ordinary_range hw).1, next.geometry.path_domain sign' j hw⟩, ⟨r⟩⟩
  let V' : PacketEvaluation P.core next := {
    base with
    domain := rawDomain
    domain_open := fun sign α => coveredInputs_open _ _ _
    raw := fun sign α => coveredEvaluation (P.core.raw sign α) next (base.raw sign α).lift
    raw_lift := base.raw_lift
    raw_terminal_lift := base.raw_terminal_lift
    requested_band := by
      intro sign j α ha w hw
      exact keeps sign ⟨j.castSucc, α⟩ sign j
        (next.admittedRegion_subset_domain _ _ _ _ hw) (base.requested_band sign j α ha hw)
    requested_domains := by
      intro u hu
      cases h : u.backgroundNode with
      | none =>
        have covered := base.requested_domains u hu
        simp only [h] at covered ⊢
        intro owned w hw
        exact keeps u.sign u.label u.sign u.owner
          (next.admittedRegion_subset_domain _ _ _ _ hw) (covered owned hw)
      | some l => simpa only [h] using base.requested_domains u hu
    cutoffDomain := fun c => coveredInputs (P.core.cutoff c) next (Ev.cutoff c).lift
    cutoff := fun c => coveredEvaluation (P.core.cutoff c) next (Ev.cutoff c).lift }
  refine ⟨V', rfl, rfl, rfl, rfl, ?_, fun h => h⟩
  intro atom kind inside
  rcases kind with ⟨sign, α, rfl⟩ | ⟨c, rfl⟩
  · obtain ⟨r, _⟩ := (Ev.raw sign α).sample_representative inside
    obtain ⟨p, mark, domain, _⟩ := copies sign α (base.raw sign α).lift r.representative
    have covered : Nonempty (RepresentativeAt (P.core.raw sign α) (base.raw sign α).lift
        (next.input z)) := ⟨⟨p, input ▸ (domain.symm ▸ r.contains), mark⟩⟩
    refine ⟨⟨tested, covered⟩, ?_⟩
    intro r' s
    let s' : RepresentativeAt (P.core.raw sign α) (base.raw sign α).lift (old.input z) :=
      ⟨s.representative, input.symm ▸ s.contains, s.same_lift⟩
    exact rawGerm_of_copies (copies sign α) r' s'
  · obtain ⟨r, _⟩ := (Ev.cutoff c).sample_representative inside
    have covered : Nonempty (RepresentativeAt (P.core.cutoff c) (Ev.cutoff c).lift
        (next.input z)) := ⟨input ▸ r⟩
    refine ⟨⟨tested, covered⟩, ?_⟩
    intro r' s
    exact Filter.EventuallyEq.of_eq (P.cutoff_values c r'.representative s.representative)

#print axioms chartFrameSample_rawAndCutoff

end Hilbert16.FramePolynomial.ChartRoomAssembly
