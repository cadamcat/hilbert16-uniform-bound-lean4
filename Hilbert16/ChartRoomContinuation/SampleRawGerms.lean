import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.AmbientSourceCoverage
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagCalculus.RetargetedSourceEvaluations
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.PathSupply.ChartEvaluation
/-! # Local raw and cutoff germs at a retained sample -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Filter Set Hilbert16.Blueprint Hilbert16.OneRateLayers.PathSupply
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {Core : PacketCore Tag F n b} {R S : PacketRequest m n k b}
  {old : PacketTest F n b R} {next : PacketTest F n b S}

/-- Every old local raw representative used at the sample has the same
germ at the prescribed new raw mark. The representative need only exist
near that one independent input.
Source: `04-calculus.tex:90–122,223–241,663–673`. -/
def RawSampleGerms (oldEval : PacketEvaluation Core old) (nextEval : PacketEvaluation Core next)
    (atoms : List (PacketAtom Core)) (z : ℂ) : Prop :=
  ∀ sign α, PacketAtom.raw sign α ∈ atoms → z ∈ oldEval.domain sign α →
    let g := Core.raw sign α
    ∀ r : RepresentativeAt g (oldEval.raw sign α).lift (old.input z),
      ∃ s : RepresentativeAt g (nextEval.raw sign α).lift (old.input z),
        g.value r.representative =ᶠ[𝓝 (old.input z)] g.value s.representative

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

/-- Extend the raw and cutoff evaluation at an unchanged independent input.
The old cutoff mark can be kept, and a local raw copy at the new mark
preserves the germ of each prescribed raw atom. Coverage past the
original threshold is retained throughout the actual test rooms.
Source: `04-calculus.tex:90–122,223–241,663–673`. -/
theorem packetSample_extendRawAndCutoffs
    (Ev : PacketEvaluation Core old) (base : PacketEvaluation Core next)
    (atoms : List (PacketAtom Core)) {z : ℂ} (tested : z ∈ next.ordinary.domain ∩ next.path.domain)
    (input : old.input z = next.input z) (copies : RawSampleGerms Ev base atoms z) :
    ∃ V' : PacketEvaluation Core next,
      V'.lift = base.lift ∧
      V'.terminalLift = base.terminalLift ∧
      V'.backgroundRawDomain = base.backgroundRawDomain ∧
      V'.coverageThreshold = base.coverageThreshold ∧
      (∀ a : PacketAtom Core, a ∈ atoms →
        ((∃ (sign : Bool) (label : PacketLabel m), a = .raw sign label) ∨
          (∃ c : Core.Cutoff, a = .cutoff c)) →
        z ∈ a.domain Ev → z ∈ a.domain V' ∧
        ∀ (r : RepresentativeAt a.function ((a.evaluation Ev).lift) (old.input z))
          (s : RepresentativeAt a.function ((a.evaluation V').lift) (next.input z)),
          a.function.value r.representative =ᶠ[𝓝 (old.input z)] a.function.value s.representative) := by
  let rawDomain (sign : Bool) (α : PacketLabel m) :=
    coveredInputs (Core.raw sign α) next (base.raw sign α).lift
  have keeps (sign : Bool) (α : PacketLabel m) (sign' : Bool) (j : Fin m)
      {w : ℂ} (hw : w ∈ (next.geometry.room sign' j).domain)
      (hraw : w ∈ base.domain sign α) : w ∈ rawDomain sign α := by
    obtain ⟨r, _⟩ := (base.raw sign α).sample_representative hraw
    exact ⟨⟨(next.room_ordinary_range hw).1, next.geometry.path_domain sign' j hw⟩, ⟨r⟩⟩
  let V' : PacketEvaluation Core next := {
    base with
    domain := rawDomain
    domain_open := fun sign α => coveredInputs_open _ _ _
    raw := fun sign α => coveredEvaluation (Core.raw sign α) next (base.raw sign α).lift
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
    cutoffDomain := fun c => coveredInputs (Core.cutoff c) next (Ev.cutoff c).lift
    cutoff := fun c => coveredEvaluation (Core.cutoff c) next (Ev.cutoff c).lift }
  refine ⟨V', rfl, rfl, rfl, rfl, ?_⟩
  intro atom wanted kind inside
  rcases kind with ⟨sign, α, rfl⟩ | ⟨c, rfl⟩
  · obtain ⟨r, _⟩ := (Ev.raw sign α).sample_representative inside
    obtain ⟨p, _⟩ := copies sign α wanted inside r
    have covered : Nonempty (RepresentativeAt (Core.raw sign α) (base.raw sign α).lift
        (next.input z)) := ⟨input ▸ p⟩
    refine ⟨⟨tested, covered⟩, ?_⟩
    intro r' s
    obtain ⟨p', germ⟩ := copies sign α wanted inside r'
    let s' : RepresentativeAt (Core.raw sign α) (base.raw sign α).lift (old.input z) :=
      ⟨s.representative, input.symm ▸ s.contains, s.same_lift⟩
    exact germ.trans (RepresentativeAt.same_germ p' s')
  · obtain ⟨r, _⟩ := (Ev.cutoff c).sample_representative inside
    have covered : Nonempty (RepresentativeAt (Core.cutoff c) (Ev.cutoff c).lift
        (next.input z)) := ⟨input ▸ r⟩
    refine ⟨⟨tested, covered⟩, ?_⟩
    intro r' s
    let s' : RepresentativeAt (Core.cutoff c) (Ev.cutoff c).lift (old.input z) :=
      ⟨s.representative, input.symm ▸ s.contains, s.same_lift⟩
    exact RepresentativeAt.same_germ r' s'

#print axioms packetSample_extendRawAndCutoffs

end Hilbert16.FramePolynomial.ChartRoomAssembly
