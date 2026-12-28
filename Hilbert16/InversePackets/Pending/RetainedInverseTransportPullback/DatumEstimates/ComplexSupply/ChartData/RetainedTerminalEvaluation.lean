import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateLibraries.Compatible
import Hilbert16.Blueprint.Elimination.OneRateLibraries.Compatible2
import Hilbert16.Blueprint.Elimination.OneRateLibraries.LayerLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateLibraries.StableLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalNormalization
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRectification
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableFormalNormalization
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.ChartData.PrimitiveRawBranches
import Hilbert16.OneRateLayers.ChargeDefs
import Hilbert16.OneRateLayers.ExtractedArray
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.LayerChartDefs
import Hilbert16.OneRateLayers.LayerPlan
import Hilbert16.OneRateLayers.LayerPrefixSmooth
import Hilbert16.OneRateLayers.LayerRawJet
import Hilbert16.OneRateLayers.PassageSetup
import Hilbert16.OneRateLayers.Stable.ChargeDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StableChartDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePlan
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePrefixSmooth
import Hilbert16.OneRateLayers.Stable.Dispersal.StableRawJet
import Hilbert16.OneRateLayers.Stable.ExtractedArray
import Hilbert16.OneRateLayers.Stable.PassageSetup
/-! # Retained terminal determinations in primitive evaluations -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.InversePackets.DatumEstimates
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped Topology

variable {Tag : Type} {m n k a : ℕ} {F : FlagSignature m k} {b : Space n}

private def evaluationWithTag {d : ℕ} {g : LiftedFunction Tag d}
    {D : Set ℂ} {input : ℂ → ComplexSpace d} (ev : LiftedEvaluation g D input)
    (target : Tag)
    (representations : ∀ r : g.Representative, ∃ s : g.Representative,
      g.tag s = target ∧ g.domain s = g.domain r ∧ g.value s = g.value r) :
    LiftedEvaluation g D input where
  lift := target
  jet := ev.jet
  locally_represented := by
    intro z hz
    obtain ⟨W, r, hopen, member, _, represented⟩ := ev.locally_represented z hz
    obtain ⟨s, tag, domain, value⟩ := representations r
    refine ⟨W, s, hopen, member, tag, ?_⟩
    intro w hw
    rw [domain, value]
    exact represented w hw

/-- A full evaluation with the original terminal determinations, retaining
all domains and independent jets of the new evaluation. Band determinations
and their background and logarithm evaluations stay fixed.
Source: 03-separation.tex:106–109,132–147; 04-calculus.tex:90–109,223–241. -/
structure RetainedTerminalEvaluation {C : PacketCore Tag F n b}
    {R S : PacketRequest m n k b} {old : PacketTest F n b R} {next : PacketTest F n b S}
    (original : PacketEvaluation C old) (base : PacketEvaluation C next) where
  evaluation : PacketEvaluation C next
  raw_domains : evaluation.domain = base.domain
  background_domains : evaluation.backgroundRawDomain = base.backgroundRawDomain
  band_lifts : evaluation.lift = base.lift
  terminal_lifts : evaluation.terminalLift = original.terminalLift
  raw_jets : ∀ sign α, (evaluation.raw sign α).jet = (base.raw sign α).jet
  background_jets : ∀ l sign α,
    (evaluation.backgroundRaw l sign α).jet = (base.backgroundRaw l sign α).jet
  backgrounds : ∀ sign j l, evaluation.background sign j l = base.background sign j l
  logarithms : ∀ sign j l, evaluation.logarithm sign j l = base.logarithm sign j l
  cutoff_domains : evaluation.cutoffDomain = base.cutoffDomain
  cutoffs : ∀ c, HEq (evaluation.cutoff c) (base.cutoff c)

/-- Terminal main and background raw atoms retain the original primitive
lift, even when the band determinations of the two tests differ. -/
theorem RetainedTerminalEvaluation.primitive_lifts {C : PacketCore Tag F n b}
    {R S : PacketRequest m n k b} {old : PacketTest F n b R} {next : PacketTest F n b S}
    {original : PacketEvaluation C old} {base : PacketEvaluation C next}
    (v : RetainedTerminalEvaluation original base) (sign : Bool) (ν : Space m) :
    C.primitiveLift ((original.raw sign (PacketLabel.leaf m ν)).lift) =
        C.primitiveLift ((v.evaluation.raw sign (PacketLabel.leaf m ν)).lift) ∧
      ∀ l, C.primitiveLift ((original.backgroundRaw l sign (PacketLabel.leaf m ν)).lift) =
        C.primitiveLift ((v.evaluation.backgroundRaw l sign (PacketLabel.leaf m ν)).lift) := by
  rw [original.raw_terminal_lift, v.evaluation.raw_terminal_lift, v.terminal_lifts]
  refine ⟨rfl, ?_⟩
  intro l
  rw [original.backgroundRaw_terminal_lift, v.evaluation.backgroundRaw_terminal_lift,
    v.terminal_lifts]

/-- Actual terminal representative transport changes the terminal tags of
a full evaluation without changing its independent jets or domains. It is
used below with the concrete primitive raw formulas.
Source: 04-calculus.tex:93–100,223–241,663–674. -/
theorem packetEvaluation_retaining_terminalLifts {C : PacketCore Tag F n b}
    {R S : PacketRequest m n k b} {old : PacketTest F n b R} {next : PacketTest F n b S}
    (original : PacketEvaluation C old) (base : PacketEvaluation C next)
    (rawRepresentations : ∀ sign (ν : Space m) (r : (C.raw sign (PacketLabel.leaf m ν)).Representative),
      ∃ s, (C.raw sign (PacketLabel.leaf m ν)).tag s = original.terminalLift sign ∧
        (C.raw sign (PacketLabel.leaf m ν)).domain s = (C.raw sign (PacketLabel.leaf m ν)).domain r ∧
        (C.raw sign (PacketLabel.leaf m ν)).value s = (C.raw sign (PacketLabel.leaf m ν)).value r)
    (backgroundRepresentations : ∀ l sign (ν : Space m)
      (r : ((C.backgroundAtlas l).raw sign (PacketLabel.leaf m ν)).Representative),
      ∃ s, ((C.backgroundAtlas l).raw sign (PacketLabel.leaf m ν)).tag s = original.terminalLift sign ∧
        ((C.backgroundAtlas l).raw sign (PacketLabel.leaf m ν)).domain s =
          ((C.backgroundAtlas l).raw sign (PacketLabel.leaf m ν)).domain r ∧
        ((C.backgroundAtlas l).raw sign (PacketLabel.leaf m ν)).value s =
          ((C.backgroundAtlas l).raw sign (PacketLabel.leaf m ν)).value r) :
    Nonempty (RetainedTerminalEvaluation original base) := by
  classical
  have rawRep (sign : Bool) (α : PacketLabel m) (h : α.1 = Fin.last m) :
      ∀ r : (C.raw sign α).Representative, ∃ s,
        (C.raw sign α).tag s = original.terminalLift sign ∧
        (C.raw sign α).domain s = (C.raw sign α).domain r ∧
        (C.raw sign α).value s = (C.raw sign α).value r := by
    obtain ⟨depth, ν⟩ := α
    dsimp only at h
    subst depth
    exact rawRepresentations sign ν
  have backgroundRep (l : Fin m) (sign : Bool) (α : PacketLabel m) (h : α.1 = Fin.last m) :
      ∀ r : ((C.backgroundAtlas l).raw sign α).Representative, ∃ s,
        ((C.backgroundAtlas l).raw sign α).tag s = original.terminalLift sign ∧
        ((C.backgroundAtlas l).raw sign α).domain s = ((C.backgroundAtlas l).raw sign α).domain r ∧
        ((C.backgroundAtlas l).raw sign α).value s = ((C.backgroundAtlas l).raw sign α).value r := by
    obtain ⟨depth, ν⟩ := α
    dsimp only at h
    subst depth
    exact backgroundRepresentations l sign ν
  let raw (sign : Bool) (α : PacketLabel m) :
      LiftedEvaluation (C.raw sign α) (base.domain sign α) next.input :=
    if h : α.1 = Fin.last m then
      evaluationWithTag (base.raw sign α) (original.terminalLift sign) (rawRep sign α h)
    else base.raw sign α
  let backgroundRaw (l : Fin m) (sign : Bool) (α : PacketLabel m) :
      LiftedEvaluation ((C.backgroundAtlas l).raw sign α) (base.backgroundRawDomain l sign α) next.input :=
    if h : α.1 = Fin.last m then
      evaluationWithTag (base.backgroundRaw l sign α) (original.terminalLift sign) (backgroundRep l sign α h)
    else base.backgroundRaw l sign α
  have notTerminal (j : Fin m) : j.castSucc ≠ Fin.last m := by
    intro h
    have hval := congrArg Fin.val h
    simp only [Fin.val_castSucc, Fin.val_last] at hval
    omega
  let ev : PacketEvaluation C next := {
    base with
    raw := raw
    raw_lift := by
      intro sign j α
      simpa only [raw, dif_neg (notTerminal j)] using base.raw_lift sign j α
    backgroundRaw := backgroundRaw
    backgroundRaw_lift := by
      intro l sign j α
      simpa only [backgroundRaw, dif_neg (notTerminal j)] using base.backgroundRaw_lift l sign j α
    terminalLift := original.terminalLift
    raw_terminal_lift := by intro sign ν; simp only [raw, PacketLabel.leaf, dif_pos rfl]; rfl
    backgroundRaw_terminal_lift := by
      intro l sign ν; simp only [backgroundRaw, PacketLabel.leaf, dif_pos rfl]; rfl
    background_zero_value := by
      intro l sign j word z hz
      simpa only [backgroundRaw, dif_neg (notTerminal j)] using base.background_zero_value l sign j word z hz
  }
  refine ⟨⟨ev, rfl, rfl, rfl, rfl, ?_, ?_, (fun _ _ _ => rfl),
    (fun _ _ _ => rfl), rfl, (fun _ => HEq.rfl)⟩⟩
  · intro sign α
    change (raw sign α).jet = _
    dsimp only [raw]
    split_ifs <;> rfl
  · intro l sign α
    change (backgroundRaw l sign α).jet = _
    dsimp only [backgroundRaw]
    split_ifs <;> rfl

variable {D : RealFlagCoordinates F n b} {K : ScalarKernel a}

section Layer
variable {S : LayerSpec} {R₀ : LayerRectification S} {N : LayerFormalNormalization R₀}
  {B : LayerLibrarySize N} {Φ : LayerComplexPassage B}

/-- The original layer formulas supply terminal retention in a full
evaluation; no representative-transport hypothesis is needed.
Source: 04-calculus.tex:93–100,223–241; 07-regular.tex:449–509. -/
theorem layerPacketEvaluation_retaining_terminalLifts
    (X : LayerChargeDescription Φ) (C : LayerCertificate K S) (hC : B.Compatible C)
    (A : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a))
    {R S' : PacketRequest m n k b} {old : PacketTest F n b R} {next : PacketTest F n b S'}
    (original : PacketEvaluation (layerCore X C hC A word) old)
    (base : PacketEvaluation (layerCore X C hC A word) next) :
    Nonempty (RetainedTerminalEvaluation original base) := by
  apply packetEvaluation_retaining_terminalLifts original base
  · intro sign ν r
    exact (layerRawJet_representations X C hC A word (layerChartExtension A)
      (layerChartData A) (layerPrefixSmooth_chartData X C word A) sign
      (PacketLabel.leaf m ν)).2 (original.terminalLift sign) r
  · intro l sign ν r
    exact ⟨original.terminalLift sign, rfl, rfl, rfl⟩
end Layer

section Stable
variable {S : StableSpec} {N : StableFormalNormalization S}
  {B : StableLibrarySize N} {Φ : StableComplexPassage B}

/-- The original stable formulas supply terminal retention in a full
evaluation, with the band determinations and every independent jet fixed.
Source: 04-calculus.tex:93–100,223–241; 07-regular.tex:449–509. -/
theorem stablePacketEvaluation_retaining_terminalLifts
    (X : StableChargeDescription Φ) (C : StableCertificate K S) (hC : B.Compatible C)
    (A : PrimitiveFlagMap (.stable S C) D) (word : List (Fin a))
    {R S' : PacketRequest m n k b} {old : PacketTest F n b R} {next : PacketTest F n b S'}
    (original : PacketEvaluation (stableCore X C hC A word) old)
    (base : PacketEvaluation (stableCore X C hC A word) next) :
    Nonempty (RetainedTerminalEvaluation original base) := by
  apply packetEvaluation_retaining_terminalLifts original base
  · intro sign ν r
    exact (stableRawJet_representations X C hC A word (stableChartExtension A)
      (stableChartData A) (stablePrefixSmooth_chartData X C word A) sign
      (PacketLabel.leaf m ν)).2 (original.terminalLift sign) r
  · intro l sign ν r
    exact ⟨original.terminalLift sign, rfl, rfl, rfl⟩
end Stable

end Hilbert16.InversePackets.DatumEstimates
