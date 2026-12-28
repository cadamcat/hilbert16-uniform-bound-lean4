import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.AmbientSourceCoverage
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.PathSupply.ChartContextData
import Hilbert16.OneRateLayers.PathSupply.ChartEvaluation
import Hilbert16.OneRateLayers.PathSupply.ChartLogs
import Hilbert16.RawPackets.ChartFrameRawSource
/-! # Evaluation of a chart raw source on tested ordinary inputs -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.RawPackets

open Filter Set Hilbert16.Blueprint Hilbert16.OneRateLayers Hilbert16.OneRateLayers.PathSupply

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : RealFlagCoordinates F n b} {E : FlagChartExtension C}
  {core : PacketCore (FlagLift F) F n b} {R : PacketRequest m n k b}
  {t : PacketTest F n b R}

private def roomInputDomain (g : LiftedFunction (FlagLift F) (n + k)) (mark : FlagLift F) :
    Set ℂ :=
  {z | z ∈ t.ordinary.domain ∩ t.path.domain ∧ Nonempty (RepresentativeAt g mark (t.input z))}

private theorem roomInputDomain_open (g : LiftedFunction (FlagLift F) (n + k)) (mark : FlagLift F) :
    IsOpen (roomInputDomain (t := t) g mark) :=
  representativeAt_isOpen_setOf g mark (t.ordinary.domain_open.inter t.path.domain_open)
    (input_continuousOn t)

private def roomInputEvaluation (g : LiftedFunction (FlagLift F) (n + k)) (mark : FlagLift F) :
    LiftedEvaluation g (roomInputDomain (t := t) g mark) t.input :=
  g.evaluationOfPointCoverage _ (roomInputDomain_open _ _) t.input
    ((input_continuousOn t).mono (fun _ hz => hz.1)) mark (fun _ hz => hz.2)

/-- Eventual raw coverage extends the given flag evaluation over its
actual rooms. The ordinary values on those rooms lie in the chart extension.
Source: `03-separation.tex:91–112`, `04-calculus.tex:90–158`. -/
theorem chartFrame_rawEvaluation_on_rooms_of_retag
    (retag : ∀ sign α (r : (core.raw sign α).Representative) (mark : FlagLift F) x,
      x ∈ (core.raw sign α).domain r →
        ∃ s, (core.raw sign α).tag s = mark ∧ x ∈ (core.raw sign α).domain s)
    (regular : FlagChartRegular E) (frame : core.backgroundAtlas = flagFrameBackgroundAtlas E regular)
    (seed : PacketFlagEvaluation core t) (terminal : Bool → FlagLift F)
    (H : RateThreshold m) (coverage : ChartRawCovered core.toPacketAtlas t H)
    (ready : ∀ᶠ u in atTop, H.Ready t.path u)
    (inside : ∀ sign j, (t.geometry.room sign j).domain ⊆ chartFramePreimage t E.domain) :
    Nonempty (PacketRawEvaluation seed) := by
  let mark (sign : Bool) (α : PacketLabel m) : FlagLift F :=
    if h : α.1.val < m then seed.lift sign ⟨α.1.val, h⟩ else terminal sign
  have prefixMark (sign : Bool) (j : Fin m) (α : Space j.val) :
      mark sign ⟨j.castSucc, α⟩ = seed.lift sign j := by simp [mark]
  have leaf (sign : Bool) (α : Space m) :
      mark sign (PacketLabel.leaf m α) = terminal sign := by simp [mark, PacketLabel.leaf]
  have tested (sign : Bool) (j : Fin m) {z : ℂ} (hz : z ∈ (t.geometry.room sign j).domain) :
      z ∈ t.ordinary.domain ∩ t.path.domain :=
    ⟨(inside sign j hz).1, t.geometry.path_domain sign j hz⟩
  have rawCover (sign : Bool) (α : PacketLabel m) {z : ℂ}
      (w : t.InWindow H z.re) (wanted : t.MainDemandAt R sign α z)
      (hz : z ∈ t.ordinary.domain ∩ t.path.domain) :
      z ∈ roomInputDomain (t := t) (core.raw sign α) (mark sign α) := by
    obtain ⟨r, _, hit⟩ := coverage sign α z w wanted
    obtain ⟨r', tag, contains⟩ := retag sign α r (mark sign α) (t.input z) hit
    exact ⟨hz, ⟨⟨r', contains, tag⟩⟩⟩
  have bgCover (l : Fin m) (sign : Bool) (α : PacketLabel m)
      (roomSign : Bool) (j : Fin m) {z : ℂ} (hz : z ∈ (t.geometry.room roomSign j).domain) :
      z ∈ roomInputDomain (t := t) ((core.backgroundAtlas l).raw sign α) (mark sign α) := by
    refine ⟨tested roomSign j hz, ?_⟩
    rw [frame]
    refine ⟨⟨mark sign α, ?_, rfl⟩⟩
    change complexOrdinaryPart (chartInput t.path t.ordinary.value z) ∈ E.domain
    rw [complexOrdinaryPart_chartInput]
    exact (inside roomSign j hz).2
  refine ⟨{
    domain := fun sign α => roomInputDomain (core.raw sign α) (mark sign α)
    domain_open := fun _ _ => roomInputDomain_open _ _
    raw := fun _ _ => roomInputEvaluation _ _
    coverageThreshold := H
    coverage_ready := ready
    requested_band := fun sign j α wanted _ hz =>
      rawCover sign ⟨j.castSucc, α⟩ hz.2 (Or.inl ⟨j, α, rfl, wanted, hz.1⟩)
        (tested sign j (t.ownerRegion_subset_domain sign j .band hz.1))
    raw_lift := prefixMark
    backgroundRawDomain := fun l sign α => roomInputDomain ((core.backgroundAtlas l).raw sign α) (mark sign α)
    backgroundRawDomain_open := fun _ _ _ => roomInputDomain_open _ _
    backgroundRaw := fun _ _ _ => roomInputEvaluation _ _
    backgroundRaw_lift := fun _ => prefixMark
    terminalLift := terminal
    raw_terminal_lift := leaf
    backgroundRaw_terminal_lift := fun _ => leaf
    background_zero_prefix := fun l sign j _ hz => bgCover l sign ⟨j.castSucc, 0⟩ sign j hz
    background_zero_value := by
      intro l sign j word z hz
      exact LiftedEvaluation.sameSourceJet (core.background_raw_identity sign j l).symm
        (roomInputEvaluation _ _) (seed.background sign j l)
        ((prefixMark sign j 0).trans (seed.background_lift sign j l).symm)
        (bgCover l sign ⟨j.castSucc, 0⟩ sign j hz) hz word
    requested_domains := ?_ }⟩
  intro u wanted
  dsimp only
  cases node : u.backgroundNode with
  | none =>
      intro owns z hz
      have room := t.ownerRegion_subset_domain u.sign u.owner u.region hz.1
      exact rawCover u.sign u.label hz.2 (Or.inr ⟨u, wanted, node, rfl, rfl, owns, hz.1⟩)
        (tested u.sign u.owner room)
  | some l =>
      intro _ z hz
      exact bgCover l u.sign u.label u.sign u.owner
        (t.ownerRegion_subset_domain u.sign u.owner u.region hz.1)

/-- A concrete chart raw source supplies the local representatives for
an evaluation with prescribed flags on the tested chart rooms.
Source: `03-separation.tex:91–112`, `04-calculus.tex:90–158`. -/
theorem chartFrameRawSource_rawEvaluation_on_rooms (source : ChartFrameRawSource E core)
    (regular : FlagChartRegular E) (frame : core.backgroundAtlas = flagFrameBackgroundAtlas E regular)
    (seed : PacketFlagEvaluation core t) (terminal : Bool → FlagLift F)
    (H : RateThreshold m) (coverage : ChartRawCovered core.toPacketAtlas t H)
    (ready : ∀ᶠ u in atTop, H.Ready t.path u)
    (inside : ∀ sign j, (t.geometry.room sign j).domain ⊆ chartFramePreimage t E.domain) :
    Nonempty (PacketRawEvaluation seed) := by
  rcases source with ⟨d, K, model, input, word, array, J, hm, rfl, retag⟩
  exact chartFrame_rawEvaluation_on_rooms_of_retag retag regular frame seed terminal H coverage ready inside

#print axioms chartFrameRawSource_rawEvaluation_on_rooms

end Hilbert16.RawPackets
