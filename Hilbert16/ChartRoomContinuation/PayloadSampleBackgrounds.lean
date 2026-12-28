import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.AmbientSourceCoverage
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.ChartRoomContinuation.SampleRawGerms
/-! # Background raw atoms at selected chart samples -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Filter Set Hilbert16.Blueprint Hilbert16.OneRateLayers
open scoped Topology
open private coveredInputs coveredInputs_open coveredEvaluation from Hilbert16.ChartRoomContinuation.SampleRawGerms

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : RealFlagCoordinates F n b} {E : FlagChartExtension C}
  {Core : PacketCore (FlagLift F) F n b} {R S : PacketRequest m n k b}
  {old : PacketTest F n b R} {next : PacketTest F n b S}

private def allBackgroundRaws (base : PacketEvaluation Core next) : PacketEvaluation Core next := by
  let g (l : Fin m) (sign : Bool) (α : PacketLabel m) := (Core.backgroundAtlas l).raw sign α
  let domain l sign α := coveredInputs (g l sign α) next (base.backgroundRaw l sign α).lift
  have keep (l : Fin m) (sign : Bool) (α : PacketLabel m) (side : Bool) (j : Fin m) {z : ℂ}
      (room : z ∈ (next.geometry.room side j).domain)
      (inside : z ∈ base.backgroundRawDomain l sign α) : z ∈ domain l sign α := by
    obtain ⟨r, _⟩ := (base.backgroundRaw l sign α).sample_representative inside
    exact ⟨⟨(next.room_ordinary_range room).1, next.geometry.path_domain side j room⟩, ⟨r⟩⟩
  let evaluate := fun l sign α =>
    coveredEvaluation (g l sign α) next (base.backgroundRaw l sign α).lift
  refine {
    base with
    backgroundRawDomain := domain
    backgroundRawDomain_open := fun _ _ _ => coveredInputs_open _ _ _
    backgroundRaw := evaluate
    backgroundRaw_lift := base.backgroundRaw_lift
    backgroundRaw_terminal_lift := base.backgroundRaw_terminal_lift
    background_zero_prefix := fun l sign j _ hz =>
      keep l sign ⟨j.castSucc, 0⟩ sign j hz (base.background_zero_prefix l sign j hz)
    background_zero_value := ?_
    requested_domains := ?_ }
  · intro l sign j word z hz
    have old := base.background_zero_prefix l sign j hz
    exact (LiftedEvaluation.sameSourceJet rfl (evaluate l sign ⟨j.castSucc, 0⟩)
      (base.backgroundRaw l sign ⟨j.castSucc, 0⟩) rfl
      (keep l sign ⟨j.castSucc, 0⟩ sign j hz old) old word).trans
      (base.background_zero_value l sign j word z hz)
  · intro u wanted
    cases node : u.backgroundNode with
    | none => simpa only [node] using base.requested_domains u wanted
    | some l =>
      have covered := base.requested_domains u wanted
      simp only [node] at covered ⊢
      intro owns z hz
      exact keep l u.sign u.label u.sign u.owner
        (next.admittedRegion_subset_domain _ _ _ _ hz) (covered owns hz)

private theorem backgroundFormula_copies (regular : FlagChartRegular E)
    (frame : Core.backgroundAtlas = flagFrameBackgroundAtlas E regular)
    (l : Fin m) (sign : Bool) (α : PacketLabel m) :
    let g := (Core.backgroundAtlas l).raw sign α
    ∀ tag (r : g.Representative), ∃ s : g.Representative,
      g.tag s = tag ∧ g.domain s = g.domain r ∧ g.value s = g.value r := by
  rw [frame]
  dsimp only
  intro t r
  exact ⟨t, rfl, rfl, rfl⟩

private theorem backgroundFormula_values (regular : FlagChartRegular E)
    (frame : Core.backgroundAtlas = flagFrameBackgroundAtlas E regular)
    (l : Fin m) (sign : Bool) (α : PacketLabel m)
    (r s : ((Core.backgroundAtlas l).raw sign α).Representative) :
    ((Core.backgroundAtlas l).raw sign α).value r =
      ((Core.backgroundAtlas l).raw sign α).value s := by
  revert r s
  rw [frame]
  intro r s
  rfl

/-- All sample background raws on a common chart keep their original germs
when re-evaluated at the same independent input. Main raws, cutoffs and band
lifts of the prepared test are inherited from its given evaluation.
Source: `04-calculus.tex:90–158,223–241,663–673`. -/
theorem chartSample_extendBackgroundRaws (regular : FlagChartRegular E)
    (frame : Core.backgroundAtlas = flagFrameBackgroundAtlas E regular)
    (Ev : PacketEvaluation Core old) (base : PacketEvaluation Core next)
    {z : ℂ} (tested : z ∈ next.ordinary.domain ∩ next.path.domain)
    (input : old.input z = next.input z) :
    ∃ V' : PacketEvaluation Core next,
      V'.lift = base.lift ∧
      (∀ a : PacketAtom Core, (∀ l sign α, a ≠ .backgroundRaw l sign α) →
        a.domain V' = a.domain base ∧ (a.evaluation V').lift = (a.evaluation base).lift) ∧
      ∀ l sign α, z ∈ Ev.backgroundRawDomain l sign α →
        z ∈ V'.backgroundRawDomain l sign α ∧
          ∀ (r : RepresentativeAt ((Core.backgroundAtlas l).raw sign α)
            (Ev.backgroundRaw l sign α).lift (old.input z))
            (s : RepresentativeAt ((Core.backgroundAtlas l).raw sign α)
              (V'.backgroundRaw l sign α).lift (next.input z)),
            ((Core.backgroundAtlas l).raw sign α).value r.representative =ᶠ[𝓝 (old.input z)]
              ((Core.backgroundAtlas l).raw sign α).value s.representative := by
  let V' := allBackgroundRaws base
  refine ⟨V', rfl, ?_, ?_⟩
  · intro a different
    cases a with
    | raw | cutoff | background | logarithm => exact ⟨rfl, rfl⟩
    | backgroundRaw l sign α => exact (different l sign α rfl).elim
  · intro l sign α hz
    obtain ⟨r, _⟩ := (Ev.backgroundRaw l sign α).sample_representative hz
    obtain ⟨s, tag, domain, _⟩ :=
      backgroundFormula_copies regular frame l sign α (base.backgroundRaw l sign α).lift r.representative
    have hs : next.input z ∈ ((Core.backgroundAtlas l).raw sign α).domain s :=
      input ▸ (domain.symm ▸ r.contains)
    exact ⟨⟨tested, ⟨⟨s, hs, tag⟩⟩⟩, fun r' s' =>
      Filter.EventuallyEq.of_eq (backgroundFormula_values regular frame l sign α
        r'.representative s'.representative)⟩

#print axioms chartSample_extendBackgroundRaws

end Hilbert16.FramePolynomial.ChartRoomAssembly
