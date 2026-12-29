import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.ChartData.ControlledResponse.FrameBackgrounds
import Hilbert16.OneRateLayers.PathSupply.ChartEvaluation
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
/-! # Retained logarithm determinations under changes of path references -/

noncomputable section
namespace Hilbert16.InversePackets.DatumEstimates
open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open Hilbert16.OneRateLayers.PathSupply
variable {a m n k : ℕ} {K : ScalarKernel a} {F : FlagSignature m k} {b : Space n}
  {model : PrimitiveCertificate K} {C : RealFlagCoordinates F n b}
  {A : PrimitiveFlagMap model C} {word : List (Fin a)} {E : FlagChartExtension C}
  {V : Set (Space k)}

private def evaluationRetag {Tag : Type} {d : ℕ} {g : LiftedFunction Tag d}
    {D : Set ℂ} {input : ℂ → ComplexSpace d} (ev : LiftedEvaluation g D input)
    (target : Tag)
    (representations : ∀ r : g.Representative, g.tag r = ev.lift →
      ∃ s : g.Representative, g.tag s = target ∧
        (∀ z ∈ D, input z ∈ g.domain r → input z ∈ g.domain s) ∧
        g.value s = g.value r) : LiftedEvaluation g D input where
  lift := target
  jet := ev.jet
  locally_represented := by
    intro z hz
    obtain ⟨W, r, openW, member, tag, represented⟩ := ev.locally_represented z hz
    obtain ⟨s, newTag, domain, value⟩ := representations r tag
    refine ⟨W, s, openW, member, newTag, ?_⟩
    intro w hw
    refine ⟨domain w hw.2 (represented w hw).1, ?_⟩
    rw [value]
    exact (represented w hw).2

/-- An actual chart evaluation covers its own tagged logarithm
determination at every point of each band.
Source: 04-calculus.tex:90–122,141–173. -/
theorem chartFramePacket_logDomain_of_evaluation (Q : ChartFramePacket A word E V)
    {R : PacketRequest m n k b} {t : PacketTest F n b R}
    (ev : PacketEvaluation Q.core t) (sign : Bool) (j : Fin m) {z : ℂ}
    (hz : z ∈ (t.geometry.room sign j).domain) :
    t.input z ∈ flagLogDomain E (ev.lift sign j) := by
  have cover {g : LiftedFunction (FlagLift F) (n + k)}
      (hg : g = flagFrameLogarithm E Q.regular j)
      (eval : LiftedEvaluation g (t.geometry.room sign j).domain t.input) :
      t.input z ∈ flagLogDomain E eval.lift := by
    subst g
    obtain ⟨r, _⟩ := eval.sample_representative hz
    have tag : r.representative = eval.lift := r.same_lift
    have h : t.input z ∈ flagLogDomain E r.representative := r.contains
    exact tag ▸ h
  rw [← ev.logarithm_lift sign j j]
  exact cover (congrFun (congrFun (congrFun Q.logarithm_frame sign) j) j)
    (ev.logarithm sign j j)

/-- The full chart evaluation at a supplied flag uses the covered raw
domains and raw jets of the base evaluation. Copy the raw representatives
to the flag's tags on those domains. The flag supplies its own logarithms
and cutoffs.
Source: 03-separation.tex:106–112; 04-calculus.tex:93–122,141–173. -/
def chartFramePacket_evaluation_with_flag (Q : ChartFramePacket A word E V)
    (representations : ∀ sign α,
      let g := Q.core.raw sign α
      ∀ (tag : FlagLift F) (r : g.Representative), ∃ s : g.Representative,
        g.tag s = tag ∧ g.domain s = g.domain r ∧ g.value s = g.value r)
    {R : PacketRequest m n k b} {t : PacketTest F n b R}
    (base : PacketEvaluation Q.core t) (flag : PacketFlagEvaluation Q.core t)
    (terminal : Bool → FlagLift F) : PacketEvaluation Q.core t := by
  classical
  let tag (sign : Bool) (depth : Fin (m + 1)) : FlagLift F :=
    if h : depth.val < m then flag.lift sign ⟨depth.val, h⟩ else terminal sign
  have tagBand (sign : Bool) (j : Fin m) : tag sign j.castSucc = flag.lift sign j := by
    simp only [tag, Fin.val_castSucc, dite_eq_left j.isLt]
  have tagTerminal (sign : Bool) : tag sign (Fin.last m) = terminal sign := by
    simp [tag]
  let raw (sign : Bool) (α : PacketLabel m) :=
    evaluationRetag (base.raw sign α) (tag sign α.1) (by
      intro r _
      obtain ⟨s, htag, hdomain, hvalue⟩ := representations sign α (tag sign α.1) r
      exact ⟨s, htag, fun _ _ hz => hdomain.symm ▸ hz, hvalue⟩)
  let bgRaw (l : Fin m) (sign : Bool) (α : PacketLabel m) :=
    evaluationRetag (base.backgroundRaw l sign α) (tag sign α.1) (by
      intro r hr
      clear hr
      revert r
      rw [Q.backgroundAtlas_frame]
      intro r
      exact ⟨tag sign α.1, rfl, fun _ _ hz => hz, rfl⟩)
  exact {
    base with
    raw := raw
    lift := flag.lift
    root_lifts := flag.root_lifts
    raw_lift := fun sign j _ => tagBand sign j
    backgroundRaw := bgRaw
    backgroundRaw_lift := fun _ sign j _ => tagBand sign j
    terminalLift := terminal
    raw_terminal_lift := fun sign _ => tagTerminal sign
    backgroundRaw_terminal_lift := fun _ sign _ => tagTerminal sign
    background := flag.background
    logarithm := flag.logarithm
    background_lift := flag.background_lift
    logarithm_lift := flag.logarithm_lift
    background_identity := flag.background_identity
    logarithm_identity := flag.logarithm_identity
    background_zero_value := fun l sign j w z hz =>
      (base.background_zero_value l sign j w z hz).trans
        (ControlledResponse.bandBackground_jet_eq Q sign j l
          (base.background sign j l) (flag.background sign j l) hz w)
    cutoffDomain := flag.cutoffDomain
    cutoff := flag.cutoff
  }

end Hilbert16.InversePackets.DatumEstimates
