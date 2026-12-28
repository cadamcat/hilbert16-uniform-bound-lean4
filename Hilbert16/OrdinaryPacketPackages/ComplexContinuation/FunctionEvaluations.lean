import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.ComplexContinuation.FunctionSourcePlans
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Atlas
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Core
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Input
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Projection
/-! # Full evaluations of an ordinary function on retained source representatives -/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages.ComplexContinuation

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The main raw domains are cut precisely by ordinary admission. The
background raws, band determinations and cutoffs keep their original domains
and independent jets. Source: 04-calculus.tex:95–158,210–241,623–652. -/
structure FunctionFiniteEvaluation (I : FunctionSource.Input n b)
    (P : RealPacketField Tag F n b) {R : PacketRequest m n k b}
    (T : PacketTest F n b R) (E : PacketEvaluation P.core T) where
  evaluation : PacketEvaluation (I.core P) T
  raw_domains : ∀ sign α, evaluation.domain sign α =
    E.domain sign α ∩ (T.ordinary.domain ∩ T.ordinary.value ⁻¹' I.domain)
  raw_lifts : ∀ sign α, (evaluation.raw sign α).lift = (E.raw sign α).lift
  raw_jets : ∀ sign α word z, (evaluation.raw sign α).jet word z =
    complexIndependentJet word (I.rawValue k α) (T.input z)
  lifts : evaluation.lift = E.lift
  terminalLifts : evaluation.terminalLift = E.terminalLift
  backgrounds : evaluation.background = E.background
  logarithms : evaluation.logarithm = E.logarithm
  backgroundRawDomains : evaluation.backgroundRawDomain = E.backgroundRawDomain
  backgroundRaws : HEq evaluation.backgroundRaw E.backgroundRaw
  cutoffDomains : evaluation.cutoffDomain = E.cutoffDomain
  cutoffs : HEq evaluation.cutoff E.cutoff
  sample : ∀ sign α z, z ∈ E.domain sign α → z ∈ T.ordinary.domain →
    T.ordinary.value z ∈ I.domain → z ∈ evaluation.domain sign α

/-- Evaluate the actual function on a test whose full ordinary room lies
inside its holomorphic domain. Preparations and finite source plans supply
this room inclusion before selecting any tests or samples.
Source: 03-separation.tex:91–112; 04-calculus.tex:95–158,210–241,623–652. -/
def functionEvaluationInRoom (I : FunctionSource.Input n b)
    (P : RealPacketField Tag F n b) {R : PacketRequest m n k b}
    (T : PacketTest F n b R) (E : PacketEvaluation P.core T)
    (room : R.ordinary.larger ⊆ I.domain) : FunctionFiniteEvaluation I P T E := by
  let admitted := T.ordinary.domain ∩ T.ordinary.value ⁻¹' I.domain
  have open_admitted : IsOpen admitted :=
    T.ordinary.holomorphic.continuousOn.isOpen_inter_preimage
      T.ordinary.domain_open I.isOpen
  have room_admitted sign band z
      (hz : z ∈ (T.geometry.room sign band).domain) : z ∈ admitted := by
    obtain ⟨hdom, hrange⟩ := T.room_ordinary_range hz
    exact ⟨hdom, room hrange⟩
  let raw := fun sign α => ({
    lift := (E.raw sign α).lift
    jet := fun word z => complexIndependentJet word (I.rawValue k α) (T.input z)
    locally_represented := by
      intro z hz
      obtain ⟨W, r, hW, hzW, htag, hrep⟩ := (E.raw sign α).locally_represented z hz.1
      refine ⟨W, r, hW, hzW, htag, ?_⟩
      intro w hw
      exact ⟨⟨(hrep w ⟨hw.1, hw.2.1⟩).1,
        by
          change (fun j => T.input w (Fin.castAdd k j)) ∈ I.domain
          simpa only [PacketTest.input, Fin.append_left] using
            (show T.ordinary.value w ∈ I.domain from hw.2.2.2)⟩, fun _ => rfl⟩
    } : LiftedEvaluation (I.raw P sign α) (E.domain sign α ∩ admitted) T.input)
  let evaluation : PacketEvaluation (I.core P) T := {
    domain := fun sign α => E.domain sign α ∩ admitted
    domain_open := fun sign α => (E.domain_open sign α).inter open_admitted
    raw := raw
    coverageThreshold := E.coverageThreshold
    coverage_ready := E.coverage_ready
    requested_band := fun sign band α hα z hz =>
      ⟨E.requested_band sign band α hα hz, room_admitted sign band z hz.1.1⟩
    lift := E.lift
    root_lifts := E.root_lifts
    raw_lift := E.raw_lift
    background := E.background
    logarithm := E.logarithm
    background_lift := E.background_lift
    logarithm_lift := E.logarithm_lift
    background_identity := E.background_identity
    logarithm_identity := E.logarithm_identity
    backgroundRawDomain := E.backgroundRawDomain
    backgroundRawDomain_open := E.backgroundRawDomain_open
    backgroundRaw := E.backgroundRaw
    backgroundRaw_lift := E.backgroundRaw_lift
    terminalLift := E.terminalLift
    raw_terminal_lift := E.raw_terminal_lift
    backgroundRaw_terminal_lift := E.backgroundRaw_terminal_lift
    background_zero_prefix := E.background_zero_prefix
    background_zero_value := E.background_zero_value
    requested_domains := by
      intro u hu
      have old := E.requested_domains u hu
      cases hb : u.backgroundNode with
      | none =>
        simp only [hb] at old ⊢
        intro owner z hz
        exact ⟨old owner hz, room_admitted u.sign u.owner z
          (T.admittedRegion_subset_domain E.coverageThreshold u.sign u.owner u.region hz)⟩
      | some l =>
        simp only [hb] at old ⊢
        exact old
    cutoffDomain := E.cutoffDomain
    cutoff := E.cutoff }
  exact {
    evaluation := evaluation
    raw_domains := fun _ _ => rfl
    raw_lifts := fun _ _ => rfl
    raw_jets := fun _ _ _ _ => rfl
    lifts := rfl
    terminalLifts := rfl
    backgrounds := rfl
    logarithms := rfl
    backgroundRawDomains := rfl
    backgroundRaws := HEq.rfl
    cutoffDomains := rfl
    cutoffs := HEq.rfl
    sample := fun _ _ _ hz hdom hvalue => ⟨hz, hdom, hvalue⟩ }

/-- Evaluate the actual function on its finite source plan. The plan's
closed room was chosen before the test and supplies admission on every
requested band, collar and fringe. No new function-domain or sample-range
premise is required. Source: 03-separation.tex:91–112;
04-calculus.tex:95–158,210–241,623–652. -/
def functionSourceEvaluation (I : FunctionSource.Input n b)
    (P : RealPacketField Tag F n b) (R : PacketRequest m n k b)
    (T : PacketTest F n b (functionSourcePlan I P R).working)
    (E : PacketEvaluation P.core T) : FunctionFiniteEvaluation I P T E :=
  functionEvaluationInRoom I P T E
    (fun _ hz => (functionSourcePlan I P R).holomorphic_room (subset_closure hz))

end Hilbert16.OrdinaryPacketPackages.ComplexContinuation
