import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PacketSourceCoverage
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.GraphListSeed
import Hilbert16.CleanRoom.Calculus.GraphSeedFormula
import Hilbert16.CleanRoom.Calculus.PulledBackRawsContract
/-! # Packet evaluations at the supplied graph marks -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {T : PacketTest F n b R}

/-- The selected old and new representatives identify the same germ on this atom's domain.
Source: `04-calculus.tex:95–109,223–241,927–939`. -/
def SeedAtomGerms {g : LiftedFunction Tag (n + k)} {D : Set ℂ}
    (evaluation : LiftedEvaluation g D T.input) (mark : Tag) : Prop :=
  ContinuousOn T.input D ∧
    ∀ z ∈ D, ∃ (r : RepresentativeAt g evaluation.lift (T.input z))
      (s : RepresentativeAt g mark (T.input z)),
      g.value r.representative =ᶠ[𝓝 (T.input z)] g.value s.representative

private theorem seedAtomGerms_at_lift {g : LiftedFunction Tag (n + k)} {D : Set ℂ}
    {E out : LiftedEvaluation g D T.input} {mark : Tag}
    (same : SeedAtomGerms E mark) (lift : out.lift = mark) {z : ℂ} (hz : z ∈ D) :
    ∃ (old : RepresentativeAt g E.lift (T.input z))
      (new : RepresentativeAt g out.lift (T.input z)),
      g.value old.representative =ᶠ[𝓝 (T.input z)] g.value new.representative := by
  rw [lift]
  exact same.2 z hz

/-- Keeping the local germs of the evaluated atoms gives the same packet domains and all
independent jets at the supplied band marks. The terminal and cutoff determinations of
this evaluation are retained. Source: `04-calculus.tex:95–109,141–158,223–241,927–939`. -/
theorem packet_agreement_at_seed_marks (E : PacketEvaluation C T) (marks : Bool → Fin m → Tag)
    (root : marks true C.firstBand = marks false C.firstBand)
    (main : ∀ sign label,
      SeedAtomGerms (E.raw sign label) (depthMark (marks sign) (E.terminalLift sign) label.1))
    (backRaw : ∀ l sign label,
      SeedAtomGerms (E.backgroundRaw l sign label) (depthMark (marks sign) (E.terminalLift sign) label.1))
    (back : ∀ sign j l, SeedAtomGerms (E.background sign j l) (marks sign j))
    (logs : ∀ sign j l, SeedAtomGerms (E.logarithm sign j l) (marks sign j)) :
    ∃ out : PacketEvaluation C T, out.lift = marks ∧ out.terminalLift = E.terminalLift ∧
      SeedEvaluationAgreement E out := by
  choose raw rawMark rawJets using fun sign label =>
    evaluation_at_seed_mark (E.raw sign label) (E.domain_open sign label)
      (main sign label).1 _ (main sign label).2
  choose bgRaw bgRawMark bgRawJets using fun l sign label =>
    evaluation_at_seed_mark (E.backgroundRaw l sign label) (E.backgroundRawDomain_open l sign label)
      (backRaw l sign label).1 _ (backRaw l sign label).2
  choose background bgMark bgJets using fun sign j l =>
    evaluation_at_seed_mark (E.background sign j l) (BandRoom.isOpen_domain _)
      (back sign j l).1 _ (back sign j l).2
  choose logarithm logMark logJets using fun sign j l =>
    evaluation_at_seed_mark (E.logarithm sign j l) (BandRoom.isOpen_domain _)
      (logs sign j l).1 _ (logs sign j l).2
  let flag : PacketFlagEvaluation C T :=
    { E.flag with
      lift := marks
      root_lifts := root
      background := background
      logarithm := logarithm
      background_lift := bgMark
      logarithm_lift := logMark
      background_identity := by
        intro sign j l z member
        rw [bgJets sign j l]
        exact E.background_identity sign j l z member
      logarithm_identity := by
        intro sign j l z member
        rw [logJets sign j l]
        exact E.logarithm_identity sign j l z member }
  let part : PacketRawEvaluation flag :=
    { E.rawPart with
      raw := raw
      raw_lift := fun sign j α => by
        simpa [depthMark, flag] using rawMark sign ⟨j.castSucc, α⟩
      backgroundRaw := bgRaw
      backgroundRaw_lift := fun l sign j α => by
        simpa [depthMark, flag] using bgRawMark l sign ⟨j.castSucc, α⟩
      raw_terminal_lift := fun sign ν => by
        simpa [depthMark, PacketLabel.leaf, PacketEvaluation.rawPart] using
          rawMark sign (PacketLabel.leaf m ν)
      backgroundRaw_terminal_lift := fun l sign ν => by
        simpa [depthMark, PacketLabel.leaf, PacketEvaluation.rawPart] using
          bgRawMark l sign (PacketLabel.leaf m ν)
      background_zero_value := by
        intro l sign j word z member
        change (bgRaw l sign ⟨j.castSucc, 0⟩).jet word z = (background sign j l).jet word z
        rw [bgRawJets l sign ⟨j.castSucc, 0⟩, bgJets sign j l]
        exact E.background_zero_value l sign j word z member }
  refine ⟨flag.extend part, rfl, rfl, { domain := ?_, jet := ?_, germs := ?_ }⟩
  · intro a
    cases a <;> rfl
  · intro a
    cases a with
    | raw sign label => exact rawJets sign label
    | backgroundRaw l sign label => exact bgRawJets l sign label
    | background sign j l => exact bgJets sign j l
    | logarithm sign j l => exact logJets sign j l
    | cutoff _ => rfl
  · intro a z hz
    cases a with
    | raw sign label => exact seedAtomGerms_at_lift (main sign label) (rawMark sign label) hz
    | backgroundRaw l sign label =>
        exact seedAtomGerms_at_lift (backRaw l sign label) (bgRawMark l sign label) hz
    | background sign j l => exact seedAtomGerms_at_lift (back sign j l) (bgMark sign j l) hz
    | logarithm sign j l => exact seedAtomGerms_at_lift (logs sign j l) (logMark sign j l) hz
    | cutoff c =>
        obtain ⟨U, r, _, memU, mark, read⟩ := (E.cutoff c).locally_represented z hz
        let rep : RepresentativeAt (C.cutoff c) (E.cutoff c).lift (T.input z) :=
          ⟨r, (read z ⟨memU, hz⟩).1, mark⟩
        exact ⟨rep, rep, Filter.EventuallyEq.rfl⟩

/-- Retag the packet on the same domains and with the same independent jet functions.
Source: `04-calculus.tex:95–109,141–158,223–241,927–939`. -/
theorem packet_evaluation_at_seed_marks (E : PacketEvaluation C T) (marks : Bool → Fin m → Tag)
    (root : marks true C.firstBand = marks false C.firstBand)
    (main : ∀ sign label,
      SeedAtomGerms (E.raw sign label) (depthMark (marks sign) (E.terminalLift sign) label.1))
    (backRaw : ∀ l sign label,
      SeedAtomGerms (E.backgroundRaw l sign label) (depthMark (marks sign) (E.terminalLift sign) label.1))
    (back : ∀ sign j l, SeedAtomGerms (E.background sign j l) (marks sign j))
    (logs : ∀ sign j l, SeedAtomGerms (E.logarithm sign j l) (marks sign j)) :
    ∃ out : PacketEvaluation C T, out.lift = marks ∧ out.terminalLift = E.terminalLift ∧
      ∀ a : PacketAtom C, a.domain out = a.domain E ∧
        (a.evaluation out).jet = (a.evaluation E).jet := by
  obtain ⟨out, lift, terminal, same⟩ := packet_agreement_at_seed_marks E marks root main backRaw back logs
  exact ⟨out, lift, terminal, fun a => ⟨same.domain a, same.jet a⟩⟩

/-- A working family with bounds at the requested marks gives a response to that seed.
The carried evaluations supply the same covering domains and agree with the new seed
on its cutoff overlaps. Source: `04-calculus.tex:46–77,95–109,223–241`. -/
def FlagPacketResponse.at_seed_evaluation {ι : Type}
    {A : ControlledPacketTests F b R ι}
    {old seed : ∀ i, PacketFlagEvaluation C (A.test i)} (O : FlagPacketResponse A old)
    (out : ∀ i, PacketEvaluation C (O.family.test i)) (bounds : DifferentiatedPacketBounds O.family out)
    (domains : ∀ i, (out i).domain = (O.evaluation i).domain ∧
      (out i).backgroundRawDomain = (O.evaluation i).backgroundRawDomain)
    (marks : ∀ i sign j, (out i).lift sign j = (seed i).lift sign j)
    (cutoffs : ∀ i c word z, z ∈ (out i).cutoffDomain c → z ∈ (seed i).cutoffDomain c →
      ((out i).cutoff c).jet word z = ((seed i).cutoff c).jet word z) :
    FlagPacketResponse A seed where
  evaluation := out
  bounds := bounds
  cutoff_overlap := cutoffs
  seed_coverage := by
    intro i z ready
    rw [(domains i).1, (domains i).2]
    exact O.seed_coverage i z ready
  lifts := marks
  __ := O

#print axioms SeedAtomGerms
#print axioms packet_agreement_at_seed_marks
#print axioms packet_evaluation_at_seed_marks
#print axioms FlagPacketResponse.at_seed_evaluation

end Hilbert16.CleanRoom
