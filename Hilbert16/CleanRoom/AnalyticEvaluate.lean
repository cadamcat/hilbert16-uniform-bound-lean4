import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnalyticAdmission
import Hilbert16.CleanRoom.AnalyticCut
import Hilbert16.CleanRoom.AnalyticSource
import Hilbert16.CleanRoom.FlagSeeds
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.InputLabels
import Hilbert16.CleanRoom.PaidSamples
import Hilbert16.CleanRoom.RawFormula
import Hilbert16.CleanRoom.RawStack
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SampleDomain
import Hilbert16.CleanRoom.Store
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.PacketCalculus.EvaluationWindow
/-! # The evaluation obtained from the selected analytic tuple -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.RawStack

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.LocalElimination Hilbert16.EliminationCharts
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}
  {Tag : Type} {M N K d s : ℕ} {G : FlagSignature M K} {c : Space N}
  {Y : Fin (d + 1) → RealPacketField Tag G N c}
  {B : PacketRegimeWitness (Y 0).core} (H : RawStack source Y B)
  {fs : Fin s → PacketFormula (d+1) N M K} {f : ComplexSpace s → ℂ}
  {U : Set (ComplexSpace s)}
  (ok : ∀ i, (H.packet (fs i)).isSome) (adm : Stage.wellFormed Y B (.analytic s f U fs))

open Hilbert16.CleanRoom.Refinement Hilbert16.ExponentialMonomial

variable (laws : ∀ i, ComplexDatumLaw (H.cutArgument ok adm i))
  {R : PacketRequest M N K c}
  {t : PacketTest G N c (H.inputPlan ok adm laws R).working}
  (E : PacketEvaluation (H.analyticContext ok adm) t)
  (args : ∀ i, PacketEvaluation (H.cutArgument ok adm i) t)

  (fit : H.fitsTerminal ok adm R)
  (same : ∀ i, (args i).lift = E.lift)
  (valid : H.admitsInputs ok adm laws args)

/-- On one test all the finitely many individual comparisons can be
enforced at once. This choice is separate from coverage for a family.
Source: 03-separation.tex:91–147 and 04-calculus.tex:46–77,95–158. -/
def analyticThreshold : RateThreshold M :=
  ⟨E.coverageThreshold.comparisons ++
    (Finset.univ : Finset (Fin s)).toList.flatMap fun i => (args i).coverageThreshold.comparisons⟩

private theorem analyticThreshold_args {z : ℂ}
    (time : t.InWindow (H.analyticThreshold ok adm laws E args) z.re) :
    ∀ i, t.CoverAt (args i).domain (args i).backgroundRawDomain z := by
  intro i
  apply (args i).coverAtOfWindow
  refine ⟨time.1, fun e he => time.2 e ?_⟩
  exact List.mem_append_right _ (List.mem_flatMap.mpr
    ⟨i, Finset.mem_toList.mpr (Finset.mem_univ _), he⟩)

/-- The only new evaluations are the raw analytic expressions
on their representative domains. Read all cutoffs from their
originating scalar or the base context. The background packets
retain their original domains and marks.
Source: `04-calculus.tex:95–109,128–158,223–241,623–652`. -/
def analyticEvaluation (fit : H.fitsTerminal ok adm R)
    (same : ∀ i, (args i).lift = E.lift) (valid : H.admitsInputs ok adm laws args) :
    PacketEvaluation (H.analyticSource ok adm laws)
      (t.weaken (H.inputPlan ok adm laws R).refines) where
  domain sign α := Seed.domain ((H.analyticSource ok adm laws).raw sign α) t.input
    (H.analyticMark ok adm laws E sign α)
  domain_open _ _ := Seed.domain_open _ _ _
  raw sign α := Seed.along ((H.analyticSource ok adm laws).raw sign α) t.input
    (H.analyticMark ok adm laws E sign α)
  coverageThreshold := H.analyticThreshold ok adm laws E args
  coverage_ready := by
    have allReady : ∀ᶠ u in atTop, ∀ i, (args i).coverageThreshold.Ready t.path u :=
      Filter.eventually_all.mpr fun i => (args i).coverage_ready
    filter_upwards [E.coverage_ready, allReady] with u base members e he
    rcases List.mem_append.mp he with left | right
    · exact base e left
    · obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp right
      exact members i e hi
  requested_band sign j a hit z inside := H.analytic_domain_paid ok adm laws E args
    fit same valid sign ⟨j.castSucc,a⟩ z (.inl ⟨hit,j,rfl,inside.1⟩)
      (H.analyticThreshold_args ok adm laws E args inside.2)
  lift := E.lift
  root_lifts := E.root_lifts
  raw_lift := H.analyticMark_band ok adm laws E
  background := (E.weaken (H.inputPlan ok adm laws R).refines).background
  logarithm := (E.weaken (H.inputPlan ok adm laws R).refines).logarithm
  background_lift := E.background_lift
  logarithm_lift := E.logarithm_lift
  background_identity := (E.weaken (H.inputPlan ok adm laws R).refines).background_identity
  logarithm_identity := (E.weaken (H.inputPlan ok adm laws R).refines).logarithm_identity
  backgroundRawDomain := E.backgroundRawDomain
  backgroundRawDomain_open := E.backgroundRawDomain_open
  backgroundRaw := E.backgroundRaw
  backgroundRaw_lift := E.backgroundRaw_lift
  terminalLift := E.terminalLift
  raw_terminal_lift := H.analyticMark_terminal ok adm laws E
  backgroundRaw_terminal_lift := E.backgroundRaw_terminal_lift
  background_zero_prefix := (E.weaken (H.inputPlan ok adm laws R).refines).background_zero_prefix
  background_zero_value := (E.weaken (H.inputPlan ok adm laws R).refines).background_zero_value
  requested_domains := by
    intro u hu owned
    cases eq : u.backgroundNode with
    | none =>
      simp only [eq]
      intro z hz
      exact H.analytic_domain_paid ok adm laws E args fit same valid u.sign u.label z
        (.inr ⟨u,hu,eq,rfl,rfl,owned,hz.1⟩)
        (H.analyticThreshold_args ok adm laws E args hz.2)
    | some i =>
      have old := (E.weaken (H.inputPlan ok adm laws R).refines).requested_domains u hu owned
      simp only [eq] at old ⊢
      exact fun _ hz => old ⟨hz.1,hz.2.1,fun e he => hz.2.2 e (List.mem_append_left _ he)⟩
  cutoffDomain := (H.analyticFlag ok adm laws E args).cutoffDomain
  cutoff := (H.analyticFlag ok adm laws E args).cutoff

/-- At each point of the family's window the input coverage gives
the output coverage directly, without comparing individual thresholds.
Source: 03-separation.tex:91–147 and 04-calculus.tex:46–77,95–158,623–652. -/
theorem analyticEvaluation_coverAt {z : ℂ}
    (base : t.CoverAt E.domain E.backgroundRawDomain z)
    (cover : ∀ i, t.CoverAt (args i).domain (args i).backgroundRawDomain z) :
    let V := H.analyticEvaluation ok adm laws E args fit same valid
    (t.weaken (H.inputPlan ok adm laws R).refines).CoverAt V.domain V.backgroundRawDomain z := by
  refine ⟨fun sign α use => ?_, (base.weaken (H.inputPlan ok adm laws R).refines).2⟩
  exact H.analytic_domain_paid ok adm laws E args fit same valid sign α z
    ((paid_iff_mainDemandAt _).mpr use) cover

theorem analyticEvaluation_lift :
    (H.analyticEvaluation ok adm laws E args fit same valid).lift = E.lift := rfl

theorem analyticEvaluation_terminal :
    (H.analyticEvaluation ok adm laws E args fit same valid).terminalLift = E.terminalLift := rfl

#print axioms analyticEvaluation
#print axioms analyticEvaluation_lift
#print axioms analyticEvaluation_terminal

end Hilbert16.CleanRoom.RawStack
