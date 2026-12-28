import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FamilyThresholdEvents
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.CertifiedBackgroundTransport
import Hilbert16.Blueprint.FlagCalculus.FrameSeedWindow
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparationKeepsHeld
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FrameOverlay
import Hilbert16.Blueprint.GrowthDemand
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.NumericalChartFrameControl
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.PacketTestControls
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.ChartResponse
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
import Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreePacketData
import Hilbert16.OneRateLayers.Pending.ChartBoundsOfRaw
import Hilbert16.OneRateLayers.Pending.ChartDispersalRestrict.Plan
import Hilbert16.OneRateLayers.Pending.ChartDispersalRestrict.Transport
import Hilbert16.OneRateLayers.Pending.FlagRealDomainChart
import Hilbert16.RawPackets.ChartCohortProvenance
import Hilbert16.RawPackets.ChartCohortResponses
import Hilbert16.RawPackets.ChartDispersalPrimitiveIdentification
import Hilbert16.RawPackets.ChartFrameCohortPlanTrace
import Hilbert16.RawPackets.ChartFrameCohortSource
/-!
# Whole chart-plan traces under primitive identification

The original chart source precedes every smaller chart and free room.
Its actual restricted packet and whole plan are transported to the identified
primitive using the retained dispersal construction.
Source: 03-separation.tex:91–112; 04-calculus.tex:95–122;
10-terminal.tex:1031–1043.
-/

set_option autoImplicit false

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint Hilbert16.RawPackets

/- Literal copies retain the actual packet data while changing only the represented real function. -/
section
private def _root_.Hilbert16.Blueprint.PacketCore.traceFunction
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    (C : PacketCore Tag F n b) (L : Space (n + k) → ℂ)
    (hL : Set.EqOn L C.realFunction C.realDomain) : PacketCore Tag F n b :=
  { C with
    realFunction := L
    realFunction_analytic := AnalyticOnNhd.congr C.realDomain_open C.realFunction_analytic hL.symm
    realFunction_identity := fun x hx => (C.realFunction_identity x hx).trans (hL hx).symm }
end

section
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

private def _root_.Hilbert16.Blueprint.PlannedPacketRequest.traceFunction (C : PacketCore Tag F n b)
    (L : Space (n + k) → ℂ) (hL : Set.EqOn L C.realFunction C.realDomain)
    {R : PacketRequest m n k b} (P : PlannedPacketRequest C R) :
    PlannedPacketRequest (C.traceFunction L hL) R where
  toQuantitativePacketPlan := P.toQuantitativePacketPlan
  buffer_requests := P.buffer_requests
  safe_interval := P.safe_interval
  collar_window := P.collar_window
  truncation := P.truncation
  truncation_terms := P.truncation_terms
  child_use := P.child_use
  backgroundTruncation := P.backgroundTruncation
  backgroundTruncation_terms := P.backgroundTruncation_terms
  background_child_use := P.background_child_use

private def _root_.Hilbert16.Blueprint.PacketFlagEvaluation.traceFunction (C : PacketCore Tag F n b)
    (L : Space (n + k) → ℂ) (hL : Set.EqOn L C.realFunction C.realDomain)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E : PacketFlagEvaluation C T) : PacketFlagEvaluation (C.traceFunction L hL) T where
  lift := E.lift
  root_lifts := E.root_lifts
  background := E.background
  logarithm := E.logarithm
  background_lift := E.background_lift
  logarithm_lift := E.logarithm_lift
  background_identity := E.background_identity
  logarithm_identity := E.logarithm_identity
  cutoffDomain := E.cutoffDomain
  cutoff := E.cutoff

private def _root_.Hilbert16.Blueprint.PacketEvaluation.traceFunction (C : PacketCore Tag F n b)
    (L : Space (n + k) → ℂ) (hL : Set.EqOn L C.realFunction C.realDomain)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E : PacketEvaluation C T) : PacketEvaluation (C.traceFunction L hL) T where
  domain := E.domain
  domain_open := E.domain_open
  raw := E.raw
  coverageThreshold := E.coverageThreshold
  coverage_ready := E.coverage_ready
  requested_band := E.requested_band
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
  requested_domains := E.requested_domains
  cutoffDomain := E.cutoffDomain
  cutoff := E.cutoff

private def _root_.Hilbert16.Blueprint.PacketTargets.traceOriginal (C : PacketCore Tag F n b)
    (L : Space (n + k) → ℂ) (hL : Set.EqOn L C.realFunction C.realDomain)
    {R : PacketRequest m n k b} (T : PacketTargets (C.traceFunction L hL) R) :
    PacketTargets C R where
  firstBand := T.firstBand
  firstBand_zero := T.firstBand_zero
  point := T.point
  point_admissible := T.point_admissible
  lift := T.lift
  lift_real := T.lift_real
  central := T.central
  logarithm := T.logarithm
  background := T.background
  logarithm_real := T.logarithm_real
  background_real := T.background_real
  ordinary_range := T.ordinary_range
  flag := T.flag
  flag_saturated := T.flag_saturated
  flag_scale := T.flag_scale
  flag_background := T.flag_background

private def _root_.Hilbert16.Blueprint.PacketTargets.traceFromOriginal (C : PacketCore Tag F n b)
    (L : Space (n + k) → ℂ) (hL : Set.EqOn L C.realFunction C.realDomain)
    {R : PacketRequest m n k b} (T : PacketTargets C R) :
    PacketTargets (C.traceFunction L hL) R where
  firstBand := T.firstBand
  firstBand_zero := T.firstBand_zero
  point := T.point
  point_admissible := T.point_admissible
  lift := T.lift
  lift_real := T.lift_real
  central := T.central
  logarithm := T.logarithm
  background := T.background
  logarithm_real := T.logarithm_real
  background_real := T.background_real
  ordinary_range := T.ordinary_range
  flag := T.flag
  flag_saturated := T.flag_saturated
  flag_scale := T.flag_scale
  flag_background := T.flag_background

private def _root_.Hilbert16.Blueprint.PacketRegimeWitness.traceFunction (C : PacketCore Tag F n b)
    (L : Space (n + k) → ℂ) (hL : Set.EqOn L C.realFunction C.realDomain)
    (A : PacketRegimeWitness C) : PacketRegimeWitness (C.traceFunction L hL) where
  point := A.point
  admissible := A.admissible
  ordinary_converges := A.ordinary_converges
  flag := A.flag
  flag_saturated := A.flag_saturated
  flag_scale := A.flag_scale
  flag_background := A.flag_background

private def _root_.Hilbert16.Blueprint.PacketFlagEvaluation.traceOriginal (C : PacketCore Tag F n b)
    (L : Space (n + k) → ℂ) (hL : Set.EqOn L C.realFunction C.realDomain)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E : PacketFlagEvaluation (C.traceFunction L hL) T) : PacketFlagEvaluation C T where
  lift := E.lift
  root_lifts := E.root_lifts
  background := E.background
  logarithm := E.logarithm
  background_lift := E.background_lift
  logarithm_lift := E.logarithm_lift
  background_identity := E.background_identity
  logarithm_identity := E.logarithm_identity
  cutoffDomain := E.cutoffDomain
  cutoff := E.cutoff

private def _root_.Hilbert16.Blueprint.PacketEvaluation.traceOriginal (C : PacketCore Tag F n b)
    (L : Space (n + k) → ℂ) (hL : Set.EqOn L C.realFunction C.realDomain)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E : PacketEvaluation (C.traceFunction L hL) T) : PacketEvaluation C T where
  domain := E.domain
  domain_open := E.domain_open
  raw := E.raw
  coverageThreshold := E.coverageThreshold
  coverage_ready := E.coverage_ready
  requested_band := E.requested_band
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
  requested_domains := E.requested_domains
  cutoffDomain := E.cutoffDomain
  cutoff := E.cutoff
end

section
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

private def _root_.Hilbert16.Blueprint.PacketLabelGrowthAt.traceFunction (C : PacketCore Tag F n b)
    (L : Space (n + k) → ℂ) (hL : Set.EqOn L C.realFunction C.realDomain)
    {R Q : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
    {E : ∀ i, PacketEvaluation C (A.test i)} {H : RateThreshold m} {K : ℝ}
    (P : PacketLabelGrowthAt A E Q H K) :
    PacketLabelGrowthAt A (fun i => (E i).traceFunction C L hL) Q H K where
  raw_growth := P.raw_growth
  side_growth := P.side_growth
  background_raw_growth := P.background_raw_growth
  background_raw_side := P.background_raw_side

private def _root_.Hilbert16.Blueprint.PacketLabelGrowth.traceFunction (C : PacketCore Tag F n b)
    (L : Space (n + k) → ℂ) (hL : Set.EqOn L C.realFunction C.realDomain)
    {R Q : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
    {E : ∀ i, PacketEvaluation C (A.test i)} {K : ℝ} (P : PacketLabelGrowth A E Q K) :
    PacketLabelGrowth A (fun i => (E i).traceFunction C L hL) Q K :=
  P.imp (fun _ h => ⟨h.1, h.2.traceFunction C L hL⟩)
end

section
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

private def _root_.Hilbert16.Blueprint.PacketAtom.traceFunction (C : PacketCore Tag F n b)
    (L : Space (n + k) → ℂ) (hL : Set.EqOn L C.realFunction C.realDomain) :
    PacketAtom C → PacketAtom (C.traceFunction L hL)
  | .raw sign label => .raw sign label
  | .backgroundRaw node sign label => .backgroundRaw node sign label
  | .background sign band node => .background sign band node
  | .logarithm sign band node => .logarithm sign band node
  | .cutoff c => .cutoff c

private def _root_.Hilbert16.Blueprint.PacketAtom.traceOriginal (C : PacketCore Tag F n b)
    (L : Space (n + k) → ℂ) (hL : Set.EqOn L C.realFunction C.realDomain) :
    PacketAtom (C.traceFunction L hL) → PacketAtom C
  | .raw sign label => .raw sign label
  | .backgroundRaw node sign label => .backgroundRaw node sign label
  | .background sign band node => .background sign band node
  | .logarithm sign band node => .logarithm sign band node
  | .cutoff c => .cutoff c

private def _root_.Hilbert16.Blueprint.PacketFormula.traceFunction (C : PacketCore Tag F n b)
    (L : Space (n + k) → ℂ) (hL : Set.EqOn L C.realFunction C.realDomain) :
    PacketFormula C → PacketFormula (C.traceFunction L hL)
  | .constant c => .constant c
  | .coordinate j => .coordinate j
  | .atom a => .atom (a.traceFunction C L hL)
  | .add f g => .add (f.traceFunction C L hL) (g.traceFunction C L hL)
  | .mul f g => .mul (f.traceFunction C L hL) (g.traceFunction C L hL)
  | .inv f => .inv (f.traceFunction C L hL)
  | .exp f => .exp (f.traceFunction C L hL)
  | .differentiate slot f => .differentiate slot (f.traceFunction C L hL)

private def _root_.Hilbert16.Blueprint.PacketFormula.traceOriginal (C : PacketCore Tag F n b)
    (L : Space (n + k) → ℂ) (hL : Set.EqOn L C.realFunction C.realDomain) :
    PacketFormula (C.traceFunction L hL) → PacketFormula C
  | .constant c => .constant c
  | .coordinate j => .coordinate j
  | .atom a => .atom (a.traceOriginal C L hL)
  | .add f g => .add (f.traceOriginal C L hL) (g.traceOriginal C L hL)
  | .mul f g => .mul (f.traceOriginal C L hL) (g.traceOriginal C L hL)
  | .inv f => .inv (f.traceOriginal C L hL)
  | .exp f => .exp (f.traceOriginal C L hL)
  | .differentiate slot f => .differentiate slot (f.traceOriginal C L hL)

private def _root_.Hilbert16.Blueprint.SourceMechanism.traceFunction (C : PacketCore Tag F n b)
    (L : Space (n + k) → ℂ) (hL : Set.EqOn L C.realFunction C.realDomain) {j : Fin m} :
    SourceMechanism C j → SourceMechanism (C.traceFunction L hL) j
  | .cutoff c node earlier dependent child_later cosineNode later =>
      .cutoff c node earlier dependent child_later cosineNode later
  | .join node earlier => .join node earlier

private def _root_.Hilbert16.Blueprint.SourceMechanism.traceOriginal (C : PacketCore Tag F n b)
    (L : Space (n + k) → ℂ) (hL : Set.EqOn L C.realFunction C.realDomain) {j : Fin m} :
    SourceMechanism (C.traceFunction L hL) j → SourceMechanism C j
  | .cutoff c node earlier dependent child_later cosineNode later =>
      .cutoff c node earlier dependent child_later cosineNode later
  | .join node earlier => .join node earlier
end

section
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

private theorem _root_.Hilbert16.Blueprint.packetFormula_traceFunction_atoms_copy4 (C : PacketCore Tag F n b)
    (L : Space (n + k) → ℂ) (hL : Set.EqOn L C.realFunction C.realDomain)
    (f : PacketFormula C) :
    (f.traceFunction C L hL).atoms =
      f.atoms.map (PacketAtom.traceFunction C L hL) := by
  induction f with
  | constant _ =>
    simp only [PacketFormula.traceFunction, PacketFormula.atoms, List.map_nil]
  | coordinate _ =>
    simp only [PacketFormula.traceFunction, PacketFormula.atoms, List.map_nil]
  | atom _ =>
    simp only [PacketFormula.traceFunction, PacketFormula.atoms,
      List.map_cons, List.map_nil]
  | add _ _ ihf ihg =>
    simp only [PacketFormula.traceFunction, PacketFormula.atoms, ihf, ihg,
      List.map_append]
  | mul _ _ ihf ihg =>
    simp only [PacketFormula.traceFunction, PacketFormula.atoms, ihf, ihg,
      List.map_append]
  | inv _ ih =>
    simp only [PacketFormula.traceFunction, PacketFormula.atoms, ih]
  | exp _ ih =>
    simp only [PacketFormula.traceFunction, PacketFormula.atoms, ih]
  | differentiate _ _ ih =>
    simp only [PacketFormula.traceFunction, PacketFormula.atoms, ih]

private theorem _root_.Hilbert16.Blueprint.packetAtom_domain_traceFunction_copy4 (C : PacketCore Tag F n b)
    (L : Space (n + k) → ℂ) (hL : Set.EqOn L C.realFunction C.realDomain)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E : PacketEvaluation C T) (a : PacketAtom C) :
    (a.traceFunction C L hL).domain (E.traceFunction C L hL) =
      a.domain E := by
  cases a <;> rfl

private theorem _root_.Hilbert16.Blueprint.formulaEvaluation_trace_atom_domains (C : PacketCore Tag F n b)
    (L : Space (n + k) → ℂ) (hL : Set.EqOn L C.realFunction C.realDomain)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E : PacketEvaluation C T) (f : PacketFormula C) {D : Set ℂ}
    (V : FormulaEvaluation E f D) :
    ∀ a ∈ (f.traceFunction C L hL).atoms,
      D ⊆ a.domain (E.traceFunction C L hL) := by
  intro a ha
  rw [packetFormula_traceFunction_atoms_copy4] at ha
  obtain ⟨a0, ha0, rfl⟩ := List.mem_map.mp ha
  rw [packetAtom_domain_traceFunction_copy4 C L hL E a0]
  exact V.atom_domains a0 ha0
end

section
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

private theorem _root_.Hilbert16.Blueprint.PacketAtom.toOriginal_traceFunction
    (C : PacketCore Tag F n b) (L : Space (n + k) → ℂ)
    (hL : Set.EqOn L C.realFunction C.realDomain) (a : PacketAtom C) :
    (a.traceFunction C L hL).traceOriginal C L hL = a := by
  cases a <;> rfl

private theorem _root_.Hilbert16.Blueprint.mem_atoms_traceFunction_copy5
    (C : PacketCore Tag F n b) (L : Space (n + k) → ℂ)
    (hL : Set.EqOn L C.realFunction C.realDomain)
    (a : PacketAtom (C.traceFunction L hL)) (f : PacketFormula C)
    (ha : a ∈ (f.traceFunction C L hL).atoms) :
    a.traceOriginal C L hL ∈ f.atoms := by
  induction f with
  | constant _ =>
    simp only [PacketFormula.traceFunction, PacketFormula.atoms] at ha
    cases ha
  | coordinate _ =>
    simp only [PacketFormula.traceFunction, PacketFormula.atoms] at ha
    cases ha
  | atom a' =>
    simp only [PacketFormula.traceFunction, PacketFormula.atoms,
      List.mem_singleton] at ha ⊢
    rw [ha]
    exact PacketAtom.toOriginal_traceFunction C L hL a'
  | add f g ihf ihg =>
    simp only [PacketFormula.traceFunction, PacketFormula.atoms,
      List.mem_append] at ha ⊢
    rcases ha with ha | ha
    · exact Or.inl (ihf ha)
    · exact Or.inr (ihg ha)
  | mul f g ihf ihg =>
    simp only [PacketFormula.traceFunction, PacketFormula.atoms,
      List.mem_append] at ha ⊢
    rcases ha with ha | ha
    · exact Or.inl (ihf ha)
    · exact Or.inr (ihg ha)
  | inv f ih =>
    simp only [PacketFormula.traceFunction, PacketFormula.atoms] at ha ⊢
    exact ih ha
  | exp f ih =>
    simp only [PacketFormula.traceFunction, PacketFormula.atoms] at ha ⊢
    exact ih ha
  | differentiate _ f ih =>
    simp only [PacketFormula.traceFunction, PacketFormula.atoms] at ha ⊢
    exact ih ha

private theorem _root_.Hilbert16.Blueprint.eval_traceFunction_copy5
    (C : PacketCore Tag F n b) (L : Space (n + k) → ℂ)
    (hL : Set.EqOn L C.realFunction C.realDomain)
    (v0 : PacketAtom C → ComplexSpace (n + k) → ℂ)
    (f : PacketFormula C) (x : ComplexSpace (n + k)) :
    (f.traceFunction C L hL).eval
        (fun a => v0 (a.traceOriginal C L hL)) x =
      f.eval v0 x := by
  induction f generalizing x with
  | constant _ => rfl
  | coordinate _ => rfl
  | atom a =>
    dsimp only [PacketFormula.traceFunction, PacketFormula.eval]
    rw [PacketAtom.toOriginal_traceFunction]
  | add f g ihf ihg =>
    simp only [PacketFormula.traceFunction, PacketFormula.eval]
    rw [ihf x, ihg x]
  | mul f g ihf ihg =>
    simp only [PacketFormula.traceFunction, PacketFormula.eval]
    rw [ihf x, ihg x]
  | inv f ih =>
    simp only [PacketFormula.traceFunction, PacketFormula.eval]
    rw [ih x]
  | exp f ih =>
    simp only [PacketFormula.traceFunction, PacketFormula.eval]
    rw [ih x]
  | differentiate _ f ih =>
    simp only [PacketFormula.traceFunction, PacketFormula.eval]
    rw [funext ih]

private theorem _root_.Hilbert16.Blueprint.regularAt_traceFunction_copy5
    (C : PacketCore Tag F n b) (L : Space (n + k) → ℂ)
    (hL : Set.EqOn L C.realFunction C.realDomain)
    (v0 : PacketAtom C → ComplexSpace (n + k) → ℂ)
    (f : PacketFormula C) (x : ComplexSpace (n + k)) :
    (f.traceFunction C L hL).RegularAt
        (fun a => v0 (a.traceOriginal C L hL)) x ↔
      f.RegularAt v0 x := by
  induction f with
  | constant _ => rfl
  | coordinate _ => rfl
  | atom _ => rfl
  | add f g ihf ihg =>
    simp only [PacketFormula.traceFunction, PacketFormula.RegularAt]
    exact and_congr ihf ihg
  | mul f g ihf ihg =>
    simp only [PacketFormula.traceFunction, PacketFormula.RegularAt]
    exact and_congr ihf ihg
  | inv f ih =>
    simp only [PacketFormula.traceFunction, PacketFormula.RegularAt]
    exact and_congr ih (by rw [eval_traceFunction_copy5 C L hL v0 f x])
  | exp f ih =>
    simp only [PacketFormula.traceFunction, PacketFormula.RegularAt]
    exact ih
  | differentiate _ f ih =>
    simp only [PacketFormula.traceFunction, PacketFormula.RegularAt]
    exact ih

private theorem _root_.Hilbert16.Blueprint.formulaEvaluation_trace_local_formula (C : PacketCore Tag F n b)
    (L : Space (n + k) → ℂ) (hL : Set.EqOn L C.realFunction C.realDomain)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E : PacketEvaluation C T) (f : PacketFormula C) {D : Set ℂ}
    (V : FormulaEvaluation E f D) :
    ∀ z ∈ D,
      ∃ (W : Set (ComplexSpace (n + k)))
        (v : PacketAtom (C.traceFunction L hL) → ComplexSpace (n + k) → ℂ),
        IsOpen W ∧ T.input z ∈ W ∧
        (∀ a ∈ (f.traceFunction C L hL).atoms,
          ∃ r : a.function.Representative,
            a.function.tag r = (a.evaluation (E.traceFunction C L hL)).lift ∧
              W ⊆ a.function.domain r ∧ Set.EqOn (v a) (a.function.value r) W) ∧
        (∀ x ∈ W, (f.traceFunction C L hL).RegularAt v x) ∧
        ∀ word, V.jet word z = complexIndependentJet word
          ((f.traceFunction C L hL).eval v) (T.input z) := by
  intro z hz
  obtain ⟨W, v, hW, hzW, hreps, hreg, hjet⟩ := V.local_formula z hz
  refine ⟨W, fun a => v (a.traceOriginal C L hL), hW, hzW, ?_, ?_, ?_⟩
  · intro a ha
    have ha0 : a.traceOriginal C L hL ∈ f.atoms :=
      mem_atoms_traceFunction_copy5 C L hL a f ha
    cases a <;>
      exact Exists.elim (hreps _ ha0)
        (fun r ⟨htag, hdom, hval⟩ => ⟨r, htag, hdom, hval⟩)
  · intro x hx
    exact (regularAt_traceFunction_copy5 C L hL v f x).mpr (hreg x hx)
  · intro word
    rw [hjet word]
    rw [funext (eval_traceFunction_copy5 C L hL v f)]
end

section
private def _root_.Hilbert16.Blueprint.FormulaEvaluation.traceFunction {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} (C : PacketCore Tag F n b)
    (L : Space (n + k) → ℂ) (hL : Set.EqOn L C.realFunction C.realDomain)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    {E : PacketEvaluation C T} {f : PacketFormula C} {D : Set ℂ}
    (V : FormulaEvaluation E f D) :
    FormulaEvaluation (E.traceFunction C L hL) (f.traceFunction C L hL) D where
  atom_domains := formulaEvaluation_trace_atom_domains C L hL E f V
  jet := V.jet
  local_formula := formulaEvaluation_trace_local_formula C L hL E f V
end

section
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

private lemma _root_.Hilbert16.Blueprint.packetFormula_traceFunction_sum_copy7 (C : PacketCore Tag F n b)
    (L : Space (n + k) → ℂ) (hL : Set.EqOn L C.realFunction C.realDomain)
    (fs : List (PacketFormula C)) :
    (PacketFormula.sum fs).traceFunction C L hL =
      PacketFormula.sum (fs.map fun f => f.traceFunction C L hL) := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    calc
      (PacketFormula.sum (f :: fs)).traceFunction C L hL
          = (PacketFormula.add f (PacketFormula.sum fs)).traceFunction C L hL := rfl
      _ = PacketFormula.add (f.traceFunction C L hL)
            ((PacketFormula.sum fs).traceFunction C L hL) := rfl
      _ = PacketFormula.add (f.traceFunction C L hL)
            (PacketFormula.sum (fs.map fun g => g.traceFunction C L hL)) := by
          rw [ih]
      _ = PacketFormula.sum ((f :: fs).map fun g => g.traceFunction C L hL) := rfl

private lemma _root_.Hilbert16.Blueprint.packetFormula_traceFunction_sub_copy7 (C : PacketCore Tag F n b)
    (L : Space (n + k) → ℂ) (hL : Set.EqOn L C.realFunction C.realDomain)
    (f g : PacketFormula C) :
    (f.sub g).traceFunction C L hL =
      (f.traceFunction C L hL).sub (g.traceFunction C L hL) := rfl

private lemma _root_.Hilbert16.Blueprint.packetFormula_traceFunction_exp_copy7 (C : PacketCore Tag F n b)
    (L : Space (n + k) → ℂ) (hL : Set.EqOn L C.realFunction C.realDomain)
    (f : PacketFormula C) :
    (PacketFormula.exp f).traceFunction C L hL =
      PacketFormula.exp (f.traceFunction C L hL) := rfl

private theorem _root_.Hilbert16.Blueprint.packetFormula_trace_named (C : PacketCore Tag F n b)
    (L : Space (n + k) → ℂ) (hL : Set.EqOn L C.realFunction C.realDomain) :
    (∀ sign j ν,
      (PacketFormula.normalization (C := C) sign j ν).traceFunction C L hL =
        PacketFormula.normalization (C := C.traceFunction L hL) sign j ν) ∧
    (∀ sign j α terms,
      (PacketFormula.transition (C := C) sign j α terms).traceFunction C L hL =
        PacketFormula.transition (C := C.traceFunction L hL) sign j α terms) ∧
    (∀ l sign j terms,
      (PacketFormula.backgroundTransition (C := C) l sign j terms).traceFunction C L hL =
        PacketFormula.backgroundTransition (C := C.traceFunction L hL) l sign j terms) ∧
    (∀ l sign j α terms,
      (PacketFormula.backgroundLabelTransition (C := C) l sign j α terms).traceFunction C L hL =
        PacketFormula.backgroundLabelTransition (C := C.traceFunction L hL) l sign j α terms) := by
  refine ⟨fun sign j ν => ?_, fun sign j α terms => ?_, fun l sign j terms => ?_,
    fun l sign j α terms => ?_⟩
  · unfold PacketFormula.normalization
    rw [packetFormula_traceFunction_exp_copy7, packetFormula_traceFunction_sum_copy7, List.map_ofFn]
    rfl
  · unfold PacketFormula.transition
    rw [packetFormula_traceFunction_sub_copy7, packetFormula_traceFunction_sum_copy7, List.map_map]
    rfl
  · unfold PacketFormula.backgroundTransition
    rw [packetFormula_traceFunction_sub_copy7, packetFormula_traceFunction_sum_copy7, List.map_map]
    rfl
  · unfold PacketFormula.backgroundLabelTransition
    rw [packetFormula_traceFunction_sub_copy7, packetFormula_traceFunction_sum_copy7, List.map_map]
    rfl
end

section
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- A raw is requested by its main label or a main occurrence.
Source: 03-separation.tex:115–147 and 04-calculus.tex:101–127. -/
private theorem _root_.Hilbert16.Blueprint.requestedSourceObject_raw_iff_copy8 {C : PacketCore Tag F n b}
    (R : PacketRequest m n k b) (sign : Bool) (j : Fin m) (s : Bool)
    (lab : PacketLabel m) :
    RequestedSourceObject R sign j (PacketAtom.raw (C := C) s lab) ↔
      ∃ α : Space j.val, s = sign ∧ lab = ⟨j.castSucc, α⟩ ∧
        R.RequestedMainLabel sign ⟨j.castSucc, α⟩ := by
  constructor
  · intro h
    rcases h with ⟨α, heq, hmem⟩ | ⟨_, heq⟩ | ⟨_, _, heq, _⟩
    · simp only [PacketAtom.raw.injEq] at heq
      rcases heq with ⟨hs, hlab⟩
      exact ⟨α, hs, hlab, hmem⟩
    · simp only [reduceCtorEq] at heq
    · simp only [reduceCtorEq] at heq
  · rintro ⟨α, rfl, rfl, hmem⟩
    exact Or.inl ⟨α, rfl, hmem⟩

private theorem _root_.Hilbert16.Blueprint.requestedSourceObject_background_iff_copy8 {C : PacketCore Tag F n b}
    (R : PacketRequest m n k b) (sign : Bool) (j : Fin m) (s : Bool)
    (band node : Fin m) :
    RequestedSourceObject R sign j
        (PacketAtom.background (C := C) s band node) ↔
      s = sign ∧ band = j := by
  constructor
  · intro h
    rcases h with ⟨_, heq, _⟩ | ⟨_, heq⟩ | ⟨_, _, heq, _⟩
    · simp only [reduceCtorEq] at heq
    · simp only [PacketAtom.background.injEq] at heq
      rcases heq with ⟨hs, hband, _⟩
      exact ⟨hs, hband⟩
    · simp only [reduceCtorEq] at heq
  · rintro ⟨rfl, rfl⟩
    exact Or.inr (Or.inl ⟨node, rfl⟩)

private theorem _root_.Hilbert16.Blueprint.requestedSourceObject_backgroundRaw_iff_copy8 {C : PacketCore Tag F n b}
    (R : PacketRequest m n k b) (sign : Bool) (j node : Fin m) (s : Bool)
    (lab : PacketLabel m) :
    RequestedSourceObject R sign j
        (PacketAtom.backgroundRaw (C := C) node s lab) ↔
      ∃ α : Space j.val, s = sign ∧ lab = ⟨j.castSucc, α⟩ ∧
        RequestedBackgroundLabel R sign j α node := by
  constructor
  · intro h
    rcases h with ⟨_, heq, _⟩ | ⟨_, heq⟩ | ⟨l, α, heq, hreq⟩
    · simp only [reduceCtorEq] at heq
    · simp only [reduceCtorEq] at heq
    · simp only [PacketAtom.backgroundRaw.injEq] at heq
      rcases heq with ⟨hnode, hs, hlab⟩
      subst hnode
      exact ⟨α, hs, hlab, hreq⟩
  · rintro ⟨α, rfl, rfl, hreq⟩
    exact Or.inr (Or.inr ⟨node, α, rfl, hreq⟩)

private theorem _root_.Hilbert16.Blueprint.requestedSourceObject_logarithm_false_copy8 {C : PacketCore Tag F n b}
    (R : PacketRequest m n k b) (sign : Bool) (j : Fin m) (s : Bool)
    (band node : Fin m) :
    ¬ RequestedSourceObject R sign j
        (PacketAtom.logarithm (C := C) s band node) := by
  intro h
  rcases h with ⟨_, heq, _⟩ | ⟨_, heq⟩ | ⟨_, _, heq, _⟩ <;>
    simp only [reduceCtorEq] at heq

private theorem _root_.Hilbert16.Blueprint.requestedSourceObject_cutoff_false_copy8 {C : PacketCore Tag F n b}
    (R : PacketRequest m n k b) (sign : Bool) (j : Fin m) (c : C.Cutoff) :
    ¬ RequestedSourceObject R sign j (PacketAtom.cutoff (C := C) c) := by
  intro h
  rcases h with ⟨_, heq, _⟩ | ⟨_, heq⟩ | ⟨_, _, heq, _⟩ <;>
    simp only [reduceCtorEq] at heq

private theorem _root_.Hilbert16.Blueprint.requestedSourceObject_traceOriginal (C : PacketCore Tag F n b)
    (L : Space (n + k) → ℂ) (hL : Set.EqOn L C.realFunction C.realDomain)
    (R : PacketRequest m n k b) (sign : Bool) (j : Fin m)
    (a : PacketAtom (C.traceFunction L hL)) :
    RequestedSourceObject R sign j (a.traceOriginal C L hL) ↔
      RequestedSourceObject R sign j a := by
  cases a with
  | raw s lab =>
    exact (requestedSourceObject_raw_iff_copy8 (C := C) R sign j s lab).trans
      (requestedSourceObject_raw_iff_copy8 (C := C.traceFunction L hL) R sign j s lab).symm
  | backgroundRaw node s lab =>
    exact (requestedSourceObject_backgroundRaw_iff_copy8 (C := C) R sign j node s lab).trans
      (requestedSourceObject_backgroundRaw_iff_copy8 (C := C.traceFunction L hL)
        R sign j node s lab).symm
  | background s band node =>
    exact (requestedSourceObject_background_iff_copy8 (C := C) R sign j s band node).trans
      (requestedSourceObject_background_iff_copy8 (C := C.traceFunction L hL)
        R sign j s band node).symm
  | logarithm s band node =>
    exact iff_of_false
      (requestedSourceObject_logarithm_false_copy8 (C := C) R sign j s band node)
      (requestedSourceObject_logarithm_false_copy8 (C := C.traceFunction L hL)
        R sign j s band node)
  | cutoff c =>
    exact iff_of_false
      (requestedSourceObject_cutoff_false_copy8 (C := C) R sign j c)
      (requestedSourceObject_cutoff_false_copy8 (C := C.traceFunction L hL) R sign j c)
end

section
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

private theorem _root_.Hilbert16.Blueprint.sourceMechanism_trace_region_baseline (C : PacketCore Tag F n b)
    (L : Space (n + k) → ℂ) (hL : Set.EqOn L C.realFunction C.realDomain)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E : PacketEvaluation C T) (sign : Bool) {j : Fin m} (s : SourceMechanism C j) :
    (s.traceFunction C L hL).region (E.traceFunction C L hL) sign = s.region E sign ∧
      (s.traceFunction C L hL).baseline sign T = s.baseline sign T := by
  cases s with
  | cutoff _ _ _ _ _ cosine _ =>
    cases cosine with
    | none => exact ⟨rfl, rfl⟩
    | some _ => exact ⟨rfl, rfl⟩
  | join _ _ => exact ⟨rfl, rfl⟩
end

section
private def _root_.Hilbert16.Blueprint.PacketSource.traceFunction {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} (C : PacketCore Tag F n b)
    (L : Space (n + k) → ℂ) (hL : Set.EqOn L C.realFunction C.realDomain)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    {E : PacketEvaluation C T} {sign : Bool} {j : Fin m} {H : RateThreshold m}
    (S : PacketSource E sign j H) : PacketSource (E.traceFunction C L hL) sign j H where
  mechanism := S.mechanism.traceFunction C L hL
  value := S.value
  support := Eq.mp (congrArg (fun U => Function.support S.value ⊆ U)
    (sourceMechanism_trace_region_baseline C L hL E sign S.mechanism).1.symm) S.support
  cost := S.cost
  costLower := S.costLower
  costLower_positive := S.costLower_positive
  cost_comparison := fun z hz hready hv => Eq.mp
    (congrArg (fun baseline : ℂ → ℝ => S.costLower * baseline z ≤ S.cost z)
      (sourceMechanism_trace_region_baseline C L hL E sign S.mechanism).2.symm)
    (S.cost_comparison z hz hready hv)
  cost_positive := S.cost_positive
  prefactor := S.prefactor
  prefactor_positive := S.prefactor_positive
  precision := S.precision
  precision_positive := S.precision_positive
  estimate := S.estimate
end

section
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- A real trace keeps the same supported sum at every admitted occurrence.
Source: 03-separation.tex:174–205 and 04-calculus.tex:101–127,356–402. -/
private theorem _root_.Hilbert16.Blueprint.sourceDecomposition_trace_certificates (C : PacketCore Tag F n b)
    (L : Space (n + k) → ℂ) (hL : Set.EqOn L C.realFunction C.realDomain)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    {E : PacketEvaluation C T} {sign : Bool} {j : Fin m}
    (a : PacketAtom (C.traceFunction L hL))
    {word : List (ComplexDerivativeSlot (n + k))} {direction : DefectDirection (n + k)}
    {H : RateThreshold m}
    (S : SourceDecomposition E sign j (a.traceOriginal C L hL) word direction H) :
    T.sourceRegion H sign j a ⊆ a.domain (E.traceFunction C L hL) ∧
      ∀ z ∈ T.sourceRegion H sign j a,
        liftedDefect (a.evaluation (E.traceFunction C L hL)) word direction z =
          ∑ q, (S.source q).value z := by
  cases a <;> exact ⟨S.atom_domain, S.exact_sum⟩
end

section
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

private def _root_.Hilbert16.Blueprint.FormulaEvaluation.traceWithFormula
    {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {T : PacketTest F n b R}
    {E : PacketEvaluation C T} {f f' : PacketFormula C} {D : Set ℂ}
    (V : FormulaEvaluation E f D) (h : f = f') : FormulaEvaluation E f' D where
  atom_domains := h ▸ V.atom_domains
  jet := V.jet
  local_formula := h ▸ V.local_formula

private def _root_.Hilbert16.Blueprint.SourceDecomposition.traceFromOriginalAtom (C : PacketCore Tag F n b)
    (L : Space (n + k) → ℂ) (hL : Set.EqOn L C.realFunction C.realDomain)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    {E : PacketEvaluation C T} {sign : Bool} {j : Fin m}
    {a : PacketAtom (C.traceFunction L hL)}
    {word : List (ComplexDerivativeSlot (n + k))} {direction : DefectDirection (n + k)}
    {H : RateThreshold m}
    (S : SourceDecomposition E sign j (a.traceOriginal C L hL) word direction H) :
    SourceDecomposition (E.traceFunction C L hL) sign j a word direction H where
  count := S.count
  source := fun q => (S.source q).traceFunction C L hL
  atom_domain := (sourceDecomposition_trace_certificates C L hL a S).1
  exact_sum := (sourceDecomposition_trace_certificates C L hL a S).2
  root_count := S.root_count

private def _root_.Hilbert16.Blueprint.UniformTransition.traceFunction (C : PacketCore Tag F n b)
    (L : Space (n + k) → ℂ) (hL : Set.EqOn L C.realFunction C.realDomain)
    {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
    {E : ∀ i, PacketEvaluation C (A.test i)} {t : TransitionRequest m}
    {H : RateThreshold m} {K : ℝ} (U : UniformTransition A E t H K) :
    UniformTransition A (fun i => (E i).traceFunction C L hL) t H K where
  truncation := U.truncation
  truncation_terms := U.truncation_terms
  evaluation := fun i => ((U.evaluation i).traceFunction C L hL).traceWithFormula
    ((packetFormula_trace_named C L hL).2.1 t.sign t.band t.prefixValues
      U.truncation.terms.toList)
  estimate := U.estimate

private def _root_.Hilbert16.Blueprint.UniformBackgroundTransition.traceFunction (C : PacketCore Tag F n b)
    (L : Space (n + k) → ℂ) (hL : Set.EqOn L C.realFunction C.realDomain)
    {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
    {E : ∀ i, PacketEvaluation C (A.test i)} {l : Fin m} {sign : Bool} {j : Fin m}
    {M : ℝ} {H : RateThreshold m} {K : ℝ} (U : UniformBackgroundTransition A E l sign j M H K) :
    UniformBackgroundTransition A (fun i => (E i).traceFunction C L hL) l sign j M H K where
  truncation := U.truncation
  cutoff_positive := U.cutoff_positive
  truncation_terms := U.truncation_terms
  evaluation := fun i => ((U.evaluation i).traceFunction C L hL).traceWithFormula
    ((packetFormula_trace_named C L hL).2.2.1 l sign j U.truncation.terms.toList)
  estimate := U.estimate
  zero_child := U.zero_child

private def _root_.Hilbert16.Blueprint.UniformBackgroundLabelTransition.traceFunction (C : PacketCore Tag F n b)
    (L : Space (n + k) → ℂ) (hL : Set.EqOn L C.realFunction C.realDomain)
    {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
    {E : ∀ i, PacketEvaluation C (A.test i)} {l : Fin m} {sign : Bool} {j : Fin m}
    {α : Space j.val} {M : ℝ} {H : RateThreshold m} {K : ℝ}
    (U : UniformBackgroundLabelTransition A E l sign j α M H K) :
    UniformBackgroundLabelTransition A (fun i => (E i).traceFunction C L hL) l sign j α M H K where
  truncation := U.truncation
  truncation_terms := U.truncation_terms
  evaluation := fun i => ((U.evaluation i).traceFunction C L hL).traceWithFormula
    ((packetFormula_trace_named C L hL).2.2.2 l sign j α U.truncation.terms.toList)
  estimate := U.estimate

private def _root_.Hilbert16.Blueprint.SafeColumn.traceFunction (C : PacketCore Tag F n b)
    (L : Space (n + k) → ℂ) (hL : Set.EqOn L C.realFunction C.realDomain)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    {E : PacketEvaluation C T} {H : RateThreshold m} {K u : ℝ} (S : SafeColumn E H K u) :
    SafeColumn (E.traceFunction C L hL) H K u where
  growth := S.growth
  entering := S.entering
  background_growth := S.background_growth
  background_entering := S.background_entering

private def _root_.Hilbert16.Blueprint.UniformPacketBounds.traceFunction (C : PacketCore Tag F n b)
    (L : Space (n + k) → ℂ) (hL : Set.EqOn L C.realFunction C.realDomain)
    {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
    {E : ∀ i, PacketEvaluation C (A.test i)} (B : UniformPacketBounds A E) :
    UniformPacketBounds A (fun i => (E i).traceFunction C L hL) where
  constant := B.constant
  constant_positive := B.constant_positive
  threshold := B.threshold
  threshold_expressions := B.threshold_expressions
  comparisons_diverge := B.comparisons_diverge
  coverage := B.coverage
  raw_growth := B.raw_growth
  side_growth := B.side_growth
  background_raw_growth := B.background_raw_growth
  background_raw_side := B.background_raw_side
  background_jets := B.background_jets
  safe_columns := fun i a ha hready => (B.safe_columns i a ha hready).imp
    (fun _ hu => ⟨hu.1, hu.2.traceFunction C L hL⟩)
  transition := fun t ht => (B.transition t ht).traceFunction C L hL
  joinPrecision := B.joinPrecision
  joinPrecision_positive := B.joinPrecision_positive
  fringePrecision := B.fringePrecision
  fringePrecision_positive := B.fringePrecision_positive
  background_join := B.background_join
  background_fringe := B.background_fringe
  sourceCount := B.sourceCount
  sourcePrecision := B.sourcePrecision
  sourcePrecision_positive := B.sourcePrecision_positive
  sources := fun i sign j a ha word hw direction =>
    (B.sources i sign j (a.traceOriginal C L hL)
      ((requestedSourceObject_traceOriginal C L hL R sign j a).mpr ha)
      word hw direction).traceFromOriginalAtom C L hL
  source_count := fun i sign j a ha word hw direction => B.source_count i sign j
    (a.traceOriginal C L hL)
    ((requestedSourceObject_traceOriginal C L hL R sign j a).mpr ha) word hw direction
  source_precision := fun i sign j a ha word hw direction q => B.source_precision i sign j
    (a.traceOriginal C L hL)
    ((requestedSourceObject_traceOriginal C L hL R sign j a).mpr ha) word hw direction q
  source_prefactor := fun i sign j a ha word hw direction q => B.source_prefactor i sign j
    (a.traceOriginal C L hL)
    ((requestedSourceObject_traceOriginal C L hL R sign j a).mpr ha) word hw direction q
  source_cost_lower := fun i sign j a ha word hw direction q => B.source_cost_lower i sign j
    (a.traceOriginal C L hL)
    ((requestedSourceObject_traceOriginal C L hL R sign j a).mpr ha) word hw direction q
end

section
private theorem _root_.Hilbert16.Blueprint.sourceMechanism_trace_indices {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} (C : PacketCore Tag F n b)
    (L : Space (n + k) → ℂ) (hL : Set.EqOn L C.realFunction C.realDomain)
    {j : Fin m} (s : SourceMechanism C j) :
    (s.traceFunction C L hL).traceOriginal C L hL = s ∧
      (s.traceFunction C L hL).joinIndex = s.joinIndex := by
  cases s <;> exact ⟨rfl, rfl⟩
end

section
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

private def _root_.Hilbert16.Blueprint.PacketSourceIndex.traceOriginal (C : PacketCore Tag F n b)
    (L : Space (n + k) → ℂ) (hL : Set.EqOn L C.realFunction C.realDomain)
    {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
    {E : ∀ i, PacketEvaluation C (A.test i)} {B : UniformPacketBounds A E}
    (s : PacketSourceIndex (B.traceFunction C L hL)) : PacketSourceIndex B where
  member := s.member
  sign := s.sign
  band := s.band
  atom := s.atom.traceOriginal C L hL
  requested := (requestedSourceObject_traceOriginal C L hL R s.sign s.band s.atom).mpr s.requested
  word := s.word
  word_requested := s.word_requested
  direction := s.direction
  index := s.index

/-- The trace changes no occurrence, comparison or value at an active point.
Source: 03-separation.tex:115–147,174–205 and 04-calculus.tex:101–127,407–452. -/
private theorem _root_.Hilbert16.Blueprint.PacketSourceIndex.traceOriginal_active
    {C : PacketCore Tag F n b} {L : Space (n + k) → ℂ}
    {hL : Set.EqOn L C.realFunction C.realDomain}
    {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
    {E : ∀ i, PacketEvaluation C (A.test i)} {B : UniformPacketBounds A E}
    (s : PacketSourceIndex (B.traceFunction C L hL)) {z : ℂ} (hz : z ∈ s.active) :
    z ∈ (s.traceOriginal C L hL).active := by
  rcases s with ⟨i, sign, j, a, requested, word, hw, direction, q⟩
  cases a <;> exact hz

private def _root_.Hilbert16.Blueprint.FixedSourceLossData.traceFunction (C : PacketCore Tag F n b)
    (L : Space (n + k) → ℂ) (hL : Set.EqOn L C.realFunction C.realDomain)
    {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
    {E : ∀ i, PacketEvaluation C (A.test i)} {U : UniformPacketBounds A E}
    (D : FixedSourceLossData A E U) :
    FixedSourceLossData A (fun i => (E i).traceFunction C L hL)
      (U.traceFunction C L hL) where
  normalization := fun i sign r hr => ((D.normalization i sign r hr).traceFunction C L hL).traceWithFormula
    ((packetFormula_trace_named C L hL).1 sign r.band r.exponent)
  joinWeight := D.joinWeight
  joinWeight_nonnegative := D.joinWeight_nonnegative
  joinReserve := D.joinReserve
  joinReserve_positive := D.joinReserve_positive
  joinReserve_lt_one := D.joinReserve_lt_one
  join_precision_room := fun s j hs => D.join_precision_room (s.traceOriginal C L hL) j
    ((sourceMechanism_trace_indices C L hL (s.traceOriginal C L hL).term.mechanism).2.symm.trans hs)
end

section
private theorem _root_.Hilbert16.Blueprint.packetSourceIndex_trace_mechanism_copy15
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {L : Space (n + k) → ℂ}
    {hL : Set.EqOn L C.realFunction C.realDomain}
    {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
    {E : ∀ i, PacketEvaluation C (A.test i)} {U : UniformPacketBounds A E}
    (s : PacketSourceIndex (U.traceFunction C L hL)) :
    s.term.mechanism =
      ((s.traceOriginal C L hL).term.mechanism).traceFunction C L hL :=
  rfl

private theorem _root_.Hilbert16.Blueprint.packetSourceIndex_trace_joinIndex_copy15
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {L : Space (n + k) → ℂ}
    {hL : Set.EqOn L C.realFunction C.realDomain}
    {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
    {E : ∀ i, PacketEvaluation C (A.test i)} {U : UniformPacketBounds A E}
    (s : PacketSourceIndex (U.traceFunction C L hL)) :
    s.term.mechanism.joinIndex =
      (s.traceOriginal C L hL).term.mechanism.joinIndex :=
  (sourceMechanism_trace_indices C L hL
    (s.traceOriginal C L hL).term.mechanism).2

private theorem _root_.Hilbert16.Blueprint.packetSourceIndex_trace_cutoff_copy15
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {L : Space (n + k) → ℂ}
    {hL : Set.EqOn L C.realFunction C.realDomain}
    {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
    {E : ∀ i, PacketEvaluation C (A.test i)} {U : UniformPacketBounds A E}
    (s : PacketSourceIndex (U.traceFunction C L hL))
    {c r hr hd hl cos hc}
    (hmech : s.term.mechanism = SourceMechanism.cutoff c r hr hd hl cos hc) :
    (s.traceOriginal C L hL).term.mechanism =
      (SourceMechanism.cutoff c r hr hd hl cos hc).traceOriginal C L hL :=
  (sourceMechanism_trace_indices C L hL
      (s.traceOriginal C L hL).term.mechanism).1.symm.trans
    (congrArg (SourceMechanism.traceOriginal C L hL)
      ((packetSourceIndex_trace_mechanism_copy15 s).symm.trans hmech))

private def _root_.Hilbert16.Blueprint.NumericalSourceLossBounds.traceFunction
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    (C : PacketCore Tag F n b) (L : Space (n + k) → ℂ)
    (hL : Set.EqOn L C.realFunction C.realDomain)
    {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
    {E : ∀ i, PacketEvaluation C (A.test i)} {U : UniformPacketBounds A E}
    {D : FixedSourceLossData A E U} {epsilon K : ℝ} {H : RateThreshold m}
    (B : NumericalSourceLossBounds A E U D epsilon K H) :
    NumericalSourceLossBounds A (fun i => (E i).traceFunction C L hL)
      (U.traceFunction C L hL) (D.traceFunction C L hL) epsilon K H where
  cost_large := fun s z hz hready =>
    B.cost_large (s.traceOriginal C L hL) z (s.traceOriginal_active hz) hready
  cutoff_raw_loss := fun s hjoin sign α word hw z hz hready hdom =>
    B.cutoff_raw_loss (s.traceOriginal C L hL)
      ((packetSourceIndex_trace_joinIndex_copy15 s).symm.trans hjoin)
      sign α word hw z (s.traceOriginal_active hz) hready hdom
  cutoff_background_raw_loss := fun s hjoin sign j α l hl word hw z hz hready hdom =>
    B.cutoff_background_raw_loss (s.traceOriginal C L hL)
      ((packetSourceIndex_trace_joinIndex_copy15 s).symm.trans hjoin)
      sign j α l hl word hw z (s.traceOriginal_active hz) hready hdom
  cutoff_background_loss := fun s hjoin l word hw z hz hready =>
    B.cutoff_background_loss (s.traceOriginal C L hL)
      ((packetSourceIndex_trace_joinIndex_copy15 s).symm.trans hjoin)
      l word hw z (s.traceOriginal_active hz) hready
  cutoff_rule_loss := fun s c r hr hd hl cos hc hmech word hw z hz hready =>
    B.cutoff_rule_loss (s.traceOriginal C L hL) c r hr hd hl cos hc
      (packetSourceIndex_trace_cutoff_copy15 s hmech) word hw z (s.traceOriginal_active hz) hready
  cutoff_normalization_loss := fun s hjoin r hr hband word hw z hz hready =>
    B.cutoff_normalization_loss (s.traceOriginal C L hL)
      ((packetSourceIndex_trace_joinIndex_copy15 s).symm.trans hjoin)
      r hr hband word hw z (s.traceOriginal_active hz) hready
  cutoff_scale_loss := fun s hjoin sign j l hjl z hz hready hroom =>
    B.cutoff_scale_loss (s.traceOriginal C L hL)
      ((packetSourceIndex_trace_joinIndex_copy15 s).symm.trans hjoin)
      sign j l hjl z (s.traceOriginal_active hz) hready hroom
  join_normalization_loss := fun s j hjoin r hr hband word hw z hz hready hcol =>
    B.join_normalization_loss (s.traceOriginal C L hL) j
      ((packetSourceIndex_trace_joinIndex_copy15 s).symm.trans hjoin)
      r hr hband word hw z (s.traceOriginal_active hz) hready hcol
  later_join_normalization_loss := fun s j hjoin r hr hlt word hw z hz hready hdom =>
    B.later_join_normalization_loss (s.traceOriginal C L hL) j
      ((packetSourceIndex_trace_joinIndex_copy15 s).symm.trans hjoin)
      r hr hlt word hw z (s.traceOriginal_active hz) hready hdom
  join_factor_loss := fun s j hjoin z hz hready =>
    B.join_factor_loss (s.traceOriginal C L hL) j
      ((packetSourceIndex_trace_joinIndex_copy15 s).symm.trans hjoin)
      z (s.traceOriginal_active hz) hready

private theorem _root_.Hilbert16.Blueprint.fixedSourceLossEvent_traceFunction
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    (C : PacketCore Tag F n b)
    (L : Space (n + k) → ℂ) (hL : Set.EqOn L C.realFunction C.realDomain)
    {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
    {E : ∀ i, PacketEvaluation C (A.test i)}
    (U : UniformPacketBounds A E) (D : FixedSourceLossData A E U)
    (h : FixedSourceLossEvent A E U D) :
    FixedSourceLossEvent A (fun i => (E i).traceFunction C L hL)
      (U.traceFunction C L hL) (D.traceFunction C L hL) := by
  intro epsilon hε
  obtain ⟨K₀, H₀, hallowed, htail⟩ := h epsilon hε
  refine ⟨K₀, H₀, hallowed, ?_⟩
  intro K H hK hH
  obtain ⟨hKnn, hbounds⟩ := htail K H hK hH
  refine ⟨hKnn, ?_⟩
  intro hcmp
  exact (hbounds hcmp).traceFunction C L hL
end

section
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

private def _root_.Hilbert16.Blueprint.DifferentiatedPacketBounds.traceFunction (C : PacketCore Tag F n b)
    (L : Space (n + k) → ℂ) (hL : Set.EqOn L C.realFunction C.realDomain)
    {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
    {E : ∀ i, PacketEvaluation C (A.test i)} (B : DifferentiatedPacketBounds A E) :
    DifferentiatedPacketBounds A (fun i => (E i).traceFunction C L hL) where
  toUniformPacketBounds := B.toUniformPacketBounds.traceFunction C L hL
  fixedSourceLossData := B.fixedSourceLossData.traceFunction C L hL
  sourceLossEvent := fixedSourceLossEvent_traceFunction C L hL
    B.toUniformPacketBounds B.fixedSourceLossData B.sourceLossEvent
  background_transition := fun l sign j t ht matchAt =>
    (B.background_transition l sign j t ht matchAt).traceFunction C L hL
  background_label_transition := fun l sign j α t ht hα hreq =>
    (B.background_label_transition l sign j α t ht hα hreq).traceFunction C L hL
  differentiated_background_join := B.differentiated_background_join

private def _root_.Hilbert16.Blueprint.PacketPathState.traceFunction (C : PacketCore Tag F n b)
    (L : Space (n + k) → ℂ) (hL : Set.EqOn L C.realFunction C.realDomain)
    (S : PacketPathState C) : PacketPathState (C.traceFunction L hL) where
  request := S.request
  family := S.family
  evaluation := fun u => (S.evaluation u).traceFunction C L hL
  bounds := S.bounds.traceFunction C L hL

private def _root_.Hilbert16.Blueprint.FlagPacketResponse.traceFunction (C : PacketCore Tag F n b)
    (L : Space (n + k) → ℂ) (hL : Set.EqOn L C.realFunction C.realDomain)
    {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
    {E : ∀ i, PacketFlagEvaluation C (A.test i)} (P : FlagPacketResponse A E) :
    FlagPacketResponse A (fun i => (E i).traceFunction C L hL) where
  family := P.family
  evaluation := fun i => (P.evaluation i).traceFunction C L hL
  bounds := P.bounds.traceFunction C L hL
  same_inputs := P.same_inputs
  domain_subset := P.domain_subset
  side_weight := P.side_weight
  side_power := P.side_power
  epsilon := P.epsilon
  contours := P.contours
  side_defining := P.side_defining
  cutoff_overlap := P.cutoff_overlap
  threshold := P.threshold
  threshold_expressions := P.threshold_expressions
  seed_coverage := P.seed_coverage
  retained_threshold_expressions := P.retained_threshold_expressions
  family_threshold_expressions := P.family_threshold_expressions
  family_ready := P.family_ready
  family_logarithm := P.family_logarithm
  full_forward_ray := P.full_forward_ray
  lifts := P.lifts
end

section
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

private def _root_.Hilbert16.Blueprint.IndependentAnchorTests.traceFunction (C : PacketCore Tag F n b)
    (L : Space (n + k) → ℂ) (hL : Set.EqOn L C.realFunction C.realDomain)
    {R : PacketRequest m n k b} {T : PacketTargets C R}
    {expressions : List (RateExpression m)} (I : IndependentAnchorTests T expressions) :
    IndependentAnchorTests (T.traceFromOriginal C L hL) expressions where
  subsequence := I.subsequence
  strictMono := I.strictMono
  family := I.family
  evaluation := fun q => (I.evaluation q).traceFunction C L hL
  comparisons := I.comparisons
  anchor_input := I.anchor_input
  anchor_room := I.anchor_room
  anchor_lift := I.anchor_lift
  anchors_far := I.anchors_far
  threshold_clockFree := I.threshold_clockFree
  coverage := I.coverage

private def _root_.Hilbert16.Blueprint.UniformAnchorGeometry.traceFunction (C : PacketCore Tag F n b)
    (L : Space (n + k) → ℂ) (hL : Set.EqOn L C.realFunction C.realDomain)
    {R : PacketRequest m n k b} {T : PacketTargets C R}
    {expressions : List (RateExpression m)} {I : IndependentAnchorTests T expressions}
    (G : UniformAnchorGeometry I) : UniformAnchorGeometry (I.traceFunction C L hL) where
  start := G.start
  path_bound := G.path_bound
  polylogPower := G.polylogPower
  polylog_bound := G.polylog_bound
  bufferPower := G.bufferPower
  buffer_bound := G.buffer_bound
  sideWeight := G.sideWeight
  side_weight_bound := G.side_weight_bound
  epsilon := G.epsilon
  epsilon_positive := G.epsilon_positive
  epsilon_fixed := G.epsilon_fixed

private def _root_.Hilbert16.Blueprint.OrdinaryAnchorProfileData.traceFunction (C : PacketCore Tag F n b)
    (L : Space (n + k) → ℂ) (hL : Set.EqOn L C.realFunction C.realDomain)
    {R : PacketRequest m n k b} {T : PacketTargets C R}
    {expressions : List (RateExpression m)} {I : IndependentAnchorTests T expressions}
    (P : OrdinaryAnchorProfileData I) :
    OrdinaryAnchorProfileData (I.traceFunction C L hL) where
  scalar := P.scalar
  domain := P.domain
  start := P.start
  anchor := P.anchor
  range := P.range
  values := P.values
  control := P.control
  scalar_deriv := P.scalar_deriv
  scalar_taylor := P.scalar_taylor
  scalar_complex_jets := P.scalar_complex_jets
end

section
private def _root_.Hilbert16.Blueprint.independentAnchorTests_traceOriginal_copy18 {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} (C : PacketCore Tag F n b)
    (L : Space (n + k) → ℂ) (hL : Set.EqOn L C.realFunction C.realDomain)
    {R : PacketRequest m n k b} {T : PacketTargets (C.traceFunction L hL) R}
    {expressions : List (RateExpression m)}
    (I : IndependentAnchorTests (T.traceOriginal C L hL) expressions) :
    IndependentAnchorTests T expressions where
  subsequence := I.subsequence
  strictMono := I.strictMono
  family := I.family
  evaluation := fun q => (I.evaluation q).traceFunction C L hL
  comparisons := I.comparisons
  anchor_input := I.anchor_input
  anchor_room := I.anchor_room
  anchor_lift := I.anchor_lift
  anchors_far := I.anchors_far
  threshold_clockFree := I.threshold_clockFree
  coverage := I.coverage

private theorem _root_.Hilbert16.Blueprint.packetAvailability_trace_through_anchors {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} (C : PacketCore Tag F n b)
    (L : Space (n + k) → ℂ) (hL : Set.EqOn L C.realFunction C.realDomain)
    (plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R)
    (V : PacketAvailability C plan) (R : PacketRequest m n k b)
    (T : PacketTargets (C.traceFunction L hL) (plan R).working) :
    ∃ I : IndependentAnchorTests T (plan R).comparisons,
      ∃ history : ℕ → V.History, ∀ q,
        (V.state (history q)).request = (plan R).working ∧
        HEq ((V.state (history q)).family.test ()) (I.family.test q) ∧
        ((V.state (history q)).evaluation ()).lift = (I.evaluation q).lift := by
  obtain ⟨I, history, hhistory⟩ := V.through_anchors R (T.traceOriginal C L hL)
  exact ⟨independentAnchorTests_traceOriginal_copy18 C L hL I, history, hhistory⟩
end

section
private def _root_.Hilbert16.Blueprint.PacketAvailability.traceFunction {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} (C : PacketCore Tag F n b)
    (L : Space (n + k) → ℂ) (hL : Set.EqOn L C.realFunction C.realDomain)
    (plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R)
    (V : PacketAvailability C plan) :
    PacketAvailability (C.traceFunction L hL)
      (fun R => (plan R).traceFunction C L hL) :=
  { V with
    History := V.History
    state := fun h => (V.state h).traceFunction C L hL
    next := V.next
    requested := V.requested
    compatible := V.compatible
    initial_joins := V.initial_joins
    extension_joins := V.extension_joins
    clock_expression := V.clock_expression
    gap_expressions := V.gap_expressions
    same_path := V.same_path
    anchor := V.anchor
    lifts := V.lifts
    joins := V.joins
    join_collars := V.join_collars
    collar_window := V.collar_window
    through_anchors := packetAvailability_trace_through_anchors C L hL plan V }
end

section
open Filter
open scoped Topology

private theorem _root_.Hilbert16.Blueprint.packetCoherence_trace_identifies {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} (C : PacketCore Tag F n b)
    (L : Space (n + k) → ℂ) (hL : Set.EqOn L C.realFunction C.realDomain)
    (order : ℕ) (plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R)
    (K : PacketCoherence C order plan) :
    ∀ (R R' : PacketRequest m n k b) (ι ι' : Type)
      (A : ControlledPacketTests F b (plan R).working ι)
      (A' : ControlledPacketTests F b (plan R').working ι')
      (E : ∀ i, PacketEvaluation (C.traceFunction L hL) (A.test i))
      (E' : ∀ i, PacketEvaluation (C.traceFunction L hL) (A'.test i)),
      A.Covers (plan R).comparisons → A'.Covers (plan R').comparisons →
      ∃ H H' : RateThreshold m,
        (∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
        (∀ e ∈ H'.comparisons, ∃ t ∈ A'.threshold.comparisons, e.1 = t.1) ∧
        ∀ i i' z (a : PacketAtom (C.traceFunction L hL)),
        order ≤ (plan R).working.jetOrder → order ≤ (plan R').working.jetOrder →
        ((z.re : ℂ) ∈ (A.test i).ordinary.domain) →
        ((z.re : ℂ) ∈ (A'.test i').ordinary.domain) →
        TestsJetEquivalent order (A.test i) (A'.test i') z →
        (C.traceFunction L hL).primitiveLift ((a.evaluation (E i)).lift) =
          (C.traceFunction L hL).primitiveLift ((a.evaluation (E' i')).lift) →
        z ∈ a.domain (E i) → z ∈ a.domain (E' i') →
        H.Ready (A.test i).path z.re → H'.Ready (A'.test i').path z.re →
        ∀ (r : RepresentativeAt a.function ((a.evaluation (E i)).lift) ((A.test i).input z))
          (r' : RepresentativeAt a.function ((a.evaluation (E' i')).lift) ((A'.test i').input z)),
          a.function.value r.representative =ᶠ[𝓝 ((A.test i).input z)]
            a.function.value r'.representative := by
  intro R R' ι ι' A A' E E' hcover hcover'
  obtain ⟨H, H', hH, hH', hid⟩ := K.identifies R R' ι ι' A A'
    (fun i => (E i).traceOriginal C L hL)
    (fun i => (E' i).traceOriginal C L hL) hcover hcover'
  refine ⟨H, H', hH, hH', ?_⟩
  intro i i' z a ho ho' hre hre' hjet hlift hz hz' hr hr' r r'
  cases a with
  | raw s α => exact hid i i' z (.raw s α) ho ho' hre hre' hjet hlift hz hz' hr hr' r r'
  | backgroundRaw l s α =>
    exact hid i i' z (.backgroundRaw l s α) ho ho' hre hre' hjet hlift hz hz' hr hr' r r'
  | background s j l =>
    exact hid i i' z (.background s j l) ho ho' hre hre' hjet hlift hz hz' hr hr' r r'
  | logarithm s j l =>
    exact hid i i' z (.logarithm s j l) ho ho' hre hre' hjet hlift hz hz' hr hr' r r'
  | cutoff c => exact hid i i' z (.cutoff c) ho ho' hre hre' hjet hlift hz hz' hr hr' r r'

private def _root_.Hilbert16.Blueprint.PacketFlagAtomEvaluation.traceOriginal {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} (C : PacketCore Tag F n b)
    (L : Space (n + k) → ℂ) (hL : Set.EqOn L C.realFunction C.realDomain)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E : PacketFlagAtomEvaluation (C.traceFunction L hL) T) :
    PacketFlagAtomEvaluation C T where
  lift := E.lift
  root_lifts := E.root_lifts
  background := E.background
  logarithm := E.logarithm
  background_lift := E.background_lift
  logarithm_lift := E.logarithm_lift
  background_identity := E.background_identity
  logarithm_identity := E.logarithm_identity
  cutoffDomain := E.cutoffDomain
  cutoff := E.cutoff
  backgroundRawDomain := E.backgroundRawDomain
  backgroundRawDomain_open := E.backgroundRawDomain_open
  backgroundRaw := E.backgroundRaw
  backgroundRaw_lift := E.backgroundRaw_lift
  terminalLift := E.terminalLift
  backgroundRaw_terminal_lift := E.backgroundRaw_terminal_lift
  background_zero_prefix := E.background_zero_prefix
  background_zero_value := E.background_zero_value

private theorem _root_.Hilbert16.Blueprint.packetCoherence_trace_identifies_flag {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} (C : PacketCore Tag F n b)
    (L : Space (n + k) → ℂ) (hL : Set.EqOn L C.realFunction C.realDomain)
    (order : ℕ) (plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R)
    (K : PacketCoherence C order plan) :
    PacketFlagCoherence (C.traceFunction L hL) order
      (fun R => (plan R).traceFunction C L hL) := by
  intro R R' ι ι' A A' E E' hcover hcover'
  obtain ⟨H, H', hH, hH', hid⟩ := K.identifies_flag R R' ι ι' A A'
    (fun i => (E i).traceOriginal C L hL)
    (fun i => (E' i).traceOriginal C L hL) hcover hcover'
  refine ⟨H, H', hH, hH', ?_⟩
  intro i i' z a ho ho' hre hre' hjet hlift hz hz' hr hr' r r'
  cases a with
  | backgroundRaw l s α =>
    exact hid i i' z (.backgroundRaw l s α) ho ho' hre hre' hjet hlift hz hz' hr hr' r r'
  | background s j l =>
    exact hid i i' z (.background s j l) ho ho' hre hre' hjet hlift hz hz' hr hr' r r'
  | logarithm s j l =>
    exact hid i i' z (.logarithm s j l) ho ho' hre hre' hjet hlift hz hz' hr hr' r r'
  | cutoff c => exact hid i i' z (.cutoff c) ho ho' hre hre' hjet hlift hz hz' hr hr' r r'
end

section
private theorem _root_.Hilbert16.Blueprint.uniformForwardAnchor_trace_produce {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} (C : PacketCore Tag F n b)
    (L : Space (n + k) → ℂ) (hL : Set.EqOn L C.realFunction C.realDomain)
    (plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R)
    (V : PacketAvailability C plan) (U : UniformForwardAnchorProduction C plan V)
    (R : PacketRequest m n k b)
    (T : PacketTargets (C.traceFunction L hL) (plan R).working) :
    ∃ I : IndependentAnchorTests T (plan R).comparisons,
      Nonempty (DifferentiatedPacketBounds I.family I.evaluation) ∧
      Nonempty (UniformAnchorGeometry I) ∧ I.family.UniformForwardThresholds ∧
      (∀ q (i : Fin m) (u : ℝ), (I.family.test q).geometry.commonStart < u →
        (I.family.test q).path.referenceLog i u ≤ U.rateConstant * (I.family.test q).path.rate i u) ∧
      (∀ Q : PacketRequest m n k b, Q.GrowthExtension R →
        PacketLabelGrowth I.family I.evaluation Q (U.growthBound Q)) ∧
      ∃ history : ℕ → V.History, ∀ q,
        (V.state (history q)).request = (plan R).working ∧
        HEq ((V.state (history q)).family.test ()) (I.family.test q) ∧
        ((V.state (history q)).evaluation ()).lift = (I.evaluation q).lift ∧
        ∀ Q : PacketRequest m n k b, Q.GrowthExtension R →
          PacketLabelGrowth (V.state (history q)).family
            (fun i => ((V.state (history q)).evaluation i).traceFunction C L hL) Q
            (U.growthBound Q) := by

  obtain ⟨I₀, hBounds, hGeom, hThresholds, hRate, hGrowth, history, hhist⟩ :=
    U.produce R (T.traceOriginal C L hL)
  rcases hBounds with ⟨B⟩
  rcases hGeom with ⟨G⟩
  let J := I₀.traceFunction C L hL
  refine ⟨{
    subsequence := J.subsequence
    strictMono := J.strictMono
    family := J.family
    evaluation := J.evaluation
    comparisons := J.comparisons
    anchor_input := J.anchor_input
    anchor_room := J.anchor_room
    anchor_lift := J.anchor_lift
    anchors_far := J.anchors_far
    threshold_clockFree := J.threshold_clockFree
    coverage := J.coverage
  }, ⟨B.traceFunction C L hL⟩, ⟨{
    start := G.start
    path_bound := G.path_bound
    polylogPower := G.polylogPower
    polylog_bound := G.polylog_bound
    bufferPower := G.bufferPower
    buffer_bound := G.buffer_bound
    sideWeight := G.sideWeight
    side_weight_bound := G.side_weight_bound
    epsilon := G.epsilon
    epsilon_positive := G.epsilon_positive
    epsilon_fixed := G.epsilon_fixed
  }⟩, hThresholds, hRate, ?_, history, ?_⟩
  · intro Q hQ
    exact (hGrowth Q hQ).traceFunction C L hL
  · intro q
    rcases hhist q with ⟨hreq, htest, hlift, hgrow⟩
    refine ⟨hreq, htest, hlift, ?_⟩
    intro Q hQ
    exact (hgrow Q hQ).traceFunction C L hL
end

section
private theorem _root_.Hilbert16.Blueprint.uniformForwardAnchor_trace_subspace {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} (C : PacketCore Tag F n b)
    (L : Space (n + k) → ℂ) (hL : Set.EqOn L C.realFunction C.realDomain)
    (plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R)
    (V : PacketAvailability C plan) (U : UniformForwardAnchorProduction C plan V)
    (p : ℕ) (M : Fin p → Fin n → ℝ) (R : PacketRequest m n k b)
    (T : PacketTargets (C.traceFunction L hL) (plan R).working)
    (hT : ∀ q, OrdinaryConstraint b M (fun j => (T.point q (Fin.castAdd k j) : ℂ))) :
    ∃ I : IndependentAnchorTests T (plan R).comparisons,
      Nonempty (OrdinaryAnchorProfileData I) ∧
      (∀ q z, OrdinaryConstraint b M ((I.family.test q).ordinary.value z)) ∧
      Nonempty (DifferentiatedPacketBounds I.family I.evaluation) ∧
      Nonempty (UniformAnchorGeometry I) ∧ I.family.UniformForwardThresholds ∧
      (∀ q (i : Fin m) (u : ℝ), (I.family.test q).geometry.commonStart < u →
        (I.family.test q).path.referenceLog i u ≤ U.rateConstant * (I.family.test q).path.rate i u) ∧
      (∀ Q : PacketRequest m n k b, Q.GrowthExtension R →
        PacketLabelGrowth I.family I.evaluation Q (U.growthBound Q)) ∧
      ∃ history : ℕ → V.History, ∀ q,
        (V.state (history q)).request = (plan R).working ∧
        HEq ((V.state (history q)).family.test ()) (I.family.test q) ∧
        ((V.state (history q)).evaluation ()).lift = (I.evaluation q).lift ∧
        ∀ Q : PacketRequest m n k b, Q.GrowthExtension R →
          PacketLabelGrowth (V.state (history q)).family
            (fun i => ((V.state (history q)).evaluation i).traceFunction C L hL) Q
            (U.growthBound Q) := by
  let T0 := T.traceOriginal C L hL
  obtain ⟨I0, ⟨profile⟩, hsub, ⟨bounds⟩, ⟨geom⟩, hthr, hrate, hgrowth, history, hh⟩ :=
    U.subspace_produce p M R T0 fun q => hT q

  let I : IndependentAnchorTests T (plan R).comparisons := {
    subsequence := I0.subsequence
    strictMono := I0.strictMono
    family := I0.family
    evaluation := fun q => (I0.evaluation q).traceFunction C L hL
    comparisons := I0.comparisons
    anchor_input := I0.anchor_input
    anchor_room := I0.anchor_room
    anchor_lift := I0.anchor_lift
    anchors_far := I0.anchors_far
    threshold_clockFree := I0.threshold_clockFree
    coverage := I0.coverage
  }
  refine ⟨I,
    ⟨{ scalar := profile.scalar
       scalar_taylor := profile.scalar_taylor
       scalar_complex_jets := profile.scalar_complex_jets
       domain := profile.domain
       start := profile.start
       anchor := profile.anchor
       range := profile.range
       values := profile.values
       control := profile.control
       scalar_deriv := profile.scalar_deriv }⟩,
    hsub,
    ⟨bounds.traceFunction C L hL⟩,
    ⟨{ start := geom.start
       path_bound := geom.path_bound
       polylogPower := geom.polylogPower
       polylog_bound := geom.polylog_bound
       bufferPower := geom.bufferPower
       buffer_bound := geom.buffer_bound
       sideWeight := geom.sideWeight
       side_weight_bound := geom.side_weight_bound
       epsilon := geom.epsilon
       epsilon_positive := geom.epsilon_positive
       epsilon_fixed := geom.epsilon_fixed }⟩,
    hthr, hrate,
    fun Q hQ => (hgrowth Q hQ).traceFunction C L hL,
    history,
    fun q => ⟨(hh q).1, (hh q).2.1, (hh q).2.2.1,
      fun Q hQ => ((hh q).2.2.2 Q hQ).traceFunction C L hL⟩⟩
end

section
open Set Filter
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

private def _root_.Hilbert16.Blueprint.SelectedHistoryFamily.traceFunctionRebase
    (C : PacketCore Tag F n b) (L : Space (n + k) → ℂ)
    (hL : Set.EqOn L C.realFunction C.realDomain)
    {plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R}
    {V : PacketAvailability C plan} {rateConstant : ℝ}
    {R : PacketRequest m n k b} (S : SelectedHistoryFamily V rateConstant R) :
    SelectedHistoryFamily (V.traceFunction C L hL plan) rateConstant R where
  family := S.family
  evaluation := fun q => (S.evaluation q).traceFunction C L hL
  bounds := S.bounds.traceFunction C L hL
  history := S.history
  request := S.request
  tests := fun q => S.tests q
  lifts := fun q => S.lifts q
  forward := S.forward
  clock_split := S.clock_split
  controls := S.controls
  anchors_far := S.anchors_far
  rate := S.rate

private theorem _root_.Hilbert16.Blueprint.SelectedHistoryFamily.exact_traceFunctionRebase
    (C : PacketCore Tag F n b) (L : Space (n + k) → ℂ)
    (hL : Set.EqOn L C.realFunction C.realDomain)
    {plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R}
    {V : PacketAvailability C plan} {rateConstant : ℝ}
    {R : PacketRequest m n k b} (S : SelectedHistoryFamily V rateConstant R)
    (hS : S.Exact) : (S.traceFunctionRebase C L hL).Exact := by
  intro q
  obtain ⟨B, hB⟩ := hS q
  refine ⟨B.traceFunction C L hL, ?_⟩
  show PacketPathState.traceFunction C L hL (V.state (S.history q)) = _
  rw [hB]; rfl

private theorem _root_.Hilbert16.Blueprint.selectedHistoryFamily_traceRebase_certified_copy23
    (C : PacketCore Tag F n b) (L : Space (n + k) → ℂ)
    (hL : Set.EqOn L C.realFunction C.realDomain)
    {plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R}
    {V : PacketAvailability C plan} (U : UniformForwardAnchorProduction C plan V)
    {R : PacketRequest m n k b} (S : SelectedHistoryFamily V U.rateConstant R)
    (hS : U.certified R S) :
    U.TransportCertificate (V' := V.traceFunction C L hL plan) id U.rateConstant
      U.growthBound R (S.traceFunctionRebase C L hL) := by
  constructor
  · refine ⟨R, S, ?_, hS⟩
    constructor
    · intro q
      rfl
    · constructor
      · intro e he
        exact ⟨e, he, rfl⟩
      · intro e he
        exact ⟨e, he, rfl⟩
  · intro Q hQ
    exact (U.certified_growth R S hS Q hQ).traceFunction C L hL

private theorem _root_.Hilbert16.Blueprint.selectedHistoryFamily_traceRebase_growthAt_copy23
    (C : PacketCore Tag F n b) (L : Space (n + k) → ℂ)
    (hL : Set.EqOn L C.realFunction C.realDomain)
    {plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R}
    {V : PacketAvailability C plan} {rateConstant : ℝ}
    {R : PacketRequest m n k b} (S : SelectedHistoryFamily V rateConstant R)
    (R₀ : PacketRequest m n k b) (growthBound : PacketRequest m n k b → ℝ)
    (hS : S.GrowthAt R₀ growthBound) :
    (S.traceFunctionRebase C L hL).GrowthAt R₀ growthBound := by
  intro Q hQ
  obtain ⟨h1, h2⟩ := hS Q hQ
  exact ⟨h1.traceFunction C L hL, fun q => (h2 q).traceFunction C L hL⟩

private theorem _root_.Hilbert16.Blueprint.selectedHistoryFamily_traceRebase_test_eq_copy23
    (C : PacketCore Tag F n b) (L : Space (n + k) → ℂ)
    (hL : Set.EqOn L C.realFunction C.realDomain)
    {plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R}
    {V : PacketAvailability C plan} {rateConstant : ℝ}
    {R : PacketRequest m n k b}
    (S : SelectedHistoryFamily V rateConstant R)
    (S' : SelectedHistoryFamily (V.traceFunction C L hL plan) rateConstant R)
    (hh : ∀ q, S'.history q = S.history q) (q : ℕ) : S'.family.test q = S.family.test q := by
  apply eq_of_heq
  have hmid : HEq (((V.traceFunction C L hL plan).state (S'.history q)).family.test ())
      ((V.state (S.history q)).family.test ()) := by
    rw [hh q]
    rfl
  exact (S'.tests q).symm.trans (hmid.trans (S.tests q))

private theorem _root_.Hilbert16.Blueprint.selectedHistoryFamily_traceRebase_lift_eq_copy23
    (C : PacketCore Tag F n b) (L : Space (n + k) → ℂ)
    (hL : Set.EqOn L C.realFunction C.realDomain)
    {plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R}
    {V : PacketAvailability C plan} {rateConstant : ℝ}
    {R : PacketRequest m n k b}
    (S : SelectedHistoryFamily V rateConstant R)
    (S' : SelectedHistoryFamily (V.traceFunction C L hL plan) rateConstant R)
    (hh : ∀ q, S'.history q = S.history q) (q : ℕ) :
    (S'.evaluation q).lift = (S.evaluation q).lift := by
  calc
    (S'.evaluation q).lift =
        (((V.traceFunction C L hL plan).state (S'.history q)).evaluation ()).lift :=
      (S'.lifts q).symm
    _ = (((V.state (S.history q)).evaluation ())).lift := by
      rw [hh q]
      rfl
    _ = (S.evaluation q).lift := S.lifts q

private theorem _root_.Hilbert16.Blueprint.UniformForwardAnchorProduction.traceFunction_rebase (C : PacketCore Tag F n b)
    (L : Space (n + k) → ℂ) (hL : Set.EqOn L C.realFunction C.realDomain)
    {plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R}
    {V : PacketAvailability C plan} (U : UniformForwardAnchorProduction C plan V) :
    CertifiedRebaseClause (V.traceFunction C L hL plan) U.rateConstant U.growthBound
      (U.TransportCertificate (V' := V.traceFunction C L hL plan) id U.rateConstant
        U.growthBound) := by
  intro R S hT R' hLater held hval hfit background
  obtain ⟨⟨R₀, S₀, hImage, hS₀⟩, -⟩ := hT
  have hh : ∀ q, S.history q = S₀.history q := fun q => hImage.1 q
  have hR : R = R₀ := by
    calc
      R = ((V.traceFunction C L hL plan).state (S.history 0)).request := (S.request 0).symm
      _ = (V.state (S₀.history 0)).request := by rw [hh 0]; rfl
      _ = R₀ := S₀.request 0
  subst hR
  have htest : ∀ q, S.family.test q = S₀.family.test q :=
    fun q => selectedHistoryFamily_traceRebase_test_eq_copy23 C L hL S₀ S hh q
  obtain ⟨R'', hRef, hLater'', hFit'', hJoins, hCollar, minShift, hmin0, hback, hAt⟩ :=
    U.forward_families.rebase R S₀ hS₀ R' hLater held
      (fun q sign j z hz => by
        rw [← htest q] at hz ⊢
        exact hval q sign j z hz) hfit background
  refine ⟨R'', hRef, hLater'', hFit'', hJoins, hCollar, minShift, hmin0, hback, ?_⟩
  intro shift hshift
  obtain ⟨Sb, hExact, hStart, hSucc, hExp, hClock, hPhase, hCertSb, hGrowthSb⟩ :=
    hAt shift hshift
  refine ⟨Sb.traceFunctionRebase C L hL,
    SelectedHistoryFamily.exact_traceFunctionRebase C L hL Sb hExact, hStart, ?_, ?_,
    hClock, hPhase, selectedHistoryFamily_traceRebase_certified_copy23 C L hL U Sb hCertSb,
    selectedHistoryFamily_traceRebase_growthAt_copy23 C L hL Sb R' U.growthBound hGrowthSb⟩
  · intro q
    obtain ⟨hPath, hAnchor, hLift, hJ⟩ := hSucc q
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [htest q]; exact hPath
    · rw [htest q]; exact hAnchor
    · rw [selectedHistoryFamily_traceRebase_lift_eq_copy23 C L hL S₀ S hh q]; exact hLift
    · rw [htest q]; exact hJ
  · intro e he
    obtain ⟨t, ht, het⟩ := hImage.2.2 e he
    obtain ⟨u, hu, htu⟩ := hExp t ht
    exact ⟨u, hu, het.trans htu⟩
end

section
open Set Filter
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

private def _root_.Hilbert16.Blueprint.SelectedHistoryFamily.traceFunction
    (C : PacketCore Tag F n b) (L : Space (n + k) → ℂ)
    (hL : Set.EqOn L C.realFunction C.realDomain)
    {plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R}
    {V : PacketAvailability C plan} {rateConstant : ℝ}
    {R : PacketRequest m n k b} (S : SelectedHistoryFamily V rateConstant R) :
    SelectedHistoryFamily (V.traceFunction C L hL plan) rateConstant R where
  family := S.family
  evaluation := fun q => (S.evaluation q).traceFunction C L hL
  bounds := S.bounds.traceFunction C L hL
  history := S.history
  request := S.request
  tests := by
    intro q
    simpa [PacketAvailability.traceFunction, PacketPathState.traceFunction] using S.tests q
  lifts := by
    intro q
    simpa [PacketAvailability.traceFunction, PacketPathState.traceFunction,
      PacketEvaluation.traceFunction] using S.lifts q
  forward := S.forward
  clock_split := S.clock_split
  controls := S.controls
  anchors_far := S.anchors_far
  rate := S.rate

private theorem _root_.Hilbert16.Blueprint.SelectedHistoryFamily.exact_traceFunction
    (C : PacketCore Tag F n b) (L : Space (n + k) → ℂ)
    (hL : Set.EqOn L C.realFunction C.realDomain)
    {plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R}
    {V : PacketAvailability C plan} {rateConstant : ℝ}
    {R : PacketRequest m n k b} (S : SelectedHistoryFamily V rateConstant R)
    (hS : S.Exact) : (S.traceFunction C L hL).Exact := by
  intro q
  obtain ⟨B, hB⟩ := hS q
  refine ⟨B.traceFunction C L hL, ?_⟩
  show PacketPathState.traceFunction C L hL (V.state (S.history q)) = _
  rw [hB]; rfl

private theorem _root_.Hilbert16.Blueprint.selectedHistoryFamily_trace_certified_copy24
    (C : PacketCore Tag F n b) (L : Space (n + k) → ℂ)
    (hL : Set.EqOn L C.realFunction C.realDomain)
    {plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R}
    {V : PacketAvailability C plan} (U : UniformForwardAnchorProduction C plan V)
    {R : PacketRequest m n k b} (S : SelectedHistoryFamily V U.rateConstant R)
    (hS : U.certified R S) :
    U.TransportCertificate (V' := V.traceFunction C L hL plan) id U.rateConstant
      U.growthBound R (S.traceFunction C L hL) := by
  constructor
  · refine ⟨R, S, ?_, hS⟩
    constructor
    · intro q
      rfl
    · constructor
      · intro e he
        exact ⟨e, he, rfl⟩
      · intro e he
        exact ⟨e, he, rfl⟩
  · intro Q hQ
    exact (U.certified_growth R S hS Q hQ).traceFunction C L hL

private def _root_.Hilbert16.Blueprint.PacketRegimeWitness.traceOriginal
    (C : PacketCore Tag F n b) (L : Space (n + k) → ℂ)
    (hL : Set.EqOn L C.realFunction C.realDomain)
    (A : PacketRegimeWitness (C.traceFunction L hL)) : PacketRegimeWitness C where
  point := A.point
  admissible := A.admissible
  ordinary_converges := A.ordinary_converges
  flag := A.flag
  flag_saturated := A.flag_saturated
  flag_scale := A.flag_scale
  flag_background := A.flag_background

private theorem _root_.Hilbert16.Blueprint.selectedHistoryFamily_request_eq_of_image_copy24
    (C : PacketCore Tag F n b) (L : Space (n + k) → ℂ)
    (hL : Set.EqOn L C.realFunction C.realDomain)
    {plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R}
    {V : PacketAvailability C plan} {rateConstant : ℝ}
    {R R' : PacketRequest m n k b}
    (S : SelectedHistoryFamily V rateConstant R)
    (S' : SelectedHistoryFamily (V.traceFunction C L hL plan) rateConstant R')
    (hh : ∀ q, S'.history q = S.history q) : R' = R := by
  calc
    R' = ((V.traceFunction C L hL plan).state (S'.history 0)).request := (S'.request 0).symm
    _ = (V.state (S.history 0)).request := by rw [hh 0]; rfl
    _ = R := S.request 0

private theorem _root_.Hilbert16.Blueprint.selectedHistoryFamily_test_eq_of_image_copy24
    (C : PacketCore Tag F n b) (L : Space (n + k) → ℂ)
    (hL : Set.EqOn L C.realFunction C.realDomain)
    {plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R}
    {V : PacketAvailability C plan} {rateConstant : ℝ}
    {R : PacketRequest m n k b}
    (S : SelectedHistoryFamily V rateConstant R)
    (S' : SelectedHistoryFamily (V.traceFunction C L hL plan) rateConstant R)
    (hh : ∀ q, S'.history q = S.history q) (q : ℕ) : S'.family.test q = S.family.test q := by
  apply eq_of_heq
  have hmid : HEq (((V.traceFunction C L hL plan).state (S'.history q)).family.test ())
      (((V.state (S.history q)).family.test ())) := by
    rw [hh q]
    rfl
  exact (S'.tests q).symm.trans (hmid.trans (S.tests q))

private theorem _root_.Hilbert16.Blueprint.selectedHistoryFamily_lift_eq_of_image_copy24
    (C : PacketCore Tag F n b) (L : Space (n + k) → ℂ)
    (hL : Set.EqOn L C.realFunction C.realDomain)
    {plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R}
    {V : PacketAvailability C plan} {rateConstant : ℝ}
    {R : PacketRequest m n k b}
    (S : SelectedHistoryFamily V rateConstant R)
    (S' : SelectedHistoryFamily (V.traceFunction C L hL plan) rateConstant R)
    (hh : ∀ q, S'.history q = S.history q) (q : ℕ) :
    (S'.evaluation q).lift = (S.evaluation q).lift := by
  calc
    (S'.evaluation q).lift =
        (((V.traceFunction C L hL plan).state (S'.history q)).evaluation ()).lift :=
      (S'.lifts q).symm
    _ = (((V.state (S.history q)).evaluation ())).lift := by
      rw [hh q]
      rfl
    _ = (S.evaluation q).lift := S.lifts q

private theorem _root_.Hilbert16.Blueprint.selectedHistoryFamily_growthAt_trace_copy24
    (C : PacketCore Tag F n b) (L : Space (n + k) → ℂ)
    (hL : Set.EqOn L C.realFunction C.realDomain)
    {plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R}
    {V : PacketAvailability C plan} {rateConstant : ℝ}
    {R : PacketRequest m n k b} (S : SelectedHistoryFamily V rateConstant R)
    (R₀ : PacketRequest m n k b) (growthBound : PacketRequest m n k b → ℝ)
    (hS : S.GrowthAt R₀ growthBound) :
    (S.traceFunction C L hL).GrowthAt R₀ growthBound := by
  intro Q hQ
  obtain ⟨h1, h2⟩ := hS Q hQ
  exact ⟨h1.traceFunction C L hL, fun q => (h2 q).traceFunction C L hL⟩

private theorem _root_.Hilbert16.Blueprint.UniformForwardAnchorProduction.traceFunction_forwardFamilies (C : PacketCore Tag F n b)
    (L : Space (n + k) → ℂ) (hL : Set.EqOn L C.realFunction C.realDomain)
    {plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R}
    {V : PacketAvailability C plan} (U : UniformForwardAnchorProduction C plan V) :
    ForwardFamilyClauses (V.traceFunction C L hL plan) U.rateConstant U.growthBound
      (U.TransportCertificate (V' := V.traceFunction C L hL plan) id U.rateConstant
        U.growthBound) := by
  refine ⟨?_, ?_, ?_, UniformForwardAnchorProduction.traceFunction_rebase C L hL U⟩
  · intro R T hT R' hLater held hOrd hRoom background
    obtain ⟨⟨R₀, S, hImage, hS⟩, -⟩ := hT
    have hR : R = R₀ := selectedHistoryFamily_request_eq_of_image_copy24 C L hL S T (fun q => hImage.1 q)
    subst hR
    have hhist : ∀ q, T.history q = S.history q := fun q => hImage.1 q
    have htest : ∀ q, T.family.test q = S.family.test q :=
      fun q => selectedHistoryFamily_test_eq_of_image_copy24 C L hL S T hhist q
    obtain ⟨R'', hRef, hLater'', hFit, hJoins, hCollar, minShift, hmin0, hback, hAt⟩ :=
      U.forward_families.successors R S hS R' hLater held hOrd hRoom background
    refine ⟨R'', hRef, hLater'', hFit, hJoins, hCollar, minShift, hmin0, hback, ?_⟩
    intro shift hshift
    obtain ⟨Sb, hExact, hStart, hSucc, hExp, hClock, hPhase, hCertSb, hGrowthSb⟩ :=
      hAt shift hshift
    refine ⟨Sb.traceFunction C L hL, SelectedHistoryFamily.exact_traceFunction C L hL Sb hExact,
      hStart, ?_, ?_, hClock, hPhase, selectedHistoryFamily_trace_certified_copy24 C L hL U Sb hCertSb,
      selectedHistoryFamily_growthAt_trace_copy24 C L hL Sb R' U.growthBound hGrowthSb⟩
    · intro q
      obtain ⟨hPath, hAnchor, hLift, hJ⟩ := hSucc q
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [htest q]; exact hPath
      · rw [htest q]; exact hAnchor
      · rw [selectedHistoryFamily_lift_eq_of_image_copy24 C L hL S T hhist q]; exact hLift
      · rw [htest q]; exact hJ
    · intro e he
      obtain ⟨t, ht, het⟩ := hImage.2.2 e he
      obtain ⟨u, hu, htu⟩ := hExp t ht
      exact ⟨u, hu, het.trans htu⟩
  · intro K hK hKb A p M R₀ hR₀
    obtain ⟨room, hopen, hb, hroom⟩ :=
      U.forward_families.probes K hK hKb (A.traceOriginal C L hL) p M R₀ hR₀
    refine ⟨room, hopen, hb, fun t ht hM => ?_⟩
    obtain ⟨R₁, R, S, targets, lead, hG1, hG2, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11,
      hCert, hGrowth, hVOP, c13⟩ := hroom t ht hM
    exact ⟨R₁, R, S.traceFunction C L hL, targets.traceFromOriginal C L hL, lead, hG1, hG2,
      c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11,
      selectedHistoryFamily_trace_certified_copy24 C L hL U S hCert,
      selectedHistoryFamily_growthAt_trace_copy24 C L hL S R₁ U.growthBound hGrowth, hVOP, c13⟩
  · intro p M R T hT
    obtain ⟨σ, lead, S, hMono, hLead, hLeadFar, hAnchor, hInput, hLift, hSlow, hConstraint,
      hCert, hGrowth, hVOP⟩ :=
      U.forward_families.aimed p M R (T.traceOriginal C L hL) hT
    exact ⟨σ, lead, S.traceFunction C L hL, hMono, hLead, hLeadFar, hAnchor, hInput, hLift,
      hSlow, hConstraint, selectedHistoryFamily_trace_certified_copy24 C L hL U S hCert,
      selectedHistoryFamily_growthAt_trace_copy24 C L hL S R U.growthBound hGrowth, hVOP⟩
end

section
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

private def _root_.Hilbert16.Blueprint.PacketCoherence.traceFunction (C : PacketCore Tag F n b)
    (L : Space (n + k) → ℂ) (hL : Set.EqOn L C.realFunction C.realDomain)
    {order : ℕ} {plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R}
    (K : PacketCoherence C order plan) :
    PacketCoherence (C.traceFunction L hL) order
      (fun R => (plan R).traceFunction C L hL) where
  identifies := packetCoherence_trace_identifies C L hL order plan K
  identifies_flag := packetCoherence_trace_identifies_flag C L hL order plan K

private def _root_.Hilbert16.Blueprint.UniformForwardAnchorProduction.traceFunction (C : PacketCore Tag F n b)
    (L : Space (n + k) → ℂ) (hL : Set.EqOn L C.realFunction C.realDomain)
    {plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R}
    {V : PacketAvailability C plan} (U : UniformForwardAnchorProduction C plan V) :
    UniformForwardAnchorProduction (C.traceFunction L hL)
      (fun R => (plan R).traceFunction C L hL) (V.traceFunction C L hL plan) where
  targets := fun R => (U.targets R).map (PacketTargets.traceFromOriginal C L hL)
  growthBound := U.growthBound
  growthBound_sameShape := U.growthBound_sameShape
  rateConstant := U.rateConstant
  rateConstant_positive := U.rateConstant_positive
  certified := U.TransportCertificate (V' := V.traceFunction C L hL plan) id U.rateConstant
    U.growthBound
  certified_growth := fun _ _ h => h.2
  certified_background := U.transport_certifiedBackground (V' := V.traceFunction C L hL plan)
    rfl id U.rateConstant U.growthBound (fun _ => rfl)
  certified_background_later := U.transport_certifiedBackground_later (V' := V.traceFunction C L hL plan)
    rfl id U.growthBound (fun _ => rfl) (fun _ _ fit => fit)
  forward_families := UniformForwardAnchorProduction.traceFunction_forwardFamilies C L hL U
  produce := uniformForwardAnchor_trace_produce C L hL plan V U
  next_growth := fun h R' hr words Q hQ =>
    (U.next_growth h R' hr words Q hQ).traceFunction C L hL
  subspace_produce := uniformForwardAnchor_trace_subspace C L hL plan V U

private def _root_.Hilbert16.Blueprint.PacketData.traceFunction (C : PacketCore Tag F n b)
    (L : Space (n + k) → ℂ) (hL : Set.EqOn L C.realFunction C.realDomain)
    (D : PacketData C) : PacketData (C.traceFunction L hL) where
  regime := D.regime.traceFunction C L hL
  plan := fun R => (D.plan R).traceFunction C L hL
  familyRooms := D.familyRooms
  carrier := D.carrier.transfer _ (fun _ hx => hx) (fun _ _ => rfl) fun _ _ => rfl
  familyReserve := D.familyReserve
  familyReserve_nonnegative := D.familyReserve_nonnegative
  familyRooms_angular := fun R ι A admission E =>
    D.familyRooms_angular R ι A admission (fun i => (E i).traceOriginal C L hL)
  coherenceOrder := D.coherenceOrder
  coherence := D.coherence.traceFunction C L hL
  availability := D.availability.traceFunction C L hL D.plan
  uniform_forward_anchors := D.uniform_forward_anchors.traceFunction C L hL
  ordinary_room := D.ordinary_room
  independent_tests := fun R T => (D.independent_tests R (T.traceOriginal C L hL)).map
    (IndependentAnchorTests.traceFunction C L hL)
  planned_response := fun R ι A h hr E =>
    (D.planned_response R ι A h hr (fun i => (E i).traceOriginal C L hL)).traceFunction C L hL
  planned_transition := fun R ι A h hr E =>
    D.planned_transition R ι A h hr (fun i => (E i).traceOriginal C L hL)
  planned_background := fun R ι A h hr E =>
    D.planned_background R ι A h hr (fun i => (E i).traceOriginal C L hL)
  planned_growth := fun R ι A h hr E Q hQ =>
    (D.planned_growth R ι A h hr (fun i => (E i).traceOriginal C L hL) Q hQ).traceFunction C L hL
end

section
variable {a m n k : ℕ} {K0 K1 : ScalarKernel a}
    {model0 : PrimitiveCertificate K0} {model1 : PrimitiveCertificate K1}
    {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
    {A0 : PrimitiveFlagMap model0 D} {word0 : List (Fin a)}
    {array : PairedArray m n b} {E : FlagChartExtension D}

private theorem tracePlansHEq {C0 C1 : PacketCore (FlagLift F) F n b}
    (hc : C0 = C1) (P0 : ∀ R : PacketRequest m n k b, PlannedPacketRequest C0 R)
    (P1 : ∀ R : PacketRequest m n k b, PlannedPacketRequest C1 R)
    (hp : ∀ R, HEq (P0 R) (P1 R)) : HEq P0 P1 := by
  subst C1
  exact heq_of_eq (funext fun R => eq_of_heq (hp R))

private theorem traceMappedPlansHEq {C0 C1 : PacketCore (FlagLift F) F n b}
    (hc : C0 = C1) (P0 : ∀ R : PacketRequest m n k b, PlannedPacketRequest C0 R)
    (P1 : ∀ R : PacketRequest m n k b, PlannedPacketRequest C1 R)
    (hp : HEq P0 P1) (f : Space (n + k) → ℂ)
    (h0 : EqOn f C0.realFunction C0.realDomain)
    (h1 : EqOn f C1.realFunction C1.realDomain) :
    HEq (fun R => (P0 R).traceFunction C0 f h0)
      (fun R => (P1 R).traceFunction C1 f h1) := by
  subst C1
  have h := eq_of_heq hp
  subst P1
  rfl

private theorem traceCoreEq {C0 C1 : PacketCore (FlagLift F) F n b}
    (hc : C0 = C1) (f : Space (n + k) → ℂ)
    (h0 : EqOn f C0.realFunction C0.realDomain)
    (h1 : EqOn f C1.realFunction C1.realDomain) :
    C0.traceFunction f h0 = C1.traceFunction f h1 := by subst C1; rfl

private theorem traceRoomsHEq (E : FlagChartExtension D)
    (W0 W1 : PacketRequest m n k b → PacketRequest m n k b) (h : W0 = W1) :
    HEq (fun R ι (T : ControlledPacketTests F b (W0 R) ι) => ∀ i, ChartTestRooms E (T.test i))
      (fun R ι (T : ControlledPacketTests F b (W1 R) ι) => ∀ i, ChartTestRooms E (T.test i)) := by
  subst W1
  rfl

private theorem traceCrossControl {Tag : Type} (C : PacketCore Tag F n b)
    (f : Space (n + k) → ℂ) (hf : EqOn f C.realFunction C.realDomain)
    {R : PacketRequest m n k b} {ι : Type} {T : ControlledPacketTests F b R ι}
    {Ev : ∀ i, PacketEvaluation C (T.test i)} (B : DifferentiatedPacketBounds T Ev)
    (h : NumericalChartFrameCrossControl T B) :
    NumericalChartFrameCrossControl T (B.traceFunction C f hf) := by
  refine ⟨?_, ?_⟩
  · intro ε hε
    obtain ⟨K, H, hH, htail⟩ := h.1 ε hε
    refine ⟨K, H, hH, fun K' H' hK' hH' => ?_⟩
    obtain ⟨hK, hout⟩ := htail K' H' hK' hH'
    refine ⟨hK, fun hcmp => ?_⟩
    obtain ⟨hcut, hjoin⟩ := hout hcmp
    exact ⟨fun s hs z hz => hcut (s.traceOriginal C f hf)
        ((sourceMechanism_trace_indices C f hf (s.traceOriginal C f hf).term.mechanism).2.symm.trans hs)
        z (s.traceOriginal_active hz),
      fun s j hs z hz => hjoin (s.traceOriginal C f hf) j
        ((sourceMechanism_trace_indices C f hf (s.traceOriginal C f hf).term.mechanism).2.symm.trans hs)
        z (s.traceOriginal_active hz)⟩
  · exact h.2

private def tracePacket {V : Set (Space k)} (Q : ChartFramePacket A0 word0 E V)
    (A1 : PrimitiveFlagMap model1 D) (word1 : List (Fin a))
    (hAgreement : PrimitiveJetAgreement A0 word0 A1 word1) :
    ChartFramePacket A1 word1 E V := by
  let f := fun x => (independentJet word1 K1.transfer (A1.arguments x) : ℂ)
  have hf : EqOn f Q.core.realFunction Q.core.realDomain := by
    intro x hx
    exact (congrArg (fun r : ℝ => (r : ℂ)) (hAgreement x (Q.chart_domain hx))).trans
      ((Q.actual_jet x hx).symm.trans (Q.core.realFunction_identity x hx))
  refine {
    core := Q.core.traceFunction f hf
    data := Q.data.traceFunction Q.core f hf
    cutoff_values := Q.cutoff_values
    cutoff_tags := Q.cutoff_tags
    chart_domain := Q.chart_domain
    scale_identity := Q.scale_identity
    background_identity := Q.background_identity
    reference_covered := Q.reference_covered
    actual_jet := fun x hx => (Q.actual_jet x hx).trans
      (congrArg (fun r : ℝ => (r : ℂ)) (hAgreement x (Q.chart_domain hx))).symm
    regular := Q.regular
    comparisons := Q.comparisons
    states := Q.states
    logarithm_frame := Q.logarithm_frame
    backgroundAtlas_frame := Q.backgroundAtlas_frame
    realLift_frame := Q.realLift_frame
    ordinaryDomain_frame := Q.ordinaryDomain_frame
    freeDomain_frame := Q.freeDomain_frame
    coverageBox := Q.coverageBox
    coverageBox_open := Q.coverageBox_open
    coverageBox_germ := Q.coverageBox_germ
    plan_coverageBox := Q.plan_coverageBox
    family_coverage := Q.family_coverage
    coverage := Q.coverage
    coverage_chart := Q.coverage_chart
    plan_keeps := Q.plan_keeps
    plan_fits := Q.plan_fits
    plan_items := Q.plan_items
    plan_held := Q.plan_held
    plan_joinControls := Q.plan_joinControls
    planned_keeps := fun R ι A h hr E => Q.planned_keeps R ι A h hr (fun i => (E i).traceOriginal Q.core f hf)
    growthBound := Q.growthBound
    growthBound_sameShape := Q.growthBound_sameShape
    chart_bounds := ?_
    growthJetOrder := Q.growthJetOrder
    growthJetOrder_le_plan := Q.growthJetOrder_le_plan
    growthSideWeight := Q.growthSideWeight
    growthSideWeight_le_plan := Q.growthSideWeight_le_plan
    columnStructure := ?_
    growth := ?_ }
  · intro R ι T hT hrooms Ev hbg
    obtain ⟨Ev', ⟨B⟩, hlift, hgood⟩ := Q.chart_bounds R ι T hT hrooms
      (fun i => (Ev i).traceOriginal Q.core f hf) hbg
    exact ⟨fun i => (Ev' i).traceFunction Q.core f hf,
      ⟨B.traceFunction Q.core f hf⟩, hlift, hgood⟩
  · intro R O hO ι T hT hrooms Ev hbg
    rcases Q.columnStructure R O hO ι T hT hrooms
      (fun i => (Ev i).traceOriginal Q.core f hf) hbg with
      ⟨Ev', hlift, hgood, B, hcross, hcut, hsafe⟩ | ⟨σ, hσ, S, h⟩
    · exact Or.inl ⟨fun i => (Ev' i).traceFunction Q.core f hf, hlift, hgood,
        B.traceFunction Q.core f hf, traceCrossControl Q.core f hf B hcross,
        (fun s => (sourceMechanism_trace_indices Q.core f hf
          (s.traceOriginal Q.core f hf).term.mechanism).2.trans (hcut (s.traceOriginal Q.core f hf))),
        fun i u hu hr => (hsafe i u hu hr).traceFunction Q.core f hf⟩
    · refine Or.inr ⟨σ, hσ, S, fun δ hδ hδ' => ?_⟩
      obtain ⟨Ev', hlift, hgood, B, hcross, hcut, hsafe⟩ := h δ hδ hδ'
      exact ⟨fun i => (Ev' i).traceFunction Q.core f hf, hlift, hgood,
        B.traceFunction Q.core f hf, traceCrossControl Q.core f hf B hcross,
        (fun s => (sourceMechanism_trace_indices Q.core f hf
          (s.traceOriginal Q.core f hf).term.mechanism).2.trans (hcut (s.traceOriginal Q.core f hf))),
        fun i u hu hr hs => (hsafe i u hu hr hs).traceFunction Q.core f hf⟩
  · intro R ι Tf Ev L hq hw hbox hrooms hbg hL cover
    exact (Q.growth R ι Tf (fun i => (Ev i).traceOriginal Q.core f hf) L hq hw hbox hrooms hbg hL cover
      ).traceFunction Q.core f hf

private theorem traceCohort (J : FlagRawJet A0 word0 array E) (hm : 0 < m)
    (P : ∀ R : PacketRequest m n k b, PlannedPacketRequest (J.toCore hm) R)
    (g : PacketRequest m n k b → ℝ)
    (A1 : PrimitiveFlagMap model1 D) (word1 : List (Fin a))
    (hAgreement : PrimitiveJetAgreement A0 word0 A1 word1)
    (h : ChartCohortPlannedResponses J hm P g) :
    ChartCohortPlannedResponses (J.reidentifyPrimitive A1 word1 hAgreement) hm
      (fun R => J.reidentifyPrimitivePlan A1 word1 hAgreement hm (P R)) g := by
  let f := fun x => (independentJet word1 K1.transfer (A1.arguments x) : ℂ)
  have hf : EqOn f (J.toCore hm).realFunction (J.toCore hm).realDomain := by
    intro x hx
    exact congrArg (fun r : ℝ => (r : ℂ))
      (hAgreement x (flagRealDomain_subset E J.freeDomain_inside hx))
  intro β member R ι T hT hrooms seed H hH hcover hmember
  obtain ⟨resp, window, htr, hbg, hgr, hr, ⟨seed₀, hre⟩, hmem, hready, hkeep⟩ := h β member R ι T hT hrooms
    (fun i => (seed i).traceOriginal (J.toCore hm) f hf) H hH hcover hmember
  refine ⟨resp.traceFunction (J.toCore hm) f hf, window, htr, hbg,
    fun L hL => (hgr L hL).traceFunction (J.toCore hm) f hf, hr,
    ⟨fun i => (seed₀ i).traceFunction (J.toCore hm) f hf, fun i => ?_⟩, hmem, hready, hkeep⟩
  exact {
    lift := (hre i).lift
    domain := (hre i).domain
    raw_jet := (hre i).raw_jet
    background_jet := (hre i).background_jet
    backgroundRaw_domain := (hre i).backgroundRaw_domain
    backgroundRaw_jet := (hre i).backgroundRaw_jet
    cutoff_domain := (hre i).cutoff_domain
    cutoff_jet := (hre i).cutoff_jet
    cutoff_overlap := (hre i).cutoff_overlap }

private theorem traceCohortCongr
    {A1 : PrimitiveFlagMap model1 D} {word1 : List (Fin a)}
    {J0 J1 : FlagRawJet A1 word1 array E} {hm0 hm1 : 0 < m}
    {P0 : ∀ R : PacketRequest m n k b, PlannedPacketRequest (J0.toCore hm0) R}
    {P1 : ∀ R : PacketRequest m n k b, PlannedPacketRequest (J1.toCore hm1) R}
    {g0 g1 : PacketRequest m n k b → ℝ}
    (hj : J0 = J1) (hp : HEq P0 P1) (hg : g0 = g1)
    (h : ChartCohortPlannedResponses J0 hm0 P0 g0) :
    ChartCohortPlannedResponses J1 hm1 P1 g1 := by
  subst J1
  have hp' := eq_of_heq hp
  subst P1
  subst g1
  exact h

end

section
variable {a m n k : ℕ} {K0 K1 : ScalarKernel a}
    {model0 : PrimitiveCertificate K0} {model1 : PrimitiveCertificate K1}
    {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
    {A0 : PrimitiveFlagMap model0 D} {word0 : List (Fin a)}
    {array : PairedArray m n b} {E : FlagChartExtension D} {V : Set (Space k)}

private theorem traceSource {Q : ChartFramePacket A0 word0 E V}
    (A1 : PrimitiveFlagMap model1 D) (word1 : List (Fin a))
    (hAgreement : PrimitiveJetAgreement A0 word0 A1 word1)
    (h : ChartFrameCohortSource Q array) :
    ChartFrameCohortSource (tracePacket Q A1 word1 hAgreement) array := by
  obtain ⟨Y, hc, hp, hr, hg, hq, hw, hretag, hs⟩ := h
  let c := Y.reidentifyPrimitiveData A1 word1 hAgreement
  let Y1 := c.dispersal
  let f := fun x => (independentJet word1 K1.transfer (A1.arguments x) : ℂ)
  have hfQ : EqOn f Q.core.realFunction Q.core.realDomain := by
    intro x hx
    exact (congrArg (fun r : ℝ => (r : ℂ)) (hAgreement x (Q.chart_domain hx))).trans
      ((Q.actual_jet x hx).symm.trans (Q.core.realFunction_identity x hx))
  have hfY : EqOn f Y.core.realFunction Y.core.realDomain := by
    intro x hx
    exact congrArg (fun r : ℝ => (r : ℂ))
      (hAgreement x (flagRealDomain_subset E Y.freeDomain_inside hx))
  have hYcore : Y1.core = Y.core.traceFunction f hfY := by
    change Y1.toFlagRawJet.toCore Y1.nodes_pos = _
    rw [show Y1.toFlagRawJet = Y.toFlagRawJet.reidentifyPrimitive A1 word1 hAgreement from c.jet]
    rfl
  have hYplan : HEq Y1.plan (fun R => (Y.plan R).traceFunction Y.core f hfY) :=
    tracePlansHEq hYcore _ _ c.plan
  refine ⟨Y1, (traceCoreEq hc f hfQ hfY).trans hYcore.symm,
    (traceMappedPlansHEq hc Q.data.plan Y.plan hp f hfQ hfY).trans hYplan.symm,
    hr.trans (traceRoomsHEq E _ _ (funext c.working).symm),
    hg.trans c.growthBound.symm, hq.trans c.growthJetOrder.symm,
    hw.trans c.growthSideWeight.symm, ?_, ?_⟩
  · rw [show Y1.toFlagRawJet = Y.toFlagRawJet.reidentifyPrimitive A1 word1 hAgreement from c.jet]
    exact hretag
  · exact traceCohortCongr c.jet.symm hYplan.symm c.growthBound.symm
      (traceCohort Y.toFlagRawJet Y.nodes_pos Y.plan Y.growthBound A1 word1 hAgreement hs)

end

/- For each allowed restriction, retain its actual source, copy its primitive
identification and whole plan, and select the complete datum of that
identified source. The same shrink and free room identify the new trace. -/
/-- Full traces of the original plan give full traces of its actual primitive
identification, before choosing any restricted chart or free room.
Source: 03-separation.tex:91–112; 04-calculus.tex:95–122;
10-terminal.tex:1031–1043. -/
theorem ChartDispersal.reidentifyPrimitive_cohortPlanTrace
    {a m n k : ℕ} {K0 K1 : ScalarKernel a}
    {model0 : PrimitiveCertificate K0} {model1 : PrimitiveCertificate K1}
    {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
    {A0 : PrimitiveFlagMap model0 D} {word0 : List (Fin a)}
    {array : PairedArray m n b} {E : FlagChartExtension D}
    (X : ChartDispersal A0 word0 array E)
    (A1 : PrimitiveFlagMap model1 D) (word1 : List (Fin a))
    (hAgreement : PrimitiveJetAgreement A0 word0 A1 word1)
    (hsource : ChartFramedWithCohortPlanTrace X) :
    ChartFramedWithCohortPlanTrace (X.reidentifyPrimitive A1 word1 hAgreement) := by
  let c := X.reidentifyPrimitiveData A1 word1 hAgreement
  let X1 := X.reidentifyPrimitive A1 word1 hAgreement
  intro E' hE' V hVopen hV hVref
  have hV0 : V ⊆ X.freeDomain := by
    rwa [show X1.freeDomain = X.freeDomain from c.freeDomain] at hV
  obtain ⟨Q, ha, ht, hl, hu, ⟨tr⟩⟩ := hsource E' hE' V hVopen hV0 hVref
  let S0 := tr.shrink
  let S1 : X1.toFlagRawJet.ChartShrink E' := {
    inside := S0.inside
    free := S0.free
    free_open := S0.free_open
    free_subset := by rw [show X1.freeDomain = X.freeDomain from c.freeDomain]; exact S0.free_subset
    free_reference := S0.free_reference }
  obtain ⟨Y, hjetY, hplanY, hsourceY, hretagY, W, hcoreY, _⟩ := tr.selectedDatum
  let cy := Y.reidentifyPrimitiveData A1 word1 hAgreement
  let Y1 := cy.dispersal
  let f := fun x => (independentJet word1 K1.transfer (A1.arguments x) : ℂ)
  have hfY : EqOn f Y.core.realFunction Y.core.realDomain := by
    intro x hx
    exact congrArg (fun r : ℝ => (r : ℂ))
      (hAgreement x (flagRealDomain_subset E' Y.freeDomain_inside hx))
  have hfS : EqOn f (S0.jet.toCore X.nodes_pos).realFunction
      (S0.jet.toCore X.nodes_pos).realDomain := by
    intro x hx
    exact congrArg (fun r : ℝ => (r : ℂ))
      (hAgreement x (flagRealDomain_subset E' S0.jet.freeDomain_inside hx))
  have hYcore : Y1.core = Y.core.traceFunction f hfY := by
    change Y1.toFlagRawJet.toCore Y1.nodes_pos = _
    rw [show Y1.toFlagRawJet = Y.toFlagRawJet.reidentifyPrimitive A1 word1 hAgreement from cy.jet]
    rfl
  have hYplan : HEq Y1.plan (fun R => (Y.plan R).traceFunction Y.core f hfY) :=
    tracePlansHEq hYcore _ _ cy.plan
  have hc := c.restriction_core S0 S1 rfl
  have hp := tracePlansHEq hc (X1.restrictPlan S1)
    (fun R => S0.jet.reidentifyPrimitivePlan A1 word1 hAgreement X.nodes_pos (X.restrictPlan S0 R))
    (c.restriction_plan S0 S1 rfl)
  have hY1plan : HEq Y1.plan (X1.restrictPlan S1) :=
    hYplan.trans ((traceMappedPlansHEq (hcoreY.symm.trans tr.core) Y.plan
      (X.restrictPlan S0) hplanY f hfY hfS).trans hp.symm)
  have hJ1 : S1.jet = S0.jet.reidentifyPrimitive A1 word1 hAgreement := by
    have transport : ∀ (J1 : FlagRawJet A1 word1 array E) (S' : J1.ChartShrink E'),
        J1 = X.toFlagRawJet.reidentifyPrimitive A1 word1 hAgreement →
        S'.free = S0.free →
        S'.jet = S0.jet.reidentifyPrimitive A1 word1 hAgreement := by
      intro J1 S' hj hfree
      subst J1
      rcases S0 with ⟨_, _, _, _, _⟩
      rcases S' with ⟨_, _, _, _, _⟩
      cases hfree
      rfl
    exact transport X1.toFlagRawJet S1 c.jet rfl
  have hY1jet : Y1.toFlagRawJet = S1.jet :=
    cy.jet.trans ((congrArg (fun J : FlagRawJet A0 word0 array E' =>
      J.reidentifyPrimitive A1 word1 hAgreement) hjetY).trans hJ1.symm)
  have hsource1 : ChartCohortPlannedResponses Y1.toFlagRawJet Y1.nodes_pos Y1.plan Y1.growthBound :=
    traceCohortCongr cy.jet.symm hYplan.symm cy.growthBound.symm
      (traceCohort Y.toFlagRawJet Y.nodes_pos Y.plan Y.growthBound A1 word1 hAgreement hsourceY)
  have hretag1 : ∀ sign α (r : (Y1.toFlagRawJet.raw sign α).Representative)
      (t : FlagLift F) x, x ∈ (Y1.toFlagRawJet.raw sign α).domain r →
        ∃ s, (Y1.toFlagRawJet.raw sign α).tag s = t ∧
          x ∈ (Y1.toFlagRawJet.raw sign α).domain s := by
    rw [show Y1.toFlagRawJet = Y.toFlagRawJet.reidentifyPrimitive A1 word1 hAgreement from cy.jet]
    exact hretagY
  have hfree1 : Y1.freeDomain = V :=
    cy.freeDomain.trans ((congrArg (fun J : FlagRawJet A0 word0 array E' => J.freeDomain)
      hjetY).trans tr.free)
  obtain ⟨Q1, hc1, hp1, hr1, ha1, ht1, hl1, hu1, hg1, hq1, hw1,
      _, _, _, _, W1, hd1⟩ := Y1.exists_chartFramePacket_with_growthSource_and_completeSourceRetention
  rw [← hfree1]
  refine ⟨Q1, ha1, ht1, hl1, hu1, ⟨{
    shrink := S1
    free := tr.free.trans hfree1.symm
    source := ⟨Y1, hc1, hp1, hr1, hg1, hq1, hw1, hretag1, hsource1⟩
    core := ?_
    plan := hp1.trans hY1plan
    selectedDatum := ⟨Y1, hY1jet, hY1plan, hsource1, hretag1, W1, hc1, hd1⟩ }⟩⟩
  rw [hc1]
  change Y1.toFlagRawJet.toCore Y1.nodes_pos = S1.jet.toCore X1.nodes_pos
  simp only [hY1jet]

end Hilbert16.OneRateLayers
