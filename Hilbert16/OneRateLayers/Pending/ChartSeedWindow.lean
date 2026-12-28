import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.ChartResponse
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.Pending.SameFamilyPlannedFrom.CoverageCut
import Hilbert16.OneRateLayers.Pending.SameFamilyPlannedFrom.RawEvaluation
import Hilbert16.PacketCalculus.EvaluationWindow
/-! # Common windows for the representatives of a chart -/

noncomputable section

namespace Hilbert16.Blueprint

open Filter

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {R : PacketRequest m n k b} {ι : Type}

/-- Each demand names its room. Once all rooms have moved past the
coverage cut, the representatives cover each use on every working window.
Source: 03-separation.tex:91–147 and 04-calculus.tex:46–77,95–109. -/
theorem PacketEvaluation.coverAtOfRooms {C : PacketCore Tag F n b} {T : PacketTest F n b R}
    (E : PacketEvaluation C T)
    (ready : ∀ sign j z, z ∈ (T.geometry.room sign j).domain →
      E.coverageThreshold.Ready T.path z.re)
    {H : RateThreshold m} (z : ℂ) (time : T.InWindow H z.re) :
    T.CoverAt E.domain E.backgroundRawDomain z := by
  have within (s j r) (hz : z ∈ T.ownerRegion s j r) :=
    E.coverAtOfWindow (z := z) ⟨time.1, ready s j z (T.ownerRegion_subset_domain s j r hz)⟩
  refine ⟨?_, fun v hv l hl ho hz => (within _ _ _ hz).2 v hv l hl ho hz⟩
  intro s α use
  have room : ∃ s j r, z ∈ T.ownerRegion s j r := by
    rcases use with ⟨j, p, _, _, hz⟩ | ⟨v, _, _, _, _, _, hz⟩
    · exact ⟨_, _, _, hz⟩
    · exact ⟨_, _, _, hz⟩
  obtain ⟨s', j, r, hz⟩ := room
  exact (within s' j r hz).1 s α use

/-- After moving the starts past the coverage cut, the empty list suffices.
Source: 03-separation.tex:91–112 and 04-calculus.tex:46–77. -/
theorem PacketFamilyCoverage.of_rooms {C : PacketCore Tag F n b} {T : ControlledPacketTests F b R ι}
    {seed : ∀ i, PacketEvaluation C (T.test i)}
    (h : ∀ i sign j z, z ∈ ((T.test i).geometry.room sign j).domain →
      (seed i).coverageThreshold.Ready (T.test i).path z.re) :
    PacketFamilyCoverage T seed :=
  ⟨⟨[]⟩, by simp, fun i z time => (seed i).coverAtOfRooms (h i) z time⟩

/-- Coverage persists as the family retains more comparisons.
Source: 03-separation.tex:91–112 and 04-calculus.tex:46–77. -/
theorem PacketFamilyCoverage.event {C : PacketCore Tag F n b} {T : ControlledPacketTests F b R ι}
    {seed : ∀ i, PacketEvaluation C (T.test i)} (h : PacketFamilyCoverage T seed) :
    OneRateLayers.EventuallyInThreshold T (fun _ H =>
      ∀ i (z : ℂ), (T.test i).InWindow H z.re →
        (T.test i).CoverAt (seed i).domain (seed i).backgroundRawDomain z) := by
  obtain ⟨H, expr, cover⟩ := h
  refine ⟨0, H, expr, ?_⟩
  intro _ _ _ keep i z window
  exact cover i z ⟨window.1, fun e he => window.2 e (keep e he)⟩

end Hilbert16.Blueprint

namespace Hilbert16.OneRateLayers

open Hilbert16.Blueprint Filter

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {R : PacketRequest m n k b} {ι : Type}
variable {a : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {C : RealFlagCoordinates F n b} {A : PrimitiveFlagMap model C}
  {word : List (Fin a)} {array : PairedArray m n b} {E : FlagChartExtension C}

/-- Evaluate the covered representatives on the given determinations.
The family controls contain every logarithm and logarithmic gap of the
coverage threshold. Each member eventually meets it, and its individual
start need not already be past that threshold.
Source: 03-separation.tex:91–147 and 04-calculus.tex:46–77,95–158. -/
theorem exists_chartSeed_of_coverage (J : FlagRawJet A word array E) (hm : 0 < m)
    (T : ControlledPacketTests F b R ι)
    (Ev : ∀ i, PacketEvaluation (J.toCore hm) (T.test i))
    (H : RateThreshold m) (hH : ∀ e ∈ H.comparisons, ChartComparison e)
    (covered : ∀ i, ChartCovered J (T.test i) H)
    (hroom : R.ordinary.larger ⊆ E.domain)
    (hretag : ∀ sign α (r : (J.raw sign α).Representative) (t : FlagLift F) x,
      x ∈ (J.raw sign α).domain r →
        ∃ s, (J.raw sign α).tag s = t ∧ x ∈ (J.raw sign α).domain s) :
    ∃ seed : ∀ i, PacketEvaluation (J.toCore hm) (T.test i),
      (∀ i, (seed i).lift = (Ev i).lift) ∧ (∀ i, (seed i).terminalLift = (Ev i).terminalLift) ∧
      PacketFamilyCoverage T seed := by
  have expr : ∀ e ∈ H.comparisons, ∃ t ∈ T.threshold.comparisons, e.1 = t.1 := by
    intro e he
    rcases hH e he with ⟨j, hj⟩ | ⟨j, l, hjl, hgap⟩
    · obtain ⟨t, ht, eq⟩ := T.logarithm_comparisons j
      exact ⟨t, ht, hj.trans eq.symm⟩
    · obtain ⟨t, ht, eq⟩ := T.gap_comparisons j l hjl
      exact ⟨t, ht, hgap.trans eq.symm⟩
  have ready (i : ι) : ∀ᶠ u in atTop, H.Ready (T.test i).path u := by
    obtain ⟨s, _, hs, _⟩ := PlannedFrom.coverage_cut (T.test i) H hH
    exact (eventually_gt_atTop s).mono hs
  choose raw ht hbound _ using fun i =>
    PlannedFrom.rawEvaluation_exists_with_terminalLift_eventually J hm (T.test i)
      (Ev i).flag (Ev i).terminalLift H (covered i) (ready i) hroom hretag
  refine ⟨fun i => (Ev i).flag.extend (raw i), fun _ => rfl, ht, H, expr, ?_⟩
  intro i z window
  apply PacketEvaluation.coverAtOfWindow
  change (T.test i).InWindow (raw i).coverageThreshold z.re
  rw [hbound i]
  exact window

end Hilbert16.OneRateLayers
