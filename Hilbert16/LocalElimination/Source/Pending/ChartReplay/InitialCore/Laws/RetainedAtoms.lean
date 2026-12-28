import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.RetargetedSourceEvaluations
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.ChartData.RetainedTerminalEvaluation
import Hilbert16.LocalElimination.Source.Pending.ChartReplay.InitialCore.Laws.RetainedEvaluation
import Hilbert16.TerminalAtlas.InitialChartCore
import Hilbert16.TerminalAtlas.Pending.InitialChartData.CanonicalEvaluation
/-! # The constant atlas at the original atom determinations -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.LocalElimination

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers Hilbert16.TerminalAtlas
open Hilbert16.TerminalAtlas.InitialChartData Hilbert16.InversePackets.DatumEstimates
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : RealFlagCoordinates F n b} {hm : 0 < m} {E : FlagChartExtension C}
  {R Q : PacketRequest m n k b} {T : PacketTest F n b R} {U : PacketTest F n b Q}

local notation "Core" => initialChartCore C hm E C.freeDomain C.free_open Set.Subset.rfl

/-- The angular band whose tag determines a nonterminal atom.
Source: 03-separation.tex:106–109; 04-calculus.tex:90–109,141–173. -/
def initialChartAtomUsesBand (a : PacketAtom Core) (sign : Bool) (j : Fin m) : Prop :=
  match a with
  | .raw s α | .backgroundRaw _ s α => s = sign ∧ α.1.val = j.val
  | .background s k _ | .logarithm s k _ => s = sign ∧ k = j
  | .cutoff c => Empty.elim c

private theorem atomLift_of_band_terminal_eq (old : PacketEvaluation Core T)
    (next : PacketEvaluation Core U) (terminal : next.terminalLift = old.terminalLift)
    (a : PacketAtom Core)
    (band : ∀ sign j, initialChartAtomUsesBand a sign j →
      next.lift sign j = old.lift sign j) :
    (a.evaluation next).lift = (a.evaluation old).lift := by
  have byLabel (α : PacketLabel m) :
      (∃ j : Fin m, ∃ ν : Space j.val, α = ⟨j.castSucc, ν⟩) ∨
        ∃ ν : Space m, α = PacketLabel.leaf m ν := by
    obtain ⟨d, ν⟩ := α
    refine Fin.lastCases (fun ν => Or.inr ⟨ν, rfl⟩)
      (fun j ν => Or.inl ⟨j, ν, rfl⟩) d ν
  have terminalTag (sign : Bool) := congrFun terminal sign
  cases a with
  | raw sign α =>
    rcases byLabel α with ⟨j, ν, rfl⟩ | ⟨ν, rfl⟩
    · exact (next.raw_lift sign j ν).trans
        ((band sign j ⟨rfl, rfl⟩).trans (old.raw_lift sign j ν).symm)
    · exact (next.raw_terminal_lift sign ν).trans
        ((terminalTag sign).trans (old.raw_terminal_lift sign ν).symm)
  | backgroundRaw l sign α =>
    rcases byLabel α with ⟨j, ν, rfl⟩ | ⟨ν, rfl⟩
    · exact (next.backgroundRaw_lift l sign j ν).trans
        ((band sign j ⟨rfl, rfl⟩).trans (old.backgroundRaw_lift l sign j ν).symm)
    · exact (next.backgroundRaw_terminal_lift l sign ν).trans
        ((terminalTag sign).trans (old.backgroundRaw_terminal_lift l sign ν).symm)
  | background sign j l =>
    exact (next.background_lift sign j l).trans
      ((band sign j ⟨rfl, rfl⟩).trans (old.background_lift sign j l).symm)
  | logarithm sign j l =>
    exact (next.logarithm_lift sign j l).trans
      ((band sign j ⟨rfl, rfl⟩).trans (old.logarithm_lift sign j l).symm)
  | cutoff c => exact Empty.elim c

/-- The fixed chart atlas supplies full evaluations at the old band and
terminal tags. At a matched input, the listed atoms are covered once the
corresponding background and logarithm bands still contain the sample.
Source: 03-separation.tex:106–109; 04-calculus.tex:93–122,223–241,663–694. -/
theorem initialChart_evaluation_retaining_atoms
    (old : PacketEvaluation Core T) (seed : PacketFlagEvaluation Core U)
    (chart : Q.ordinary.larger ⊆ E.domain) (atoms : List (PacketAtom Core))
    (band : ∀ a, a ∈ atoms → ∀ sign j, initialChartAtomUsesBand a sign j →
      seed.lift sign j = old.lift sign j)
    (point : ℂ)
    (sample : U.input point = T.input point)
    (ordinary : point ∈ U.ordinary.domain ∧ U.ordinary.value point ∈ E.domain)
    (background : ∀ sign j l, PacketAtom.background sign j l ∈ atoms →
      point ∈ (U.geometry.room sign j).domain)
    (logarithm : ∀ sign j l, PacketAtom.logarithm sign j l ∈ atoms →
      point ∈ (U.geometry.room sign j).domain) :
    ∃ ev : PacketEvaluation Core U, ev.lift = seed.lift ∧
      ev.terminalLift = old.terminalLift ∧
      (∀ a, a ∈ atoms → point ∈ a.domain ev) ∧
      (∀ a, a ∈ atoms → (a.evaluation ev).lift = (a.evaluation old).lift) ∧
      ∀ a, a ∈ atoms →
        ∀ (r : RepresentativeAt a.function ((a.evaluation old).lift) (T.input point))
          (r' : RepresentativeAt a.function ((a.evaluation ev).lift) (U.input point)),
          a.function.value r.representative =ᶠ[𝓝 (T.input point)]
            a.function.value r'.representative := by
  let base := canonicalEvaluation U chart seed
  obtain ⟨v⟩ := packetEvaluation_retaining_terminalLifts old base
    (fun sign _ _ => ⟨old.terminalLift sign, rfl, rfl, rfl⟩)
    (fun _ sign _ _ => ⟨old.terminalLift sign, rfl, rfl, rfl⟩)
  have hband : v.evaluation.lift = seed.lift := v.band_lifts
  have tags (a : PacketAtom Core) (ha : a ∈ atoms) :=
    atomLift_of_band_terminal_eq old v.evaluation v.terminal_lifts a
      (fun sign j owns => (congrFun (congrFun hband sign) j).trans (band a ha sign j owns))
  refine ⟨v.evaluation, hband, v.terminal_lifts, ?_, tags, ?_⟩
  · intro a ha
    cases a with
    | raw sign α =>
      change point ∈ v.evaluation.domain sign α
      rw [v.raw_domains]
      exact mem_univ _
    | backgroundRaw l sign α =>
      change point ∈ v.evaluation.backgroundRawDomain l sign α
      rw [v.background_domains]
      exact ordinary
    | background sign j l =>
      exact background sign j l ha
    | logarithm sign j l =>
      exact logarithm sign j l ha
    | cutoff c => exact Empty.elim c
  · intro a ha r r'
    have htag : a.function.tag r'.representative = (a.evaluation old).lift :=
      r'.same_lift.trans (tags a ha)
    have contains : T.input point ∈ a.function.domain r'.representative :=
      sample ▸ r'.contains
    exact Hilbert16.Blueprint.RepresentativeAt.same_germ r ⟨r'.representative, contains, htag⟩

#print axioms initialChart_evaluation_retaining_atoms

end Hilbert16.LocalElimination
