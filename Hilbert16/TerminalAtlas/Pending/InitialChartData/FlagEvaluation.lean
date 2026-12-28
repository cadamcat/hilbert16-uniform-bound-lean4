import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.PathSupply.ChartContextData
import Hilbert16.OneRateLayers.PathSupply.ChartDomain
import Hilbert16.OneRateLayers.PathSupply.ChartLogs
import Hilbert16.TerminalAtlas.InitialChartCore
import Hilbert16.TerminalAtlas.Pending.InitialChartData.RawEvaluation
/-! # The constant chart core on a selected chart path -/

noncomputable section

namespace Hilbert16.TerminalAtlas

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open Hilbert16.OneRateLayers.PathSupply
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : RealFlagCoordinates F n b} {hm : 0 < m} {E : FlagChartExtension C}
  {V : Set (Space k)} {hV : IsOpen V} {hVsub : V ⊆ C.freeDomain}

/-- Evaluate the fixed background and logarithm atlases at the band lifts
of a selected chart path. -/
def initialChartFlagEvaluation {R : PacketRequest m n k b} (T : PacketTest F n b R)
    (hchart : R.ordinary.larger ⊆ E.domain) {U : Set ℂ} (hU : IsOpen U)
    (hf : AnalyticOnNhd ℂ T.ordinary.value U)
    (hsmall : ∀ z ∈ T.path.domain,
      T.path.freeLog z (pathSmallestFree T.path) = Complex.exp z)
    (hdet : ∀ sign j, T.geometry.determination sign j =
      chartDetermination E T.path T.ordinary.value U hU hf)
    (hlog : ∀ sign j z, z ∈ (T.geometry.room sign j).domain →
      ChartLogRegion T.path j z) :
    PacketFlagEvaluation (initialChartCore C hm E V hV hVsub) T := by
  have hord : ∀ z, complexOrdinaryPart (T.input z) = T.ordinary.value z := by
    intro z
    funext j
    simp [complexOrdinaryPart, PacketTest.input]
  have hroom : ∀ sign j z, z ∈ (T.geometry.room sign j).domain →
      z ∈ chartDomain E T.path T.ordinary.value U := by
    intro sign j z hz
    have h := T.geometry.domain_inside sign j hz
    rw [hdet] at h
    exact h
  have hlogarithms : ∀ sign j z, z ∈ (T.geometry.room sign j).domain →
      T.input z ∈ flagLogDomain E (flagBandLift T.path j) ∧
        ∀ l, flagLogarithms E (flagBandLift T.path j) (T.input z) l =
          (T.geometry.determination sign j).logarithm l z := by
    intro sign j z hz
    rw [hdet]
    exact flagLogarithms_chartInput E T.path T.ordinary.value hU hf hsmall
      (hroom sign j z hz) (hlog sign j z hz)
  refine
    { lift := fun _ j => flagBandLift T.path j
      root_lifts := rfl
      background := fun sign j l =>
        { lift := flagBandLift T.path j
          jet := fun word z => complexIndependentJet word
            ((flagBackgroundRaw E l ⟨j.castSucc, 0⟩).value (flagBandLift T.path j)) (T.input z)
          locally_represented := fun z _ =>
            ⟨univ, flagBandLift T.path j, isOpen_univ, mem_univ _, rfl,
              fun w hw => ⟨by
                change complexOrdinaryPart (T.input w) ∈ E.domain
                rw [hord]
                exact hchart (T.room_ordinary_range hw.2).2,
                fun _ => rfl⟩⟩ }
      logarithm := fun sign j l =>
        { lift := flagBandLift T.path j
          jet := fun word z => complexIndependentJet word
            ((flagLogarithm E l).value (flagBandLift T.path j)) (T.input z)
          locally_represented := fun z _ =>
            ⟨univ, flagBandLift T.path j, isOpen_univ, mem_univ _, rfl,
              fun w hw => ⟨(hlogarithms sign j w hw.2).1, fun _ => rfl⟩⟩ }
      background_lift := fun _ _ _ => rfl
      logarithm_lift := fun _ _ _ => rfl
      background_identity := ?_
      logarithm_identity := fun sign j l z hz => (hlogarithms sign j z hz).2 l
      cutoffDomain := fun c => Empty.elim c
      cutoff := fun c => Empty.elim c }
  intro sign j l z hz
  change (flagBackgroundRaw E l ⟨j.castSucc, 0⟩).value (flagBandLift T.path j) (T.input z) = _
  rw [FlagRawJet.flagBackgroundRaw_zero, hord, hdet]
  rfl

/-- Both the constant raws and the chart atoms evaluate on the same selected
path, with the original band determinations retained. -/
def initialChartPathEvaluation {R : PacketRequest m n k b} (T : PacketTest F n b R)
    (hchart : R.ordinary.larger ⊆ E.domain) {U : Set ℂ} (hU : IsOpen U)
    (hf : AnalyticOnNhd ℂ T.ordinary.value U)
    (hsmall : ∀ z ∈ T.path.domain,
      T.path.freeLog z (pathSmallestFree T.path) = Complex.exp z)
    (hdet : ∀ sign j, T.geometry.determination sign j =
      chartDetermination E T.path T.ordinary.value U hU hf)
    (hlog : ∀ sign j z, z ∈ (T.geometry.room sign j).domain →
      ChartLogRegion T.path j z) :
    PacketEvaluation (initialChartCore C hm E V hV hVsub) T :=
  let seed := initialChartFlagEvaluation T hchart hU hf hsmall hdet hlog
  seed.extend (initialChartRetainedRawEvaluation T hchart seed)

end Hilbert16.TerminalAtlas
