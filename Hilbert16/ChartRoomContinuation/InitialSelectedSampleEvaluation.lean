import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.ChartRoomContinuation.InitialSampleAtomGerms
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.ChartData.LeftCompleteReferences
import Hilbert16.OneRateLayers.PathSupply.ChartContextData
import Hilbert16.OneRateLayers.PathSupply.ChartLogs
import Hilbert16.OneRateLayers.PathSupply.ChartRooms
import Hilbert16.TerminalAtlas.InitialChartCore
import Hilbert16.TerminalAtlas.Pending.InitialChartData.FlagEvaluation
/-! # Evaluation of the initial chart atoms on selected packet tests -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Filter Set Hilbert16.Blueprint Hilbert16.OneRateLayers Hilbert16.TerminalAtlas
  Hilbert16.OneRateLayers.PathSupply Hilbert16.InversePackets.DatumEstimates
open scoped Topology

/-- A selected chart packet whose angular rooms retain the sample admits the
same initial-chart atoms at that sample. The canonical evaluation uses its
band lifts, and representatives over the common input give the original
germs. Source: `04-calculus.tex:141–158,223–241,663–694,795–817`. -/
theorem initialSelectedSample_evaluation
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : RealFlagCoordinates F n b}
    (E : FlagChartExtension C) (hm : 0 < m)
    {R₀ R : PacketRequest m n k b} {T : PacketTest F n b R₀} (U : PacketTest F n b R)
    (chart : R.ordinary.larger ⊆ E.domain) (rooms : ChartTestRooms E U)
    (rules : FollowsFreeRules U.path)
    (determination : ∀ sign j, U.geometry.determination sign j =
      chartDetermination E U.path U.ordinary.value U.ordinary.domain
        U.ordinary.domain_open U.ordinary.holomorphic)
    (error : ∀ u, U.geometry.commonStart < u → U.geometry.error.value u ≤ 1 / 100)
    (rate : ∀ j u, U.geometry.commonStart < u → 4 < U.path.rate j u)
    {z : ℂ} (someRoom : ∃ sign j, z ∈ (T.geometry.room sign j).domain)
    (retained : ∀ sign j, z ∈ (T.geometry.room sign j).domain → z ∈ (U.geometry.room sign j).domain)
    (input : T.input z = U.input z) (free : T.path.freeLog z = U.path.freeLog z) :
    let Core := initialChartCore C hm E C.freeDomain C.free_open Set.Subset.rfl
    ∀ old : PacketEvaluation Core T, ∃ next : PacketEvaluation Core U,
      next.lift = (fun _ j => flagBandLift U.path j) ∧
      ∀ a : PacketAtom Core, z ∈ a.domain old →
        z ∈ a.domain next ∧
        ∀ (r : RepresentativeAt a.function ((a.evaluation old).lift) (T.input z))
          (s : RepresentativeAt a.function ((a.evaluation next).lift) (U.input z)),
          a.function.value r.representative =ᶠ[𝓝 (T.input z)] a.function.value s.representative := by
  intro Core old
  obtain ⟨l, hl, formula⟩ := followsFreeRules_smallest_global U.path rules
  have smallest : pathSmallestFree U.path = l :=
    F.freeNode.injective ((freeNode_pathSmallestFree U.path).trans hl.symm)
  have small : ∀ w ∈ U.path.domain, U.path.freeLog w (pathSmallestFree U.path) = Complex.exp w := by
    intro w _
    rw [smallest, formula]
  have logs (sign : Bool) (j : Fin m) (w : ℂ) (hw : w ∈ (U.geometry.room sign j).domain) :
      ChartLogRegion U.path j w := by
    have past := (U.geometry.common_start sign j).symm.trans_lt hw.1
    exact chartRooms_logRegion_of U.geometry determination
      (fun s i hi u hu => rooms.2.2.2 s i hi u ((U.geometry.common_start s i).trans_lt hu))
      U.geometry.commonStart (fun u hu => ⟨⟨(error u hu).trans_lt (by norm_num),
        fun i => (rate i u hu).le⟩, hu⟩) sign j w hw past
  let next : PacketEvaluation Core U := initialChartPathEvaluation (V := C.freeDomain) (hm := hm)
    (hV := C.free_open) (hVsub := Set.Subset.rfl) U chart U.ordinary.domain_open
      U.ordinary.holomorphic small determination logs
  obtain ⟨sign, j, hz⟩ := someRoom
  have ordinary := U.room_ordinary_range (retained sign j hz)
  refine ⟨next, rfl, ?_⟩
  intro a oldDomain
  have newDomain : z ∈ a.domain next := by
    cases a with
    | raw => exact mem_univ _
    | backgroundRaw => exact ⟨ordinary.1, chart ordinary.2⟩
    | background sign j l => exact retained sign j oldDomain
    | logarithm sign j l => exact retained sign j oldDomain
    | cutoff c => exact Empty.elim c
  exact ⟨newDomain, initialSampleAtom_same_germ E hm old next a z oldDomain newDomain input free⟩

#print axioms initialSelectedSample_evaluation

end Hilbert16.FramePolynomial.ChartRoomAssembly
