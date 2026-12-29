import Hilbert16.TerminalAtlas.Pending.InitialChartData.CanonicalEvaluation
import Hilbert16.Blueprint.FlagCalculus.AffineSourceJets
import Hilbert16.TerminalAtlas.Pending.InitialChartData.BackgroundJetBounds
import Hilbert16.TerminalAtlas.Pending.InitialChartData.JetGrowth
import Hilbert16.PacketCalculus.CoveredSourceDomain
/-! # Request-level bounds for the actual constant chart sources -/

noncomputable section

namespace Hilbert16.TerminalAtlas.InitialChartData

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : RealFlagCoordinates F n b} {hm : 0 < m} {E : FlagChartExtension C}
  {V : Set (Space k)} {hV : IsOpen V} {hVsub : V ⊆ C.freeDomain}

/-- The fixed compact chart cap gives a bound chosen solely from the original
finite derivative request, independently of every later room or family. -/
def requestJetBound (E : FlagChartExtension C) (L : PacketRequest m n k b) : ℝ :=
  (exists_compact_background_jet_bound E (initialChartClosedCap_compact E)
    (initialChartClosedCap_subset E) L.derivatives).choose

theorem requestJetBound_one_le (E : FlagChartExtension C) (L : PacketRequest m n k b) :
    1 ≤ requestJetBound E L :=
  (exists_compact_background_jet_bound E (initialChartClosedCap_compact E)
    (initialChartClosedCap_subset E) L.derivatives).choose_spec.1

theorem requestJetBound_bound (E : FlagChartExtension C) (L : PacketRequest m n k b)
    (l : Fin m) (word : List (ComplexDerivativeSlot (n + k))) (hw : word ∈ L.derivatives)
    (x : ComplexSpace (n + k)) (hx : complexOrdinaryPart x ∈ initialChartClosedCap E) :
    ‖complexIndependentJet word (fun y => E.background (complexOrdinaryPart y) l) x‖ ≤
      requestJetBound E L :=
  (exists_compact_background_jet_bound E (initialChartClosedCap_compact E)
    (initialChartClosedCap_subset E) L.derivatives).choose_spec.2 l word hw x hx

/-- Every actual evaluation of a main raw has its unit jet bound on its own
domain, regardless of how its jets were chosen outside that domain. -/
theorem actualRawJet_bound {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (Ev : PacketEvaluation (initialChartCore C hm E V hV hVsub) T)
    (sign : Bool) (α : PacketLabel m) (word : List (ComplexDerivativeSlot (n + k)))
    {z : ℂ} (hz : z ∈ Ev.domain sign α) : ‖(Ev.raw sign α).jet word z‖ ≤ 1 := by
  classical
  rw [(Ev.raw sign α).originalSourceJets
    (fun _ => if α.2 = 0 then (1 : ℂ) else 0) (by intros; rfl) hz word,
    complexIndependentJet_const_eq]
  by_cases hw : word = [] <;> by_cases hα : α.2 = 0 <;> simp [hw, hα]

/-- The same request-level constant bounds any actual background raw on its
own source domain whose ordinary input lies in the common compact cap. -/
theorem actualBackgroundRawJet_bound {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (Ev : PacketEvaluation (initialChartCore C hm E V hV hVsub) T)
    (L : PacketRequest m n k b) (l : Fin m) (sign : Bool) (α : PacketLabel m)
    (word : List (ComplexDerivativeSlot (n + k))) (hw : word ∈ L.derivatives)
    {z : ℂ} (hz : z ∈ Ev.backgroundRawDomain l sign α)
    (hcap : complexOrdinaryPart (T.input z) ∈ initialChartClosedCap E) :
    ‖(Ev.backgroundRaw l sign α).jet word z‖ ≤ requestJetBound E L := by
  classical
  rw [(Ev.backgroundRaw l sign α).originalSourceJets
    (fun x => if α.2 = 0 then E.background (complexOrdinaryPart x) l else 0)
    (by intros; rfl) hz word]
  by_cases hα : α.2 = 0
  · simp only [hα, ite_true]
    exact requestJetBound_bound E L l word hw (T.input z) hcap
  · simp only [hα, ite_false]
    change ‖complexIndependentJet word (0 : ComplexSpace (n + k) → ℂ) (T.input z)‖ ≤ _
    rw [complexIndependentJet_zero]
    simpa using zero_le_one.trans (requestJetBound_one_le E L)

/-- The growth constant depends only on the chart and the original finite
request, and will be used on all its subsequent refinements. -/
def requestGrowthBound (E : FlagChartExtension C) (L : PacketRequest m n k b) : ℝ :=
  jetGrowthConstant (requestJetBound E L)

end Hilbert16.TerminalAtlas.InitialChartData
