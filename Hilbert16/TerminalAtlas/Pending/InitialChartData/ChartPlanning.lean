import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.BoundedOrdinaryRooms
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.TerminalAtlas.InitialChartCore
import Hilbert16.TerminalAtlas.Pending.InitialChartData.ChartCap
/-! # Finite plans with compact room inside the chart extension -/

noncomputable section

namespace Hilbert16.TerminalAtlas

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : RealFlagCoordinates F n b} (E : FlagChartExtension C)

private def chartRoom (R : PacketRequest m n k b) : OrdinaryRoom n b :=
  (R.ordinary.bounded_refinement_within (initialChartCap E) (initialChartCap_open E)
    (initialChartCap_contains E)).choose

private theorem chartRoom_inside (R : PacketRequest m n k b) :
    (chartRoom E R).larger ⊆ R.ordinary.smaller ∧
      (chartRoom E R).larger ⊆ E.domain := by
  have h := (R.ordinary.bounded_refinement_within (initialChartCap E)
    (initialChartCap_open E) (initialChartCap_contains E)).choose_spec
  exact ⟨h.1, h.2.1.trans ((initialChartCap_subset E).trans (initialChartClosedCap_subset E))⟩

private theorem chartRoom_cap (R : PacketRequest m n k b) :
    (chartRoom E R).larger ⊆ initialChartCap E :=
  (R.ordinary.bounded_refinement_within (initialChartCap E)
    (initialChartCap_open E) (initialChartCap_contains E)).choose_spec.2.1

private def chartRequest (R : PacketRequest m n k b) : PacketRequest m n k b :=
  { R with ordinary := chartRoom E R }

private theorem chartRequest_refines (R : PacketRequest m n k b) :
    R.Refines (chartRequest E R) := by
  have h := (chartRoom_inside E R).1
  exact ⟨subset_rfl, subset_rfl, subset_rfl, fun _ hu => hu, le_rfl,
    fun _ => le_rfl, fun _ ht => ht, subset_rfl, le_rfl, le_rfl, le_rfl,
    fun x hx => h ((chartRoom E R).closure_inside (subset_closure hx)),
    fun x hx => R.ordinary.closure_inside (subset_closure (h hx)), fun _ hu => hu⟩

variable (C) (hm : 0 < m) {V : Set (Space k)} (hV : IsOpen V)
  (hVsub : V ⊆ C.freeDomain)

private def roomAdmitted (O : OrdinaryRoom n b) : Prop :=
  O.larger ⊆ initialChartCap E ∧
    ∀ t : Space n, complexify t ∈ O.larger → t ∈ Metric.ball b E.radius

private def preparedRoom (R : PacketRequest m n k b) : OrdinaryRoom n b := by
  classical
  exact if roomAdmitted C E R.ordinary then R.ordinary else
    (buildInitialSourcePlan (initialChartCore C hm E V hV hVsub)
      (chartRequest E R)).working.ordinary

private theorem preparedRoom_admitted (R : PacketRequest m n k b) :
    roomAdmitted C E (preparedRoom C E hm hV hVsub R) := by
  classical
  unfold preparedRoom
  split_ifs with h
  · exact h
  · refine ⟨?_, ?_⟩
    · have hr := (buildInitialSourcePlan (initialChartCore C hm E V hV hVsub)
        (chartRequest E R)).ordinary_range
      exact hr.trans (fun x hx => (chartRoom_cap E R)
        ((chartRoom E R).closure_inside (subset_closure hx)))
    · exact (buildInitialSourcePlan (initialChartCore C hm E V hV hVsub)
        (chartRequest E R)).ordinary_source

/-- Prepare finite labels and truncations in a complex ordinary room whose
closure stays within the chart extension.
See 03-separation.tex:91–112 and 04-calculus.tex:34–39,46–57,73–77. -/
def initialChartFittedPlan (R : PacketRequest m n k b) :
    PlannedPacketRequest (initialChartCore C hm E V hV hVsub) R := by
  classical
  let P := (buildInitialSourcePlan (initialChartCore C hm E V hV hVsub)
    (chartRequest E R)).toPlannedPacketRequest
  refine { P with
    working := { P.working with ordinary := preparedRoom C E hm hV hVsub R }
    refines := ?_ }
  have hr := (chartRequest_refines E R).trans P.refines
  rcases hr with ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, hs, hl, h₁₄⟩
  have ho : (preparedRoom C E hm hV hVsub R).smaller ⊆ R.ordinary.smaller ∧
      (preparedRoom C E hm hV hVsub R).larger ⊆ R.ordinary.larger := by
    unfold preparedRoom
    split_ifs
    · exact ⟨Subset.rfl, Subset.rfl⟩
    · exact ⟨hs, hl⟩
  exact ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, ho.1, ho.2, h₁₄⟩

/-- Every finite request is prepared inside the same ordinary chart cap. -/
theorem initialChartFittedPlan_cap (R : PacketRequest m n k b) :
    (initialChartFittedPlan C E hm hV hVsub R).working.ordinary.larger ⊆ initialChartCap E :=
  (preparedRoom_admitted C E hm hV hVsub R).1

/-- The closures of all prepared rooms lie in a single fixed compact set. -/
theorem initialChartFittedPlan_closure_cap (R : PacketRequest m n k b) :
    closure (initialChartFittedPlan C E hm hV hVsub R).working.ordinary.larger ⊆
      initialChartClosedCap E :=
  (closure_mono (initialChartFittedPlan_cap C E hm hV hVsub R)).trans
    Metric.closure_ball_subset_closedBall

/-- The fitted complex room remains inside the chart's analytic domain. -/
theorem initialChartFittedPlan_closure_chart (R : PacketRequest m n k b) :
    closure (initialChartFittedPlan C E hm hV hVsub R).working.ordinary.larger ⊆ E.domain :=
  (initialChartFittedPlan_closure_cap C E hm hV hVsub R).trans
    (initialChartClosedCap_subset E)

/-- Every complex argument in the fitted room is admitted by the chart. -/
theorem initialChartFittedPlan_chart (R : PacketRequest m n k b) :
    (initialChartFittedPlan C E hm hV hVsub R).working.ordinary.larger ⊆ E.domain :=
  subset_closure.trans (initialChartFittedPlan_closure_chart C E hm hV hVsub R)

/-- Every real ordinary argument in the fitted room lies in the original ball. -/
theorem initialChartFittedPlan_ordinary (R : PacketRequest m n k b) (t : Space n)
    (ht : complexify t ∈
      (initialChartFittedPlan C E hm hV hVsub R).working.ordinary.larger) :
    t ∈ Metric.ball b E.radius :=
  (preparedRoom_admitted C E hm hV hVsub R).2 t ht

/-- A later ordinary room contained in an already prepared room is kept
exactly, so a family taking values there needs no additional restriction. -/
theorem initialChartFittedPlan_keeps (R₀ R' : PacketRequest m n k b)
    (hsub : R'.ordinary.larger ⊆
      (initialChartFittedPlan C E hm hV hVsub R₀).working.ordinary.larger) :
    (initialChartFittedPlan C E hm hV hVsub R').working.ordinary = R'.ordinary := by
  classical
  have h : roomAdmitted C E R'.ordinary := ⟨hsub.trans
    (initialChartFittedPlan_cap C E hm hV hVsub R₀), fun t ht =>
      initialChartFittedPlan_ordinary C E hm hV hVsub R₀ t (hsub ht)⟩
  change preparedRoom C E hm hV hVsub R' = _
  simp only [preparedRoom, if_pos h]

end Hilbert16.TerminalAtlas
