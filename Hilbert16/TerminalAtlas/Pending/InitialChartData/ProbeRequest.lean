import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreeProbeTests
import Hilbert16.TerminalAtlas.InitialChartCore
import Hilbert16.TerminalAtlas.Pending.InitialChartData.ChartPlanning
import Hilbert16.TerminalAtlas.Pending.InitialChartData.PlanContinuation
/-! # Exponential probe rooms extending a prescribed finite request -/

noncomputable section

namespace Hilbert16.TerminalAtlas.InitialChartData

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open Hilbert16.OneRateLayers.PathSupply
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : RealFlagCoordinates F n b} {hm : 0 < m} {E : FlagChartExtension C}
  {V : Set (Space k)} {hV : IsOpen V} {hVsub : V ⊆ C.freeDomain}

open private probeBallOrdinaryRoom
  from Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreeProbeTests

/-- A prescribed request with no retained joins admits a probe request inside
every ordinary neighbourhood, with an open room of real targets. -/
theorem initialProbe_working_request_at
    (R₀ : PacketRequest m n k b) (hR₀ : R₀.retainedJoins = ∅)
    (K : Set (ComplexSpace n)) (hKb : K ∈ 𝓝 (fun j => (b j : ℂ))) :
    ∃ (R : PacketRequest m n k b) (room : Set (Space n)),
      R₀.GrowthExtension R ∧ IsOpen room ∧ b ∈ room ∧
      (initialChartFittedPlan C E hm hV hVsub R).working.retainedJoins = ∅ ∧
      (initialChartFittedPlan C E hm hV hVsub R).working.ordinary.larger ⊆ K ∧
      (∀ t ∈ room, (fun j => (t j : ℂ)) ∈ (initialChartFittedPlan C E hm hV hVsub R).working.ordinary.smaller) ∧
      ∀ t ∈ room, t ∈ Metric.ball b E.radius := by
  have hnhds : K ∩ R₀.ordinary.smaller ∈ 𝓝 (fun j => (b j : ℂ)) :=
    Filter.inter_mem hKb (R₀.ordinary.smaller_open.mem_nhds R₀.ordinary.contains_germ)
  obtain ⟨ε, hε, hεK⟩ := Metric.mem_nhds_iff.mp hnhds
  have hr : 0 < ε / 4 := by positivity
  let R : PacketRequest m n k b := { R₀ with ordinary := probeBallOrdinaryRoom hr }
  let room : Set (Space n) :=
    {t | (fun j => (t j : ℂ)) ∈ (initialChartFittedPlan C E hm hV hVsub R).working.ordinary.smaller}
  have hcont : Continuous (fun (t : Space n) (j : Fin n) => (t j : ℂ)) :=
    continuous_pi fun j => Complex.continuous_ofReal.comp (continuous_apply j)
  have hroom_open : IsOpen room :=
    (initialChartFittedPlan C E hm hV hVsub R).working.ordinary.smaller_open.preimage hcont
  have hb_room : b ∈ room := (initialChartFittedPlan C E hm hV hVsub R).working.ordinary.contains_germ
  have hjoins : (initialChartFittedPlan C E hm hV hVsub R).working.retainedJoins = ∅ := by
    rw [fittedPlan_joins]
    exact hR₀
  have hsm : R.ordinary.smaller ⊆ R₀.ordinary.smaller := fun z hz => by
    change z ∈ Metric.ball (fun j => (b j : ℂ)) (ε / 4) at hz
    have hz' : z ∈ Metric.ball (fun j => (b j : ℂ)) ε :=
      Metric.ball_subset_ball (by linarith) hz
    exact (hεK hz').2
  have hlg : R.ordinary.larger ⊆ R₀.ordinary.larger := fun z hz => by
    change z ∈ Metric.ball (fun j => (b j : ℂ)) (2 * (ε / 4)) at hz
    have hz' : z ∈ Metric.ball (fun j => (b j : ℂ)) ε :=
      Metric.ball_subset_ball (by linarith) hz
    exact R₀.ordinary.closure_inside (subset_closure (hεK hz').2)
  have hR_sub_K : R.ordinary.larger ⊆ K := fun z hz => by
    change z ∈ Metric.ball (fun j => (b j : ℂ)) (2 * (ε / 4)) at hz
    have hz' : z ∈ Metric.ball (fun j => (b j : ℂ)) ε :=
      Metric.ball_subset_ball (by linarith) hz
    exact (hεK hz').1
  have hgrow : R₀.GrowthExtension R := by
    refine ⟨?_, rfl, subset_rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    unfold PacketRequest.Refines
    exact ⟨subset_rfl, subset_rfl, subset_rfl, fun _ h => h, le_rfl, fun _ => le_rfl,
      fun _ h => h, subset_rfl, le_rfl, le_rfl, le_rfl, hsm, hlg, fun _ h => h⟩
  have hlarger_sub_K : (initialChartFittedPlan C E hm hV hVsub R).working.ordinary.larger ⊆ K :=
    (initialChartFittedPlan C E hm hV hVsub R).refines.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hR_sub_K
  refine ⟨R, room, hgrow, hroom_open, hb_room, hjoins, hlarger_sub_K, fun _ ht => ht,
    fun t ht => ?_⟩
  exact initialChartFittedPlan_ordinary C E hm hV hVsub R t ((initialChartFittedPlan C E hm hV hVsub R).working.ordinary.closure_inside (subset_closure ht))


end Hilbert16.TerminalAtlas.InitialChartData
