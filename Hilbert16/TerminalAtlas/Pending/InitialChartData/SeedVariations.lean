import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.PathSupply.ChartContextData
import Hilbert16.OneRateLayers.PathSupply.Interpolant
import Hilbert16.OneRateLayers.PathSupply.Pending.AngularRangeOpen
import Hilbert16.OneRateLayers.PathSupply.Pending.ChartBackgroundDefect
import Hilbert16.OneRateLayers.PathSupply.Pending.ExpInterpolantAnalytic
import Hilbert16.OneRateLayers.PathSupply.Seeds
import Hilbert16.TerminalAtlas.InitialChartCore
import Hilbert16.TerminalAtlas.Pending.InitialChartData.SeedPaths
/-! # Controlled background variations over the bare chart seed paths -/

noncomputable section

namespace Hilbert16.TerminalAtlas.InitialChartData

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open Hilbert16.OneRateLayers.PathSupply
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : RealFlagCoordinates F n b} {hm : 0 < m} {E : FlagChartExtension C}
  {V : Set (Space k)} {hV : IsOpen V} {hVsub : V ⊆ C.freeDomain}

/-- The chart backgrounds give compatible controlled variations of every order. -/
theorem chartVariationSupply_of_paths (R : PacketRequest m n k b) (T : PacketTargets (initialChartCore C hm E V hV hVsub) R) (hchart : R.ordinary.larger ⊆ E.domain)
    (P : ℕ → FreePath F) (hP : SeedChartPaths R T P) :
    ∃ S : ChartVariationSupply E (seedPaths T) (seedOrdinary T), S.path = P := by
  classical
  have hfa : ∀ q, AnalyticOnNhd ℂ (seedOrdinary T q) univ := fun q z _ =>
    expInterpolant_analyticAt b _ _ _ z
  obtain ⟨hρ, K, -, hKL, hKv⟩ := seedRate_compact R
  have hB := seedBackstep_pos R
  refine ⟨{ path := P
            region := fun _ => univ
            region_open := fun _ => isOpen_univ
            analytic := hfa
            region_strip := fun _ => subset_univ _
            width := 4
            width_large := le_rfl
            first := seedFirst R T hchart P hP
            variations := fun J => ?_ }, rfl⟩
  obtain ⟨Cst, hC, hCst⟩ := seed_controlledBackgrounds R T hchart P hP J
  have hc : ∀ (q : ℕ) (_ : Bool) (j l : Fin m), ∃ c : ControlledBackground J,
      c.domain = (if seedFirst R T hchart P hP ≤ q then
        angularRange (P q) j 4 ((P q).anchor - seedBackstep R) else ∅) ∧
      c.value = (fun z => E.background (seedOrdinary T q z) l) ∧
      c.reference = (fun u => ((P q).referenceBackground u l : ℂ)) ∧ c.constant ≤ Cst := by
    intro q _ j l
    by_cases hq : seedFirst R T hchart P hP ≤ q
    · rw [if_pos hq]
      exact hCst q l _ (isOpen_angularRange _ j _ _ (by norm_num))
        (fun z hz => by
          have h2 : |z.im| < 1 / 2 := (seed_ranges R T hchart P hP q hq j hz).2
          exact ⟨hz.1, h2⟩)
    · rw [if_neg hq]
      exact hCst q l ∅ isOpen_empty (empty_subset _)
  choose c hcd hcv hcr hcC using hc
  have hval : ∀ q, seedFirst R T hchart P hP ≤ q → ∀ j z, z ∈ angularRange (P q) j 4 ((P q).anchor -
      seedBackstep R) → seedOrdinary T q z ∈ E.domain := by
    intro q hq j z hz
    have hδ : 0 < seedRate R / (1 + |((seedPaths T).path q).anchor|) :=
      div_pos hρ (by positivity)
    have hδle : seedRate R / (1 + |((seedPaths T).path q).anchor|) ≤
        seedRate R :=
      div_le_self hρ.le (by have := abs_nonneg ((seedPaths T).path q).anchor; linarith)
    exact hchart (hKL (hKv _ (T.ordinary_range _) _ _ hδ hδle z
      (by have h2 : |z.im| < 1 / 2 := (seed_ranges R T hchart P hP q hq j hz).2; linarith)))
  exact ⟨{ path := P
           same_free := fun q => (hP q).2.2.2.1
           same_anchor := fun q => (hP q).2.2.1
           same_exceptional := fun q => (hP q).2.2.2.2.1
           backstep := fun q => by rw [(hP q).2.2.1]; exact (hP q).2.1
           first := seedFirst R T hchart P hP
           width := 4
           width_large := le_rfl
           constant := Cst
           constant_positive := hC
           determination := fun q _ _ =>
             chartDetermination E (P q) (seedOrdinary T q) univ isOpen_univ (hfa q)
           background := c
           path_domain := fun q _ j _ hz => seed_ranges_domain R T hchart P hP q j 4 hz
           domain := fun q hq _ j z hz => ⟨seed_ranges_domain R T hchart P hP q j 4 hz, mem_univ _,
             hval q hq j z hz⟩
           background_domain := fun q hq sign j l => by rw [hcd q sign j l, if_pos hq]
           current_background := fun q _ sign j l => by
             rw [hcv q sign j l]
             exact fun z _ => rfl
           real_background := fun q sign j l u => by rw [hcr q sign j l]
           background_bound := hcC
           background_defect := fun q hq _ j l => ⟨0, fun z hz =>
             chartBackground_defect E (seedOrdinary T q) l z (hval q hq j z hz)
               (hfa q z (mem_univ _))⟩ }, rfl, rfl, rfl, fun q sign j => rfl⟩

/-- Chart variations of the seed paths with the seed interpolants on chart paths of the
seed paths. Source: `02-flags.tex:305–364,389–406,540–553`. -/
theorem exists_chartVariationSupply (R : PacketRequest m n k b)
    (T : PacketTargets (initialChartCore C hm E V hV hVsub) R) (hchart : R.ordinary.larger ⊆ E.domain)
    (hroom : ∀ t : Space n, complexify t ∈ R.ordinary.larger →
      t ∈ Metric.ball b E.radius) :
    ∃ P, SeedChartPaths R T P ∧
      ∃ S : ChartVariationSupply E (seedPaths T) (seedOrdinary T), S.path = P := by
  obtain ⟨P, hP⟩ := exists_seedChartPaths R T hchart hroom
  exact ⟨P, hP, chartVariationSupply_of_paths R T hchart P hP⟩

end Hilbert16.TerminalAtlas.InitialChartData
