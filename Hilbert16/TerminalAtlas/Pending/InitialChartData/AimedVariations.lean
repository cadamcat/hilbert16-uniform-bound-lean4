import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.PathSupply.ChartContextData
import Hilbert16.OneRateLayers.PathSupply.Interpolant
import Hilbert16.OneRateLayers.PathSupply.Pending.AngularRangeOpen
import Hilbert16.OneRateLayers.PathSupply.Pending.ChartBackgroundDefect
import Hilbert16.OneRateLayers.PathSupply.Pending.ExpInterpolantAnalytic
import Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreeAimedTests
import Hilbert16.OneRateLayers.PathSupply.Seeds
import Hilbert16.TerminalAtlas.InitialChartCore
import Hilbert16.TerminalAtlas.Pending.InitialChartData.AimedPaths
/-! # Every-order chart variations on the reanchored aimed paths -/

noncomputable section

namespace Hilbert16.TerminalAtlas.InitialChartData

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open Hilbert16.OneRateLayers.PathSupply
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : RealFlagCoordinates F n b} {hm : 0 < m} {E : FlagChartExtension C}
  {V : Set (Space k)} {hV : IsOpen V} {hVsub : V ⊆ C.freeDomain}

open private aimedOrdinary aimedRate aimedRate_pos aimedRate_le
  from Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreeAimedTests

theorem chartVariationSupply_of_aimedPaths
    (R : PacketRequest m n k b) (T : PacketTargets (initialChartCore C hm E V hV hVsub) R) (hchart : R.ordinary.larger ⊆ E.domain) (σ₀ : ℕ → ℕ)
    {A' : FlagSequence F} (hA' : Saturated A')
    (X₀ : ExplicitFlagPaths A' (seedBackstep R))
    (hX₀_dom : ∀ q, (X₀.path q).domain = {z : ℂ | (X₀.path q).start < z.re})
    (P : ℕ → FreePath F) (hP : AimedChartPaths R T σ₀ X₀ P) :
    ∃ S : ChartVariationSupply E X₀ (aimedOrdinary T σ₀ X₀), S.path = P := by
  classical
  have hfa : ∀ q, AnalyticOnNhd ℂ (aimedOrdinary T σ₀ X₀ q) univ := fun q z _ =>
    expInterpolant_analyticAt b _ _ _ z
  obtain ⟨_, K, -, hKL, hKv⟩ := seedRate_compact R
  set qFirst := aimedFirst R T hchart σ₀ hA' X₀ hX₀_dom P hP
  refine ⟨{ path := P
            region := fun _ => univ
            region_open := fun _ => isOpen_univ
            analytic := hfa
            region_strip := fun _ => subset_univ _
            width := 4
            width_large := le_rfl
            first := qFirst
            variations := fun J => ?_ }, rfl⟩
  obtain ⟨Cst, hC, hCst⟩ := aimed_controlledBackgrounds R T hchart σ₀ X₀ P hP J
  have hc : ∀ (q : ℕ) (_ : Bool) (j l : Fin m), ∃ c : ControlledBackground J,
      c.domain = (if qFirst ≤ q then
        angularRange (P q) j 4 ((P q).anchor - seedBackstep R) else ∅) ∧
      c.value = (fun z => E.background (aimedOrdinary T σ₀ X₀ q z) l) ∧
      c.reference = (fun u => ((P q).referenceBackground u l : ℂ)) ∧ c.constant ≤ Cst := by
    intro q _ j l
    by_cases hq : qFirst ≤ q
    · rw [if_pos hq]
      exact hCst q l _ (isOpen_angularRange _ j _ _ (by norm_num))
        (fun z hz => ⟨hz.1, (aimed_ranges R T hchart σ₀ hA' X₀ hX₀_dom P hP q hq j hz).2⟩)
    · rw [if_neg hq]
      exact hCst q l ∅ isOpen_empty (empty_subset _)
  choose c hcd hcv hcr hcC using hc
  have hval : ∀ q, qFirst ≤ q → ∀ j z, z ∈ angularRange (P q) j 4 ((P q).anchor -
      seedBackstep R) → aimedOrdinary T σ₀ X₀ q z ∈ E.domain := by
    intro q hq j z hz
    have hδ : 0 < aimedRate R X₀ q := aimedRate_pos R X₀ q
    have hδle : aimedRate R X₀ q ≤ seedRate R :=
      aimedRate_le R X₀ q
    exact hchart (hKL (hKv _ (T.ordinary_range _) _ _ hδ hδle z
      (by
        have h2 : |z.im| < 1 / 2 := (aimed_ranges R T hchart σ₀ hA' X₀ hX₀_dom P hP q hq j hz).2
        linarith)))
  exact ⟨{ path := P
           same_free := fun q => (hP q).2.2.2.1
           same_anchor := fun q => (hP q).2.2.1
           same_exceptional := fun q => (hP q).2.2.2.2.1
           backstep := fun q => by rw [(hP q).2.2.1]; exact (hP q).2.1
           first := qFirst
           width := 4
           width_large := le_rfl
           constant := Cst
           constant_positive := hC
           determination := fun q _ _ =>
             chartDetermination E (P q) (aimedOrdinary T σ₀ X₀ q) univ isOpen_univ (hfa q)
           background := c
           path_domain := fun q _ j _ hz => aimed_ranges_domain R T hchart σ₀ X₀ hX₀_dom P hP q j 4 hz
           domain := fun q hq _ j z hz =>
             ⟨aimed_ranges_domain R T hchart σ₀ X₀ hX₀_dom P hP q j 4 hz, mem_univ _, hval q hq j z hz⟩
           background_domain := fun q hq sign j l => by rw [hcd q sign j l, if_pos hq]
           current_background := fun q _ sign j l => by
             rw [hcv q sign j l]
             exact fun _ _ => rfl
           real_background := fun q sign j l u => by rw [hcr q sign j l]
           background_bound := hcC
           background_defect := fun q hq _ j l => ⟨0, fun z hz =>
             chartBackground_defect E (aimedOrdinary T σ₀ X₀ q) l z (hval q hq j z hz)
               (hfa q z (mem_univ _))⟩ }, rfl, rfl, rfl, fun _ _ _ => rfl⟩


end Hilbert16.TerminalAtlas.InitialChartData
