import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.PathSupply.ChartContextData
import Hilbert16.OneRateLayers.PathSupply.Pending.AngularRangeOpen
import Hilbert16.OneRateLayers.PathSupply.Pending.ChartBackgroundDefect
import Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreeProbeTests
import Hilbert16.OneRateLayers.PathSupply.Seeds
import Hilbert16.TerminalAtlas.InitialChartCore
import Hilbert16.TerminalAtlas.Pending.InitialChartData.ProbePaths
/-! # Every-order chart variations for exponential probe returns -/

noncomputable section

namespace Hilbert16.TerminalAtlas.InitialChartData

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open Hilbert16.OneRateLayers.PathSupply
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : RealFlagCoordinates F n b} {hm : 0 < m} {E : FlagChartExtension C}
  {V : Set (Space k)} {hV : IsOpen V} {hVsub : V ⊆ C.freeDomain}

open private probeOrdinary probeRate_compact probeMemberRate probeCenter
  probeMemberRate_pos probeMemberRate_le probeMemberRate_mul_backstep_le
  probeRate analyticAt_probeInterpolant
  from Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreeProbeTests

theorem chartVariationSupply_of_probePaths
    (R : PacketRequest m n k b) (T : PacketTargets (initialChartCore C hm E V hV hVsub) R) (hchart : R.ordinary.larger ⊆ E.domain) (σ₀ : ℕ → ℕ)
    {A' : FlagSequence F} (hA' : Saturated A')
    (X₀ : ExplicitFlagPaths A' (seedBackstep R))
    (hX₀_dom : ∀ q, (X₀.path q).domain = {z : ℂ | (X₀.path q).start < z.re})
    (P : ℕ → FreePath F) (hP : ProbeChartPaths R T σ₀ X₀ P) :
    ∃ S : ChartVariationSupply E X₀ (probeOrdinary T σ₀ X₀), S.path = P := by
  classical
  have hfa : ∀ q, AnalyticOnNhd ℂ (probeOrdinary T σ₀ X₀ q) univ := fun q z _ =>
    analyticAt_probeInterpolant b _ _ _ z
  obtain ⟨_, _, K_c, -, hKL, hKv⟩ := probeRate_compact R
  set qFirst := probeFirst R T hchart σ₀ hA' X₀ hX₀_dom P hP
  refine ⟨{ path := P
            region := fun _ => univ
            region_open := fun _ => isOpen_univ
            analytic := hfa
            region_strip := fun _ => subset_univ _
            width := 4
            width_large := le_rfl
            first := qFirst
            variations := fun J => ?_ }, rfl⟩
  obtain ⟨Cst, hC, hCst⟩ := probe_controlledBackgrounds R T hchart σ₀ X₀ P hP J
  have hc : ∀ (q : ℕ) (_ : Bool) (j l : Fin m), ∃ c : ControlledBackground J,
      c.domain = (if qFirst ≤ q then
        angularRange (P q) j 4 ((P q).anchor - seedBackstep R) else ∅) ∧
      c.value = (fun z => E.background (probeOrdinary T σ₀ X₀ q z) l) ∧
      c.reference = (fun u => ((P q).referenceBackground u l : ℂ)) ∧ c.constant ≤ Cst := by
    intro q _ j l
    by_cases hq : qFirst ≤ q
    · rw [if_pos hq]
      exact hCst q l _ (isOpen_angularRange _ j _ _ (by norm_num))
        (fun z hz => ⟨hz.1, (probe_ranges R T hchart σ₀ hA' X₀ hX₀_dom P hP q hq j hz).2⟩)
    · rw [if_neg hq]
      exact hCst q l ∅ isOpen_empty (empty_subset _)
  choose c hcd hcv hcr hcC using hc
  have hval : ∀ q, qFirst ≤ q → ∀ j z, z ∈ angularRange (P q) j 4 ((P q).anchor -
      seedBackstep R) → probeOrdinary T σ₀ X₀ q z ∈ E.domain := by
    intro q hq j z hz
    have hB0 : 0 < seedBackstep R := seedBackstep_pos R
    have hBeff0 : 0 ≤ seedBackstep R + 2 + (q : ℝ) := by
      have := Nat.cast_nonneg (α := ℝ) q; linarith
    have hδ : 0 < probeMemberRate R X₀ q :=
      probeMemberRate_pos R X₀ q
    have hδle : probeMemberRate R X₀ q ≤ probeRate R :=
      probeMemberRate_le R X₀ q
    have hδB : probeMemberRate R X₀ q *
        (seedBackstep R + 2 + (q : ℝ)) ≤ probeRate R :=
      probeMemberRate_mul_backstep_le R X₀ q
    have hre : (X₀.path q).anchor - seedBackstep R < z.re := by
      have := hz.1
      rw [(hP q).2.2.1] at this
      exact this
    have him : |z.im| ≤ 1 := by
      have h2 : |z.im| < 1 / 2 := (probe_ranges R T hchart σ₀ hA' X₀ hX₀_dom P hP q hq j hz).2
      linarith
    exact hchart (hKL (hKv _ (T.ordinary_range _) _ _
      (seedBackstep R + 2 + (q : ℝ))
      hδ hδle hBeff0 hδB z (by change (X₀.path q).anchor + (q : ℝ) - _ ≤ _; linarith) him))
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
             chartDetermination E (P q) (probeOrdinary T σ₀ X₀ q) univ isOpen_univ (hfa q)
           background := c
           path_domain := fun q _ j _ hz => probe_ranges_domain R T hchart σ₀ X₀ hX₀_dom P hP q j 4 hz
           domain := fun q hq _ j z hz =>
             ⟨probe_ranges_domain R T hchart σ₀ X₀ hX₀_dom P hP q j 4 hz, mem_univ _, hval q hq j z hz⟩
           background_domain := fun q hq sign j l => by rw [hcd q sign j l, if_pos hq]
           current_background := fun q _ sign j l => by
             rw [hcv q sign j l]
             exact fun _ _ => rfl
           real_background := fun q sign j l u => by rw [hcr q sign j l]
           background_bound := hcC
           background_defect := fun q hq _ j l => ⟨0, fun z hz =>
             chartBackground_defect E (probeOrdinary T σ₀ X₀ q) l z (hval q hq j z hz)
               (hfa q z (mem_univ _))⟩ }, rfl, rfl, rfl, fun _ _ _ => rfl⟩


end Hilbert16.TerminalAtlas.InitialChartData
