import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ClockValues
import Hilbert16.CleanRoom.Calculus.TerminalGrowthFinalClock
import Hilbert16.CleanRoom.Calculus.TerminalGrowthLevelsClock
import Hilbert16.CleanRoom.Calculus.TerminalGrowthMaximumClock
import Hilbert16.Separation.CoupledGrowthPropagation
import Hilbert16.Separation.InnerGrowth
import Hilbert16.Separation.InnerLevels
import Hilbert16.Separation.LateralGluing
import Hilbert16.Separation.Pending.OuterCoupledGrowth
import Hilbert16.Separation.Pending.ReferenceBackstep
/-! # Clock bounds for growth across the coupled bands -/

noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m}

/-- The extra leftward read in the safe-column bound. -/
def innerSafeClockBound (v growth : ℝ) : ℝ :=
  max growth (v + 1) + 1

/-- Each new level combines the two earlier bounds and pays for its comparison window. -/
def innerGrowthClockBound (v step : ℝ) : ℕ → ℝ
  | 0 => max v (v + 1) + (step + 1) + 1
  | level + 1 =>
    let growth := innerGrowthClockBound v step level
    let safe := innerSafeClockBound v growth
    max (max (max v growth) safe) (v + 1) + (step + 1) + 1

/-- The clock cap at the outer band of the coupled region. -/
def coupledGrowthClockBound (v step : ℝ) (levels : ℕ) : ℝ :=
  if levels = 0 then v else
    let growth := innerGrowthClockBound v step (levels - 1)
    max (max (max v growth) (innerSafeClockBound v growth)) v

theorem InnerLevelGrowthAtClock.mono_width {G : CoupledFamily A E p ell}
    {M : CoupledInnerProxies G} {q : Fin m} {hq : q < p} {S S' v : ℝ}
    (h : InnerLevelGrowthAtClock G M q hq S v) (hle : S ≤ S') :
    InnerLevelGrowthAtClock G M q hq S' v := by
  obtain ⟨K, s, H, hK, hs, hsle, clock, gate, estimate⟩ := h
  exact ⟨K, s, H, hK, hs, hsle.trans hle, clock, gate, estimate⟩

set_option maxHeartbeats 2000000 in
theorem innerLevel_induction_clockWithin (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (hp : 0 < p.val)
    {c : ℝ} (hc : 0 < c) (rate : ReferenceRateBelow A c)
    {v : ℝ} (nonneg : 0 ≤ v) (proxyClock : ClockValuesAtMost (Q.inner_proxies hp).far.threshold v)
    (controlClock : ClockValuesAtMost Q.far.threshold v) (boundsClock : ClockValuesAtMost G.bounds.threshold v) :
    let offset := (Q.inner_proxies hp).offset
    let step := c * Real.log 3 + |R.safeIntervalLength|
    ∀ (level : ℕ) (hlevel : level < p.val),
      InnerLevelGrowthAtClock G (Q.inner_proxies hp) ⟨level, lt_trans hlevel p.isLt⟩ hlevel
        (innerGrowthWidth offset step level) (innerGrowthClockBound v step level) ∧
      InnerLevelSafeAtClock G (Q.inner_proxies hp) ⟨level, lt_trans hlevel p.isLt⟩ hlevel
        (innerSafeWidth offset step level) (innerSafeClockBound v (innerGrowthClockBound v step level)) := by
  dsimp only
  intro level
  induction level with
  | zero =>
    intro hlevel
    have prior := innerPriorGrowth_within_first_clockWithin G Q hp ⟨0, lt_trans hlevel p.isLt⟩ rfl proxyClock
    have growth := innerLevelGrowth_within_of_prior_clockWithin G Q hp _ hlevel hc rate prior
      nonneg proxyClock controlClock boundsClock
    have growth' := growth.mono_width
      (S' := innerGrowthWidth (Q.inner_proxies hp).offset (c * Real.log 3 + |R.safeIntervalLength|) 0)
      (le_of_eq (by simp only [innerGrowthWidth]; ring))
    exact ⟨growth', innerLevelSafe_within_of_growth_clockWithin G Q hp _ hlevel growth'
      nonneg proxyClock controlClock boundsClock⟩
  | succ level ih =>
    intro hlevel
    have hprevious : level < p.val := by omega
    obtain ⟨previousGrowth, previousSafe⟩ := ih hprevious
    have hnext : innerNext p ⟨level, lt_trans hprevious p.isLt⟩ hprevious < p := hlevel
    let offset := (Q.inner_proxies hp).offset
    let step := c * Real.log 3 + |R.safeIntervalLength|
    have prior : InnerPriorGrowthAtClock G (Q.inner_proxies hp) ⟨level + 1, lt_trans hlevel p.isLt⟩
        (max 1 (max (innerGrowthWidth offset step level) (innerSafeWidth offset step level)))
        (max (max v (innerGrowthClockBound v step level))
          (innerSafeClockBound v (innerGrowthClockBound v step level))) :=
      innerPriorGrowth_within_next_clockWithin G Q hp _ hprevious hnext proxyClock previousGrowth previousSafe
    have growth := innerLevelGrowth_within_of_prior_clockWithin G Q hp _ hlevel hc rate prior
      nonneg proxyClock controlClock boundsClock
    have growth' := growth.mono_width (S' := innerGrowthWidth offset step (level + 1))
      (le_of_eq (by simp only [innerGrowthWidth, innerSafeWidth]; dsimp [offset, step]; ring))
    exact ⟨growth', innerLevelSafe_within_of_growth_clockWithin G Q hp _ hlevel growth'
      nonneg proxyClock controlClock boundsClock⟩

/-- The raw growth estimate has both a numerical width and a numerical clock cap. -/
theorem exists_coupled_raw_growth_clockWithin (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) {c : ℝ} (hc : 0 < c) (rate : ReferenceRateBelow A c)
    {v : ℝ} (nonneg : 0 ≤ v) (controlClock : ClockValuesAtMost Q.far.threshold v)
    (boundsClock : ClockValuesAtMost G.bounds.threshold v)
    (proxyClock : ∀ hp, ClockValuesAtMost (Q.inner_proxies hp).far.threshold v)
    (proxyOffset : ∀ hp, (Q.inner_proxies hp).offset = 0) :
    let step := c * Real.log 3 + |R.safeIntervalLength|
    ∃ g : CoupledGrowth G, g.backstep ≤ coupledGrowthWidth 0 step p.val ∧
      ClockValuesAtMost g.threshold (coupledGrowthClockBound v step p.val) := by
  dsimp only
  by_cases hp : p.val = 0
  · obtain ⟨g, hg, gc⟩ := exists_coupled_raw_growth_root_within_clockWithin G Q hp boundsClock
    exact ⟨g, by simp only [hg, coupledGrowthWidth, if_pos hp, le_rfl],
      by simpa only [coupledGrowthClockBound, if_pos hp] using gc⟩
  · have hpos : 0 < p.val := Nat.pos_of_ne_zero hp
    have hlast : p.val - 1 < p.val := by omega
    obtain ⟨growth, safe⟩ := innerLevel_induction_clockWithin G Q hpos hc rate nonneg
      (proxyClock hpos) controlClock boundsClock (p.val - 1) hlast
    obtain ⟨H, hw, hclock⟩ := coupledInnerGrowth_within_of_last_clockWithin G Q hpos _ hlast
      (Fin.ext (by simp only [innerNext]; omega)) (proxyClock hpos) boundsClock growth safe
    obtain ⟨g, hg, gc⟩ := coupledGrowth_within_of_inner_clockWithin G Q H hclock
    refine ⟨g, ?_, ?_⟩
    · simpa only [hg, coupledGrowthWidth, if_neg hp, proxyOffset hpos] using hw
    · simpa only [coupledGrowthClockBound, if_neg hp] using gc

end Hilbert16.CleanRoom

#print axioms Hilbert16.CleanRoom.exists_coupled_raw_growth_clockWithin
