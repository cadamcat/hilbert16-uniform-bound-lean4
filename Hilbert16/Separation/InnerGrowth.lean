import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.ClockValue
import Hilbert16.Separation.InnerFinal
import Hilbert16.Separation.InnerLevels
import Hilbert16.Separation.InnerMaximum
import Hilbert16.Separation.LateralGluing
import Hilbert16.Separation.Pending.InnerPriorFirst
import Hilbert16.Separation.Pending.InnerPriorNext
import Hilbert16.Separation.Pending.InnerProxyRealParts
import Hilbert16.Separation.Pending.InnerSafeAbsorbed
import Hilbert16.Separation.Pending.InnerSafeBox
import Hilbert16.Separation.Pending.OuterCoupledGrowth
import Hilbert16.Separation.Pending.ReferenceBackstep
/-!
# Propagation of the coupled growth bound through the inner levels

Past the first band the coupled function is bounded on the replaced inner
bands by an induction over the inner levels `q < p`, on the level-`q`
good-contour domain, using the holomorphic inner proxies `Ẑ_q`, `Ẑ_{q+1}`.

* The prior growth at level `q` is `O(Re Ẑ_q)` plus a path constant, and
  `O(Re Ẑ_q)` on safe columns. At the first level it is the raw band bound;
  later it is the conclusion of the previous level together with the raw
  bound of band `q`.
* From the prior growth, the logarithmic maximum principle for
  `G exp (-C' Ẑ_{q+1})` minus the Cauchy transform of its sources, with the
  infinity barrier `δ Re (Ẑ_q e^{a₀ s})` and the left barrier
  `C₀ e^{f_q(u_b)} e^{-κ (X - f_q(u_b))} cos (κ Y)`, `X + i Y = log Ẑ_q`, gives
  `log⁺|G| ≤ C Re Ẑ_{q+1} + C D_q` on the level-`q` good-contour domain.
* On a safe column the box `|X - f_q(u_*)| ≤ R`, `R = C₁ log (2 + D_q)`, removes
  the exceptional term.

Source: 03-separation.tex:435–500.
-/

open Set Filter Hilbert16.Blueprint
open scoped Topology

namespace Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m}

/-- The safe-column improvement at level `q`. If the exceptional term `D_q` is
at most `Z_{q+1}(u) / f_{q+1}(u)^{K+3}` it is absorbed by the new rate bound;
otherwise the maximum principle on `|X - f_q(u_*)| ≤ R`, `R = C₁ log (2 + D_q)`,
with the improved lateral collar bound of the safe column, removes it.
Source: 03-separation.tex:483–497. -/
theorem innerLevelSafe_within_of_growth (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (hp : 0 < p.val) (q : Fin m) (hq : q < p) {S_g : ℝ}
    (hgrowth : InnerLevelGrowthWithin G (Q.inner_proxies hp) q hq S_g) :
    InnerLevelSafeWithin G (Q.inner_proxies hp) q hq (2 * S_g + 3 * (Q.inner_proxies hp).offset + 7) := by
  obtain ⟨K₁, s₁, H₁, hK₁, hs₁, hs₁le, hH₁, hbox⟩ := innerLevelSafe_box_within G Q hp q hq hgrowth
  obtain ⟨s₂, H₂, hs₂, hs₂le, hH₂, habs⟩ := innerLevel_exceptional_absorbed_within G Q hp q hq
  obtain ⟨H₃, hH₃, hreal⟩ := inner_proxy_real_parts G Q hp q hq
  obtain ⟨K₀, s₀, H₀, hK₀, hs₀, hs₀le, hH₀, hg⟩ := hgrowth
  -- the four thresholds, read at the column
  refine ⟨K₁ + 2 * K₀, s₀ + s₁ + s₂ + 1,
    ⟨H₁.comparisons ++ H₂.comparisons ++ H₃.comparisons ++ H₀.comparisons⟩, by positivity, by positivity,
    by linarith, gate_append (gate_append (gate_append hH₁ hH₂) hH₃) hH₀, ?_⟩
  intro i u hu hur hsafe z hz hzu
  have hcw := (A.test i).geometry_backstep
  have hre : 1 ≤ ((Q.inner_proxies hp).scale i (innerNext p q hq) z).re :=
    (hreal i z (by rw [hzu]; linarith)
      (by rw [hzu]; exact ready_of_subset (fun e he => by simp [he]) hur)
      (fun sign => (hz.2 sign).le)).2
  by_cases hD : (A.test i).path.scale (innerNext p q hq) u /
      Real.rpow ((A.test i).path.referenceLog (innerNext p q hq) u)
        ((A.test i).geometry.sidePower + 3) < (A.test i).path.exceptional q
  · have h1 := hbox i u (by linarith) (ready_of_subset (fun e he => by simp [he]) hur) hsafe hD z hz hzu
    nlinarith
  · have h2 := habs i u (by linarith) (ready_of_subset (fun e he => by simp [he]) hur)
      (not_lt.mp hD) z hz hzu
    have h3 := hg i z hz (by rw [hzu]; linarith)
      (by rw [hzu]; exact ready_of_subset (fun e he => by simp [he]) hur)
    nlinarith

/-- The safe-column improvement at level `q` (`innerLevelSafe_within_of_growth` without the bounds of the widths).
Source: 03-separation.tex:483–497. -/
theorem innerLevelSafe_of_growth (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (hp : 0 < p.val) (q : Fin m) (hq : q < p)
    (_hprior : InnerPriorGrowth G (Q.inner_proxies hp) q)
    (hgrowth : InnerLevelGrowth G (Q.inner_proxies hp) q hq) :
    InnerLevelSafe G (Q.inner_proxies hp) q hq := by
  obtain ⟨S_g, h⟩ := hgrowth.within
  exact (innerLevelSafe_within_of_growth G Q hp q hq h).safe

/-- The induction over the inner levels. -/
theorem innerLevel_induction (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (hp : 0 < p.val) :
    ∀ (n : ℕ) (hn : n < p.val),
      InnerLevelGrowth G (Q.inner_proxies hp) ⟨n, lt_trans hn p.isLt⟩ hn ∧
        InnerLevelSafe G (Q.inner_proxies hp) ⟨n, lt_trans hn p.isLt⟩ hn := by
  intro n
  induction n with
  | zero =>
    intro hn
    have hprior := innerPriorGrowth_first G Q hp ⟨0, lt_trans hn p.isLt⟩ rfl
    have hg := innerLevelGrowth_of_prior G Q hp _ hn hprior
    exact ⟨hg, innerLevelSafe_of_growth G Q hp _ hn hprior hg⟩
  | succ n ih =>
    intro hn
    have hn' : n < p.val := by omega
    obtain ⟨hg, hs⟩ := ih hn'
    have hq1 : innerNext p ⟨n, lt_trans hn' p.isLt⟩ hn' < p := hn
    have hprior := innerPriorGrowth_next G Q hp _ hn' hq1 hg hs
    have hprior' : InnerPriorGrowth G (Q.inner_proxies hp) ⟨n + 1, lt_trans hn p.isLt⟩ :=
      hprior
    have hg' := innerLevelGrowth_of_prior G Q hp _ hn hprior'
    exact ⟨hg', innerLevelSafe_of_growth G Q hp _ hn hprior' hg'⟩

/-- The width of the propagated growth at inner level `n`, for the offset `o` of the proxies and the step
`step = c log 3 + |safe length|` of the fixed backstep at a lower rate constant `c`: the first level lies past the zero
width of the first prior growth, each later one past the safe width of the level before.
Source: 03-separation.tex:450–497; 02-flags.tex:501–508. -/
def innerGrowthWidth (o step : ℝ) : ℕ → ℝ
  | 0 => 3 * o + 5 + step
  | n + 1 => max 1 (max (innerGrowthWidth o step n) (2 * innerGrowthWidth o step n + 3 * o + 7)) + 3 * o + 5 + step

/-- The width of the safe-column improvement at inner level `n`. -/
def innerSafeWidth (o step : ℝ) (n : ℕ) : ℝ :=
  2 * innerGrowthWidth o step n + 3 * o + 7

theorem innerGrowthWidth_mono {o o' step : ℝ} (h : o ≤ o') :
    ∀ n, innerGrowthWidth o step n ≤ innerGrowthWidth o' step n
  | 0 => by simp only [innerGrowthWidth]; linarith
  | n + 1 => by
    have ih := innerGrowthWidth_mono (step := step) h n
    simp only [innerGrowthWidth]
    have hmax : max 1 (max (innerGrowthWidth o step n) (2 * innerGrowthWidth o step n + 3 * o + 7)) ≤
        max 1 (max (innerGrowthWidth o' step n) (2 * innerGrowthWidth o' step n + 3 * o' + 7)) :=
      max_le_max le_rfl (max_le_max ih (by linarith))
    linarith

theorem innerSafeWidth_mono {o o' step : ℝ} (h : o ≤ o') (n : ℕ) :
    innerSafeWidth o step n ≤ innerSafeWidth o' step n := by
  have := innerGrowthWidth_mono (step := step) h n
  simp only [innerSafeWidth]
  linarith

/-- The induction over the inner levels with the widths bounded: at a lower rate constant `c` of the reference
logarithms every width is `innerGrowthWidth` or `innerSafeWidth` at the offset of the proxies and the step
`c log 3 + |safe length|`, a function of `c`, the level, the offset and the request.
Source: 03-separation.tex:450–497,1380; 02-flags.tex:501–508. -/
theorem innerLevel_induction_within (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (hp : 0 < p.val) {c : ℝ} (hc : 0 < c) (rate : ReferenceRateBelow A c) :
    ∀ (n : ℕ) (hn : n < p.val),
      InnerLevelGrowthWithin G (Q.inner_proxies hp) ⟨n, lt_trans hn p.isLt⟩ hn
          (innerGrowthWidth (Q.inner_proxies hp).offset (c * Real.log 3 + |R.safeIntervalLength|) n) ∧
        InnerLevelSafeWithin G (Q.inner_proxies hp) ⟨n, lt_trans hn p.isLt⟩ hn
          (innerSafeWidth (Q.inner_proxies hp).offset (c * Real.log 3 + |R.safeIntervalLength|) n) := by
  intro n
  induction n with
  | zero =>
    intro hn
    have hprior := innerPriorGrowth_within_first G Q hp ⟨0, lt_trans hn p.isLt⟩ rfl
    have hg := (innerLevelGrowth_within_of_prior G Q hp _ hn hc rate hprior).mono
      (S' := innerGrowthWidth (Q.inner_proxies hp).offset (c * Real.log 3 + |R.safeIntervalLength|) 0)
      (le_of_eq (by simp only [innerGrowthWidth]; ring))
    exact ⟨hg, innerLevelSafe_within_of_growth G Q hp _ hn hg⟩
  | succ n ih =>
    intro hn
    have hn' : n < p.val := by omega
    obtain ⟨hg, hs⟩ := ih hn'
    have hq1 : innerNext p ⟨n, lt_trans hn' p.isLt⟩ hn' < p := hn
    have hprior := innerPriorGrowth_within_next G Q hp _ hn' hq1 hg hs
    have hprior' : InnerPriorGrowthWithin G (Q.inner_proxies hp) ⟨n + 1, lt_trans hn p.isLt⟩
        (max 1 (max (innerGrowthWidth (Q.inner_proxies hp).offset (c * Real.log 3 + |R.safeIntervalLength|) n)
          (innerSafeWidth (Q.inner_proxies hp).offset (c * Real.log 3 + |R.safeIntervalLength|) n))) :=
      hprior
    have hg' := (innerLevelGrowth_within_of_prior G Q hp _ hn hc rate hprior').mono
      (S' := innerGrowthWidth (Q.inner_proxies hp).offset (c * Real.log 3 + |R.safeIntervalLength|) (n + 1))
      (le_of_eq (by simp only [innerGrowthWidth, innerSafeWidth]; ring))
    exact ⟨hg', innerLevelSafe_within_of_growth G Q hp _ hn hg'⟩

/-- The bound on the replaced inner bands past the first band, after a fixed backstep whose width is fixed by a lower
rate constant `c` of the reference logarithms, the number of levels, the offset of the proxies and the request.
Source: 03-separation.tex:450–497,1380; 02-flags.tex:501–508. -/
theorem coupledInnerGrowth_within_of_proxies (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (hp : 0 < p.val) {c : ℝ} (hc : 0 < c) (rate : ReferenceRateBelow A c) :
    ∃ H : CoupledInnerGrowth G, H.backstep ≤
      innerGrowthWidth (Q.inner_proxies hp).offset (c * Real.log 3 + |R.safeIntervalLength|) (p.val - 1) +
        innerSafeWidth (Q.inner_proxies hp).offset (c * Real.log 3 + |R.safeIntervalLength|) (p.val - 1) + 1 := by
  have hn : p.val - 1 < p.val := by omega
  obtain ⟨hg, hs⟩ := innerLevel_induction_within G Q hp hc rate (p.val - 1) hn
  exact coupledInnerGrowth_within_of_last G Q hp _ hn
    (Fin.ext (by simp only [innerNext]; omega)) hg hs

/-- The bound on the replaced inner bands past the first band. -/
theorem coupledInnerGrowth_of_proxies (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (hp : 0 < p.val) :
    Nonempty (CoupledInnerGrowth G) := by
  have hn : p.val - 1 < p.val := by omega
  obtain ⟨hg, hs⟩ := innerLevel_induction G Q hp (p.val - 1) hn
  exact coupledInnerGrowth_of_last G Q hp _ hn
    (Fin.ext (by simp only [innerNext]; omega)) hg hs

end Hilbert16.Separation
