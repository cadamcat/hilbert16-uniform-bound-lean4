import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Hilbert16.Blueprint.PrimitiveModels
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.ContinuousMap.Ordered
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Liouville
import Mathlib.LinearAlgebra.AffineSpace.Ordered
import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Analysis.SpecialFunctions.Stirling
import Hilbert16.BoundaryPassages.PassageGeometry
import Hilbert16.TerminalAnnuli.CatalogPack
import Hilbert16.TerminalAnnuli.PathBounds
import Hilbert16.ScalarSubdivision.RealHolomorphicJets
/-!
# Uniform bounds for slow profiles

A slow profile is an amplitude times a rational power of a clock ratio.
On positive clocks each coordinate is bounded by the amplitude norm times
a rational-power factor; finiteness gives a uniform factor. These bounds
feed the boundedness of profile-built fields.
-/

noncomputable section

namespace Hilbert16.PowerAnnuli

open Hilbert16.Blueprint
open scoped Topology

variable {n : ℕ}

/-- Real power of an analytic base is analytic at points where the base is
positive. -/
theorem analyticAt_rpow_comp (e : ℝ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {x : E} (hf : AnalyticAt ℝ f x) (hpos : 0 < f x) :
    AnalyticAt ℝ (fun x => Real.rpow (f x) e) x := by
  have hlog : AnalyticAt ℝ (fun x => Real.log (f x)) x :=
    (analyticAt_log hpos).comp hf
  have hmul : AnalyticAt ℝ (fun x => Real.log (f x) * e) x :=
    hlog.mul analyticAt_const
  have hexp : AnalyticAt ℝ (fun x => Real.exp (Real.log (f x) * e)) x :=
    AnalyticAt.rexp hmul
  rw [← analyticWithinAt_univ]
  refine AnalyticWithinAt.congr_of_eventuallyEq hexp.analyticWithinAt ?_ ?_
  · rw [nhdsWithin_univ]
    have hpos' : ∀ᶠ y in 𝓝 x, 0 < f y :=
      hf.continuousAt.eventually (Ioi_mem_nhds hpos)
    filter_upwards [hpos'] with y hy
    exact Real.rpow_def_of_pos hy _
  · exact Real.rpow_def_of_pos hpos _

/-- Slow profiles are analytic at positive clocks. -/
theorem slowProfiles_analyticAt (S : SlowProfileList)
    (t : ℝ × ℝ × ℝ × Space S.count) (j : Fin S.count)
    (hq : 0 < t.1) (hQ : 0 < t.2.1) (hw : 0 < t.2.2.1) :
    AnalyticAt ℝ (fun t => slowProfiles S t.1 t.2.1 t.2.2.1 t.2.2.2 j) t := by
  have h1 : AnalyticAt ℝ (fun t : ℝ × ℝ × ℝ × Space S.count => t.1) t :=
    analyticAt_fst.comp analyticAt_id
  have h21 : AnalyticAt ℝ (fun t : ℝ × ℝ × ℝ × Space S.count => t.2.1) t :=
    analyticAt_fst.comp (analyticAt_snd.comp analyticAt_id)
  have h221 : AnalyticAt ℝ (fun t : ℝ × ℝ × ℝ × Space S.count => t.2.2.1) t :=
    analyticAt_fst.comp (analyticAt_snd.comp (analyticAt_snd.comp analyticAt_id))
  have h222 : AnalyticAt ℝ (fun t : ℝ × ℝ × ℝ × Space S.count => t.2.2.2) t :=
    analyticAt_snd.comp (analyticAt_snd.comp (analyticAt_snd.comp analyticAt_id))
  have heq_chi : (fun t : ℝ × ℝ × ℝ × Space S.count => t.2.2.2 j) =
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin S.count => ℝ) j) ∘
        (fun t => t.2.2.2) := by
    funext s
    simp [ContinuousLinearMap.proj_apply]
  have hchi : AnalyticAt ℝ (fun t : ℝ × ℝ × ℝ × Space S.count => t.2.2.2 j) t := by
    rw [heq_chi]
    exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin S.count => ℝ) j).analyticAt
      _).comp h222
  by_cases he : S.exponent j < 0
  · -- Negative-exponent branch uses `w / q`.
    have hbase : AnalyticAt ℝ
        (fun t : ℝ × ℝ × ℝ × Space S.count => t.2.2.1 / t.1) t :=
      h221.div h1 (ne_of_gt hq)
    have hpos : 0 < t.2.2.1 / t.1 := div_pos hw hq
    have hrpow : AnalyticAt ℝ
        (fun t : ℝ × ℝ × ℝ × Space S.count =>
          Real.rpow (t.2.2.1 / t.1) (S.exponent j : ℝ)) t :=
      analyticAt_rpow_comp (S.exponent j : ℝ) hbase hpos
    have hbranch : (fun t : ℝ × ℝ × ℝ × Space S.count =>
        slowProfiles S t.1 t.2.1 t.2.2.1 t.2.2.2 j) =
        fun t => t.2.2.2 j * Real.rpow (t.2.2.1 / t.1) (S.exponent j : ℝ) := by
      funext s
      unfold slowProfiles
      rw [if_pos he]
    rw [hbranch]
    exact hchi.mul hrpow
  · -- Nonnegative-exponent branch uses `w / Q`.
    have hbase : AnalyticAt ℝ
        (fun t : ℝ × ℝ × ℝ × Space S.count => t.2.2.1 / t.2.1) t :=
      h221.div h21 (ne_of_gt hQ)
    have hpos : 0 < t.2.2.1 / t.2.1 := div_pos hw hQ
    have hrpow : AnalyticAt ℝ
        (fun t : ℝ × ℝ × ℝ × Space S.count =>
          Real.rpow (t.2.2.1 / t.2.1) (S.exponent j : ℝ)) t :=
      analyticAt_rpow_comp (S.exponent j : ℝ) hbase hpos
    have hbranch : (fun t : ℝ × ℝ × ℝ × Space S.count =>
        slowProfiles S t.1 t.2.1 t.2.2.1 t.2.2.2 j) =
        fun t => t.2.2.2 j * Real.rpow (t.2.2.1 / t.2.1) (S.exponent j : ℝ) := by
      funext s
      unfold slowProfiles
      rw [if_neg he]
    rw [hbranch]
    exact hchi.mul hrpow

/-- Left-charge profiles are analytic at positive clocks. -/
theorem leftProfiles_analyticAt (E : ChargeList) (β : Fin E.count → ℚ)
    (t : ℝ × ℝ × ℝ × Space E.count) (j : Fin E.count)
    (hq : 0 < t.1) (hw : 0 < t.2.2.1) :
    AnalyticAt ℝ (fun t => additiveLeftProfiles E β t.1 t.2.1 t.2.2.1 t.2.2.2 j) t := by
  have hqproj : AnalyticAt ℝ (fun t : ℝ × ℝ × ℝ × Space E.count => t.1) t :=
    analyticAt_fst.comp analyticAt_id
  have hdproj : AnalyticAt ℝ (fun t : ℝ × ℝ × ℝ × Space E.count => t.2.1) t :=
    analyticAt_fst.comp (analyticAt_snd.comp analyticAt_id)
  have hwproj : AnalyticAt ℝ (fun t : ℝ × ℝ × ℝ × Space E.count => t.2.2.1) t :=
    analyticAt_fst.comp (analyticAt_snd.comp (analyticAt_snd.comp analyticAt_id))
  have heproj : AnalyticAt ℝ (fun t : ℝ × ℝ × ℝ × Space E.count => t.2.2.2) t :=
    analyticAt_snd.comp (analyticAt_snd.comp (analyticAt_snd.comp analyticAt_id))
  have heq_amp : (fun t : ℝ × ℝ × ℝ × Space E.count => t.2.2.2 j) =
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin E.count => ℝ) j) ∘
        (fun t => t.2.2.2) := by
    funext s
    simp [ContinuousLinearMap.proj_apply]
  have hampf : AnalyticAt ℝ (fun t : ℝ × ℝ × ℝ × Space E.count => t.2.2.2 j) t := by
    rw [heq_amp]
    exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin E.count => ℝ) j).analyticAt
      _).comp heproj
  have hbase : AnalyticAt ℝ
      (fun t : ℝ × ℝ × ℝ × Space E.count => t.2.2.1 / t.1) t :=
    hwproj.div hqproj (ne_of_gt hq)
  have hpos : 0 < t.2.2.1 / t.1 := div_pos hw hq
  have hrpow : AnalyticAt ℝ
      (fun t : ℝ × ℝ × ℝ × Space E.count =>
        Real.rpow (t.2.2.1 / t.1) (β j : ℝ)) t :=
    analyticAt_rpow_comp (β j : ℝ) hbase hpos
  have hact : AnalyticAt ℝ
      (fun t : ℝ × ℝ × ℝ × Space E.count =>
        t.2.2.1 + t.2.1 * t.1 * Real.log (t.2.2.1 / t.1)) t :=
    hwproj.add ((hdproj.mul hqproj).mul
      (AnalyticAt.comp (g := Real.log)
        (f := fun t : ℝ × ℝ × ℝ × Space E.count => t.2.2.1 / t.1) (x := t)
        (analyticAt_log hpos) hbase))
  have hexp : AnalyticAt ℝ (fun t : ℝ × ℝ × ℝ × Space E.count =>
      Real.exp (-((E.weight j : ℝ)) *
        (t.2.2.1 + t.2.1 * t.1 * Real.log (t.2.2.1 / t.1) - t.1))) t :=
    AnalyticAt.rexp (analyticAt_const.mul (hact.sub hqproj))
  have hbranch : (fun t : ℝ × ℝ × ℝ × Space E.count =>
      additiveLeftProfiles E β t.1 t.2.1 t.2.2.1 t.2.2.2 j) =
      fun t => t.2.2.2 j * Real.rpow (t.2.2.1 / t.1) (β j : ℝ) *
        Real.exp (-((E.weight j : ℝ)) *
          (t.2.2.1 + t.2.1 * t.1 * Real.log (t.2.2.1 / t.1) - t.1)) := by
    funext s
    unfold additiveLeftProfiles action
    ring_nf
  rw [hbranch]
  exact (hampf.mul hrpow).mul hexp

/-- Right-charge profiles are analytic at positive clocks. -/
theorem rightProfiles_analyticAt (H : ChargeList) (ν : Fin H.count → ℚ)
    (t : ℝ × ℝ × ℝ × ℝ × Space H.count) (j : Fin H.count)
    (hq : 0 < t.1) (hQ : 0 < t.2.1) (hw : 0 < t.2.2.2.1) :
    AnalyticAt ℝ (fun t => additiveRightProfiles H ν t.1 t.2.1 t.2.2.1 t.2.2.2.1
      t.2.2.2.2 j) t := by
  have hqproj : AnalyticAt ℝ (fun t : ℝ × ℝ × ℝ × ℝ × Space H.count => t.1) t :=
    analyticAt_fst.comp analyticAt_id
  have hQproj : AnalyticAt ℝ (fun t : ℝ × ℝ × ℝ × ℝ × Space H.count => t.2.1) t :=
    analyticAt_fst.comp (analyticAt_snd.comp analyticAt_id)
  have hdproj : AnalyticAt ℝ (fun t : ℝ × ℝ × ℝ × ℝ × Space H.count => t.2.2.1) t :=
    analyticAt_fst.comp (analyticAt_snd.comp (analyticAt_snd.comp analyticAt_id))
  have hwproj : AnalyticAt ℝ (fun t : ℝ × ℝ × ℝ × ℝ × Space H.count => t.2.2.2.1) t :=
    analyticAt_fst.comp
      (analyticAt_snd.comp (analyticAt_snd.comp (analyticAt_snd.comp analyticAt_id)))
  have heproj : AnalyticAt ℝ (fun t : ℝ × ℝ × ℝ × ℝ × Space H.count => t.2.2.2.2) t :=
    analyticAt_snd.comp
      (analyticAt_snd.comp (analyticAt_snd.comp (analyticAt_snd.comp analyticAt_id)))
  have heq_amp : (fun t : ℝ × ℝ × ℝ × ℝ × Space H.count => t.2.2.2.2 j) =
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin H.count => ℝ) j) ∘
        (fun t => t.2.2.2.2) := by
    funext s
    simp [ContinuousLinearMap.proj_apply]
  have hampf : AnalyticAt ℝ (fun t : ℝ × ℝ × ℝ × ℝ × Space H.count => t.2.2.2.2 j) t := by
    rw [heq_amp]
    exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin H.count => ℝ) j).analyticAt
      _).comp heproj
  have hbase : AnalyticAt ℝ
      (fun t : ℝ × ℝ × ℝ × ℝ × Space H.count => t.2.2.2.1 / t.2.1) t :=
    hwproj.div hQproj (ne_of_gt hQ)
  have hpos : 0 < t.2.2.2.1 / t.2.1 := div_pos hw hQ
  have hrpow : AnalyticAt ℝ
      (fun t : ℝ × ℝ × ℝ × ℝ × Space H.count =>
        Real.rpow (t.2.2.2.1 / t.2.1) (ν j : ℝ)) t :=
    analyticAt_rpow_comp (ν j : ℝ) hbase hpos
  have hqbase : AnalyticAt ℝ
      (fun t : ℝ × ℝ × ℝ × ℝ × Space H.count => t.2.2.2.1 / t.1) t :=
    hwproj.div hqproj (ne_of_gt hq)
  have hqpos : 0 < t.2.2.2.1 / t.1 := div_pos hw hq
  have hact : AnalyticAt ℝ
      (fun t : ℝ × ℝ × ℝ × ℝ × Space H.count =>
        t.2.2.2.1 + t.2.2.1 * t.1 * Real.log (t.2.2.2.1 / t.1)) t :=
    hwproj.add ((hdproj.mul hqproj).mul
      (AnalyticAt.comp (g := Real.log)
        (f := fun t : ℝ × ℝ × ℝ × ℝ × Space H.count => t.2.2.2.1 / t.1) (x := t)
        (analyticAt_log hqpos) hqbase))
  have hexp : AnalyticAt ℝ (fun t : ℝ × ℝ × ℝ × ℝ × Space H.count =>
      Real.exp (-((H.weight j : ℝ)) *
        (t.2.1 - (t.2.2.2.1 + t.2.2.1 * t.1 * Real.log (t.2.2.2.1 / t.1))))) t :=
    AnalyticAt.rexp (analyticAt_const.mul (hQproj.sub hact))
  have hbranch : (fun t : ℝ × ℝ × ℝ × ℝ × Space H.count =>
      additiveRightProfiles H ν t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2 j) =
      fun t => t.2.2.2.2 j * Real.rpow (t.2.2.2.1 / t.2.1) (ν j : ℝ) *
        Real.exp (-((H.weight j : ℝ)) *
          (t.2.1 - (t.2.2.2.1 + t.2.2.1 * t.1 * Real.log (t.2.2.2.1 / t.1)))) := by
    funext s
    unfold additiveRightProfiles action
    ring_nf
  rw [hbranch]
  exact (hampf.mul hrpow).mul hexp

end Hilbert16.PowerAnnuli
