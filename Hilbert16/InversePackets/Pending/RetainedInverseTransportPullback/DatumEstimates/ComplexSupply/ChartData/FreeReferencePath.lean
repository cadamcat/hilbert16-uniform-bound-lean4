import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.LowerJetInterpolant
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationDatum
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationRequest
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.ChartData.InterpolantPath
import Hilbert16.OneRateLayers.PathSupply.Pending.ChartBackgroundGlobal
import Hilbert16.OneRateLayers.PathSupply.Pending.FlagLogReal
import Hilbert16.OneRateLayers.PathSupply.Pending.FlagLogSmoothReal
import Hilbert16.OneRateLayers.Pending.FlagLogDependent
import Hilbert16.OneRateLayers.Pending.FlagLogFree
/-! # Global free references of the interpolated chart paths -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.InversePackets.DatumEstimates

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open Hilbert16.OneRateLayers.PathSupply
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : RealFlagCoordinates F n b}

/-- Retain the original real free references at every real argument while
recomputing chart backgrounds and dependent logarithms. This also retains
free reference scales at points before the new start.
Source: 02-flags.tex:288–364; 04-calculus.tex:141–173. -/
theorem exists_chartPath_with_global_background (E : FlagChartExtension C)
    (P₀ : FreePath F) (f : ℂ → ComplexSpace n)
    {s : ℝ} (hs : P₀.start ≤ s) (hsa : s < P₀.anchor)
    (hf : ∀ u : ℝ, f u ∈ E.domain ∧ AnalyticAt ℂ f u)
    (hreal : ∀ u : ℝ, ∀ l, (E.background (f u) l).im = 0) :
    ∃ P : FreePath F, P.domain = P₀.domain ∧ P.start = s ∧ P.anchor = P₀.anchor ∧
      P.freeLog = P₀.freeLog ∧ P.uncappedAnchor = P₀.uncappedAnchor ∧
      P.smallestNode = P₀.smallestNode ∧
      (∀ l u, P.referenceLog (F.freeNode l) u = P₀.referenceLog (F.freeNode l) u) ∧
      ∀ u l, (P.referenceBackground u l : ℂ) = E.background (f u) l := by
  classical
  set bg : ℝ → Space m := fun u l => (E.background (f u) l).re with hbg
  have hbg_smooth : ContDiff ℝ ⊤ bg := contDiff_pi.2 fun l => chartBackground_re_contDiff E hf l
  set freeRef : ℝ → Fin k → ℝ := fun u l => P₀.referenceLog (F.freeNode l) u with hfreeRef
  set L : Fin m → ℝ → ℝ := fun i u =>
    (flagLogVector F (fun l => (bg u l : ℂ)) (fun l => (freeRef u l : ℂ)) i).re with hL
  have hL_smooth : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (L i) := by
    intro i
    have hB : ContDiff ℝ (⊤ : ℕ∞) (fun u => fun l => (bg u l : ℂ)) :=
      contDiff_pi.2 fun l => Complex.ofRealCLM.contDiff.comp ((contDiff_pi.1 hbg_smooth l).of_le le_top)
    have hlam : ContDiff ℝ (⊤ : ℕ∞) (fun u => fun l => (freeRef u l : ℂ)) :=
      contDiff_pi.2 fun l => Complex.ofRealCLM.contDiff.comp (P₀.referenceLog_smooth _)
    exact Complex.reCLM.contDiff.comp (flagLogVector_contDiff F hB hlam i)
  have hL_free : ∀ (l : Fin k) u, L (F.freeNode l) u = P₀.referenceLog (F.freeNode l) u := by
    intro l u
    simp only [hL, flagLogVector_free, Complex.ofReal_re, hfreeRef]
  have hL_real : ∀ i u, ((L i u : ℝ) : ℂ) =
      flagLogVector F (fun l => (bg u l : ℂ)) (fun l => (freeRef u l : ℂ)) i := by
    intro i u
    apply Complex.ext
    · simp [hL]
    · simp only [Complex.ofReal_im]
      exact (flagLogVector_im_eq_zero F (bg u) (freeRef u) i).symm
  have hdep : ∀ i u, i ∉ Set.range F.freeNode →
      L i u = ∑ j, F.coefficient i j * Real.exp (L j u) + bg u i := by
    intro i u hi
    have h := flagLogVector_dependent F (fun l => (bg u l : ℂ)) (fun l => (freeRef u l : ℂ)) hi
    rw [← hL_real i u] at h
    simp_rw [← hL_real _ u] at h
    have h' := congrArg Complex.re h
    simp only [Complex.ofReal_re, Complex.add_re, Complex.re_sum] at h'
    rw [h']
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Complex.ofReal_exp, ← Complex.ofReal_mul, Complex.ofReal_re]
  obtain ⟨l₀, hl₀⟩ := P₀.smallest_free
  refine ⟨{
    domain := P₀.domain
    domain_open := P₀.domain_open
    start := s
    ray := fun u hu => P₀.ray u (lt_of_le_of_lt hs hu)
    anchor := P₀.anchor
    anchor_after_start := hsa
    freeLog := P₀.freeLog
    freeLog_analytic := P₀.freeLog_analytic
    freeLog_real := fun u hu => P₀.freeLog_real u (lt_of_le_of_lt hs hu)
    referenceBackground := bg
    referenceBackground_smooth := hbg_smooth.of_le le_top
    referenceLog := L
    referenceLog_smooth := hL_smooth
    free_agreement := fun i u hu => by
      rw [hL_free]; exact P₀.free_agreement i u (lt_of_le_of_lt hs hu)
    dependent_agreement := fun i u _ hi => hdep i u hi
    smallestNode := P₀.smallestNode
    smallest_last := P₀.smallest_last
    smallest_free := P₀.smallest_free
    smallest_log := fun u hu => by
      rw [← hl₀, hL_free, hl₀]; exact P₀.smallest_log u (lt_of_le_of_lt hs hu)
    uncappedAnchor := P₀.uncappedAnchor
    uncapped_positive := P₀.uncapped_positive }, rfl, rfl, rfl, rfl, rfl, rfl, hL_free, ?_⟩
  intro u l
  show (((E.background (f u) l).re : ℝ) : ℂ) = E.background (f u) l
  apply Complex.ext
  · simp
  · simp only [Complex.ofReal_im]; exact (hreal u l).symm

/-- The chart backgrounds agree with the ordinary function along the
forward ray of the retained free references. -/
theorem exists_chartPath_with_free_references (E : FlagChartExtension C)
    (P₀ : FreePath F) (f : ℂ → ComplexSpace n)
    {s : ℝ} (hs : P₀.start ≤ s) (hsa : s < P₀.anchor)
    (hf : ∀ u : ℝ, f u ∈ E.domain ∧ AnalyticAt ℂ f u)
    (hreal : ∀ u : ℝ, ∀ l, (E.background (f u) l).im = 0) :
    ∃ P : FreePath F, P.domain = P₀.domain ∧ P.start = s ∧ P.anchor = P₀.anchor ∧
      P.freeLog = P₀.freeLog ∧ P.uncappedAnchor = P₀.uncappedAnchor ∧
      P.smallestNode = P₀.smallestNode ∧
      (∀ l u, P.referenceLog (F.freeNode l) u = P₀.referenceLog (F.freeNode l) u) ∧
      ∀ u, s < u → ∀ l,
        (P.referenceBackground u l : ℂ) = E.background (f u) l := by
  obtain ⟨P, hd, hs, ha, hfree, he, hm, href, hbg⟩ :=
    exists_chartPath_with_global_background E P₀ f hs hsa hf hreal
  exact ⟨P, hd, hs, ha, hfree, he, hm, href, fun u _ l => hbg u l⟩

/-- The free formulas and every cap test are unchanged when the whole free
logarithms, their total real references, anchor and exceptional data agree.
The original flag sequence, selected index, backstep and tunings are retained.
Source: 02-flags.tex:288–336,429–487; 03-separation.tex:959–980. -/
theorem globalFreeNodeRule_of_retained_free_data (seq : FlagSequence F) (q : ℕ)
    (old next : FreePath F) (B : ℝ) (tuning : Fin k → ℝ) (l : Fin k)
    (freeLog : next.freeLog = old.freeLog) (anchor : next.anchor = old.anchor)
    (uncapped : next.uncappedAnchor = old.uncappedAnchor)
    (references : ∀ i u, next.referenceLog (F.freeNode i) u =
      old.referenceLog (F.freeNode i) u)
    (rule : GlobalFreeNodeRule seq q old B tuning l) :
    GlobalFreeNodeRule seq q next B tuning l := by
  simpa only [GlobalFreeNodeRule, FreePath.scale, freeLog, anchor, uncapped, references]
    using rule

/-- The same coherent free-node certificate survives the change of chart
backgrounds, including cap bounds at their original backsteps.
Source: 02-flags.tex:288–336,389–392,429–487. -/
theorem followsFreeRules_of_retained_free_data (old next : FreePath F)
    (freeLog : next.freeLog = old.freeLog) (anchor : next.anchor = old.anchor)
    (uncapped : next.uncappedAnchor = old.uncappedAnchor)
    (references : ∀ i u, next.referenceLog (F.freeNode i) u =
      old.referenceLog (F.freeNode i) u) (rules : FollowsFreeRules old) :
    FollowsFreeRules next := by
  obtain ⟨seq, q, B, tuning, h⟩ := rules
  exact ⟨seq, q, B, tuning, fun l =>
    globalFreeNodeRule_of_retained_free_data seq q old next B tuning l
      freeLog anchor uncapped references (h l)⟩

/-- The selected interpolant supplies the chart background at every
real coordinate and retains the full free-node certificate.
Source: 02-flags.tex:288–364; 04-calculus.tex:695–794. -/
theorem chartInterpolant_path_with_global_background {a : ℕ} {K : ScalarKernel a}
    {model : PrimitiveCertificate K} {A : PrimitiveFlagMap model C}
    {word : List (Fin a)} {E : FlagChartExtension C} {V : Set (Space k)}
    (P : ChartFramePacket A word E V) (T : PacketRequest m n k b)
    {Q : OrdinaryInterpolationRequest n b}
    (room : Q.room = (P.data.plan T).working.ordinary)
    {D : OrdinaryInterpolationDatum Q} {c c₀ M : ℝ}
    (I : LowerJetInterpolant Q D c c₀ M) (old : FreePath F) (rules : FollowsFreeRules old) :
    ∃ next : FreePath F, next.domain = old.domain ∧ next.start = old.start ∧
      next.anchor = old.anchor ∧ next.freeLog = old.freeLog ∧
      next.uncappedAnchor = old.uncappedAnchor ∧ next.smallestNode = old.smallestNode ∧
      (∀ l u, next.referenceLog (F.freeNode l) u = old.referenceLog (F.freeNode l) u) ∧
      FollowsFreeRules next ∧
      ∀ u l,
        (next.referenceBackground u l : ℂ) = E.background (I.test.value u) l := by
  have hf : ∀ u : ℝ, I.test.value u ∈ E.domain ∧ AnalyticAt ℂ I.test.value u := by
    intro u
    have h := chartInterpolant_real_source P T room I u
    exact ⟨h.2.1, h.2.2.1⟩
  have hreal : ∀ u : ℝ, ∀ l, (E.background (I.test.value u) l).im = 0 :=
    fun u => (chartInterpolant_real_source P T room I u).2.2.2
  obtain ⟨next, hd, hs, ha, hl, hu, hm, href, hbg⟩ :=
    exists_chartPath_with_global_background E old I.test.value le_rfl old.anchor_after_start hf hreal
  exact ⟨next, hd, hs, ha, hl, hu, hm, href,
    followsFreeRules_of_retained_free_data old next hl ha hu href rules, hbg⟩

/-- The selected interpolant supplies a chart path retaining all real free
references and the original free-node certificate, rather than assuming
new path or cap-control services.
Source: 02-flags.tex:288–364; 04-calculus.tex:695–794. -/
theorem chartInterpolant_path_with_free_rules {a : ℕ} {K : ScalarKernel a}
    {model : PrimitiveCertificate K} {A : PrimitiveFlagMap model C}
    {word : List (Fin a)} {E : FlagChartExtension C} {V : Set (Space k)}
    (P : ChartFramePacket A word E V) (T : PacketRequest m n k b)
    {Q : OrdinaryInterpolationRequest n b}
    (room : Q.room = (P.data.plan T).working.ordinary)
    {D : OrdinaryInterpolationDatum Q} {c c₀ M : ℝ}
    (I : LowerJetInterpolant Q D c c₀ M) (old : FreePath F) (rules : FollowsFreeRules old) :
    ∃ next : FreePath F, next.domain = old.domain ∧ next.start = old.start ∧
      next.anchor = old.anchor ∧ next.freeLog = old.freeLog ∧
      next.uncappedAnchor = old.uncappedAnchor ∧ next.smallestNode = old.smallestNode ∧
      (∀ l u, next.referenceLog (F.freeNode l) u = old.referenceLog (F.freeNode l) u) ∧
      FollowsFreeRules next ∧
      ∀ u, old.start < u → ∀ l,
        (next.referenceBackground u l : ℂ) = E.background (I.test.value u) l := by
  obtain ⟨next, domain, start, anchor, free, uncapped, smallest, reference, certificate, background⟩ :=
    chartInterpolant_path_with_global_background P T room I old rules
  exact ⟨next, domain, start, anchor, free, uncapped, smallest, reference, certificate,
    fun u _ l => background u l⟩

end Hilbert16.InversePackets.DatumEstimates
