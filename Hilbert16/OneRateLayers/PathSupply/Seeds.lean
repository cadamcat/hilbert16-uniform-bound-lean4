import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.BackgroundRealPoint
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.FlagPaths.PathConstruction
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.PathSupply.ChartContextData
import Hilbert16.OneRateLayers.PathSupply.ChartPath
import Hilbert16.OneRateLayers.PathSupply.Context
import Hilbert16.OneRateLayers.PathSupply.Interpolant
import Hilbert16.OneRateLayers.PathSupply.Pending.AngularRangeOpen
import Hilbert16.OneRateLayers.PathSupply.Pending.ChartBackgroundDefect
import Hilbert16.OneRateLayers.PathSupply.Pending.ExpInterpolantAnalytic
import Hilbert16.OneRateLayers.PathSupply.Pending.ExpInterpolantCompact
import Hilbert16.OneRateLayers.PathSupply.Pending.ExpInterpolantReal
import Hilbert16.OneRateLayers.PathSupply.RealRates
import Hilbert16.OneRateLayers.PathSupply.SeedBackgrounds
/-!
# Seed families through the anchors

Through every saturated target sequence of a planned request, the explicit flag
paths through a subsequence of the anchors carry real-symmetric ordinary
interpolants through the ordinary anchor values, the chart determinations and
the uniform angular geometry of the flag contour construction, cut to the
retained buffer heights of the chart rooms, and evaluations from the chart
coverage. They form an independent anchor family with common angular
controls, readiness on the forward rays of the request's backsteps, the real
rate bound `f_i ≤ 2 f_i'` of the path estimates, and selected chart paths.

Source: `02-flags.tex:288–407,581–774`; `03-separation.tex:78–112,1335–1374`;
`04-calculus.tex:34–77,90–158,704–794`.
-/

noncomputable section

namespace Hilbert16.OneRateLayers.PathSupply

open Set Filter Hilbert16.Blueprint

variable {a m n k : ℕ} {K : ScalarKernel a} {F : FlagSignature m k} {b : Space n}
  {model : PrimitiveCertificate K} {C : RealFlagCoordinates F n b}
  {A : PrimitiveFlagMap model C} {word : List (Fin a)} {array : PairedArray m n b}
  {E : FlagChartExtension C}

/-- The backstep of the seed paths of a request: the uniform contour rooms then
start at `anchor - backstep - 3`. -/
def seedBackstep (W : PacketRequest m n k b) : ℝ := 2 * (W.backstep + 3)

theorem seedBackstep_pos (W : PacketRequest m n k b) : 0 < seedBackstep W := by
  unfold seedBackstep; have := W.backstep_nonnegative; linarith

/-- The explicit flag paths through a subsequence of the anchors of the targets.
Source: `02-flags.tex:288–350`. -/
def seedPaths {Tag : Type} {Cr : PacketCore Tag F n b} {W : PacketRequest m n k b}
    (T : PacketTargets Cr W) : ExplicitFlagPaths T.flag (seedBackstep W) :=
  Hilbert16.FlagPaths.explicitFlagPaths T.flag T.flag_saturated (Fin.pos T.firstBand) _
    (seedBackstep_pos W).le

/-- The seed paths are defined on the half-plane right of their start, which lies before
`anchor - seedBackstep`. -/
theorem seedPaths_domain {Tag : Type} {Cr : PacketCore Tag F n b} {W : PacketRequest m n k b}
    (T : PacketTargets Cr W) (q : ℕ) :
    ((seedPaths T).path q).domain = {z | ((seedPaths T).path q).start < z.re} :=
  Hilbert16.FlagPaths.explicitFlagPaths_domain _ _ _ _ _ q

/-- A rate for exponential interpolants keeping their values in one compact subset of the
ordinary room on the strip of half width one. -/
def seedRate (W : PacketRequest m n k b) : ℝ :=
  Classical.choose (exists_expInterpolant_compact (b := b) W.ordinary)

theorem seedRate_compact (W : PacketRequest m n k b) : 0 < seedRate W ∧
    ∃ K : Set (ComplexSpace n), IsCompact K ∧ K ⊆ W.ordinary.larger ∧
      ∀ x : Space n, (fun j => (x j : ℂ)) ∈ W.ordinary.smaller → ∀ δ a : ℝ, 0 < δ →
        δ ≤ seedRate W → ∀ z : ℂ, |z.im| ≤ 1 → expInterpolant b x δ a z ∈ K :=
  Classical.choose_spec (exists_expInterpolant_compact (b := b) W.ordinary)

theorem seedRate_spec (W : PacketRequest m n k b) : 0 < seedRate W ∧
    ∀ (x : Space n), (fun j => (x j : ℂ)) ∈ W.ordinary.smaller →
      ∀ δ a : ℝ, 0 < δ → δ ≤ seedRate W → ∀ z : ℂ, |z.im| ≤ 1 →
        expInterpolant b x δ a z ∈ W.ordinary.larger := by
  obtain ⟨h0, K, -, hKL, hK⟩ := seedRate_compact W
  exact ⟨h0, fun x hx δ a hδ hδle z him => hKL (hK x hx δ a hδ hδle z him)⟩

/-- The ordinary interpolant of the `q`-th seed path: through the ordinary part of
its target point at its anchor, with a rate decreasing with the anchor so that
positive-order jets are uniformly small. Source: `02-flags.tex:338–350`. -/
def seedOrdinary {Tag : Type} {Cr : PacketCore Tag F n b} {W : PacketRequest m n k b}
    (T : PacketTargets Cr W) (q : ℕ) : ℂ → ComplexSpace n :=
  expInterpolant b (fun j => T.point ((seedPaths T).subsequence q) (Fin.castAdd k j))
    (seedRate W / (1 + |((seedPaths T).path q).anchor|)) ((seedPaths T).path q).anchor

/-- Chart variations of every Taylor order on one explicit family: one free
path per member with the chart backgrounds along the ordinary function as its
real backgrounds, one region of analyticity of the ordinary function, one
width, and for every order a controlled variation with these paths whose band
determinations are the chart determinations.
Source: `02-flags.tex:338–364,389–406`; `04-calculus.tex:141–173`. -/
structure ChartVariationSupply (E : FlagChartExtension C) {A' : FlagSequence F} {B : ℝ}
    (X₀ : ExplicitFlagPaths A' B) (f : ℕ → ℂ → ComplexSpace n) where
  path : ℕ → FreePath F
  region : ℕ → Set ℂ
  region_open : ∀ q, IsOpen (region q)
  analytic : ∀ q, AnalyticOnNhd ℂ (f q) (region q)
  region_strip : ∀ q, {z : ℂ | |z.im| < 1} ⊆ region q
  width : ℝ
  width_large : 4 ≤ width
  first : ℕ
  variations : ∀ J : ℕ, ∃ V : ControlledPathVariations X₀ J, V.width = width ∧ V.path = path ∧
    V.first = first ∧ ∀ q sign j, V.determination q sign j =
      chartDetermination E (V.path q) (f q) (region q) (region_open q) (analytic q)

/-- The chart paths of the seed paths: for every member, the free path of the seed
path with the chart backgrounds along the seed interpolant, started one unit before
the backstep of the seed paths (or at the explicit start, if later).
Source: `02-flags.tex:338–364`. -/
def SeedChartPaths (X : ChartDispersal A word array E) (R : PacketRequest m n k b)
    (T : PacketTargets X.core (X.plan R).working) (P : ℕ → FreePath F) : Prop :=
  ∀ q, (P q).domain = ((seedPaths T).path q).domain ∧
    (P q).start < ((seedPaths T).path q).anchor - seedBackstep (X.plan R).working ∧
    (P q).anchor = ((seedPaths T).path q).anchor ∧
    (P q).freeLog = ((seedPaths T).path q).freeLog ∧
    (P q).uncappedAnchor = ((seedPaths T).path q).uncappedAnchor ∧
    (P q).smallestNode = ((seedPaths T).path q).smallestNode ∧
    ∀ u, (P q).start < u → ∀ l,
      ((P q).referenceBackground u l : ℂ) = E.background (seedOrdinary T q u) l

/-- The seed paths carry chart paths. Source: `02-flags.tex:338–364`. -/
theorem exists_seedChartPaths (X : ChartDispersal A word array E) (R : PacketRequest m n k b)
    (T : PacketTargets X.core (X.plan R).working) : ∃ P, SeedChartPaths X R T P := by
  classical
  have hq : ∀ q, ∃ P : FreePath F, (P.domain = ((seedPaths T).path q).domain ∧
      P.start < ((seedPaths T).path q).anchor - seedBackstep (X.plan R).working ∧
      P.anchor = ((seedPaths T).path q).anchor ∧
      P.freeLog = ((seedPaths T).path q).freeLog ∧
      P.uncappedAnchor = ((seedPaths T).path q).uncappedAnchor ∧
      P.smallestNode = ((seedPaths T).path q).smallestNode ∧
      ∀ u, P.start < u → ∀ l,
        (P.referenceBackground u l : ℂ) = E.background (seedOrdinary T q u) l) := by
    intro q
    set P₀ := (seedPaths T).path q with hP₀
    set a := P₀.anchor with ha
    set s := max P₀.start (a - seedBackstep (X.plan R).working - 1) with hs_def
    have hback := (seedPaths T).backstep q
    have hsB : s < a - seedBackstep (X.plan R).working := max_lt hback (by linarith)
    have hsa : s < P₀.anchor := by have := seedBackstep_pos (X.plan R).working; linarith
    set x : Space n := fun j => T.point ((seedPaths T).subsequence q) (Fin.castAdd k j)
    set δ := seedRate (X.plan R).working / (1 + |a|) with hδ_def
    have hrate := seedRate_spec (X.plan R).working
    have hδpos : 0 < δ := div_pos hrate.1 (by positivity)
    have hδle : δ ≤ seedRate (X.plan R).working := div_le_self hrate.1.le (by have := abs_nonneg a; linarith)
    have hxs : (fun j => (x j : ℂ)) ∈ (X.plan R).working.ordinary.smaller :=
      T.ordinary_range ((seedPaths T).subsequence q)
    have hfq : seedOrdinary T q = expInterpolant b x δ a := rfl
    have hlarger : ∀ u : ℝ, seedOrdinary T q u ∈ (X.plan R).working.ordinary.larger := by
      intro u
      rw [hfq]
      exact hrate.2 x hxs δ a hδpos hδle u (by simp)
    obtain ⟨P, h1, h2, h3, h4, h5, h6, h7⟩ := exists_chartPath E P₀ (seedOrdinary T q)
      (s := s) (le_max_left _ _) hsa
      (fun u => ⟨X.ordinary_chart R (hlarger u), by
        rw [hfq]; exact expInterpolant_analyticAt b x δ a u⟩)
      (fun u l => by
        have hreal := expInterpolant_real b x δ a u
        set t : Space n := fun j => b j + (x j - b j) * Real.exp (-(δ * (u - a)) ^ 2)
        have hct : seedOrdinary T q u = fun j => (t j : ℂ) := by rw [hfq, hreal]
        have hball := X.ordinary_room R t (by rw [← hct]; exact hlarger u)
        have := E.real_agreement t hball l
        rw [hct]
        change (E.background (complexify t) l).im = 0
        rw [this, Complex.ofReal_im])
    exact ⟨P, h1, h2 ▸ hsB, h3, h4, h5, h6, fun u hu => h7 u (h2 ▸ hu)⟩
  choose P hP using hq
  exact ⟨P, hP⟩

/-- The chart backgrounds along the seed interpolants on chart paths of the seed paths are
controlled backgrounds of every order, with one constant for all members, on every open subset
of the strip of half width one half after `anchor - backstep`.
Source: `02-flags.tex:338–364,389–406`; `04-calculus.tex:141–173`. -/
theorem seed_controlledBackgrounds (X : ChartDispersal A word array E)
    (R : PacketRequest m n k b) (T : PacketTargets X.core (X.plan R).working)
    (P : ℕ → FreePath F) (hP : SeedChartPaths X R T P) (J : ℕ) :
    ∃ Cst : ℝ, 0 < Cst ∧ ∀ (q : ℕ) (l : Fin m) (D : Set ℂ), IsOpen D →
      D ⊆ {z | (P q).anchor - seedBackstep (X.plan R).working < z.re ∧ |z.im| < 1 / 2} →
      ∃ c : ControlledBackground J, c.domain = D ∧
        c.value = (fun z => E.background (seedOrdinary T q z) l) ∧
        c.reference = (fun u => ((P q).referenceBackground u l : ℂ)) ∧ c.constant ≤ Cst := by
  obtain ⟨hρ, K, hK, hKL, hKv⟩ := seedRate_compact (X.plan R).working
  obtain ⟨Cst, hC, hCst⟩ := controlledBackground_of_compact E hK
    (hKL.trans (X.ordinary_chart R)) J
  refine ⟨Cst, hC, fun q l D hD hDs => ?_⟩
  obtain ⟨hdom, hstart, hanchor, -, -, -, hbg⟩ := hP q
  have hδ : 0 < seedRate (X.plan R).working / (1 + |((seedPaths T).path q).anchor|) :=
    div_pos hρ (by positivity)
  have hδle : seedRate (X.plan R).working / (1 + |((seedPaths T).path q).anchor|) ≤
      seedRate (X.plan R).working :=
    div_le_self hρ.le (by have := abs_nonneg ((seedPaths T).path q).anchor; linarith)
  have hB := seedBackstep_pos (X.plan R).working
  refine hCst (seedOrdinary T q) ((P q).anchor - seedBackstep (X.plan R).working)
    (fun u => ((P q).referenceBackground u l : ℂ)) l D
    (fun z => expInterpolant_analyticAt b _ _ _ z) (fun z hz him => ?_) hD hDs ?_ ?_
  · exact hKv _ (T.ordinary_range _) _ _ hδ hδle z him
  · have h1 : ContDiff ℝ (J + 1) (fun u => (P q).referenceBackground u l) :=
      ((contDiff_apply ℝ ℝ l).comp (P q).referenceBackground_smooth).of_le (by exact_mod_cast le_top)
    exact Complex.ofRealCLM.contDiff.comp h1
  · intro w hw
    show ((P q).referenceBackground w l : ℂ) = E.background (seedOrdinary T q w) l
    exact hbg w (by linarith) l

/-- The broad ranges after `anchor - backstep` of the chart paths of the seed paths lie in
the domains of their free logarithms: the explicit free logarithms are entire, and the paths
start before `anchor - backstep`. Source: `02-flags.tex:305–320,389–397`. -/
theorem seed_ranges_domain (X : ChartDispersal A word array E) (R : PacketRequest m n k b)
    (T : PacketTargets X.core (X.plan R).working) (P : ℕ → FreePath F)
    (hP : SeedChartPaths X R T P) (q : ℕ) (j : Fin m) (width : ℝ) :
    angularRange (P q) j width ((P q).anchor - seedBackstep (X.plan R).working) ⊆
      (P q).domain := by
  obtain ⟨hdom, -, hanchor, -⟩ := hP q
  intro z hz
  rw [hdom, seedPaths_domain]
  refine lt_trans ?_ hz.1
  have h1 := ((seedPaths T).backstep q)
  rw [hanchor]
  linarith

/-- Far out along the seed paths the rates of all nodes, dependent ones included, exceed `8`
on the whole range after `anchor - backstep` of the chart paths, so their broad ranges of width
four lie in the strip of half width one half. Source: `02-flags.tex:366–407,540–553`. -/
theorem exists_seedFirst (X : ChartDispersal A word array E) (R : PacketRequest m n k b)
    (T : PacketTargets X.core (X.plan R).working) (P : ℕ → FreePath F)
    (hP : SeedChartPaths X R T P) :
    ∃ q₀ : ℕ, ∀ q, q₀ ≤ q → ∀ j : Fin m,
      angularRange (P q) j 4 ((P q).anchor - seedBackstep (X.plan R).working) ⊆
        {z | |z.im| < 1 / 2} := by
  set B := seedBackstep (X.plan R).working
  obtain ⟨Cst, hC, hCst⟩ := seed_controlledBackgrounds X R T P hP 1
  have hjet : ∀ q (l : Fin m) (r : ℕ), r ≤ 2 → ∀ u : ℝ, (P q).anchor - B < u →
      ‖realJet r (fun t => ((P q).referenceBackground t l : ℂ)) u‖ ≤ Cst := by
    intro q l r hr u hu
    have hDo : IsOpen {z : ℂ | (P q).anchor - B < z.re ∧ |z.im| < 1 / 2} :=
      (isOpen_lt continuous_const Complex.continuous_re).inter
        (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const)
    obtain ⟨c, hcd, -, hcr, hcC⟩ := hCst q l _ hDo subset_rfl
    have hmem : (u : ℂ) ∈ c.domain := by
      rw [hcd]; exact ⟨by simpa using hu, by simp⟩
    have h := c.realJetBound_at_real r hr u hmem
    rw [hcr] at h
    exact h.trans hcC
  have hdom : ∀ q, {z : ℂ | (P q).anchor - B < z.re} ⊆ (P q).domain := by
    intro q z hz
    obtain ⟨hd, -, ha, -⟩ := hP q
    rw [hd, seedPaths_domain]
    refine lt_trans ?_ (show (P q).anchor - B < z.re from hz)
    have h1 := (seedPaths T).backstep q
    rw [ha]
    linarith
  obtain ⟨q₀, hq₀⟩ := exists_rate_tail T.flag_saturated (seedPaths T) P
    (fun q => (hP q).2.2.2.1) (fun q => (hP q).2.2.1) (fun q => (hP q).2.2.2.2.1)
    (fun q => by rw [(hP q).2.2.1]; exact (hP q).2.1) hdom Cst hC hjet 8
  refine ⟨q₀, fun q hq j z hz => ?_⟩
  have h8 := hq₀ q hq j z.re hz.1
  have hlt := hz.2
  have hle : 4 / (P q).rate j z.re ≤ 1 / 2 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  show |z.im| < 1 / 2
  linarith

/-- The first seed member from which the broad ranges are controlled. -/
def seedFirst (X : ChartDispersal A word array E) (R : PacketRequest m n k b)
    (T : PacketTargets X.core (X.plan R).working) (P : ℕ → FreePath F)
    (hP : SeedChartPaths X R T P) : ℕ :=
  Classical.choose (exists_seedFirst X R T P hP)

/-- From the first controlled member on, the broad ranges of width four after
`anchor - backstep` of the chart paths of the seed paths lie in the strip of half width one
half. Source: `02-flags.tex:366–407,540–553`. -/
theorem seed_ranges_strip (X : ChartDispersal A word array E) (R : PacketRequest m n k b)
    (T : PacketTargets X.core (X.plan R).working) (P : ℕ → FreePath F)
    (hP : SeedChartPaths X R T P) (q : ℕ) (hq : seedFirst X R T P hP ≤ q) (j : Fin m) :
    angularRange (P q) j 4 ((P q).anchor - seedBackstep (X.plan R).working) ⊆
      {z | |z.im| < 1 / 2} :=
  Classical.choose_spec (exists_seedFirst X R T P hP) q hq j

/-- From the first controlled member on, the broad ranges of width four after
`anchor - backstep` of the chart paths of the seed paths lie in the domains of their free
logarithms and in the strip of half width one half.
Source: `02-flags.tex:305–320,389–397,540–553`. -/
theorem seed_ranges (X : ChartDispersal A word array E) (R : PacketRequest m n k b)
    (T : PacketTargets X.core (X.plan R).working) (P : ℕ → FreePath F)
    (hP : SeedChartPaths X R T P) (q : ℕ) (hq : seedFirst X R T P hP ≤ q) (j : Fin m) :
    angularRange (P q) j 4 ((P q).anchor - seedBackstep (X.plan R).working) ⊆
      (P q).domain ∩ {z | |z.im| < 1 / 2} :=
  fun _ hz => ⟨seed_ranges_domain X R T P hP q j 4 hz, seed_ranges_strip X R T P hP q hq j hz⟩

/-- Chart variations of every order on given chart paths of the seed paths: the chart
determinations along the seed interpolants (entire), on broad ranges of width four, with the
uniformly controlled chart backgrounds. Source: `02-flags.tex:305–364,389–406,540–553`. -/
theorem chartVariationSupply_of_paths (X : ChartDispersal A word array E)
    (R : PacketRequest m n k b) (T : PacketTargets X.core (X.plan R).working)
    (P : ℕ → FreePath F) (hP : SeedChartPaths X R T P) :
    ∃ S : ChartVariationSupply E (seedPaths T) (seedOrdinary T), S.path = P := by
  classical
  have hfa : ∀ q, AnalyticOnNhd ℂ (seedOrdinary T q) univ := fun q z _ =>
    expInterpolant_analyticAt b _ _ _ z
  obtain ⟨hρ, K, -, hKL, hKv⟩ := seedRate_compact (X.plan R).working
  have hB := seedBackstep_pos (X.plan R).working
  refine ⟨{ path := P
            region := fun _ => univ
            region_open := fun _ => isOpen_univ
            analytic := hfa
            region_strip := fun _ => subset_univ _
            width := 4
            width_large := le_rfl
            first := seedFirst X R T P hP
            variations := fun J => ?_ }, rfl⟩
  obtain ⟨Cst, hC, hCst⟩ := seed_controlledBackgrounds X R T P hP J
  have hc : ∀ (q : ℕ) (_ : Bool) (j l : Fin m), ∃ c : ControlledBackground J,
      c.domain = (if seedFirst X R T P hP ≤ q then
        angularRange (P q) j 4 ((P q).anchor - seedBackstep (X.plan R).working) else ∅) ∧
      c.value = (fun z => E.background (seedOrdinary T q z) l) ∧
      c.reference = (fun u => ((P q).referenceBackground u l : ℂ)) ∧ c.constant ≤ Cst := by
    intro q _ j l
    by_cases hq : seedFirst X R T P hP ≤ q
    · rw [if_pos hq]
      exact hCst q l _ (isOpen_angularRange _ j _ _ (by norm_num))
        (fun z hz => by
          have h2 : |z.im| < 1 / 2 := (seed_ranges X R T P hP q hq j hz).2
          exact ⟨hz.1, h2⟩)
    · rw [if_neg hq]
      exact hCst q l ∅ isOpen_empty (empty_subset _)
  choose c hcd hcv hcr hcC using hc
  have hval : ∀ q, seedFirst X R T P hP ≤ q → ∀ j z, z ∈ angularRange (P q) j 4 ((P q).anchor -
      seedBackstep (X.plan R).working) → seedOrdinary T q z ∈ E.domain := by
    intro q hq j z hz
    have hδ : 0 < seedRate (X.plan R).working / (1 + |((seedPaths T).path q).anchor|) :=
      div_pos hρ (by positivity)
    have hδle : seedRate (X.plan R).working / (1 + |((seedPaths T).path q).anchor|) ≤
        seedRate (X.plan R).working :=
      div_le_self hρ.le (by have := abs_nonneg ((seedPaths T).path q).anchor; linarith)
    exact X.ordinary_chart R (hKL (hKv _ (T.ordinary_range _) _ _ hδ hδle z
      (by have h2 : |z.im| < 1 / 2 := (seed_ranges X R T P hP q hq j hz).2; linarith)))
  exact ⟨{ path := P
           same_free := fun q => (hP q).2.2.2.1
           same_anchor := fun q => (hP q).2.2.1
           same_exceptional := fun q => (hP q).2.2.2.2.1
           backstep := fun q => by rw [(hP q).2.2.1]; exact (hP q).2.1
           first := seedFirst X R T P hP
           width := 4
           width_large := le_rfl
           constant := Cst
           constant_positive := hC
           determination := fun q _ _ =>
             chartDetermination E (P q) (seedOrdinary T q) univ isOpen_univ (hfa q)
           background := c
           path_domain := fun q _ j _ hz => seed_ranges_domain X R T P hP q j 4 hz
           domain := fun q hq _ j z hz => ⟨seed_ranges_domain X R T P hP q j 4 hz, mem_univ _,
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
theorem exists_chartVariationSupply (X : ChartDispersal A word array E)
    (R : PacketRequest m n k b) (T : PacketTargets X.core (X.plan R).working) :
    ∃ P, SeedChartPaths X R T P ∧
      ∃ S : ChartVariationSupply E (seedPaths T) (seedOrdinary T), S.path = P := by
  obtain ⟨P, hP⟩ := exists_seedChartPaths X R T
  exact ⟨P, hP, chartVariationSupply_of_paths X R T P hP⟩

end Hilbert16.OneRateLayers.PathSupply
