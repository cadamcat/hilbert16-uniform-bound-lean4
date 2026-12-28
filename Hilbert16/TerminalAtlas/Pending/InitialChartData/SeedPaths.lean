import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.BackgroundRealPoint
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.PathSupply.ChartPath
import Hilbert16.OneRateLayers.PathSupply.Interpolant
import Hilbert16.OneRateLayers.PathSupply.Pending.ExpInterpolantAnalytic
import Hilbert16.OneRateLayers.PathSupply.Pending.ExpInterpolantReal
import Hilbert16.OneRateLayers.PathSupply.RealRates
import Hilbert16.OneRateLayers.PathSupply.SeedBackgrounds
import Hilbert16.OneRateLayers.PathSupply.Seeds
import Hilbert16.TerminalAtlas.InitialChartCore
/-! # Seed paths on the prescribed ordinary chart room -/

noncomputable section

namespace Hilbert16.TerminalAtlas.InitialChartData

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open Hilbert16.OneRateLayers.PathSupply
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : RealFlagCoordinates F n b} {hm : 0 < m} {E : FlagChartExtension C}
  {V : Set (Space k)} {hV : IsOpen V} {hVsub : V ⊆ C.freeDomain}

/-- Chart backgrounds over the explicit free paths through the targets. -/
def SeedChartPaths (R : PacketRequest m n k b)
    (T : PacketTargets (initialChartCore C hm E V hV hVsub) R) (P : ℕ → FreePath F) : Prop :=
  ∀ q, (P q).domain = ((seedPaths T).path q).domain ∧
    (P q).start < ((seedPaths T).path q).anchor - seedBackstep R ∧
    (P q).anchor = ((seedPaths T).path q).anchor ∧
    (P q).freeLog = ((seedPaths T).path q).freeLog ∧
    (P q).uncappedAnchor = ((seedPaths T).path q).uncappedAnchor ∧
    (P q).smallestNode = ((seedPaths T).path q).smallestNode ∧
    ∀ u, (P q).start < u → ∀ l,
      ((P q).referenceBackground u l : ℂ) = E.background (seedOrdinary T q u) l

/-- The seed paths carry chart paths. Source: `02-flags.tex:338–364`. -/
theorem exists_seedChartPaths (R : PacketRequest m n k b)
    (T : PacketTargets (initialChartCore C hm E V hV hVsub) R) (hchart : R.ordinary.larger ⊆ E.domain)
    (hroom : ∀ t : Space n, complexify t ∈ R.ordinary.larger →
      t ∈ Metric.ball b E.radius) : ∃ P, SeedChartPaths R T P := by
  classical
  have hq : ∀ q, ∃ P : FreePath F, (P.domain = ((seedPaths T).path q).domain ∧
      P.start < ((seedPaths T).path q).anchor - seedBackstep R ∧
      P.anchor = ((seedPaths T).path q).anchor ∧
      P.freeLog = ((seedPaths T).path q).freeLog ∧
      P.uncappedAnchor = ((seedPaths T).path q).uncappedAnchor ∧
      P.smallestNode = ((seedPaths T).path q).smallestNode ∧
      ∀ u, P.start < u → ∀ l,
        (P.referenceBackground u l : ℂ) = E.background (seedOrdinary T q u) l) := by
    intro q
    set P₀ := (seedPaths T).path q with hP₀
    set a := P₀.anchor with ha
    set s := max P₀.start (a - seedBackstep R - 1) with hs_def
    have hback := (seedPaths T).backstep q
    have hsB : s < a - seedBackstep R := max_lt hback (by linarith)
    have hsa : s < P₀.anchor := by have := seedBackstep_pos R; linarith
    set x : Space n := fun j => T.point ((seedPaths T).subsequence q) (Fin.castAdd k j)
    set δ := seedRate R / (1 + |a|) with hδ_def
    have hrate := seedRate_spec R
    have hδpos : 0 < δ := div_pos hrate.1 (by positivity)
    have hδle : δ ≤ seedRate R := div_le_self hrate.1.le (by have := abs_nonneg a; linarith)
    have hxs : (fun j => (x j : ℂ)) ∈ R.ordinary.smaller :=
      T.ordinary_range ((seedPaths T).subsequence q)
    have hfq : seedOrdinary T q = expInterpolant b x δ a := rfl
    have hlarger : ∀ u : ℝ, seedOrdinary T q u ∈ R.ordinary.larger := by
      intro u
      rw [hfq]
      exact hrate.2 x hxs δ a hδpos hδle u (by simp)
    obtain ⟨P, h1, h2, h3, h4, h5, h6, h7⟩ := exists_chartPath E P₀ (seedOrdinary T q)
      (s := s) (le_max_left _ _) hsa
      (fun u => ⟨hchart (hlarger u), by
        rw [hfq]; exact expInterpolant_analyticAt b x δ a u⟩)
      (fun u l => by
        have hreal := expInterpolant_real b x δ a u
        set t : Space n := fun j => b j + (x j - b j) * Real.exp (-(δ * (u - a)) ^ 2)
        have hct : seedOrdinary T q u = fun j => (t j : ℂ) := by rw [hfq, hreal]
        have hball := hroom t (by
          change (fun j => (t j : ℂ)) ∈ R.ordinary.larger
          rw [← hct]
          exact hlarger u)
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
theorem seed_controlledBackgrounds (R : PacketRequest m n k b) (T : PacketTargets (initialChartCore C hm E V hV hVsub) R) (hchart : R.ordinary.larger ⊆ E.domain)
    (P : ℕ → FreePath F) (hP : SeedChartPaths R T P) (J : ℕ) :
    ∃ Cst : ℝ, 0 < Cst ∧ ∀ (q : ℕ) (l : Fin m) (D : Set ℂ), IsOpen D →
      D ⊆ {z | (P q).anchor - seedBackstep R < z.re ∧ |z.im| < 1 / 2} →
      ∃ c : ControlledBackground J, c.domain = D ∧
        c.value = (fun z => E.background (seedOrdinary T q z) l) ∧
        c.reference = (fun u => ((P q).referenceBackground u l : ℂ)) ∧ c.constant ≤ Cst := by
  obtain ⟨hρ, K, hK, hKL, hKv⟩ := seedRate_compact R
  obtain ⟨Cst, hC, hCst⟩ := controlledBackground_of_compact E hK
    (hKL.trans (hchart)) J
  refine ⟨Cst, hC, fun q l D hD hDs => ?_⟩
  obtain ⟨hdom, hstart, hanchor, -, -, -, hbg⟩ := hP q
  have hδ : 0 < seedRate R / (1 + |((seedPaths T).path q).anchor|) :=
    div_pos hρ (by positivity)
  have hδle : seedRate R / (1 + |((seedPaths T).path q).anchor|) ≤
      seedRate R :=
    div_le_self hρ.le (by have := abs_nonneg ((seedPaths T).path q).anchor; linarith)
  have hB := seedBackstep_pos R
  refine hCst (seedOrdinary T q) ((P q).anchor - seedBackstep R)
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
theorem seed_ranges_domain (R : PacketRequest m n k b)
    (T : PacketTargets (initialChartCore C hm E V hV hVsub) R) (hchart : R.ordinary.larger ⊆ E.domain) (P : ℕ → FreePath F)
    (hP : SeedChartPaths R T P) (q : ℕ) (j : Fin m) (width : ℝ) :
    angularRange (P q) j width ((P q).anchor - seedBackstep R) ⊆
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
theorem exists_seedFirst (R : PacketRequest m n k b)
    (T : PacketTargets (initialChartCore C hm E V hV hVsub) R) (hchart : R.ordinary.larger ⊆ E.domain) (P : ℕ → FreePath F)
    (hP : SeedChartPaths R T P) :
    ∃ q₀ : ℕ, ∀ q, q₀ ≤ q → ∀ j : Fin m,
      angularRange (P q) j 4 ((P q).anchor - seedBackstep R) ⊆
        {z | |z.im| < 1 / 2} := by
  set B := seedBackstep R
  obtain ⟨Cst, hC, hCst⟩ := seed_controlledBackgrounds R T hchart P hP 1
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
def seedFirst (R : PacketRequest m n k b)
    (T : PacketTargets (initialChartCore C hm E V hV hVsub) R) (hchart : R.ordinary.larger ⊆ E.domain) (P : ℕ → FreePath F)
    (hP : SeedChartPaths R T P) : ℕ :=
  Classical.choose (exists_seedFirst R T hchart P hP)

/-- From the first controlled member on, the broad ranges of width four after
`anchor - backstep` of the chart paths of the seed paths lie in the strip of half width one
half. Source: `02-flags.tex:366–407,540–553`. -/
theorem seed_ranges_strip (R : PacketRequest m n k b)
    (T : PacketTargets (initialChartCore C hm E V hV hVsub) R) (hchart : R.ordinary.larger ⊆ E.domain) (P : ℕ → FreePath F)
    (hP : SeedChartPaths R T P) (q : ℕ) (hq : seedFirst R T hchart P hP ≤ q) (j : Fin m) :
    angularRange (P q) j 4 ((P q).anchor - seedBackstep R) ⊆
      {z | |z.im| < 1 / 2} :=
  Classical.choose_spec (exists_seedFirst R T hchart P hP) q hq j

/-- From the first controlled member on, the broad ranges of width four after
`anchor - backstep` of the chart paths of the seed paths lie in the domains of their free
logarithms and in the strip of half width one half.
Source: `02-flags.tex:305–320,389–397,540–553`. -/
theorem seed_ranges (R : PacketRequest m n k b)
    (T : PacketTargets (initialChartCore C hm E V hV hVsub) R) (hchart : R.ordinary.larger ⊆ E.domain) (P : ℕ → FreePath F)
    (hP : SeedChartPaths R T P) (q : ℕ) (hq : seedFirst R T hchart P hP ≤ q) (j : Fin m) :
    angularRange (P q) j 4 ((P q).anchor - seedBackstep R) ⊆
      (P q).domain ∩ {z | |z.im| < 1 / 2} :=
  fun _ hz => ⟨seed_ranges_domain R T hchart P hP q j 4 hz, seed_ranges_strip R T hchart P hP q hq j hz⟩


end Hilbert16.TerminalAtlas.InitialChartData
