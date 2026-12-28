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
import Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreeProbeTests
import Hilbert16.OneRateLayers.PathSupply.RealRates
import Hilbert16.OneRateLayers.PathSupply.SeedBackgrounds
import Hilbert16.OneRateLayers.PathSupply.Seeds
import Hilbert16.TerminalAtlas.InitialChartCore
import Hilbert16.TerminalAtlas.Pending.InitialChartData.SeedPaths
/-! # Chart paths for exponential returns on forward strips -/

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
  probeRate probeInterpolant probeInterpolant_real analyticAt_probeInterpolant
  exists_chartPath_of_Ioi_probe
  from Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreeProbeTests

def ProbeChartPaths (R : PacketRequest m n k b)
    (T : PacketTargets (initialChartCore C hm E V hV hVsub) R) (σ₀ : ℕ → ℕ)
    {A' : FlagSequence F} (X₀ : ExplicitFlagPaths A' (seedBackstep R))
    (P : ℕ → FreePath F) : Prop :=
  ∀ q, (P q).domain = (X₀.path q).domain ∧
    (P q).start < (X₀.path q).anchor - seedBackstep R ∧
    (P q).anchor = (X₀.path q).anchor ∧
    (P q).freeLog = (X₀.path q).freeLog ∧
    (P q).uncappedAnchor = (X₀.path q).uncappedAnchor ∧
    (P q).smallestNode = (X₀.path q).smallestNode ∧
    ∀ u, (P q).start < u → ∀ l,
      ((P q).referenceBackground u l : ℂ) = E.background (probeOrdinary T σ₀ X₀ q u) l

theorem exists_probeChartPaths
    (R : PacketRequest m n k b) (T : PacketTargets (initialChartCore C hm E V hV hVsub) R) (hchart : R.ordinary.larger ⊆ E.domain)
    (hroom : ∀ t : Space n, complexify t ∈ R.ordinary.larger → t ∈ Metric.ball b E.radius)
    (σ₀ : ℕ → ℕ)
    {A' : FlagSequence F} (X₀ : ExplicitFlagPaths A' (seedBackstep R)) :
    ∃ P, ProbeChartPaths R T σ₀ X₀ P := by
  classical
  obtain ⟨_, _, K_c, _, hKL, hKv⟩ := probeRate_compact R
  have hq : ∀ q, ∃ P : FreePath F, P.domain = (X₀.path q).domain ∧
      P.start < (X₀.path q).anchor - seedBackstep R ∧
      P.anchor = (X₀.path q).anchor ∧
      P.freeLog = (X₀.path q).freeLog ∧
      P.uncappedAnchor = (X₀.path q).uncappedAnchor ∧
      P.smallestNode = (X₀.path q).smallestNode ∧
      ∀ u, P.start < u → ∀ l,
        (P.referenceBackground u l : ℂ) = E.background (probeOrdinary T σ₀ X₀ q u) l := by
    intro q
    set P₀ := X₀.path q
    have hB0 : 0 < seedBackstep R := seedBackstep_pos R
    set c := P₀.anchor - seedBackstep R - 1
    set s := max P₀.start (P₀.anchor - seedBackstep R - 1 / 2)
    have hback : P₀.start < P₀.anchor - seedBackstep R := X₀.backstep q
    have hcs : c < s := lt_of_lt_of_le (by dsimp [c]; linarith) (le_max_right _ _)
    have hsB : s < P₀.anchor - seedBackstep R := max_lt hback (by linarith)
    have hsa : s < P₀.anchor := by linarith
    set x : Space n := fun j => T.point (σ₀ q) (Fin.castAdd k j)
    set δ := probeMemberRate R X₀ q
    set τ := probeCenter X₀ q
    have hδpos : 0 < δ := probeMemberRate_pos R X₀ q
    have hδle : δ ≤ probeRate R := probeMemberRate_le R X₀ q
    have hδB : δ * (seedBackstep R + 2 + (q : ℝ)) ≤
        probeRate R :=
      probeMemberRate_mul_backstep_le R X₀ q
    have hBeff0 : 0 ≤ seedBackstep R + 2 + (q : ℝ) := by
      have := Nat.cast_nonneg (α := ℝ) q; linarith
    have hxs : (fun j => (x j : ℂ)) ∈ R.ordinary.smaller :=
      T.ordinary_range (σ₀ q)
    have hfq : probeOrdinary T σ₀ X₀ q = probeInterpolant b x δ τ := rfl
    have hlarger : ∀ u : ℝ, c < u →
        probeOrdinary T σ₀ X₀ q u ∈ R.ordinary.larger := by
      intro u hcu
      rw [hfq]
      refine hKL (hKv x hxs δ τ (seedBackstep R + 2 + (q : ℝ))
        hδpos hδle hBeff0 hδB (u : ℂ) ?_ (by simp))
      rw [Complex.ofReal_re]
      have hcu' : (X₀.path q).anchor - seedBackstep R - 1 < u := hcu
      have hτ : τ = (X₀.path q).anchor + (q : ℝ) := rfl
      linarith
    obtain ⟨P, h1, h2, h3, h4, h5, h6, h7⟩ :=
      exists_chartPath_of_Ioi_probe E P₀ (probeOrdinary T σ₀ X₀ q) hcs (le_max_left _ _) hsa
        (fun u hcu => ⟨hchart (hlarger u hcu), by
          rw [hfq]; exact analyticAt_probeInterpolant b x δ τ u⟩)
        (fun u hsu l => by
          have hcu : c < u := lt_trans hcs hsu
          have hreal := probeInterpolant_real b x δ τ u
          set t : Space n := fun j => b j + (x j - b j) * Real.exp (-δ * (u - τ))
          have hct : probeOrdinary T σ₀ X₀ q u = fun j => (t j : ℂ) := by rw [hfq, hreal]
          have hball := hroom t (by
            change (fun j => (t j : ℂ)) ∈ R.ordinary.larger
            rw [← hct]; exact hlarger u hcu)
          have := E.real_agreement t hball l
          rw [hct]
          change (E.background (complexify t) l).im = 0
          rw [this, Complex.ofReal_im])
    exact ⟨P, h1, h2 ▸ hsB, h3, h4, h5, h6, fun u hu => h7 u (h2 ▸ hu)⟩
  choose P hP using hq
  exact ⟨P, hP⟩

theorem probe_controlledBackgrounds
    (R : PacketRequest m n k b) (T : PacketTargets (initialChartCore C hm E V hV hVsub) R) (hchart : R.ordinary.larger ⊆ E.domain) (σ₀ : ℕ → ℕ)
    {A' : FlagSequence F} (X₀ : ExplicitFlagPaths A' (seedBackstep R))
    (P : ℕ → FreePath F) (hP : ProbeChartPaths R T σ₀ X₀ P) (J : ℕ) :
    ∃ Cst : ℝ, 0 < Cst ∧ ∀ (q : ℕ) (l : Fin m) (D : Set ℂ), IsOpen D →
      D ⊆ {z | (P q).anchor - seedBackstep R < z.re ∧ |z.im| < 1 / 2} →
      ∃ c : ControlledBackground J, c.domain = D ∧
        c.value = (fun z => E.background (probeOrdinary T σ₀ X₀ q z) l) ∧
        c.reference = (fun u => ((P q).referenceBackground u l : ℂ)) ∧ c.constant ≤ Cst := by
  obtain ⟨_, _, K_c, hK, hKL, hKv⟩ := probeRate_compact R
  obtain ⟨Cst, hC, hCst⟩ := controlledBackground_of_compact E hK
    (hKL.trans (hchart)) J
  refine ⟨Cst, hC, fun q l D hD hDs => ?_⟩
  obtain ⟨_, hstart, hanchor, -, -, -, hbg⟩ := hP q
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
  refine hCst (probeOrdinary T σ₀ X₀ q) ((P q).anchor - seedBackstep R)
    (fun u => ((P q).referenceBackground u l : ℂ)) l D
    (fun z => analyticAt_probeInterpolant b _ _ _ z) (fun z hzre him => ?_) hD hDs ?_ ?_
  · refine hKv _ (T.ordinary_range _) _ _ (seedBackstep R + 2 + (q : ℝ))
      hδ hδle hBeff0 hδB z ?_ him
    rw [hanchor] at hzre
    dsimp [probeCenter]
    linarith
  · have h1 : ContDiff ℝ (J + 1) (fun u => (P q).referenceBackground u l) :=
      ((contDiff_apply ℝ ℝ l).comp (P q).referenceBackground_smooth).of_le (by exact_mod_cast le_top)
    exact Complex.ofRealCLM.contDiff.comp h1
  · intro w hw
    show ((P q).referenceBackground w l : ℂ) = E.background (probeOrdinary T σ₀ X₀ q w) l
    exact hbg w (by linarith) l

theorem probe_ranges_domain
    (R : PacketRequest m n k b) (T : PacketTargets (initialChartCore C hm E V hV hVsub) R) (hchart : R.ordinary.larger ⊆ E.domain) (σ₀ : ℕ → ℕ)
    {A' : FlagSequence F} (X₀ : ExplicitFlagPaths A' (seedBackstep R))
    (hX₀_dom : ∀ q, (X₀.path q).domain = {z : ℂ | (X₀.path q).start < z.re})
    (P : ℕ → FreePath F) (hP : ProbeChartPaths R T σ₀ X₀ P)
    (q : ℕ) (j : Fin m) (width : ℝ) :
    angularRange (P q) j width ((P q).anchor - seedBackstep R) ⊆
      (P q).domain := by
  obtain ⟨hdom, -, hanchor, -⟩ := hP q
  intro z hz
  rw [hdom, hX₀_dom q]
  refine lt_trans ?_ hz.1
  have h1 := X₀.backstep q
  rw [hanchor]
  linarith

theorem exists_probeFirst
    (R : PacketRequest m n k b) (T : PacketTargets (initialChartCore C hm E V hV hVsub) R) (hchart : R.ordinary.larger ⊆ E.domain) (σ₀ : ℕ → ℕ)
    {A' : FlagSequence F} (hA' : Saturated A')
    (X₀ : ExplicitFlagPaths A' (seedBackstep R))
    (hX₀_dom : ∀ q, (X₀.path q).domain = {z : ℂ | (X₀.path q).start < z.re})
    (P : ℕ → FreePath F) (hP : ProbeChartPaths R T σ₀ X₀ P) :
    ∃ q₀ : ℕ, ∀ q, q₀ ≤ q → ∀ j : Fin m,
      angularRange (P q) j 4 ((P q).anchor - seedBackstep R) ⊆
        {z | |z.im| < 1 / 2} := by
  obtain ⟨Cst, hC, hCst⟩ := probe_controlledBackgrounds R T hchart σ₀ X₀ P hP 1
  have hjet : ∀ q (l : Fin m) (r : ℕ), r ≤ 2 → ∀ u : ℝ,
      (P q).anchor - seedBackstep R < u →
      ‖realJet r (fun t => ((P q).referenceBackground t l : ℂ)) u‖ ≤ Cst := by
    intro q l r hr u hu
    have hDo : IsOpen {z : ℂ |
        (P q).anchor - seedBackstep R < z.re ∧ |z.im| < 1 / 2} :=
      (isOpen_lt continuous_const Complex.continuous_re).inter
        (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const)
    obtain ⟨c, hcd, -, hcr, hcC⟩ := hCst q l _ hDo subset_rfl
    have hmem : (u : ℂ) ∈ c.domain := by
      rw [hcd]; exact ⟨by simpa using hu, by simp⟩
    have h := c.realJetBound_at_real r hr u hmem
    rw [hcr] at h
    exact h.trans hcC
  have hdom : ∀ q,
      {z : ℂ | (P q).anchor - seedBackstep R < z.re} ⊆ (P q).domain := by
    intro q z hz
    obtain ⟨hd, -, ha, -⟩ := hP q
    rw [hd, hX₀_dom q]
    refine lt_trans ?_ (show (P q).anchor - seedBackstep R < z.re from hz)
    have h1 := X₀.backstep q
    rw [ha]
    linarith
  obtain ⟨q₀, hq₀⟩ := exists_rate_tail hA' X₀ P
    (fun q => (hP q).2.2.2.1) (fun q => (hP q).2.2.1) (fun q => (hP q).2.2.2.2.1)
    (fun q => by rw [(hP q).2.2.1]; exact (hP q).2.1) hdom Cst hC hjet 8
  refine ⟨q₀, fun q hq j z hz => ?_⟩
  have h8 := hq₀ q hq j z.re hz.1
  have hlt := hz.2
  have hle : 4 / (P q).rate j z.re ≤ 1 / 2 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  show |z.im| < 1 / 2
  linarith

def probeFirst
    (R : PacketRequest m n k b) (T : PacketTargets (initialChartCore C hm E V hV hVsub) R) (hchart : R.ordinary.larger ⊆ E.domain) (σ₀ : ℕ → ℕ)
    {A' : FlagSequence F} (hA' : Saturated A')
    (X₀ : ExplicitFlagPaths A' (seedBackstep R))
    (hX₀_dom : ∀ q, (X₀.path q).domain = {z : ℂ | (X₀.path q).start < z.re})
    (P : ℕ → FreePath F) (hP : ProbeChartPaths R T σ₀ X₀ P) : ℕ :=
  Classical.choose (exists_probeFirst R T hchart σ₀ hA' X₀ hX₀_dom P hP)

theorem probe_ranges_strip
    (R : PacketRequest m n k b) (T : PacketTargets (initialChartCore C hm E V hV hVsub) R) (hchart : R.ordinary.larger ⊆ E.domain) (σ₀ : ℕ → ℕ)
    {A' : FlagSequence F} (hA' : Saturated A')
    (X₀ : ExplicitFlagPaths A' (seedBackstep R))
    (hX₀_dom : ∀ q, (X₀.path q).domain = {z : ℂ | (X₀.path q).start < z.re})
    (P : ℕ → FreePath F) (hP : ProbeChartPaths R T σ₀ X₀ P)
    (q : ℕ) (hq : probeFirst R T hchart σ₀ hA' X₀ hX₀_dom P hP ≤ q) (j : Fin m) :
    angularRange (P q) j 4 ((P q).anchor - seedBackstep R) ⊆
      {z | |z.im| < 1 / 2} :=
  Classical.choose_spec (exists_probeFirst R T hchart σ₀ hA' X₀ hX₀_dom P hP) q hq j

theorem probe_ranges
    (R : PacketRequest m n k b) (T : PacketTargets (initialChartCore C hm E V hV hVsub) R) (hchart : R.ordinary.larger ⊆ E.domain) (σ₀ : ℕ → ℕ)
    {A' : FlagSequence F} (hA' : Saturated A')
    (X₀ : ExplicitFlagPaths A' (seedBackstep R))
    (hX₀_dom : ∀ q, (X₀.path q).domain = {z : ℂ | (X₀.path q).start < z.re})
    (P : ℕ → FreePath F) (hP : ProbeChartPaths R T σ₀ X₀ P)
    (q : ℕ) (hq : probeFirst R T hchart σ₀ hA' X₀ hX₀_dom P hP ≤ q) (j : Fin m) :
    angularRange (P q) j 4 ((P q).anchor - seedBackstep R) ⊆
      (P q).domain ∩ {z | |z.im| < 1 / 2} :=
  fun _ hz =>
    ⟨probe_ranges_domain R T hchart σ₀ X₀ hX₀_dom P hP q j 4 hz,
     probe_ranges_strip R T hchart σ₀ hA' X₀ hX₀_dom P hP q hq j hz⟩


end Hilbert16.TerminalAtlas.InitialChartData
