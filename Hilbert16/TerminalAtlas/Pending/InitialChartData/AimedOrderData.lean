import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.FlagPaths.PathEstimates
import Hilbert16.OneRateLayers.PathSupply.ChartContextData
import Hilbert16.OneRateLayers.PathSupply.Interpolant
import Hilbert16.OneRateLayers.PathSupply.PathStart
import Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreeAimedTests
import Hilbert16.OneRateLayers.PathSupply.Seeds
import Hilbert16.TerminalAtlas.InitialChartCore
import Hilbert16.TerminalAtlas.Pending.InitialChartData.AimedControlledGeometry
import Hilbert16.TerminalAtlas.Pending.InitialChartData.AimedTestGeometry
import Hilbert16.TerminalAtlas.Pending.InitialChartData.FamilyCommonStarts
import Hilbert16.TerminalAtlas.Pending.InitialChartData.FamilyOrderData
/-! # Later-order controls on the actual aimed tests -/

noncomputable section

namespace Hilbert16.TerminalAtlas.InitialChartData

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open Hilbert16.OneRateLayers.PathSupply
open scoped Topology

open private aimedCeiling aimedOrdinary aimedRate aimedRate_pos aimedRate_le aimedCenter
  seedJet_bounds_aimed ordinaryRoom_bounded aimed_estimates aimed_backgrounds
  pathEstimates_transfer pathEstimates_wS pathEstimates_transfer_bounds
  norm_deriv_expInterpolant_le
  from Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreeAimedTests

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : RealFlagCoordinates F n b} {hm : 0 < m} {E : FlagChartExtension C}
  {V : Set (Space k)} {hV : IsOpen V} {hVsub : V ⊆ C.freeDomain}

/-- The exact clipped paths and retained source regions supply every fixed
order, with uniform controls after finitely many exceptional members. -/
theorem aimedOrderData_exists
    (R : PacketRequest m n k b) (T : PacketTargets (initialChartCore C hm E V hV hVsub) R)
    (σ₀ : ℕ → ℕ) {A' : FlagSequence F} (hA' : Saturated A')
    (X₀ : ExplicitFlagPaths A' (seedBackstep R))
    (Sup : ChartVariationSupply E X₀ (aimedOrdinary T σ₀ X₀))
    {J : ℕ} (V : ControlledPathVariations X₀ J) (hVw : V.width = Sup.width)
    (hVp : V.path = Sup.path) (hVf : V.first = Sup.first)
    {U : UniformPathEstimates V (R.jetOrder + R.taylorOrder)}
    (UC : UniformContourConstruction U R.minimumSideWeight 2 (aimedCeiling R))
    (q₀ : ℕ) (hq₀ : UC.first ≤ q₀) (Tf : ControlledPacketTests F b R ℕ)
    (ht : ∀ i, AimedGeometrySpec R T σ₀ X₀ UC (i + q₀) (Tf.test i))
    (hpath : ∀ i, ∃ (hs : (V.path (i + q₀)).start ≤
        (V.path (i + q₀)).anchor - R.backstep)
      (hsa : (V.path (i + q₀)).anchor - R.backstep < (V.path (i + q₀)).anchor),
      (Tf.test i).path = FreePath.withStart (V.path (i + q₀))
        ((V.path (i + q₀)).anchor - R.backstep) hs hsa)
    (hCx : ∀ i, ∃ Cx : ChartPathContext E (Tf.test i).path (Tf.test i).ordinary.value,
      Cx.region = Sup.region (i + q₀) ∧ ∀ sign j,
        (Tf.test i).geometry.determination sign j = chartDetermination E (Tf.test i).path
          (Tf.test i).ordinary.value Cx.region Cx.region_open Cx.analytic)
    (N' : ℕ) : ∃ J', N' + 2 ≤ J' ∧
      Nonempty (FamilyOrderData E Tf.test N' J' Sup.width) := by
  classical
  have hB0 := seedBackstep_pos R
  have hfirst : ∀ i, UC.first ≤ i + q₀ := fun i => by omega
  obtain ⟨Kb, _, hKb⟩ := ordinaryRoom_bounded R.ordinary
  obtain ⟨J', hJ', hU'⟩ := Packages.flag_path_estimates_proof hA' hB0.le X₀ N'
  obtain ⟨V', hV'w, hV'p, hV'f, hV'd⟩ := Sup.variations J'
  obtain ⟨U'⟩ := hU' V'
  obtain ⟨μ', M', hM', hjets'⟩ := seedJet_bounds_aimed (seedRate R) Kb
    (seedRate_spec R).1 N'
  have hjet' : ∀ (i : ℕ) (j : Fin n) (r : ℕ), r ≤ N' → ∀ u : ℝ, 0 < r →
      ‖realJet r (fun v => ((Tf.test i).ordinary.real_reference v j : ℂ)) u‖ ≤ μ'.value u := by
    intro i j r hr u hr0
    rw [(ht i).ord_real_ref]
    have hbd := hKb _ (T.ordinary_range (σ₀ (i + q₀))) j
    exact ((hjets' (b j) (T.point (σ₀ (i + q₀)) (Fin.castAdd k j) - b j)
      (aimedCenter X₀ (i + q₀)) (aimedRate R X₀ (i + q₀))
      (aimedRate_pos R X₀ (i + q₀)) le_rfl hbd.2 hbd.1 r u hr).2 hr0)
  choose Cx hCxreg hCxdet using hCx
  have hVV : ∀ q, V.path q = Sup.path q := fun q => congrFun hVp q
  have hVV' : ∀ q, V'.path q = V.path q := fun q => (congrFun hV'p q).trans (hVV q).symm
  have hanch : ∀ q, (V'.path q).anchor = (V.path q).anchor := fun q =>
    (V'.same_anchor q).trans (V.same_anchor q).symm
  have hqS : ∀ i : ℕ, Sup.first ≤ i + q₀ := fun i =>
    hVf ▸ U.first_after.trans (UC.first_after.trans (hfirst i))
  have hwa : ∀ i : ℕ, (Tf.test i).workingAnchor = (V.path (i + q₀)).anchor :=
    fun i => (ht i).workingAnchor_eq
  have hdom : ∀ (i : ℕ) (z : ℂ), z ∈ (Tf.test i).ordinary.domain ↔ |z.im| < 1 := fun i z => by
    rw [(ht i).ord_domain]; exact Iff.rfl
  -- every member: estimates of order N' from an aimed start
  have hexc : ∀ i : ℕ, ∃ S : ℝ, (Tf.test i).workingAnchor ≤ S ∧
      ∃ H : PathEstimates (Tf.test i).path (fun _ _ => chartDetermination E (Tf.test i).path
        (Tf.test i).ordinary.value (Cx i).region (Cx i).region_open (Cx i).analytic) N' Sup.width S,
        True := by
    intro i
    obtain ⟨S, hS, ⟨H⟩⟩ := aimed_estimates hA' Sup (i + q₀) (hqS i) N' (Tf.test i).workingAnchor
    obtain ⟨hs, hsa, hpe⟩ := hpath i
    refine ⟨S, hS, ?_, trivial⟩
    exact pathEstimates_transfer (Sup.region_open (i + q₀)) (Cx i).region_open
      (Sup.analytic (i + q₀)) (Cx i).analytic rfl hpe.symm (ht i).ord_value.symm
      (hCxreg i).symm rfl
      (pathEstimates_wS (pathEstimates_transfer (Sup.region_open (i + q₀)) (Sup.region_open (i + q₀))
        (Sup.analytic (i + q₀)) (Sup.analytic (i + q₀)) rfl (hVV (i + q₀)).symm rfl rfl rfl H)
        hs hsa)
  -- uniform members: estimates of order N' from the uniform variation, with its bounds
  have hunif : ∀ i : ℕ, U'.first ≤ i + q₀ → ∃ H : PathEstimates (Tf.test i).path (fun _ _ =>
      chartDetermination E (Tf.test i).path (Tf.test i).ordinary.value (Cx i).region (Cx i).region_open
        (Cx i).analytic) N' Sup.width ((V'.path (i + q₀)).anchor - seedBackstep R),
      H.constant ≤ U'.constant ∧ H.polylogPower ≤ U'.polylogPower ∧
      (∀ u, H.error.value u ≤ U'.error.value u) ∧
      ∀ power u, (H.exceptional_error power).value u ≤ (U'.exceptional_error power).value u := by
    intro i hi
    obtain ⟨hs, hsa, hpe⟩ := hpath i
    have hD0 : V'.determination (i + q₀) = fun _ _ => chartDetermination E (V'.path (i + q₀))
        (aimedOrdinary T σ₀ X₀ (i + q₀)) (Sup.region (i + q₀)) (Sup.region_open (i + q₀))
        (Sup.analytic (i + q₀)) :=
      funext fun sign => funext fun j => hV'd (i + q₀) sign j
    set H1 := pathEstimates_transfer (Sup.region_open (i + q₀)) (Sup.region_open (i + q₀))
      (Sup.analytic (i + q₀)) (Sup.analytic (i + q₀)) hD0 (hVV' (i + q₀)) rfl rfl hV'w
      (U'.estimate (i + q₀) hi) with hH1
    set H2 := pathEstimates_wS H1 hs hsa with hH2
    set H3 := pathEstimates_transfer (Sup.region_open (i + q₀)) (Cx i).region_open
      (Sup.analytic (i + q₀)) (Cx i).analytic rfl hpe.symm (ht i).ord_value.symm
      (hCxreg i).symm rfl H2 with hH3
    have s1 := pathEstimates_transfer_bounds (Sup.region_open (i + q₀))
      (Sup.region_open (i + q₀)) (Sup.analytic (i + q₀)) (Sup.analytic (i + q₀)) hD0
      (hVV' (i + q₀)) rfl rfl hV'w (U'.estimate (i + q₀) hi)
    have s3 := pathEstimates_transfer_bounds (Sup.region_open (i + q₀)) (Cx i).region_open
      (Sup.analytic (i + q₀)) (Cx i).analytic rfl hpe.symm (ht i).ord_value.symm
      (hCxreg i).symm rfl H2
    refine ⟨H3, ?_, ?_, ?_, ?_⟩
    · calc H3.constant = H2.constant := s3.1
        _ = H1.constant := rfl
        _ = (U'.estimate (i + q₀) hi).constant := s1.1
        _ ≤ U'.constant := U'.bound (i + q₀) hi
    · calc H3.polylogPower = H2.polylogPower := s3.2.1
        _ = H1.polylogPower := rfl
        _ = (U'.estimate (i + q₀) hi).polylogPower := s1.2.1
        _ ≤ U'.polylogPower := U'.polylog_bound (i + q₀) hi
    · intro u
      calc H3.error.value u = H2.error.value u := s3.2.2.1 u
        _ = H1.error.value u := rfl
        _ = (U'.estimate (i + q₀) hi).error.value u := s1.2.2.1 u
        _ ≤ U'.error.value u := U'.error_bound (i + q₀) hi u
    · intro power u
      calc (H3.exceptional_error power).value u = (H2.exceptional_error power).value u :=
            s3.2.2.2 power u
        _ = (H1.exceptional_error power).value u := rfl
        _ = ((U'.estimate (i + q₀) hi).exceptional_error power).value u := s1.2.2.2 power u
        _ ≤ (U'.exceptional_error power).value u :=
            U'.exceptional_error_bound (i + q₀) hi power u
  -- exceptional members: backgrounds of order J' from the aimed data
  have hexcB : ∀ i : ℕ, ∃ S : ℝ, (Tf.test i).workingAnchor ≤ S ∧ ∀ (j l : Fin m),
      ∃ c : ControlledBackground J', angularRange (Tf.test i).path j Sup.width S ⊆ c.domain ∧
        Set.EqOn c.value (fun z => E.background ((Tf.test i).ordinary.value z) l)
          (angularRange (Tf.test i).path j Sup.width S) ∧
        ∀ u, c.reference u = ((Tf.test i).path.referenceBackground u l : ℂ) := by
    intro i
    obtain ⟨hs, hsa, hpe⟩ := hpath i
    obtain ⟨S, hS, hc⟩ := aimed_backgrounds Sup (i + q₀) (hqS i) J' (Tf.test i).workingAnchor
    refine ⟨S, hS, fun j l => ?_⟩
    obtain ⟨c, hc1, hc2, hc3⟩ := hc j l
    refine ⟨c, ?_, ?_, ?_⟩
    · rw [hpe]
      show angularRange (V.path (i + q₀)) j Sup.width S ⊆ c.domain
      rw [hVV (i + q₀)]
      exact hc1
    · rw [(ht i).ord_value, hpe]
      show Set.EqOn c.value (fun z => E.background (aimedOrdinary T σ₀ X₀ (i + q₀) z) l)
        (angularRange (V.path (i + q₀)) j Sup.width S)
      rw [hVV (i + q₀)]
      exact hc2
    · intro u
      rw [hpe]
      show c.reference u = ((V.path (i + q₀)).referenceBackground u l : ℂ)
      rw [hVV (i + q₀)]
      exact hc3 u
  let Dc : ℝ := 2 * max Kb 0 * Real.exp (seedRate R ^ 2) * (1 + seedRate R) * seedRate R
  have hρ := (seedRate_spec R).1
  have hCd0 : 0 ≤ 2 * max Kb 0 * Real.exp (seedRate R ^ 2) * (1 + seedRate R) := by
    positivity
  have hDc0 : 0 ≤ Dc := mul_nonneg hCd0 (seedRate_spec R).1.le
  refine ⟨J', hJ', ⟨{
    first := U'.first
    backstep := seedBackstep R
    backstep_nonnegative := hB0.le
    anchorFloor := -Tf.anchorFloor
    anchor_floor := fun i => by
      rw [(ht i).workingAnchor_eq]
      simpa only [(ht i).path_anchor] using Tf.anchor_floor i
    path_start := fun i => (Tf.test i).path.anchor_after_start.le.trans (Tf.test i).working_anchor_after_tuning
    constant := U'.constant + V'.constant
    constant_positive := add_pos U'.constant_positive V'.constant_positive
    power := U'.polylogPower
    error := U'.error
    exceptional := U'.exceptional_error
    jetModulus := μ'
    derivativeBound := Dc
    derivativeBound_nonnegative := hDc0
    context := Cx
    determination := hCxdet
    individual := ?_
    uniform := ?_
    individualBackground := hexcB
    uniformBackground := ?_
    ordinary_domain := fun i => (ht i).ord_domain
    region_strip := fun i z hz => by rw [hCxreg i]; exact Sup.region_strip (i + q₀) hz
    ordinary_jets := fun i j r hr hrN u => hjet' i j r hrN u hr
    derivative := ?_ }⟩⟩
  · intro i
    obtain ⟨S, hS, H, _⟩ := hexc i
    exact ⟨S, hS, ⟨H⟩⟩
  · intro i hi
    have hh := hunif i (by omega)
    have ha : (V'.path (i + q₀)).anchor = (Tf.test i).workingAnchor :=
      (hanch _).trans (hwa i).symm
    rw [ha] at hh
    obtain ⟨H, h1, h2, h3, h4⟩ := hh
    exact ⟨H, h1.trans (le_add_of_nonneg_right V'.constant_positive.le), h2, h3, h4⟩
  · intro i hi j l
    have hq : V'.first ≤ i + q₀ := U'.first_after.trans (by omega)
    have hrange : angularRange (Tf.test i).path j Sup.width
        ((Tf.test i).workingAnchor - seedBackstep R) ⊆
        angularRange (V'.path (i + q₀)) j V'.width
          ((V'.path (i + q₀)).anchor - seedBackstep R) := by
      obtain ⟨hs, hsa, hpe⟩ := hpath i
      rw [hpe]
      change angularRange (V.path (i + q₀)) j Sup.width
        ((Tf.test i).workingAnchor - seedBackstep R) ⊆ _
      rw [hVV', hV'w, hwa i]
    refine ⟨V'.background (i + q₀) true j l,
      hrange.trans (V'.background_domain (i + q₀) hq true j l), ?_, ?_,
      (V'.background_bound _ _ _ _).trans (le_add_of_nonneg_left U'.constant_positive.le)⟩
    · intro z hz
      rw [V'.current_background (i + q₀) hq true j l (hrange hz), hV'd, (ht i).ord_value]
      rfl
    · intro u
      obtain ⟨hs, hsa, hpe⟩ := hpath i
      rw [V'.real_background, hpe, hVV']
      rfl
  · intro i z him
    have hb := norm_deriv_expInterpolant_le b
      (fun j => T.point (σ₀ (i + q₀)) (Fin.castAdd k j))
      (aimedRate_pos R X₀ (i + q₀)) (aimedRate_le R X₀ (i + q₀))
      (fun j => (hKb _ (T.ordinary_range (σ₀ (i + q₀))) j).1)
      (aimedCenter X₀ (i + q₀)) him
    rw [(ht i).ord_value]
    exact hb.trans (mul_le_mul_of_nonneg_left (aimedRate_le R X₀ (i + q₀)) hCd0)

end Hilbert16.TerminalAtlas.InitialChartData
