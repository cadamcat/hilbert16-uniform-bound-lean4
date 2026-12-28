import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.OrdinaryDerivativeTaylorForwardStrip
import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.PathSupply.ChartContextData
import Hilbert16.OneRateLayers.PathSupply.FamilyStarts
import Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreeAimedTests
import Hilbert16.TerminalAtlas.Pending.InitialChartData.ForwardFamilyOrderData
import Hilbert16.TerminalAtlas.Pending.InitialChartData.ForwardOrdinaryDerivativeTaylor
/-! # Common chart starts from controls on forward ordinary strips -/

noncomputable section

namespace Hilbert16.TerminalAtlas.InitialChartData

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open Hilbert16.OneRateLayers.PathSupply
open scoped Topology

open private pathEstimates_laterKeep exp_le_rate_of_estimates
  from Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreeAimedTests

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : RealFlagCoordinates F n b} {E : FlagChartExtension C}

/-- A finite exceptional prefix can be absorbed into the constants and the
common offset at each fixed order. -/
theorem ForwardFamilyOrderData.commonStarts {R : PacketRequest m n k b}
    {t : ℕ → PacketTest F n b R} {N J : ℕ} {width : ℝ}
    (D : ForwardFamilyOrderData E t N J width) :
    ∃ (M constant : ℝ) (power : ℕ) (error : VanishingModulus)
      (exceptional : ℕ → VanishingModulus), 0 ≤ M ∧ ∀ i S₀,
      (t i).workingAnchor + M ≤ S₀ →
      ChartPathControlFrom E (t i) N J width constant power error exceptional D.jetModulus S₀ := by
  classical
  have hDc0 := D.derivativeBound_nonnegative
  choose Sx hSx Hnonempty using D.individual
  let Hx := fun i => Classical.choice (Hnonempty i)
  choose Sb hSb cb hcb using D.individualBackground
  -- finite sums over the exceptional members `i < D.first`
  have hsumHx : 0 ≤ ∑ i ∈ Finset.range D.first, (Hx i).constant :=
    Finset.sum_nonneg fun i _ => (Hx i).constant_positive.le
  have hsumCb : 0 ≤ ∑ i ∈ Finset.range D.first, ∑ j, ∑ l, (cb i j l).constant :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      Finset.sum_nonneg fun l _ => (cb i j l).constant_positive.le
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = D.constant + D.constant +
      ∑ i ∈ Finset.range D.first, (Hx i).constant +
      ∑ i ∈ Finset.range D.first, ∑ j, ∑ l, (cb i j l).constant + D.derivativeBound := ⟨_, rfl⟩
  have hUc := D.constant_positive
  have hVc := D.constant_positive
  have hC_U : D.constant ≤ C := by linarith
  have hC_V : D.constant ≤ C := by linarith
  have hDC : D.derivativeBound ≤ C := by linarith
  have hHx_le : ∀ i ∈ Finset.range D.first, (Hx i).constant ≤ C := fun i hi => by
    have h : (Hx i).constant ≤ ∑ j ∈ Finset.range D.first, (Hx j).constant :=
      Finset.single_le_sum (f := fun j => (Hx j).constant)
        (fun j _ => (Hx j).constant_positive.le) hi
    linarith
  have hcb_le : ∀ i ∈ Finset.range D.first, ∀ j l, (cb i j l).constant ≤ C := by
    intro i hi j l
    have h1 : (cb i j l).constant ≤ ∑ l', (cb i j l').constant :=
      Finset.single_le_sum (f := fun l' => (cb i j l').constant)
        (fun l' _ => (cb i j l').constant_positive.le) (Finset.mem_univ l)
    have h2 : ∑ l', (cb i j l').constant ≤ ∑ j', ∑ l', (cb i j' l').constant :=
      Finset.single_le_sum (f := fun j' => ∑ l', (cb i j' l').constant)
        (fun j' _ => Finset.sum_nonneg fun l' _ => (cb i j' l').constant_positive.le)
        (Finset.mem_univ j)
    have h3 : ∑ j', ∑ l', (cb i j' l').constant ≤
        ∑ i' ∈ Finset.range D.first, ∑ j', ∑ l', (cb i' j' l').constant :=
      Finset.single_le_sum (f := fun i' => ∑ j', ∑ l', (cb i' j' l').constant)
        (fun i' _ => Finset.sum_nonneg fun j' _ => Finset.sum_nonneg fun l' _ =>
          (cb i' j' l').constant_positive.le) hi
    linarith
  have hHx_le' : ∀ i : ℕ, i < D.first → (Hx i).constant ≤ C := fun i hi =>
    hHx_le i (Finset.mem_range.2 hi)
  obtain ⟨Mt, hMt⟩ : ∃ Mt : ℝ, Mt = ∑ i ∈ Finset.range D.first,
      max 0 (max (Sx i) (Sb i) - (t i).workingAnchor) := ⟨_, rfl⟩
  have hMn : 0 ≤ Mt := by
    rw [hMt]; exact Finset.sum_nonneg fun i _ => le_max_left _ _
  obtain ⟨Pt, hPt⟩ : ∃ Pt : ℕ, Pt = D.power +
      ∑ i ∈ Finset.range D.first, (Hx i).polylogPower := ⟨_, rfl⟩
  have hnnE : ∀ u, 0 ≤ D.error.value u + ∑ i ∈ Finset.range D.first, (Hx i).error.value u :=
    fun u => add_nonneg (D.error.nonnegative u)
      (Finset.sum_nonneg fun i _ => (Hx i).error.nonnegative u)
  have htendE : Tendsto (fun u => D.error.value u +
      ∑ i ∈ Finset.range D.first, (Hx i).error.value u) atTop (𝓝 0) := by
    have h := D.error.tends_zero.add
      (tendsto_finset_sum (Finset.range D.first) fun i _ => (Hx i).error.tends_zero)
    simpa using h
  obtain ⟨errM, herrM⟩ : ∃ E' : VanishingModulus, ∀ u, E'.value u = D.error.value u +
      ∑ i ∈ Finset.range D.first, (Hx i).error.value u :=
    ⟨⟨fun u => D.error.value u + ∑ i ∈ Finset.range D.first, (Hx i).error.value u,
      hnnE, htendE⟩, fun u => rfl⟩
  have hnnX : ∀ p u, 0 ≤ (D.exceptional p).value u +
      ∑ i ∈ Finset.range D.first, ((Hx i).exceptional_error p).value u :=
    fun p u => add_nonneg ((D.exceptional p).nonnegative u)
      (Finset.sum_nonneg fun i _ => ((Hx i).exceptional_error p).nonnegative u)
  have htendX : ∀ p, Tendsto (fun u => (D.exceptional p).value u +
      ∑ i ∈ Finset.range D.first, ((Hx i).exceptional_error p).value u) atTop (𝓝 0) := by
    intro p
    have h := (D.exceptional p).tends_zero.add
      (tendsto_finset_sum (Finset.range D.first) fun i _ => ((Hx i).exceptional_error p).tends_zero)
    simpa using h
  obtain ⟨excM, hexcM⟩ : ∃ X' : ℕ → VanishingModulus, ∀ p u, (X' p).value u =
      (D.exceptional p).value u +
        ∑ i ∈ Finset.range D.first, ((Hx i).exceptional_error p).value u :=
    ⟨fun p => ⟨fun u => (D.exceptional p).value u +
        ∑ i ∈ Finset.range D.first, ((Hx i).exceptional_error p).value u,
      hnnX p, htendX p⟩, fun p u => rfl⟩
  refine ⟨Mt + max 0 (Real.log width - D.anchorFloor), C, Pt, errM, excM,
    add_nonneg hMn (le_max_left _ _), ?_⟩
  intro i S₀ hS₀
  have hmax0 : 0 ≤ max 0 (Real.log width - D.anchorFloor) := le_max_left _ _
  have hmaxR : Real.log width - D.anchorFloor ≤ max 0 (Real.log width - D.anchorFloor) :=
    le_max_right _ _
  have hLw := D.anchor_floor i
  have hlogS : Real.log width ≤ S₀ := by linarith
  have hanc : (t i).workingAnchor ≤ S₀ := by linarith
  have hexception : i < D.first → max (Sx i) (Sb i) ≤ S₀ := by
    intro hi
    have key : max 0 (max (Sx i) (Sb i) - (t i).workingAnchor) ≤ Mt := by
      rw [hMt]
      exact Finset.single_le_sum (f := fun j => max 0 (max (Sx j) (Sb j) -
        (t j).workingAnchor)) (fun j _ => le_max_left _ _) (Finset.mem_range.2 hi)
    have := le_max_right 0 (max (Sx i) (Sb i) - (t i).workingAnchor)
    linarith
  have htail : (t i).workingAnchor - D.backstep ≤ S₀ := by
    linarith [D.backstep_nonnegative]
  have hest : ∃ H : PathEstimates (t i).path (fun _ _ => chartDetermination E (t i).path
      (t i).ordinary.value (D.context i).region (D.context i).region_open (D.context i).analytic)
      N width S₀,
      H.constant ≤ C ∧ H.polylogPower ≤ Pt ∧
      (∀ u, H.error.value u ≤ errM.value u) ∧
      ∀ p u, (H.exceptional_error p).value u ≤ (excM p).value u := by
    by_cases hi : i < D.first
    · have hs : Sx i ≤ S₀ := (le_max_left _ _).trans (hexception hi)
      refine ⟨pathEstimates_laterKeep (Hx i) hs, hHx_le' i hi, ?_, ?_, ?_⟩
      · change (Hx i).polylogPower ≤ Pt
        have h := Finset.single_le_sum (f := fun j => (Hx j).polylogPower)
          (fun j (_ : j ∈ Finset.range D.first) => Nat.zero_le _) (Finset.mem_range.2 hi)
        rw [hPt]; omega
      · intro u
        change (Hx i).error.value u ≤ errM.value u
        rw [herrM]
        have h := Finset.single_le_sum (f := fun j => (Hx j).error.value u)
          (fun j (_ : j ∈ Finset.range D.first) => (Hx j).error.nonnegative u)
          (Finset.mem_range.2 hi)
        linarith [D.error.nonnegative u]
      · intro p u
        change ((Hx i).exceptional_error p).value u ≤ (excM p).value u
        rw [hexcM]
        have h := Finset.single_le_sum (f := fun j => ((Hx j).exceptional_error p).value u)
          (fun j (_ : j ∈ Finset.range D.first) => ((Hx j).exceptional_error p).nonnegative u)
          (Finset.mem_range.2 hi)
        linarith [(D.exceptional p).nonnegative u]
    · obtain ⟨H, h1, h2, h3, h4⟩ := D.uniform i (by omega)
      refine ⟨pathEstimates_laterKeep H htail, h1.trans hC_U, ?_, ?_, ?_⟩
      · change H.polylogPower ≤ Pt
        rw [hPt]; omega
      · intro u
        change H.error.value u ≤ errM.value u
        rw [herrM]
        have := Finset.sum_nonneg fun j (_ : j ∈ Finset.range D.first) =>
          (Hx j).error.nonnegative u
        linarith [h3 u]
      · intro p u
        change (H.exceptional_error p).value u ≤ (excM p).value u
        rw [hexcM]
        have := Finset.sum_nonneg fun j (_ : j ∈ Finset.range D.first) =>
          ((Hx j).exceptional_error p).nonnegative u
        linarith [h4 p u]
  unfold ChartPathControlFrom
  refine ⟨D.context i, D.determination i, hest, ?_, ?_, ?_⟩
  · intro j l
    by_cases hi : i < D.first
    · have hs : Sb i ≤ S₀ := (le_max_right _ _).trans (hexception hi)
      obtain ⟨h1, h2, h3⟩ := hcb i j l
      exact ⟨cb i j l, fun z hz => h1 ⟨lt_of_le_of_lt hs hz.1, hz.2⟩,
        fun z hz => h2 ⟨lt_of_le_of_lt hs hz.1, hz.2⟩, h3,
        hcb_le i (Finset.mem_range.2 hi) j l⟩
    · obtain ⟨c, h1, h2, h3, h4⟩ := D.uniformBackground i (by omega) j l
      exact ⟨c, fun z hz => h1 ⟨lt_of_le_of_lt htail hz.1, hz.2⟩,
        fun z hz => h2 ⟨lt_of_le_of_lt htail hz.1, hz.2⟩, h3, h4.trans hC_U⟩
  · have hdomain : {z : ℂ | S₀ < z.re ∧ |z.im| < 1} ⊆ (t i).ordinary.domain := by
      intro z hz
      exact D.ordinary_forward i z (hanc.trans hz.1.le) hz.2
    let O : OrdinaryTest n b N :=
      { domain := {z : ℂ | S₀ < z.re ∧ |z.im| < 1}
        domain_open := (isOpen_lt continuous_const Complex.continuous_re).inter
          (isOpen_lt (by fun_prop : Continuous fun z : ℂ => |z.im|) continuous_const)
        value := (t i).ordinary.value
        holomorphic := (t i).ordinary.holomorphic.mono hdomain
        real_symmetric := fun z hz hzs => (t i).ordinary.real_symmetric z
          (hdomain hz) (hdomain hzs)
        start := S₀
        halfWidth := 1
        halfWidth_positive := one_pos
        forward_domain := fun z hz hw => ⟨hz, hw⟩
        real_reference := (t i).ordinary.real_reference
        real_agreement := fun u hu => (t i).ordinary.real_agreement u
          (hdomain ⟨by simpa using hu, by simp⟩)
        return_to_germ := (t i).ordinary.return_to_germ
        slow_jets := fun j r hr hrN => by
          apply squeeze_zero_norm' _ D.jetModulus.tends_zero
          filter_upwards [eventually_gt_atTop S₀] with u hu
          exact D.ordinary_jets i j r hr hrN u (hdomain ⟨by simpa using hu, by simp⟩) }
    exact ⟨O, rfl, le_rfl, le_add_of_nonneg_right zero_le_one,
      fun z hz => D.region_strip i hz.2,
      fun j r hr hrN u hu => D.ordinary_jets i j r hr hrN u (hdomain hu)⟩
  · intro j z hz
    have hPs : (t i).path.start < z.re :=
      lt_of_le_of_lt ((D.path_start i).trans hanc) hz.1
    obtain ⟨H, -⟩ := hest
    have hexp : Real.exp z.re ≤ (t i).path.rate j z.re :=
      exp_le_rate_of_estimates H j hPs hz.1
    have hrpos : 0 < (t i).path.rate j z.re := lt_of_lt_of_le (Real.exp_pos _) hexp
    have hWle : width ≤ Real.exp z.re :=
      (Real.le_exp_log _).trans (Real.exp_le_exp.2 (hlogS.trans hz.1.le))
    have hdiv : width / (t i).path.rate j z.re ≤ 1 := (div_le_one hrpos).2 (hWle.trans hexp)
    exact (D.derivative i z (hanc.trans hz.1.le) (lt_of_lt_of_le hz.2 hdiv)).trans hDC

/-- Order-dependent finite-prefix data give every-order common chart starts. -/
theorem chartFamilyStarts_of_forwardOrderData {R : PacketRequest m n k b}
    {t : ℕ → PacketTest F n b R} {width : ℝ} (hwidth : 4 ≤ width)
    (hdata : ∀ N, ∃ J, N + 2 ≤ J ∧ Nonempty (ForwardFamilyOrderData E t N J width)) :
    ChartFamilyStarts E t := by
  constructor
  · intro N
    obtain ⟨J, hJ, ⟨D⟩⟩ := hdata N
    obtain ⟨M, constant, power, error, exceptional, hM, hcontrol⟩ := D.commonStarts
    exact ⟨J, M, width, constant, power, error, exceptional, D.jetModulus,
      hJ, hM, hwidth, hcontrol⟩
  · obtain ⟨_, _, ⟨D⟩⟩ := hdata 0
    exact D.ordinaryUnitStrip

end Hilbert16.TerminalAtlas.InitialChartData
