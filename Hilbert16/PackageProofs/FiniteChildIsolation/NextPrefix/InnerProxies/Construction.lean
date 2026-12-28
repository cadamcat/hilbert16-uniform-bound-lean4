import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction.CollarDefects
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction.ForwardDomains
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction.InnerApproximations3
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction.InnerCorrections2
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction.InnerCoverage
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction.InnerGluings
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction.RootNarrowing1
import Hilbert16.Separation.ClockValue
/-!
# Holomorphic inner proxies from the actual finite coupling data

Correct the level gluings of the original scales and lift their logarithms
on one forward cut per member. The supplied finite request and seam data
are fixed before selecting the common error moduli and offsets.
Source: 03-separation.tex:91–112,174–205,270–294,321–433,450–472.
-/

noncomputable section

namespace Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies

open Set Filter Hilbert16.Blueprint
open Construction
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m}

/-- Correct the glued scales on the inner domains, using the common source
and seam controls, then lift the logarithm near its prescribed determination.
Source: 03-separation.tex:321–433,450–472. -/
theorem exists_positive_inner_proxies (G : CoupledFamily A E p ell)
    (far : CoupledFarThreshold G)
    (raw_labels : ∀ sign j, j ≤ p →
    (sign, ⟨j.castSucc, prefixCoefficients ell j⟩) ∈ R.labels)
    (retained_joins : ∀ j, j < p → j ∈ R.retainedJoins)
    (normalizations : ∀ j : Fin m, j ≤ p → ∃ rs : List (NormalizationRequest m),
    (∀ r ∈ rs, r ∈ R.normalizations ∧ r.band = j) ∧
      ∀ l, (rs.map (fun r => r.exponent l)).sum =
        if j ≤ l ∧ l < p then ell l else 0)
    (zeroth : [] ∈ R.derivatives)
    (first : ∀ slot : ComplexDerivativeSlot (n + k), [slot] ∈ R.derivatives)
    (polylogPower : ℕ)
    (bufferPower : ℕ)
    (polylog_bound : ∀ i, (A.test i).geometry.polylogPower ≤ polylogPower)
    (buffer_bound : ∀ i, (A.test i).geometry.bufferPower ≤ bufferPower)
    (sideWeight : ℝ)
    (side_weight_bound : ∀ i, (A.test i).geometry.sideWeight ≤ sideWeight)
    (leading_buffer : ∀ i (r child : Fin m), r ∉ Set.range F.freeNode → r < child →
    0 < F.coefficient r child → (∀ l, l < child → F.coefficient r l = 0) →
    2 * (1 + ∑ l, |F.coefficient r l|) ≤
      (A.test i).geometry.sideWeight * F.coefficient r child)
    (epsilon : Fin m → ℝ)
    (epsilon_positive : ∀ j, 0 < epsilon j)
    (epsilon_fixed : ∀ i j, (A.test i).geometry.epsilon j = epsilon j)
    (second_order : ∀ i, 2 ≤ (A.test i).geometry.jetOrder)
    (taylor_order : 0 < p.val → 2 ≤ R.taylorOrder)
    (widthPower : ℕ)
    (room_widths : ∀ i sign j u, (A.test i).geometry.commonStart < u →
      far.threshold.Ready (A.test i).path u →
    1 / ((1 + (A.test i).path.referenceLog j u) ^ widthPower * (A.test i).path.rate j u) ≤
      ((A.test i).geometry.room sign j).sideWidth u ∧
    1 / ((1 + (A.test i).path.referenceLog j u) ^ widthPower * (A.test i).path.rate j u) ≤
      ((A.test i).geometry.room sign j).collarWidth u)
    (marginConstant : ℝ)
    (marginConstant_positive : 0 < marginConstant)
    (side_margin : ∀ i sign j u, (A.test i).geometry.commonStart < u →
      far.threshold.Ready (A.test i).path u →
    epsilon j / (marginConstant * (A.test i).path.rate j u ^ 2) ≤
      ((A.test i).geometry.room sign j).collarWidth u)
    (collar_upper : 0 < p.val → ∀ i sign j u,
    ((A.test i).geometry.room sign j).start < u →
    ((A.test i).geometry.room sign j).collarWidth u ≤
      epsilon j / (4 * (A.test i).path.rate j u ^ 2))
    (collar_window : 0 < p.val → 2 ≤ R.collarWindowConstant)
    (domains_open : ∀ i sign, IsOpen (coupledDomain (A.test i).geometry sign p))
    (value_overlap : ∀ i, Set.EqOn (G.packet i true).value (G.packet i false).value
    (coupledDomain (A.test i).geometry true p ∩ coupledDomain (A.test i).geometry false p))
    (rate_overlap : ∀ i l, p ≤ l → Set.EqOn
    ((G.packet i true).rate l) ((G.packet i false).rate l)
      (coupledDomain (A.test i).geometry true p ∩ coupledDomain (A.test i).geometry false p))
    (central_overlap : 0 < p.val → ∀ i (l : Fin m), l < p → Set.EqOn
    (((A.test i).geometry.determination true C.firstBand).logarithm l)
    (((A.test i).geometry.determination false C.firstBand).logarithm l)
    (((A.test i).geometry.room true C.firstBand).domain ∩
      ((A.test i).geometry.room false C.firstBand).domain))
    (source_owned : ∀ i sign q z, (G.packet i sign).sourceBand q < p →
    z ∈ coupledDomain (A.test i).geometry sign p →
    ((G.packet i sign).source q).value z ≠ 0 →
    signedHeight sign z <
      ((A.test i).geometry.room sign ((G.packet i sign).sourceBand q)).good z.re +
        ((A.test i).geometry.room sign ((G.packet i sign).sourceBand q)).collarWidth z.re)
    (cutoffLoss : VanishingModulus)
    (join_cutoff_smooth : ∀ i sign j (hj : j < p) z,
    z ∈ ((A.test i).geometry.room sign j).collar →
    ContDiffAt ℝ 1 ((G.packet i sign).joinRule j hj).value z)
    (join_cutoff_loss : ∀ i sign j (hj : j < p) z,
    z ∈ ((A.test i).geometry.room sign j).collar → far.threshold.Ready (A.test i).path z.re →
    ∀ direction ∈ ({1, Complex.I} : Finset ℂ),
      logPlusNorm (fderiv ℝ ((G.packet i sign).joinRule j hj).value
        z direction) ≤ cutoffLoss.value z.re * (A.test i).path.joinCost j z.re)
    (clock_comparison : ∃ t ∈ A.threshold.comparisons,
    t.1 = RateExpression.logarithm ⟨m - 1, by have hp := p.isLt; omega⟩)
    (gap_comparisons : ∀ j l : Fin m, j < l → ∃ t ∈ A.threshold.comparisons,
    t.1 = RateExpression.add (.logarithm j) (.mul (.constant (-1)) (.logarithm l)))
    (forward_ready : 0 < p.val → ∀ H : RateThreshold m,
    (∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) →
    ∃ T : ℝ, ∀ i u, (A.test i).geometry.commonStart ≤ u → T ≤ u →
      (∀ e ∈ H.comparisons, e.1 = RateExpression.sinceAnchor →
        (A.test i).path.anchor + e.2 ≤ u) →
      H.Ready (A.test i).path u)
    (positive : 0 < p.val) : Nonempty (CoupledInnerProxies G) := by
  obtain ⟨corrFar, scaleError, logError, cutFloor, hcorrBase, hcorr⟩ := (exists_inner_corrections G (input_far := far) (input_zeroth := zeroth) (input_polylogPower := polylogPower) (input_bufferPower := bufferPower) (input_polylog_bound := polylog_bound) (input_buffer_bound := buffer_bound) (input_leading_buffer := leading_buffer) (input_epsilon := epsilon) (input_epsilon_positive := epsilon_positive) (input_epsilon_fixed := epsilon_fixed) (input_cutoffLoss := cutoffLoss) (input_join_cutoff_smooth := join_cutoff_smooth) (input_join_cutoff_loss := join_cutoff_loss))
  obtain ⟨apxFar, apxError, _, hapxScale, hapxLog⟩ := (exists_inner_glue_approximation G (input_far := far) (input_polylogPower := polylogPower) (input_polylog_bound := polylog_bound))
  obtain ⟨far, hfarBase, hfloor⟩ := exists_coupled_threshold_real_floor
    (combineCoupledFarThreshold corrFar apxFar) (cutFloor + 1)
  have hcorrReady {i : ι} {u : ℝ} (h : far.threshold.Ready (A.test i).path u) :
      corrFar.threshold.Ready (A.test i).path u :=
    (combineCoupledFarThreshold_ready (hfarBase i u h)).1
  have hapxReady {i : ι} {u : ℝ} (h : far.threshold.Ready (A.test i).path u) :
      apxFar.threshold.Ready (A.test i).path u :=
    (combineCoupledFarThreshold_ready (hfarBase i u h)).2
  obtain ⟨T, hT⟩ := forward_ready positive far.threshold far.expressions
  -- each member is cut past its start, past one far position and past the clock positions of `far`
  let ub : ι → ℝ := fun i =>
    Separation.clockReach (A.test i).path far.threshold (max ((A.test i).workingAnchor - R.backstep) T)
  have hbase (i : ι) : max ((A.test i).workingAnchor - R.backstep) T ≤ ub i :=
    Separation.base_le_clockReach _ _ _
  have hanchor (i : ι) : (A.test i).workingAnchor - R.backstep ≤ ub i :=
    (le_max_left _ _).trans (hbase i)
  have hfarReady (i : ι) : ∀ u, ub i ≤ u → far.threshold.Ready (A.test i).path u := by
    intro u hu
    refine hT i u ?_ ((le_max_right _ _).trans ((hbase i).trans hu))
      (fun e he hc => (Separation.clock_le_clockReach _ he hc).trans hu)
    rw [(A.test i).geometry_backstep]
    exact (hanchor i).trans hu
  have hcut (i : ι) : cutFloor ≤ ub i := by
    have hstart : (A.test i).path.start ≤ ub i := by
      have h := (A.test i).geometry.path_start
      rw [(A.test i).geometry_backstep] at h
      exact h.trans (hanchor i)
    linarith [hfloor i (ub i) hstart (hfarReady i (ub i) le_rfl)]
  have hcutReady (i : ι) : ∀ u, ub i ≤ u → corrFar.threshold.Ready (A.test i).path u :=
    fun u hu => hcorrReady (hfarReady i u hu)
  have hub (i : ι) (z : ℂ) (hz : (A.test i).workingAnchor - R.backstep + 0 < z.re ∧ T < z.re ∧
      ∀ e ∈ far.threshold.comparisons, e.1 = RateExpression.sinceAnchor →
        (A.test i).path.anchor + e.2 < z.re) : ub i < z.re :=
    Separation.clockReach_lt (max_lt (by linarith [hz.1]) hz.2.1) hz.2.2
  let S : ι → Fin m → ℂ → ℂ := fun i l =>
    if hl : l ≤ p then innerProxyScale G i l l hl (ub i) else fun _ => 0
  let L : ι → Fin m → ℂ → ℂ := fun i q =>
    if hq : q ≤ p then innerProxyLog G i q hq (ub i) else fun _ => 0
  have hS (i : ι) (l : Fin m) (hl : l ≤ p) : S i l = innerProxyScale G i l l hl (ub i) :=
    dif_pos hl
  have hL (i : ι) (q : Fin m) (hq : q ≤ p) : L i q = innerProxyLog G i q hq (ub i) :=
    dif_pos hq
  have hlevel {q l : Fin m} (hqp : q < p) (hl : l = q ∨ l.val = q.val + 1) :
      q ≤ l ∧ l.val ≤ q.val + 1 ∧ l ≤ p := by
    rcases hl with rfl | hl
    · exact ⟨le_rfl, Nat.le_succ _, hqp.le⟩
    · refine ⟨?_, hl.le, ?_⟩
      · change q.val ≤ l.val; omega
      · change l.val ≤ p.val; change q.val < p.val at hqp; omega
  let error : VanishingModulus :=
    { value := fun u => scaleError.value u + logError.value u + apxError.value u
      nonnegative := fun u => add_nonneg (add_nonneg (scaleError.nonnegative u)
        (logError.nonnegative u)) (apxError.nonnegative u)
      tends_zero := by
        simpa only [add_zero] using
          (scaleError.tends_zero.add logError.tends_zero).add apxError.tends_zero }
  refine ⟨{
    far := far
    offset := 0
    offset_nonnegative := le_rfl
    position := T
    error := error
    scale := S
    logarithm := L
    scale_holomorphic := ?_
    logarithm_holomorphic := ?_
    lifted_identity := ?_
    scale_approximation := ?_
    logarithm_approximation := ?_ }⟩
  · intro i q l hqp hl
    obtain ⟨hql, hlq, hlp⟩ := hlevel hqp hl
    rw [hS i l hlp]
    exact (((hcorr i (ub i) (hcut i) (hanchor i) (hcutReady i) l hlp).1 l le_rfl).1.differentiableOn).mono
      (fun z hz => ⟨innerProxyDomain_subset_rootClipped (A.test i).geometry q l hql hlq hz.1,
        hub i z hz.2⟩)
  · intro i q hqp
    rw [hL i q hqp.le]
    exact ((hcorr i (ub i) (hcut i) (hanchor i) (hcutReady i) q hqp.le).2.1.differentiableOn).mono
      (fun z hz => ⟨innerProxyDomain_subset_rootClipped (A.test i).geometry q q le_rfl
        (Nat.le_succ _) hz.1, hub i z hz.2⟩)
  · intro i q z hqp hz hre
    rw [hL i q hqp.le, hS i q hqp.le]
    exact (hcorr i (ub i) (hcut i) (hanchor i) (hcutReady i) q hqp.le).2.2.1 z
      ⟨innerProxyDomain_subset_rootClipped (A.test i).geometry q q le_rfl (Nat.le_succ _) hz,
        hub i z hre⟩
  · intro i q l sign j z hqp hl hjq hz hh0 hhq hband hhj hready
    obtain ⟨hql, hlq, hlp⟩ := hlevel hqp hl
    rw [hS i l hlp]
    have hcorrection := ((hcorr i (ub i) (hcut i) (hanchor i) (hcutReady i) l hlp).1 l le_rfl).2 z
      (innerProxyDomain_subset_rootClipped (A.test i).geometry q l hql hlq hz) (hcorrReady hready)
    have hglue := hapxScale i q l hlp sign j z hqp hql hlq hjq hz hh0 hhq hband hhj
      (hapxReady hready)
    calc
      _ ≤ ‖innerProxyScale G i l l hlp (ub i) z - innerFullScale G i l l hlp z‖ +
          ‖innerFullScale G i l l hlp z - ((A.test i).geometry.determination sign j).scale l z‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ scaleError.value z.re + apxError.value z.re := add_le_add hcorrection hglue
      _ ≤ error.value z.re := by
        change _ ≤ scaleError.value z.re + logError.value z.re + apxError.value z.re
        linarith [logError.nonnegative z.re]
  · intro i q sign j z hqp hjq hz hh0 hhq hband hhj hready
    rw [hL i q hqp.le]
    have hcorrection := (hcorr i (ub i) (hcut i) (hanchor i) (hcutReady i) q hqp.le).2.2.2 z
      (innerProxyDomain_subset_rootClipped (A.test i).geometry q q le_rfl (Nat.le_succ _) hz)
      (hcorrReady hready)
    have hglue := hapxLog i q hqp.le sign j z hqp hjq hz hh0 hhq hband hhj (hapxReady hready)
    calc
      _ ≤ ‖innerProxyLog G i q hqp.le (ub i) z - innerFullLog G i q q hqp.le z‖ +
          ‖innerFullLog G i q q hqp.le z -
            ((A.test i).geometry.determination sign j).logarithm q z‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ logError.value z.re + apxError.value z.re := add_le_add hcorrection hglue
      _ ≤ error.value z.re := by
        change _ ≤ scaleError.value z.re + logError.value z.re + apxError.value z.re
        linarith [scaleError.nonnegative z.re]

end Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies
