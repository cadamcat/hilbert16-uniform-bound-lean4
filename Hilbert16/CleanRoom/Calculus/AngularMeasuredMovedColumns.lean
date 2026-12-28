import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.AngularControlTransport
import Hilbert16.Blueprint.FlagCalculus.OrdinaryDerivativeTaylorData
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.SourceRatios.Part1
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.WeightedMaximum.Part1
import Hilbert16.Blueprint.FlagCalculus.ZeroUpgrade.Part1
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.BackstepFamilyBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.NumberMovedColumns
import Hilbert16.CleanRoom.Calculus.NumberShiftCopy
import Hilbert16.FlagPaths.FamilyCapControl
import Hilbert16.Separation.Pending.ShiftCopyColumns
import Hilbert16.Separation.ShiftedCopies
import Hilbert16.ZeroTargets.MovedChildWindow
/-! # Thresholds of the shifted left columns

Source: `03-separation.tex:91–112,799–817,1243–1256,1380–1392`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Separation
open scoped Topology BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

open private geometry_coupledDomain_eq geometry_coupledInterior_eq geometry_coupledClosedInterior_eq
  geometry_sideWeight_eq geometry_field_eq copy_inWindow copyCoupledFamily
  from Hilbert16.CleanRoom.Calculus.NumberShiftCopy

/-- Shifting a left column copies the mechanism, value and measured
source rates at each source index. -/
def CopiedSourceMeasures {R' : PacketRequest m n k b} {A' : ControlledPacketTests F b R' ι}
    {E' : ∀ i, PacketEvaluation C (A'.test i)}
    (G : CoupledFamily A E p ell) (G' : CoupledFamily A' E' p ell) : Prop :=
  ∀ i sign, ∃ index : Fin (G'.packet i sign).sourceCount ≃ Fin (G.packet i sign).sourceCount,
    ∀ q,
      let s' := (G'.packet i sign).source q
      let s := (G.packet i sign).source (index q)
      HEq s'.mechanism s.mechanism ∧ s'.value = s.value ∧ s'.cost = s.cost ∧
        s'.precision = s.precision ∧ s'.costLower = s.costLower ∧
        ∀ read : ∀ {j : Fin m}, SourceMechanism C j → Prop, read s'.mechanism ↔ read s.mechanism

/-- Changing the left column retains the numerical thresholds on the same path. -/
theorem exists_coupledShiftCopy_with_source_measures {G : CoupledFamily A E p ell}
    {B₀ : CoupledProxyFamily G} {g₀ : CoupledProxyGrowth G B₀} {Bk ρ : ℝ}
    (Q : CoupledQuantitativeControl G) (hw : CoupledShiftWindow G B₀ g₀ Bk ρ) :
    ∃ M : CoupledShiftCopy G B₀ g₀ Bk ρ,
      M.coupled.sourcePrecision = G.sourcePrecision ∧ M.control.epsilon = Q.epsilon ∧
      M.proxies.comparison = B₀.comparison ∧
      (∀ i j, (M.family.test i).geometry.epsilon j = (A.test i).geometry.epsilon j) ∧
      (∀ i, (M.family.test i).geometry.commonStart = (A.test i).geometry.commonStart) ∧
      M.control.far.threshold = Q.far.threshold ∧ M.proxies.far.threshold = B₀.far.threshold ∧
      CopiedSourceMeasures G M.coupled ∧
      ∀ upg : PrecedingTransitionUpgrade M.coupled M.proxies,
        ∃ U : PrecedingTransitionUpgrade G B₀, U.precision = upg.precision ∧
          U.anchorMargin = upg.anchorMargin + ρ ∧ U.far.threshold = upg.far.threshold := by
  have hshift : 0 ≤ ρ :=
    le_trans R.backstep_nonnegative (le_trans hw.backstep_le hw.shift_le)
  let B' := R.backstep + ρ
  have hle : R.backstep ≤ B' := le_add_of_nonneg_right hshift
  have hcut (i : ι) : (A.test i).workingAnchor - R.backstep =
      (A.test i).workingAnchor + ρ - B' := by
    dsimp only [B']
    ring
  let tests : ι → PacketTest F n b (R.withBackstep B' hle) := fun i =>
    ZeroTargets.movedTest (A.test i) B' hle ((A.test i).workingAnchor + ρ)
      (le_add_of_nonneg_right hshift) ((A.test i).backstep_room.trans_eq (hcut i))
      ((A.test i).path_backstep.trans_eq (hcut i)) (hcut i)
  have hpath : ∀ i, (tests i).path = (A.test i).path := fun _ => rfl
  have hordinary : ∀ i, (tests i).ordinary = (A.test i).ordinary := fun _ => rfl
  have hgeometry : ∀ i, HEq (tests i).geometry (A.test i).geometry := fun _ => HEq.rfl
  have caps : FamilyCapControl tests :=
    A.cap_control.reindex id (fun _ => rfl) (fun i => (hcut i).le)
  let family := transportControlledPacketTests A tests hpath hordinary hgeometry caps
  let evaluation : ∀ i, PacketEvaluation C (family.test i) := fun i =>
    transportPacketEvaluation (hpath i) (hordinary i) (hgeometry i) (E i)
  have hs : ∀ i, (A.test i).workingAnchor - R.backstep ≤ (tests i).workingAnchor - B' :=
    fun i => (hcut i).le
  let coupled := copyCoupledFamily G tests hpath hordinary hgeometry caps hs
  let control : CoupledQuantitativeControl coupled := {
    far := {
      threshold := Q.far.threshold
      expressions := Q.far.expressions
      packet_ready := Q.far.packet_ready }
    raw_labels := Q.raw_labels
    retained_joins := Q.retained_joins
    normalizations := Q.normalizations
    zeroth := Q.zeroth
    first := Q.first
    polylogPower := Q.polylogPower
    bufferPower := Q.bufferPower
    polylog_bound := Q.polylog_bound
    buffer_bound := Q.buffer_bound
    sideWeight := Q.sideWeight
    side_weight_bound := Q.side_weight_bound
    leading_buffer := Q.leading_buffer
    epsilon := Q.epsilon
    epsilon_positive := Q.epsilon_positive
    epsilon_fixed := Q.epsilon_fixed
    second_order := Q.second_order
    taylor_order := Q.taylor_order
    widthPower := Q.widthPower
    room_widths := Q.room_widths
    marginConstant := Q.marginConstant
    marginConstant_positive := Q.marginConstant_positive
    side_margin := Q.side_margin
    collar_upper := Q.collar_upper
    collar_window := Q.collar_window
    domains_open := Q.domains_open
    value_overlap := Q.value_overlap
    rate_overlap := Q.rate_overlap
    central_overlap := Q.central_overlap
    source_owned := Q.source_owned
    cutoffLoss := Q.cutoffLoss
    join_cutoff_smooth := Q.join_cutoff_smooth
    join_cutoff_loss := Q.join_cutoff_loss
    clock_comparison := Q.clock_comparison
    gap_comparisons := Q.gap_comparisons
    forward_ready := Q.forward_ready
    inner_proxies := by
      intro hpos
      let P := Q.inner_proxies hpos
      exact {
        far := {
          threshold := P.far.threshold
          expressions := P.far.expressions
          packet_ready := P.far.packet_ready }
        offset := P.offset
        offset_nonnegative := P.offset_nonnegative
        position := P.position
        error := P.error
        scale := P.scale
        logarithm := P.logarithm
        scale_holomorphic := fun i q l hq hl =>
          (P.scale_holomorphic i q l hq hl).mono fun _ hz =>
            ⟨hz.1, lt_of_le_of_lt (add_le_add (hs i) (le_refl P.offset)) hz.2.1, hz.2.2⟩
        logarithm_holomorphic := fun i q hq =>
          (P.logarithm_holomorphic i q hq).mono fun _ hz =>
            ⟨hz.1, lt_of_le_of_lt (add_le_add (hs i) (le_refl P.offset)) hz.2.1, hz.2.2⟩
        lifted_identity := fun i q z hq hz hu =>
          P.lifted_identity i q z hq hz ⟨lt_of_le_of_lt (add_le_add (hs i) (le_refl P.offset)) hu.1, hu.2⟩
        scale_approximation := P.scale_approximation
        logarithm_approximation := P.logarithm_approximation }
  }
  let proxies : CoupledProxyFamily coupled := {
    far := {
      threshold := B₀.far.threshold
      expressions := B₀.far.expressions
      packet_ready := B₀.far.packet_ready }
    narrowing := B₀.narrowing
    domain_open := B₀.domain_open
    ready := B₀.ready
    full_forward := B₀.full_forward
    sideWeight := B₀.sideWeight
    side_weight_bound := B₀.side_weight_bound
    value := B₀.value
    value_continuous := fun i => (B₀.value_continuous i).mono fun _ hz =>
      ⟨hz.1, (hs i).trans hz.2.1, hz.2.2⟩
    value_smooth := fun i => (B₀.value_smooth i).mono fun _ hz =>
      ⟨hz.1, lt_of_le_of_lt (hs i) hz.2⟩
    value_on := B₀.value_on
    rawRate := B₀.rawRate
    rate_on := B₀.rate_on
    rawLog := B₀.rawLog
    raw_log_piece := B₀.raw_log_piece
    raw_log_join := B₀.raw_log_join
    scale := B₀.scale
    logarithm := B₀.logarithm
    scale_holomorphic := B₀.scale_holomorphic
    logarithm_holomorphic := B₀.logarithm_holomorphic
    lifted_identity := B₀.lifted_identity
    error := B₀.error
    scale_approximation := B₀.scale_approximation
    logarithm_approximation := B₀.logarithm_approximation
    comparison := B₀.comparison
    comparison_positive := B₀.comparison_positive
    scale_real_bound := B₀.scale_real_bound
    barrier_bound := B₀.barrier_bound
    side_defining := B₀.side_defining
    positive := B₀.positive
    side_fringe := B₀.side_fringe }
  let growth : CoupledProxyGrowth coupled proxies := {
    far := {
      threshold := g₀.far.threshold
      expressions := g₀.far.expressions
      packet_ready := g₀.far.packet_ready }
    proxy_ready := g₀.proxy_ready
    backstep := g₀.backstep
    backstep_nonnegative := g₀.backstep_nonnegative
    backstep_root := g₀.backstep_root
    backstep_pos := g₀.backstep_pos
    constant := g₀.constant
    constant_positive := g₀.constant_positive
    growth := fun i z hz hr hu =>
      g₀.growth i z hz hr ((add_le_add (hs i) (le_refl g₀.backstep)).trans hu)
    side_growth := fun i z hz hx hr hu =>
      g₀.side_growth i z hz hx hr (lt_of_le_of_lt (add_le_add (hs i) (le_refl g₀.backstep)) hu)
    safe_columns := fun i col hu hr =>
      g₀.safe_columns i col ((add_le_add (hs i) (le_refl g₀.backstep)).trans hu) hr }
  let backUpgrade (upg : PrecedingTransitionUpgrade coupled proxies) : PrecedingTransitionUpgrade G B₀ := by
    let margin := upg.anchorMargin + ρ
    have hmargin : 0 ≤ margin := by
      dsimp [margin]
      linarith [upg.anchorMargin_nonnegative, hshift]
    let farBack : CoupledFarThreshold G := {
      threshold := upg.far.threshold
      expressions := upg.far.expressions
      packet_ready := upg.far.packet_ready }
    let oldUpgrade : PrecedingTransitionUpgrade G B₀ := {
      constant := upg.constant
      constant_positive := upg.constant_positive
      precision := upg.precision
      precision_positive := upg.precision_positive
      anchorMargin := margin
      anchorMargin_nonnegative := hmargin
      far := farBack
      bound := by
        intro i sign hprev z hz hanchor hready
        have hz' : z ∈ precedingFringeTargets B₀ i sign hprev := by
          simpa [precedingFringeTargets, proxies, family, transportControlledPacketTests,
            tests, ZeroTargets.movedTest] using hz
        have hanchor' : (A.test i).workingAnchor + ρ + upg.anchorMargin ≤ z.re := by
          dsimp only [margin] at hanchor
          linarith
        have hready' : upg.far.threshold.Ready (family.test i).path z.re := by
          simpa [farBack, family, transportControlledPacketTests, tests, ZeroTargets.movedTest] using hready
        have h := upg.bound i sign hprev z hz' hanchor' hready'
        let label : PacketLabel m := ⟨p.castSucc, prefixCoefficients ell p⟩
        have hjet := packetAtom_jet_eq (hpath i) (hordinary i) (hgeometry i)
          (E i) (PacketAtom.raw sign label)
        change ((transportPacketEvaluation (hpath i) (hordinary i) (hgeometry i)
          (E i)).raw sign label).jet =
            ((E i).raw sign label).jet at hjet
        change ‖((transportPacketEvaluation (hpath i) (hordinary i) (hgeometry i)
          (E i)).raw sign label).jet [] z‖ ≤
            upg.constant * Real.exp (-upg.precision *
              (family.test i).path.joinCost (previousLevel p hprev) z.re) at h
        rw [hjet] at h
        exact h }
    exact oldUpgrade
  let copy : CoupledShiftCopy G B₀ g₀ Bk ρ := {
    backstep := B'
    backstep_le := hle
    family := family
    evaluation := evaluation
    path := hpath
    ordinary := hordinary
    geometry := hgeometry
    anchor := by
      intro i
      simp only [family, transportControlledPacketTests, tests, ZeroTargets.movedTest]
    coupled := coupled
    control := control
    proxies := proxies
    growth := growth
    domain_eq := fun _ => rfl
    barrier_eq := fun _ => rfl
    narrowing_start := fun _ => rfl
    growth_threshold := rfl
    growth_backstep := rfl
    prelim := by
      intro oldPre i N hN
      obtain ⟨M, start, hM, hbound⟩ := oldPre i N hN
      exact ⟨M, start, hM, hbound⟩
    upgrade_back := fun upg => ⟨backUpgrade upg⟩ }
  have copied : CopiedSourceMeasures G copy.coupled := by
    intro i sign
    exact ⟨Equiv.refl _, fun _ => ⟨HEq.rfl, rfl, rfl, rfl, rfl, fun _ => Iff.rfl⟩⟩
  exact ⟨copy, rfl, rfl, rfl, fun _ _ => rfl, fun _ => rfl, rfl, rfl, copied,
    fun upg => ⟨backUpgrade upg, rfl, rfl, rfl⟩⟩

/-- The shifted columns keep the thresholds and transport a later upgrade back. -/
theorem exists_shifted_columns_with_source_measures {G : CoupledFamily A E p ell} {B₀ : CoupledProxyFamily G}
    {g₀ : CoupledProxyGrowth G B₀} {Bk ρ : ℝ} (Q : CoupledQuantitativeControl G)
    (hw : CoupledShiftWindow G B₀ g₀ Bk ρ) :
    ∃ (R₁ : PacketRequest m n k b) (A₁ : ControlledPacketTests F b R₁ ι)
      (E₁ : ∀ q, PacketEvaluation C (A₁.test q)) (G₁ : CoupledFamily A₁ E₁ p ell)
      (Q₁ : CoupledQuantitativeControl G₁) (B₁ : CoupledProxyFamily G₁)
      (growth : CoupledProxyGrowth G₁ B₁) (_ : CoupledLeftColumns G₁ B₁ growth),
      (∀ q, (A₁.test q).path = (A.test q).path) ∧
      (PreliminaryCoupledDecay G B₀ → PreliminaryCoupledDecay G₁ B₁) ∧
      G₁.sourcePrecision = G.sourcePrecision ∧ Q₁.epsilon = Q.epsilon ∧ B₁.comparison = B₀.comparison ∧
      (∀ q j, (A₁.test q).geometry.epsilon j = (A.test q).geometry.epsilon j) ∧
      (∀ q, (A₁.test q).geometry.commonStart = (A.test q).geometry.commonStart) ∧
      Q₁.far.threshold = Q.far.threshold ∧ B₁.far.threshold = B₀.far.threshold ∧
      CopiedSourceMeasures G G₁ ∧
      ∀ upg : PrecedingTransitionUpgrade G₁ B₁, ∃ U : PrecedingTransitionUpgrade G B₀,
        U.precision = upg.precision ∧ U.anchorMargin = upg.anchorMargin + (ρ + g₀.backstep) ∧
        U.far.threshold = upg.far.threshold := by
  -- Increase both parameters by the same amount, preserving the left cut.
  let d := g₀.backstep
  have he (i : ι) : (A.test i).workingAnchor + (ρ + d) - (Bk + d) =
      (A.test i).workingAnchor + ρ - Bk := by ring
  have hw' : CoupledShiftWindow G B₀ g₀ (Bk + d) (ρ + d) := {
    backstep_le := hw.backstep_le.trans (le_add_of_nonneg_right g₀.backstep_nonnegative)
    width := by
      obtain ⟨c, hc, hrate, hwidth⟩ := hw.width
      exact ⟨c, hc, hrate, fun i => (hwidth i).trans (le_add_of_nonneg_right g₀.backstep_nonnegative)⟩
    shift_le := add_le_add hw.shift_le le_rfl
    ordinary_start := fun i => by rw [he]; exact hw.ordinary_start i
    path_start := fun i => by rw [he]; exact hw.path_start i
    room_start := fun i sign j => by rw [he]; exact hw.room_start i sign j
    narrowing_start := fun i => by rw [he]; exact hw.narrowing_start i
    growth_start := fun i => by rw [he]; exact hw.growth_start i
    ready := fun i => by rw [he]; exact hw.ready i
    regular := fun i => by rw [he]; exact hw.regular i
    frontier_clean := fun i => by rw [he]; exact hw.frontier_clean i }
  obtain ⟨M, hsp, heps, hcomp, hgeps, hgcs, hQ, hB, copied, hback⟩ := exists_coupledShiftCopy_with_source_measures Q hw'
  obtain ⟨L⟩ := coupledLeftColumns_of_shiftCopy hw' M
  exact ⟨_, M.family, M.evaluation, M.coupled, M.control, M.proxies, M.growth, L, M.path, M.prelim,
    hsp, heps, hcomp, hgeps, hgcs, hQ, hB, copied, hback⟩

#print axioms exists_shifted_columns_with_source_measures

end Hilbert16.CleanRoom
