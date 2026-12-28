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
import Hilbert16.FlagPaths.FamilyCapControl
import Hilbert16.Separation.ShiftedCopies
import Hilbert16.ZeroTargets.MovedChildWindow
/-! # The shifted copy of a coupled family with its constants displayed

The shifted copy of a coupled family with a quantitative control (as `exists_coupledShiftCopy`), with the source
precision of the copy's coupling, the angle bounds of its control and the comparison of its proxies equal to the
original's, and an upgrade back to the original of the same precision (`exists_coupledShiftCopy_explicit`).
Source: `03-separation.tex:106–112,1243–1256,1380–1392`. -/

set_option autoImplicit false

noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m}

private lemma geometry_coupledDomain_eq {P1 P2 : FreePath F} (hpath : P1 = P2)
    {G1 : AngularGeometry P1} {G2 : AngularGeometry P2} (hgeometry : HEq G1 G2)
    (sign : Bool) (q : Fin m) :
    coupledDomain G1 sign q = coupledDomain G2 sign q := by
  subst hpath
  cases hgeometry
  rfl

private lemma geometry_coupledInterior_eq {P1 P2 : FreePath F} (hpath : P1 = P2)
    {G1 : AngularGeometry P1} {G2 : AngularGeometry P2} (hgeometry : HEq G1 G2)
    (sign : Bool) (j q : Fin m) :
    coupledInterior G1 sign j q = coupledInterior G2 sign j q := by
  subst hpath
  cases hgeometry
  rfl

private lemma geometry_coupledClosedInterior_eq {P1 P2 : FreePath F} (hpath : P1 = P2)
    {G1 : AngularGeometry P1} {G2 : AngularGeometry P2} (hgeometry : HEq G1 G2)
    (sign : Bool) (j q : Fin m) :
    coupledClosedInterior G1 sign j q = coupledClosedInterior G2 sign j q := by
  subst hpath
  cases hgeometry
  rfl

private lemma geometry_sideWeight_eq {P1 P2 : FreePath F} (hpath : P1 = P2)
    {G1 : AngularGeometry P1} {G2 : AngularGeometry P2} (hgeometry : HEq G1 G2) :
    G1.sideWeight = G2.sideWeight := by
  subst hpath
  cases hgeometry
  rfl

private lemma geometry_field_eq {P1 P2 : FreePath F} (hpath : P1 = P2)
    {G1 : AngularGeometry P1} {G2 : AngularGeometry P2} (hgeometry : HEq G1 G2)
    {α : Sort _} (f : ∀ {P : FreePath F}, AngularGeometry P → α) :
    f G1 = f G2 := by
  subst hpath
  cases hgeometry
  rfl

/-- The copy's window lies in the original window: it starts later on the same path. -/
private lemma copy_inWindow {R : PacketRequest m n k b} {B : ℝ} {hle : R.backstep ≤ B}
    {T : PacketTest F n b R} {U : PacketTest F n b (R.withBackstep B hle)}
    (hpath : U.path = T.path) (hs : T.workingAnchor - R.backstep ≤ U.workingAnchor - B)
    {H : RateThreshold m} {u : ℝ} (h : U.InWindow H u) : T.InWindow H u :=
  ⟨hs.trans h.1, hpath ▸ h.2⟩

private noncomputable def copyCoupledPacket {R : PacketRequest m n k b}
    {B : ℝ} {hle : R.backstep ≤ B}
    {T : PacketTest F n b R} {U : PacketTest F n b (R.withBackstep B hle)}
    (hpath : U.path = T.path) (hordinary : U.ordinary = T.ordinary)
    (hgeometry : HEq U.geometry T.geometry)
    (hs : T.workingAnchor - R.backstep ≤ U.workingAnchor - B)
    {E : PacketEvaluation C T} {sign : Bool} {q : Fin m} {ν : Space m}
    {H : RateThreshold m} (P : CoupledPacket E sign q ν H) :
    CoupledPacket (transportPacketEvaluation hpath hordinary hgeometry E) sign q ν H where
  normalization_dominance := by
    rw [geometry_sideWeight_eq hpath hgeometry]
    exact P.normalization_dominance
  piece := fun j hj => by
    have hroom := congrArg BandRoom.domain (geometry_room_eq hpath hgeometry sign j)
    exact transportFormulaEvaluation hpath hordinary hgeometry E
      (coupledFormula sign j q ν)
      ((T.geometry.room sign j).domain ∩ E.domain sign ⟨j.castSucc, prefixCoefficients ν j⟩)
      ((U.geometry.room sign j).domain ∩ E.domain sign ⟨j.castSucc, prefixCoefficients ν j⟩)
      (by rw [hroom]) (P.piece j hj)
  piece_domain := by
    intro j hj z hz htop
    have hroom := geometry_room_eq hpath hgeometry sign j
    refine P.piece_domain j hj z ⟨?_, copy_inWindow hpath hs hz.2⟩ ?_
    · have h := hz.1
      change z ∈ (U.geometry.room sign j).belowSide at h
      rw [hroom] at h
      exact h
    · intro hjq
      have h := htop hjq
      rw [hroom] at h
      exact h
  value := P.value
  smooth := by
    rw [geometry_coupledDomain_eq hpath hgeometry sign q]
    exact fun z hz hw => P.smooth z hz (copy_inWindow hpath hs hw)
  central_holomorphic := by
    rw [geometry_coupledInterior_eq hpath hgeometry sign C.firstBand q,
      geometry_coupledDomain_eq hpath hgeometry sign q]
    exact fun z hz hw => P.central_holomorphic z hz (copy_inWindow hpath hs hw)
  interior_identity := by
    intro j hj z hinside hdomain hw
    rw [geometry_coupledInterior_eq hpath hgeometry sign j q] at hinside
    rw [geometry_coupledDomain_eq hpath hgeometry sign q] at hdomain
    exact P.interior_identity j hj z hinside hdomain (copy_inWindow hpath hs hw)
  closed_interior_local := by
    intro j hj z hinside hdomain hw
    rw [geometry_coupledClosedInterior_eq hpath hgeometry sign j q] at hinside
    rw [geometry_coupledDomain_eq hpath hgeometry sign q] at hdomain
    exact P.closed_interior_local j hj z hinside hdomain (copy_inWindow hpath hs hw)
  joinRule := fun j hj => by
    have hcollar := congrArg BandRoom.collar (geometry_room_eq hpath hgeometry sign j)
    exact {
      value := (P.joinRule j hj).value
      smooth := by
        simpa only [hcollar] using (P.joinRule j hj).smooth
      real_range := by
        intro z hz
        have hz' : z ∈ (T.geometry.room sign j).collar := by
          simpa only [hcollar] using hz
        exact (P.joinRule j hj).real_range z hz' }
  join_left := by
    intro j hj z hz hside
    have hroom := geometry_room_eq hpath hgeometry sign j
    have hcollar := congrArg BandRoom.collar hroom
    have hz' : z ∈ (T.geometry.room sign j).collar := by
      simpa only [hcollar] using hz
    have hside' : signedHeight sign z ≤ (T.geometry.room sign j).good z.re -
        (T.geometry.room sign j).collarWidth z.re / 2 := by simpa only [hroom] using hside
    change (P.joinRule j hj).value z = 0
    exact P.join_left j hj z hz' hside'
  join_right := by
    intro j hj z hz hside
    have hroom := geometry_room_eq hpath hgeometry sign j
    have hcollar := congrArg BandRoom.collar hroom
    have hz' : z ∈ (T.geometry.room sign j).collar := by
      simpa only [hcollar] using hz
    have hside' : (T.geometry.room sign j).good z.re +
        (T.geometry.room sign j).collarWidth z.re / 2 ≤ signedHeight sign z := by
      simpa only [hroom] using hside
    change (P.joinRule j hj).value z = 1
    exact P.join_right j hj z hz' hside'
  interpolation := by
    intro j hj z hz hdomain hw
    have hroom := geometry_room_eq hpath hgeometry sign j
    have hcollar := congrArg BandRoom.collar hroom
    have hz' : z ∈ (T.geometry.room sign j).collar := by
      simpa only [hcollar] using hz
    have hdomain' : z ∈ coupledDomain T.geometry sign q := by
      simpa only [geometry_coupledDomain_eq hpath hgeometry sign q] using hdomain
    change P.value z = (1 - (P.joinRule j hj).value z) *
      (P.piece j hj.le).jet [] z + (P.joinRule j hj).value z *
      (P.piece ⟨j.val + 1, lt_of_le_of_lt (Nat.succ_le_of_lt hj) q.isLt⟩
        (by change j.val + 1 ≤ q.val; exact Nat.succ_le_of_lt hj)).jet [] z
    exact P.interpolation j hj z hz' hdomain' (copy_inWindow hpath hs hw)
  rate := P.rate
  rate_smooth := by
    intro l hl
    rw [geometry_coupledDomain_eq hpath hgeometry sign q]
    exact P.rate_smooth l hl
  rate_piece := by
    intro j hj l z hl hinside hdomain
    rw [geometry_coupledInterior_eq hpath hgeometry sign j q] at hinside
    rw [geometry_coupledDomain_eq hpath hgeometry sign q] at hdomain
    simpa only [geometry_determination_any_scale_eq hpath hgeometry sign j l z] using
      P.rate_piece j hj l z hl hinside hdomain
  rate_interpolation := by
    intro j hj l z hl hz hdomain
    have hcollar := congrArg BandRoom.collar (geometry_room_eq hpath hgeometry sign j)
    have hz' : z ∈ (T.geometry.room sign j).collar := by
      simpa only [hcollar] using hz
    have hdomain' : z ∈ coupledDomain T.geometry sign q := by
      simpa only [geometry_coupledDomain_eq hpath hgeometry sign q] using hdomain
    simpa only [geometry_determination_any_scale_eq hpath hgeometry sign j l z,
      geometry_determination_any_scale_eq hpath hgeometry sign ⟨j.val + 1, by omega⟩ l z] using
      P.rate_interpolation j hj l z hl hz' hdomain'
  closed_rate_local := by
    intro j hj l z hl hinside hdomain
    have hinside' : z ∈ coupledClosedInterior T.geometry sign j q := by
      simpa only [geometry_coupledClosedInterior_eq hpath hgeometry sign j q] using hinside
    have hdomain' : z ∈ coupledDomain T.geometry sign q := by
      simpa only [geometry_coupledDomain_eq hpath hgeometry sign q] using hdomain
    filter_upwards [P.closed_rate_local j hj l z hl hinside' hdomain'] with w hw
    simpa only [geometry_determination_any_scale_eq hpath hgeometry sign j l w] using hw
  cover := by
    intro z hdomain
    rw [geometry_coupledDomain_eq hpath hgeometry sign q] at hdomain
    rcases P.cover z hdomain with hclosed | hjoin
    · rcases hclosed with ⟨j, hj, hz⟩
      have hz' : z ∈ coupledClosedInterior U.geometry sign j q := by
        simpa only [geometry_coupledClosedInterior_eq hpath hgeometry sign j q] using hz
      exact Or.inl ⟨j, hj, hz'⟩
    · rcases hjoin with ⟨j, hj, hz⟩
      have hz' : z ∈ (U.geometry.room sign j).collar := by
        simpa only [congrArg BandRoom.collar (geometry_room_eq hpath hgeometry sign j)] using hz
      exact Or.inr ⟨j, hj, hz'⟩
  joinConstant := P.joinConstant
  joinConstant_positive := P.joinConstant_positive
  joinPrecision := P.joinPrecision
  joinPrecision_positive := P.joinPrecision_positive
  join_error := by
    intro j hj z hz hready
    have hcollar := congrArg BandRoom.collar (geometry_room_eq hpath hgeometry sign j)
    have hz' : z ∈ (T.geometry.room sign j).collar := by
      simpa only [hcollar] using hz
    have hready' : T.InWindow H z.re := copy_inWindow hpath hs hready
    have hcost : U.path.joinCost j z.re = T.path.joinCost j z.re := by rw [hpath]
    change ‖(P.piece j hj.le).jet [] z -
        (P.piece ⟨j.val + 1, lt_of_le_of_lt (Nat.succ_le_of_lt hj) q.isLt⟩
          (by change j.val + 1 ≤ q.val; exact Nat.succ_le_of_lt hj)).jet [] z‖ ≤
      P.joinConstant * Real.exp (-P.joinPrecision * U.path.joinCost j z.re)
    rw [hcost]
    exact P.join_error j hj z hz' hready'
  sourceCount := P.sourceCount
  sourceBand := P.sourceBand
  sourceBand_le := P.sourceBand_le
  source := fun r => transportPacketSource hpath hordinary hgeometry (P.source r)
  source_in_band := by
    intro r
    change Function.support (P.source r).value ⊆
      (U.geometry.room sign (P.sourceBand r)).domain
    simpa only [congrArg BandRoom.domain
      (geometry_room_eq hpath hgeometry sign (P.sourceBand r))] using P.source_in_band r
  source_stops_at_join := by
    intro r z hnz hj
    simpa only [geometry_room_eq hpath hgeometry sign (P.sourceBand r)] using
      P.source_stops_at_join r z hnz hj
  exact_defect := by
    intro z hz hready
    rw [geometry_coupledDomain_eq hpath hgeometry sign q] at hz
    have hready' : T.InWindow H z.re := copy_inWindow hpath hs hready
    simpa only [hpath, transportPacketSource] using P.exact_defect z hz hready'

private noncomputable def copyCoupledFamily {R : PacketRequest m n k b}
    {B : ℝ} {hle : R.backstep ≤ B} {A : ControlledPacketTests F b R ι}
    {E : ∀ i, PacketEvaluation C (A.test i)} {q : Fin m} {ν : Space m}
    (G : CoupledFamily A E q ν)
    (tests : ι → PacketTest F n b (R.withBackstep B hle))
    (hpath : ∀ i, (tests i).path = (A.test i).path)
    (hordinary : ∀ i, (tests i).ordinary = (A.test i).ordinary)
    (hgeometry : ∀ i, HEq (tests i).geometry (A.test i).geometry)
    (caps : FamilyCapControl tests)
    (hs : ∀ i, (A.test i).workingAnchor - R.backstep ≤ (tests i).workingAnchor - B) :
    CoupledFamily (transportControlledPacketTests A tests hpath hordinary hgeometry caps)
      (fun i => transportPacketEvaluation (hpath i) (hordinary i) (hgeometry i) (E i)) q ν where
  bounds := transportDifferentiatedPacketBounds hpath hordinary hgeometry caps hs G.bounds
  packet := by
    intro i sign
    have hthreshold :
        (transportDifferentiatedPacketBounds hpath hordinary hgeometry caps hs G.bounds).threshold =
          G.bounds.threshold := rfl
    simpa only [transportControlledPacketTests, hthreshold] using
      copyCoupledPacket (hpath i) (hordinary i) (hgeometry i) (hs i) (G.packet i sign)
  sourceCount := G.sourceCount
  sourcePrecision := G.sourcePrecision
  sourcePrecision_positive := G.sourcePrecision_positive
  commonBound := G.commonBound
  commonBound_positive := G.commonBound_positive
  source_count := G.source_count
  source_precision := G.source_precision
  source_prefactor := G.source_prefactor
  source_cost := G.source_cost
  join_precision := G.join_precision
  join_constant := G.join_constant

/-- A shifted copy of a coupled family that already carries a quantitative control: the control is
copied field by field, because the request only changes its backstep and each test only its working
anchor and its backstep, so the copy carries the same quantitative control. The copy keeps the source precision, the
angle bounds and the comparison, and its upgrades go back at the same precision.
Source: 03-separation.tex:106–112,1243–1256,1380–1392. -/
theorem exists_coupledShiftCopy_explicit {G : CoupledFamily A E p ell}
    {B₀ : CoupledProxyFamily G} {g₀ : CoupledProxyGrowth G B₀} {Bk ρ : ℝ}
    (Q : CoupledQuantitativeControl G) (hw : CoupledShiftWindow G B₀ g₀ Bk ρ) :
    ∃ M : CoupledShiftCopy G B₀ g₀ Bk ρ,
      M.coupled.sourcePrecision = G.sourcePrecision ∧ M.control.epsilon = Q.epsilon ∧
      M.proxies.comparison = B₀.comparison ∧
      (∀ i j, (M.family.test i).geometry.epsilon j = (A.test i).geometry.epsilon j) ∧
      (∀ i, (M.family.test i).geometry.commonStart = (A.test i).geometry.commonStart) ∧
      ∀ upg : PrecedingTransitionUpgrade M.coupled M.proxies,
        ∃ U : PrecedingTransitionUpgrade G B₀, U.precision = upg.precision := by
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
    upgrade_back := by
      intro upg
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
      exact ⟨oldUpgrade⟩ }
  refine ⟨copy, rfl, rfl, rfl, fun _ _ => rfl, fun _ => rfl, fun upg => ?_⟩
  change PrecedingTransitionUpgrade coupled proxies at upg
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
  exact ⟨oldUpgrade, rfl⟩

#print axioms exists_coupledShiftCopy_explicit

end Hilbert16.CleanRoom
