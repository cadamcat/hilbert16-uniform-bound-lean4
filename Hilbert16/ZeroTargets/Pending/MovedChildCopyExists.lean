import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.AngularControlTransport
import Hilbert16.Blueprint.FlagCalculus.IsolationData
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
import Hilbert16.FlagPaths.FiniteCapControl
import Hilbert16.ZeroTargets.MovedChildWindow
/-!
Zero subtrees: the coupling of an isolated child on its moved test.
Source: 03-separation.tex:106–112,1243–1256.
-/

noncomputable section

namespace Hilbert16.ZeroTargets

open Set Filter Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}
  {p : Fin m} {ell : Space m} {G : SelectedCoupledPrefix V p ell} {c : ℝ}
  {earlier : EarlierChildrenUpgraded G c} {hp : p.val + 1 < m}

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
    {B : ℝ} {hle : R.backstep ≤ B} {A : ControlledPacketTests F b R Unit}
    {E : ∀ i, PacketEvaluation C (A.test i)} {q : Fin m} {ν : Space m}
    (G : CoupledFamily A E q ν)
    (tests : Unit → PacketTest F n b (R.withBackstep B hle))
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
      copyCoupledPacket (p := q) (hpath i) (hordinary i) (hgeometry i) (hs i) (G.packet i sign)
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

/-- Increasing the backstep by the shift of the working anchor preserves the original
cut, so the proxy domains and the full forward bounds are unchanged.
Source: 03-separation.tex:106–112,799–817,1243–1256. -/
theorem exists_movedChildCopy {I : ChildIsolation G c earlier hp}
    {B₀ : CoupledProxyFamily I.next.coupled} {g₀ : CoupledProxyGrowth I.next.coupled B₀}
    {B a : ℝ} (hw : MovedChildWindow I B₀ g₀ B a) :
    Nonempty (MovedChildCopy I B₀ g₀ B a) := by
  have hB : 0 ≤ B := le_trans I.next.request.backstep_nonnegative hw.backstep_le
  have ha : I.next.test.workingAnchor ≤ a := by linarith [hw.anchor_le]
  let B' := I.next.request.backstep + (a - I.next.test.workingAnchor)
  have hle : I.next.request.backstep ≤ B' := le_add_of_nonneg_right (sub_nonneg.mpr ha)
  have hcut : I.next.test.workingAnchor - I.next.request.backstep = a - B' := by
    dsimp only [B']
    ring
  let T := movedTest I.next.test B' hle a ha
    (I.next.test.backstep_room.trans_eq hcut) (I.next.test.path_backstep.trans_eq hcut) hcut
  let tests : Unit → PacketTest F n b (I.next.request.withBackstep B' hle) := fun _ => T
  have hpath : ∀ i, (tests i).path = (I.next.family.test i).path := by
    intro i; cases i; rfl
  have hordinary : ∀ i, (tests i).ordinary = (I.next.family.test i).ordinary := by
    intro i; cases i; rfl
  have hgeometry : ∀ i, HEq (tests i).geometry (I.next.family.test i).geometry := by
    intro i; cases i; exact HEq.rfl
  have caps : FamilyCapControl tests :=
    FamilyCapControl.of_finite tests (fun i => by rw [hpath i]; exact I.next.family.free_rules i)
  let family := transportControlledPacketTests I.next.family tests hpath hordinary hgeometry caps
  let evaluation : ∀ i, PacketEvaluation C (family.test i) := fun i =>
    transportPacketEvaluation (hpath i) (hordinary i) (hgeometry i) (I.next.evaluation i)
  have hs : ∀ i, (I.next.family.test i).workingAnchor - I.next.request.backstep ≤
      (tests i).workingAnchor - B' := by
    intro i
    cases i
    exact hcut.le
  let coupled := copyCoupledFamily I.next.coupled tests hpath hordinary hgeometry caps hs
  let control : CoupledQuantitativeControl coupled := {
    far := {
      threshold := I.next.control.far.threshold
      expressions := I.next.control.far.expressions
      packet_ready := I.next.control.far.packet_ready }
    raw_labels := I.next.control.raw_labels
    retained_joins := I.next.control.retained_joins
    normalizations := I.next.control.normalizations
    zeroth := I.next.control.zeroth
    first := I.next.control.first
    polylogPower := I.next.control.polylogPower
    bufferPower := I.next.control.bufferPower
    polylog_bound := I.next.control.polylog_bound
    buffer_bound := I.next.control.buffer_bound
    sideWeight := I.next.control.sideWeight
    side_weight_bound := I.next.control.side_weight_bound
    leading_buffer := I.next.control.leading_buffer
    epsilon := I.next.control.epsilon
    epsilon_positive := I.next.control.epsilon_positive
    epsilon_fixed := I.next.control.epsilon_fixed
    second_order := I.next.control.second_order
    taylor_order := I.next.control.taylor_order
    widthPower := I.next.control.widthPower
    room_widths := I.next.control.room_widths
    marginConstant := I.next.control.marginConstant
    marginConstant_positive := I.next.control.marginConstant_positive
    side_margin := I.next.control.side_margin
    collar_upper := I.next.control.collar_upper
    collar_window := I.next.control.collar_window
    domains_open := I.next.control.domains_open
    value_overlap := I.next.control.value_overlap
    rate_overlap := I.next.control.rate_overlap
    central_overlap := I.next.control.central_overlap
    source_owned := I.next.control.source_owned
    cutoffLoss := I.next.control.cutoffLoss
    join_cutoff_smooth := I.next.control.join_cutoff_smooth
    join_cutoff_loss := I.next.control.join_cutoff_loss
    clock_comparison := I.next.control.clock_comparison
    gap_comparisons := I.next.control.gap_comparisons
    forward_ready := I.next.control.forward_ready
    inner_proxies := by
      intro hpos
      let P := I.next.control.inner_proxies hpos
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
          P.lifted_identity i q z hq hz
            ⟨lt_of_le_of_lt (add_le_add (hs i) (le_refl P.offset)) hu.1, hu.2⟩
        scale_approximation := P.scale_approximation
        logarithm_approximation := P.logarithm_approximation }
  }
  let proxies : CoupledProxyFamily coupled := {
    far := {
      threshold := B₀.far.threshold
      expressions := B₀.far.expressions
      packet_ready := B₀.far.packet_ready }
    narrowing := fun _ => B₀.narrowing ()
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
  let copy : MovedChildCopy I B₀ g₀ B a := {
    backstep := B'
    backstep_le := hle
    family := family
    evaluation := evaluation
    path := rfl
    ordinary := rfl
    geometry := HEq.rfl
    anchor := rfl
    coupled := coupled
    control := control
    proxies := proxies
    growth := growth
    domain_eq := rfl
    barrier_eq := rfl
    narrowing_start := rfl
    growth_threshold := rfl
    growth_backstep := rfl
    prelim := by
      intro oldPre
      intro i N hN
      cases i
      obtain ⟨M, start, hM, hbound⟩ := oldPre B₀ () N hN
      refine ⟨M, start, hM, ?_⟩
      intro u hu hdom
      exact hbound u hu hdom
    upgrade_back := by
      intro upg
      let margin := upg.anchorMargin + (a - I.next.test.workingAnchor)
      have hmargin : 0 ≤ margin := by
        dsimp [margin]
        linarith [upg.anchorMargin_nonnegative, hw.anchor_le]
      let farBack : CoupledFarThreshold I.next.coupled := {
        threshold := upg.far.threshold
        expressions := upg.far.expressions
        packet_ready := by
          intro i u hu
          cases i
          exact upg.far.packet_ready () u hu }
      let oldUpgrade : PrecedingTransitionUpgrade I.next.coupled B₀ := {
        constant := upg.constant
        constant_positive := upg.constant_positive
        precision := upg.precision
        precision_positive := upg.precision_positive
        anchorMargin := margin
        anchorMargin_nonnegative := hmargin
        far := farBack
        bound := by
          intro i sign hprev z hz hanchor hready
          cases i
          have hz' : z ∈ precedingFringeTargets B₀ () sign hprev := by
            simpa [precedingFringeTargets, proxies, CoupledProxyFamily.domain,
              family, transportControlledPacketTests, tests, T, movedTest] using hz
          have hanchor' : a + upg.anchorMargin ≤ z.re := by
            dsimp [margin] at hanchor
            linarith
          have hready' : upg.far.threshold.Ready (family.test ()).path z.re := by
            simpa [farBack, family, transportControlledPacketTests, tests, T, movedTest] using hready
          have h := upg.bound () sign hprev z hz' hanchor' hready'
          let q : Fin m := ⟨p.val + 1, hp⟩
          let label : PacketLabel m :=
            ⟨q.castSucc, prefixCoefficients (Function.update ell p c) q⟩
          have hjet := packetAtom_jet_eq (hpath ()) (hordinary ()) (hgeometry ())
            (I.next.evaluation ()) (PacketAtom.raw sign label)
          change ((transportPacketEvaluation (hpath ()) (hordinary ()) (hgeometry ())
            (I.next.evaluation ())).raw sign label).jet =
              ((I.next.evaluation ()).raw sign label).jet at hjet
          change ‖((transportPacketEvaluation (hpath ()) (hordinary ()) (hgeometry ())
            (I.next.evaluation ())).raw sign label).jet [] z‖ ≤
              upg.constant * Real.exp (-upg.precision *
                (family.test ()).path.joinCost (previousLevel q hprev) z.re) at h
          rw [hjet] at h
          exact h }
      exact ⟨B₀, ⟨oldUpgrade⟩⟩ }
  exact ⟨copy⟩

end Hilbert16.ZeroTargets
