import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.SourceRatios.Part1
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.ZeroTrees
import Hilbert16.Blueprint.FlagCalculus.ZeroUpgrade.Part1
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ClockValues
import Hilbert16.CleanRoom.Calculus.NumberMembersUpgrade
import Hilbert16.CleanRoom.Calculus.NumberUniformTransport
import Hilbert16.CleanRoom.Calculus.TerminalGrowthGeometryClock
import Hilbert16.Separation.ClockValue
import Hilbert16.Separation.ForwardDomains
import Hilbert16.Separation.Pending.UniformMemberTransportFar
import Hilbert16.Separation.Pending.UniformMemberUpgrade
import Hilbert16.Separation.ProxyNarrowingControls
import Hilbert16.Separation.SuccessorFamilies
import Hilbert16.Separation.UniformFamilies
import Hilbert16.ZeroTargets.ChildTransport
import Hilbert16.ZeroTargets.SelectedTest
/-! # Transport of a preceding-fringe estimate on the same marked paths

The new room is entered when the proxy is ready on a ray. Its start
uses one absolute far position and the actual clock comparisons, plus
the donor's working-anchor offset and the rectangle margin.
Source: `03-separation.tex:91–112,901–907,1243–1256,1336–1392`;
`04-calculus.tex:40–43,59–68`. -/

noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Separation
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m} {ell : Space m}

open Hilbert16.PackageProofs.FirstLeafTargetFamilies
open private samePacketPath_of_heq_family transportNarrowing transportNarrowing_room
  transportNarrowing_epsilon transportNarrowing_error transportNarrowing_constant transportNarrowing_sideWeight
  transportNarrowing_polylogPower transportNarrowing_bufferPower familyNarrowingFringe_mem_precedingTargets
  precedingFringe_mem_familyEvalDomain
  from Hilbert16.Separation.Pending.UniformMemberUpgrade
open private commonStart_of_contour from Hilbert16.CleanRoom.Calculus.NumberMembersUpgrade

theorem exists_uniform_upgrade_far_clockWithin
    (P : UniformPrefixFamily D p ell) {c : ℝ} (hp : p.val + 1 < m)
    (P' : UniformPrefixFamily D ⟨p.val + 1, hp⟩ (Function.update ell p c))
    (same : ∀ q, SamePacketPath (P.source.family.test q) (P'.source.family.test q))
    (memberPath : ∀ q, SamePacketPath (P.source.family.test q) (P.member q).test)
    (B : CoupledProxyFamily P'.coupling.coupled)
    (upgrade : PrecedingTransitionUpgrade P'.coupling.coupled B)
    {M K : ℝ} (offset : ∀ q, (P'.source.family.test q).workingAnchor ≤
      (P'.source.family.test q).path.anchor + M)
    (clock : ClockValuesAtMost (⟨B.far.threshold.comparisons ++ upgrade.far.threshold.comparisons⟩ :
      RateThreshold m) K)
    {vOld : ℝ} (parentClock : ClockValuesAtMost P.coupling.control.far.threshold vOld) :
    ∃ (far : RateThreshold m) (X : ℕ → ℝ), familyGate P.source.family far ∧
      ClockValuesAtMost far (max vOld (max (K + 4) (max 0 M + upgrade.anchorMargin + 4))) ∧
      (∀ q, (B.narrowing q).geometry.commonStart ≤ X q) ∧
      (∀ q, (P'.source.family.test q).workingAnchor + upgrade.anchorMargin ≤ X q) ∧
      (∀ q u, X q ≤ u → upgrade.far.threshold.Ready (P'.source.family.test q).path u) ∧
      ∀ q u, far.Ready (P.source.family.test q).path u →
        (P.member q).test.path.start < u ∧ X q + 1 ≤ u ∧
          (P.member q).control.far.threshold.Ready (P.member q).test.path u := by
  let H : RateThreshold m := ⟨B.far.threshold.comparisons ++ upgrade.far.threshold.comparisons⟩
  have gateH : familyGate P'.source.family H := gate_append B.far.expressions upgrade.far.expressions
  obtain ⟨T, forward⟩ := P'.coupling.control.forward_ready (Nat.succ_pos p.val) H gateH
  let left (q : ℕ) := clockReach (P'.source.family.test q).path H
    (max T ((P'.source.family.test q).workingAnchor + upgrade.anchorMargin))
  let X (q : ℕ) := left q + 2
  have base (q : ℕ) : max T ((P'.source.family.test q).workingAnchor + upgrade.anchorMargin) ≤ left q :=
    base_le_clockReach _ _ _
  have ray (q : ℕ) (u : ℝ) (hu : left q ≤ u) : H.Ready (P'.source.family.test q).path u := by
    have working := (P'.source.family.test q).commonStart_lt_workingAnchor
    have start := (le_max_right T _).trans ((base q).trans hu)
    refine forward q u (by linarith [upgrade.anchorMargin_nonnegative]) ((le_max_left _ _).trans
      ((base q).trans hu)) (fun e he hc => (clock_le_clockReach _ he hc).trans hu)
  have narrow (q : ℕ) : (B.narrowing q).geometry.commonStart ≤ X q := by
    have common := (P'.source.family.test q).commonStart_lt_workingAnchor
    have start := (le_max_right T _).trans (base q)
    have hreal := B.full_forward q (left q + 1) (by linarith [upgrade.anchorMargin_nonnegative])
      (fun u hu => (ready_append.mp (ray q u (by linarith))).1) (X q) (by dsimp [X]; linarith)
    exact ((real_mem_fullCoupledDomain_iff _ _ _).mp hreal).le
  let extra : RateExpression m × ℝ := (.sinceAnchor, max 0 M + upgrade.anchorMargin + 4)
  let positions := farAt p H T 4
  let far : RateThreshold m :=
    ⟨P.coupling.control.far.threshold.comparisons ++ (positions.comparisons ++ [extra])⟩
  obtain ⟨clockExpr, clockMem, clockEq⟩ := P.clock
  have positionType (e : RateExpression m × ℝ) (he : e ∈ positions.comparisons) :
      (e.1 = .sinceAnchor ∧ e.2 ≤ K + 4) ∨ e.1 = .logarithm (smallestBand p) := by
    rcases List.mem_append.mp he with hclock | hposition
    · obtain ⟨entry, hentry, rfl⟩ := List.mem_map.mp hclock
      obtain ⟨hH, hkind⟩ := List.mem_filter.mp hentry
      have hclock := isClock_eq hkind
      have hvalue : entry.2 ≤ K := clock entry hH hclock
      exact Or.inl ⟨hclock, add_le_add hvalue le_rfl⟩
    · rw [List.mem_singleton] at hposition
      exact Or.inr (congrArg Prod.fst hposition)
  have gatePositions : familyGate P.source.family positions := by
    intro e he
    rcases positionType e he with ⟨hc, -⟩ | hlog
    · exact ⟨clockExpr, clockMem, hc.trans clockEq.symm⟩
    · obtain ⟨t, ht, kind⟩ := P.source.family.logarithm_comparisons (smallestBand p)
      exact ⟨t, ht, hlog.trans kind.symm⟩
  have gate : familyGate P.source.family far := by
    intro e he
    rcases List.mem_append.mp he with member | tail
    · exact P.coupling.control.far.expressions e member
    · rcases List.mem_append.mp tail with member | singleton
      · exact gatePositions e member
      · have eq := List.mem_singleton.mp singleton
        subst e
        exact ⟨clockExpr, clockMem, clockEq.symm⟩
  have clockBound : ClockValuesAtMost far (max vOld (max (K + 4) (max 0 M + upgrade.anchorMargin + 4))) := by
    intro e he hc
    rcases List.mem_append.mp he with member | tail
    · exact (parentClock e member hc).trans (le_max_left _ _)
    · rcases List.mem_append.mp tail with member | singleton
      · rcases positionType e member with ⟨-, bound⟩ | bad
        · exact bound.trans ((le_max_left _ _).trans (le_max_right _ _))
        · rw [hc] at bad
          cases bad
      · have eq := List.mem_singleton.mp singleton
        subst e
        exact (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨far, X, gate, clockBound, narrow, fun q => ?_, fun q u hu => ?_, ?_⟩
  · have hbase := (le_max_right T _).trans (base q)
    dsimp [X]
    linarith
  · have h := ray q u (by dsimp [X] at hu; linarith)
    exact (ready_append.mp h).2
  · intro q u ready
    obtain ⟨hbase, rest⟩ := (ready_append (H₁ := P.coupling.control.far.threshold)
      (H₂ := ⟨positions.comparisons ++ [extra]⟩)).mp ready
    obtain ⟨hpos, hextra⟩ := (ready_append (H₁ := positions)
      (H₂ := ⟨[extra]⟩)).mp rest
    have hspace := hextra extra (List.mem_singleton_self extra)
    change max 0 M + upgrade.anchorMargin + 4 ≤ u - (P.source.family.test q).path.anchor at hspace
    have hworking : (P.source.family.test q).path.anchor < u := by
      linarith [le_max_left 0 M, upgrade.anchorMargin_nonnegative]
    have hparentStart : (P.member q).test.path.start < u := by
      have ha := (P.member q).test.path.anchor_after_start
      rw [← (memberPath q).2.2.2.2.1] at ha
      exact ha.trans hworking
    have hdpos : positions.Ready (P'.source.family.test q).path u :=
      RateThreshold.ready_congr (same q).2.1 (same q).2.2.2.2.1 hpos
    have hdonorAnchor : (P'.source.family.test q).path.anchor < u := by
      rwa [← (same q).2.2.2.2.1]
    have hdonorStart := (P'.source.family.test q).path.anchor_after_start.trans hdonorAnchor
    have hfar := farAt_ready hdpos hdonorStart
    have hleft : left q < u - 3 := by
      refine clockReach_lt (max_lt (by linarith [hfar.1]) ?_) (fun e he hc => ?_)
      · have ho := offset q
        rw [← (same q).2.2.2.2.1] at ho
        linarith [le_max_right 0 M]
      · linarith [hfar.2 e he hc]
    have memberReady : (P.member q).control.far.threshold.Ready (P.member q).test.path u := by
      rw [P.coupling.far q]
      exact RateThreshold.ready_congr (memberPath q).2.1 (memberPath q).2.2.2.2.1 hbase
    exact ⟨hparentStart, by dsimp [X]; linarith, memberReady⟩

theorem uniform_member_upgrade_on_path {D : PacketData C} {p : Fin m} {ell : Space m}
    (P : UniformPrefixFamily D p ell) (c : ℝ) (hp : p.val + 1 < m)
    (P' : UniformPrefixFamily D ⟨p.val + 1, hp⟩ (Function.update ell p c))
    (path : ∀ q, SamePacketPath (P.member q).test (P'.source.family.test q))
    (lifts : ∀ q, (P'.source.evaluation q).lift = ((P.member q).evaluation ()).lift)
    (B : CoupledProxyFamily P'.coupling.coupled)
    (upgrade : PrecedingTransitionUpgrade P'.coupling.coupled B)
    (zero : ZeroSubtree C.tree (PacketLabel.child p (prefixCoefficients ell p) c))
    (q : ℕ) (far : CoupledFarThreshold (P.member q).coupled)
    (hstarts : ∀ u, (P.member q).test.path.start < u →
      far.threshold.Ready (P.member q).test.path u →
        ∀ sign j, ((B.narrowing q).geometry.room sign j).start < u)
    (hready : ∀ u, (B.narrowing q).geometry.commonStart < u →
      far.threshold.Ready (P.member q).test.path u →
        (P'.source.family.test q).workingAnchor + upgrade.anchorMargin ≤ u ∧
          upgrade.far.threshold.Ready (P'.source.family.test q).path u) :
    ∃ U : EarlierChildUpgrade (P.member q) c,
      U.constant = upgrade.constant ∧ U.precision = upgrade.precision ∧ U.far = far ∧
      U.contourHistory = P'.source.history q ∧
      U.selected.geometry.epsilon = (B.narrowing q).geometry.epsilon ∧
      U.selected.geometry.error = (B.narrowing q).geometry.error ∧
      U.selected.geometry.constant = (B.narrowing q).geometry.constant ∧
      U.selected.geometry.sideWeight = (B.narrowing q).geometry.sideWeight ∧
      U.selected.geometry.polylogPower = (B.narrowing q).geometry.polylogPower ∧
      U.selected.geometry.bufferPower = (B.narrowing q).geometry.bufferPower ∧
      U.contourLevel = ⟨p.val + 1, hp⟩ := by
  have hsame_fam := path q
  have hcontour_path : SamePacketPath (P.member q).test
      ((D.pathSupply.state (P'.source.history q)).family.test ()) :=
    samePacketPath_of_heq_family hsame_fam
      (P'.source.request q) (P'.source.tests q)
  let N_selected := transportNarrowing (P'.source.request q) (P'.source.tests q) (B.narrowing q)
  let U : EarlierChildUpgrade (P.member q) c :=
    { zero := zero
      contourHistory := P'.source.history q
      contour_path := hcontour_path
      contour_order := by
        rw [P'.source.request q]
        exact P'.coupling.control.taylor_order (Nat.succ_pos p.val)
      contourLevel := ⟨p.val + 1, hp⟩
      contour_level := Nat.le_succ p.val
      selected := N_selected
      domain := fun sign => {z ∈ precedingFringeTargets B q sign (Nat.succ_pos p.val) |
        (P'.source.family.test q).InWindow P'.coupling.coupled.bounds.threshold z.re}
      raw := fun sign =>
        { lift := ((P'.source.evaluation q).raw sign
            ⟨(⟨p.val + 1, hp⟩ : Fin m).castSucc,
              prefixCoefficients (Function.update ell p c) ⟨p.val + 1, hp⟩⟩).lift
          jet := ((P'.source.evaluation q).raw sign
            ⟨(⟨p.val + 1, hp⟩ : Fin m).castSucc,
              prefixCoefficients (Function.update ell p c) ⟨p.val + 1, hp⟩⟩).jet
          locally_represented := by
            intro z hz
            rw [child_label_next_prefix p ell c hp]
            have hdom : ∀ w, w ∈ {z ∈ precedingFringeTargets B q sign (Nat.succ_pos p.val) |
                (P'.source.family.test q).InWindow P'.coupling.coupled.bounds.threshold z.re} →
                w ∈ (P'.source.evaluation q).domain sign
                  ⟨(⟨p.val + 1, hp⟩ : Fin m).castSucc,
                    prefixCoefficients (Function.update ell p c) ⟨p.val + 1, hp⟩⟩ := fun w hw =>
              precedingFringe_mem_familyEvalDomain P' B q sign w hw.1 hw.2
            obtain ⟨W, r, hWo, hzW, htag, h⟩ :=
              ((P'.source.evaluation q).raw sign
                ⟨(⟨p.val + 1, hp⟩ : Fin m).castSucc,
                  prefixCoefficients (Function.update ell p c)
                    ⟨p.val + 1, hp⟩⟩).locally_represented z (hdom z hz)
            refine ⟨W, r, hWo, hzW, htag, fun w hw => ?_⟩
            rw [ZeroTargets.samePacketPath_input_eq (P.member q).test (P'.source.family.test q) hsame_fam]
            exact h w ⟨hw.1, hdom w hw.2⟩ }
      lift := fun sign => by
        show ((P'.source.evaluation q).raw sign
            ⟨(⟨p.val + 1, hp⟩ : Fin m).castSucc,
              prefixCoefficients (Function.update ell p c) ⟨p.val + 1, hp⟩⟩).lift
          = (((P.member q).evaluation ()).raw sign
            (PacketLabel.child p (prefixCoefficients ell p) c)).lift
        rw [child_label_next_prefix p ell c hp]
        have e1 := (P'.source.evaluation q).raw_lift sign (⟨p.val + 1, hp⟩ : Fin m)
          (prefixCoefficients (Function.update ell p c) ⟨p.val + 1, hp⟩)
        have e2 := ((P.member q).evaluation ()).raw_lift sign (⟨p.val + 1, hp⟩ : Fin m)
          (prefixCoefficients (Function.update ell p c) ⟨p.val + 1, hp⟩)
        have e_lift : (P'.source.evaluation q).lift sign ⟨p.val + 1, hp⟩
            = ((P.member q).evaluation ()).lift sign ⟨p.val + 1, hp⟩ := by
          rw [lifts q]
        rw [e1, e_lift]
        exact e2.symm
      constant := upgrade.constant
      constant_positive := upgrade.constant_positive
      precision := upgrade.precision
      precision_positive := upgrade.precision_positive
      far := far
      selected_ready := fun u hu hfar sign j => by
        rw [transportNarrowing_room (P'.source.request q) (P'.source.tests q)]
        exact hstarts u ((P.member q).test.geometry.path_start.trans_lt hu) hfar sign j
      covers_fringe := fun sign z hfr hgt hfar => by
        rw [transportNarrowing_room (P'.source.request q) (P'.source.tests q)] at hfr hgt
        have hstart : (B.narrowing q).geometry.commonStart < z.re := by
          have h : ((B.narrowing q).geometry.room sign p).start < z.re := hfr.1.1
          rwa [(B.narrowing q).geometry.common_start] at h
        obtain ⟨hanchor, hupg⟩ := hready z.re hstart hfar
        exact ⟨familyNarrowingFringe_mem_precedingTargets P' B q sign z hfr hgt,
          ((sub_le_self _ P'.request.backstep_nonnegative).trans
            (le_add_of_nonneg_right upgrade.anchorMargin_nonnegative)).trans hanchor,
          upgrade.far.packet_ready q z.re hupg⟩
      bound := fun sign z hfr hgt hfar => by
        rw [transportNarrowing_room (P'.source.request q) (P'.source.tests q)] at hfr hgt
        have hmem := familyNarrowingFringe_mem_precedingTargets P' B q sign z hfr hgt
        have hstart : (B.narrowing q).geometry.commonStart < z.re := by
          have h : ((B.narrowing q).geometry.room sign p).start < z.re := hfr.1.1
          rwa [(B.narrowing q).geometry.common_start] at h
        obtain ⟨hanchor, hupg⟩ := hready z.re hstart hfar
        have hb := upgrade.bound q sign (Nat.succ_pos p.val) z hmem hanchor hupg
        rw [ZeroTargets.previousLevel_succ_eq p hp (Nat.succ_pos p.val)] at hb
        rw [← ZeroTargets.samePacketPath_joinCost_eq (P.member q).test (P'.source.family.test q) hsame_fam p z.re] at hb
        exact hb }
  refine ⟨U, rfl, rfl, rfl, rfl,
    transportNarrowing_epsilon _ _,
    transportNarrowing_error _ _,
    transportNarrowing_constant _ _,
    transportNarrowing_sideWeight _ _,
    transportNarrowing_polylogPower _ _,
    transportNarrowing_bufferPower _ _, rfl⟩


theorem uniform_child_upgrade_of_members_on_far {D : PacketData C} {p : Fin m} {ell : Space m}
    (P : UniformPrefixFamily D p ell) {c : ℝ} (hp : p.val + 1 < m)
    (P' : UniformPrefixFamily D ⟨p.val + 1, hp⟩ (Function.update ell p c))
    (B : CoupledProxyFamily P'.coupling.coupled) (hB : ProxyNarrowingControls B)
    (U : ∀ q, EarlierChildUpgrade (P.member q) c) (K κ : ℝ) (hκ : 0 < κ)
    (hconstant : ∀ q, (U q).constant ≤ K) (hprecision : ∀ q, κ ≤ (U q).precision)
    (hcontour : ∀ q, (U q).contourHistory = P'.source.history q)
    (hepsilon : ∀ q, (U q).selected.geometry.epsilon = (B.narrowing q).geometry.epsilon)
    (herror : ∀ q, (U q).selected.geometry.error = (B.narrowing q).geometry.error)
    (hbound : ∀ q, (U q).selected.geometry.constant = (B.narrowing q).geometry.constant)
    (hweight : ∀ q, (U q).selected.geometry.sideWeight = (B.narrowing q).geometry.sideWeight)
    (hpolylog : ∀ q,
      (U q).selected.geometry.polylogPower = (B.narrowing q).geometry.polylogPower)
    (hbuffer : ∀ q, (U q).selected.geometry.bufferPower = (B.narrowing q).geometry.bufferPower)
    (far : RateThreshold m) (hgate : familyGate P.source.family far)
    (hready : ∀ q u, far.Ready (P.source.family.test q).path u →
      (U q).far.threshold.Ready (P.member q).test.path u) :
    ∃ Uc : UniformChildUpgrade P c, Uc.precision = κ ∧
      Uc.epsilon = Finset.univ.inf' ⟨p, Finset.mem_univ p⟩ P'.source.geometry.epsilon ∧ (∀ q, Uc.upgrade q = U q) ∧ Uc.far = far := by
  rcases hB with ⟨e, K', N, Nb, h⟩
  have hp_lt : p < ⟨p.val + 1, hp⟩ := Nat.lt_succ_self p.val
  have hmem : (p : Fin m) ∈ (Finset.univ : Finset (Fin m)) := Finset.mem_univ p
  have hpos : (0 : ℝ) < Finset.univ.inf' ⟨p, hmem⟩ P'.source.geometry.epsilon :=
    (Finset.lt_inf'_iff ⟨p, hmem⟩).2 fun j _ => P'.source.geometry.epsilon_positive j
  have hle_p (q : ℕ) :
      Finset.univ.inf' ⟨p, hmem⟩ P'.source.geometry.epsilon ≤ (U q).selected.geometry.epsilon p := by
    rw [congr_fun (hepsilon q) p]
    rw [(B.narrowing q).inner_epsilon p hp_lt]
    rw [P'.source.geometry.epsilon_fixed q p]
    exact Finset.inf'_le P'.source.geometry.epsilon (Finset.mem_univ p)
  have hle_inner (q : ℕ) (i : Fin m) (hi : i < p) :
      Finset.univ.inf' ⟨p, hmem⟩ P'.source.geometry.epsilon ≤ (U q).selected.geometry.epsilon i := by
    rw [congr_fun (hepsilon q) i]
    rw [(B.narrowing q).inner_epsilon i (hi.trans hp_lt)]
    rw [P'.source.geometry.epsilon_fixed q i]
    exact Finset.inf'_le P'.source.geometry.epsilon (Finset.mem_univ i)
  refine ⟨{
    upgrade := U
    constant := K
    constant_bound := hconstant
    precision := κ
    precision_positive := hκ
    precision_bound := hprecision
    epsilon := Finset.univ.inf' ⟨p, hmem⟩ P'.source.geometry.epsilon
    epsilon_positive := hpos
    epsilon_bound := hle_p
    epsilon_inner := hle_inner
    far := far
    far_gate := hgate
    far_ready := hready
    contourRequest := P'.request
    contour := P'.source.family
    contour_request := fun q => by
      rw [hcontour q, P'.source.request q]
    contour_test := fun q => by
      rw [hcontour q]
      exact P'.source.tests q
    selectedError := e
    selected_error := fun q u hu => by
      have hstart := (commonStart_le_narrowing _ _ (U q).selected).trans_lt hu
      rw [hcontour q, commonStart_of_contour (P'.source.request q) (P'.source.tests q)] at hstart
      rw [herror q]
      exact (h q).1 u ((P'.source.family.test q).cut_lt_of_commonStart_lt hstart).le
    selectedBound := max K' B.sideWeight
    selected_bound := fun q => by
      rw [hbound q]
      exact le_trans (h q).2.1 (le_max_left K' B.sideWeight)
    selected_weight := fun q => by
      rw [hweight q]
      exact le_trans (B.side_weight_bound q) (le_max_right K' B.sideWeight)
    selectedPolylog := N
    selected_polylog := fun q => by
      rw [hpolylog q]
      exact (h q).2.2.1
    selectedBuffer := Nb
    selected_buffer := fun q => by
      rw [hbuffer q]
      exact (h q).2.2.2
  }, rfl, rfl, fun _ => rfl, rfl⟩


theorem exists_uniform_upgrade_transport_on_paths {D : PacketData C} {p : Fin m} {ell : Space m}
    (P : UniformPrefixFamily D p ell) (c : ℝ) (hp : p.val + 1 < m)
    (P' : UniformPrefixFamily D ⟨p.val + 1, hp⟩ (Function.update ell p c))
    (same : ∀ q, SamePacketPath (P.source.family.test q) (P'.source.family.test q))
    (lifts : ∀ q, (P'.source.evaluation q).lift = (P.source.evaluation q).lift)
    (B : CoupledProxyFamily P'.coupling.coupled)
    (hB : ProxyNarrowingControls B)
    (upgrade : PrecedingTransitionUpgrade P'.coupling.coupled B)
    {offset vOld v : ℝ} (anchor : ∀ q, (P'.source.family.test q).workingAnchor ≤
      (P'.source.family.test q).path.anchor + offset)
    (parentClock : ClockValuesAtMost P.coupling.control.far.threshold vOld)
    (clocks : ClockValuesAtMost (⟨B.far.threshold.comparisons ++ upgrade.far.threshold.comparisons⟩ :
      RateThreshold m) v)
    (zero : ZeroSubtree C.tree (PacketLabel.child p (prefixCoefficients ell p) c)) :
    ∃ Uchild : UniformChildUpgrade P c, Uchild.precision = upgrade.precision ∧
      ClockValuesAtMost Uchild.far (max vOld (max (v + 4) (max 0 offset + upgrade.anchorMargin + 4))) ∧
      Uchild.epsilon = Finset.univ.inf' ⟨p, Finset.mem_univ p⟩ P'.source.geometry.epsilon ∧ ∀ q,
      (Uchild.upgrade q).contourHistory = P'.source.history q ∧
      (Uchild.upgrade q).contourLevel = ⟨p.val + 1, hp⟩ := by
  have memberPath (q : ℕ) : SamePacketPath (P.source.family.test q) (P.member q).test :=
    samePacketPath_of_heq_family ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      (P.coupling.selection.request q) (P.coupling.selection.tests q)
  have hmemberPath (q : ℕ) : SamePacketPath (P.member q).test (P'.source.family.test q) := by
    rcases memberPath q with ⟨a₁, a₂, a₃, a₄, a₅, a₆⟩
    rcases same q with ⟨b₁, b₂, b₃, b₄, b₅, b₆⟩
    exact ⟨a₁.symm.trans b₁, a₂.symm.trans b₂, a₃.symm.trans b₃, a₄.symm.trans b₄, a₅.symm.trans b₅, a₆.symm.trans b₆⟩
  have keptLift (q : ℕ) : (P'.source.evaluation q).lift = ((P.member q).evaluation ()).lift :=
    (lifts q).trans (P.coupling.selection.lifts q).symm
  obtain ⟨far, X, hgate, numeric, hXnarrow, hXanchor, hXready, hfarReady⟩ :=
    exists_uniform_upgrade_far_clockWithin P hp P' same memberPath B upgrade anchor clocks parentClock

  have hmemberTransport (q : ℕ) :=
    uniform_member_transport_far P hp P' B upgrade q (hmemberPath q) (X q)
      (hXnarrow q) (hXanchor q) (fun u hu => hXready q u hu)
  choose farQ hfarQ_to hfarQ_rooms hfarQ_upgrade using hmemberTransport

  have hmemberUpgrade (q : ℕ) :=
    uniform_member_upgrade_on_path P c hp P' hmemberPath keptLift B upgrade zero q (farQ q)
      (hfarQ_rooms q) (hfarQ_upgrade q)
  choose U hU using hmemberUpgrade

  have hUconstant (q : ℕ) := (hU q).1
  have hUprecision (q : ℕ) := (hU q).2.1
  have hUfar (q : ℕ) := (hU q).2.2.1
  have hUcontour (q : ℕ) := (hU q).2.2.2.1
  have hUepsilon (q : ℕ) := (hU q).2.2.2.2.1
  have hUerror (q : ℕ) := (hU q).2.2.2.2.2.1
  have hUbound (q : ℕ) := (hU q).2.2.2.2.2.2.1
  have hUweight (q : ℕ) := (hU q).2.2.2.2.2.2.2.1
  have hUpolylog (q : ℕ) := (hU q).2.2.2.2.2.2.2.2.1
  have hUbuffer (q : ℕ) := (hU q).2.2.2.2.2.2.2.2.2.1
  have hUlevel (q : ℕ) := (hU q).2.2.2.2.2.2.2.2.2.2

  have hconstant (q : ℕ) : (U q).constant ≤ upgrade.constant := by
    rw [hUconstant q]
  have hprecision (q : ℕ) : upgrade.precision ≤ (U q).precision := by
    rw [hUprecision q]
  have hcontour (q : ℕ) : (U q).contourHistory = P'.source.history q := by
    exact hUcontour q
  have hepsilon (q : ℕ) :
      (U q).selected.geometry.epsilon = (B.narrowing q).geometry.epsilon := by
    exact hUepsilon q
  have herror (q : ℕ) :
      (U q).selected.geometry.error = (B.narrowing q).geometry.error := by
    exact hUerror q
  have hbound (q : ℕ) :
      (U q).selected.geometry.constant = (B.narrowing q).geometry.constant := by
    exact hUbound q
  have hweight (q : ℕ) :
      (U q).selected.geometry.sideWeight = (B.narrowing q).geometry.sideWeight := by
    exact hUweight q
  have hpolylog (q : ℕ) :
      (U q).selected.geometry.polylogPower = (B.narrowing q).geometry.polylogPower := by
    exact hUpolylog q
  have hbuffer (q : ℕ) :
      (U q).selected.geometry.bufferPower = (B.narrowing q).geometry.bufferPower := by
    exact hUbuffer q
  have hready (q : ℕ) (u : ℝ)
      (hu : far.Ready (P.source.family.test q).path u) :
      (U q).far.threshold.Ready (P.member q).test.path u := by
    obtain ⟨hstart, hX, hcontrol⟩ := hfarReady q u hu
    have hmember := hfarQ_to q u hstart hX hcontrol
    rw [hUfar q]
    exact hmember

  obtain ⟨Uchild, hprecU, hepsU, hUchild, hfarU⟩ :=
    uniform_child_upgrade_of_members_on_far P hp P' B hB U upgrade.constant upgrade.precision
      upgrade.precision_positive hconstant hprecision hcontour hepsilon herror hbound hweight
      hpolylog hbuffer far hgate hready
  refine ⟨Uchild, hprecU, hfarU.symm ▸ numeric, hepsU, fun q => ?_⟩
  rw [hUchild q]
  exact ⟨hcontour q, hUlevel q⟩

#print axioms exists_uniform_upgrade_transport_on_paths

end Hilbert16.CleanRoom
