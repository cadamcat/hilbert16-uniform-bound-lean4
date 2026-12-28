import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.ZeroTrees
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.SingleScaleForwardThresholds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.CertifiedValueAt
import Hilbert16.CleanRoom.Calculus.InnerPowerPlacement
import Hilbert16.CleanRoom.Calculus.TerminalUpgradeAtWorkingCut
import Hilbert16.CleanRoom.Calculus.TerminalWorkingPrefix
import Hilbert16.CleanRoom.Calculus.ZeroLeafCofinalDonor
import Hilbert16.CleanRoom.Calculus.ZeroLeafWorkingValue
import Hilbert16.Separation.ClockValue
import Hilbert16.Separation.Pending.UniformMemberUpgrade
import Hilbert16.Separation.Pending.UniformTerminalSource
import Hilbert16.Separation.SuccessorFamilies
import Hilbert16.Separation.UniformFamilies
/-! # The value of a selected earlier child past its working cut

Source: `03-separation.tex:91–112,1065–1116,1211–1287,1336–1427`;
`04-calculus.tex:46–77,494–532`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Cleanup

open Set Filter Hilbert16.Blueprint Hilbert16.Separation
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C}
  {p : Fin m} {ell : Space m} {R₀ R₁ W : PacketRequest m n k b}
  {S : ControlledHistoryFamily D R₀} {T : ControlledHistoryFamily D R₁} {ι : Type}

open private packetTest_geometry_commonStart_eq_of_heq from Hilbert16.Separation.Pending.UniformTerminalSource
open private samePacketPath_of_heq_family from Hilbert16.Separation.Pending.UniformMemberUpgrade

/-- Beyond the working anchors, all clock-free comparisons of a gated
threshold hold on a common tail. The clock comparisons are read at their
own positions. -/
theorem eventually_ready_of_working_and_clock (S : ControlledHistoryFamily D R₀)
    (H : RateThreshold m) (gate : familyGate S.family H) :
    ∀ᶠ q in atTop, ∀ u, (S.family.test q).workingAnchor ≤ u →
      (S.family.test q).path.anchor + clockValue H ≤ u →
      H.Ready (S.family.test q).path u := by
  let rates : RateThreshold m := ⟨H.comparisons.filter fun e => !isClock e.1⟩
  have split e (he : e ∈ H.comparisons) : e.1.ClockFree ∨ e.1 = .sinceAnchor := by
    obtain ⟨t, ht, eq⟩ := gate e he
    rw [eq]
    exact S.clock_split t ht
  have ratesFree : rates.ClockFree := by
    intro e he
    obtain ⟨member, filtered⟩ := List.mem_filter.mp he
    rcases split e member with rate | clock
    · exact rate
    · simp [isClock_of_eq clock] at filtered
  obtain ⟨N, readyRates⟩ := S.forward rates ratesFree
    (fun e he => gate e (List.mem_filter.mp he).1) 0 (by linarith [R₀.backstep_positive])
  filter_upwards [eventually_ge_atTop N] with q hN
  intro u past clockPast e he
  rcases split e he with rate | clock
  · have hnot : (!isClock e.1) = true := by
      cases h : e.1 <;> simp_all [isClock, RateExpression.ClockFree]
    exact readyRates q hN u (by simpa only [sub_zero] using past) e
      (List.mem_filter.mpr ⟨he, hnot⟩)
  · have value := le_clockValue he clock
    rw [clock]
    change e.2 ≤ u - (S.family.test q).path.anchor
    linarith

/-- Beyond the common advance of an earlier child, its selected contour
estimates apply at the matched original points. -/
theorem WorkingChildUpgrade.value_decay_at_certified_points_of_eventually_inner
    (P : TerminalWorkingPrefix D p ell) {c : ℝ} (U : WorkingChildUpgrade P c) (hp : p.val + 1 < m)
    (same : ∀ q, SamePacketPath (S.family.test q) (P.source.family.test q))
    (lifts : ∀ q, (P.source.evaluation q).lift = (S.evaluation q).lift)
    (paths : ∀ q, SamePacketPath (S.family.test q) (T.family.test q) ∧
      (T.evaluation q).lift = (S.evaluation q).lift)
    (rooms : ∀ q sign j, ((T.family.test q).geometry.room sign j).domain ⊆
      ((S.family.test q).geometry.room sign j).domain)
    (donor : ∀ q, (U.upgrade q).contourHistory = T.history q)
    (level : ∀ q, p < (U.upgrade q).contourLevel)
    (A : ControlledPacketTests F b W ι) (E : ∀ i, PacketEvaluation C (A.test i))
    (i : ℕ → ι) (z : ℕ → ℂ) (sign : Bool) {θ weight power decay : ℝ}
    (room : ∀ q, z q ∈ ((A.test (i q)).geometry.room sign p).domain)
    (height : ∀ q, 0 ≤ signedHeight sign (z q))
    (inner : ∀ᶠ q in atTop, InnerVerticalAt (A.test (i q)) θ weight power sign p (z q))
    (levels : ∀ L : ℝ, ∀ᶠ q in atTop,
      (∀ l, L ≤ (A.test (i q)).path.rate l (z q).re) ∧
      (∀ l, L ≤ (A.test (i q)).path.referenceLog l (z q).re) ∧
      ∀ l l' : Fin m, l < l' → L ≤ (A.test (i q)).path.referenceLog l (z q).re -
        (A.test (i q)).path.referenceLog l' (z q).re)
    (far : Tendsto (fun q => (z q).re) atTop atTop)
    (cert : ∀ q, CertifiedValuePointClauses (A.test (i q)) (E (i q)).lift (S.family.test q) (S.evaluation q)
      sign p (z q))
    (bufferUpper : ∃ B : ℕ, ∀ q, (S.family.test q).geometry.bufferPower ≤ B)
    (past : ∀ᶠ q in atTop,
      (P.source.family.test q).workingAnchor + max U.lead (clockValue U.far) ≤ (z q).re)
    (angle : θ ≤ U.epsilon / 2)
    (side : ∀ q, (U.upgrade q).selected.geometry.sideWeight + 3 ≤ weight)
    (powerLower : 2 ≤ power) (powerUpper : ∀ q, power ≤ (U.upgrade q).selected.geometry.sidePower)
    (precision : decay ≤ U.precision)
    (covers : ∀ q, z q ∈ (E (i q)).domain sign (PacketLabel.child p (prefixCoefficients ell p) c)) :
    ∀ᶠ q in atTop, ‖((E (i q)).raw sign (PacketLabel.child p (prefixCoefficients ell p) c)).jet [] (z q)‖ ≤
      U.constant * Real.exp (-decay * (A.test (i q)).path.joinCost p (z q).re) := by
  obtain ⟨keeps, upper⟩ := EarlierChildUpgrade.reads_of_donor U.upgrade paths rooms sign donor level
  have matched q : SamePacketPath (S.family.test q) (P.member q).test :=
    samePacketPath_of_heq_family (same q) (P.coupling.selection.request q) (P.coupling.selection.tests q)
  have marks q : ((P.member q).evaluation ()).lift = (S.evaluation q).lift :=
    (P.coupling.selection.lifts q).trans (lifts q)
  have ready : ∀ᶠ q in atTop, (P.member q).test.geometry.commonStart < (z q).re ∧
      (U.upgrade q).far.threshold.Ready (P.member q).test.path (z q).re := by
    filter_upwards [eventually_ready_of_working_and_clock P.source U.far U.far_gate, past] with q all h
    have working := (P.source.family.test q).working_anchor_after_tuning
    have lead := U.lead_nonneg
    have hlead : (P.source.family.test q).workingAnchor + U.lead ≤ (z q).re :=
      by linarith [le_max_left U.lead (clockValue U.far)]
    have workingPast : (P.source.family.test q).workingAnchor ≤ (z q).re := by linarith
    have clockPast : (P.source.family.test q).path.anchor + clockValue U.far ≤ (z q).re := by
      linarith [le_max_right U.lead (clockValue U.far)]
    have start := packetTest_geometry_commonStart_eq_of_heq
      (P.coupling.selection.request q) (P.coupling.selection.tests q)
    exact ⟨start.trans_lt ((P.source.family.test q).commonStart_lt_workingAnchor.trans_le workingPast),
      U.far_ready q (z q).re hlead (all _ workingPast clockPast)⟩
  exact EarlierChildUpgrade.value_decay_at_points_of_eventually_inner P.member hp U.upgrade matched marks A E i z sign
    room height inner levels far cert keeps ⟨R₁.maximumJoinEpsilon p, upper⟩ bufferUpper ready
    U.selectedError U.selected_error
    (fun q => angle.trans (div_le_div_of_nonneg_right (U.epsilon_bound q) two_pos.le))
    side powerLower powerUpper U.constant_bound (fun q => precision.trans (U.precision_bound q)) covers

#print axioms WorkingChildUpgrade.value_decay_at_certified_points_of_eventually_inner

/-- Beyond the common advance of an earlier child, its selected contour
estimates apply at the matched original points. -/
theorem WorkingChildUpgrade.value_decay_at_certified_points
    (P : TerminalWorkingPrefix D p ell) {c : ℝ} (U : WorkingChildUpgrade P c) (hp : p.val + 1 < m)
    (same : ∀ q, SamePacketPath (S.family.test q) (P.source.family.test q))
    (lifts : ∀ q, (P.source.evaluation q).lift = (S.evaluation q).lift)
    (paths : ∀ q, SamePacketPath (S.family.test q) (T.family.test q) ∧
      (T.evaluation q).lift = (S.evaluation q).lift)
    (rooms : ∀ q sign j, ((T.family.test q).geometry.room sign j).domain ⊆
      ((S.family.test q).geometry.room sign j).domain)
    (donor : ∀ q, (U.upgrade q).contourHistory = T.history q)
    (level : ∀ q, p < (U.upgrade q).contourLevel)
    (A : ControlledPacketTests F b W ι) (E : ∀ i, PacketEvaluation C (A.test i))
    (i : ℕ → ι) (z : ℕ → ℂ) (sign : Bool) {θ weight power decay : ℝ}
    (room : ∀ q, z q ∈ ((A.test (i q)).geometry.room sign p).domain)
    (height : ∀ q, 0 ≤ signedHeight sign (z q))
    (inner : ∀ q, InnerVerticalAt (A.test (i q)) θ weight power sign p (z q))
    (levels : ∀ L : ℝ, ∀ᶠ q in atTop,
      (∀ l, L ≤ (A.test (i q)).path.rate l (z q).re) ∧
      (∀ l, L ≤ (A.test (i q)).path.referenceLog l (z q).re) ∧
      ∀ l l' : Fin m, l < l' → L ≤ (A.test (i q)).path.referenceLog l (z q).re -
        (A.test (i q)).path.referenceLog l' (z q).re)
    (far : Tendsto (fun q => (z q).re) atTop atTop)
    (cert : ∀ q, CertifiedValuePointClauses (A.test (i q)) (E (i q)).lift (S.family.test q) (S.evaluation q)
      sign p (z q))
    (bufferUpper : ∃ B : ℕ, ∀ q, (S.family.test q).geometry.bufferPower ≤ B)
    (past : ∀ᶠ q in atTop,
      (P.source.family.test q).workingAnchor + max U.lead (clockValue U.far) ≤ (z q).re)
    (angle : θ ≤ U.epsilon / 2)
    (side : ∀ q, (U.upgrade q).selected.geometry.sideWeight + 3 ≤ weight)
    (powerLower : 2 ≤ power) (powerUpper : ∀ q, power ≤ (U.upgrade q).selected.geometry.sidePower)
    (precision : decay ≤ U.precision)
    (covers : ∀ q, z q ∈ (E (i q)).domain sign (PacketLabel.child p (prefixCoefficients ell p) c)) :
    ∀ᶠ q in atTop, ‖((E (i q)).raw sign (PacketLabel.child p (prefixCoefficients ell p) c)).jet [] (z q)‖ ≤
      U.constant * Real.exp (-decay * (A.test (i q)).path.joinCost p (z q).re) := by
  exact WorkingChildUpgrade.value_decay_at_certified_points_of_eventually_inner
    (S := S) (T := T) P U hp same lifts paths rooms donor level A E i z sign room height
    (Filter.Eventually.of_forall inner) levels far cert bufferUpper past angle side
    powerLower powerUpper precision covers

#print axioms WorkingChildUpgrade.value_decay_at_certified_points

end Hilbert16.CleanRoom.Cleanup
