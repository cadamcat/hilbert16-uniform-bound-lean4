import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.CertifiedValueAt
import Hilbert16.CleanRoom.Calculus.InnerPowerPlacement
import Hilbert16.CleanRoom.Calculus.PositiveCertifiedInputs
import Hilbert16.CleanRoom.Calculus.PositiveInsideFree
import Hilbert16.CleanRoom.Calculus.PositiveSequential
import Hilbert16.CleanRoom.Calculus.PositiveTwoPoint
import Hilbert16.CleanRoom.Calculus.RecedingWindowLabelEstimate
import Hilbert16.CleanRoom.Calculus.ReservedLabelEstimate
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TerminalUpgradeAtWorkingCut
import Hilbert16.CleanRoom.Calculus.TerminalWorkingPrefix
import Hilbert16.CleanRoom.Calculus.ZeroLeafCofinalReach
import Hilbert16.CleanRoom.Calculus.ZeroLeafWorkingDonorValues
import Hilbert16.CleanRoom.Calculus.ZeroLeafWorkingLabelData
import Hilbert16.CleanRoom.Tools.JointLawSelectedCofinalFamily
import Hilbert16.Separation.ClockValue
import Hilbert16.Separation.SuccessorFamilies
/-! # A prescribed negative-label read past a fixed lead -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Cleanup

open Filter Set Hilbert16.Blueprint Hilbert16.Separation
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C}
  {R₀ W : PacketRequest m n k b} {ι : Type}

/-- Beyond the chosen lead from the working anchor, the matched donor
estimates the label at its fixed angle, side and precision.
Source: `03-separation.tex:91–112,1236–1287,1335–1427`; `04-calculus.tex:504–532`. -/
theorem WorkingLabelRead.value_decay_past_lead
    {S : ControlledHistoryFamily D R₀} {p : Fin m} {ell : Space m} {c : ℝ} {hp : p.val + 1 < m}
    {lead angle weight power decay : ℝ} (U : WorkingLabelRead S p ell c hp lead angle weight power decay)
    (A : ControlledPacketTests F b W ι) (E : ∀ i, PacketEvaluation C (A.test i))
    (i : ℕ → ι) (z : ℕ → ℂ) (sign : Bool)
    (room : ∀ q, z q ∈ ((A.test (i q)).geometry.room sign p).domain)
    (height : ∀ q, 0 ≤ signedHeight sign (z q))
    (inner : ∀ᶠ q in atTop, InnerVerticalAt (A.test (i q)) angle weight power sign p (z q))
    (levels : ∀ L : ℝ, ∀ᶠ q in atTop,
      (∀ l, L ≤ (A.test (i q)).path.rate l (z q).re) ∧
      (∀ l, L ≤ (A.test (i q)).path.referenceLog l (z q).re) ∧
      ∀ l l' : Fin m, l < l' →
        L ≤ (A.test (i q)).path.referenceLog l (z q).re - (A.test (i q)).path.referenceLog l' (z q).re)
    (cert : ∀ q, CertifiedValuePointClauses (A.test (i q)) (E (i q)).lift (S.family.test q) (S.evaluation q)
      sign p (z q))
    (bufferUpper : ∃ B : ℕ, ∀ q, (S.family.test q).geometry.bufferPower ≤ B)
    (late : ∀ᶠ q : ℕ in atTop, (S.family.test q).workingAnchor + lead ≤ (z q).re)
    (powerLower : 2 ≤ power)
    (covers : ∀ q, z q ∈ (E (i q)).domain sign (PacketLabel.child p (prefixCoefficients ell p) c)) :
    ∀ᶠ q in atTop, ‖((E (i q)).raw sign (PacketLabel.child p (prefixCoefficients ell p) c)).jet [] (z q)‖ ≤
      U.upgrade.constant * Real.exp (-decay * (A.test (i q)).path.joinCost p (z q).re) := by
  let tail (q : ℕ) := q + U.head
  have cofinal : Tendsto tail atTop atTop := tendsto_add_atTop_nat U.head
  let T := S.reindexCofinal tail cofinal
  have far : Tendsto (fun q => (z q).re) atTop atTop :=
    tendsto_atTop_mono' atTop late (tendsto_atTop_add_const_right _ lead S.anchors_far)
  have past : ∀ᶠ q : ℕ in atTop,
      (U.parent.source.family.test q).workingAnchor + max U.upgrade.lead (clockValue U.upgrade.far) ≤
        (z (tail q)).re := by
    filter_upwards [cofinal.eventually late] with q enough
    rw [U.parentPath.anchor q]
    change (S.family.test (tail q)).workingAnchor + _ + _ ≤ (z (tail q)).re
    linarith [U.past]
  obtain ⟨buffer, bound⟩ := bufferUpper
  have values := WorkingChildUpgrade.value_decay_at_certified_points_of_eventually_inner (S := T)
    U.parent U.upgrade hp U.parentPath.path U.parentPath.lift
    (fun q => ⟨U.donorPath.path q, U.donorPath.lift q⟩) U.donorPath.room U.contour U.band A E
    (i ∘ tail) (z ∘ tail) sign (fun q => room (tail q)) (fun q => height (tail q))
    (cofinal.eventually inner) (fun L => cofinal.eventually (levels L)) (far.comp cofinal)
    (fun q => cert (tail q)) ⟨buffer, fun q => bound (tail q)⟩ past U.angle U.side powerLower
    U.sidePower U.precision (fun q => covers (tail q))
  obtain ⟨N, all⟩ := eventually_atTop.mp values
  refine eventually_atTop.mpr ⟨N + U.head, fun q after => ?_⟩
  have bound := all (q - U.head) (by omega)
  have index : tail (q - U.head) = q := Nat.sub_add_cancel (by omega)
  exact index ▸ bound

/-- A common physical cut distance admits the selected lead along any
test sequence. The proof chooses only the comparison level and bound
after the response. Source: `04-calculus.tex:46–77,417–429,504–532`. -/
theorem labelValueDecayInnerPastPowerFrom_of_fixed_workingCut
    (Seed : ControlledHistoryFamily D R₀ → Prop)
    (A : ControlledPacketTests F b W ι) (E : ∀ i, PacketEvaluation C (A.test i))
    (H₀ : RateThreshold m) (sign : Bool) (p : Fin m) (ell : Space m) (c : ℝ)
    (hp : p.val + 1 < m) (cut : ι → ℝ) (D₀ lead angle weight power rate : ℝ) (powerLower : 2 ≤ power)
    (through : ∀ (i : ℕ → ι) (z : ℕ → ℂ),
      (∀ q, z q ∈ ((A.test (i q)).geometry.room sign p).domain) →
      (∀ q, 0 ≤ signedHeight sign (z q)) →
      (∀ q, signedHeight sign (z q) ≤ ((A.test (i q)).geometry.room sign p).side (z q).re) →
      (∀ q, cut (i q) + D₀ ≤ (z q).re) →
      (∀ H' : RateThreshold m, (∀ e ∈ H'.comparisons, RateGapExpression e.1) →
        ∀ᶠ q in atTop, H'.Ready (A.test (i q)).path (z q).re) →
      ∃ (ψ : ℕ → ℕ) (S : ControlledHistoryFamily D R₀), StrictMono ψ ∧ Seed S ∧
        (∃ buffer : ℕ, ∀ q, (S.family.test q).geometry.bufferPower ≤ buffer) ∧
        (∀ q, (S.family.test q).workingAnchor + lead ≤ (z (ψ q)).re) ∧
        ∀ q, CertifiedValuePointClauses (A.test (i (ψ q))) (E (i (ψ q))).lift (S.family.test q) (S.evaluation q)
          sign p (z (ψ q)))
    (selected : ∀ S : ControlledHistoryFamily D R₀, Seed S →
      Nonempty (WorkingLabelRead S p ell c hp lead angle weight power rate))
    (covers : ∀ i, (A.test i).admittedRegion H₀ sign p .fringe ⊆
      (E i).domain sign (PacketLabel.child p (prefixCoefficients ell p) c)) :
    ∃ q : ℕ, LabelValueDecayInnerPastPowerFrom A E sign p
      (PacketLabel.child p (prefixCoefficients ell p) c) angle weight power rate ((q : ℝ) + 1)
      (leafThreshold H₀ q) cut D₀ := by
  let label := PacketLabel.child p (prefixCoefficients ell p) c
  by_contra no
  push Not at no
  have bad (q : ℕ) : ∃ (i : ι) (z : ℂ),
      (z ∈ (A.test i).admittedRegion (leafThreshold H₀ q) sign p .fringe ∧ cut i + D₀ ≤ z.re ∧
        InnerVerticalAt (A.test i) angle weight power sign p z) ∧
      ((q : ℝ) + 1) * Real.exp (-rate * (A.test i).path.joinCost p z.re) <
        ‖((E i).raw sign label).jet [] z‖ := by
    have failure := no q
    unfold LabelValueDecayInnerPastPowerFrom at failure
    push Not at failure
    obtain ⟨i, z, adm, depth, inner, breach⟩ := failure
    exact ⟨i, z, ⟨adm, depth, inner⟩, breach⟩
  choose i z tested breach using bad
  have room (q : ℕ) : z q ∈ ((A.test (i q)).geometry.room sign p).domain := (tested q).1.1.1
  have height (q : ℕ) : 0 ≤ signedHeight sign (z q) := by
    have small := ((A.test (i q)).geometry.room sign p).collar_small _ (room q).1
    have entering := (tested q).1.1.2.1
    linarith
  have below (q : ℕ) : signedHeight sign (z q) ≤ ((A.test (i q)).geometry.room sign p).side (z q).re :=
    (tested q).1.1.2.2
  have levels (q : ℕ) : (rateGapLevelThreshold m (q : ℝ)).Ready (A.test (i q)).path (z q).re :=
    fun e he => (tested q).1.2.2 e (List.mem_append_right _ he)
  obtain ⟨ψ, S, mono, seed, buffer, behind, read⟩ :=
    through i z room height below (fun q => (tested q).2.1) (eventually_ready_of_levels levels)
  obtain ⟨U⟩ := selected S seed
  have points (L : ℝ) : ∀ᶠ q in atTop,
      (∀ l, L ≤ (A.test (i (ψ q))).path.rate l (z (ψ q)).re) ∧
      (∀ l, L ≤ (A.test (i (ψ q))).path.referenceLog l (z (ψ q)).re) ∧
      ∀ l l' : Fin m, l < l' →
        L ≤ (A.test (i (ψ q))).path.referenceLog l (z (ψ q)).re -
          (A.test (i (ψ q))).path.referenceLog l' (z (ψ q)).re := by
    filter_upwards [(tendsto_natCast_atTop_atTop.comp mono.tendsto_atTop).eventually_ge_atTop L] with q late
    have ready := levels (ψ q)
    exact ⟨fun l => late.trans (rateGapLevelThreshold_speed_ge ready l),
      fun l => late.trans (rateGapLevelThreshold_log_ge ready l),
      fun _ _ h => late.trans (rateGapLevelThreshold_gap_ge ready h)⟩
  have covered (q : ℕ) : z q ∈ (E (i q)).domain sign label := by
    have adm := (tested q).1
    exact covers (i q) ⟨adm.1, adm.2.1, fun e he => adm.2.2 e (List.mem_append_left _ he)⟩
  have value := U.value_decay_past_lead A E (i ∘ ψ) (z ∘ ψ) sign (fun q => room (ψ q))
    (fun q => height (ψ q)) (Eventually.of_forall fun q => (tested (ψ q)).2.2) points read buffer
    (Eventually.of_forall behind) powerLower (fun q => covered (ψ q))
  have large := (tendsto_natCast_atTop_atTop.comp mono.tendsto_atTop).eventually_ge_atTop U.upgrade.constant
  obtain ⟨q, bound, late⟩ := (value.and large).exists
  change U.upgrade.constant ≤ (ψ q : ℝ) at late
  have enough : U.upgrade.constant ≤ (ψ q : ℝ) + 1 := by linarith only [late]
  exact (not_lt_of_ge (bound.trans (mul_le_mul_of_nonneg_right enough (Real.exp_pos _).le))) (breach (ψ q))

#print axioms WorkingLabelRead.value_decay_past_lead
#print axioms labelValueDecayInnerPastPowerFrom_of_fixed_workingCut

end Hilbert16.CleanRoom.Cleanup
