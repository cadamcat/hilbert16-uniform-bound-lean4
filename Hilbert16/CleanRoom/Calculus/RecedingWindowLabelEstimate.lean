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
import Hilbert16.CleanRoom.Calculus.RecedingInnerLabel
import Hilbert16.CleanRoom.Calculus.RecedingWindowLabelValue
import Hilbert16.CleanRoom.Calculus.ReservedLabelEstimate
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TerminalUpgradeAtWorkingCut
import Hilbert16.CleanRoom.Calculus.ZeroLeafWorkingLabelData
import Hilbert16.Separation.SuccessorFamilies
/-! # The common value estimate from selected working families -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Cleanup

open Filter Set Hilbert16.Blueprint Hilbert16.Separation
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C}
  {R₀ W : PacketRequest m n k b} {ι : Type}

/-- The chosen donor may be measured after the working family. A sequence
of test points receding from its cuts eventually pays that lead and lies
in the inner part for the measured angle and weight. Diagonal testing
gives a single value estimate for the original evaluated family.
Source: `03-separation.tex:91–112,1236–1287,1335–1427`; `04-calculus.tex:504–532`. -/
theorem labelValueDecayInnerPastPowerFrom_of_receding_workingCut
    (Seed : ControlledHistoryFamily D R₀ → Prop)
    (A : ControlledPacketTests F b W ι) (E : ∀ i, PacketEvaluation C (A.test i))
    (H₀ : RateThreshold m) (sign : Bool) (p : Fin m) (ell : Space m) (c : ℝ)
    (hp : p.val + 1 < m) (cut : ι → ℝ) (power : ℝ) (powerLower : 2 ≤ power)
    (through : ∀ (i : ℕ → ι) (z : ℕ → ℂ),
      (∀ q, z q ∈ ((A.test (i q)).geometry.room sign p).domain) →
      (∀ q, 0 ≤ signedHeight sign (z q)) →
      (∀ q, signedHeight sign (z q) ≤ ((A.test (i q)).geometry.room sign p).side (z q).re) →
      Tendsto (fun q => (z q).re - cut (i q)) atTop atTop →
      (∀ H' : RateThreshold m, (∀ e ∈ H'.comparisons, RateGapExpression e.1) →
        ∀ᶠ q in atTop, H'.Ready (A.test (i q)).path (z q).re) →
      ∃ (ψ : ℕ → ℕ) (S : ControlledHistoryFamily D R₀), StrictMono ψ ∧ Seed S ∧
        (∃ buffer : ℕ, ∀ q, (S.family.test q).geometry.bufferPower ≤ buffer) ∧
        Tendsto (fun q => (z (ψ q)).re - (S.family.test q).workingAnchor) atTop atTop ∧
        ∀ q, CertifiedValuePointClauses (A.test (i (ψ q))) (E (i (ψ q))).lift (S.family.test q) (S.evaluation q)
          sign p (z (ψ q)))
    (selected : ∀ S : ControlledHistoryFamily D R₀, Seed S →
      ∃ lead angle weight decay : ℝ, 0 < angle ∧ 0 < decay ∧
        Nonempty (WorkingLabelRead S p ell c hp lead angle weight power decay))
    (covers : ∀ i, (A.test i).admittedRegion H₀ sign p .fringe ⊆
      (E i).domain sign (PacketLabel.child p (prefixCoefficients ell p) c)) :
    ∃ q : ℕ, LabelValueDecayInnerPastPowerFrom A E sign p
      (PacketLabel.child p (prefixCoefficients ell p) c)
      (1 / ((q : ℝ) + 1)) ((q : ℝ) + 1) power (1 / ((q : ℝ) + 1)) ((q : ℝ) + 1)
      (leafThreshold H₀ q) cut (q : ℝ) := by
  apply labelValueDecayInnerPastPowerFrom_of_receding_sequences
  intro i z tested
  have room (q : ℕ) : z q ∈ ((A.test (i q)).geometry.room sign p).domain := (tested q).1.1.1
  have height (q : ℕ) : 0 ≤ signedHeight sign (z q) := by
    have small := ((A.test (i q)).geometry.room sign p).collar_small _ (room q).1
    have entering := (tested q).1.1.2.1
    linarith
  have below (q : ℕ) : signedHeight sign (z q) ≤ ((A.test (i q)).geometry.room sign p).side (z q).re :=
    (tested q).1.1.2.2
  have recedes : Tendsto (fun q => (z q).re - cut (i q)) atTop atTop :=
    tendsto_atTop_mono (fun q : ℕ => by linarith [(tested q).2.1]) tendsto_natCast_atTop_atTop
  have levels (q : ℕ) : (rateGapLevelThreshold m (q : ℝ)).Ready (A.test (i q)).path (z q).re :=
    fun e he => (tested q).1.2.2 e (List.mem_append_right _ he)
  have thresholds (H' : RateThreshold m) (shape : ∀ e ∈ H'.comparisons, RateGapExpression e.1) :
      ∀ᶠ q in atTop, H'.Ready (A.test (i q)).path (z q).re :=
    eventually_ready_of_levels levels H' shape
  obtain ⟨ψ, S, mono, seed, buffer, behind, read⟩ := through i z room height below recedes thresholds
  obtain ⟨lead, angle, weight, decay, angle0, decay0, ⟨U⟩⟩ := selected S seed
  have inner := eventually_innerVerticalAt_of_levels A i z sign p (weight := weight) angle0 room
    (Eventually.of_forall fun q l _ => (Nat.cast_nonneg q).trans (rateGapLevelThreshold_log_ge (levels q) l))
    (fun q => (tested q).2.2)
  have points (L : ℝ) : ∀ᶠ q in atTop,
      (∀ l, L ≤ (A.test (i (ψ q))).path.rate l (z (ψ q)).re) ∧
      (∀ l, L ≤ (A.test (i (ψ q))).path.referenceLog l (z (ψ q)).re) ∧
      ∀ l l' : Fin m, l < l' →
        L ≤ (A.test (i (ψ q))).path.referenceLog l (z (ψ q)).re -
          (A.test (i (ψ q))).path.referenceLog l' (z (ψ q)).re := by
    filter_upwards [(tendsto_natCast_atTop_atTop.comp mono.tendsto_atTop).eventually_ge_atTop L] with q late
    have ready := levels (ψ q)
    exact ⟨fun j => late.trans (rateGapLevelThreshold_speed_ge ready j),
      fun j => late.trans (rateGapLevelThreshold_log_ge ready j),
      fun _ _ hj => late.trans (rateGapLevelThreshold_gap_ge ready hj)⟩
  have covered (q : ℕ) : z q ∈ (E (i q)).domain sign (PacketLabel.child p (prefixCoefficients ell p) c) := by
    have adm := (tested q).1
    exact covers (i q) ⟨adm.1, adm.2.1, fun e he => adm.2.2 e (List.mem_append_left _ he)⟩
  exact ⟨ψ, U.upgrade.constant, decay, mono, decay0,
    U.value_decay_along A E (i ∘ ψ) (z ∘ ψ) sign (fun q => room (ψ q)) (fun q => height (ψ q))
      (mono.tendsto_atTop.eventually inner) points read buffer behind powerLower (fun q => covered (ψ q))⟩

#print axioms labelValueDecayInnerPastPowerFrom_of_receding_workingCut

end Hilbert16.CleanRoom.Cleanup
