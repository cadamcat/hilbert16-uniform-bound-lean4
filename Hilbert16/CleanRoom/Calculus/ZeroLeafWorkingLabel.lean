import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.CertifiedThrough
import Hilbert16.CleanRoom.Calculus.CertifiedValueAt
import Hilbert16.CleanRoom.Calculus.InnerPowerPlacement
import Hilbert16.CleanRoom.Calculus.PositiveSequential
import Hilbert16.CleanRoom.Calculus.ReservedLabelEstimate
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TerminalUpgradeAtWorkingCut
import Hilbert16.CleanRoom.Calculus.TerminalWorkingPrefix
import Hilbert16.CleanRoom.Calculus.ZeroLeafCofinalReach
import Hilbert16.CleanRoom.Calculus.ZeroLeafFamily
import Hilbert16.CleanRoom.Calculus.ZeroLeafLabel
import Hilbert16.CleanRoom.Calculus.ZeroLeafWorkingDonorValues
import Hilbert16.CleanRoom.Calculus.ZeroLeafWorkingLabelData
import Hilbert16.CleanRoom.Tools.JointLawSelectedCofinalFamily
import Hilbert16.Separation.ClockValue
import Hilbert16.Separation.SuccessorFamilies
/-! # A selected earlier label past the certified working cut

At cofinal certified points, the bounded initial sample and the selected
child use the same physical column, path and marked input. Once the
finite sequence of advances is past its working leads, one comparison
threshold serves all members of the original family.
Source: `03-separation.tex:91–112,1065–1116,1211–1287,1336–1427`;
`04-calculus.tex:46–77,494–532`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Cleanup

open Set Filter Hilbert16.Blueprint Hilbert16.Separation
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C}
  {p : Fin m} {ell : Space m} {R₀ W : PacketRequest m n k b}
  {ι : Type}

/-- The selected chain at each certified sequence gives one value
estimate for the original family. -/
theorem labelValueDecayInnerPastPowerFrom_of_workingCut
    (Seed : ControlledHistoryFamily D R₀ → Prop)
    (A : ControlledPacketTests F b W ι) (E : ∀ i, PacketEvaluation C (A.test i))
    (H₀ : RateThreshold m) (sign : Bool) (p : Fin m) (ell : Space m) (c : ℝ)
    (hp : p.val + 1 < m) (cut : ι → ℝ) (D₀ lead θ weight power decay : ℝ) (powerLower : 2 ≤ power)
    (through : ∀ (i : ℕ → ι) (z : ℕ → ℂ),
      (∀ q, z q ∈ ((A.test (i q)).geometry.room sign p).domain) →
      (∀ q, 0 ≤ signedHeight sign (z q)) →
      (∀ q, signedHeight sign (z q) ≤ ((A.test (i q)).geometry.room sign p).side (z q).re) →
      (∀ᶠ q in atTop, cut (i q) + D₀ ≤ (z q).re) →
      (∀ H' : RateThreshold m, (∀ e ∈ H'.comparisons, RateGapExpression e.1) →
        ∀ᶠ q in atTop, H'.Ready (A.test (i q)).path (z q).re) →
      ∃ (ψ : ℕ → ℕ) (S : ControlledHistoryFamily D R₀), StrictMono ψ ∧ Seed S ∧
        (∃ buffer : ℕ, ∀ q, (S.family.test q).geometry.bufferPower ≤ buffer) ∧
        (∀ q, (S.family.test q).workingAnchor + lead ≤ (z (ψ q)).re) ∧
        ∀ q, CertifiedValuePointClauses (A.test (i (ψ q))) (E (i (ψ q))).lift (S.family.test q) (S.evaluation q)
          sign p (z (ψ q)))
    (selected : ∀ S : ControlledHistoryFamily D R₀, Seed S →
      Nonempty (WorkingLabelRead S p ell c hp lead θ weight power decay))
    (covers : ∀ i, (A.test i).admittedRegion H₀ sign p .fringe ⊆
      (E i).domain sign (PacketLabel.child p (prefixCoefficients ell p) c)) :
    ∃ q : ℕ, LabelValueDecayInnerPastPowerFrom A E sign p
      (PacketLabel.child p (prefixCoefficients ell p) c)
      θ weight power decay ((q : ℝ) + 1) (leafThreshold H₀ q) cut D₀ := by
  apply labelValueDecayInnerPastPowerFrom_of_sequences A E sign p _ θ weight power decay (leafThreshold H₀) cut D₀
  intro i z hz
  have room (q : ℕ) : z q ∈ ((A.test (i q)).geometry.room sign p).domain := (hz q).1.1.1
  have height (q : ℕ) : 0 ≤ signedHeight sign (z q) := by
    have small := ((A.test (i q)).geometry.room sign p).collar_small _ (room q).1
    have := (hz q).1.1.2.1
    linarith
  have below (q : ℕ) : signedHeight sign (z q) ≤ ((A.test (i q)).geometry.room sign p).side (z q).re :=
    (hz q).1.1.2.2
  have levels (q : ℕ) : (fullLevels (m := m) (q : ℝ)).Ready (A.test (i q)).path (z q).re :=
    fun e he => (hz q).1.2.2 e (List.mem_append_right _ he)
  have thresholds (H' : RateThreshold m) (shape : ∀ e ∈ H'.comparisons, RateGapExpression e.1) :
      ∀ᶠ q in atTop, H'.Ready (A.test (i q)).path (z q).re := by
    obtain ⟨L, dominates⟩ := exists_comparison_bound H'.comparisons
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop L] with q late
    obtain ⟨r, l, lg, rg⟩ := fullLevels_ready (levels q)
    exact ready_of_levels shape (fun e he => (dominates e he).trans late) r l lg rg
  obtain ⟨ψ, S, mono, seed, ⟨buffer, bound⟩, behind, read⟩ := through i z room height below
    (Filter.Eventually.of_forall fun q => (hz q).2.1) thresholds
  obtain ⟨U⟩ := selected S seed
  let T := S.reindexCofinal (fun q => q + U.head) (tendsto_add_atTop_nat U.head)
  let index (q : ℕ) := ψ (q + U.head)
  have increasing : StrictMono index := mono.comp fun _ _ h => Nat.add_lt_add_right h U.head
  have latePoints : Tendsto (fun q => (z (index q)).re) atTop atTop :=
    tendsto_atTop_mono (fun q => behind (q + U.head)) (tendsto_atTop_add_const_right _ lead T.anchors_far)
  have past (q : ℕ) : (U.parent.source.family.test q).workingAnchor +
      max U.upgrade.lead (clockValue U.upgrade.far) ≤ (z (index q)).re := by
    rw [U.parentPath.anchor q]
    have h := behind (q + U.head)
    linarith [U.past]
  have levels' (L : ℝ) : ∀ᶠ q in atTop,
      (∀ l, L ≤ (A.test (i (index q))).path.rate l (z (index q)).re) ∧
      (∀ l, L ≤ (A.test (i (index q))).path.referenceLog l (z (index q)).re) ∧
      ∀ l l' : Fin m, l < l' → L ≤ (A.test (i (index q))).path.referenceLog l (z (index q)).re -
        (A.test (i (index q))).path.referenceLog l' (z (index q)).re := by
    have real : Tendsto (fun q => (index q : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp increasing.tendsto_atTop
    filter_upwards [real.eventually_ge_atTop L] with q h
    obtain ⟨r, l, lg, _⟩ := fullLevels_ready (levels (index q))
    exact ⟨fun j => h.trans (r j), fun j => h.trans (l j), fun j j' hj => h.trans (lg j j' hj)⟩
  have covered (q : ℕ) : z q ∈ (E (i q)).domain sign (PacketLabel.child p (prefixCoefficients ell p) c) := by
    have h := (hz q).1
    exact covers (i q) ⟨h.1, h.2.1, fun e he => h.2.2 e (List.mem_append_left _ he)⟩
  refine ⟨index, increasing, U.upgrade.constant, ?_⟩
  exact WorkingChildUpgrade.value_decay_at_certified_points (S := T) U.parent U.upgrade hp
    U.parentPath.path U.parentPath.lift
    (fun q => ⟨U.donorPath.path q, U.donorPath.lift q⟩) U.donorPath.room U.contour U.band A E
    (fun q => i (index q)) (fun q => z (index q)) sign (fun q => room (index q)) (fun q => height (index q))
    (fun q => (hz (index q)).2.2) levels' latePoints (fun q => read (q + U.head))
    ⟨buffer, fun q => bound (q + U.head)⟩ (Filter.Eventually.of_forall past) U.angle U.side powerLower
    U.sidePower U.precision (fun q => covered (index q))

/-- Read the values from the original evaluated family's cuts. -/
theorem labelValueDecayInnerPastPower_of_workingCut
    (Seed : ControlledHistoryFamily D R₀ → Prop)
    (A : ControlledPacketTests F b W ι) (E : ∀ i, PacketEvaluation C (A.test i))
    (H₀ : RateThreshold m) (sign : Bool) (p : Fin m) (ell : Space m) (c : ℝ)
    (hp : p.val + 1 < m) (D₀ lead θ weight power decay : ℝ) (powerLower : 2 ≤ power)
    (through : ∀ (i : ℕ → ι) (z : ℕ → ℂ),
      (∀ q, z q ∈ ((A.test (i q)).geometry.room sign p).domain) →
      (∀ q, 0 ≤ signedHeight sign (z q)) →
      (∀ q, signedHeight sign (z q) ≤ ((A.test (i q)).geometry.room sign p).side (z q).re) →
      (∀ᶠ q in atTop, (A.test (i q)).workingAnchor - W.backstep + D₀ ≤ (z q).re) →
      (∀ H' : RateThreshold m, (∀ e ∈ H'.comparisons, RateGapExpression e.1) →
        ∀ᶠ q in atTop, H'.Ready (A.test (i q)).path (z q).re) →
      ∃ (ψ : ℕ → ℕ) (S : ControlledHistoryFamily D R₀), StrictMono ψ ∧ Seed S ∧
        (∃ buffer : ℕ, ∀ q, (S.family.test q).geometry.bufferPower ≤ buffer) ∧
        (∀ q, (S.family.test q).workingAnchor + lead ≤ (z (ψ q)).re) ∧
        ∀ q, CertifiedPointClauses (A.test (i (ψ q))) (E (i (ψ q))).lift (S.family.test q) (S.evaluation q)
          sign p (z (ψ q)))
    (selected : ∀ S : ControlledHistoryFamily D R₀, Seed S →
      Nonempty (WorkingLabelRead S p ell c hp lead θ weight power decay))
    (covers : ∀ i, (A.test i).admittedRegion H₀ sign p .fringe ⊆
      (E i).domain sign (PacketLabel.child p (prefixCoefficients ell p) c)) :
    ∃ q : ℕ, LabelValueDecayInnerPastPower A E sign p
      (PacketLabel.child p (prefixCoefficients ell p) c)
      θ weight power decay ((q : ℝ) + 1) (leafThreshold H₀ q) D₀ := by
  refine labelValueDecayInnerPastPowerFrom_of_workingCut Seed A E H₀ sign p ell c hp
    (fun i => (A.test i).workingAnchor - W.backstep) D₀ lead θ weight power decay powerLower ?_ selected covers
  intro i z room height side past ready
  obtain ⟨ψ, S, mono, seed, buffer, behind, read⟩ := through i z room height side past ready
  exact ⟨ψ, S, mono, seed, buffer, behind, fun q => (read q).valueClauses⟩

#print axioms WorkingLabelRead.of_selected_tails
#print axioms labelValueDecayInnerPastPowerFrom_of_workingCut
#print axioms labelValueDecayInnerPastPower_of_workingCut

end Hilbert16.CleanRoom.Cleanup
