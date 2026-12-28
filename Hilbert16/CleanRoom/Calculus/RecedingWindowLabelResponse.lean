import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.CertifiedThrough
import Hilbert16.CleanRoom.Calculus.CertifiedValueAt
import Hilbert16.CleanRoom.Calculus.RecedingWindowLabelEstimate
import Hilbert16.CleanRoom.Calculus.ReservedLabelEstimate
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.ZeroLeafWorkingLabelData
import Hilbert16.Separation.SuccessorFamilies
/-! # Working-cut values on the response

The seed's bounded point service is read at the points of the
actual response. The seed cut fixes the available lead. The response
keeps the input, lifts and comparison scales at those points.
Source: `03-separation.tex:91–112,1211–1299,1336–1427`;
`04-calculus.tex:46–77,93–122,494–537`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Cleanup

open Set Filter Hilbert16.Blueprint Hilbert16.Separation
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C}
  {R₀ W : PacketRequest m n k b} {ι : Type}

/-- Read the selected earlier-child bound on a response at points
past the original working cut. -/
theorem labelValueDecayInnerPastPower_of_receding_workingCut_paired
    (Seed : ControlledHistoryFamily D R₀ → Prop)
    (A : ControlledPacketTests F b W ι) (lift : ι → Bool → Fin m → Tag)
    {W' : PacketRequest m n k b} (B : ControlledPacketTests F b W' ι)
    (E : ∀ i, PacketEvaluation C (B.test i))
    (same : ∀ i, (A.test i).SameInputs (B.test i))
    (marks : ∀ i, lift i = (E i).lift)
    (H₀ : RateThreshold m) (sign : Bool) (p : Fin m) (ell : Space m) (c : ℝ)
    (hp : p.val + 1 < m) (power : ℝ) (powerLower : 2 ≤ power)
    (domains : ∀ i, ((B.test i).geometry.room sign p).domain ⊆ ((A.test i).geometry.room sign p).domain)
    (sides : ∀ i u, ((B.test i).geometry.room sign p).start < u →
      ((A.test i).geometry.room sign p).start < u →
      ((B.test i).geometry.room sign p).side u = ((A.test i).geometry.room sign p).side u)
    (through : ∀ (i : ℕ → ι) (z : ℕ → ℂ),
      (∀ q, z q ∈ ((A.test (i q)).geometry.room sign p).domain) →
      (∀ q, 0 ≤ signedHeight sign (z q)) →
      (∀ q, signedHeight sign (z q) ≤ ((A.test (i q)).geometry.room sign p).side (z q).re) →
      Tendsto (fun q => (z q).re - ((A.test (i q)).workingAnchor - W.backstep)) atTop atTop →
      (∀ H' : RateThreshold m, (∀ e ∈ H'.comparisons, RateGapExpression e.1) →
        ∀ᶠ q in atTop, H'.Ready (A.test (i q)).path (z q).re) →
      ∃ (ψ : ℕ → ℕ) (S : ControlledHistoryFamily D R₀), StrictMono ψ ∧ Seed S ∧
        (∃ buffer : ℕ, ∀ q, (S.family.test q).geometry.bufferPower ≤ buffer) ∧
        Tendsto (fun q => (z (ψ q)).re - (S.family.test q).workingAnchor) atTop atTop ∧
        ∀ q, CertifiedPointClauses (A.test (i (ψ q))) (lift (i (ψ q))) (S.family.test q) (S.evaluation q)
          sign p (z (ψ q)))
    (selected : ∀ S : ControlledHistoryFamily D R₀, Seed S →
      ∃ lead angle weight decay : ℝ, 0 < angle ∧ 0 < decay ∧
        Nonempty (WorkingLabelRead S p ell c hp lead angle weight power decay))
    (covers : ∀ i, (B.test i).admittedRegion H₀ sign p .fringe ⊆
      (E i).domain sign (PacketLabel.child p (prefixCoefficients ell p) c)) :
    ∃ q : ℕ, LabelValueDecayInnerPastPowerFrom B E sign p
      (PacketLabel.child p (prefixCoefficients ell p) c)
      (1 / ((q : ℝ) + 1)) ((q : ℝ) + 1) power (1 / ((q : ℝ) + 1)) ((q : ℝ) + 1)
      (leafThreshold H₀ q) (fun i => (A.test i).workingAnchor - W.backstep) (q : ℝ) := by
  refine labelValueDecayInnerPastPowerFrom_of_receding_workingCut Seed B E H₀ sign p ell c hp
    (fun i => (A.test i).workingAnchor - W.backstep) power powerLower ?_ selected covers
  intro i z room height side recedes ready
  have roomSeed (q : ℕ) : z q ∈ ((A.test (i q)).geometry.room sign p).domain :=
    domains (i q) (room q)
  have sideSeed (q : ℕ) : signedHeight sign (z q) ≤ ((A.test (i q)).geometry.room sign p).side (z q).re := by
    rw [← sides (i q) (z q).re (room q).1 (roomSeed q).1]
    exact side q
  have readySeed (H' : RateThreshold m) (levels : ∀ e ∈ H'.comparisons, RateGapExpression e.1) :
      ∀ᶠ q in atTop, H'.Ready (A.test (i q)).path (z q).re := by
    filter_upwards [ready H' levels] with q late
    have logs := (same (i q)).2.1
    refine ready_of_logs_rates_at (fun e he => (levels e he).clockFree)
      (fun l => congrFun (congrFun logs.symm l) (z q).re) (fun l => ?_) late
    unfold FreePath.rate
    rw [logs]
  obtain ⟨ψ, S, mono, seed, buffer, behind, read⟩ := through i z roomSeed height sideSeed recedes readySeed
  exact ⟨ψ, S, mono, seed, buffer, behind,
    fun q => (read q).valueClauses.of_same_inputs (same (i (ψ q))) (marks (i (ψ q)))⟩

#print axioms labelValueDecayInnerPastPower_of_receding_workingCut_paired

end Hilbert16.CleanRoom.Cleanup
