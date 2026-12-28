import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.SourceEnvelope.Top.SecondaryCosine
import Hilbert16.PackageProofs.SourceRatios.PointCutoffLog
/-!
# Cutoff costs from dependent logarithm bounds

Source: 03-separation.tex:632–715.
-/

noncomputable section
namespace Hilbert16.PackageProofs.SourceRatios
open Set Filter Hilbert16.Blueprint Hilbert16.PackageProofs.SourceEnvelope
open scoped Topology BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- An active cutoff source costs at least the exponential of any lower bound
for its dependent logarithm, after the secondary cosine loss of its leading
child and the common precision. -/
theorem cutoff_cost_ge_of_log_lower (Q : CoupledQuantitativeControl G) {K : ℝ}
    (hK : 1 < K)
    (hsec : ∀ (i : ι) (r child l : Fin m) (u : ℝ),
      (A.test i).geometry.commonStart < u → r ∉ Set.range F.freeNode → r ≤ l →
      (∀ t, t < child → F.coefficient r t = 0) →
      Antitone (fun t => (A.test i).path.referenceLog t u) →
      Real.log (1 + (A.test i).path.referenceLog l u) ≤
        (A.test i).path.referenceLog child u + Real.log K)
    {i : ι} {sign : Bool} {q : Fin (G.packet i sign).sourceCount} {rule : C.Cutoff} {r : Fin m}
    {hrj : r < (G.packet i sign).sourceBand q} {hr : r ∉ Set.range F.freeNode}
    {hbefore : ∀ l, l < (G.packet i sign).sourceBand q → F.coefficient r l = 0}
    {cosineNode : Option (Fin m)}
    {hlater : ∀ l, cosineNode = some l → (G.packet i sign).sourceBand q ≤ l}
    (hmech : ((G.packet i sign).source q).mechanism = .cutoff rule r hrj hr hbefore cosineNode hlater)
    {child : Fin m} (hchildbefore : ∀ l, l < child → F.coefficient r l = 0) {z : ℂ}
    (hready : G.bounds.threshold.Ready (A.test i).path z.re)
    (hnz : ((G.packet i sign).source q).value z ≠ 0)
    (herror : (A.test i).geometry.error.value z.re ≤ 1)
    (horder : Antitone (fun t => (A.test i).path.referenceLog t z.re)) {L : ℝ}
    (hL : L ≤ (((A.test i).geometry.determination sign
      ((G.packet i sign).sourceBand q)).logarithm r z).re) :
    Real.exp (Real.log G.sourcePrecision + L - 1 -
      (Q.bufferPower : ℝ) * ((A.test i).path.referenceLog child z.re + Real.log K)) ≤
      ((G.packet i sign).source q).cost z := by
  have hband := (G.packet i sign).source_in_band q hnz
  set f := (A.test i).path.referenceLog child z.re with hfdef
  set g := (((A.test i).geometry.determination sign ((G.packet i sign).sourceBand q)).logarithm r z).re
    with hgdef
  set Hloss := -1 - (Q.bufferPower : ℝ) * (f + Real.log K) with hHloss
  have hcost := ((G.packet i sign).source q).cost_comparison z hband hready hnz
  rw [hmech] at hcost
  have hσ := G.sourcePrecision_positive
  have hbaseline : Real.exp (g + Hloss) ≤
      (SourceMechanism.cutoff rule r hrj hr hbefore cosineNode hlater).baseline sign (A.test i) z := by
    cases cosineNode with
    | none =>
      change Real.exp (g + Hloss) ≤ Real.exp g
      have hlogK : 0 < Real.log K := Real.log_pos hK
      have hf := (A.test i).geometry.reference_positive sign ((G.packet i sign).sourceBand q) child
        z.re hband.1
      have : 0 ≤ (Q.bufferPower : ℝ) * (f + Real.log K) :=
        mul_nonneg (Nat.cast_nonneg _) (by linarith)
      exact Real.exp_le_exp.mpr (by linarith)
    | some l =>
      have hjl := hlater l rfl
      have hzc : (A.test i).geometry.commonStart < z.re := by
        simpa only [(A.test i).geometry.common_start] using hband.1
      have hcos := retained_cosine_ge_exp_leading Q hband hjl herror
        (hsec i r child l z.re hzc hr (hrj.le.trans hjl) hchildbefore horder)
      change Real.exp Hloss ≤ Real.cos _ at hcos
      change Real.exp (g + Hloss) ≤ Real.exp g * Real.cos _
      rw [Real.exp_add]
      exact mul_le_mul_of_nonneg_left hcos (Real.exp_pos _).le
  have hbasenonneg : 0 ≤
      (SourceMechanism.cutoff rule r hrj hr hbefore cosineNode hlater).baseline sign (A.test i) z :=
    (Real.exp_pos _).le.trans hbaseline
  calc Real.exp (Real.log G.sourcePrecision + L - 1 - (Q.bufferPower : ℝ) * (f + Real.log K)) ≤
      Real.exp (Real.log G.sourcePrecision + (g + Hloss)) := by
        apply Real.exp_le_exp.mpr
        rw [hHloss]
        linarith
    _ = G.sourcePrecision * Real.exp (g + Hloss) := by rw [Real.exp_add, Real.exp_log hσ]
    _ ≤ G.sourcePrecision *
        (SourceMechanism.cutoff rule r hrj hr hbefore cosineNode hlater).baseline sign (A.test i) z :=
        mul_le_mul_of_nonneg_left hbaseline hσ.le
    _ ≤ ((G.packet i sign).source q).costLower *
        (SourceMechanism.cutoff rule r hrj hr hbefore cosineNode hlater).baseline sign (A.test i) z :=
        mul_le_mul_of_nonneg_right (G.source_cost i sign q) hbasenonneg
    _ ≤ _ := hcost

end Hilbert16.PackageProofs.SourceRatios
