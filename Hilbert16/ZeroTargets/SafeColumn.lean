import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.ZeroTrees
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-
Zero subtrees: safe-column selection inside the backstep window.

Mathematical names only. The frozen growth record supplies a safe column
in any sufficiently ready window of the fixed search length; with the
window placed at the backstep start, the column lies inside the backstep
window provided the search length fits in it. Readiness on that window
and the length fit are explicit premises to be discharged by the family
construction. Source: 03-separation.tex:807–817.
-/
namespace Hilbert16.ZeroTargets

open Set Filter
open scoped Topology
open Hilbert16.Blueprint

/-- A safe column inside the backstep window, from growth with explicit premises. -/
theorem safe_column_in_backstep_window {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}
    {B : CoupledProxyFamily G} (growth : CoupledProxyGrowth G B) (i : ι)
    (hlen : R.safeIntervalLength ≤ R.backstep)
    (hstart : (A.test i).workingAnchor - R.backstep + growth.backstep ≤
      (A.test i).workingAnchor - R.backstep)
    (hreadiness : ∀ u ∈ Set.Icc ((A.test i).workingAnchor - R.backstep)
      ((A.test i).workingAnchor - R.backstep + R.safeIntervalLength),
      growth.far.threshold.Ready (A.test i).path u) :
    ∃ u, (A.test i).workingAnchor - R.backstep ≤ u ∧ u ≤ (A.test i).workingAnchor ∧
      ∀ z ∈ closure (B.domain i), z.re = u →
        logPlusNorm (B.value i z) ≤ growth.constant * (B.scale i p z).re := by
  obtain ⟨u, hu, hsafe⟩ := growth.safe_columns i _ hstart hreadiness
  refine ⟨u, hu.1, ?_, hsafe⟩
  have h2 : u ≤ (A.test i).workingAnchor - R.backstep + R.safeIntervalLength := hu.2
  linarith

#print axioms safe_column_in_backstep_window

/-- A safe column strictly before the anchor, under a strict length fit. -/
theorem safe_column_strict_below_anchor {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}
    {B : CoupledProxyFamily G} (growth : CoupledProxyGrowth G B) (i : ι)
    (hlen : R.safeIntervalLength < R.backstep)
    (hstart : (A.test i).workingAnchor - R.backstep + growth.backstep ≤
      (A.test i).workingAnchor - R.backstep)
    (hreadiness : ∀ u ∈ Set.Icc ((A.test i).workingAnchor - R.backstep)
      ((A.test i).workingAnchor - R.backstep + R.safeIntervalLength),
      growth.far.threshold.Ready (A.test i).path u) :
    ∃ u, (A.test i).workingAnchor - R.backstep ≤ u ∧ u < (A.test i).workingAnchor ∧
      ∀ z ∈ closure (B.domain i), z.re = u →
        logPlusNorm (B.value i z) ≤ growth.constant * (B.scale i p z).re := by
  obtain ⟨u, hu, hsafe⟩ := growth.safe_columns i _ hstart hreadiness
  refine ⟨u, hu.1, ?_, hsafe⟩
  have h2 : u ≤ (A.test i).workingAnchor - R.backstep + R.safeIntervalLength := hu.2
  linarith

#print axioms safe_column_strict_below_anchor

end Hilbert16.ZeroTargets
