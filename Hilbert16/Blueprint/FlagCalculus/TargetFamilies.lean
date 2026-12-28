import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.FirstLeafData
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagCalculus.ProbeFamilies
import Hilbert16.Blueprint.FlagCalculus.ProbeFamiliesData
import Hilbert16.Blueprint.FlagCalculus.TargetFamiliesData
import Hilbert16.Blueprint.FlagCalculus.TerminalComparison
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SeparationResults
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {ν : Retest.FlagExponent m}
  {R : PacketRequest m n k b}

namespace Packages

/-- Choose the common finite first-leaf request and an ordinary room inside
the actual common coefficient representative. For every receding sequence,
extract compact ordinary targets and jointly construct slow independent
tests, compatible finite isolations and safe left columns with common
full-domain bounds. Preserve the central target lifts and current inner
normalization exactly. The deeper preliminary return times remain individual.
Source: 03-separation.tex:1128–1147,1288–1299,1335–1427. -/
theorem separation_first_leaf_target_families (C : PacketCore Tag F n b) (D : PacketData C)
    (ν : Retest.FlagExponent m) (first : FirstPairedExponent C ν)
    (construct : FirstLeafIsolationConstruction C D ν)
    (germs : (C.tree.array true).coeff ν = (C.tree.array false).coeff ν) :
    Nonempty (FirstLeafTargetPlan C D ν) := by
  exact Hilbert16.PackageProofs.FirstLeafTargetFamilies.separation_first_leaf_target_families_proof
    C D ν first construct germs

end Packages

/-- The coefficient values converge by continuity of their fixed ordinary
representative on the same extracted target sequence. -/
theorem FirstLeafTargetWindow.coefficient_tendsto {T : PacketTargets C R}
    {indices : ℕ → ℕ} (W : FirstLeafTargetWindow C D ν T indices) :
    Tendsto (fun q => T.coefficientValue ν (indices (W.subsequence q)))
      atTop (𝓝 (W.family.coefficient true W.limit)) := by
  have hc := ((C.coefficient true (exponentCoordinates m ν)).analytic
    (fun j => (W.limit j : ℂ)) W.coefficient_room).continuousAt.tendsto
  have h := hc.comp W.ordinary_converges
  have heq : W.family.coefficient true W.limit =
      (C.coefficient true (exponentCoordinates m ν)).value (fun j => (W.limit j : ℂ)) :=
    congrArg (fun e : Space m => (C.coefficient true e).value (fun j => (W.limit j : ℂ)))
      (Function.update_eq_self (packetLastBand C) (exponentCoordinates m ν))
  rw [heq]
  exact h

/-- The existing terminal maximum principle supplies the normalized packet
limit on this actual target subsequence. -/
theorem FirstLeafTargetWindow.error_tendsto {T : PacketTargets C R}
    {indices : ℕ → ℕ} (W : FirstLeafTargetWindow C D ν T indices) :
    Tendsto (fun q => T.normalizedValue ν (indices (W.subsequence q)) -
      T.coefficientValue ν (indices (W.subsequence q))) atTop (𝓝 0) := by
  let B := (Packages.separation_terminal_cauchy_windows W.family).some
  have limits := Packages.separation_terminal_window_limits W.family B W.limit W.window
  have values : Tendsto (fun q => T.normalizedValue ν (indices (W.subsequence q)))
      atTop (𝓝 (W.family.coefficient true W.limit)) := by
    simpa only [W.normalized_value] using limits.real_limits true
  simpa only [sub_self] using values.sub W.coefficient_tendsto

/-- A common family through every receding subsequence proves the full
arbitrary-target leading limit. The first-germ and minimality claims are
carried unchanged into the shared separation conclusion. -/
theorem first_leaf_leading_separation (D : PacketData C)
    (first : FirstPairedExponent C ν) : LeadingSeparation C := by
  have germs := first_leaf_lateral_germs D first
  let P := (Packages.separation_first_leaf_target_families C D ν first
    (first_leaf_isolation_construction first) germs).some
  refine ⟨ν, first.1, first.2, germs, ?_⟩
  intro R
  refine ⟨(P.plan R).working, (P.plan R).refines, P.coefficient_domain R, ?_⟩
  intro T
  apply Filter.tendsto_of_subseq_tendsto
  intro indices hind
  let W := (P.targets R T indices hind).some
  exact ⟨W.subsequence, W.error_tendsto⟩

/-- Nonzero terminal data provide the precise shared first-leaf hypothesis. -/
theorem nonzero_packet_leading_separation (D : PacketData C)
    (nonzero : ¬ C.tree.array.IsZero) : LeadingSeparation C := by
  obtain ⟨ν, first⟩ := first_paired_exponent C nonzero
  exact first_leaf_leading_separation D first

#print axioms Packages.separation_first_leaf_target_families
#print axioms FirstLeafTargetWindow.coefficient_tendsto
#print axioms FirstLeafTargetWindow.error_tendsto
#print axioms first_leaf_leading_separation
#print axioms nonzero_packet_leading_separation

end Hilbert16.Blueprint
