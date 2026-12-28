import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.FirstLeafData
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagCalculus.ProbeFamiliesData
import Hilbert16.Blueprint.FlagCalculus.TargetFamilies
import Hilbert16.Blueprint.FlagCalculus.TargetFamiliesData
import Hilbert16.Blueprint.FlagCalculus.TerminalComparison
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SeparationResults
import Hilbert16.Blueprint.Systems
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Separation.FirstLeafFamiliesPackage
import Hilbert16.Separation.Pending.FirstLeafProbeSupplyExists
import Hilbert16.Separation.Pending.FirstLeafTargetPlanExists
import Hilbert16.Separation.Pending.PacketSuccessorClauses
import Hilbert16.Separation.TerminalComparisonPackage
/-! # Leading real target limits from the paired separation calculation -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- Actual target convergence from the datum's paired first-leaf probe
and terminal calculations. Source: `03-separation.tex:228–253,1128–1209,1288–1299,1335–1427`. -/
theorem realLeadingSeparation (D : PacketData C) (nonzero : ¬ C.tree.array.IsZero) :
    LeadingSeparation C := by
  obtain ⟨ν, first⟩ := first_paired_exponent C nonzero
  have firstProof : FirstPairedExponent C ν := first
  obtain ⟨_, ⟨probe⟩⟩ := Hilbert16.Separation.firstLeafProbeSupply_of_clauses D ν firstProof
    (Hilbert16.Separation.packet_successor_families D)
    (fun K compact neighborhood => Hilbert16.Separation.packet_exponential_probes D K compact neighborhood)
  have matched : (C.tree.array true).coeff ν = (C.tree.array false).coeff ν := by
    let ell := exponentCoordinates m ν
    let band := packetLastBand C
    let a := ell band
    have coefficients :
        (C.tree.array true).coeff (exponentOfCoordinates m (Function.update ell band a)) =
          (C.tree.array false).coeff (exponentOfCoordinates m (Function.update ell band a)) := by
      apply Subtype.ext
      rw [← (C.coefficient true (Function.update ell band a)).coefficient_germ,
        ← (C.coefficient false (Function.update ell band a)).coefficient_germ]
      apply Germ.coe_eq.mpr
      filter_upwards [probe.room_open.mem_nhds probe.contains_germ] with t ht
      let cauchy := (Packages.separation_terminal_cauchy_windows_proof (probe.family t ht)).some
      have limits := Packages.separation_terminal_window_limits_proof (probe.family t ht)
        cauchy t (probe.windows t ht)
      exact tendsto_nhds_unique (limits.real_limits true) (limits.real_limits false)
    simpa only [ell, band, a, Function.update_eq_self, exponentOfCoordinates_coordinates] using coefficients
  obtain ⟨plan⟩ := Hilbert16.Separation.firstLeafTargetPlan_of_clauses D ν firstProof matched
    (Hilbert16.Separation.packet_successor_families D) (Hilbert16.Separation.packet_slow_target_families D)
  refine ⟨ν, first.1, first.2, matched, fun R => ?_⟩
  refine ⟨(plan.plan R).working, (plan.plan R).refines, plan.coefficient_domain R, fun T => ?_⟩
  apply Filter.tendsto_of_subseq_tendsto
  intro indices tendsto
  obtain ⟨W⟩ := plan.targets R T indices tendsto
  refine ⟨W.subsequence, ?_⟩
  let cauchy := (Packages.separation_terminal_cauchy_windows_proof W.family).some
  have limits := Packages.separation_terminal_window_limits_proof W.family cauchy W.limit W.window
  have values : Tendsto (fun q => T.normalizedValue ν (indices (W.subsequence q)))
      atTop (𝓝 (W.family.coefficient true W.limit)) := by
    simpa only [W.normalized_value] using limits.real_limits true
  simpa only [sub_self] using values.sub W.coefficient_tendsto

#print axioms realLeadingSeparation

end Hilbert16.CleanRoom
