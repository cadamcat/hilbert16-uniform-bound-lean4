import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.FirstLeafData
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagCalculus.ProbeFamiliesData
import Hilbert16.Blueprint.FlagCalculus.Terminal
import Hilbert16.Blueprint.FlagCalculus.TerminalComparison
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SeparationResults
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C}

namespace Packages

/-- Construct the exponential ordinary probes with uniform finite-jet bounds
on their full forward domains, and carry out the finite first-leaf calculation
with jointly selected collars, residual precisions, source bounds and safe
left columns. The resulting constants are common over each anchor family.
Choose or restrict the finite histories together; arbitrary previously chosen
pointwise witnesses need not have common requests or bounds. Later smaller
ordinary rooms are used only after each individual path returns to them.
Source: 03-separation.tex:1128–1166,1198–1209,1288–1299,1335–1427. -/
theorem separation_first_leaf_probe_families (C : PacketCore Tag F n b) (D : PacketData C)
    (ν : Retest.FlagExponent m) (first : FirstPairedExponent C ν)
    (construct : FirstLeafIsolationConstruction C D ν) :
    ∃ V : PacketPathSupply C D, Nonempty (FirstLeafProbeSupply V ν) := by
  exact Hilbert16.PackageProofs.FirstLeafProbeFamilies.separation_first_leaf_probe_families_proof C D ν first construct

end Packages

/-- Terminal comparison on the actual open probe room gives equality of the
paired germs at exactly the original first exponent. -/
theorem first_leaf_probe_germ_comparison {V : PacketPathSupply C D}
    {ν : Retest.FlagExponent m} (S : FirstLeafProbeSupply V ν) :
    (C.tree.array true).coeff ν = (C.tree.array false).coeff ν := by
  have h := terminal_germ_comparison S.toTerminalProbeSupply
  simpa only [Function.update_eq_self, exponentOfCoordinates_coordinates] using h

/-- Finite first-leaf isolation, common probes and the terminal maximum
principle compose to identify the two actual ordinary analytic germs. -/
theorem first_leaf_lateral_germs (D : PacketData C) {ν : Retest.FlagExponent m}
    (first : FirstPairedExponent C ν) :
    (C.tree.array true).coeff ν = (C.tree.array false).coeff ν := by
  obtain ⟨V, ⟨S⟩⟩ := Packages.separation_first_leaf_probe_families C D ν first
    (first_leaf_isolation_construction first)
  exact first_leaf_probe_germ_comparison S

/-- Values of two representatives of the same lifted function coincide
at the same independent input. -/
theorem RepresentativeAt.value_eq_of_eq {s : ℕ} {g : LiftedFunction Tag s}
    {l l' : Tag} {x x' : ComplexSpace s} (r : RepresentativeAt g l x)
    (r' : RepresentativeAt g l' x') (lift : l = l') (point : x = x') :
    r.value = r'.value := by
  cases point
  cases lift
  exact g.overlap r.representative r'.representative
    (r.same_lift.trans r'.same_lift.symm) ⟨r.contains, r'.contains⟩

/-- Transporting a representative along equality of lifted functions
preserves its value at the unchanged independent input. -/
theorem RepresentativeAt.value_cast_function {s : ℕ} {g g' : LiftedFunction Tag s}
    {l : Tag} {x : ComplexSpace s} (eqn : g = g') (r : RepresentativeAt g l x) :
    (eqn ▸ r : RepresentativeAt g' l x).value = r.value := by
  cases eqn
  rfl

/-- Exact evaluation of the finite-chain normalization at an actual real
target. No convergence estimate or equality of unrelated witnesses enters
this representative comparison. -/
theorem FirstLeafIsolation.normalized_at_target {V : PacketPathSupply C D}
    {ν : Retest.FlagExponent m} {h : V.History} (I : FirstLeafIsolation V ν h)
    {R : PacketRequest m n k b} (T : PacketTargets C R) (q : ℕ) (z : ℂ)
    (input : I.terminal.next.test.input z = fun j => (T.point q j : ℂ))
    (lift : ((I.terminal.next.evaluation ()).lift true C.firstBand) = T.lift q)
    (inner : z ∈ coupledInterior I.terminal.next.test.geometry true
      C.firstBand (packetLastBand C))
    (domain : z ∈ terminalCoupledDomain I.terminal.narrowing.geometry true (packetLastBand C)) :
    I.terminal.value true z = T.normalizedValue ν q := by
  have band : T.firstBand = C.firstBand := by
    apply Fin.ext
    rw [T.firstBand_zero, C.firstBand_zero]
  let r : RepresentativeAt C.central
      ((I.terminal.next.evaluation ()).lift true C.firstBand) (I.terminal.next.test.input z) := by
    rw [input, lift]
    exact T.central q
  let L : ∀ j, RepresentativeAt (C.logarithm true C.firstBand j)
      ((I.terminal.next.evaluation ()).lift true C.firstBand) (I.terminal.next.test.input z) := by
    intro j
    rw [input, lift, ← band]
    exact T.logarithm q j
  have hr : r.value = (T.central q).value :=
    RepresentativeAt.value_eq_of_eq r (T.central q) lift input
  have hL : ∀ j, (L j).value = (T.logarithm q j).value := by
    intro j
    let eqn : C.logarithm true T.firstBand j = C.logarithm true C.firstBand j :=
      congrArg (fun node => C.logarithm true node j) band
    let L' : RepresentativeAt (C.logarithm true C.firstBand j) (T.lift q)
        (fun i => (T.point q i : ℂ)) := eqn ▸ T.logarithm q j
    have heq := RepresentativeAt.value_eq_of_eq (L j) L' lift input
    exact heq.trans (RepresentativeAt.value_cast_function eqn (T.logarithm q j))
  rw [I.normalization true z inner domain r L]
  simp only [PacketTargets.normalizedValue, PacketTargets.actualValue, hr, hL]

#print axioms first_leaf_isolation_construction
#print axioms Packages.separation_first_leaf_probe_families
#print axioms first_leaf_probe_germ_comparison
#print axioms first_leaf_lateral_germs
#print axioms RepresentativeAt.value_eq_of_eq
#print axioms RepresentativeAt.value_cast_function
#print axioms FirstLeafIsolation.normalized_at_target

end Hilbert16.Blueprint
