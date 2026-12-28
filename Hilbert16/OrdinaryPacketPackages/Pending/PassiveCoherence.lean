import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Passive.Core
import Hilbert16.OrdinaryPacketPackages.Passive.Plans
import Hilbert16.OrdinaryPacketPackages.Passive.Push
import Hilbert16.OrdinaryPacketPackages.Passive.Requests
import Hilbert16.OrdinaryPacketPackages.Pending.PassiveFlagCoherence
/-! # Coherence of a passively extended core -/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages

open Set Filter
open scoped Topology
open Hilbert16.Blueprint
open Hilbert16.Blueprint.Elimination

variable {Tag : Type} {m n q k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- An atom of the extended core is the same atom of the old core. Its function
is the pullback of the old function along the input projection. -/
private def passiveOldAtom {P : RealPacketField Tag F n b} {r : Space q} :
    PacketAtom (passiveCore P q r) → PacketAtom P.core
  | .raw sign α => .raw sign α
  | .backgroundRaw node sign α => .backgroundRaw node sign α
  | .background sign j l => .background sign j l
  | .logarithm sign j l => .logarithm sign j l
  | .cutoff c => .cutoff c

private theorem passiveOldAtom_push_lift {P : RealPacketField Tag F n b} {r : Space q}
    {R : PacketRequest m (n + q) k (Fin.append b r)} {W : PacketRequest m n k b}
    {T : PacketTest F (n + q) (Fin.append b r) (passiveWorkingRequest r R W)}
    (E : PacketEvaluation (passiveCore P q r) T) (a : PacketAtom (passiveCore P q r)) :
    ((passiveOldAtom a).evaluation (passivePushEvaluation E)).lift = (a.evaluation E).lift := by
  cases a <;> rfl

private theorem passiveOldAtom_push_domain {P : RealPacketField Tag F n b} {r : Space q}
    {R : PacketRequest m (n + q) k (Fin.append b r)} {W : PacketRequest m n k b}
    {T : PacketTest F (n + q) (Fin.append b r) (passiveWorkingRequest r R W)}
    (E : PacketEvaluation (passiveCore P q r) T) (a : PacketAtom (passiveCore P q r)) :
    (passiveOldAtom a).domain (passivePushEvaluation E) = a.domain E := by
  cases a <;> rfl

/-- Finite-jet equivalence projects: the free logarithms are unchanged, the
ordinary values are the projected values, and a real jet of a projected
reference is the real jet of the corresponding old coordinate. -/
private theorem testsJetEquivalent_passivePush {r : Space q}
    {R R' : PacketRequest m (n + q) k (Fin.append b r)}
    {W W' : PacketRequest m n k b}
    {T : PacketTest F (n + q) (Fin.append b r) (passiveWorkingRequest r R W)}
    {U : PacketTest F (n + q) (Fin.append b r) (passiveWorkingRequest r R' W')}
    {ord : ℕ} {z : ℂ} (h : TestsJetEquivalent ord T U z) :
    TestsJetEquivalent ord (passivePushTest T) (passivePushTest U) z := by
  obtain ⟨hfree, hval, hjet⟩ := h
  refine ⟨hfree, congrArg (passiveOrdinaryProjection (𝕜 := ℂ) n q) hval, ?_⟩
  intro a ha j
  exact hjet a ha (Fin.castAdd q j)

/-- A representative of a pulled function at `x` is a representative of the old
function at the projected point, with the same representative. -/
private def passiveOldRepresentative {f : LiftedFunction Tag (n + k)} {lift : Tag}
    {x : ComplexSpace ((n + q) + k)} {y : ComplexSpace (n + k)}
    (rep : RepresentativeAt (passivePull n q k f) lift x)
    (hy : passiveInputProjection (𝕜 := ℂ) n q k x = y) : RepresentativeAt f lift y where
  representative := rep.representative
  contains := hy ▸ rep.contains
  same_lift := rep.same_lift

/-- A representative of a pulled atom along an extended test is a representative
of the old atom along the pushed evaluation. -/
private def passiveOldAtomRepresentative {P : RealPacketField Tag F n b} {r : Space q}
    {R : PacketRequest m (n + q) k (Fin.append b r)} {W : PacketRequest m n k b}
    {T : PacketTest F (n + q) (Fin.append b r) (passiveWorkingRequest r R W)}
    (E : PacketEvaluation (passiveCore P q r) T) (a : PacketAtom (passiveCore P q r))
    {x : ComplexSpace ((n + q) + k)} {y : ComplexSpace (n + k)}
    (rep : RepresentativeAt a.function (a.evaluation E).lift x)
    (hy : passiveInputProjection (𝕜 := ℂ) n q k x = y) :
    RepresentativeAt (passiveOldAtom a).function
      ((passiveOldAtom a).evaluation (passivePushEvaluation E)).lift y := by
  cases a <;> exact passiveOldRepresentative rep hy

/-- Germ agreement of the old functions at the projected point pulls back along
the continuous input projection. -/
private theorem germ_of_passiveOldRepresentative {P : RealPacketField Tag F n b} {r : Space q}
    {R R' : PacketRequest m (n + q) k (Fin.append b r)}
    {W W' : PacketRequest m n k b}
    {T : PacketTest F (n + q) (Fin.append b r) (passiveWorkingRequest r R W)}
    {T' : PacketTest F (n + q) (Fin.append b r) (passiveWorkingRequest r R' W')}
    (E : PacketEvaluation (passiveCore P q r) T)
    (E' : PacketEvaluation (passiveCore P q r) T') (a : PacketAtom (passiveCore P q r))
    {x x' : ComplexSpace ((n + q) + k)} {y y' : ComplexSpace (n + k)}
    (hy : passiveInputProjection (𝕜 := ℂ) n q k x = y)
    (hy' : passiveInputProjection (𝕜 := ℂ) n q k x' = y')
    (rep : RepresentativeAt a.function (a.evaluation E).lift x)
    (rep' : RepresentativeAt a.function (a.evaluation E').lift x')
    (h : (passiveOldAtom a).function.value
        (passiveOldAtomRepresentative E a rep hy).representative =ᶠ[𝓝 y]
      (passiveOldAtom a).function.value
        (passiveOldAtomRepresentative E' a rep' hy').representative) :
    a.function.value rep.representative =ᶠ[𝓝 x] a.function.value rep'.representative := by
  subst hy hy'
  cases a <;> exact h.comp_tendsto
    ((passiveInputProjection (𝕜 := ℂ) n q k).continuous.tendsto x)

/-- The old coherence identifies the germs of the extended core at the old
coherence order: push both families and their evaluations
(`passivePushControlled`, `passivePushEvaluation`; same thresholds, so the
covering and threshold conditions are the old ones), apply
`P.data.coherence.identifies` at the pushed requests, and pull the germ
identity back along the continuous input projection (representatives of a
pulled atom function are the old representatives, values composed with the
projection; jet equivalence of the tests projects to jet equivalence of the
pushed tests: same free logarithms, projected ordinary values and real jets).
Source: 04-calculus.tex:223–241,1089–1144. -/
theorem passiveCoherence_exists {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    (P : RealPacketField Tag F n b) (q : ℕ) (r : Space q) :
    Nonempty (PacketCoherence (passiveCore P q r) P.data.coherenceOrder (passivePlan P r)) := by
  refine ⟨{
    identifies := by
      intro R R' ι ι' A A' E E' hA hA'
      obtain ⟨H₀, H₀', hH, hH', hid⟩ := P.data.coherence.identifies
        (passivePushRequest r R) (passivePushRequest r R') ι ι'
        (passivePushControlled A) (passivePushControlled A')
        (fun i => passivePushEvaluation (E i)) (fun i => passivePushEvaluation (E' i)) hA hA'
      refine ⟨H₀, H₀', hH, hH', ?_⟩
      intro i i' z a ho ho' hre hre' hjet hlift hz hz' hr hr' rep rep'
      have hx := passivePushTest_input (A.test i) z
      have hx' := passivePushTest_input (A'.test i') z
      have hold := hid i i' z (passiveOldAtom a) ho ho' hre hre'
        (testsJetEquivalent_passivePush hjet)
        ((congrArg P.core.primitiveLift (passiveOldAtom_push_lift (E i) a)).trans
          (hlift.trans
            (congrArg P.core.primitiveLift (passiveOldAtom_push_lift (E' i') a)).symm))
        ((congrArg (z ∈ ·) (passiveOldAtom_push_domain (E i) a)).mpr hz)
        ((congrArg (z ∈ ·) (passiveOldAtom_push_domain (E' i') a)).mpr hz') hr hr'
        (passiveOldAtomRepresentative (E i) a rep hx)
        (passiveOldAtomRepresentative (E' i') a rep' hx')
      exact germ_of_passiveOldRepresentative (E i) (E' i') a hx hx' rep rep' hold
    identifies_flag := passiveCoherence_identifies_flag P q r
  }⟩

end Hilbert16.OrdinaryPacketPackages
