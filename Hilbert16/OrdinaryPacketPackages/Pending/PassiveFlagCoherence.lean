import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Passive.Core
import Hilbert16.OrdinaryPacketPackages.Passive.Plans
import Hilbert16.OrdinaryPacketPackages.Passive.Push
import Hilbert16.OrdinaryPacketPackages.Passive.Requests
import Hilbert16.OrdinaryPacketPackages.Passive.Words
/-! # Coherence of the flag atoms of a passively extended core -/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages

open Set Filter
open scoped Topology
open Hilbert16.Blueprint
open Hilbert16.Blueprint.Elimination

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Push a flag atom evaluation of the extended core to a flag atom evaluation of the old core. -/
private def passivePushFlagAtomEvaluation {P : RealPacketField Tag F n b} {q : ℕ} {r : Space q}
    {R : PacketRequest m (n + q) k (Fin.append b r)} {W : PacketRequest m n k b}
    {T : PacketTest F (n + q) (Fin.append b r) (passiveWorkingRequest r R W)}
    (E : PacketFlagAtomEvaluation (passiveCore P q r) T) :
    PacketFlagAtomEvaluation P.core (passivePushTest T) where
  toPacketFlagEvaluation := passivePushFlagEvaluation E.toPacketFlagEvaluation
  backgroundRawDomain := E.backgroundRawDomain
  backgroundRawDomain_open := E.backgroundRawDomain_open
  backgroundRaw l sign α :=
    passivePushLifted (passivePushTest_input T) (E.backgroundRaw l sign α)
  backgroundRaw_lift := E.backgroundRaw_lift
  terminalLift := E.terminalLift
  backgroundRaw_terminal_lift := E.backgroundRaw_terminal_lift
  background_zero_prefix := E.background_zero_prefix
  background_zero_value l sign j word z hz :=
    E.background_zero_value l sign j (passiveLiftWord n q k word) z hz

/-- A flag atom of the extended core is the same flag atom of the old core. -/
private def passiveOldFlagAtom {P : RealPacketField Tag F n b} {q : ℕ} {r : Space q} :
    PacketFlagAtom (passiveCore P q r) → PacketFlagAtom P.core
  | .backgroundRaw node sign α => .backgroundRaw node sign α
  | .background sign j l => .background sign j l
  | .logarithm sign j l => .logarithm sign j l
  | .cutoff c => .cutoff c

private theorem passiveOldFlagAtom_push_lift {P : RealPacketField Tag F n b} {q : ℕ} {r : Space q}
    {R : PacketRequest m (n + q) k (Fin.append b r)} {W : PacketRequest m n k b}
    {T : PacketTest F (n + q) (Fin.append b r) (passiveWorkingRequest r R W)}
    (E : PacketFlagAtomEvaluation (passiveCore P q r) T) (a : PacketFlagAtom (passiveCore P q r)) :
    ((passiveOldFlagAtom a).evaluation (passivePushFlagAtomEvaluation E)).lift = (a.evaluation E).lift := by
  cases a <;> rfl

private theorem passiveOldFlagAtom_push_domain {P : RealPacketField Tag F n b} {q : ℕ} {r : Space q}
    {R : PacketRequest m (n + q) k (Fin.append b r)} {W : PacketRequest m n k b}
    {T : PacketTest F (n + q) (Fin.append b r) (passiveWorkingRequest r R W)}
    (E : PacketFlagAtomEvaluation (passiveCore P q r) T) (a : PacketFlagAtom (passiveCore P q r)) :
    (passiveOldFlagAtom a).domain (passivePushFlagAtomEvaluation E) = a.domain E := by
  cases a <;> rfl

/-- Finite-jet equivalence projects: the free logarithms are unchanged, the
ordinary values are the projected values, and a real jet of a projected
reference is the real jet of the corresponding old coordinate. -/
private theorem testsJetEquivalent_passivePush {q : ℕ} {r : Space q}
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
private def passiveOldRepresentative {q : ℕ} {f : LiftedFunction Tag (n + k)} {lift : Tag}
    {x : ComplexSpace ((n + q) + k)} {y : ComplexSpace (n + k)}
    (rep : RepresentativeAt (passivePull n q k f) lift x)
    (hy : passiveInputProjection (𝕜 := ℂ) n q k x = y) : RepresentativeAt f lift y where
  representative := rep.representative
  contains := hy ▸ rep.contains
  same_lift := rep.same_lift

/-- A representative of a pulled flag atom along an extended test is a representative
of the old flag atom along the pushed evaluation. -/
private def passiveOldFlagAtomRepresentative {P : RealPacketField Tag F n b} {q : ℕ} {r : Space q}
    {R : PacketRequest m (n + q) k (Fin.append b r)} {W : PacketRequest m n k b}
    {T : PacketTest F (n + q) (Fin.append b r) (passiveWorkingRequest r R W)}
    (E : PacketFlagAtomEvaluation (passiveCore P q r) T) (a : PacketFlagAtom (passiveCore P q r))
    {x : ComplexSpace ((n + q) + k)} {y : ComplexSpace (n + k)}
    (rep : RepresentativeAt a.function (a.evaluation E).lift x)
    (hy : passiveInputProjection (𝕜 := ℂ) n q k x = y) :
    RepresentativeAt (passiveOldFlagAtom a).function
      ((passiveOldFlagAtom a).evaluation (passivePushFlagAtomEvaluation E)).lift y := by
  cases a <;> exact passiveOldRepresentative rep hy

/-- Germ agreement of the old functions at the projected point pulls back along
the continuous input projection. -/
private theorem germ_of_passiveOldFlagAtomRepresentative {P : RealPacketField Tag F n b} {q : ℕ} {r : Space q}
    {R R' : PacketRequest m (n + q) k (Fin.append b r)}
    {W W' : PacketRequest m n k b}
    {T : PacketTest F (n + q) (Fin.append b r) (passiveWorkingRequest r R W)}
    {T' : PacketTest F (n + q) (Fin.append b r) (passiveWorkingRequest r R' W')}
    (E : PacketFlagAtomEvaluation (passiveCore P q r) T)
    (E' : PacketFlagAtomEvaluation (passiveCore P q r) T') (a : PacketFlagAtom (passiveCore P q r))
    {x x' : ComplexSpace ((n + q) + k)} {y y' : ComplexSpace (n + k)}
    (hy : passiveInputProjection (𝕜 := ℂ) n q k x = y)
    (hy' : passiveInputProjection (𝕜 := ℂ) n q k x' = y')
    (rep : RepresentativeAt a.function (a.evaluation E).lift x)
    (rep' : RepresentativeAt a.function (a.evaluation E').lift x')
    (h : (passiveOldFlagAtom a).function.value
        (passiveOldFlagAtomRepresentative E a rep hy).representative =ᶠ[𝓝 y]
      (passiveOldFlagAtom a).function.value
        (passiveOldFlagAtomRepresentative E' a rep' hy').representative) :
    a.function.value rep.representative =ᶠ[𝓝 x] a.function.value rep'.representative := by
  subst hy hy'
  cases a <;> exact h.comp_tendsto
    ((passiveInputProjection (𝕜 := ℂ) n q k).continuous.tendsto x)

/-- Coherence of the flag atoms of the extended core at the old coherence order.
Source: 04-calculus.tex:223–231,662–673,1089–1144. -/
theorem passiveCoherence_identifies_flag (P : RealPacketField Tag F n b) (q : ℕ) (r : Space q) :
    PacketFlagCoherence (passiveCore P q r) P.data.coherenceOrder (passivePlan P r) := by
  intro R R' ι ι' A A' E E' hA hA'
  obtain ⟨H₀, H₀', hH, hH', hid⟩ := P.data.coherence.identifies_flag
    (passivePushRequest r R) (passivePushRequest r R') ι ι'
    (passivePushControlled A) (passivePushControlled A')
    (fun i => passivePushFlagAtomEvaluation (E i)) (fun i => passivePushFlagAtomEvaluation (E' i)) hA hA'
  refine ⟨H₀, H₀', hH, hH', ?_⟩
  intro i i' z a ho ho' hre hre' hjet hlift hz hz' hr hr' rep rep'
  have hx := passivePushTest_input (A.test i) z
  have hx' := passivePushTest_input (A'.test i') z
  have hold := hid i i' z (passiveOldFlagAtom a) ho ho' hre hre'
    (testsJetEquivalent_passivePush hjet)
    ((congrArg P.core.primitiveLift (passiveOldFlagAtom_push_lift (E i) a)).trans
      (hlift.trans
        (congrArg P.core.primitiveLift (passiveOldFlagAtom_push_lift (E' i') a)).symm))
    ((congrArg (z ∈ ·) (passiveOldFlagAtom_push_domain (E i) a)).mpr hz)
    ((congrArg (z ∈ ·) (passiveOldFlagAtom_push_domain (E' i') a)).mpr hz') hr hr'
    (passiveOldFlagAtomRepresentative (E i) a rep hx)
    (passiveOldFlagAtomRepresentative (E' i') a rep' hx')
  exact germ_of_passiveOldFlagAtomRepresentative (E i) (E' i') a hx hx' rep rep' hold

end Hilbert16.OrdinaryPacketPackages
