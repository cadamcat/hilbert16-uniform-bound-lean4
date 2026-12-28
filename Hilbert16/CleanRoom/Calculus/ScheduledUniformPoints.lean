import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Positive.EarliestFreeDerivative
import Hilbert16.Blueprint.FlagCalculus.Positive.OrdinaryCoefficientExtension
import Hilbert16.Blueprint.FlagCalculus.Positive.OrdinaryDerivativeWord
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveAngularCore
import Hilbert16.CleanRoom.Calculus.PositiveCeilingCore
import Hilbert16.CleanRoom.Calculus.PositiveDerivChain
import Hilbert16.CleanRoom.Calculus.PositiveFreeJoint
import Hilbert16.CleanRoom.Calculus.PositiveInsideSequences
import Hilbert16.CleanRoom.Calculus.PositiveInsideSource
import Hilbert16.CleanRoom.Calculus.PositiveJointPremises
import Hilbert16.CleanRoom.Calculus.PositiveLimitJoint
import Hilbert16.CleanRoom.Calculus.PositiveSequential
import Hilbert16.CleanRoom.Calculus.PreparedBoundedJointSource
import Hilbert16.CleanRoom.Calculus.ScheduledPointFree
import Hilbert16.CleanRoom.Calculus.ScheduledPointGrowth
import Hilbert16.CleanRoom.Calculus.ScheduledPointLimits
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.Retest.FormalArray
/-! # Uniform estimates on a fixed band at the paid points

A sequence violating a bound at successive numerical levels has
a subsequence read by the common terminal families. The control
of the delay from the working cut is independent of the tolerance.
Source: `03-separation.tex:1335–1354,1409–1427`,
`04-calculus.tex:46–77,540–605`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Filter Set Hilbert16.Blueprint Hilbert16.OwningSymbols Hilbert16.PacketCalculus
  Hilbert16.InversePackets.DatumEstimates Hilbert16.CleanRoom.JointGrowth
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {hm : 0 < m} {D : PacketData C} {S : RoomComplexPathSupply C D}
  {room : Set (ComplexSpace n)} {words : PacketRequest m n k b}
  {c : CoreConfiguration D S room words} {Dc : DerivativeChain C hm} {far : RateThreshold m}
  {G Lf Lc : ℝ} {sign : Bool} {j : Fin m}
  {word : List (ComplexDerivativeSlot (n + k))}

def UniformOnPaid (c : CoreConfiguration D S room words) (far : RateThreshold m)
    (Lf : ℝ) (sign : Bool) (j : Fin m) (cost : c.ι → ℂ → ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ d : ℕ, ∀ i z, InsidePoint c.O far (i, sign, j) z →
    (rateGapLevelThreshold m d).Ready (c.A.test i).path z.re → Lf ≤ familyLead c.A i z →
    PaidSymbolPoint (c.O.family.test i) sign j z → cost i z ≤ η

theorem uniformOnPaid_of_subsequence {cost : c.ι → ℂ → ℝ}
    (read : ∀ i z, PaidSequence c far Lf sign j i z →
      ∀ η : ℝ, 0 < η → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ᶠ q in atTop, cost (i (ψ q)) (z (ψ q)) ≤ η) :
    UniformOnPaid c far Lf sign j cost := by
  intro η positive
  by_contra absent
  push Not at absent
  choose i z inside ready lead paid large using absent
  obtain ⟨ψ, _, good⟩ := read i z ⟨inside, ready, lead, paid⟩ η positive
  obtain ⟨q, hq⟩ := good.exists
  exact (large (ψ q)).not_ge hq

def ordinaryDifference (c : CoreConfiguration D S room words) (sign : Bool) (j : Fin m)
    (word : List (ComplexDerivativeSlot (n + k))) (i : c.ι) (z : ℂ) : ℂ :=
  ((c.O.evaluation i).raw sign ⟨j.castSucc, 0⟩).jet word z -
    complexIndependentJet word (ordinaryCoefficientExtension (C.coefficient true 0).value)
      ((c.O.family.test i).input z)

def freeCost (c : CoreConfiguration D S room words) (sign : Bool) (j : Fin m)
    (word : List (ComplexDerivativeSlot (n + k))) (l : Fin k) (weight : ℝ) (i : c.ι) (z : ℂ) : ℝ :=
  Real.exp (weight * (c.O.family.test i).path.referenceLog (F.freeNode l) z.re) *
    ‖((c.O.evaluation i).raw sign ⟨j.castSucc, 0⟩).jet word z‖

theorem PointComparison.uniformOrdinary (comp : PointComparison c Dc far G Lf)
    {L : ℕ} {U : Set (ComplexSpace n)} (coeffs : ZeroCoefficientJetsOn Dc L U)
    (hL : wordBound c.request' ≤ L) (sub : room ⊆ U)
    (cert : PreparedBoundedJointAlong c Dc (ReadLeaves Dc (wordBound c.request') {((0 : Space m), (0 : ℝ))}
      {((wordBound c.request' : ℝ) + 1) * G + 1}) Lf Lc)
    (hmem : word ∈ c.request'.derivatives) (ordinary : OrdinaryDerivativeWord word)
    (sign : Bool) (j : Fin m) :
    UniformOnPaid c far Lf sign j (fun i z => ‖ordinaryDifference c sign j word i z‖) := by
  apply uniformOnPaid_of_subsequence
  intro i z seq η positive
  obtain ⟨ψ, strict, tends⟩ := comp.ordinary seq coeffs hL sub cert hmem ordinary
  exact ⟨ψ, strict, tends.eventually (eventually_le_nhds positive)⟩

theorem PointComparison.uniformFree (comp : PointComparison c Dc far G Lf)
    {a : ℝ} (ha : 0 < a)
    (cert : PreparedBoundedJointAlong c Dc (ReadLeaves Dc (wordBound c.request') {((0 : Space m), (0 : ℝ))}
      {a + ((wordBound c.request' : ℝ) + 1) * G} ∪ FreeLeaves Dc (wordBound c.request') a) Lf Lc)
    (hmem : word ∈ c.request'.derivatives) {l : Fin k}
    (earliest : EarliestFreeDerivative (F := F) word l) (sign : Bool) (j : Fin m)
    (node : j ≤ F.freeNode l) (weight : ℝ) :
    UniformOnPaid c far Lf sign j (freeCost c sign j word l weight) := by
  apply uniformOnPaid_of_subsequence
  intro i z seq η positive
  obtain ⟨ψ, strict, small⟩ := comp.free seq ha cert hmem earliest node
  exact ⟨ψ, strict, small weight η positive⟩

#print axioms PointComparison.uniformOrdinary
#print axioms PointComparison.uniformFree

end Hilbert16.CleanRoom.Route
