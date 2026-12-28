import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.JointRebuild
import Hilbert16.CleanRoom.RefinementBase
import Hilbert16.CleanRoom.RetestSelection
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
/-! # The prescribed extension of one fixed occurrence tree -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Joint

open Set Filter
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.OneRateLayers Hilbert16.LocalElimination Hilbert16.EliminationCharts Hilbert16.FlagSequences

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField Tag F n b} {A : PacketRegimeWitness P.core}
  {C : RealFlagCoordinates F n b}
  (flag : Tag = FlagLift F) (e : Presented Tag C)
  (S : FlagSaturation (packetOrdinaryFlag P.core A))
  (free : Fin k ↪o Fin S.freeCount)

open Refinement

/-- Use the fixed initial expression, carry its entire operand tree
to this extension and check both signs at the actual requested
determinations. The new chart frame is the one at the retained
reference inputs. Source: `04-calculus.tex:1107–1144`,
`05-elimination.tex:1038–1051`, `11-counting.tex:881–894`. -/
def Rebuilt {T : Type} (erase : Fin (m+1) → T → Tag)
    {K : PacketCore T S.signature S.ordinaryCount S.flag.ordinaryLimit}
    (B : PacketRegimeWitness K) : Prop :=
  ∃ (D : RealFlagCoordinates S.signature S.ordinaryCount S.flag.ordinaryLimit)
    (s : ℕ → ℕ),
    StrictMono s ∧ (∀ q, B.point q = D.reference (s q)) ∧ RootFrame D K ∧
    K.realDomain ⊆ D.domain ∧
    (∀ x ∈ K.realDomain, K.realScaleFunction x = D.scale x ∧
      K.realBackgroundFunction x = D.background (packetOrdinaryInput x)) ∧
    MatchedRooms S.oldNode B ∧
    ∃ result : Presented T D, RealizesAt result.1 result.2 K ∧
      Joint.rebuild D S.oldNode free S.retainedOrdinary (project S free)
        (project S free) (fun l u => cast flag (erase l u))
        e.1 P.core e.2 K result

/-- Retest data on the starting chart. The flag saturation retains
dependent status, triangular rows and the old ordinary coordinates.
New inputs are passive and the old scalar is read on a common real
room. Both signed terminal arrays, of the scalar and of each old
background, are the pullbacks of the old ones. The refined packet has the
uniform laws on its own datum, and its unused bands contribute identity
transitions. Reads at intermediate bands are not compared.
Source: `04-calculus.tex:90–127,1107–1144`, `05-elimination.tex:35–39,1038–1051`. -/
def Test {T : Type} (erase : Fin (m+1) → T → Tag)
    (K : PacketCore T S.signature S.ordinaryCount S.flag.ordinaryLimit) : Prop :=
  let X := P
  (∀ i, S.oldNode (F.freeNode i) = S.signature.freeNode (free i)) ∧
  ordinary S S.flag.ordinaryLimit = b ∧
  (∀ x ∈ K.realDomain, project S free x ∈ X.core.realDomain ∧
    erase 0 (K.realLift x) = X.core.realLift (project S free x) ∧
    K.realFunction x = (X.value (project S free x) : ℂ) ∧
    ∀ i, K.realScaleFunction x (S.oldNode i) = X.scale (project S free x) i ∧
      K.realBackgroundFunction x (S.oldNode i) =
        X.core.realBackgroundFunction (project S free x) i) ∧
  (Terminal S X.core.toPacketAtlas K.toPacketAtlas ∧ Added S K) ∧
  (∀ i, Terminal S (X.core.backgroundAtlas i) (K.backgroundAtlas (S.oldNode i))) ∧
  K.tree.array.IsPositive ∧ slice S free K.freeDomain ∧
  ∃ (N : ℕ) (B : PacketRegimeWitness K),
    (∀ q, B.point q = point S (q + N)) ∧
    (∀ q, B.flag.scale q = S.flag.sequence.scale (q + N)) ∧
    (∀ q, project S free (B.point q) = A.point (S.subsequence (q + N))) ∧
    Joint.Rebuilt flag e S free erase B

/-- The scalar and its datum are selected together on the refined flag. -/
def Tested : Type 1 :=
  (T : Type) × (erase : Fin (m+1) → T → Tag) ×
    {K : PacketCore T S.signature S.ordinaryCount S.flag.ordinaryLimit // Joint.Test flag e S free erase K}

#print axioms Rebuilt
#print axioms Test
#print axioms Tested

end Hilbert16.CleanRoom.Joint
