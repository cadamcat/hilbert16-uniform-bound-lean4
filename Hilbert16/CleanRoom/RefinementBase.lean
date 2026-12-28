import Hilbert16.Blueprint.AffineOrdinaryInputs
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.OrdinaryBackgrounds
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AtlasDomains
import Hilbert16.CleanRoom.JointRebuild
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
import Hilbert16.EliminationCharts.PacketRestrictionComposition
import Hilbert16.FlagSequences.ExponentTransport
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-!
# Retesting the starting chart on an enlarged saturated flag

The added bounded coordinates are initially passive. A retest keeps the
old lateral determinations, inserts unused levels before substitution,
and reads the old ordinary germs through the coordinate projection.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.LocalElimination Hilbert16.EliminationCharts Hilbert16.FlagSequences

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField Tag F n b} {A : PacketRegimeWitness P.core}

/-- The selected sequence and the actual independent input laws of a
starting chart. Its frame is fixed before the choice of later tests.
Source: `04-calculus.tex:93–122,141–173,1107–1125`. -/
def FramedAt (K : PacketCore Tag F n b) (B : PacketRegimeWitness K) : Prop :=
  ∃ (C : RealFlagCoordinates F n b) (s : ℕ → ℕ),
    StrictMono s ∧ (∀ q, B.point q = C.reference (s q)) ∧ RootFrame C K ∧
    K.realDomain ⊆ C.domain ∧
    ∀ x ∈ K.realDomain, K.realScaleFunction x = C.scale x ∧
      K.realBackgroundFunction x = C.background (packetOrdinaryInput x)

namespace Refinement

/-- Compare the selected lifts of both signs wherever the old and new
germs coexist. Source: `04-calculus.tex:95–109,1107–1117`. -/
def Lateral {T : Type} {N : ℕ} (π : ComplexSpace N → ComplexSpace (n + k)) (erase : T → Tag)
    (old : Bool → LiftedFunction Tag (n + k)) (new : Bool → LiftedFunction T N) : Prop :=
  ∀ sign t x (u : RepresentativeAt (new sign) t x)
    (v : RepresentativeAt (old sign) (erase t) (π x)),
    (new sign).value u.representative =ᶠ[𝓝 x] ((old sign).value v.representative ∘ π)

variable (S : FlagSaturation (packetOrdinaryFlag P.core A))
  (free : Fin k ↪o Fin S.freeCount)

/-- Projection before any new ordinary substitution. -/
def project {𝕜 : Type} (x : Fin (S.ordinaryCount + S.freeCount) → 𝕜) :
    Fin (n + k) → 𝕜 :=
  Fin.append (fun i => x (Fin.castAdd S.freeCount (S.retainedOrdinary i)))
    (fun j => x (Fin.natAdd S.ordinaryCount (free j)))

def ordinary : Space S.ordinaryCount →L[ℝ] Space n := coordinateSelector S.retainedOrdinary

def point (q : ℕ) : Space (S.ordinaryCount + S.freeCount) :=
  Fin.append (S.flag.ordinary q) (fun j => S.flag.sequence.scale q (S.signature.freeNode j))

/-- The two arrays are read by zero insertion and ordinary projection.
This also states that a nonzero increment in an inserted coordinate
has zero terminal coefficient. Source: `04-calculus.tex:1109–1117,1121–1135`. -/
def Terminal {T : Type} (old : PacketAtlas Tag F n b)
    (new : PacketAtlas T S.signature S.ordinaryCount S.flag.ordinaryLimit) : Prop :=
  (∀ sign (γ : Space m),
    let f := (((old.tree.array sign).coeff (exponentOfCoordinates m γ)) : Germ (𝓝 b) ℂ)
    (((new.tree.array sign).coeff
        (exponentOfCoordinates S.scaleCount (extendScaleCoefficient S.oldNode γ))) :
      Germ (𝓝 S.flag.ordinaryLimit) ℂ) =
        ((Quotient.out f ∘ ordinary S) : Germ (𝓝 S.flag.ordinaryLimit) ℂ)) ∧
  (∀ sign (ν : Space S.scaleCount) j, j ∉ range S.oldNode → ν j ≠ 0 →
    (new.tree.array sign).coeff (exponentOfCoordinates S.scaleCount ν) = 0)

open Classical in
/-- Use the added ordinary backgrounds of this particular
saturation, with the same germs in both signs. The free slots keep
their independent logarithms. Source: `02-flags.tex:120–130,159–188`,
`05-elimination.tex:138–155`. -/
def Added {T : Type} (K : PacketCore T S.signature S.ordinaryCount S.flag.ordinaryLimit) : Prop :=
  ∀ i, i ∉ range S.oldNode → i ∉ range S.signature.freeNode →
    ∃ (g : Space S.ordinaryCount → ℝ) (hg : AnalyticAt ℝ g S.flag.ordinaryLimit)
      (U : Set (Space S.ordinaryCount)),
      IsOpen U ∧ S.flag.ordinaryLimit ∈ U ∧
      (∀ y ∈ S.flag.chart, packetOrdinaryInput (n := S.ordinaryCount) (k := S.scaleCount) y ∈ U →
        S.flag.backgroundValue i y = g (packetOrdinaryInput y)) ∧
      (∀ x ∈ K.realDomain, K.realBackgroundFunction x i = g (packetOrdinaryInput x)) ∧
      ∀ sign ν, ((K.backgroundAtlas i).tree.array sign).coeff ν =
        if ν = 0 then realCoefficientGerm g hg else 0

/-- At the reference free inputs the inserted variables have
a common open ball with the original free entries fixed.
Source: `04-calculus.tex:1121–1125`, `05-elimination.tex:84–98,495–506,
593–605,636–673`. -/
def slice (W : Set (Space S.freeCount)) : Prop :=
  ∀ᶠ q in atTop,
    let ref := fun j => S.flag.sequence.scale q (S.signature.freeNode j)
    ∀ x : Space S.freeCount, dist x ref < 1 →
      (∀ j, x (free j) = ref (free j)) → x ∈ W

end Refinement

end Hilbert16.CleanRoom
