import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.JointRebuild
import Hilbert16.CleanRoom.PrimitiveTable
import Hilbert16.CleanRoom.RetainedOrder
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.FlagSequences.ExponentTransport
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Relative comparison of two already tested primitive charts

The original test of a root expression retains its full primitive
rebuilding. When two such tests are compared, their actual
independent inputs are read on the common admitted real room,
along the selected references of the two charts. The intervening
passive insertions transport the signed terminal arrays.
Source: `04-calculus.tex:1107–1137`, `11-counting.tex:881–894`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Joint

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.LocalElimination Hilbert16.FlagSequences Hilbert16.OneRateLayers
open scoped Topology

variable {Tag T : Type} {m n k M N L : ℕ} {F : FlagSignature m k} {b : Space n}
  {F' : FlagSignature M L} {b' : Space N} {C : RealFlagCoordinates F n b}

/-- The exact zero insertion and ordinary pullback of both signed
arrays of one passive occurrence. -/
def PassiveOccurrenceArrays (node : Fin m ↪o Fin M) (ord : Fin n ↪ Fin N)
    (Q : PacketCore Tag F n b) (Z : PacketCore T F' N b') : Prop :=
  (∀ sign ν,
    ((Z.tree.array sign).coeff (raiseExponent node ν) : Germ (𝓝 b') ℂ) =
      ((Quotient.out ((Q.tree.array sign).coeff ν).val ∘
        (fun t : Space N => t ∘ ord)) : Germ (𝓝 b') ℂ)) ∧
  ∀ sign ν, ν ∉ range (raiseExponent node) → (Z.tree.array sign).coeff ν = 0

/-- The part of a finer real room whose projected coordinates are
admitted on the intermediate primitive chart. -/
def relativeRoom (C : RealFlagCoordinates F n b) (U : Set (Space (N+L)))
    (π : Space (N+L) → Space (n+k)) : Set (Space (N+L)) :=
  U ∩ π ⁻¹' C.domain

/-- The admitted common real comparison, on selected reference clocks
of the two charts. It compares argument values on that very room. -/
structure RelativeRealRead {β : Type} (C : RealFlagCoordinates F n b) (D : RealFlagCoordinates F' N b')
    (U : Set (Space (N+L))) (π : Space (N+L) → Space (n+k)) (oldClock newClock : ℕ → ℕ)
    (f : Space (n+k) → β) (g : Space (N+L) → β) : Prop where
  inside : U ⊆ D.domain
  room_open : IsOpen (relativeRoom C U π)
  old_strict : StrictMono oldClock
  new_strict : StrictMono newClock
  references : ∀ᶠ q in atTop, D.reference (newClock q) ∈ relativeRoom C U π
  near : Tendsto (fun q => dist (π (D.reference (newClock q))) (C.reference (oldClock q))) atTop (𝓝 0)
  arguments : EqOn g (f ∘ π) (relativeRoom C U π)

/-- The selected reference sequences have a common real room for
this occurrence. Its primitive arguments are identical throughout
that room and its two terminal arrays are the passive extraction
of the actual previous occurrence. -/
structure RelativePrimitiveRead {a : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
    {D : RealFlagCoordinates F' N b'} (A : PrimitiveFlagMap model C) (A' : PrimitiveFlagMap model D)
    (node : Fin m ↪o Fin M) (free : Fin k ↪o Fin L) (ord : Fin n ↪ Fin N)
    (π : Space (N+L) → Space (n+k)) (oldClock newClock : ℕ → ℕ)
    (Q : PacketCore Tag F n b) (Z : PacketCore T F' N b') : Prop
    extends RelativeRealRead C D Z.realDomain π oldClock newClock A.arguments A'.arguments where
  projection : ∀ x, π x = Fin.append (fun j => x (Fin.castAdd L (ord j)))
    (fun j => x (Fin.natAdd N (free j)))
  free_preserved : ∀ i, node (F.freeNode i) = F'.freeNode (free i)
  base : b' ∘ ord = b
  arrays : PassiveOccurrenceArrays node ord Q Z

open RootExpression

variable (D : RealFlagCoordinates F' N b') (node : Fin m ↪o Fin M)
  (free : Fin k ↪o Fin L) (ord : Fin n ↪ Fin N) (π : Space (N+L) → Space (n+k))
  (oldClock newClock : ℕ → ℕ)

/-- Compare the two actual occurrence trees on the relative flag.
The original table and both realized operands remain fixed at each
primitive. The real argument identity uses the common chart room;
all polynomial and analytic recipes retain their exact syntax. -/
def relativeRebuild : (f : RootExpression C) → (Q : PacketCore Tag F n b) →
    Occurrences Tag f → PacketCore T F' N b' → Presented T D → Prop
  | .primitive model input word, Q, w, Z, result =>
      ∃ (input' : PrimitiveFlagMap model D) (w' : PrimitiveOccurrence model input' word),
        result = ⟨.primitive model input' word, w'⟩ ∧ w'.table = w.table ∧ RootFrame D Z ∧
        PrimitiveOccurrence.Realizes w Q ∧ w'.Realizes Z ∧
        RelativePrimitiveRead input input' node free ord π oldClock newClock Q Z
  | .coordinate i, _, _, Z, result =>
      result.1 = .coordinate (ord i) ∧ ordinary (fun t => t (ord i)) (fun z => z (ord i))
        ((ContinuousLinearMap.proj (ord i) : Space N →L[ℝ] ℝ).analyticAt b') Z
  | .analytic g G U _ _ _ _ _, _, _, Z, result =>
      (match result.1 with
       | .analytic g' G' U' .. =>
         g' = (fun t => g (t ∘ ord)) ∧ G' = (fun z => G (z ∘ ord)) ∧
         U' = (fun z => z ∘ ord) ⁻¹' U
       | _ => False) ∧
      ∃ hg : AnalyticAt ℝ (fun t : Space N => g (t ∘ ord)) b',
        ordinary (fun t => g (t ∘ ord)) (fun z => G (z ∘ ord)) hg Z ∧
        ∀ r x, x ∈ Z.central.domain r → (fun i => x (Fin.castAdd L (ord i))) ∈ U
  | .monomial γ, _, _, Z, result =>
      result.1 = .monomial (extendScaleCoefficient node γ) ∧ displayed (extendScaleCoefficient node γ) Z
  | .polynomial (s := s) p fs, _, w, Z, result =>
      ∃ (Y : Fin s → PacketCore T F' N b') (gs : Fin s → RootExpression D)
        (children : ∀ i, Occurrences T (gs i)),
        result = ⟨.polynomial p gs, ⟨Y,children⟩⟩ ∧ joint p Y Z ∧ together p Y Z ∧
        ∀ i, relativeRebuild (fs i) (w.1 i) (w.2 i) (Y i) ⟨gs i,children i⟩

#print axioms PassiveOccurrenceArrays
#print axioms RelativeRealRead
#print axioms RelativePrimitiveRead
#print axioms relativeRebuild

end Hilbert16.CleanRoom.Joint
