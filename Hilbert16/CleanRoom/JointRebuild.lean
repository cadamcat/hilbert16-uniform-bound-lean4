import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.Eval
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.UniformForwardData
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.PrimitiveProjection
import Hilbert16.CleanRoom.PrimitiveTable
import Hilbert16.CleanRoom.RetestSelection
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.FlagSequences.ExponentTransport
/-! # Rebuild the selected occurrence tree on the extended chart -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Joint

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.LocalElimination Hilbert16.FlagSequences Hilbert16.OneRateLayers

variable {Tag T : Type} {m n k M N L : ℕ} {F : FlagSignature m k} {b : Space n}
  {F' : FlagSignature M L} {b' : Space N} {C : RealFlagCoordinates F n b}
  {P : RealPacketField Tag F n b} {A : PacketRegimeWitness P.core}

/-- The operands of a polynomial on the expanded chart have a
simultaneous representative of the required sign and determination
where the polynomial is evaluated. Source: `04-calculus.tex:95–122,245–313`. -/
def together {s : ℕ} (p : PacketPolynomial s) (Y : Fin s → PacketCore T F' N b')
    (Q : PacketCore T F' N b') : Prop :=
  ∀ sign u x (v : RepresentativeAt (Q.raw sign (PacketLabel.root M)) u x),
    ∃ r : ∀ i, RepresentativeAt ((Y i).raw sign (PacketLabel.root M)) u x,
      (Q.raw sign (PacketLabel.root M)).value v.representative =ᶠ[𝓝 x]
        fun y => p.eval fun i => ((Y i).raw sign (PacketLabel.root M)).value (r i).representative y

open RootExpression

variable (D : RealFlagCoordinates F' N b') (node : Fin m ↪o Fin M)
  (free : Fin k ↪o Fin L) (ord : Fin n ↪ Fin N) (π : Space (N + L) → Space (n + k))

/-- The original occurrence fixes its chart packet and the two domains of its cut. The refined packet supplies
the matched rooms on its own forward datum.
Source: `04-calculus.tex:93–109,1107–1144`, `11-counting.tex:881–894`. -/
def PrimitiveOccurrence.MatchedRooms {a : ℕ} {κ : ScalarKernel a} {model : PrimitiveCertificate κ}
    {input : PrimitiveFlagMap model C} {word : List (Fin a)} (o : PrimitiveOccurrence model input word)
    (Z : PacketCore T F' N b') :
    Set (FlagChartExtension C × Set (Space k) × PacketCore (FlagLift F) F n b) :=
  {old | old = o.selection ∧ ∃ B : PacketRegimeWitness Z, Refinement.MatchedRooms node B}

/-- All primitive tables are retained. The occurrences on the
target chart are the ones used by the target polynomial, including
at intermediate nodes. Source: `04-calculus.tex:1107–1144`,
`05-elimination.tex:1038–1051`, `11-counting.tex:881–894`. -/
def rebuild (_proj : ComplexSpace (N + L) → ComplexSpace (n + k))
    (_erase : Fin (m+1) → T → FlagLift F) : (f : RootExpression C) → (Q : PacketCore Tag F n b) →
    Occurrences Tag f → PacketCore T F' N b' → Presented T D → Prop
  | .primitive model input word, Q, w, Z, result =>
      ∃ (_ : PrimitiveOccurrence.Realizes w Q)
        (input' : PrimitiveFlagMap model D) (law : UniformDatumLaw Z) (w' : PrimitiveOccurrence model input' word),
        result = ⟨.primitive model input' word, w'⟩ ∧ w'.table = w.table ∧ RootFrame D Z ∧
        Z.realDomain ⊆ D.domain ∧
        (MapsTo π Z.realDomain C.domain ∧ EqOn input'.arguments (input.arguments ∘ π) D.domain) ∧
        w'.Realizes Z ∧
        PrimitiveProjection.Possible input input' node free ord π law ∧
        w.selection ∈ w.MatchedRooms node Z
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
        ∀ i, rebuild _proj _erase (fs i) (w.1 i) (w.2 i) (Y i) ⟨gs i,children i⟩ ∧
          ∀ x ∈ (Y i).realDomain, (Y i).realFunction x = ((fs i).eval (π x) : ℂ)

#print axioms PrimitiveOccurrence.MatchedRooms
#print axioms rebuild

end Hilbert16.CleanRoom.Joint
