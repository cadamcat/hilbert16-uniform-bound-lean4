import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.Context
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.OrdinaryAnalyticCore
import Hilbert16.CleanRoom.Calculus.OrdinaryAnalyticRule
import Hilbert16.CleanRoom.Calculus.SweptListRule
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawCoordinateRule
import Hilbert16.CleanRoom.Tools.JointLawGrowthMonomial
import Hilbert16.CleanRoom.Tools.JointLawListRule
import Hilbert16.CleanRoom.Tools.JointLawListRuleAnswers
import Hilbert16.CleanRoom.Tools.JointLawMonomialRule
import Hilbert16.CleanRoom.Tools.JointLawOperandMap
import Hilbert16.CleanRoom.Tools.JointLawPolynomialRule
import Hilbert16.CleanRoom.WeightedCurves.SweptListAnswers
import Hilbert16.CleanRoom.WeightedCurves.SweptListedLaw
import Hilbert16.FramePolynomial.Atom
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.GrowthTransport
/-! # The swept list laws for the operations of a finite recipe -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.FramePolynomial

variable {Tag : Type} {m n k v s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {Y : Fin v → FrameAtom C} {Z : FrameAtom C}

/-- An append with a list rule preserves the selected swept answers
while the finite list law is extended on its original chart.
Source: `03-separation.tex:91–112,149–172` and
`04-calculus.tex:95–127,185–241`. -/
theorem SweptListedLaw.appendRule (law : SweptListedLaw C Y)
    (append : ∀ {V : ServedChart C} {near : Set (ComplexSpace n)} {order : ℕ},
      FiniteListLaw V near order Y → FiniteListLaw V near order (Fin.snoc Y Z))
    (rule : ∀ (V : ServedChart C) (G : Fin v → PacketRequest m n k b → ℝ),
      (∀ e P Q, P.SameGrowthShape Q → G e P = G e Q) →
      ∃ g : PacketRequest m n k b → ℝ,
        (∀ P Q, P.SameGrowthShape Q → g P = g Q) ∧ Nonempty (ListRule V Y G Z g)) :
    SweptListedLaw C (Fin.snoc Y Z) := by
  obtain ⟨V, near, order, finite, one, regime, ⟨c, context⟩, G, shape, answers, short⟩ := law
  obtain ⟨g, shapeNew, ⟨next⟩⟩ := rule V G shape
  have same : Fin.snoc Y Z = fun e => extendedList Y Z (finSuccEquivLast e) := by
    funext e
    induction e using Fin.lastCases with
    | last => rw [Fin.snoc_last, finSuccEquivLast_last]; rfl
    | cast i => rw [Fin.snoc_castSucc, finSuccEquivLast_castSucc]; rfl
  have retained : (Fin.snoc (α := fun _ => FrameAtom C) Y Z (Fin.castSucc c)).core = C := by
    rwa [Fin.snoc_castSucc]
  have finiteNew := append finite
  rw [same] at retained finiteNew ⊢
  refine ⟨V, near, order, finiteNew, one, regime, ⟨c.castSucc, retained⟩,
    fun e => extendedGrowth G g (finSuccEquivLast e), ?_,
    next.extend answers finSuccEquivLast finSuccEquivLast.injective,
    next.extend_shortWindows answers short finSuccEquivLast finSuccEquivLast.injective⟩
  intro e P Q agrees
  have inherits : ∀ option, extendedGrowth G g option P = extendedGrowth G g option Q
    | none => shapeNew P Q agrees
    | some i => shape i P Q agrees
  exact inherits (finSuccEquivLast e)

/-- Appending the actual polynomial keeps the sweeps of the selected
operands, also when the input indices repeat. -/
theorem SweptListedLaw.polynomial (law : SweptListedLaw C Y) (X : PacketTuple C s)
    (p : PacketPolynomial s) (c : Fin v) (context : (Y c).core = C)
    (input : Fin s → Fin v) (selected : ∀ i, (Y (input i)).core = X.core i) :
    SweptListedLaw C (Fin.snoc Y (framePolyAtom X p)) :=
  law.appendRule (fun finite => finite.polynomial X p c context input selected)
    fun _ G shape => ⟨_,
      fun _ _ agrees => framePolyGrowthBound_sameShape X p _ (fun i => shape (input i)) _ (shape c) agrees,
      ⟨polynomialRule X p c context input selected G⟩⟩

/-- A recipe coordinate uses the actual frame member and its sweeps. -/
theorem SweptListedLaw.coordinate (P : RealPacketField Tag F n b)
    {Y : Fin v → FrameAtom P.core} (law : SweptListedLaw P.core Y)
    (c : Fin v) (context : (Y c).core = P.core) (j : Fin n) :
    SweptListedLaw P.core (Fin.snoc Y (coordinateAtom P j)) :=
  law.appendRule (fun finite => finite.coordinate P c context j) fun _ G shape => by
    let map : OperandMap (Y c) (coordinateAtom P j) :=
      (atom_eq_context (Y c) context).symm ▸ coordinateOperandMap P j
    exact ⟨_, map.growth_sameShape (shape c), ⟨map.rule G (shape c)⟩⟩

/-- A monomial in the scales of a selected member keeps the sweeps of
the original list. -/
theorem SweptListedLaw.monomial (law : SweptListedLaw C Y) (c : Fin v) (γ : Space m) :
    SweptListedLaw C (Fin.snoc Y (monomialAtom (Y c) γ)) :=
  law.appendRule (fun finite => finite.monomial c γ) fun _ G shape => by
    let map := monomialOperandMap (Y c) γ
    exact ⟨_, map.growth_sameShape (shape c), ⟨map.rule G (shape c)⟩⟩

/-- The ordinary analytic leaf is appended using its literal finite
domain and the sweeps of the frame member. -/
theorem SweptListedLaw.ordinaryAnalytic (law : SweptListedLaw C Y)
    (c : Fin v) (context : (Y c).core = C) (L : OrdinaryAnalytic.Datum n b)
    (inside : ∀ x ∈ C.realDomain, (fun i => (x (Fin.castAdd k i) : ℂ)) ∈ L.domain) :
    SweptListedLaw C (Fin.snoc Y (L.atom C inside)) :=
  law.appendRule (fun finite => L.finiteListLaw finite c context inside) fun _ G shape => by
    let map : OperandMap (Y c) (L.atom C inside) :=
      (atom_eq_context (Y c) context).symm ▸ L.operandMap C inside
    exact ⟨_, map.growth_sameShape (shape c), ⟨map.rule G (shape c)⟩⟩

#print axioms SweptListedLaw.appendRule
#print axioms SweptListedLaw.polynomial
#print axioms SweptListedLaw.coordinate
#print axioms SweptListedLaw.monomial
#print axioms SweptListedLaw.ordinaryAnalytic

end Hilbert16.CleanRoom.JointGrowth
