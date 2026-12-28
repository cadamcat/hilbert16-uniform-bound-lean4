import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FrameOverlay
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.Tools.JointLawGrowthMonomial
import Hilbert16.CleanRoom.Tools.JointLawOperationAdmission
import Hilbert16.CleanRoom.Tools.JointLawOperationAppend
import Hilbert16.CleanRoom.Tools.JointLawOperationFrame
import Hilbert16.CleanRoom.Tools.JointLawOperationPlans
import Hilbert16.CleanRoom.Tools.JointLawOverlayAdmission
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.FramePolynomial.Atom
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.GrowthTransport
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.Request
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
/-! # Polynomial and monomial laws on an accumulated list -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.FramePolynomial Hilbert16.PacketCalculus

variable {Tag : Type} {m n k s t : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {Y : Fin t → FrameAtom C} {Z : FrameAtom C}

/-- The context and every polynomial operand already occur in the joint list. -/
def PolynomialLaw : Prop :=
  ∀ {Tag : Type} {m n k s t : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} (Y : Fin t → FrameAtom C) (X : PacketTuple C s)
    (p : PacketPolynomial s) (context : Fin t) (isContext : (Y context).core = C)
    (input : Fin s → Fin t) (isInput : ∀ i, (Y (input i)).core = X.core i),
    JointLaw C Y → JointLaw C (Fin.snoc Y (framePolyAtom X p))

/-- The selected member supplies the monomial's background atlas and its scale factors. -/
def MonomialLaw : Prop :=
  ∀ {Tag : Type} {m n k t : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} (Y : Fin t → FrameAtom C) (member : Fin t) (γ : Space m),
    JointLaw C Y → JointLaw C (Fin.snoc Y (monomialAtom (Y member) γ))

/-- Choose the finite output demand and its prepared source together with the
common plan. The overlay uses the chosen source's controls on the output
demand. The final member requests are those of the common plan.
Source: 03-separation.tex:132–172,187–205; 04-calculus.tex:291–354,407–429. -/
structure PreparedAppendRequest (D : DatumFamily Y) (out : PacketData Z.core)
    (sourceDemand : PacketRequest m n k b → PacketRequest m n k b)
    (R : PacketRequest m n k b) where
  demand : PacketRequest m n k b
  source : UnmarkedRequestSelection D (sourceDemand demand)
  plan : JointRequestPlan (appendDatums D out) R
  working_eq : plan.working = demand.frameOverlay source.working

/-- The output datum fixes the growth for all of its prepared requests. -/
structure PreparedAppendDatum (D : DatumFamily Y) (Z : FrameAtom C)
    (sourceDemand : PacketRequest m n k b → PacketRequest m n k b)
    (growth : PacketRequest m n k b → ℝ) where
  data : PacketData Z.core
  receipts : DatumReceipts data
  growth_eq : data.uniform_forward_anchors.growthBound = growth
  prepare : ∀ R, PreparedAppendRequest D data sourceDemand R

theorem PreparedAppendDatum.jointLaw {D : DatumFamily Y}
    {sourceDemand : PacketRequest m n k b → PacketRequest m n k b}
    {growth : PacketRequest m n k b → ℝ} (out : PreparedAppendDatum D Z sourceDemand growth)
    (receipts : ∀ e, DatumReceipts (D e)) (respond : ∀ R,
      PaysFiniteRequest R (out.prepare R).plan.working ∧ (out.prepare R).plan.Responds) :
    JointLaw C (Fin.snoc Y Z) :=
  JointLaw.of_plans (appendDatums D out.data) (appendDatums_receipts D out.data receipts out.receipts)
    (fun R => ⟨(out.prepare R).plan, respond R⟩)

abbrev polynomialGrowth (X : PacketTuple C s) (p : PacketPolynomial s) (D : DatumFamily Y)
    (context : Fin t) (input : Fin s → Fin t) :=
  framePolyGrowthBound X p (datumGrowth D ∘ input) (datumGrowth D context)

variable (X : PacketTuple C s) (p : PacketPolynomial s) (D : DatumFamily Y)
  (context : Fin t) (input : Fin s → Fin t)

abbrev PolynomialRequestPreparation (out : PacketData (framePolyAtom X p).core)
    (R : PacketRequest m n k b) :=
  PreparedAppendRequest D out
    (frameJointRequest X p (datumGrowth D ∘ input) (datumGrowth D context)) R

/-- The source covers the output demand before either is read on a family.
Source: 04-calculus.tex:291–307,417–429. -/
theorem PolynomialRequestPreparation.demand_refines_source
    {out : PacketData (framePolyAtom X p).core} {R : PacketRequest m n k b}
    (P : PolynomialRequestPreparation X p D context input out R) :
    P.demand.Refines P.source.working :=
  ((polyTransitionClosure_refines X p P.demand).trans
    ((polyOrdinarySourceRequest_refines X p (polyTransitionClosure X p P.demand)).trans
      (frameJointRequest_refines_source X p (datumGrowth D ∘ input) (datumGrowth D context)
        P.demand))).trans P.source.refines

abbrev PreparedPolynomialDatum :=
  PreparedAppendDatum D (framePolyAtom X p)
    (frameJointRequest X p (datumGrowth D ∘ input) (datumGrowth D context))
    (polynomialGrowth X p D context input)

/-- The polynomial datum and its continuation at the growth of the selected
inputs. Its receipts refer to a single plan and availability.
Source: 03-separation.tex:91–112,1211–1287; 04-calculus.tex:95–127,223–241,291–313. -/
def PolynomialDatumProduction : Prop :=
  ∀ {Tag : Type} {m n k s t : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {Y : Fin t → FrameAtom C} (X : PacketTuple C s)
    (p : PacketPolynomial s) (context : Fin t) (_isContext : (Y context).core = C)
    (input : Fin s → Fin t) (_isInput : ∀ i, (Y (input i)).core = X.core i)
    (D : DatumFamily Y) (_receipts : ∀ e, DatumReceipts (D e))
    (_old : ∀ R, Nonempty (RequestSelection D R)),
    ∃ out : PacketData (framePolyAtom X p).core,
      DatumReceipts out ∧ out.uniform_forward_anchors.growthBound = polynomialGrowth X p D context input

/-- Select the datum and its per-request source and member plans before the
controlled family is given. -/
def PolynomialConstruction : Prop :=
  ∀ {Tag : Type} {m n k s t : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {Y : Fin t → FrameAtom C} (X : PacketTuple C s)
    (p : PacketPolynomial s) (context : Fin t) (isContext : (Y context).core = C)
    (input : Fin s → Fin t) (isInput : ∀ i, (Y (input i)).core = X.core i)
    (D : DatumFamily Y) (receipts : ∀ e, DatumReceipts (D e))
    (old : ∀ R, Nonempty (RequestSelection D R)),
    ∃ out : PreparedPolynomialDatum X p D context input,
      ∀ R, PaysFiniteRequest R (out.prepare R).plan.working ∧ (out.prepare R).plan.Responds

theorem polynomialLaw_of_construction (build : PolynomialConstruction) : PolynomialLaw := by
  intro Tag m n k s t F b C Y X p context isContext input isInput old
  obtain ⟨D, receipts, plans⟩ := old.select
  obtain ⟨out, respond⟩ := build X p context isContext input isInput D receipts plans
  exact out.jointLaw receipts respond

theorem PolynomialConstruction.datumProduction (build : PolynomialConstruction) :
    PolynomialDatumProduction := by
  intro Tag m n k s t F b C Y X p context isContext input isInput D receipts old
  obtain ⟨out, _⟩ := build X p context isContext input isInput D receipts old
  exact ⟨out.data, out.receipts, out.growth_eq⟩

abbrev monomialGrowth (D : DatumFamily Y) (member : Fin t) (γ : Space m) :=
  let M := monomialMap (Y member) γ
  fun R => M.growthTransport R (datumGrowth D member
    (Hilbert16.ExponentialMonomial.displayedFactorDemand (Y member).core γ R))

abbrev PreparedMonomialDatum (D : DatumFamily Y) (member : Fin t) (γ : Space m) :=
  PreparedAppendDatum D (monomialAtom (Y member) γ) (monomialSource D member γ)
    (monomialGrowth D member γ)

/-- Select the monomial datum at its factor growth and choose the prepared
source and member requests before admitting each family.
Source: 04-calculus.tex:223–241,315–354. -/
def MonomialConstruction : Prop :=
  ∀ {Tag : Type} {m n k t : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {Y : Fin t → FrameAtom C} (member : Fin t) (γ : Space m)
    (D : DatumFamily Y) (_receipts : ∀ e, DatumReceipts (D e))
    (_old : ∀ R, Nonempty (RequestSelection D R)),
    ∃ out : PreparedMonomialDatum D member γ,
      ∀ R, PaysFiniteRequest R (out.prepare R).plan.working ∧ (out.prepare R).plan.Responds

theorem monomialLaw_of_construction (build : MonomialConstruction) : MonomialLaw := by
  intro Tag m n k t F b C Y member γ old
  obtain ⟨D, receipts, plans⟩ := old.select
  obtain ⟨out, respond⟩ := build member γ D receipts plans
  exact out.jointLaw receipts respond

#print axioms polynomialLaw_of_construction
#print axioms PolynomialConstruction.datumProduction
#print axioms PolynomialRequestPreparation.demand_refines_source
#print axioms JointResponse.prepared_frame
#print axioms monomialLaw_of_construction

end Hilbert16.CleanRoom.JointGrowth
