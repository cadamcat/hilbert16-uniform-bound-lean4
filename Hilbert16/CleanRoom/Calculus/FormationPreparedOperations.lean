import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.Context
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.DerivativeGerms
import Hilbert16.CleanRoom.Calculus.DerivativeKeptEstimates
import Hilbert16.CleanRoom.Calculus.DerivativeListRule
import Hilbert16.CleanRoom.Calculus.DerivativeMember
import Hilbert16.CleanRoom.Calculus.FormationPreparedList
import Hilbert16.CleanRoom.Calculus.FormationPreparedRecordReplay
import Hilbert16.CleanRoom.Calculus.MarkReads
import Hilbert16.CleanRoom.Calculus.MarkedContinuation
import Hilbert16.CleanRoom.Calculus.PrunedMembers
import Hilbert16.CleanRoom.Calculus.RetainedSymbolGerms
import Hilbert16.CleanRoom.Calculus.RetainedSymbolMarks
import Hilbert16.CleanRoom.Calculus.ZeroPrefixPruned
import Hilbert16.CleanRoom.ListedLawDefs.MarkReads
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Operations
import Hilbert16.CleanRoom.Tools.JointLawCoordinateAllPlanCoherence
import Hilbert16.CleanRoom.Tools.JointLawCoordinateRule
import Hilbert16.CleanRoom.Tools.JointLawGrowthMonomial
import Hilbert16.CleanRoom.Tools.JointLawListRuleAnswers
import Hilbert16.CleanRoom.Tools.JointLawMarkGerms
import Hilbert16.CleanRoom.Tools.JointLawMonomialRule
import Hilbert16.CleanRoom.Tools.JointLawOperandMap
import Hilbert16.CleanRoom.Tools.JointLawPolynomialRule
import Hilbert16.CleanRoom.Tools.JointLawTerminalMarks
import Hilbert16.FramePolynomial.Atom
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.GrowthTransport
import Hilbert16.IndependentDerivatives.Construction
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
import Hilbert16.PacketCalculus.ArithmeticCore
/-! # Coordinate, derivative and polynomial formation on reserved lists -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.FramePolynomial
open Hilbert16.OrdinaryPacketPackages Hilbert16.ExponentialMonomial Hilbert16.PacketCalculus
open Hilbert16.IndependentDerivatives Hilbert16.OwningSymbols
open private scaleCoeffs scaleReps from Hilbert16.CleanRoom.Tools.JointLawMonomialRule

variable {Tag : Type} {m n k v s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {Y : Fin v → FrameAtom C}
  {G : Fin v → PacketRequest m n k b → ℝ}
  {LaterAsk : PacketRequest m n k b → PacketRequest m n k b → Prop}
  {near : ℕ → Set (ComplexSpace n)} {order : ℕ}

/-- The selected frame occurrence supplies an ordinary coordinate on the
same chart. Source: `04-calculus.tex:185–205,223–241,409–429`. -/
theorem PreparedFiniteListLaw.coordinateFormation (P : RealPacketField Tag F n b)
    {V : ServedChart P.core} {Y : Fin v → FrameAtom P.core}
    (law : PreparedFiniteListLaw LaterAsk V near order Y) (S : PreparedListAnswers V Y G LaterAsk)
    (short : S.ShortWindows) (shape : ∀ e Q Q', Q.SameGrowthShape Q' → G e Q = G e Q')
    (x : Fin v) (own : (Y x).core = P.core) (j : Fin n)
    (pulls : let map : OperandMap (Y x) (coordinateAtom P j) :=
        (atom_eq_context (Y x) own).symm ▸ coordinateOperandMap P j
      FormationPulls (map.rule G (shape x)) S) :
    PreparedFiniteListLaw LaterAsk V near order (Fin.snoc (α := fun _ => FrameAtom P.core) Y (coordinateAtom P j)) := by
  let map : OperandMap (Y x) (coordinateAtom P j) := (atom_eq_context (Y x) own).symm ▸ coordinateOperandMap P j
  have marks : TerminalMarksFree P.core.toPacketAtlas := own ▸ law.marks x
  refine law.appendFormation S short (map.rule G (shape x)) pulls shape (map.growth_sameShape (shape x))
    (fun sign ν r t => ?_) (fun sign l t t' y _ h => coordinate_sameGerms P j (own ▸ h x))
    (fun plan => ?_) subset_rfl (zeroPrefixPruned_of_branches fun _ _ => Set.mem_singleton 0)
  · obtain ⟨r', mark, domain, _⟩ := marks sign ν r t
    exact ⟨r', mark, domain, rfl⟩
  · have old := law.coherent x
    rw [own] at old
    exact coordinateCoherence_of_allPlans P j order old plan

/-- Append one independent derivative, given its retained tail and the
chosen symbols' domain receipts. The slot can be ordinary or free.
Source: `04-calculus.tex:191–205,291–313,409–429,504–534`. -/
theorem PreparedFiniteListLaw.derivativeFormation (law : PreparedFiniteListLaw LaterAsk V near order Y)
    (S : PreparedListAnswers V Y G LaterAsk) (short : S.ShortWindows)
    (shape : ∀ e Q Q', Q.SameGrowthShape Q' → G e Q = G e Q')
    (x : Fin v) (datum : Hilbert16.LocalElimination.ComplexDatumLaw (Y x).core)
    (slot : ComplexDerivativeSlot (n + k)) (kept : DerivativeRule.KeptTail (Y x) datum slot)
    (leaves : DerivativeRule.Leaves (Y x) datum slot) (list : DerivativeRule.ListLeaves (Y x) datum slot)
    (pulls : FormationPulls ((DerivativeRule.operandMap leaves).rule G (shape x)) S) :
    PreparedFiniteListLaw LaterAsk V near order
      (Fin.snoc (α := fun _ => FrameAtom C) Y (derivativeAtom (Y x) datum slot)) := by
  rw [kept.atom]
  have background : ∀ l, TerminalMarksFree ((Y x).core.backgroundAtlas l) := fun l => by
    rw [(Y x).backgroundAtlas_frame]
    exact law.background_marks l
  exact law.appendFormationOperand S short shape (DerivativeRule.operandMap leaves) pulls
    (DerivativeRule.keptAtom_marksFree (law.marks x)
      fun q => retainedSymbols_marks (Y x).core datum.choose list.free q slot background list.restricted)
    (fun _ _ _ _ _ _ same => DerivativeRule.keptAtom_sameGerms_of_member same)
    (DerivativeRule.keptConstruction (Y x) datum slot).primitiveLift_injective subset_rfl
    (DerivativeRule.keptPruned (law.zero_pruned x))

/-- Append the displayed monomial in the scales of one selected member.
Source: `04-calculus.tex:191–196,291–313,409–429`. -/
theorem PreparedFiniteListLaw.monomialFormation (law : PreparedFiniteListLaw LaterAsk V near order Y)
    (S : PreparedListAnswers V Y G LaterAsk) (short : S.ShortWindows)
    (shape : ∀ e Q Q', Q.SameGrowthShape Q' → G e Q = G e Q') (x : Fin v) (γ : Space m)
    (pulls : FormationPulls ((monomialOperandMap (Y x) γ).rule G (shape x)) S) :
    PreparedFiniteListLaw LaterAsk V near order (Fin.snoc (α := fun _ => FrameAtom C) Y (monomialAtom (Y x) γ)) :=
  law.appendFormationOperand S short shape (monomialOperandMap (Y x) γ) pulls (monomial_terminalMarksFree (Y x) γ)
    (fun _ _ _ _ _ frame h => SameGerms.of_raw h fun α at_j =>
      displayedRaw_sameGerm γ (scaleCoeffs (Y x)) (scaleReps (Y x)) (frame.of_frame (Y x)) h α at_j)
    Function.injective_id subset_rfl (monomialAtom_zeroPrefixPruned (Y x) γ)

/-- Append the polynomial overlay using the selected frame and operand
occurrences. Source: `04-calculus.tex:191–196,280–313,409–429`. -/
theorem PreparedFiniteListLaw.polynomialFormation (law : PreparedFiniteListLaw LaterAsk V near order Y)
    (S : PreparedListAnswers V Y G LaterAsk) (short : S.ShortWindows)
    (shape : ∀ e Q Q', Q.SameGrowthShape Q' → G e Q = G e Q')
    (X : PacketTuple C s) (p : PacketPolynomial s) (c₀ : Fin v)
    (own : (Y c₀).core = C) (input : Fin s → Fin v) (same : ∀ e, (Y (input e)).core = X.core e)
    (pulls : FormationPulls (polynomialRule X p c₀ own input same G) S) :
    PreparedFiniteListLaw LaterAsk V near order (Fin.snoc (α := fun _ => FrameAtom C) Y (framePolyAtom X p)) :=
  law.appendFormation S short (polynomialRule X p c₀ own input same G) pulls shape
    (fun P Q shaped => framePolyGrowthBound_sameShape X p _ (fun i => shape (input i)) _ (shape c₀) shaped)
    (framePoly_terminalMarksFree X p)
    (fun sign j t t' y _ h => framePoly_sameGerms X p (own ▸ h c₀) fun i => same i ▸ h (input i))
    (coherence_of_injective_lift (framePolyAtom X p).core Function.injective_id) (Hilbert16.PacketCalculus.polyRealDomain_subset X)
    (framePolyAtom_zeroPrefixPruned X (fun i => same i ▸ law.zero_pruned (input i)) p)

#print axioms PreparedFiniteListLaw.coordinateFormation
#print axioms PreparedFiniteListLaw.derivativeFormation
#print axioms PreparedFiniteListLaw.monomialFormation
#print axioms PreparedFiniteListLaw.polynomialFormation

end Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
