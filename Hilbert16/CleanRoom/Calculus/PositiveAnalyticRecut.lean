import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.Normalization.Nonempty
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AnalyticCompiler.OperationData
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticCore
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticOperands
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticProduct
import Hilbert16.CleanRoom.FormulaState
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.Operations
import Hilbert16.CleanRoom.OrdinaryLimit
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Tools.JointLawFormationState
import Hilbert16.EliminationCharts.PacketReferenceTargets
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The recorded operands of an analytic operation

A cofinal product keeps the coefficient and raw determinations of every operand. Their ordinary
zero representatives and the given holomorphic map supply the compiler data on that product.
Source: `04-calculus.tex:197–241,561–586,623–652`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth Hilbert16.CleanRoom.PositiveAnalytic
open Hilbert16.AnalyticOperations

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}

/-- A regular analytic step on recut operands uses the central values, raws and coefficients of the original operands. -/
theorem Calculation.analyticStep_of_recut {C K : PacketCore Tag F n b} {Y : Fin s → PacketCore Tag F n b}
    (compatible : Compatible C Y) {U : Set (Space n)} {W : Set (Space k)} (frame : Inside C U W)
    (members : ∀ i, Inside (Y i) U W) {G : ComplexSpace s → ℂ} {D : Set (ComplexSpace s)}
    (step : analyticStep (recut C U W frame) (fun i => recut (Y i) U W (members i)) G D K) :
    analyticStep C Y G D K := by
  obtain ⟨_, opened, analytic, real, operands, limit, point, central, raw, positive, coefficients⟩ := step
  exact ⟨compatible, opened, analytic, real,
    fun i => ⟨(operands i).1, (operands i).2.trans (members i).2.2.2⟩,
    limit, point, central, raw, positive, coefficients⟩

namespace PacketFormula

variable {d : ℕ} {Y : Fin (d + 1) → RealPacketField Tag F n b} {B : PacketRegimeWitness (Y 0).core}

/-- Take the argument tuple from the recorded common recut, keeping its coefficient and raw determinations. -/
def analyticRecutOperands (P : (CurrentState.initial Y B).Change)
    (old : Recorded (P.next.cores 0) P.next.cores) (sameRoom : P.next.SameRoom)
    (atSlot : Fin s → Fin (P.next.count + 1)) {U : Set (Space n)} {W : Set (Space k)}
    (within : ∀ i, Inside (P.next.cores i) U W)
    (regime : PacketRegimeWitness (recut (P.next.cores 0) U W (within 0))) :
    PacketTuple (recut (P.next.cores 0) U W (within 0)) s :=
  have nonempty : W.Nonempty :=
    ⟨fun j => regime.point 0 (Fin.natAdd n j), (regime.admissible 0).2⟩
  let recorded := old.recut_all (within 0) within nonempty regime
  let compat := CurrentState.compatible old sameRoom
  { core := fun i => recut (P.next.cores (atSlot i)) U W (within (atSlot i))
    data := fun i => (recorded.complex (atSlot i)).choose
    path_supply := fun i => (recorded.complex (atSlot i)).choose.pathSupply
    backgroundAtlas := fun i => (compat (atSlot i)).backgroundAtlas
    background := fun i => (compat (atSlot i)).background
    logarithm := fun i => (compat (atSlot i)).logarithm
    lift := fun i => (compat (atSlot i)).lift
    free_domain := fun _ => rfl }

/-- Choose the zero representatives of the recut operands from their actual coefficients and their signed germ
agreement. The analytic domain is the one of the formula. -/
def analyticOperationOnRecut (P : (CurrentState.initial Y B).Change)
    (old : Recorded (P.next.cores 0) P.next.cores) (sameRoom : P.next.SameRoom)
    (atSlot : Fin s → Fin (P.next.count + 1)) {O : Set (Space n)} {W : Set (Space k)}
    (within : ∀ i, Inside (P.next.cores i) O W)
    (regime : PacketRegimeWitness (recut (P.next.cores 0) O W (within 0)))
    {g : ComplexSpace s → ℂ} {U : Set (ComplexSpace s)} {args : Fin s → PacketFormula (d + 1) n m k}
    (wf : Stage.wellFormed Y B (.analytic s g U args))
    (hv : ∀ i, EqOn (P.next.field (atSlot i)).value (value Y (args i)) (P.next.cores (atSlot i)).realDomain) :
    let operands := analyticRecutOperands P old sameRoom atSlot within regime
    Σ limits : ∀ i, ZeroCoefficientData (operands.core i), RegularOperation operands limits := by
  let operands := analyticRecutOperands P old sameRoom atSlot within regime
  have agree (i : Fin s) : ((operands.core i).tree.array true).coeff 0 =
      ((operands.core i).tree.array false).coeff 0 := by
    obtain ⟨L⟩ := limit_of_positive (P.next.field (atSlot i)) (old.complex (atSlot i))
      (analytic_operands_positive P old.listed wf atSlot hv i)
    exact (L.zero_coefficient true).trans (L.zero_coefficient false).symm
  let limits (i : Fin s) : ZeroCoefficientData (operands.core i) :=
    ZeroCoefficientData.ofCoefficients (agree i)
  have limit : ordinaryLimitTuple limits (fun j => (b j : ℂ)) ∈ U :=
    analytic_operand_limits_mem P old.listed wf atSlot hv
  exact ⟨limits, ⟨U, wf.1, g, wf.2.1, limit⟩⟩

/-- The fixed admitted product is a room for the operation on the recut operands. -/
def analyticRoomOnRecut (P : (CurrentState.initial Y B).Change)
    (atSlot : Fin s → Fin (P.next.count + 1)) {U : Set (Space n)} {W : Set (Space k)}
    (within : ∀ i, Inside (P.next.cores i) U W)
    {A : PacketTuple (recut (P.next.cores 0) U W (within 0)) s}
    (slots : A.core = fun i => recut (P.next.cores (atSlot i)) U W (within (atSlot i)))
    {D : Set (ComplexSpace s)}
    (admitted : ∀ x ∈ productSet U W, (fun i => (P.next.cores (atSlot i)).realFunction x) ∈ D) :
    Room A D where
  ordinary := U
  free := W
  ordinary_open := (within 0).1
  contains := (within 0).2.1
  free_open := (within 0).2.2.1
  frame := subset_rfl
  members i := by rw [congrFun slots i]; exact subset_rfl
  admitted x hx := by
    rw [slots]
    exact admitted x hx

/-- The compiler on the common recut satisfies the analytic specification on the original list slots. -/
theorem analyticStep_of_recutOperation (P : (CurrentState.initial Y B).Change)
    (old : Recorded (P.next.cores 0) P.next.cores) (sameRoom : P.next.SameRoom)
    (atSlot : Fin s → Fin (P.next.count + 1))
    {U : Set (Space n)} {W : Set (Space k)} (within : ∀ i, Inside (P.next.cores i) U W)
    {A : PacketTuple (recut (P.next.cores 0) U W (within 0)) s}
    {limits : ∀ i, ZeroCoefficientData (A.core i)} (H : RegularOperation A limits) (rm : Room A H.domain)
    (slots : A.core = fun i => recut (P.next.cores (atSlot i)) U W (within (atSlot i)))
    {args : Fin s → PacketFormula (d + 1) n m k}
    (wf : Stage.wellFormed Y B (.analytic s H.value H.domain args))
    (hv : ∀ i, EqOn (P.next.field (atSlot i)).value (value Y (args i)) (P.next.cores (atSlot i)).realDomain) :
    Calculation.analyticStep (P.next.cores 0) (fun i => P.next.cores (atSlot i)) H.value H.domain (core H rm) := by
  have real : ∀ t ∈ H.domain, (∀ i, (t i).im = 0) → (H.value t).im = 0 := wf.2.2.1
  have positive : ∀ e, (A.core e).tree.array.IsPositive := by
    intro e
    rw [congrFun slots e]
    exact analytic_operands_positive P old.listed wf atSlot hv e
  have compat : Compatible (P.next.cores 0) (fun i => P.next.cores (atSlot i)) :=
    fun i => CurrentState.compatible old sameRoom (atSlot i)
  have recutCompat : Compatible (recut (P.next.cores 0) U W (within 0)) A.core := by
    intro i
    rw [congrFun slots i]
    have same := compat i
    exact ⟨same.backgroundAtlas, same.background, same.logarithm, same.lift, subset_rfl,
      fun R => ⟨R, R.refines_refl, fun T => Filter.Eventually.of_forall T.point_admissible⟩⟩
  have step := core_analyticStep H rm _ recutCompat positive real
  rw [slots] at step
  exact Calculation.analyticStep_of_recut compat (within 0) (fun i => within (atSlot i)) step

/-- The cofinal real product and the selected operand data give the analytic output core. -/
theorem exists_analytic_core (P : (CurrentState.initial Y B).Change)
    (old : Recorded (P.next.cores 0) P.next.cores) (sameRoom : P.next.SameRoom)
    {g : ComplexSpace s → ℂ} {U : Set (ComplexSpace s)} {args : Fin s → PacketFormula (d + 1) n m k}
    (wf : Stage.wellFormed Y B (.analytic s g U args)) (atSlot : Fin s → Fin (P.next.count + 1))
    (hv : ∀ i, EqOn (P.next.field (atSlot i)).value (value Y (args i)) (P.next.cores (atSlot i)).realDomain) :
    ∃ Q : PacketCore Tag F n b, PacketRestriction (P.next.cores 0) Q ∧
      Calculation.analyticStep (P.next.cores 0) (fun i => P.next.cores (atSlot i)) g U Q := by
  obtain ⟨O, W, within, cut, admitted⟩ := analytic_commonProduct P old sameRoom wf atSlot hv
  obtain ⟨_, regime, _⟩ := Hilbert16.EliminationCharts.packetRestriction_regime_tail_exists cut P.next.regime
    (PacketRequest.nonempty m n k b).some
  let operands := analyticRecutOperands P old sameRoom atSlot within regime
  let H := (analyticOperationOnRecut P old sameRoom atSlot within regime wf hv).2
  let rm : Room operands H.domain := analyticRoomOnRecut P atSlot within rfl admitted
  refine ⟨core H rm, ⟨rfl, rfl, rfl, rfl, cut.real_subset, cut.cofinal⟩, ?_⟩
  exact analyticStep_of_recutOperation P old sameRoom atSlot within H rm rfl wf hv

#print axioms analyticRecutOperands
#print axioms analyticOperationOnRecut
#print axioms analyticRoomOnRecut

#print axioms analyticStep_of_recutOperation
#print axioms exists_analytic_core

end PacketFormula
end Hilbert16.CleanRoom
