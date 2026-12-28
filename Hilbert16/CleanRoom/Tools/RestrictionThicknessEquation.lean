import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Calculus.RetestSeries
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.RetainedAffine
import Hilbert16.CleanRoom.RetainedBounds
import Hilbert16.CleanRoom.RetainedOrder
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Tools.RestrictionActualStep
import Hilbert16.CleanRoom.Tools.RestrictionBlockChanges
import Hilbert16.CleanRoom.Tools.RestrictionRegularChanges
import Hilbert16.FlagSequences.ExponentTransport
import Hilbert16.Retest.PrefixSupport
/-! # The width equation on a retested chart

The passive block leaves the transverse equation and its power in
place. The retained order embedding preserves the strict exponent of
the stored width. Source: `05-elimination.tex:233–245,256–262,792–816`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.FlagSequences
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {e M K : ℕ} {E D : Endpoint source}

/-- The retested width has the original positive order and its actual
raised unit. -/
def Retention.raiseWidth (p : Retention E D) (w : StageWidth E) : StageWidth D where
  exponent := extendScaleCoefficient p.node w.exponent
  strict := by
    have read := raiseExponent_strictMono p.node w.strict
    change raiseExponentAdd p.node 0 < raiseExponent p.node (exponentOfCoordinates E.m w.exponent) at read
    rw [map_zero,raiseExponent,exponentCoordinates_ofCoordinates] at read
    exact read
  unit := p.raise w.unit

theorem Retention.raise_width_formula (p : Retention E D) (w : StageWidth E) :
    p.raise w.formula = (p.raiseWidth w).formula := rfl

/-- The unit of the retested width has the same positive limit and
inherits its bound on the retained ordinary room. -/
theorem Retention.SameStage.raise_width_regular {p : Retention E D} {s : ℕ → ℕ}
    (same : p.SameStage s) (w : StageWidth E) (regular : w.Regular E) :
    (p.raiseWidth w).Regular D := by
  obtain ⟨admissible,bound,c,pos,limit⟩ := regular
  refine ⟨same.admissible w.unit admissible,same.bound w.unit bound,c,pos,?_⟩
  apply (limit.comp same.1.tendsto_atTop).congr'
  filter_upwards [same.values w.unit,same.2.1] with a eq anchor
  have read := eq.self_of_nhds
  rw [anchor] at read
  exact read.symm

private theorem map_power {d n m k d' n' m' k' : ℕ}
    (f : PacketFormula d n m k) (s : Fin d → Fin d') (u : Fin n → Fin n')
    (v : Fin k → Fin k') (x : Space m → Space m') (power : ℕ) :
    (f.pow power).map s u v x = (f.map s u v x).pow power := by
  induction power with
  | zero => rfl
  | succ power ih => simp only [PacketFormula.pow,PacketFormula.map,ih]

/-- The matched equation uses the same width power on the old slot
and the same two independent coordinates. -/
theorem LiftedInstruction.width_equation {d n m k : ℕ} (power : ℕ) {j : Instruction}
    (h : LiftedInstruction source e M K (.absorb (Replacement.widthEquation d n m k power)) j) :
    j = .absorb (Replacement.widthEquation d (e+n) M K power) := by
  obtain ⟨U,V,U',V',p,pass,size,hm,hk,step,_,_,names⟩ := h
  have le : U.n ≤ V.n := by simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding p.ordinary
  rcases step with ⟨f,old,new⟩ | ⟨_,_,_,_,bad,_⟩ | ⟨_,_,bad,_⟩ |
    ⟨_,_,_,_,bad,_⟩ | ⟨_,_,_,_,_,_,_,_,_,bad,_⟩ |
    ⟨_,_,_,_,bad,_⟩ | ⟨bad,_⟩ | ⟨bad,_⟩ <;> try cases bad
  obtain ⟨hd,hn,hM,hK,hf⟩ := Instruction.absorb.inj old
  rcases U with ⟨TU,MU,KU,NU,dU,GU,bU,YU,BU,HU⟩
  rcases V with ⟨TV,MV,KV,NV,dV,GV,bV,YV,BV,HV⟩
  change d+1 = dU+1 at hd
  change n+2 = NU at hn
  change m = MU at hM
  change k = KU at hK
  change MV = M at hm
  change KV = K at hk
  change NU ≤ NV at le
  change NV-NU = e at size
  have ord : NV = (e+n)+2 := by omega
  have count : dU = d := by omega
  subst NU MU KU MV KV NV dU
  have count' : d = dV := names
  subst dV
  have feq := eq_of_heq hf
  subst f
  have slot : p.slot (Fin.last d) = Fin.last d := by
    rw [p.slot_eq_cast rfl]
    rfl
  have fresh : p.ordinary (Replacement.fresh n) = Replacement.fresh (e+n) := by
    apply Fin.ext
    rw [pass.1]
    simp only [Replacement.fresh,Fin.val_castSucc,Fin.val_last]
    omega
  have last : p.ordinary (Fin.last (n+1)) = Fin.last (e+n+1) := by
    apply Fin.ext
    rw [pass.1]
    simp only [Fin.val_last]
    omega
  rw [new]
  simp [Retention.raise,Replacement.widthEquation,PacketFormula.diff,PacketFormula.map,map_power,slot,fresh,last]

#print axioms Retention.raiseWidth
#print axioms Retention.raise_width_formula
#print axioms Retention.SameStage.raise_width_regular
#print axioms LiftedInstruction.width_equation

end Hilbert16.CleanRoom
