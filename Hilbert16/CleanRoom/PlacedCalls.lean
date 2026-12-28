import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnalyticSites
import Hilbert16.CleanRoom.CallEvaluation
import Hilbert16.CleanRoom.CarriedCalls
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.CorrespondingSites
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FrontComparison
import Hilbert16.CleanRoom.FrontInstruction
import Hilbert16.CleanRoom.FrontShapes
import Hilbert16.CleanRoom.FrontSpecial
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LiftedThrough
import Hilbert16.CleanRoom.LogPadding
import Hilbert16.CleanRoom.LogProfiles
import Hilbert16.CleanRoom.LogTransport
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Store
/-! # The argument lists at the actual store

Read the clock of the current pair of charts. The first
ordinary argument has the new transverse base. Only the
promotion formula needs the entire enlarged ordinary tuple
in addition to the retained arguments.
Source: `05-elimination.tex:103–115,264–281,295–317,408–423,474–493`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E U : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {time : ℕ → ℕ} {h : I.Earlier E} {p : CommonInputs U E R.mode.fresh}
  {f : U.Expression} {g : E.Expression}

def Shape.extraProfiles (u : ℝ) : Shape m k → List AnalyticProfile
  | .promotion a p => [AnalyticProfile.coordinates (Fin.cons u (Fin.append a (0 : Space 1)))
      (PacketFormula.logSupport (Fin.cons 0 p.remainder))]
  | _ => []

def Change.extraProfiles (u : ℝ) (c : Change m k) :=
  c.shape.toList.flatMap (Shape.extraProfiles u)

def OrdinaryBase.coordinates (a : OrdinaryBase) (s : Finset (Fin a.1)) : AnalyticProfile :=
  AnalyticProfile.coordinates a.2 s

theorem OrdinaryBase.coordinates_eq {a a' : OrdinaryBase} (same : a = a') {s : Finset (Fin a.1)}
    {s' : Finset (Fin a'.1)} (values : ∀ i j, i.val = j.val → (i ∈ s ↔ j ∈ s')) :
    a.coordinates s = a'.coordinates s' := by
  subst same
  exact congrArg _ (Finset.ext fun i => values i i rfl)

/-- The inputs of a retained affine remainder after the new first input. -/
theorem CommonInputs.logSupport_pad {e : ℕ} (p : CommonInputs U E e) (keep : p.retains) (one : e = 1)
    (v : Space U.n) (i : Fin E.n) (j : Fin (U.n + 1)) (val : i.val = j.val) :
    i ∈ PacketFormula.logSupport (PacketFormula.pad p.ordinary v) ↔
      j ∈ PacketFormula.logSupport (Fin.cons 0 v : Space (U.n + 1)) := by
  rw [PacketFormula.mem_logSupport, PacketFormula.mem_logSupport, PacketFormula.pad_ne_zero]
  constructor
  · rintro ⟨l, ne, rfl⟩
    have eq : j = l.succ := Fin.ext (by rw [← val, keep, Fin.val_succ, one, Nat.add_comm])
    rwa [eq, Fin.cons_succ]
  · intro ne
    obtain ⟨l, rfl⟩ : ∃ l : Fin U.n, l.succ = j := by
      refine Fin.exists_succ_eq.mpr fun zero => ne ?_
      rw [zero, Fin.cons_zero]
    exact ⟨l, by rwa [Fin.cons_succ] at ne, Fin.ext (by rw [keep, val, Fin.val_succ, one, Nat.add_comm])⟩

namespace LiftRequest

def placedCalls (R : LiftRequest X I L) (extra : List AnalyticProfile)
    (f : U.Expression) (g : E.Expression) : Prop :=
  R.mode.fresh = 1 → Stage.wellFormed U.slots U.anchors f →
    AnalyticSite.corresponds R.mode.baseValue extra
      (f.calls.map (AnalyticSite.mk U)) (g.calls.map (AnalyticSite.mk E))

theorem carriesCalls.placed (calls : R.carriesCalls h f g)
    (eq : R.openingEquation h time) (strict : StrictMono time) :
    R.placedCalls [] f g := by
  intro thick valid
  exact (calls thick time eq strict).sites valid (by simp)

theorem carriesPromotion.placed {v : Space U.n} (calls : R.carriesPromotion h f g (PacketFormula.pad p.ordinary v))
    (eq : R.openingEquation h time) (strict : StrictMono time) (keep : p.retains) :
    R.placedCalls [(OrdinaryBase.front R.mode.baseValue U.ordinaryBase).coordinates
      (PacketFormula.logSupport (Fin.cons 0 v : Space (U.n + 1)))] f g := by
  intro thick valid
  obtain ⟨paired, seen⟩ := calls thick time eq strict
  have base := p.ordinaryBase keep thick (eq.first thick strict.tendsto_atTop)
  rw [← OrdinaryBase.coordinates_eq base (s := PacketFormula.logSupport (PacketFormula.pad p.ordinary v))
    (s' := PacketFormula.logSupport (Fin.cons 0 v : Space (U.n + 1))) (p.logSupport_pad keep thick v)]
  refine paired.sites valid ?_
  intro z hz
  obtain rfl := List.mem_singleton.mp hz
  exact seen

theorem placedCalls.empty (old : f.calls = []) (new : g.calls = []) : R.placedCalls [] f g := by
  intro _ _
  rw [old, new]
  exact AnalyticSite.corresponds.nil

#print axioms carriesCalls.placed
#print axioms carriesPromotion.placed
#print axioms placedCalls.empty

end LiftRequest
end Hilbert16.CleanRoom
