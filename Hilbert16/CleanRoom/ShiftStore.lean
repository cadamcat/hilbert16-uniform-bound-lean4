import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AnalyticSites
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.OpeningSelect
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.ReverseWidth
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StoreTransport
import Hilbert16.CleanRoom.WidthTuples
/-! # The prescribed width across preliminary stores

The width reads only the original slots. Each storage step
extends their indices by one, and a subsequence changes only
the clock. Its list of ordinary arguments is the one computed
on the initial chart in either case.
Source: `05-elimination.tex:233–245,254–269,408–423`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Endpoint

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n j : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {I U : Endpoint source}
  {w : StageWidth I}

def shiftedWidth (I U : Endpoint source) (w : StageWidth I) (j : ℕ) : Prop :=
  U.d + 1 = I.d + 1 + j ∧ U.n = I.n ∧ U.m = I.m ∧ U.k = I.k ∧
  ∃ v : StageWidth U, HEq v (w.shift j) ∧ v.Regular U ∧
    U.argumentList v.unit = I.argumentList w.unit

theorem shiftedWidth.start (regular : w.Regular I) : I.shiftedWidth I w 0 :=
  ⟨rfl, rfl, rfl, rfl, w, heq_of_eq (Width.shift_zero w).symm, regular, rfl⟩

theorem shiftedWidth.store (calculus : Packages.FormulaPacketClosure source)
    (prev : I.shiftedWidth U w j)
    (f : U.Expression) (adm : Stage.wellFormed U.slots U.anchors f)
    (ok : (U.history.packet f).isSome) (pos : ((U.history.packet f).get ok).Positive)
    (can : Stage.canStore U.slots U.anchors f ok) :
    I.shiftedWidth (U.history.absorb f adm ok pos can).endpoint w (j + 1) := by
  obtain ⟨hd, hn, hm, hk, v, eq, good, same⟩ := prev
  let K := U.history.absorb f adm ok pos can
  let v' : StageWidth K.endpoint :=
    ⟨v.exponent, v.strict, v.unit.map Fin.castSucc id id id⟩
  have good' : v'.Regular K.endpoint :=
    U.history.width_regular_absorb f adm ok pos can v good
  refine ⟨congrArg Nat.succ hd, hn, hm, hk, v', ?_, good', ?_⟩
  · rw [Width.shift_succ]
    exact Width.castSucc_heq hd hn hm hk v (w.shift j) eq
  · refine Eq.trans ?_ same
    exact U.history.arguments_on_tail K calculus
      (tendsto_add_atTop_nat (Stage.store_tail U.slots U.anchors f ok U.history.ready can).choose)
      (fun _ => rfl) (τ := Fin.castSucc) (Stage.store_value_castSucc U.slots U.anchors f ok can)
      (Stage.store_scale U.slots U.anchors f ok can) v.unit good.1 good'.1

theorem shiftedWidth.select (calculus : Packages.FormulaPacketClosure source)
    (prev : I.shiftedWidth U w j) (s : ℕ → ℕ) (strict : StrictMono s) :
    I.shiftedWidth (U.history.subsequence s strict).endpoint w j := by
  obtain ⟨hd, hn, hm, hk, v, eq, good, same⟩ := prev
  let K := U.history.subsequence s strict
  have good' := U.history.width_regular_subsequence s strict v good
  refine ⟨hd, hn, hm, hk, v, eq, good', ?_⟩
  have idMap := PacketFormula.map_slots_id id (fun _ => rfl) v.unit
  have adm : Stage.wellFormed K.endpoint.slots K.endpoint.anchors (v.unit.map id id id id) := by
    erw [idMap]
    exact good'.1
  have kept := U.history.arguments_on_tail K calculus strict.tendsto_atTop
    (fun _ => rfl) (τ := id) (fun _ => rfl) (fun _ _ => rfl) v.unit good.1 adm
  erw [idMap] at kept
  exact kept.trans same

#print axioms shiftedWidth.start
#print axioms shiftedWidth.store
#print axioms shiftedWidth.select

end Hilbert16.CleanRoom.Endpoint
