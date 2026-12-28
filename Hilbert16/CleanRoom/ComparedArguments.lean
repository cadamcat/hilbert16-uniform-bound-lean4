import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnalyticSites
import Hilbert16.CleanRoom.BothEstimates
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.ComparedRoom
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LiftedThrough
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.OrdinaryTestPoints
import Hilbert16.CleanRoom.OrdinaryTuple
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.RealInputs
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.ReplaySites
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.ScalarEstimate
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StablePrefix
import Hilbert16.CleanRoom.StableTuple
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.TrackedRegime
/-! # The argument comparison for an actual replayed call

The operation and its domain are the original ones. At a later
corrected point all arguments are evaluated on a single smaller
ball, with the original free coordinates fixed at that point.
The comparison of the ordinary neighborhoods uses the width at
the actual variation of the lifted input.
Source: `05-elimination.tex:264–281,319–332,383–400,425–435,439–493`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r order accuracy B s pw : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E U W Z : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {time : ℕ → ℕ} {h : I.Earlier E} {dim : I.k = E.k} {p : CommonInputs U E R.mode.fresh}
  {G : ComplexSpace s → ℂ} {O : Set (ComplexSpace s)}
  {fs : Fin s → PacketFormula (U.d + 1) U.n U.m U.k}
  {gs : Fin s → PacketFormula (E.d + 1) E.n E.m E.k}

set_option maxHeartbeats 2300000 in
theorem bothEstimates.arguments (calculus : Packages.FormulaPacketClosure source)
    (equation : R.openingEquation h time) (test : R.testInputs h dim p pw)
    (adm : Stage.wellFormed U.slots U.anchors (.analytic s G O fs))
    (valid : Stage.wellFormed E.slots E.anchors (.analytic s G O gs))
    {loss : Fin s → ℕ}
    (args : ∀ j, R.bothEstimates h dim p pw B order (accuracy + 1) (loss j)
      (U.history.value (fs j)) (E.history.value (gs j)))
    (V : Segment X I Z) (hk : I.k = W.k)
    (same : V.retention = R.retention) (init : I.Earlier W) (start : W.Earlier E) (tail : E.Earlier Z)
    (stable : W.StableThrough Z (fun j => Fin.cast hk (V.retention.free j))
      (V.hitScale R.ambientReferenceTransverse) pw) :
    R.compareArguments V R.ambientReferenceTransverse pw order accuracy
      ⟨U, ⟨s, G, O, fs⟩⟩ ⟨E, ⟨s, G, O, gs⟩⟩ (OrderIso.refl _).toOrderEmbedding := by
  have room := argument_room calculus test adm args
  have ordinary := (tuple (u := U.tuple fs) (v := E.tuple gs)
    calculus equation test args).complexify_tuple
  have units := test.2.2.2.1
  refine ⟨p, h, tail, test.2.1, Endpoint.call_room calculus adm, Endpoint.call_room calculus valid,
    fun _ _ => rfl, fun _ hx => hx, ordinary, ?_⟩
  have nonneg := units.mono fun _ hi => hi.1.le
  let f := E.tuple gs
  let g := U.tuple fs ∘ p.project
  rw [← same] at room
  have old := V.stable_tuple (ρ := R.ambientReferenceTransverse) (f := f) (g := g)
    (order := order) (accuracy := accuracy) init stable start tail dim
    room
    (by
      intro j
      rw [same]
      exact (args j).1.1.of_le le_rfl (Nat.le_succ _) units) nonneg
  obtain ⟨c, K, hc, hK, all⟩ := old
  refine ⟨c, K, hc, hK, ?_⟩
  filter_upwards [all] with i hi x hx
  obtain ⟨⟨here, there, newIn, oldIn⟩, jets⟩ := hi _ hx
  refine ⟨here, there, newIn, oldIn, fun l hl => ?_⟩
  have eq : (complexify s ∘ (f - g)) ∘ V.freezeAt E (V.hitAt E tail i) =
      fun z => complexify s (f (V.freezeAt E (V.hitAt E tail i) z)) -
        complexify s (g (V.freezeAt E (V.hitAt E tail i) z)) := by
    funext z
    simp only [Function.comp_apply, Pi.sub_apply, map_sub]
  have bound := jets l hl
  rw [eq] at bound
  exact bound

#print axioms bothEstimates.arguments

end Hilbert16.CleanRoom.LiftRequest
