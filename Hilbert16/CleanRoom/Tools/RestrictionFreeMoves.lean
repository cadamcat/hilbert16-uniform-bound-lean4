import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RetestMoveArrays
import Hilbert16.CleanRoom.Calculus.RetestPairedMoves
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.MapProperties
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.RetainedCoordinates
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Tools.AddedRows
import Hilbert16.CleanRoom.Tools.RestrictionMatchesFree
import Hilbert16.CleanRoom.Transport
/-! # Transport of relative comparisons through ordinary moves -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention
open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}
  {E D : Endpoint source} (p : Retention E D) {l l' : ℕ} {c : Space l} {c' : Space l'}
  (M : Move E.b c) (N : Move D.b c') (old : (M.calculate E.slots).isSome)
  (new : (N.calculate D.slots).isSome)
  (oldSamples : RegimeAt (M.slots E.slots old 0).core (M.sample E.k E.anchors.point))
  (newSamples : RegimeAt (N.slots D.slots new 0).core (N.sample D.k D.anchors.point))
  (ordinary : Fin l ↪ Fin l') (base : ∀ i, c' (ordinary i) = c i)

local notation "E'" => E.afterMove M old oldSamples
local notation "D'" => D.afterMove N new newSamples
local notation "out" => p.moved M N old new oldSamples newSamples ordinary base

private theorem scale_moved {Tag : Type} {m n l k d : ℕ} {F : FlagSignature m k}
    {b : Space n} {c : Space l} (M : Move b c) (Y : Fin (d+1) → RealPacketField Tag F n b)
    (ok : (M.calculate Y).isSome) (i : Fin (d+1)) {x : Space (l+k)}
    (inside : x ∈ (M.slots Y ok i).core.realDomain) :
    (M.slots Y ok i).scale x = (Y i).scale (M.input k x) := by
  rw [RealPacketField.scale_eq_real _ _ inside]
  exact (((M.calculate Y).get ok).property.2 i).2.2.1 x inside |>.2

set_option backward.isDefEq.respectTransparency false in
/-- The two ordinary moves commute on the retained inputs. Comparison
on the admitted common room of the previous pair therefore transports
along every admitted regime of the new pair. -/
theorem MatchesAlongFree.moved (h : p.MatchesAlongFree)
    (map : ∀ x, p.project (N.input D.k x) = M.input E.k ((out).project x)) :
    (out).MatchesAlongFree := by
  intro W
  have prev := h.pullback_free (K := (D').field.core) (N.input D.k)
    (fun x hx => (N.actual D.slots new 0 hx).1) (move_free N)
    (fun V => ⟨id,strictMono_id,(move_continuous N).comp
      (tendsto_comap_iff.mpr V.ordinary_converges)⟩) W
  filter_upwards [prev,(out).project_admitted_free W] with a cmp admitted free
  have oldInside := admitted free
  have priorInside := (M.actual E.slots old 0 oldInside).1
  have hfree : p.FreeAdmitted (N.input D.k (W.point a)) := by
    unfold FreeAdmitted
    exact (map (W.point a)).symm ▸ ((E.field.core.real_domain_product _).mp priorInside).2
  have projected : Continuous ((out).project (𝕜 := ℝ)) := by
    rw [(out).project_eq]
    exact ContinuousLinearMap.continuous _
  filter_upwards [(D').field.core.realDomain_open.mem_nhds (W.admissible a),
    projected.tendsto (W.point a) |>.eventually ((E').field.core.realDomain_open.mem_nhds oldInside),
    (N.analytic (W.point a)).continuousAt.tendsto.eventually (cmp hfree)] with x hx hy eq
  refine ⟨hx,hy,?_,?_,?_⟩
  · change D.input (N.input D.k x) = E.input (M.input E.k ((out).project x))
    exact eq.2.2.1.trans (congrArg E.input (map x))
  · intro j
    change (N.slots D.slots new 0).scale x (p.node j) =
      (M.slots E.slots old 0).scale ((out).project x) j
    exact (congrFun (scale_moved N D.slots new 0 hx) (p.node j)).trans
      ((eq.2.2.2.1 j).trans ((congrArg (fun y => E.field.scale y j) (map x)).trans
        (congrFun (scale_moved M E.slots old 0 hy) j).symm))
  · intro i
    have here : x ∈ ((D').slots ((out).slot i)).core.realDomain :=
      ((D').history.slot_domain ((out).slot i)).symm ▸ hx
    have there : (out).project x ∈ ((E').slots i).core.realDomain :=
      ((E').history.slot_domain i).symm ▸ hy
    exact ((N.actual D.slots new (p.slot i) here).2.trans (eq.2.2.2.2 i)).trans
      ((congrArg (E.slots i).value (map x)).trans (M.actual E.slots old i there).2.symm)

#print axioms MatchesAlongFree.moved

end Hilbert16.CleanRoom.Retention
