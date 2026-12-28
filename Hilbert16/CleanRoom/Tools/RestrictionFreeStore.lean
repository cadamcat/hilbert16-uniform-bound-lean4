import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RetestStoredSeries
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaResult
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.RetainedCoordinates
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StoreTransport
import Hilbert16.CleanRoom.Tools.RestrictionMatchesFree
/-! # Relative comparisons through a stored formula -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention
open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {E D : Endpoint source} (p : Retention E D)

set_option maxHeartbeats 2000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Storing a formula keeps all old slots and computes the new slot
from the actual germs on the admitted common room. -/
theorem MatchesAlongFree.absorb_named (h : p.MatchesAlongFree)
    (f : PacketFormula (E.d+1) E.n E.m E.k)
    (admE : Stage.wellFormed E.slots E.anchors f)
    (admD : Stage.wellFormed D.slots D.anchors (p.raise f))
    (okE : (E.history.packet f).isSome)
    (okD : (D.history.packet (p.raise f)).isSome)
    (posE : ((E.history.packet f).get okE).Positive)
    (posD : ((D.history.packet (p.raise f)).get okD).Positive)
    (canE : Stage.canStore E.slots E.anchors f okE)
    (canD : Stage.canStore D.slots D.anchors (p.raise f) okD)
    (out : Retention (E.history.absorb f admE okE posE canE).endpoint
      (D.history.absorb (p.raise f) admD okD posD canD).endpoint)
    (project : out.project (𝕜 := ℝ) = p.project)
    (nodes : out.node = p.node) (names : out.slot = appendSlots p.slot) :
    out.MatchesAlongFree := by
  let E' := (E.history.absorb f admE okE posE canE).endpoint
  let D' := (D.history.absorb (p.raise f) admD okD posD canD).endpoint
  let rE := Stage.store_restriction E.slots E.anchors f okE E.history.ready canE
  let rD := Stage.store_restriction D.slots D.anchors (p.raise f) okD D.history.ready canD
  intro W
  have cmp := h.pullback_free (K := D'.field.core) id
    (fun x hx => rD.real_subset hx) (fun _ _ => rfl)
    (fun V => ⟨id,strictMono_id,V.ordinary_converges⟩) W
  filter_upwards [cmp,out.project_admitted_free W] with a prev admitted free
  have oldInside := admitted free
  have oldBefore : p.project (W.point a) ∈ E.field.core.realDomain := by
    rw [← project]
    exact rE.real_subset oldInside
  have admBefore : p.FreeAdmitted (W.point a) := ((E.field.core.real_domain_product _).mp oldBefore).2
  have germ := p.formula_germ ((prev admBefore).mono fun _ eq => eq.2.2.2) f
  have projected : Continuous (out.project (𝕜 := ℝ)) := by
    rw [out.project_eq]
    exact ContinuousLinearMap.continuous _
  filter_upwards [D'.field.core.realDomain_open.mem_nhds (W.admissible a),
    projected.tendsto (W.point a) |>.eventually (E'.field.core.realDomain_open.mem_nhds oldInside),
    prev admBefore,germ] with x hx hy eq v
  refine ⟨hx,hy,?_,?_,?_⟩
  · change D.input x = E.input (out.project x)
    rw [project]
    exact eq.2.2.1
  · intro j
    change (Stage.store D.slots D.anchors (p.raise f) okD canD 0).scale x (out.node j) =
      (Stage.store E.slots E.anchors f okE canE 0).scale (out.project x) j
    rw [nodes, Stage.store_scale D.slots D.anchors (p.raise f) okD canD hx,
      Stage.store_scale E.slots E.anchors f okE canE hy,project]
    exact eq.2.2.2.1 j
  · intro i
    change Fin (E.d+1+1) at i
    induction i using Fin.lastCases with
    | last =>
      have slot : out.slot (Fin.last (E.d+1)) = Fin.last (D.d+1) := by
        rw [names]
        exact appendSlots_last p.slot
      change (D'.slots (out.slot (Fin.last (E.d+1)))).value x =
        (E'.slots (Fin.last (E.d+1))).value (out.project x)
      rw [slot]
      change (Stage.stored D.slots D.anchors (p.raise f) okD (Fin.last (D.d+1))).value x =
        (Stage.stored E.slots E.anchors f okE (Fin.last (E.d+1))).value (out.project x)
      simp only [Stage.stored,Fin.snoc_last]
      have newMem := (Stage.store_domain D.slots D.anchors (p.raise f) okD canD 0).subset hx
      have oldMem := (Stage.store_domain E.slots E.anchors f okE canE 0).subset hy
      have newValue := (D.history.packet_result (p.raise f) (Option.some_get okD).symm).2.2.1 newMem
      have oldValue := (E.history.packet_result f (Option.some_get okE).symm).2.2.1 oldMem
      simp only [StageHistory.packet,StageHistory.value] at newValue oldValue
      rw [newValue,oldValue,project]
      exact v
    | cast j =>
      have slot : out.slot j.castSucc = (p.slot j).castSucc := by
        rw [names]
        exact appendSlots_cast p.slot j
      change (D'.slots (out.slot j.castSucc)).value x = (E'.slots j.castSucc).value (out.project x)
      rw [slot]
      change (Stage.stored D.slots D.anchors (p.raise f) okD (p.slot j).castSucc).value x =
        (Stage.stored E.slots E.anchors f okE j.castSucc).value (out.project x)
      simpa only [Stage.stored,Fin.snoc_castSucc,project] using eq.2.2.2.2 j

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- At equal actual counts the two matched stores append the same literal position. -/
theorem MatchesAlongFree.absorb (h : p.MatchesAlongFree)
    (f : PacketFormula (E.d+1) E.n E.m E.k)
    (admE : Stage.wellFormed E.slots E.anchors f)
    (admD : Stage.wellFormed D.slots D.anchors (p.raise f))
    (okE : (E.history.packet f).isSome)
    (okD : (D.history.packet (p.raise f)).isSome)
    (posE : ((E.history.packet f).get okE).Positive)
    (posD : ((D.history.packet (p.raise f)).get okD).Positive)
    (canE : Stage.canStore E.slots E.anchors f okE)
    (canD : Stage.canStore D.slots D.anchors (p.raise f) okD)
    (out : Retention (E.history.absorb f admE okE posE canE).endpoint
      (D.history.absorb (p.raise f) admD okD posD canD).endpoint)
    (project : out.project (𝕜 := ℝ) = p.project)
    (nodes : out.node = p.node) (count : E.d = D.d) :
    out.MatchesAlongFree := by
  have storedCount : (E.history.absorb f admE okE posE canE).endpoint.d =
      (D.history.absorb (p.raise f) admD okD posD canD).endpoint.d := congrArg Nat.succ count
  apply MatchesAlongFree.absorb_named p h f admE admD okE okD posE posD canE canD out project nodes
  apply RelEmbedding.ext
  intro i
  change Fin (E.d+1+1) at i
  induction i using Fin.lastCases with
  | last =>
    apply Fin.ext
    exact (congrArg Fin.val (out.slot_eq_cast storedCount (Fin.last (E.d+1)))).trans
      ((congrArg Nat.succ count).trans (congrArg Fin.val (appendSlots_last p.slot)).symm)
  | cast j =>
    apply Fin.ext
    exact (congrArg Fin.val (out.slot_eq_cast storedCount j.castSucc)).trans
      ((congrArg Fin.val (p.slot_eq_cast count j)).symm.trans
        (congrArg Fin.val (appendSlots_cast p.slot j)).symm)

#print axioms MatchesAlongFree.absorb_named
#print axioms MatchesAlongFree.absorb

end Hilbert16.CleanRoom.Retention
