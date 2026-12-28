import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RetestMoveArrays
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.MapProperties
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StoreStep
import Hilbert16.CleanRoom.StoreTransport
import Hilbert16.CleanRoom.Tools.AddedRows
import Hilbert16.CleanRoom.Tools.PromotionPassiveFiberTransport
import Hilbert16.CleanRoom.Tools.PromotionPassiveFibers
import Hilbert16.CleanRoom.Tools.RestrictionMovePair
import Hilbert16.CleanRoom.Transport
/-! # Fiber constancy through a matched store or ordinary move

The actual raised scalar formula and the matched coordinate map
preserve the retained fiber constancy on the newly admitted chart.
Source: `04-calculus.tex:1125–1133`, `05-elimination.tex:256–269`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {E D : Endpoint source} (p : Retention E D)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3200000 in
/-- The newly stored old formula is constant on the same retained
fibers, as are all existing scalars and retained scales. -/
theorem LocalFibers.absorb (h : p.LocalFibers)
    (f : PacketFormula (E.d+1) E.n E.m E.k)
    (admE : Stage.wellFormed E.slots E.anchors f)
    (admD : Stage.wellFormed D.slots D.anchors (p.raise f))
    (okE : (E.history.packet f).isSome) (okD : (D.history.packet (p.raise f)).isSome)
    (posE : ((E.history.packet f).get okE).Positive)
    (posD : ((D.history.packet (p.raise f)).get okD).Positive)
    (canE : Stage.canStore E.slots E.anchors f okE) (canD : Stage.canStore D.slots D.anchors (p.raise f) okD)
    (out : Retention (E.history.absorb f admE okE posE canE).endpoint
      (D.history.absorb (p.raise f) admD okD posD canD).endpoint)
    (project : out.project (𝕜 := ℝ) = p.project) (nodes : out.node = p.node) (count : E.d = D.d) : out.LocalFibers := by
  let E' := (E.history.absorb f admE okE posE canE).endpoint
  let D' := (D.history.absorb (p.raise f) admD okD posD canD).endpoint
  have storedCount : E'.d = D'.d := congrArg Nat.succ count
  let cut := Stage.store_restriction D.slots D.anchors (p.raise f) okD D.history.ready canD
  intro W
  filter_upwards [h.pullback (K := (D').field.core) id (fun x hx => cut.real_subset hx) (fun _ _ => rfl)
    (fun V => ⟨id,strictMono_id,V.ordinary_converges⟩) W] with a ha
  obtain ⟨U,op,hu,inside,fiber⟩ := ha
  refine ⟨U ∩ (D').field.core.realDomain,op.inter (D').field.core.realDomain_open,⟨hu,W.admissible a⟩,inter_subset_right,?_⟩
  have retained {x y : Space (D.n+D.k)} (eq : out.selector x = out.selector y) : p.selector x = p.selector y := by
    rw [p.selector_apply,p.selector_apply,← project]
    simpa only [out.selector_apply] using eq
  constructor
  · intro i x hx y hy same
    change Fin (E.d+1+1) at i
    induction i using Fin.lastCases with
    | cast j =>
      have slot : out.slot j.castSucc = (p.slot j).castSucc := by
        apply Fin.ext
        rw [out.slot_eq_cast storedCount, p.slot_eq_cast count]
        rfl
      rw [slot]
      change (Stage.store D.slots D.anchors (p.raise f) okD canD (p.slot j).castSucc).value x =
        (Stage.store D.slots D.anchors (p.raise f) okD canD (p.slot j).castSucc).value y
      simp only [Stage.store_value_castSucc]
      exact fiber.1 j x hx.1 y hy.1 (retained same)
    | last =>
      have slot : out.slot (Fin.last (E.d+1)) = Fin.last (D.d+1) := by
        apply Fin.ext
        rw [out.slot_eq_cast storedCount]
        exact congrArg Nat.succ count
      rw [slot]
      change (Stage.store D.slots D.anchors (p.raise f) okD canD (Fin.last (D.d+1))).value x =
        (Stage.store D.slots D.anchors (p.raise f) okD canD (Fin.last (D.d+1))).value y
      rw [D.history.store_last_value (p.raise f) admD okD posD canD x hx.2,
        D.history.store_last_value (p.raise f) admD okD posD canD y hy.2]
      exact FibersOn.raised p fiber op f x hx.1 y hy.1 (retained same)
  · intro i x hx y hy same
    change (Stage.store D.slots D.anchors (p.raise f) okD canD 0).scale x (out.node i) =
      (Stage.store D.slots D.anchors (p.raise f) okD canD 0).scale y (out.node i)
    rw [nodes,Stage.store_scale D.slots D.anchors (p.raise f) okD canD hx.2,
      Stage.store_scale D.slots D.anchors (p.raise f) okD canD hy.2]
    exact fiber.2 i x hx.1 y hy.1 (retained same)

section Move
variable {l l' : ℕ} {c : Space l} {c' : Space l'}
  (M : Move E.b c) (N : Move D.b c') (old : (M.calculate E.slots).isSome)
  (new : (N.calculate D.slots).isSome)
  (oldSamples : RegimeAt (M.slots E.slots old 0).core (M.sample E.k E.anchors.point))
  (newSamples : RegimeAt (N.slots D.slots new 0).core (N.sample D.k D.anchors.point))
  (ordinary : Fin l ↪ Fin l') (base : ∀ i, c' (ordinary i) = c i)
local notation "E'" => E.afterMove M old oldSamples
local notation "D'" => D.afterMove N new newSamples
local notation "out" => p.moved M N old new oldSamples newSamples ordinary base

set_option backward.isDefEq.respectTransparency false in
/-- The two actual ordinary maps commute with the retained
projection, so they carry fibers to fibers independently of the
old free domain. -/
theorem LocalFibers.moved (h : p.LocalFibers)
    (map : ∀ x, p.project (N.input D.k x) = M.input E.k ((out).project x)) : (out).LocalFibers := by
  intro W
  have prev := h.pullback (K := (D').field.core) (N.input D.k)
    (fun x hx => (N.actual D.slots new 0 hx).1) (move_free N)
    (fun V => ⟨id,strictMono_id,(move_continuous N).comp (tendsto_comap_iff.mpr V.ordinary_converges)⟩) W
  filter_upwards [prev] with a ha
  obtain ⟨U,op,hu,inside,fiber⟩ := ha
  let V := (D').field.core.realDomain ∩ (N.input D.k ⁻¹' U)
  have cont : Continuous (N.input D.k) := continuous_iff_continuousAt.mpr fun x => (N.analytic x).continuousAt
  refine ⟨V,(D').field.core.realDomain_open.inter (op.preimage cont),⟨W.admissible a,hu⟩,inter_subset_left,?_⟩
  have same {x y : Space (l'+D.k)} (pair : (out).selector x = (out).selector y) :
      p.selector (N.input D.k x) = p.selector (N.input D.k y) := by
    rw [p.selector_apply,p.selector_apply,map,map]
    exact congrArg (M.input E.k) (by simpa only [(out).selector_apply] using pair)
  constructor
  · intro i x hx y hy pair
    have slot : (out).slot i = p.slot i := Fin.ext rfl
    have xdom : x ∈ (N.slots D.slots new (p.slot i)).core.realDomain :=
      ((D').history.slot_domain (p.slot i)).symm ▸ hx.1
    have ydom : y ∈ (N.slots D.slots new (p.slot i)).core.realDomain :=
      ((D').history.slot_domain (p.slot i)).symm ▸ hy.1
    change (N.slots D.slots new ((out).slot i)).value x =
      (N.slots D.slots new ((out).slot i)).value y
    rw [slot,(N.actual D.slots new (p.slot i) xdom).2,(N.actual D.slots new (p.slot i) ydom).2]
    exact fiber.1 i _ hx.2 _ hy.2 (same pair)
  · intro i x hx y hy pair
    have scale (z : Space (l'+D.k)) (hz : z ∈ (D').field.core.realDomain) :
        (D').field.scale z = D.field.scale (N.input D.k z) := by
      rw [RealPacketField.scale_eq_real _ _ hz]
      exact (((N.calculate D.slots).get new).property.2 0).2.2.1 z hz |>.2
    change (D').field.scale x ((out).node i) = (D').field.scale y ((out).node i)
    rw [scale x hx.1,scale y hy.1]
    exact fiber.2 i _ hx.2 _ hy.2 (same pair)

end Move
end Retention

#print axioms Retention.LocalFibers.absorb
#print axioms Retention.LocalFibers.moved

end Hilbert16.CleanRoom
