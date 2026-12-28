import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.BoundedOnSuffix
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LiftedThrough
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.LowerCenter
import Hilbert16.CleanRoom.LowerTransfer
import Hilbert16.CleanRoom.OpeningSides
import Hilbert16.CleanRoom.OrdinaryOpening
import Hilbert16.CleanRoom.OrdinaryProjection
import Hilbert16.CleanRoom.OrdinaryReciprocal
import Hilbert16.CleanRoom.OrdinaryTestPoints
import Hilbert16.CleanRoom.OrdinaryVariation
import Hilbert16.CleanRoom.ReadFormula
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.RoomSlices
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SectionEmbedding
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StoredTaylorUnit
import Hilbert16.CleanRoom.TrackPrefix
/-! # The differentiated inverse on ordinary variations

On each selection of ordinary arguments, the correction has
limit one. The power lower bound at those arguments gives a
lower bound on a smaller ball by bounded first derivatives.
The same correction therefore supplies the differentiated
inverse on these balls as well as on the reference balls.
Source: `05-elimination.tex:283–317,439–493`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r order accuracy B pw : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E U : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {time : ℕ → ℕ} {h : I.Earlier E} {ν : Space J.m} {p : CommonInputs U E R.mode.fresh}
  {u : Space (U.n + U.k) → ℝ} {v : Space (E.n + E.k) → ℝ}
  {H : PacketFormula (E.d + 1) E.n E.m E.k}

set_option maxHeartbeats 2100000 in
theorem ordinaryJets.inverse (calculus : Packages.FormulaPacketClosure source)
    (equation : R.openingEquation h time) (one : 1 ≤ order) (smaller : B + 3 < pw)
    (same : J.m = I.m) (dim : E.m = I.m)
    (low : ∀ᶠ i in atTop, R.referenceTransverse i ^ B ≤ monomialValue J.field ν (R.hit i))
    (near : R.ordinaryJets h p pw order (accuracy + reciprocalLoss (B + 5) order) 0 u v)
    (test : Correction E (some H))
    (read : ∀ y ∈ E.field.core.realDomain,
      E.history.value (H.mul (.monomial (-((ν ∘ Fin.cast same.symm) ∘ Fin.cast dim)))) y = (v y)⁻¹) :
    R.ordinaryJets h p pw order accuracy ((B + 5) * (order + 1)) (fun x => (u x)⁻¹)
      (E.history.value (H.mul (.monomial (-((ν ∘ Fin.cast same.symm) ∘ Fin.cast dim))))) := by
  intro Z tail fixed a w
  obtain ⟨lim, pos, _⟩ := equation.current calculus tail
  have units := pos.and (lim.eventually (ge_mem_nhds one_pos))
  have weak := units.mono fun _ hi => And.intro hi.1.le hi.2
  have room := (E.ordinary_room_at tail.tracks_anchors
    (Eventually.of_forall fun i => tail.inside _ (Z.anchors.admissible i)) weak).raise_power weak
      (Nat.zero_le pw)
  have lower := ordinary_lower calculus same (h.trans tail) low
  have unit := test.one_on_suffix tail
  have bound : ∀ᶠ i in atTop, w i ^ (B + 3) ≤ |v (a i)| := by
    filter_upwards [lower, pos, unit.eventually (lt_mem_nhds one_pos),
      unit.eventually (ge_mem_nhds (by norm_num : (1 : ℝ) < 2)),
      lim.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with i hl hp hv hu hs
    let x := a i
    let d := monomialValue I.field (ν ∘ Fin.cast same.symm) (I.inputAt E h x)
    have pd : 0 < d := Real.exp_pos _
    have here : x ∈ E.field.core.realDomain := tail.inside _ (Z.anchors.admissible i)
    have back : E.history.value (.monomial (-((ν ∘ Fin.cast same.symm) ∘ Fin.cast dim))) x = d⁻¹ := by
      rw [monomialValue_neg, h.monomial_back dim _ x here]
    have prod : E.history.value H x * d⁻¹ = (v x)⁻¹ := by
      rw [← back]
      exact read _ here
    have exactProduct := inverse_product_eq pd hv prod
    have value : 0 < v x := pos_of_mul_pos_right (exactProduct.symm ▸ pd) hv.le
    have ld : w i ^ (B + 2) ≤ d := by
      conv_rhs at hl => rw [Endpoint.inputAt_trans h tail]
      exact hl
    have two : w i ^ (B + 2) ≤ 2 * v x := ld.trans
      (exactProduct.symm.le.trans (mul_le_mul_of_nonneg_right hu value.le))
    rw [abs_of_pos value, pow_succ]
    exact (mul_le_mul_of_nonneg_left hs (pow_nonneg hp.le _)).trans (by linarith)
  obtain ⟨close, grow⟩ := near Z tail fixed
  obtain ⟨inv, old⟩ := close.inverse_from_center grow (frozenSlice_convex _ _)
    (frozenSlice_anchor _ _) lim units one smaller bound
  exact ⟨NearIn.of_room inv room E.field.core.realDomain_open
    (fun _ x hx => (read x hx).symm) (fun _ _ _ => rfl) (pos.mono fun _ hi => hi.le), old⟩

#print axioms ordinaryJets.inverse

end Hilbert16.CleanRoom.LiftRequest
