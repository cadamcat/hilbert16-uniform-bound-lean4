import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.ReverseTaylor
import Hilbert16.Blueprint.Elimination.TaylorAtoms.TransverseCenter
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.BoundedOnSuffix
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LiftedThrough
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.OrdinaryOpening
import Hilbert16.CleanRoom.OrdinaryPolynomial
import Hilbert16.CleanRoom.OrdinaryProjection
import Hilbert16.CleanRoom.ReadFormula
import Hilbert16.CleanRoom.ReplaySites
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SectionEmbedding
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.ThicknessResponse
import Hilbert16.CleanRoom.TrackedRegime
/-! # Estimate on the ordinary room for a stored Taylor expression

The projected input is compared at exactly the same free values
for each variation of the ordinary coordinates. Take a single
radius after comparing the stored polynomial on every such
selection of variations.
Source: `05-elimination.tex:264–281,307–332,439–493`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r accuracy depth : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E U : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {time s : ℕ → ℕ} {h : I.Earlier E} {old : J.Earlier U}
  {p : CommonInputs U E R.mode.fresh} {proj : CommonInputs J I 1}

set_option maxHeartbeats 1500000 in
theorem ordinaryInputs.stored (calculus : Packages.FormulaPacketClosure source)
    (equation : R.openingEquation h time)
    (track : Tracks U.anchors.point U.b (p.project ∘ E.anchors.point) s)
    (inside : ∀ᶠ i in atTop, p.project (E.anchors.point i) ∈ U.field.core.realDomain)
    (prior : R.ordinaryInputs h old p proj (accuracy + 1)) (hd : accuracy < depth)
    (f : PacketFormula (I.d + 1) I.n I.m I.k)
    (ok' : (I.history.packet f).isSome) (pf : ((I.history.packet f).get ok').Positive)
    (g : PacketFormula (J.d + 1) J.n J.m J.k)
    (ok : (J.history.packet g).isSome) (pg : ((J.history.packet g).get ok).Positive)
    (atZero : ∀ x, proj.project x ∈ J.field.core.realDomain →
      J.history.value g (proj.project x) =
        I.history.value f (transverseCenter R.augmented.transverseIndex x))
    (u : Space (U.n + U.k) → ℝ)
    (oldValue : ∀ x ∈ U.field.core.realDomain, u x = J.history.value g (J.inputAt U old x))
    (v : Space (E.n + E.k) → ℝ)
    (read : ∀ x ∈ E.field.core.realDomain,
      v x = reverseTaylor R.augmented.transverseIndex depth (I.history.value f) (I.inputAt E h x)) :
    R.OrdinaryComparison p accuracy u v := by
  let check (x : Space (E.n + E.k)) :=
    let y := I.inputAt E h x
    x ∈ E.field.core.realDomain ∧ p.project x ∈ U.field.core.realDomain ∧
    y ∈ I.field.core.realDomain ∧ 0 < R.widthPower y ∧
    ‖v x - u (p.project x)‖ ≤ 2 * R.widthPower y ^ accuracy
  suffices box : ∃ r : ℝ, 0 < r ∧ ∀ᶠ i in atTop, ∀ x, dist (E.field.ordinaryInput x) E.b < r →
      E.field.freeInput x = E.field.freeInput (E.anchors.point i) → check x by
    obtain ⟨r, hr, ev⟩ := box
    exact ⟨h, r, 2, hr, by norm_num, ev⟩
  apply E.ordinary_of_suffix
  intro Z tail fixed
  obtain ⟨tr, admitted⟩ := fixed.projection track inside
  obtain ⟨lim, pos, size⟩ := equation.current calculus tail
  have cmp := R.augmented.ordinary_section (h := h) tail tr admitted lim pos size
    (prior Z tail fixed) hd f ok' pf g ok pg atZero u oldValue
  filter_upwards [admitted, pos, cmp] with i hi hp hc
  have here := tail.inside _ (Z.anchors.admissible i)
  have eq : I.inputAt Z (h.trans tail) (Z.anchors.point i) =
      I.inputAt E h (E.inputAt Z tail (Z.anchors.point i)) := by
    rw [Endpoint.inputAt_trans h tail]
    rfl
  refine ⟨here, hi, h.inside _ here, ?_, ?_⟩
  · rw [← eq]
    exact hp
  · rw [Real.norm_eq_abs, read _ here]
    unfold currentPower at hc
    rw [eq] at hc
    exact hc

#print axioms ordinaryInputs.stored

end Hilbert16.CleanRoom.LiftRequest
