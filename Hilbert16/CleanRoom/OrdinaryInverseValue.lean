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
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LiftedThrough
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.OrdinaryOpening
import Hilbert16.CleanRoom.OrdinaryReciprocal
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.RelativeScalar
import Hilbert16.CleanRoom.ReplaySites
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SectionEmbedding
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StoredTaylorUnit
import Hilbert16.CleanRoom.ThicknessResponse
import Hilbert16.CleanRoom.TrackPrefix
/-! # The real estimate after multiplying by an inverted monomial

Pay the power loss of the current reciprocal at the argument
of each ordinary variation. This turns the relative error of
the computed unit into the absolute error of the product.
Source: `05-elimination.tex:283–314,439–493`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r B accuracy : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E U : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {h : I.Earlier E} {ν : Space J.m} {p : CommonInputs U E R.mode.fresh}
  {u : Space (U.n + U.k) → ℝ} {H : PacketFormula (E.d + 1) E.n E.m E.k}

theorem scale_inverse_error {d v a K w : ℝ} {b t : ℕ} (pos : 0 < d) (hw : 0 < w)
    (bound : w ^ b ≤ d) (hk : 0 < K) (err : |v - a / d⁻¹| ≤ K * w ^ (b + t)) :
    |v * d⁻¹ - a| ≤ K * w ^ t := by
  rw [div_inv_eq_mul, pow_add, mul_comm (w ^ b), ← mul_assoc] at err
  have eq : v * d⁻¹ - a = (v - a * d) / d := by
    rw [sub_div, mul_div_cancel_right₀ _ pos.ne', div_eq_mul_inv]
  rw [eq, abs_div, abs_of_pos pos, div_le_iff₀ pos]
  exact err.trans (mul_le_mul_of_nonneg_left bound (mul_pos hk (pow_pos hw _)).le)

set_option maxHeartbeats 1500000 in
theorem ordinaryRelative.inverse_value (calculus : Packages.FormulaPacketClosure source)
    (same : J.m = I.m) (dim : E.m = I.m)
    (low : ∀ᶠ i in atTop, R.referenceTransverse i ^ B ≤ monomialValue J.field ν (R.hit i))
    (near : R.ordinaryRelative h p (B + 2 + accuracy) u
      (-((ν ∘ Fin.cast same.symm) ∘ Fin.cast dim)) H) :
    R.OrdinaryComparison p accuracy u
      (E.history.value (H.mul (.monomial (-((ν ∘ Fin.cast same.symm) ∘ Fin.cast dim))))) := by
  obtain ⟨r, _, K, hr, _, hK, bound⟩ := near
  let a := ν ∘ Fin.cast same.symm
  let v := E.history.value (H.mul (.monomial (-(a ∘ Fin.cast dim))))
  let check (x : Space (E.n + E.k)) :=
    let y := I.inputAt E h x
    x ∈ E.field.core.realDomain ∧ p.project x ∈ U.field.core.realDomain ∧
    y ∈ I.field.core.realDomain ∧ 0 < R.widthPower y ∧
    ‖v x - u (p.project x)‖ ≤ K * R.widthPower y ^ accuracy
  suffices box : ∃ r : ℝ, 0 < r ∧ ∀ᶠ i in atTop, ∀ x, dist (E.field.ordinaryInput x) E.b < r →
      E.field.freeInput x = E.field.freeInput (E.anchors.point i) → check x by
    obtain ⟨s, hs, ev⟩ := box
    exact ⟨h, s, K, hs, hK, ev⟩
  apply E.ordinary_of_suffix
  intro Z tail fixed
  have power := ordinary_lower calculus same (h.trans tail) low
  have large := (Endpoint.indexAt_strictMono tail).tendsto_atTop
  filter_upwards [power, large.eventually bound, tail.tracks_anchors.2.1.eventually
    (ball_mem_nhds _ hr)] with i hi hb ho
  let x := E.inputAt Z tail (Z.anchors.point i)
  let y := I.inputAt E h x
  let d := monomialValue I.field a y
  obtain ⟨here, there, inside, pos, _, _, err⟩ := hb x ho (fixed i)
  have read : E.history.value (.monomial (-(a ∘ Fin.cast dim))) x = d⁻¹ := by
    rw [monomialValue_neg, h.monomial_back dim a x here]
  have hw : R.widthPower y ^ (B + 2) ≤ d := by
    unfold currentPower at hi
    rw [Endpoint.inputAt_trans h tail] at hi
    exact hi
  refine ⟨here, there, inside, pos, ?_⟩
  rw [Real.norm_eq_abs]
  change |E.history.value H x * E.history.value (.monomial (-(a ∘ Fin.cast dim))) x -
    u (p.project x)| ≤ K * R.widthPower y ^ accuracy
  rw [read]
  change |E.history.value H x - u (p.project x) /
      E.history.value (.monomial (-(a ∘ Fin.cast dim))) x| ≤
      K * R.widthPower y ^ (B + 2 + accuracy) at err
  rw [read] at err
  exact scale_inverse_error (Real.exp_pos _) pos hw hK err

theorem ordinaryInputs.weaken (calculus : Packages.FormulaPacketClosure source)
    {old : J.Earlier U} {proj : CommonInputs J I 1} {time : ℕ → ℕ} {more : ℕ}
    (prior : R.ordinaryInputs h old p proj more) (equation : R.openingEquation h time)
    (le : accuracy ≤ more) : R.ordinaryInputs h old p proj accuracy := by
  intro Z tail fixed
  obtain ⟨lim, pos, _⟩ := equation.current calculus tail
  filter_upwards [prior Z tail fixed, pos, lim.eventually (ge_mem_nhds one_pos)] with i hi hp hs
  exact hi.trans (pow_le_pow_of_le_one hp.le hs le)

#print axioms ordinaryInputs.weaken
#print axioms scale_inverse_error
#print axioms ordinaryRelative.inverse_value

end Hilbert16.CleanRoom.LiftRequest
