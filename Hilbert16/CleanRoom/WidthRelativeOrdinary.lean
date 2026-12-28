import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.BoundedOnSuffix
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.OrdinaryInverseValue
import Hilbert16.CleanRoom.OrdinaryOpening
import Hilbert16.CleanRoom.ReadFormula
import Hilbert16.CleanRoom.RegularFactorRoom
import Hilbert16.CleanRoom.RelativeScalar
import Hilbert16.CleanRoom.ReplaySites
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StoredTaylorUnit
import Hilbert16.CleanRoom.ThicknessResponse
/-! # Dividing a width comparison at the actual ordinary arguments

The power bound for the width factor is tested with
the current background of each independent argument.
A fixed loss in the comparison accuracy pays for the
division throughout an ordinary neighborhood.
Source: `05-elimination.tex:295–306,439–493,508–526`. -/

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
  {h : I.Earlier E} {p : CommonInputs U E R.mode.fresh} {ν : Space J.m}
  {f : Space (U.n + U.k) → ℝ} {v : StageWidth E}

private theorem divide_absolute {d v a K w : ℝ} {b t : ℕ} (pos : 0 < d) (hw : 0 < w)
    (low : w ^ b ≤ d) (hk : 0 < K) (err : |v * d - a| ≤ K * w ^ (b + t)) :
    |v - a / d| ≤ K * w ^ t := by
  have eq : v - a / d = (v * d - a) / d := by rw [sub_div, mul_div_cancel_right₀ _ pos.ne']
  rw [eq]
  rw [abs_div, abs_of_pos pos, div_le_iff₀ pos]
  rw [pow_add, mul_comm (w ^ b), ← mul_assoc] at err
  exact err.trans (mul_le_mul_of_nonneg_left low (mul_pos hk (pow_pos hw _)).le)

theorem ordinaryRelative.width (calculus : Packages.FormulaPacketClosure source)
    (h : I.Earlier E) (same : J.m = I.m) (dim : E.m = I.m)
    (low : ∀ᶠ i in atTop, R.referenceTransverse i ^ B ≤ monomialValue J.field ν (R.hit i))
    (reg : v.Regular E) (exp : v.exponent = (ν ∘ Fin.cast same.symm) ∘ Fin.cast dim)
    (near : R.OrdinaryComparison p (B + 2 + accuracy) f (v.current E)) :
    R.ordinaryRelative h p accuracy f v.exponent v.unit := by
  obtain ⟨_, r, K, hr, hK, bound⟩ := near
  obtain ⟨s, ε, K', hs, he, hK', bounded⟩ := reg.ordinary_bounds calculus
  have cmp : ∃ t : ℝ, 0 < t ∧ ∀ᶠ i in atTop, ∀ x, dist (E.field.ordinaryInput x) E.b < t →
      E.field.freeInput x = E.field.freeInput (E.anchors.point i) →
      R.widthPower (I.inputAt E h x) ^ (B + 2) ≤ monomialValue E.field v.exponent x := by
    apply E.ordinary_of_suffix
    intro W tail _
    filter_upwards [ordinary_lower calculus same (h.trans tail) low] with i hi
    rw [exp, h.monomial_back dim _ _ (tail.inside _ (W.anchors.admissible i))]
    unfold currentPower at hi
    rw [Endpoint.inputAt_trans h tail] at hi
    exact hi
  obtain ⟨t, ht, division⟩ := cmp
  refine ⟨min (min r s) t, ε, max K K', lt_min (lt_min hr hs) ht, he,
    hK.trans_le (le_max_left _ _), ?_⟩
  filter_upwards [bound, bounded, division] with i hi hb hd x hx fixed
  have small := hx.trans_le (min_le_left _ _)
  obtain ⟨here, there, inside, pos, err⟩ := hi x (small.trans_le (min_le_left _ _)) fixed
  obtain ⟨lower, upper⟩ := hb x (small.trans_le (min_le_right _ _)) fixed
  have charge := hd x (hx.trans_le (min_le_right _ _)) fixed
  rw [Real.norm_eq_abs] at err
  refine ⟨here, there, inside, pos, lower, upper.trans (le_max_right _ _), ?_⟩
  exact (divide_absolute (v := E.history.value v.unit x) (a := f (p.project x))
    (t := accuracy) (Real.exp_pos _) pos charge hK err).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg pos.le _))

#print axioms ordinaryRelative.width

end Hilbert16.CleanRoom.LiftRequest
