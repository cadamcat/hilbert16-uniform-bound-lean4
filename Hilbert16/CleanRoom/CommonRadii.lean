import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.BoundedOnSuffix
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.CommonModerate
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.ModerateOutput
import Hilbert16.CleanRoom.OutputWidth
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.ReadFormula
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.ReplayLayout
import Hilbert16.CleanRoom.ReplaySites
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SelectedWidthLimit
import Hilbert16.CleanRoom.TrackPrefix
/-! # The common radius at a prescribed power of the width

A ball in the transverse width becomes a ball with the
multiplied exponent in the common width. The ordinary
comparison uses the current width at each independent
argument on a smaller ordinary neighborhood.
Source: `05-elimination.tex:403–435,439–493`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r e' r' acc prec : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E U W : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {V : Segment X I E} {M : Layout V e' r'} {p : CommonInputs U W R.mode.fresh}

theorem hit_radius (R : LiftRequest X I L) (V : Segment X I E) (i j : ℕ) :
    V.hitScale R.ambientReferenceWidth i ^ (R.mode.power * j) =
      V.hitScale R.ambientReferenceTransverse i ^ j := by
  rw [pow_mul]
  exact congrArg (· ^ j) (R.transverse_power _).symm

theorem keeps.hit_accuracy (calculus : Packages.FormulaPacketClosure source)
    (keep : R.keeps M) (high : acc ≤ prec) :
    ∀ᶠ i in atTop, V.hitScale R.ambientReferenceTransverse i ^ prec ≤
      V.hitScale R.ambientReferenceWidth i ^ acc := by
  obtain ⟨time, layout⟩ := keep
  rw [Segment.hitScale, Segment.hitScale, R.alignedTransverse layout, R.alignedWidth layout]
  obtain ⟨_, _, _, _, ht, _⟩ := layout
  filter_upwards [ht.tendsto_atTop.eventually (R.transverse_le_width calculus)] with i hi
  exact (pow_le_pow_of_le_one hi.1.le hi.2.2 high).trans (pow_le_pow_left₀ hi.1.le hi.2.1 _)

theorem ordinary_power_small (R : LiftRequest X I L)
    (calculus : Packages.FormulaPacketClosure source) (h : I.Earlier W) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ a in atTop, ∀ x, dist (W.field.ordinaryInput x) W.b < r →
      W.field.freeInput x = W.field.freeInput (W.anchors.point a) →
      R.width.current I (I.inputAt W h x) ^ R.mode.power ≤ 1 := by
  apply W.ordinary_of_suffix
  intro Z tail _
  have g := h.trans tail
  obtain ⟨positive, lim⟩ := R.regular.vanishes_tracking calculus g.tracks_anchors
    (Eventually.of_forall fun i => g.inside _ (Z.anchors.admissible i))
  filter_upwards [positive, lim.eventually (ge_mem_nhds one_pos)] with i hi small
  have bound := pow_le_one₀ (n := R.mode.power) hi.le small
  rw [Endpoint.inputAt_trans h tail] at bound
  exact bound

theorem OrdinaryComparison.lower (calculus : Packages.FormulaPacketClosure source)
    {Z : Type} [NormedAddCommGroup Z]
    {f : Space (U.n + U.k) → Z} {g : Space (W.n + W.k) → Z}
    (cmp : R.OrdinaryComparison p prec f g) (high : acc ≤ prec) :
    R.OrdinaryComparison p acc f g := by
  obtain ⟨h, r, K, hr, hK, near⟩ := cmp
  obtain ⟨s, hs, small⟩ := R.ordinary_power_small calculus h
  refine ⟨h, min r s, K, lt_min hr hs, hK, ?_⟩
  filter_upwards [near, small] with i hi hu x hx free
  obtain ⟨dom, target, inside, pos, err⟩ := hi x (hx.trans_le (min_le_left _ _)) free
  have le := hu x (hx.trans_le (min_le_right _ _)) free
  exact ⟨dom, target, inside, pos,
    err.trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one pos.le le high) hK.le)⟩

#print axioms hit_radius
#print axioms keeps.hit_accuracy
#print axioms ordinary_power_small
#print axioms OrdinaryComparison.lower

end Hilbert16.CleanRoom.LiftRequest
