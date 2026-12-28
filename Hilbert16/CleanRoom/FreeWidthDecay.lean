import Hilbert16.Blueprint.Elimination.NearJets
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.BoundedOnSuffix
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaResult
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.FreeSliceDecay
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.PrefixScale
import Hilbert16.CleanRoom.RawFormation
import Hilbert16.CleanRoom.ReadFormula
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SelectedWidthLimit
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoredTaylorUnit
import Hilbert16.CleanRoom.ThicknessResponse
import Hilbert16.CleanRoom.TrackGrowth
import Hilbert16.CleanRoom.TrackPrefix
import Hilbert16.CleanRoom.TrackingPartials
import Hilbert16.Retest.PrefixSupport
/-! # Vanishing of the initial width on independent slices

The old chart unit has a uniform bound along ordinary
variations. The old monomial is the same current monomial
after each change of coordinates, including each solve.
Source: `05-elimination.tex:264–281,295–317,439–493`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}

theorem Width.Regular.bound_on_slice {v : StageWidth I}
    (reg : v.Regular I) (calculus : Packages.FormulaPacketClosure source) (h : I.Earlier E) :
    ∃ K : ℝ, ∀ᶠ t in 𝓝 E.b, ∀ᶠ i in atTop,
      |I.history.value v.unit (I.inputAt E h (E.freeSlice t i))| ≤ K := by
  obtain ⟨c, _, lim⟩ := reg.2.2
  obtain ⟨ok, result, _⟩ := (calculus.1 I).1 v.unit reg.1
  have pos := result.2.2.2 reg.2.1
  have lower (Z : Endpoint source) (tail : E.Earlier Z) (_ : tail.fixedFree) :
      ∀ᶠ i in atTop, |I.history.value v.unit (I.inputAt E h
        (E.inputAt Z tail (Z.anchors.point i)))| ≤ |c| + 1 := by
    have read := h.trans tail
    have conv := I.history.tendsto_value_tracking v.unit ok pos result.1 read.tracks_anchors
      (Eventually.of_forall fun i => read.inside _ (Z.anchors.admissible i))
      (lim.comp read.tracks_anchors.1)
    rw [Endpoint.inputAt_trans h tail] at conv
    exact conv.abs.eventually (ge_mem_nhds (lt_add_one _))
  obtain ⟨d, hd, bound⟩ := E.ordinary_of_suffix
    (fun x => |I.history.value v.unit (I.inputAt E h x)| ≤ |c| + 1) lower
  refine ⟨|c| + 1, ?_⟩
  filter_upwards [ball_mem_nhds _ hd] with t ht
  filter_upwards [bound] with i hi
  exact hi _ (by rw [E.freeSlice_ordinary]; exact mem_ball.mp ht) (E.freeSlice_free t i)

theorem LiftRequest.widthPower_slice (R : LiftRequest X I L)
    (calculus : Packages.FormulaPacketClosure source) (h : I.Earlier E) :
    ∀ᶠ t in 𝓝 E.b, Tendsto (R.widthPower ∘ I.inputAt E h ∘ E.freeSlice t) atTop (𝓝 0) := by
  have same := h.current.choose
  let ν := R.width.exponent ∘ Fin.cast same
  have strict : 0 < exponentOfCoordinates E.m ν := by
    have pull {M N : ℕ} (hm : M = N) (γ : Space N) :
        0 < exponentOfCoordinates M (γ ∘ Fin.cast hm) ↔ 0 < exponentOfCoordinates N γ := by
      subst N
      rfl
    exact (pull same R.width.exponent).mpr R.width.strict
  obtain ⟨K, bounded⟩ := R.regular.bound_on_slice calculus h
  filter_upwards [bounded, E.freeSlice_domain, E.freeSlice_monomial calculus ν strict]
    with t bound inside vanish
  have decay : Tendsto (R.width.current I ∘ I.inputAt E h ∘ E.freeSlice t) atTop (𝓝 0) := by
    have tiny := vanish.const_mul K
    rw [mul_zero] at tiny
    refine squeeze_zero_norm' ?_ tiny
    filter_upwards [bound] with i hi
    let x := E.freeSlice t i
    change ‖I.history.value R.width.unit (I.inputAt E h x) *
        monomialValue I.field R.width.exponent (I.inputAt E h x)‖ ≤ K * monomialValue E.field ν x
    rw [h.monomial_back same _ x (inside i), Real.norm_eq_abs, abs_mul,
      abs_of_pos (show 0 < monomialValue I.field R.width.exponent (I.inputAt E h x) from Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_right hi (Real.exp_pos _).le
  have powered := decay.pow R.mode.power
  rw [zero_pow R.power_pos.ne'] at powered
  exact powered

#print axioms Width.Regular.bound_on_slice
#print axioms LiftRequest.widthPower_slice

end Hilbert16.CleanRoom
