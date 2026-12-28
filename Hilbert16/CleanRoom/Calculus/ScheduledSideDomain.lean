import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ScheduledWedgeCorrection
import Hilbert16.CleanRoom.Calculus.ScheduledWedgeCover
import Hilbert16.CleanRoom.Calculus.ScheduledWedgeFunctions
import Hilbert16.CleanRoom.Calculus.ScheduledWedgeOrder
import Hilbert16.Separation.AngularClosure
import Hilbert16.Separation.InnerLevels
import Hilbert16.Separation.InnerMaximum
import Hilbert16.Separation.Pending.StateGlueLocal
import Hilbert16.Separation.RawLogarithms
import Hilbert16.Separation.StateGlue
import Hilbert16.Separation.StateSeams
/-! # The cut reaching the side of the outer band

The inner pieces stop at their good contours. The last piece
reaches the closed side on which the improved estimate is
available. The gluing equals this piece near the outer edge.
Source: `03-separation.tex:115–172,270–294,435–481`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Filter Set Hilbert16.Blueprint Hilbert16.Separation
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {R : PacketRequest m n k b} {T : PacketTest F n b R} {p j : Fin m}
  {a x : ℝ} {s : Bool} {z : ℂ} {H : RateThreshold m}

def sideCut (T : PacketTest F n b R) (p : Fin m) (a : ℝ) :=
  innerProxyDomain T.geometry p ∩ {z : ℂ | a < z.re}

theorem sideCut_open (T : PacketTest F n b R) (p : Fin m) (a : ℝ) : IsOpen (sideCut T p a) :=
  (innerProxyDomain_isOpen _ _).inter (isOpen_lt continuous_const Complex.continuous_re)

theorem sideCut_closed (hz : z ∈ closure (sideCut T p a)) :
    a ≤ z.re ∧ ∀ s, signedHeight s z ≤ (T.geometry.room s p).side z.re := by
  refine ⟨closure_lt_subset_le continuous_const Complex.continuous_re
    (closure_mono inter_subset_right hz), ?_⟩
  intro s
  have sub : sideCut T p a ⊆ {v : ℂ | signedHeight s v < (T.geometry.room s p).side v.re} :=
    fun _ h => h.1.2 s
  exact closure_lt_subset_le (continuous_const.mul Complex.continuous_im)
    ((T.geometry.room s p).continuous_side.comp Complex.continuous_re) (closure_mono sub hz)

theorem sideCut_frontier (past : T.geometry.commonStart < a) (hz : z ∈ frontier (sideCut T p a)) :
    z.re = a ∨ ∃ s, signedHeight s z = (T.geometry.room s p).side z.re := by
  obtain ⟨later, below⟩ := sideCut_closed (frontier_subset_closure hz)
  rcases later.eq_or_lt with same|after
  · exact Or.inl same.symm
  right
  by_contra! no
  rw [(sideCut_open _ _ _).frontier_eq] at hz
  exact hz.2 ⟨⟨past.trans after, fun s => lt_of_le_of_ne (below s) (no s)⟩, after⟩

theorem sideCut_mono (T : PacketTest F n b R) (p : Fin m) (le : a ≤ x) :
    sideCut T p x ⊆ sideCut T p a := fun _ h => ⟨h.1, le.trans_lt h.2⟩

theorem goodCut_sideCut (T : PacketTest F n b R) (p : Fin m) (a : ℝ) :
    goodCut T p a ⊆ sideCut T p a := by
  intro v hv
  refine ⟨⟨hv.1.1, ?_⟩, hv.2⟩
  intro s
  have started : (T.geometry.room s p).start < v.re := by rw [T.geometry.common_start]; exact hv.1.1
  linarith [hv.1.2 s, ((T.geometry.room s p).ordered _ started).2.1,
    (T.geometry.room s p).collar_positive _ started, (T.geometry.room s p).side_positive _ started]

theorem sideCut_coupled (hz : z ∈ sideCut T p a) : z ∈ coupledDomain T.geometry (wedgeSign z) p :=
  mem_coupledDomain_of_nonneg_below_outer_side _ _ _ hz.1.1 (wedgeSign_height z) (hz.1.2 _)

theorem sideAboveGood (past : T.geometry.commonStart < z.re)
    (low : (T.geometry.room s p).good z.re ≤ signedHeight s z)
    (high : signedHeight s z ≤ (T.geometry.room s p).side z.re) :
    z ∈ (T.geometry.room s p).fringe := by
  have started : (T.geometry.room s p).start < z.re := by rwa [T.geometry.common_start]
  obtain ⟨left, _, right⟩ := (T.geometry.room s p).ordered z.re started
  have wide := (T.geometry.room s p).side_positive _ started
  have below := (sub_lt_self _ ((T.geometry.room s p).collar_positive _ started)).trans_le low
  exact ⟨⟨started, left.trans below, by linarith⟩, below, high⟩

theorem sideCover (past : T.geometry.commonStart < z.re) (up : 0 ≤ signedHeight s z)
    (below : signedHeight s z ≤ (T.geometry.room s p).side z.re) :
    ∃ j, j ≤ p ∧ z ∈ (T.geometry.room s j).belowSide ∧
      (j < p → signedHeight s z ≤ (T.geometry.room s j).good z.re) := by
  rcases le_total (signedHeight s z) ((T.geometry.room s p).good z.re) with low|high
  · obtain ⟨j, le, hit, top⟩ := wedgeCover past up low
    exact ⟨j, le, hit, fun _ => top⟩
  exact ⟨p, le_rfl, (T.geometry.room s p).fringe_subset_belowSide (sideAboveGood past high below),
    fun lt => (lt_irrefl _ lt).elim⟩

theorem sideOuterPiece (σ : StateSeams T H p) (f : Fin m → ℂ → ℂ)
    (past : T.geometry.commonStart < z.re)
    (low : (T.geometry.room s p).good z.re ≤ signedHeight s z)
    (high : signedHeight s z ≤ (T.geometry.room s p).side z.re) :
    σ.glue s f =ᶠ[𝓝 z] f p := by
  refine (σ.glue_local s f).1 p le_rfl z ⟨(sideAboveGood past low high).1, ?_, fun h => (lt_irrefl _ h).elim⟩
  intro earlier
  let q : Fin m := ⟨p.val - 1, by omega⟩
  have sep := collar_edges_separated T.geometry s past (show q < p from Fin.lt_def.mpr (by unfold q; simp only; omega))
  change (T.geometry.room s q).good z.re + (T.geometry.room s q).collarWidth z.re ≤ signedHeight s z
  linarith [(T.geometry.room s p).collar_positive _ (by rwa [T.geometry.common_start])]

theorem wedgeSign_on_side (past : T.geometry.commonStart < z.re)
    (edge : signedHeight s z = (T.geometry.room s p).side z.re) :
    wedgeSign z = s ∧ (T.geometry.room s p).good z.re < signedHeight s z := by
  have started : (T.geometry.room s p).start < z.re := by rwa [T.geometry.common_start]
  have low : (T.geometry.room s p).good z.re < signedHeight s z := by
    linarith [((T.geometry.room s p).ordered _ started).2.1,
      (T.geometry.room s p).collar_positive _ started, (T.geometry.room s p).side_positive _ started]
  exact ⟨wedgeSign_of_pos (((T.geometry.room s p).collar_small _ started).1.trans low), low⟩

#print axioms sideCut_frontier
#print axioms sideCover
#print axioms sideOuterPiece

end Hilbert16.CleanRoom.Route
