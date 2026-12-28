import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PacketStartRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Tools.JointLawAnalyticNativeHistories
import Hilbert16.CleanRoom.Tools.JointLawPolynomialCertifiedStart
import Hilbert16.CleanRoom.Tools.JointLawPolynomialHistoryAdvance
/-! # Prescribed starts of the linked native analytic histories -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.OneRateLayers.PathSupply
open private concatenatePath from Hilbert16.CleanRoom.Tools.JointLawPolynomialHistoryAdvance

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C Out : PacketCore Tag F n b} {Ctx : PacketData C}
  {growth : PacketRequest m n k b → ℝ}

/-- The measured analytic state admits the prescribed later start at
the moved anchor, retaining its original native history, band
marks and good contours, and its own fixed request growth.
Source: 03-separation.tex:91–112,142–147,191–205;
04-calculus.tex:34–77,95–158,288–304. -/
def AnalyticNativeHistory.withStartRestriction (h : AnalyticNativeHistory (K := Out) Ctx growth)
    {start anchor : ℝ}
    (Q : PacketFamilyStartRestriction h.state.family h.state.evaluation h.state.bounds (fun _ => start) (fun _ => anchor))
    (laterStart : (h.state.family.test ()).geometry.commonStart ≤ start)
    (laterAnchor : (h.state.family.test ()).workingAnchor ≤ anchor) :
    AnalyticNativeHistory (K := Out) Ctx growth := by
  let H : PacketPathState Out := ⟨h.state.request, Q.controlled.family, Q.evaluation, Q.differentiated.bounds⟩
  let restricted := Q.controlled.tests ()
  have path : SamePacketPath (h.state.family.test ()) (H.family.test ()) := by
    change SamePacketPath (h.state.family.test ()) (Q.controlled.family.test ())
    unfold SamePacketPath
    rw [restricted.path, restricted.ordinary]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨H, h.native, ?_, fun L paid => Q.growth L _ (h.growth L paid)⟩
  refine ⟨concatenatePath h.origin.path path,
    (h.origin.anchor.trans laterAnchor).trans_eq restricted.anchor.symm,
    (h.origin.start.trans laterStart).trans_eq restricted.start.symm,
    (Q.agreement ()).lifts.trans h.origin.lifts, ?_, ?_⟩
  · intro j
    exact (congrFun restricted.epsilon j).trans (h.origin.angles j)
  · intro sign j u past
    exact (congrFun (restricted.rooms sign j).2.1 u).trans
      (h.origin.good sign j u (laterStart.trans_lt (restricted.start ▸ past)))

#print axioms AnalyticNativeHistory.withStartRestriction
end Hilbert16.CleanRoom.JointGrowth
