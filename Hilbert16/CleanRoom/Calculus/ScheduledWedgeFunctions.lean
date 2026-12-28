import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.NormalizationGrowth
import Hilbert16.CleanRoom.Calculus.OtherSign
import Hilbert16.CleanRoom.Calculus.ScheduledJetWeight
import Hilbert16.CleanRoom.Calculus.ScheduledLocalJets
import Hilbert16.CleanRoom.Calculus.SegmentTaylor
import Hilbert16.CleanRoom.Calculus.ServedBandReads
import Hilbert16.PacketCalculus.TriangularAnalytic
import Hilbert16.Retest.FormalArray
import Hilbert16.Separation.Pending.FirstBandLogAnalytic
/-! # The common analytic functions on the first wedge

The two raw evaluations have the same central germ wherever their
domains overlap. This identifies every jet, including at the real
line. The root backgrounds also give a single logarithmic coordinate.
Source: `03-separation.tex:115–147,270–284`,
`04-calculus.tex:95–109,141–158,356–402,561–605`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Filter Set Hilbert16.Blueprint Hilbert16.Separation Hilbert16.PacketCalculus
open Hilbert16.CleanRoom.Series Hilbert16.CleanRoom.ScaleLoss
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
  {T : PacketTest F n b R} {s : Bool} {j node : Fin m} {z : ℂ}

def wedgeSign (z : ℂ) : Bool := if 0 ≤ z.im then true else false

theorem wedgeSign_height (z : ℂ) : 0 ≤ signedHeight (wedgeSign z) z := by
  unfold wedgeSign
  split <;> simp [signedHeight, lateralSign] <;> linarith

theorem wedge_analytic (f : Bool → ℂ → ℂ)
    (both : ∀ s, 0 ≤ signedHeight s z → AnalyticAt ℂ (f s) z)
    (same : z.im = 0 → f true =ᶠ[𝓝 z] f false) :
    AnalyticAt ℂ (fun w => f (wedgeSign w) w) z := by
  rcases lt_trichotomy 0 z.im with up | eq | down
  · apply (both true (by simpa [signedHeight, lateralSign] using up.le)).congr
    filter_upwards [Complex.continuous_im.continuousAt.eventually (lt_mem_nhds up)] with w hw
    simp [wedgeSign, hw.le]
  · apply (both true (by simp [signedHeight, ← eq])).congr
    filter_upwards [same eq.symm] with w hw
    unfold wedgeSign
    split <;> first | rfl | exact hw
  · apply (both false (by simp [signedHeight, lateralSign]; linarith)).congr
    filter_upwards [Complex.continuous_im.continuousAt.eventually (gt_mem_nhds down)] with w hw
    simp [wedgeSign, not_le.mpr hw]

theorem rootJet_analytic (E : PacketEvaluation C T) (first : j.val = 0)
    (hz : z ∈ (T.geometry.room s j).domain) (read : z ∈ E.domain s ⟨j.castSucc, 0⟩)
    (w : List (ComplexDerivativeSlot (n + k))) :
    AnalyticAt ℂ ((E.raw s ⟨j.castSucc, 0⟩).jet w) z := by
  rw [zero_prefix_root j first] at read ⊢
  let L := C.raw s (PacketLabel.root m)
  obtain ⟨U, r, openU, mem, _, same⟩ := (E.raw s (PacketLabel.root m)).locally_represented z read
  have jets := analyticOnNhd_complexIndependentJet (L.domain_open r)
    (raw_root_analytic C.toPacketAtlas s r) w _ (same z ⟨mem, read⟩).1
  have input := PacketTest.input_analyticAt T (T.room_ordinary_range hz).1 (T.geometry.path_domain s j hz)
  apply (jets.comp input).congr
  filter_upwards [openU.mem_nhds mem, (E.domain_open s _).mem_nhds read] with y hU hy
  exact ((same y ⟨hU, hy⟩).2 w).symm

theorem rootJet_eq (E : PacketEvaluation C T) (first : j.val = 0)
    (read : z ∈ E.domain true ⟨j.castSucc, 0⟩) (read' : z ∈ E.domain false ⟨j.castSucc, 0⟩)
    (w : List (ComplexDerivativeSlot (n + k))) :
    (E.raw true ⟨j.castSucc, 0⟩).jet w z = (E.raw false ⟨j.castSucc, 0⟩).jet w z := by
  obtain ⟨r⟩ := exists_representative (E.raw true ⟨j.castSucc, 0⟩) read
  obtain ⟨r'⟩ := exists_representative (E.raw false ⟨j.castSucc, 0⟩) read'
  rw [evaluation_jet _ read r, evaluation_jet _ read' r']
  have lift := (E.raw_lift true j 0).trans (first_lift E.flagAtoms.toPacketFlagEvaluation true false first)
  have lift' := E.raw_lift false j 0
  revert r r'
  rw [lift, lift']
  intro r r'
  exact (jet_congr (root_signs_at C.toPacketAtlas (α := ⟨j.castSucc, 0⟩) (Fin.ext first) r r') w).eq_of_nhds

def wedgeLog (T : PacketTest F n b R) (j : Fin m) (z : ℂ) : ℂ :=
  (T.geometry.determination (wedgeSign z) j).logarithm j z

theorem wedgeLog_analytic (E : PacketEvaluation C T) (first : j.val = 0)
    (room : ∀ s, 0 ≤ signedHeight s z → z ∈ (T.geometry.room s j).domain) :
    AnalyticAt ℂ (wedgeLog T j) z := by
  apply wedge_analytic (fun s => (T.geometry.determination s j).logarithm j)
    (fun s h => firstBand_logarithm_analyticAt E s first (room s h) j)
  intro eq
  have near (s) : (T.geometry.room s j).domain ∈ 𝓝 z := by
    have cont : Continuous (signedHeight s) := continuous_const.mul Complex.continuous_im
    have opened : IsOpen (T.geometry.room s j).domain :=
      (isOpen_lt continuous_const Complex.continuous_re).inter
        ((isOpen_lt ((T.geometry.room s j).continuous_lower.comp Complex.continuous_re) cont).inter
          (isOpen_lt cont ((T.geometry.room s j).continuous_upper.comp Complex.continuous_re)))
    exact opened.mem_nhds (room s (by simp [signedHeight, eq]))
  filter_upwards [near true, near false] with y hy hy'
  exact first_logarithms E.flagAtoms.toPacketFlagEvaluation first hy hy' j

def JetWeight.wedge (W : JetWeight F node) (E : PacketEvaluation C T) (j : Fin m)
    (w : List (ComplexDerivativeSlot (n + k))) (z : ℂ) : ℂ := W.error E (wedgeSign z) j w z

theorem JetWeight.wedge_analytic (W : JetWeight F node) (E : PacketEvaluation C T) (first : j.val = 0)
    (coeff : closure R.ordinary.larger ⊆ (C.coefficient true 0).domain)
    (room : ∀ s, 0 ≤ signedHeight s z → z ∈ (T.geometry.room s j).domain)
    (read : ∀ s, 0 ≤ signedHeight s z → z ∈ E.domain s ⟨j.castSucc, 0⟩)
    (w : List (ComplexDerivativeSlot (n + k))) : AnalyticAt ℂ (W.wedge E j w) z := by
  apply Hilbert16.CleanRoom.Route.wedge_analytic (fun s => W.error E s j w)
  · intro s up
    exact (W.analytic T.path z (T.geometry.path_domain s j (room s up))).mul
      ((rootJet_analytic E first (room s up) (read s up) w).sub (terminalJet_analytic coeff (room s up) w))
  · intro eq
    have near (s) := (E.domain_open s _).mem_nhds (read s (by simp [signedHeight, eq]))
    filter_upwards [near true, near false] with y hy hy'
    unfold error jetError
    rw [rootJet_eq E first hy hy' w]

#print axioms wedgeLog_analytic
#print axioms JetWeight.wedge_analytic

end Hilbert16.CleanRoom.Route
