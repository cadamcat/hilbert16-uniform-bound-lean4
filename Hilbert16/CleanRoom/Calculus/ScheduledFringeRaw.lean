import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ScheduledFringeGate
import Hilbert16.CleanRoom.Calculus.ScheduledFringePhase
import Hilbert16.CleanRoom.Calculus.ScheduledFringeRoom
import Hilbert16.CleanRoom.Calculus.ScheduledFringeScale
import Hilbert16.CleanRoom.Calculus.ScheduledLocalJets
import Hilbert16.PacketCalculus.OutputEstimates
import Hilbert16.PacketCalculus.TriangularAnalytic
import Hilbert16.Separation.GoodPhase
/-! # The next-band jet above the entering collar

Request the label on its whole band. This gives a smooth raw
jet on the part of the transfer disc above the join, with both
its regular and exceptional growth paid by the previous cost.
Source: `03-separation.tex:115–172,1053–1115`, `04-calculus.tex:95–109,494–537`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Filter Set Hilbert16.Blueprint Hilbert16.Separation Hilbert16.PacketCalculus
open Hilbert16.InversePackets.DatumEstimates
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {δ M : ℝ} {j q : Fin m} {s : Bool} {z : ℂ} {T : PacketTest F n b R}

theorem fringeJet_smooth (E : PacketEvaluation C T) (hz : z ∈ (T.geometry.room s j).domain)
    (label : PacketLabel m) (read : z ∈ E.domain s label) (w : List (ComplexDerivativeSlot (n + k))) :
    ContDiffAt ℝ 1 ((E.raw s label).jet w) z := by
  let L := C.raw s label
  obtain ⟨U, r, openU, mem, _, same⟩ := (E.raw s label).locally_represented z read
  have jets := (smooth_jet_contDiffOn _ _ (L.domain_open r) (L.smooth r) w).contDiffAt
    ((L.domain_open r).mem_nhds (same z ⟨mem, read⟩).1)
  have input := PacketTest.input_analyticAt T (T.room_ordinary_range hz).1 (T.geometry.path_domain s j hz)
  refine ((jets.of_le (by simp : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).comp z
    (input.contDiffAt.restrict_scalars ℝ)).congr_of_eventuallyEq ?_
  filter_upwards [openU.mem_nhds mem, (E.domain_open s _).mem_nhds read] with y hU hy
  exact (same y ⟨hU, hy⟩).2 w

theorem FringeLevel.room (h : FringeLevel T j q z.re M δ)
    (low : (T.geometry.room s j).good z.re ≤ signedHeight s z)
    (width : signedHeight s z ≤ (T.geometry.room s j).good z.re + 256 / T.path.rate j z.re ^ 2) :
    z ∈ (T.geometry.room s q).belowSide ∧
      ((T.geometry.determination s q).scale q z).re ≤ δ * T.path.joinCost j z.re := by
  have mem := (h.phase s).room low width
  have cost := (h.phase s).nextScale low width
  rw [atHeight_signedHeight] at mem cost
  have nonneg : 0 ≤ T.path.joinCost j z.re := div_nonneg (Real.exp_pos _).le ((h.phase s).positive _).le
  exact ⟨mem, cost.trans (mul_le_mul_of_nonneg_right h.small nonneg)⟩

theorem fringeRaw (B : DifferentiatedPacketBounds A E) (i : ι) (α : Space q.val)
    (label : (s, (⟨q.castSucc, α⟩ : PacketLabel m)) ∈ R.labels)
    (w) (hw : w ∈ R.derivatives) (ready : B.threshold.Ready (A.test i).path z.re)
    (level : FringeLevel (A.test i) j q z.re M δ)
    (low : ((A.test i).geometry.room s j).good z.re ≤ signedHeight s z)
    (width : signedHeight s z ≤ ((A.test i).geometry.room s j).good z.re + 256 / (A.test i).path.rate j z.re ^ 2) :
    let f := ((E i).raw s ⟨q.castSucc, α⟩).jet w
    ContDiffAt ℝ 1 f z ∧ ‖f z‖ ≤ Real.exp (2 * B.constant * δ * (A.test i).path.joinCost j z.re) := by
  intro f
  let T := A.test i
  obtain ⟨hit, small⟩ := level.room low width
  have win : T.InWindow B.threshold z.re := ⟨T.cut_le_re_of_mem_room hit.1, ready⟩
  have demand : T.MainDemandAt R s ⟨q.castSucc, α⟩ z := Or.inl ⟨q, α, rfl, label, hit⟩
  have cover := (B.coverage i z win).1 _ _ demand
  refine ⟨fringeJet_smooth _ hit.1 _ cover w, ?_⟩
  have growth := B.raw_growth i s q α w hw z ⟨⟨hit, win⟩, demand⟩
  refine (le_max_right 1 ‖f z‖).trans ((Real.log_le_iff_le_exp
    (one_pos.trans_le (le_max_left 1 ‖f z‖))).mp ?_)
  exact growth.trans ((add_le_add (mul_le_mul_of_nonneg_left small B.constant_positive.le)
    (mul_le_mul_of_nonneg_left level.loss B.constant_positive.le)).trans_eq (by ring))

#print axioms FringeLevel.room
#print axioms fringeRaw

end Hilbert16.CleanRoom.Route
