import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveAngularPresence
import Hilbert16.CleanRoom.Calculus.ScheduledBandClock
import Hilbert16.CleanRoom.Calculus.ScheduledJetDefect
import Hilbert16.CleanRoom.Calculus.ScheduledJetPrice
import Hilbert16.CleanRoom.Calculus.ScheduledJetWeight
import Hilbert16.CleanRoom.Calculus.ScheduledLocalJets
import Hilbert16.CleanRoom.Calculus.ScheduledSlabInput
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.Retest.FormalArray
import Hilbert16.Separation.RateDefects
/-! # Uniform estimates for the weighted jet difference

The jet and the centered logarithm use the source decomposition
of the given response. The holomorphic multiplier costs one
fixed additional power of the retained scale.
Source: `03-separation.tex:149–205,337–415,435–499`,
`04-calculus.tex:407–489,561–605`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Filter Set Hilbert16.Blueprint Hilbert16.Separation Hilbert16.PacketCalculus
open Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {seed : ∀ i, PacketFlagEvaluation C (A.test i)}
  {s : Bool} {j node : Fin m} {w : List (ComplexDerivativeSlot (n + k))}

set_option maxHeartbeats 3600000 in
theorem JetWeight.bandEstimates (W : JetWeight F node) (O : FlagPacketResponse A seed)
    (rates : CommonFar A A.threshold) (retained : j ≤ node) (hw : w ∈ R.derivatives)
    (label : (s, (⟨j.castSucc, 0⟩ : PacketLabel m)) ∈ R.labels)
    (room : closure R.ordinary.larger ⊆ (C.coefficient true 0).domain) :
    ∃ H price K, BandEstimates O s j (fun i j => W.error (O.evaluation i) s j w) H price K := by
  let B := O.bounds
  have numerical : CommonFar O.family O.family.threshold := by
    intro e he
    obtain ⟨t, ht, eq⟩ := O.family_threshold_expressions e he
    rw [eq]
    exact rates t ht
  obtain ⟨M, M0, term⟩ := terminalJet_bound C room w
  obtain ⟨J, K, names, K0, base, price⟩ := jetDefectEstimate B numerical
    (show 0 ≤ 1 + |W.power| by positivity)
  obtain ⟨L, cl, time⟩ := bandClockThreshold O.family 0
  let H : RateThreshold m := ⟨J.comparisons ++ L.comparisons⟩
  have common : CommonFar A H := names.append cl
  have controls (i : ι) (z : ℂ) (below : z ∈ ((O.family.test i).geometry.room s j).belowSide)
      (ready : H.Ready (A.test i).path z.re) :
      BandClock (O.family.test i) z.re 0 ∧ B.threshold.Ready (O.family.test i).path z.re ∧
        z ∈ (O.evaluation i).domain s ⟨j.castSucc, 0⟩ ∧ J.Ready (O.family.test i).path z.re := by
    obtain ⟨rj, rl⟩ := (RateThreshold.ready_append J L).mp ((O.ready_iff i H z.re).mpr ready)
    have rb := base i _ rj
    have window := (O.family.test i).cut_le_re_of_mem_room below.1
    exact ⟨time i _ ((O.family.test i).geometry.commonStart_lt_of_mem_room below.1) rl, rb,
      (B.coverage i z ⟨window, rb⟩).1 s _ (Or.inl ⟨j, 0, rfl, label, below⟩), rj⟩
  have c0 := B.constant_positive
  refine ⟨H, 4 * |W.power| + (B.constant * (Real.exp 1 + 1) + M), Real.exp (2 * |W.power|) * K,
    common, by positivity, by positivity, ?_, ?_, ?_⟩
  · intro i z below ready
    obtain ⟨_, _, read, _⟩ := controls i z below ready
    exact (W.error_regular _ room below.1 read w).1
  · intro i z below ready
    obtain ⟨clock, rb, read, rj⟩ := controls i z below ready
    let T := O.family.test i
    let d := (((T.geometry.determination s j).logarithm j z).re)
    let e := ‖pathDefect (((O.evaluation i).raw s ⟨j.castSucc, 0⟩).jet w) z‖
    have raw : Real.exp ((1 + |W.power|) * d) * e ≤ K :=
      price i s j (.raw s ⟨j.castSucc, 0⟩) (Or.inl ⟨0, rfl, Or.inl label⟩) w hw j le_rfl z
        ⟨⟨below, T.cut_le_re_of_mem_room below.1, rb⟩, Or.inl ⟨j, 0, rfl, label, below⟩⟩ rj
    rw [(W.error_regular _ room below.1 read w).2, norm_mul]
    calc
      _ ≤ Real.exp d * (Real.exp (2 * |W.power|) * Real.exp (|W.power| * d) * e) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (W.factor_le clock below.1 retained)
          (norm_nonneg _)) (Real.exp_pos _).le
      _ = Real.exp (2 * |W.power|) * (Real.exp ((1 + |W.power|) * d) * e) := by
        rw [add_mul, one_mul, Real.exp_add]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left raw (Real.exp_pos _).le
  · intro i z below ready vertical
    obtain ⟨clock, rb, _⟩ := controls i z below ready
    exact W.vertical B retained hw label below clock rb vertical M0 (term _ _ _ z below.1)

#print axioms JetWeight.bandEstimates

end Hilbert16.CleanRoom.Route
