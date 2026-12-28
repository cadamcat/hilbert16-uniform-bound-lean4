import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ScheduledFringeBaseline
import Hilbert16.CleanRoom.Calculus.ScheduledFringeDisc
import Hilbert16.CleanRoom.Calculus.ScheduledFringeGate
import Hilbert16.CleanRoom.Calculus.ScheduledFringePhase
import Hilbert16.CleanRoom.Calculus.ScheduledFringeRaw
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.Separation.RateDefects
/-! # Paying the cutoff sources on the extension

The common precision and cost lower bound convert the baseline
margin into decay of each active term. The clock absorbs the
additional exponential factor of the area integral.
Source: `03-separation.tex:174–205,959–1004`, `04-calculus.tex:455–489`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Set Hilbert16.Blueprint Hilbert16.Separation Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {j q : Fin m} {i : ι} {s : Bool} {z : ℂ} {M L c δ : ℝ}

set_option maxHeartbeats 1600000 in
theorem fringeSource (B : DifferentiatedPacketBounds A E)
    (level : FringeLevel (A.test i) j q z.re M δ)
    (above : fringeFloor (A.test i).geometry s j q z.re < signedHeight s z)
    (width : signedHeight s z ≤ ((A.test i).geometry.room s j).good z.re +
      256 / (A.test i).path.rate j z.re ^ 2)
    (logs : ∀ r, r < q → r ∉ Set.range F.freeNode → (∀ l, l < q → F.coefficient r l = 0) →
      (A.test i).path.referenceLog j z.re - L ≤ (((A.test i).geometry.determination s q).logarithm r z).re)
    (pay : c + δ ≤ B.sourcePrecision * B.sourcePrecision * (Real.exp (-L) * M))
    (ready : B.threshold.Ready (A.test i).path z.re) (α : Space q.val)
    (label : (s, (⟨q.castSucc, α⟩ : PacketLabel m)) ∈ R.labels) (w) (hw : w ∈ R.derivatives) :
    let f := ((E i).raw s ⟨q.castSucc, α⟩).jet w
    ‖pathDefect f z‖ ≤ Real.exp (-(c * (A.test i).path.joinCost j z.re)) *
      (((B.sourceCount : ℝ) * B.constant) * Real.exp (-z.re)) := by
  intro f
  let T := A.test i
  let V := T.path.joinCost j z.re
  let a : PacketAtom C := .raw s ⟨q.castSucc, α⟩
  have request : RequestedSourceObject R s q a := Or.inl ⟨α, rfl, Or.inl label⟩
  have phase := level.phase s
  have low : (T.geometry.room s j).good z.re ≤ signedHeight s z := by
    rw [fringeFloor_eq _ _ phase.next phase.past] at above
    exact (le_add_of_nonneg_right ((T.geometry.room s j).collar_positive _ (phase.started j)).le).trans above.le
  have hit := (level.room low width).1
  have win : T.InWindow B.threshold z.re := ⟨T.cut_le_re_of_mem_room hit.1, ready⟩
  have region : z ∈ T.sourceRegion B.threshold s q a := ⟨⟨hit, win⟩, Or.inl ⟨q, α, rfl, label, hit⟩⟩
  let S := B.sources i s q a request w hw .path
  have v0 : 0 ≤ V := div_nonneg (Real.exp_pos _).le (phase.positive j).le
  have point (p : Fin S.count) : ‖(S.source p).value z‖ ≤ B.constant * Real.exp (-(c * V) - z.re) := by
    let d := S.source p
    have pos := B.constant_positive
    by_cases zero : d.value z = 0
    · change ‖d.value z‖ ≤ _
      rw [zero, norm_zero]
      positivity
    have base := fringeBaseline phase above width logs d.mechanism
      (d.support (show z ∈ Function.support d.value from zero))
    have price := d.cost_comparison z hit.1 ready zero
    have precision : B.sourcePrecision ≤ d.precision := B.source_precision i s q a request w hw .path p
    have lower : B.sourcePrecision ≤ d.costLower := B.source_cost_lower i s q a request w hw .path p
    have prec := mul_le_mul precision lower B.sourcePrecision_positive.le d.precision_positive.le
    have m0 := phase.nonnegative
    have charge : (c + δ) * V ≤ d.precision * d.cost z := by
      calc
        _ ≤ (d.precision * d.costLower * (Real.exp (-L) * M)) * V :=
          mul_le_mul_of_nonneg_right (pay.trans (mul_le_mul_of_nonneg_right prec (by positivity))) v0
        _ = d.precision * (d.costLower * (Real.exp (-L) * M * V)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
          ((mul_le_mul_of_nonneg_left base d.costLower_positive.le).trans price) d.precision_positive.le
    have t : z.re ≤ δ * V := level.time
    exact (d.estimate z hit.1 ready).trans (mul_le_mul (B.source_prefactor i s q a request w hw .path p)
      (Real.exp_le_exp.mpr (by linarith only [charge, t])) (Real.exp_pos _).le pos.le)
  change ‖liftedDefect (a.evaluation (E i)) w .path z‖ ≤ _
  rw [S.exact_sum z region]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun p _ => point p)).trans ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have count : S.count ≤ B.sourceCount := B.source_count i s q a request w hw .path
  have pos := B.constant_positive
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr count) (by positivity)).trans_eq ?_
  rw [sub_eq_add_neg, Real.exp_add]
  unfold V T
  ring

#print axioms fringeSource

end Hilbert16.CleanRoom.Route
