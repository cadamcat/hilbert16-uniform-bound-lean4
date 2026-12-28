import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.Division
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.NormalizationSizes
import Hilbert16.CleanRoom.ReadFormula
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.Tools.BoundedPhysicalCosts
import Hilbert16.CleanRoom.Tools.PhysicalTaylorNormalization
import Hilbert16.CleanRoom.Tools.RecursionCenter
import Hilbert16.CleanRoom.Tools.RecursionOrder
/-! # The original sample size on the actual calibrated hit -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.InductionCases
open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X Y W U E : Endpoint source}
  {i : Fin (X.d+1)} {p : ℕ} {z : Fin Y.n}

/-- The actual normalized scalar divided by the current thickness
power is bounded. The old leading monomial is bounded above, hence
a fixed power of the original physical sample is smaller than the
calibrated controlling width. -/
theorem physical_sample_width (calculus : Packages.FormulaPacketClosure source)
    (order : leadingOrder X i p) (hp : 0 < p)
    (ax : axis X i p Y z) (prior : Y.Earlier W)
    (C : Segment X X W) (plain : C.Plain) (Ch : C.Hits)
    (V : Segment W U E) (Vh : V.Hits)
    (w : StageWidth U) (pure : w.unit = .const 1) (σ : ℕ → ℝ)
    (positive : ∀ a, 0 < σ a) (decay : Tendsto σ atTop (𝓝 0))
    (width : Tendsto (fun a => w.current U (V.atStart (E.anchors.point a)) / σ a) atTop (𝓝 1))
    (K : ℝ) (hK : 0 < K)
    (bound : ∀ᶠ a in atTop,
      |(Y.slots (Fin.last Y.d)).value (Y.inputAt W prior (V.input (E.anchors.point a))) /
        w.current U (V.atStart (E.anchors.point a))^p| ≤ K) :
    ∃ N : ℕ, 0 < N ∧ ∀ᶠ a in atTop,
      (min 1 |X.samples i (C.index (V.index a))|)^N ≤ σ a := by
  let sample := X.samples i ∘ C.index ∘ V.index
  let actualWidth := w.current U ∘ V.atStart ∘ E.anchors.point
  have vanish := (order.samples_tends_zero hp calculus).comp (Ch.strict.comp Vh.strict).tendsto_atTop
  have posW (a : ℕ) : 0 < actualWidth a := by
    change 0 < w.current U _
    rw [Width.current_of_pure pure]
    exact Real.exp_pos _
  obtain ⟨nz,normal⟩ := ax.normalized_value
  have physical (a : ℕ) :
      (Y.slots (Fin.last Y.d)).value (Y.inputAt W prior (V.input (E.anchors.point a))) =
        sample a / X.leadingSize i nz (C.index (V.index a)) := by
    have read := normal _ (prior.inside _ (Vh.inside (E.anchors.admissible a)))
    have eq : X.inputAt Y ax.1 (Y.inputAt W prior (V.input (E.anchors.point a))) =
        X.anchors.point (C.index (V.index a)) := by
      change (X.inputAt Y ax.1 ∘ Y.inputAt W prior) (V.input (E.anchors.point a)) = _
      rw [← Endpoint.inputAt_trans ax.1 prior]
      change C.atStart (V.input (E.anchors.point a)) = _
      rw [← plain.input,Vh.exact_hit,Ch.exact_hit]
    rw [eq] at read
    exact read
  have leadingSmall := (Ch.strict.comp Vh.strict).tendsto_atTop.eventually
    (monomial_eventually_le X.field X.anchors (X.first_nonnegative i nz))
  have upper : ∀ᶠ a in atTop, |sample a| ≤ (K * 2^p) * σ a^p := by
    filter_upwards [bound,leadingSmall,width.eventually (gt_mem_nhds (show (1:ℝ)<2 by norm_num))]
      with a hb hl hw
    rw [physical a] at hb
    change |(sample a / X.leadingSize i nz (C.index (V.index a))) / actualWidth a^p| ≤ K at hb
    have leadPos : 0 < X.leadingSize i nz (C.index (V.index a)) := Real.exp_pos _
    rw [abs_div,abs_div,abs_of_pos leadPos,abs_of_pos (pow_pos (posW a) p)] at hb
    have h₁ := (div_le_iff₀ (pow_pos (posW a) p)).mp hb
    have h₂ := (div_le_iff₀ leadPos).mp h₁
    have le : actualWidth a ≤ 2*σ a := (div_lt_iff₀ (positive a)).mp hw |>.le
    calc
      |sample a| ≤ K*actualWidth a^p*X.leadingSize i nz (C.index (V.index a)) := h₂
      _ ≤ K*actualWidth a^p := mul_le_of_le_one_right (mul_nonneg hK.le (pow_nonneg (posW a).le p)) ((le_abs_self _).trans hl)
      _ ≤ K*(2*σ a)^p := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (posW a).le le _) hK.le
      _ = _ := by rw [mul_pow,mul_assoc]
  obtain ⟨N,hN,test⟩ := power_compare_center (q := 1) hp (fun a => (positive a).le)
    (decay.eventually (ge_mem_nhds one_pos)) vanish (mul_pos hK (pow_pos (by norm_num : (0:ℝ)<2) p))
    one_pos upper (Eventually.of_forall fun a => by
      rw [pow_one,one_mul,abs_of_pos (positive a)])
  exact ⟨N,hN,test.mono fun a ha =>
    (pow_le_pow_left₀ (le_min zero_le_one (abs_nonneg _)) (min_le_right _ _) _).trans
      (ha.trans_eq (abs_of_pos (positive a)))⟩

#print axioms physical_sample_width

end Hilbert16.CleanRoom.InductionCases
