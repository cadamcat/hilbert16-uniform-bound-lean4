import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.Terminal
import Hilbert16.Blueprint.FlagCalculus.TerminalComparison
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.TerminalShortWindows
import Hilbert16.Separation.Pending.WindowBarrierBound
import Hilbert16.Separation.TerminalComparisonPackage
/-! # Terminal comparison on a prescribed short window -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.Separation

open Filter Set Bornology Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}
  {p : Fin m} {ell : Space m} {a : ℝ} {last : p.val + 1 = m}

/-- The logarithmic maximum principle on any fixed positive subwindow.
The distance controlling the two end barriers tends to infinity.
Source: `03-separation.tex:1168–1209`. -/
theorem terminalShortWindow_bound (A : ControlledTerminalFamily V p ell a last)
    (B : TerminalCauchyWindows A) (c : ℂ) {r : ℝ} (r0 : 0 < r) (r1 : r ≤ 1) :
    ∃ distance : ℕ → ℝ, Tendsto distance atTop atTop ∧
      ∀ {δ κ ηp ηm : ℝ}, 0 < δ → δ < Real.pi / 4 → 0 < κ → κ * (Real.pi / 2 + δ) < Real.pi / 2 →
        0 < ηp → 0 < ηm →
        (∀ᶠ q in atTop, ∀ u, |u - A.anchor q| ≤ r →
          ‖A.corrected q (atHeight true u (((A.isolated q).narrowing.geometry.room true p).good u)) - c‖ ≤ ηp) →
        (∀ᶠ q in atTop, ∀ u, |u - A.anchor q| ≤ r →
          ‖A.corrected q (atHeight false u (((A.isolated q).narrowing.geometry.room false p).good u)) - c‖ ≤ ηm) →
        ∀ᶠ q in atTop, ∀ w ∈ closure (A.shortWindow r q), w.re = A.anchor q →
          ‖A.corrected q w - c‖ ≤ Real.exp (windowMajorant δ κ ηp ηm (B.correctedBound + ‖c‖)
            ((A.coordinate q w).re - distance q) ((A.coordinate q w).re + distance q) (A.coordinate q w)) := by
  obtain ⟨distance, grows, left, right⟩ := A.shortWindow_endDistances r0 r1
  refine ⟨distance, grows, ?_⟩
  intro δ κ ηp ηm δ0 δp κ0 κp ηp0 ηm0 up down
  have bound0 : 0 < B.correctedBound + ‖c‖ := add_pos_of_pos_of_nonneg B.correctedBound_positive (norm_nonneg c)
  filter_upwards [up, down, A.shortWindow_frontier B r1, B.angle_bound δ δ0, B.lateral_angles δ δ0,
    left, right] with q upq downq front angles lateral leftq rightq w hw column
  let U := A.shortWindow r q
  have inside : U ⊆ A.domain q := inter_subset_left
  have bounded : IsBounded U := by
    refine isBounded_iff_forall_norm_le.mpr ⟨r + |A.anchor q| + A.stripHeight, ?_⟩
    intro z hz
    obtain ⟨⟨sign, hsign⟩, hleft⟩ := hz.1
    have re : |z.re| ≤ r + |A.anchor q| := by
      have near : |z.re - A.anchor q| < r := hz.2
      simpa only [sub_add_cancel] using (abs_add_le (z.re - A.anchor q) (A.anchor q)).trans
        (add_le_add near.le (le_refl |A.anchor q|))
    exact (Complex.norm_le_abs_re_add_abs_im z).trans (add_le_add re (A.strip q sign z hsign hleft))
  have corrected : DiffContOnCl ℂ (fun z => A.corrected q z - c) U :=
    ⟨((B.corrected_holomorphic q).mono inside).sub (differentiableOn_const c),
      ((B.corrected_continuous q).mono (closure_mono inside)).sub (continuousOn_const)⟩
  have coordDiff : DifferentiableOn ℂ (A.coordinate q) (closure U) := fun z hz =>
    (B.coordinate_holomorphic q z (closure_mono (A.shortWindow_subset q r1) hz)).differentiableAt.differentiableWithinAt
  have coord : DiffContOnCl ℂ (A.coordinate q) U := ⟨coordDiff.mono subset_closure, coordDiff.continuousOn⟩
  apply window_barrier_bound bounded corrected coord δ0 δp κ0 κp ηp0 ηm0 bound0 _ _ w hw
  · exact fun z hz => angles z (closure_mono (A.shortWindow_subset q r1) hz)
  · intro z hz
    have inClose : z ∈ closure U := frontier_subset_closure hz
    have boundedValue : ‖A.corrected q z - c‖ ≤ B.correctedBound + ‖c‖ :=
      (norm_sub_le _ _).trans (add_le_add (B.corrected_bound q z (closure_mono inside inClose)) le_rfl)
    rcases front z hz with edge | ⟨sign, pt⟩
    · by_cases nonneg : 0 ≤ z.re - A.anchor q
      · rw [abs_of_nonneg nonneg] at edge
        have rightEnd : z.re = A.anchor q + r := by linarith
        have distant := rightq z inClose rightEnd w hw column
        exact Or.inr (Or.inr (Or.inr ⟨by linarith, boundedValue⟩))
      · rw [abs_of_neg (lt_of_not_ge nonneg)] at edge
        have leftEnd : z.re = A.anchor q - r := by linarith
        have distant := leftq z inClose leftEnd w hw column
        exact Or.inr (Or.inr (Or.inl ⟨by linarith, boundedValue⟩))
    · have near := A.shortWindow_closure_re q inClose
      have angle := lateral sign z.re (near.trans r1)
      rw [← pt] at angle
      cases sign
      · have low := (abs_le.mp angle).2
        simp [lateralSign] at low
        exact Or.inr (Or.inl ⟨by linarith, by rw [pt]; exact downq z.re near⟩)
      · have high := (abs_le.mp angle).1
        simp [lateralSign] at high
        exact Or.inl ⟨by linarith, by rw [pt]; exact upq z.re near⟩

#print axioms terminalShortWindow_bound

end Hilbert16.Separation
