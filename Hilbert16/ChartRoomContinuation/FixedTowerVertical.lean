import Hilbert16.FlagPaths.CxBoundary
import Hilbert16.FlagPaths.CxTower
import Hilbert16.FlagPaths.RealCalc
import Hilbert16.FlagPaths.TowerCompare
import Hilbert16.FlagPaths.VertCalc
/-! # Vertical derivatives of a fixed-height free tower -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Filter Set Hilbert16.FlagPaths
open scoped Topology

/-- All proper levels of a fixed tower satisfy the same vertical step
threshold sufficiently far along a diverging real input.
Source: `02-flags.tex:517–523`. -/
theorem fixedTower_eventual_threshold
    {N p length : ℕ} (K W : ℝ) (Knonneg : 0 ≤ K) (Wnonneg : 0 ≤ W)
    {f : ℝ → ℝ} (top : Tendsto f atTop atTop) :
    ∀ᶠ u in atTop, ∀ s < length,
      W * ((clevelConst N s (K, p)).1 * (Real.exp^[s]) (f u) *
        plog (clevelConst N s (K, p)).2 ((Real.exp^[s]) (f u))) ≤
          Real.exp ((Real.exp^[s]) (f u)) := by
  have one (s : Fin length) :
      ∀ᶠ u in atTop,
        W * ((clevelConst N s.val (K, p)).1 * (Real.exp^[s.val]) (f u) *
          plog (clevelConst N s.val (K, p)).2 ((Real.exp^[s.val]) (f u))) ≤
            Real.exp ((Real.exp^[s.val]) (f u)) := by
    let c := (clevelConst N s.val (K, p)).1
    let q := (clevelConst N s.val (K, p)).2
    let g (u : ℝ) := (Real.exp^[s.val]) (f u)
    have c0 : 0 ≤ c := clevelConst_nonneg N _ Knonneg
    have hg : Tendsto g atTop atTop :=
      tendsto_atTop_mono' _ (Eventually.of_forall fun u => exp_iter_ge (f u) _) top
    filter_upwards [hg.eventually_ge_atTop 1,
      hg.eventually (eventually_poly_le_exp (W * c) (q + 1))] with u hu hb
    change W * (c * g u * plog q (g u)) ≤ Real.exp (g u)
    calc
      _ = (W * c) * (g u * plog q (g u)) := by ring
      _ ≤ (W * c) * (1 + g u) ^ (q + 1) :=
        mul_le_mul_of_nonneg_left (mul_plog_le hu q) (mul_nonneg Wnonneg c0)
      _ ≤ _ := hb
  filter_upwards [eventually_all.mpr one] with u hu s hs
  exact hu ⟨s, hs⟩

/-- The square of the last level has vertical jets measured by its real
square. The proper levels remain inside the logarithmic Taylor control.
Source: `02-flags.tex:517–523,535–538`. -/
theorem fixedTower_square_vertical {N p length : ℕ} (hN : 1 ≤ N) (hlen : 0 < length)
    {ρ K W f : ℝ} {g : ℝ → ℂ}
    (smooth : VSm g (Ioo (-ρ) ρ)) (Knonneg : 0 ≤ K) (hf : 1 ≤ f) (gzero : g 0 = f)
    (zeroIn : (0 : ℝ) ∈ Ioo (-ρ) ρ)
    (jets : VJ N (K * f * plog p f) g (Ioo (-ρ) ρ))
    (thin : ∀ v ∈ Ioo (-ρ) ρ, |v| * (Real.exp^[length]) f ≤ W)
    (threshold : ∀ s < length,
      W * ((clevelConst N s (K, p)).1 * (Real.exp^[s]) f *
        plog (clevelConst N s (K, p)).2 ((Real.exp^[s]) f)) ≤ Real.exp ((Real.exp^[s]) f)) :
    let T := (Real.exp^[length]) f
    let c := clevelConst N length (K, p)
    VJ N ((2 ^ N * (c.1 + Real.exp 1) ^ 2) * T ^ 2 * plog (c.2 + c.2) (T ^ 2))
      (fun v => ((Complex.exp^[length]) (g v)) ^ 2) (Ioo (-ρ) ρ) := by
  intro T c
  obtain ⟨towerJets, _⟩ := clevel_bounds hN smooth hf Knonneg jets gzero zeroIn thin threshold length le_rfl
  have close := (clevel_bounds hN smooth hf Knonneg jets gzero zeroIn thin threshold
    (length - 1) (by omega)).2 (by omega)
  let H (v : ℝ) := (Complex.exp^[length]) (g v)
  have hs : VSm H (Ioo (-ρ) ρ) := smooth.cexp_iterate length
  have hnorm (v : ℝ) (hv : v ∈ Ioo (-ρ) ρ) : ‖H v‖ ≤ Real.exp 1 * T := by
    change ‖(Complex.exp^[length]) (g v)‖ ≤ Real.exp 1 * (Real.exp^[length]) f
    rw [cexp_iterate_pred hlen, Complex.norm_exp, rexp_iterate_pred hlen, ← Real.exp_add, add_comm 1]
    exact Real.exp_le_exp.mpr (close v hv)
  have c0 : 0 ≤ c.1 := clevelConst_nonneg N length Knonneg
  have T₁ : 1 ≤ T := hf.trans (exp_iter_ge _ _)
  let M := c.1 * T * plog c.2 T
  have Mnonneg : 0 ≤ M := mul_nonneg (mul_nonneg c0 (zero_le_one.trans T₁)) (plog_nonneg T₁ _)
  have sq := towerJets.mul isOpen_Ioo towerJets hs hs hnorm hnorm Mnonneg Mnonneg
  have upper : M + Real.exp 1 * T ≤ (c.1 + Real.exp 1) * T * plog c.2 T := by
    have h := le_mul_of_one_le_right (show 0 ≤ Real.exp 1 * T by positivity) (one_le_plog T₁ c.2)
    dsimp [M]
    linarith [show c.1 * T * plog c.2 T + Real.exp 1 * T * plog c.2 T =
      (c.1 + Real.exp 1) * T * plog c.2 T by ring]
  have hSq : (M + Real.exp 1 * T) ^ 2 ≤ ((c.1 + Real.exp 1) * T * plog c.2 T) ^ 2 :=
    pow_le_pow_left₀ (by positivity) upper 2
  have poly := plog_mono T₁ (by nlinarith : T ≤ T ^ 2) (c.2 + c.2)
  have bound : 2 ^ N * ((M + Real.exp 1 * T) * (M + Real.exp 1 * T)) ≤
      (2 ^ N * (c.1 + Real.exp 1) ^ 2) * T ^ 2 * plog (c.2 + c.2) (T ^ 2) := by
    calc
      _ ≤ 2 ^ N * (((c.1 + Real.exp 1) * T * plog c.2 T) ^ 2) :=
        mul_le_mul_of_nonneg_left (by simpa only [pow_two] using hSq) (by positivity)
      _ = (2 ^ N * (c.1 + Real.exp 1) ^ 2) * T ^ 2 * plog (c.2 + c.2) T := by
        rw [plog_add]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left poly (by positivity)
  simpa only [H, pow_two] using sq.mono bound

#print axioms fixedTower_eventual_threshold
#print axioms fixedTower_square_vertical

end Hilbert16.FramePolynomial.ChartRoomAssembly
