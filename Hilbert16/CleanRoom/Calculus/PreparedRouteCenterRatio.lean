import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteBounds
import Hilbert16.CleanRoom.Calculus.PreparedRouteFormulaReads
import Hilbert16.CleanRoom.Calculus.PreparedRouteFormulaState
import Hilbert16.CleanRoom.Calculus.PreparedRouteFrozenLimit
import Hilbert16.CleanRoom.Calculus.PreparedRouteNormalization
import Hilbert16.CleanRoom.Calculus.PreparedRouteRawLibrary
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The transverse ratio at the selected prepared unit -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.PacketFormula Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {Tag : Type} {m n k d : ℕ} {F : FlagSignature m k} {b : Space n}
  {Y : Fin (d + 1) → RealPacketField Tag F n b} {B : PacketRegimeWitness (Y 0).core}
  {LaterWords : PacketRequest m n k b → PacketRequest m n k b → Prop}

/-- The selected positive monomial at the center, with its exponent
divided by twice the common Taylor multiple.
Source: `05-elimination.tex:750–759`. -/
def preparedCenterRoot (Q : RealPacketField Tag F n b)
    (ν : Retest.FlagExponent m) (l : ℕ) (x : Space (n + k)) : ℝ :=
  Q.monomial ν x ^ (1 / (2 * (l : ℝ)))

/-- The selected width raised to its defining even power reads the original monomial. -/
theorem prepared_centerRoot_power (Q : RealPacketField Tag F n b)
    (ν : Retest.FlagExponent m) {l : ℕ} (hl : 0 < l) (x : Space (n + k)) :
    preparedCenterRoot Q ν l x ^ (2 * l) = Q.monomial ν x := by
  have pos : 0 < Q.monomial ν x := Real.exp_pos _
  unfold preparedCenterRoot
  rw [← Real.rpow_natCast, ← Real.rpow_mul pos.le]
  push_cast
  rw [div_mul_cancel₀ _ (by positivity : 2 * (l : ℝ) ≠ 0), Real.rpow_one]

theorem prepared_center_limit_of_unit (shape : PreparedFormulaFormation LaterWords Y B)
    (ready : PreparedRawReady LaterWords Y) (i : Fin (d + 1)) (l : ℕ) (hl : 0 < l)
    (ν : Retest.FlagExponent m) (first : FirstPairedExponent (Y i).core ν)
    {g : Space n → ℝ} (an : AnalyticAt ℝ g b)
    (coeff : ((Y i).core.tree.array true).coeff ν = realCoefficientGerm g an) :
    Tendsto (fun a => (Y i).value (B.point a) / (preparedCenterRoot (Y 0) ν l (B.point a)) ^ (2*l))
      atTop (𝓝 (g b)) := by
  obtain ⟨read, positive, exactCoeff⟩ := shape.leading_shift ready i ν first
  obtain ⟨L⟩ := read.ordinary_limit positive
  have limit := read.tendsto_frozen L B.point id strictMono_id B.ordinary_converges (fun _ => rfl)
  rw [read.limit_value_of_coefficient L an ((exactCoeff true).trans coeff)] at limit
  refine limit.congr fun a => ?_
  rw [prepared_centerRoot_power _ _ hl]
  simp only [value, PacketFormula.eval, RealPacketField.monomial, div_eq_mul_inv, ← Real.exp_neg]
  simp [Finset.sum_neg_distrib]

/-- At the exact hits of the lower visible output, the preceding
numerical comparison bounds the transverse coordinate divided by
the actual monomial root. Select a finite limit on the same clock.
Source: `05-elimination.tex:737–759,761–783`. -/
theorem prepared_center_ratio_at_unit (shape : PreparedFormulaFormation LaterWords Y B)
    (ready : PreparedRawReady LaterWords Y) (i : Fin (d + 1)) (l : ℕ) (hl : 0 < l)
    (ν : Retest.FlagExponent m) (first : FirstPairedExponent (Y i).core ν)
    {g : Space n → ℝ} (an : AnalyticAt ℝ g b)
    (coeff : ((Y i).core.tree.array true).coeff ν = realCoefficientGerm g an)
    (w sample : ℕ → ℝ) (index : ℕ → ℕ)
    (exactSample : ∀ a, (Y i).value (B.point a) = sample (index a))
    (K : ℝ) (positive : 0 < K) (pay : ∀ a, |w a| ^ (2*l) ≤ K * |sample a|) :
    ∃ (s : ℕ → ℕ) (_ : StrictMono s) (u : ℝ),
      Tendsto (fun a => w (index (s a)) / preparedCenterRoot (Y 0) ν l (B.point (s a))) atTop (𝓝 u) := by
  let root (a : ℕ) := preparedCenterRoot (Y 0) ν l (B.point a)
  have rootPos (a : ℕ) : 0 < root a := Real.rpow_pos_of_pos (Real.exp_pos _) _
  let M := |g b| + 1
  have hM : 0 < M := by dsimp [M]; positivity
  have bound : ∀ᶠ a in atTop, |(Y i).value (B.point a)| ≤ M * root a ^ (2*l) := by
    have limit := (prepared_center_limit_of_unit shape ready i l hl ν first an coeff).abs
    filter_upwards [limit.eventually (gt_mem_nhds (lt_add_one (|g b|)))] with a ha
    change |(Y i).value (B.point a) / root a ^ (2*l)| < M at ha
    rw [abs_div, abs_of_pos (pow_pos (rootPos a) _)] at ha
    exact ((div_lt_iff₀ (pow_pos (rootPos a) _)).mp ha).le
  let D := (K * M) ^ (1 / (2 * (l : ℝ)))
  have hD : 0 < D := Real.rpow_pos_of_pos (mul_pos positive hM) _
  have power : D ^ (2*l) = K * M := by
    dsimp only [D]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (mul_nonneg positive.le hM.le)]
    push_cast
    rw [div_mul_cancel₀ _ (by positivity : 2 * (l : ℝ) ≠ 0), Real.rpow_one]
  let ratio (a : ℕ) := w (index a) / root a
  have close : ∀ᶠ a in atTop, ratio a ∈ closedBall (0 : ℝ) D := by
    filter_upwards [bound] with a ha
    have inequality := pay (index a)
    rw [← exactSample a] at inequality
    have small : |w (index a)| ≤ D * root a := by
      apply le_of_pow_le_pow_left₀ (by omega : 2*l ≠ 0) (mul_nonneg hD.le (rootPos a).le)
      rw [mul_pow, power, mul_assoc]
      exact inequality.trans (mul_le_mul_of_nonneg_left ha positive.le)
    rw [mem_closedBall, Real.dist_eq, sub_zero, show ratio a = w (index a) / root a from rfl,
      abs_div, abs_of_pos (rootPos a)]
    exact (div_le_iff₀ (rootPos a)).mpr small
  obtain ⟨N, tail⟩ := eventually_atTop.mp close
  let skip (a : ℕ) := a + N
  have growing : StrictMono skip := fun _ _ h => Nat.add_lt_add_right h _
  obtain ⟨u, _, t, strict, limit⟩ :=
    (isCompact_closedBall (0 : ℝ) D).tendsto_subseq (fun a => tail (skip a) (Nat.le_add_left _ _))
  exact ⟨skip ∘ t, growing.comp strict, u, limit⟩

#print axioms prepared_center_limit_of_unit
#print axioms prepared_center_ratio_at_unit

end Hilbert16.CleanRoom.Route
