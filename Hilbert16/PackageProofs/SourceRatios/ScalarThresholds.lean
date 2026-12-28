import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.CoupledGrowth.Top
import Hilbert16.PackageProofs.HolomorphicProxies.Top
import Hilbert16.PackageProofs.SourceEnvelope.Top
import Hilbert16.PackageProofs.SourceEnvelope.Top.CutoffEnvelope
/-!
# Common thresholds and scalar growth

Source: 03-separation.tex:555–574,787–794,1376–1379.
-/

noncomputable section
namespace Hilbert16.PackageProofs.SourceRatios
open Set Filter Hilbert16.Blueprint Hilbert16.PackageProofs.SourceEnvelope
open scoped Topology BigOperators

/-- `x² ≤ eˣ` once `x ≥ 6`. -/
theorem sq_le_exp_of_six_le {x : ℝ} (hx : 6 ≤ x) : x ^ 2 ≤ Real.exp x := by
  have h := Real.pow_div_factorial_le_exp x (by linarith) 3
  have h6 : ((Nat.factorial 3 : ℕ) : ℝ) = 6 := by norm_num [Nat.factorial]
  rw [h6] at h
  have hcube : x ^ 2 * 6 ≤ x ^ 3 := by
    nlinarith [mul_nonneg (sq_nonneg x) (by linarith : (0 : ℝ) ≤ x - 6)]
  have : x ^ 2 ≤ x ^ 3 / 6 := by rw [le_div_iff₀ (by norm_num)]; exact hcube
  linarith

/-- A fixed multiple of a fixed power of `1 + log x` is eventually below `x`. -/
theorem exists_polylog_le_self (c : ℝ) (P : ℕ) (hc : 0 < c) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ x : ℝ, T ≤ x → c * (1 + Real.log x) ^ P ≤ x := by
  obtain ⟨T, hT1, hT⟩ := exists_exp_div_pow_ge_affine 1 c 0 1 P one_pos hc
  refine ⟨Real.exp T, Real.one_le_exp (by linarith), ?_⟩
  intro x hx
  have hxpos : 0 < x := (Real.exp_pos T).trans_le hx
  have hy : T ≤ Real.log x := (Real.le_log_iff_exp_le hxpos).mpr hx
  have hlog0 : 0 ≤ Real.log x := by linarith
  have h := hT (Real.log x) hy
  rw [Real.exp_log hxpos] at h
  have hden : 0 < c * (1 + Real.log x) ^ P := mul_pos hc (pow_pos (by linarith) _)
  have h' := (le_div_iff₀ hden).mp h
  simp only [zero_mul, zero_add, one_mul] at h'
  exact h'

/-- A rate of polynomial-logarithmic size is eventually below the exponential. -/
theorem exists_rate_polylog_le_exp (c : ℝ) (P : ℕ) (hc : 0 < c) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ x : ℝ, T ≤ x → c * x * (1 + Real.log x) ^ P ≤ Real.exp x := by
  obtain ⟨T, hT1, hT⟩ := exists_polylog_le_self c P hc
  refine ⟨max T 6, le_max_of_le_left hT1, ?_⟩
  intro x hx
  have hx6 : 6 ≤ x := (le_max_right _ _).trans hx
  have h := hT x ((le_max_left _ _).trans hx)
  calc c * x * (1 + Real.log x) ^ P = x * (c * (1 + Real.log x) ^ P) := by ring
    _ ≤ x * x := mul_le_mul_of_nonneg_left h (by linarith)
    _ = x ^ 2 := by ring
    _ ≤ Real.exp x := sq_le_exp_of_six_le hx6

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

noncomputable def combineCoupledFarThreshold (left right : CoupledFarThreshold G) : CoupledFarThreshold G where
  threshold := ⟨left.threshold.comparisons ++ right.threshold.comparisons⟩
  expressions := by
    intro e he
    rcases List.mem_append.mp he with he | he
    · exact left.expressions e he
    · exact right.expressions e he
  packet_ready := fun i u h => left.packet_ready i u (fun e he => h e (List.mem_append_left _ he))

theorem combineCoupledFarThreshold_ready {left right : CoupledFarThreshold G} {i : ι} {u : ℝ}
    (h : (combineCoupledFarThreshold left right).threshold.Ready (A.test i).path u) :
    left.threshold.Ready (A.test i).path u ∧ right.threshold.Ready (A.test i).path u :=
  ⟨fun e he => h e (List.mem_append_left _ he), fun e he => h e (List.mem_append_right _ he)⟩

end Hilbert16.PackageProofs.SourceRatios
