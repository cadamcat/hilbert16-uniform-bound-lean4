import Mathlib.Analysis.Normed.Module.Convex
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.JetBounds
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.SegmentTaylor
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Analytic.AnalyticCoordinateJet
import Hilbert16.Blueprint.FlagCalculus.Analytic.PacketLimitTuple
import Hilbert16.Blueprint.FlagCalculus.Analytic.RegularPacketOperation
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.Positive.PositivePacketEstimates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
/-! # Uniform Taylor bounds on a compact argument ball -/

noncomputable section

namespace Hilbert16.AnalyticOperations

open Hilbert16.Blueprint Set Metric
open scoped BigOperators

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {A : PacketTuple C s}
  {B : ∀ i, PositivePacketEstimates (A.core i)}

/-- A fixed compact argument ball admits one positive bound for every
complex multilinear derivative through a prescribed finite order. -/
theorem exists_argument_operator_bounds (H : RegularPacketOperation A B) (K : ℕ) :
    ∃ δ M : ℝ, 0 < δ ∧ 0 < M ∧
      closedBall (packetLimitTuple B (fun j => (b j : ℂ))) δ ⊆ H.domain ∧
      ∀ p : ℕ, p ≤ K → ∀ z,
        z ∈ closedBall (packetLimitTuple B (fun j => (b j : ℂ))) δ →
        ‖iteratedFDeriv ℂ p H.value z‖ ≤ M := by
  classical
  obtain ⟨δ, _, hδ, _, hsub, _⟩ := exists_argument_jet_bounds H 0
  let z₀ := packetLimitTuple B (fun j => (b j : ℂ))
  let J : ComplexSpace s → (Fin (K + 1) → ℝ) :=
    fun z p => ‖iteratedFDeriv ℂ p.val H.value z‖
  have hJ : ContinuousOn J (closedBall z₀ δ) :=
    continuousOn_pi.mpr fun p =>
      (H.analytic.iteratedFDeriv p.val).continuousOn.norm.mono hsub
  obtain ⟨M, hM⟩ := (isCompact_closedBall z₀ δ).exists_bound_of_continuousOn hJ
  refine ⟨δ, max M 1, hδ, by positivity, hsub, ?_⟩
  intro p hp z hz
  let q : Fin (K + 1) := ⟨p, by omega⟩
  simpa [J, q] using
    (norm_le_pi_norm (J z) q).trans ((hM z hz).trans (le_max_left M 1))

/-- If both actual endpoints lie in the same closed argument ball, its
convexity supplies every intermediate point required by Taylor's theorem. -/
theorem analytic_colored_taylor_on_closedBall {f : ComplexSpace s → ℂ}
    {z₀ y v : ComplexSpace s} {δ M : ℝ} (N : ℕ) (hN : 0 < N)
    (hf : AnalyticOnNhd ℂ f (closedBall z₀ δ))
    (hM : ∀ z ∈ closedBall z₀ δ, ‖iteratedFDeriv ℂ N f z‖ ≤ M)
    (hy : y ∈ closedBall z₀ δ) (hyv : y + v ∈ closedBall z₀ δ) :
    ‖f (y + v) - ∑ p ∈ Finset.range N,
      (1 / (p.factorial : ℂ)) *
        ∑ color : Fin p → Fin s, analyticCoordinateJet (List.ofFn color) f y *
          ∏ q : Fin p, v (color q)‖ ≤
      M * ‖v‖ ^ N / ((N - 1).factorial : ℝ) := by
  apply analytic_colored_taylor_remainder N hN M
  · intro t ht
    exact hf _ ((convex_closedBall z₀ δ).add_smul_mem hy hyv ht)
  · intro t ht
    exact hM _ ((convex_closedBall z₀ δ).add_smul_mem hy hyv ht)

/-- One neighborhood and one positive constant control all requested
finite Taylor orders for the same operation and the actual increments. -/
theorem exists_argument_taylor_bounds (H : RegularPacketOperation A B) (K : ℕ) :
    ∃ δ M : ℝ, 0 < δ ∧ 0 < M ∧
      closedBall (packetLimitTuple B (fun j => (b j : ℂ))) δ ⊆ H.domain ∧
      ∀ N : ℕ, 0 < N → N ≤ K → ∀ y v : ComplexSpace s,
        y ∈ closedBall (packetLimitTuple B (fun j => (b j : ℂ))) δ →
        y + v ∈ closedBall (packetLimitTuple B (fun j => (b j : ℂ))) δ →
        ‖H.value (y + v) - ∑ p ∈ Finset.range N,
          (1 / (p.factorial : ℂ)) *
            ∑ color : Fin p → Fin s,
              analyticCoordinateJet (List.ofFn color) H.value y *
                ∏ q : Fin p, v (color q)‖ ≤
          M * ‖v‖ ^ N / ((N - 1).factorial : ℝ) := by
  obtain ⟨δ, M, hδ, hM, hsub, hbounds⟩ := exists_argument_operator_bounds H K
  refine ⟨δ, M, hδ, hM, hsub, ?_⟩
  intro N hN hNK y v hy hyv
  exact analytic_colored_taylor_on_closedBall N hN (H.analytic.mono hsub)
    (hbounds N hNK) hy hyv

end Hilbert16.AnalyticOperations
