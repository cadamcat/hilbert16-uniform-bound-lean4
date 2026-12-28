import Hilbert16.Blueprint.FlagCalculus.Paths
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.PackageProofs.SourceRatios.FreeTaylor
import Hilbert16.PackageProofs.WideRectangleUpgrade.BlockBoundary
import Hilbert16.PackageProofs.WideRectangleUpgrade.CapTaylorCommon
import Hilbert16.PackageProofs.WideRectangleUpgrade.FreeScaleTaylor
/-!
The original complex recursion at a free block boundary identifies its
real tower reference and rate. Both positive contributions are bounded
by the actual parent rate. Leading chains have uniformly bounded length.
Source: §2, lines 324–336 and 449–468; §3, lines 959–977.
-/

open Set Filter Hilbert16.Blueprint
open scoped Topology

noncomputable section
namespace Hilbert16.PackageProofs.WideRectangleUpgrade
open Hilbert16.PackageProofs.SourceRatios (free_exp_eq_reference_on_real)

/-- Real embedding commutes with every finite exponential tower. -/
theorem complex_exp_iterate_ofReal (depth : ℕ) (x : ℝ) :
    (Complex.exp^[depth]) (x : ℂ) = (((Real.exp^[depth]) x : ℝ) : ℂ) := by
  induction depth with
  | zero => rfl
  | succ depth ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, ← Complex.ofReal_exp]

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

/-- The actual complex boundary recursion determines the real reference
and its exact rate, without a separately supplied real-path identity. -/
theorem boundary_free_reference_and_rate (P : FreePath F) (t terminal : Fin k)
    (depth : ℕ) (x₀ : ℝ)
    (hrule : ∀ z ∈ P.domain, P.freeLog z t =
      ((Complex.exp^[depth]) (Complex.exp (P.freeLog z terminal) ^ 2)) ^ 2 +
        (x₀ : ℂ) * Complex.exp (z - (P.anchor : ℂ)))
    {u : ℝ} (hu : P.start < u) :
    P.referenceLog (F.freeNode t) u =
      blockBoundaryPath depth x₀ P.anchor (P.referenceLog (F.freeNode terminal)) u ∧
    P.rate (F.freeNode t) u =
      2 * blockTower depth (P.referenceLog (F.freeNode terminal)) u *
        (expIterateMultiplier depth (P.scale (F.freeNode terminal) u ^ 2) *
          (2 * P.scale (F.freeNode terminal) u ^ 2 * P.rate (F.freeNode terminal) u)) +
        exponentialGap x₀ P.anchor u := by
  have hreal (v : ℝ) (hv : P.start < v) :
      P.referenceLog (F.freeNode t) v =
        blockBoundaryPath depth x₀ P.anchor (P.referenceLog (F.freeNode terminal)) v := by
    have h := hrule v (P.ray v hv)
    rw [free_exp_eq_reference_on_real P terminal hv, ← Complex.ofReal_pow,
      complex_exp_iterate_ofReal, ← Complex.ofReal_pow] at h
    have hxreal : (x₀ : ℂ) * Complex.exp ((v : ℂ) - (P.anchor : ℂ)) =
        ((exponentialGap x₀ P.anchor v : ℝ) : ℂ) := by
      simp only [exponentialGap, ← Complex.ofReal_sub, ← Complex.ofReal_exp,
        ← Complex.ofReal_mul]
    rw [hxreal] at h
    have hre := congrArg Complex.re h
    simpa only [Complex.add_re, Complex.ofReal_re, ← P.free_agreement t v hv,
      blockBoundaryPath, blockTower, FreePath.scale] using hre
  have hterminal :=
    ((P.referenceLog_smooth (F.freeNode terminal)).differentiable (by simp) u).hasDerivAt
  have heq : P.referenceLog (F.freeNode t) =ᶠ[𝓝 u]
      blockBoundaryPath depth x₀ P.anchor (P.referenceLog (F.freeNode terminal)) := by
    filter_upwards [isOpen_Ioi.mem_nhds hu] with v hv
    exact hreal v hv
  refine ⟨hreal u hu, ?_⟩
  simpa only [FreePath.rate, FreePath.scale] using
    ((hasDerivAt_blockBoundaryPath hterminal depth x₀ P.anchor).congr_of_eventuallyEq heq).deriv

/-- The two positive derivative contributions in the original boundary
recursion are each paid by the actual parent rate. -/
theorem boundary_free_speeds_le_rate (geometry : AngularGeometry P)
    (t terminal : Fin k) (depth : ℕ) {x₀ : ℝ} (hx₀ : 0 < x₀)
    (hrule : ∀ z ∈ P.domain, P.freeLog z t =
      ((Complex.exp^[depth]) (Complex.exp (P.freeLog z terminal) ^ 2)) ^ 2 +
        (x₀ : ℂ) * Complex.exp (z - (P.anchor : ℂ)))
    {u : ℝ} (hu : geometry.commonStart < u) :
    2 * blockTower depth (P.referenceLog (F.freeNode terminal)) u *
        (expIterateMultiplier depth (P.scale (F.freeNode terminal) u ^ 2) *
          (2 * P.scale (F.freeNode terminal) u ^ 2 * P.rate (F.freeNode terminal) u)) ≤
      P.rate (F.freeNode t) u ∧
    exponentialGap x₀ P.anchor u ≤ P.rate (F.freeNode t) u := by
  have hrate := (boundary_free_reference_and_rate P t terminal depth x₀ hrule
    (geometry.path_start.trans_lt hu)).2
  have hterminal := geometry.rates_positive true (F.freeNode terminal) u
    (by rwa [geometry.common_start])
  have htower := blockTower_pos depth (P.referenceLog (F.freeNode terminal)) u
  have hmultiplier := expIterateMultiplier_pos depth (P.scale (F.freeNode terminal) u ^ 2)
  have hscale : 0 < P.scale (F.freeNode terminal) u := Real.exp_pos _
  have hspeed : 0 < 2 * blockTower depth (P.referenceLog (F.freeNode terminal)) u *
      (expIterateMultiplier depth (P.scale (F.freeNode terminal) u ^ 2) *
        (2 * P.scale (F.freeNode terminal) u ^ 2 * P.rate (F.freeNode terminal) u)) := by
    positivity
  have hx := exponentialGap_pos hx₀ P.anchor u
  constructor <;> linarith only [hrate, hspeed, hx]

/-- A leading-child chain strictly increases its indices, and its length
plus its first index is smaller than the total number of nodes. -/
theorem leading_chain_order_and_length {length : ℕ}
    (chain : Fin (length + 1) → Fin m)
    (hchain : ∀ a : Fin length, LeadingChild F (chain a.castSucc) (chain a.succ)) :
    StrictMono chain ∧ (chain 0).val + length < m := by
  have hmono : StrictMono chain := Fin.strictMono_iff_lt_succ.mpr fun a => (hchain a).2.1
  have hbound (a : Fin (length + 1)) : (chain 0).val + a.val ≤ (chain a).val := by
    induction a using Fin.induction with
    | zero => simp
    | succ a ih =>
      have hstep : (chain a.castSucc).val < (chain a.succ).val := (hchain a).2.1
      change (chain 0).val + a.val ≤ (chain a.castSucc).val at ih
      change (chain 0).val + (a.val + 1) ≤ (chain a.succ).val
      omega
  exact ⟨hmono, (hbound (Fin.last length)).trans_lt (chain (Fin.last length)).isLt⟩

end Hilbert16.PackageProofs.WideRectangleUpgrade
