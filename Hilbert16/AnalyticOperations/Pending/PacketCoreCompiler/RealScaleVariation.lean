import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.BackgroundVariation
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
/-! # Actual real scales after ordinary input changes -/

noncomputable section

namespace Hilbert16.AnalyticOperations

open Hilbert16.Blueprint Set Filter
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The packet's actual real scales retain its independent free inputs. -/
theorem realScaleFunction_free (C : PacketCore Tag F n b)
    {x : Space (n + k)} (hx : x ∈ C.realDomain) (l : Fin k) :
    C.realScaleFunction x (F.freeNode l) = x (Fin.natAdd n l) := by
  rw [C.realScale_identity x hx]
  exact (C.free_eq_exp_realLogarithm hx l).symm

/-- The actual dependent real scales satisfy the same triangular formula
as the reevaluated scales, with the actual real background function. -/
theorem realScaleFunction_dependent (C : PacketCore Tag F n b)
    {x : Space (n + k)} (hx : x ∈ C.realDomain) (i : Fin m)
    (hi : i ∉ Set.range F.freeNode) :
    Real.log (C.realScaleFunction x i) =
      (∑ j, F.coefficient i j * C.realScaleFunction x j) +
        C.realBackgroundFunction x i := by
  rw [C.realScale_identity x hx i, Real.log_exp]
  have h := (C.flag_identity true C.firstBand (C.realLift x)
    (fun j => (x j : ℂ)) (C.realLogarithm x hx) (C.realBackground x hx)).2 i hi
  have hre := congrArg Complex.re h
  simp only [Complex.re_sum, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, Complex.exp_re,
    C.real_logarithm_values, Real.cos_zero, mul_one,
    C.realBackground_identity, Complex.ofReal_re] at hre
  simpa only [C.realScale_identity x hx] using hre

/-- Positivity of actual scales holds throughout the real domain. -/
theorem realScaleFunction_positive (C : PacketCore Tag F n b)
    {x : Space (n + k)} (hx : x ∈ C.realDomain) (i : Fin m) :
    0 < C.realScaleFunction x i := by
  rw [C.realScale_identity x hx i]
  exact Real.exp_pos _

/-- An actual real scale tuple is exactly the triangular reevaluation of
the point's free inputs and actual backgrounds. -/
theorem realScaleFunction_triangular (C : PacketCore Tag F n b)
    {x : Space (n + k)} (hx : x ∈ C.realDomain) :
    C.realScaleFunction x =
      triangularScale F (packetFreeInput x) (C.realBackgroundFunction x) := by
  apply triangularScale_unique
  · exact realScaleFunction_free C hx
  · intro i hi
    rw [← realScaleFunction_dependent C hx i hi,
      Real.exp_log (realScaleFunction_positive C hx i)]

/-- Points retaining the free values of a selected flag use precisely its
canonical background variation, with no copied dependent scale identities. -/
theorem realScaleFunction_variation (C : PacketCore Tag F n b)
    (S : FlagSequence F) (q : ℕ) {x : Space (n + k)} (hx : x ∈ C.realDomain)
    (hfree : ∀ l, x (Fin.natAdd n l) = S.scale q (F.freeNode l)) :
    C.realScaleFunction x =
      (packetBackgroundVariation S).scale q (C.realBackgroundFunction x) := by
  rw [realScaleFunction_triangular C hx]
  change triangularScale F (packetFreeInput x) _ = triangularScale F _ _
  congr 1
  exact funext hfree

/-- Arbitrary admissible ordinary changes at fixed selected free inputs
preserve divergence and the ordered hierarchy of the actual real scales. -/
theorem fixed_free_real_scale_hierarchy (C : PacketCore Tag F n b)
    (S : FlagSequence F) (hS : Saturated S)
    (x : ℕ → Space (n + k)) (hx : ∀ q, x q ∈ C.realDomain)
    (hfree : ∀ q l, x q (Fin.natAdd n l) = S.scale q (F.freeNode l)) :
    (∀ i, Tendsto (fun q => C.realScaleFunction (x q) i) atTop atTop) ∧
      ∀ i j, i < j → Tendsto
        (fun q => C.realScaleFunction (x q) j / C.realScaleFunction (x q) i)
        atTop (𝓝 0) := by
  obtain ⟨M, hM, hbound⟩ := C.real_background_bounded
  have hbox : ∀ q i, |C.realBackgroundFunction (x q) i| ≤ M := by
    intro q i
    have h := hbound (x q) (hx q) i
    rw [C.realBackground_identity (x q) (hx q) i, Complex.norm_real,
      Real.norm_eq_abs] at h
    exact h
  have ht : Tendsto (fun q => (q, C.realBackgroundFunction (x q))) atTop
      (backgroundVariationFilter m M) := by
    apply tendsto_id.prodMk
    exact tendsto_principal.mpr (Eventually.of_forall hbox)
  have heq (q : ℕ) := realScaleFunction_variation C S q (hx q) (hfree q)
  constructor
  · intro i
    have h := (Hilbert16.FlagSequences.background_uniform_hierarchy S
      (packetBackgroundVariation S) hS M hM.le i).1.comp ht
    simpa only [Function.comp_def, ← heq] using h
  · intro i j hij
    have h := (Hilbert16.FlagSequences.background_uniform_hierarchy S
      (packetBackgroundVariation S) hS M hM.le i).2 j hij |>.comp ht
    simpa only [Function.comp_def, ← heq] using h

end Hilbert16.AnalyticOperations
