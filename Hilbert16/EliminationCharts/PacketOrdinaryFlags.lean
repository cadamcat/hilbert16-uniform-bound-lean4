import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.FlagSequences.OrdinaryPromotion
/-!
# Ordinary flags from actual packet anchors

Projecting the full scale tuple to its free nodes recovers the actual
independent packet inputs. Analytic real backgrounds therefore supply an
ordinary flag on an open chart retaining every old scale variable.
-/

noncomputable section

namespace Hilbert16.EliminationCharts

open Set Filter
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {Tag : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The selected free scale equals its actual independent real input.
Source: `04-calculus.tex:141–158`; `05-elimination.tex:100–135`. -/
theorem packet_real_free_scale (C : PacketCore Tag F n b)
    {x : Space (n + k)} (hx : x ∈ C.realDomain) (j : Fin k) :
    Real.exp (C.realLogarithm x hx (F.freeNode j)).value.re = x (Fin.natAdd n j) := by
  have h := (C.flag_identity true C.firstBand (C.realLift x) (fun i => (x i : ℂ))
    (C.realLogarithm x hx) (C.realBackground x hx)).1 j
  have hre := congrArg Complex.re h
  simpa only [Complex.exp_re, C.real_logarithm_values x hx (F.freeNode j),
    Real.cos_zero, mul_one, Complex.ofReal_re] using hre

/-- Recover independent packet inputs from ordinary and full scale inputs. -/
def packetFlagProjection (F : FlagSignature m k) (n : ℕ) :
    Space (n + m) →L[ℝ] Space (n + k) :=
  Hilbert16.FlagSequences.coordinatePullback (id : Fin n → Fin n) F.freeNode

theorem packetFlagProjection_append (t : Space n) (z : Space m) :
    packetFlagProjection F n (Fin.append t z) = Fin.append t (fun j => z (F.freeNode j)) := by
  simp [packetFlagProjection, Function.comp_def]

/-- At every original anchor, the projection recovers the entire original
tuple, not just its ordinary part. -/
theorem packetFlagProjection_anchor (C : PacketCore Tag F n b)
    (A : PacketRegimeWitness C) (q : ℕ) :
    packetFlagProjection F n
      (Fin.append (fun i => A.point q (Fin.castAdd k i)) (A.flag.scale q)) = A.point q := by
  rw [packetFlagProjection_append]
  ext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp
  · simp only [Fin.append_right, A.flag_scale]
    exact packet_real_free_scale C (A.admissible q) j

/-- Actual packet anchors and analytic background functions construct the
ordinary flag needed for coordinate promotion. The chart retains all old
scale variables; its independent free-node projection is the original
packet room. Source: `02-flags.tex:25–49`; `05-elimination.tex:100–150`. -/
def packetOrdinaryFlag (C : PacketCore Tag F n b) (A : PacketRegimeWitness C) :
    OrdinaryFlag F n where
  sequence := A.flag
  ordinary := fun q i => A.point q (Fin.castAdd k i)
  ordinaryLimit := b
  ordinary_converges := A.ordinary_converges
  chart := (packetFlagProjection F n) ⁻¹' C.realDomain
  chart_open := C.realDomain_open.preimage (packetFlagProjection F n).continuous
  selected_inside := by
    intro q
    change packetFlagProjection F n _ ∈ C.realDomain
    rw [packetFlagProjection_anchor]
    exact A.admissible q
  backgroundValue := fun i x => C.realBackgroundFunction (packetFlagProjection F n x) i
  background_analytic := by
    intro i x hx
    exact ((ContinuousLinearMap.proj i : Space m →L[ℝ] ℝ).analyticAt _).comp
      ((C.realBackground_analytic _ hx).comp ((packetFlagProjection F n).analyticAt x))
  background_identity := by
    intro q i _
    rw [packetFlagProjection_anchor, A.flag_background q i]
    exact congrArg Complex.re (C.realBackground_identity _ (A.admissible q) i)

/-- A real sequence that is eventually nonzero has an increasing subsequence
with one fixed sign. Source: `05-elimination.tex:100–143`. -/
theorem signed_nonzero_subsequence (f : ℕ → ℝ) (hf : ∀ᶠ q in atTop, f q ≠ 0) :
    ∃ (sign : Bool) (s : ℕ → ℕ), StrictMono s ∧
      ∀ q, 0 < lateralSign sign * f (s q) := by
  have hor : ∀ᶠ q in atTop, 0 < f q ∨ f q < 0 :=
    hf.mono fun _ h => (lt_or_gt_of_ne h).symm
  rcases frequently_or_distrib.mp hor.frequently with hpos | hneg
  · obtain ⟨s, hs, h⟩ := extraction_of_frequently_atTop hpos
    exact ⟨true, s, hs, by simpa only [lateralSign, ite_true, one_mul] using h⟩
  · obtain ⟨s, hs, h⟩ := extraction_of_frequently_atTop hneg
    refine ⟨false, s, hs, fun q => ?_⟩
    simpa only [lateralSign, Bool.false_eq_true, ite_false, neg_mul, one_mul] using
      neg_pos.mpr (h q)

end Hilbert16.EliminationCharts
