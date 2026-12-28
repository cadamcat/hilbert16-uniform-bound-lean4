import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.EliminationCharts.BackgroundEvaluation
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
import Hilbert16.EliminationCharts.PacketPerturbations
/-!
# Absorbing free-coordinate perturbations into actual backgrounds

Keep original free scales in an auxiliary tuple and retain every actual
dependent scale. The finite triangular equations hold exactly after adding
the vanishing free-coordinate errors to the actual packet backgrounds.
-/

noncomputable section

namespace Hilbert16.EliminationCharts

open Set Filter Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {Tag : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- The actual real packet scales obey the original triangular equations
with their actual background samples. Source: `02-flags.tex:33–49`. -/
theorem packet_real_scale_dependency (C : PacketCore Tag F n b)
    {x : Space (n + k)} (hx : x ∈ C.realDomain) (i : Fin m)
    (hi : i ∉ Set.range F.freeNode) :
    Real.log (C.realScaleFunction x i) =
      ∑ j, F.coefficient i j * C.realScaleFunction x j + C.realBackgroundFunction x i := by
  have h := (C.flag_identity true C.firstBand (C.realLift x) (fun j => (x j : ℂ))
    (C.realLogarithm x hx) (C.realBackground x hx)).2 i hi
  have hexp (j : Fin m) : Complex.exp (C.realLogarithm x hx j).value =
      (C.realScaleFunction x j : ℂ) := by
    apply Complex.ext
    · simp only [Complex.exp_re, C.real_logarithm_values x hx j,
        Real.cos_zero, mul_one, Complex.ofReal_re, C.realScale_identity x hx j]
    · simp only [Complex.exp_im, C.real_logarithm_values x hx j,
        Real.sin_zero, mul_zero, Complex.ofReal_im]
  simp_rw [hexp, C.realBackground_identity x hx i] at h
  have hre := congrArg Complex.re h
  have hlog : Real.log (C.realScaleFunction x i) = (C.realLogarithm x hx i).value.re := by
    rw [C.realScale_identity x hx i, Real.log_exp]
  rw [hlog]
  simpa only [Complex.add_re, Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero] using hre

/-- Original free values and actual dependent values, before claiming any
asymptotic hierarchy for the auxiliary tuple. -/
def packetHybridScale (A : PacketRegimeWitness C) (x : ℕ → Space (n + k))
    (q : ℕ) (i : Fin m) : ℝ :=
  if i ∈ Set.range F.freeNode then A.flag.scale q i else C.realScaleFunction (x q) i

/-- The exact finite correction accounts only for the replaced free scales. -/
def packetAdjustedBackground (A : PacketRegimeWitness C) (x : ℕ → Space (n + k))
    (q : ℕ) (i : Fin m) : ℝ :=
  C.realBackgroundFunction (x q) i +
    ∑ j, F.coefficient i j * (C.realScaleFunction (x q) j - packetHybridScale A x q j)

theorem packetHybridScale_positive (A : PacketRegimeWitness C)
    (x : ℕ → Space (n + k)) (hx : ∀ q, x q ∈ C.realDomain) (q : ℕ) (i : Fin m) :
    0 < packetHybridScale A x q i := by
  unfold packetHybridScale
  split_ifs
  · exact A.flag.positive q i
  · rw [C.realScale_identity _ (hx q)]
    exact Real.exp_pos _

/-- The auxiliary tuple satisfies every dependent equation exactly.
Source: `02-flags.tex:33–49,197–217`. -/
theorem packetHybridScale_dependency (A : PacketRegimeWitness C)
    (x : ℕ → Space (n + k)) (hx : ∀ q, x q ∈ C.realDomain)
    (q : ℕ) (i : Fin m) (hi : i ∉ Set.range F.freeNode) :
    Real.log (packetHybridScale A x q i) =
      ∑ j, F.coefficient i j * packetHybridScale A x q j + packetAdjustedBackground A x q i := by
  have hsum : (∑ j, F.coefficient i j * C.realScaleFunction (x q) j) =
      (∑ j, F.coefficient i j * packetHybridScale A x q j) +
        ∑ j, F.coefficient i j *
          (C.realScaleFunction (x q) j - packetHybridScale A x q j) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  calc
    _ = Real.log (C.realScaleFunction (x q) i) := by rw [packetHybridScale, ite_eq_right hi]
    _ = (∑ j, F.coefficient i j * C.realScaleFunction (x q) j) +
        C.realBackgroundFunction (x q) i := packet_real_scale_dependency C (hx q) i hi
    _ = _ := by rw [hsum]; unfold packetAdjustedBackground; ring

/-- The difference between actual and auxiliary scales tends to zero
because it is supported only on perturbed independent free inputs. -/
theorem packetHybridScale_error_tends_zero (A : PacketRegimeWitness C)
    (x : ℕ → Space (n + k)) (hx : ∀ q, x q ∈ C.realDomain)
    (hclose : Tendsto (fun q => x q - A.point q) atTop (𝓝 0)) (i : Fin m) :
    Tendsto (fun q => C.realScaleFunction (x q) i - packetHybridScale A x q i)
      atTop (𝓝 0) := by
  classical
  by_cases hi : i ∈ Set.range F.freeNode
  · obtain ⟨j, rfl⟩ := hi
    have hd := ((continuous_apply (Fin.natAdd n j)).tendsto
      (0 : Space (n + k))).comp hclose
    change Tendsto (fun q => x q (Fin.natAdd n j) - A.point q (Fin.natAdd n j))
      atTop (𝓝 0) at hd
    apply hd.congr' (Eventually.of_forall fun q => ?_)
    have ha : A.flag.scale q (F.freeNode j) = A.point q (Fin.natAdd n j) :=
      (A.flag_scale q _).trans (packet_real_free_scale C (A.admissible q) j)
    rw [packetHybridScale, ite_eq_left ⟨j, rfl⟩, C.realScale_identity _ (hx q),
      packet_real_free_scale C (hx q) j, ha]
  · simpa only [packetHybridScale, ite_eq_right hi, sub_self] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))

/-- The full adjusted-background correction vanishes as an actual vector.
It does not require any derivative bound for free-node backgrounds.
Source: `02-flags.tex:197–217`; `05-elimination.tex:936–941`. -/
theorem packetAdjustedBackground_error_tends_zero (A : PacketRegimeWitness C)
    (x : ℕ → Space (n + k)) (hx : ∀ q, x q ∈ C.realDomain)
    (hclose : Tendsto (fun q => x q - A.point q) atTop (𝓝 0)) :
    Tendsto (fun q => packetAdjustedBackground A x q - C.realBackgroundFunction (x q))
      atTop (𝓝 0) := by
  apply tendsto_pi_nhds.mpr
  intro i
  have h := tendsto_finsetSum Finset.univ (fun j _ =>
    (packetHybridScale_error_tends_zero A x hx hclose j).const_mul (F.coefficient i j))
  simpa only [Pi.sub_apply, Pi.zero_apply, packetAdjustedBackground, add_sub_cancel_left,
    mul_zero, Finset.sum_const_zero] using h

/-- One fixed background box contains all sufficiently late adjusted
backgrounds of any admitted vanishing perturbation. -/
theorem packetAdjustedBackground_eventually_bounded (A : PacketRegimeWitness C)
    (x : ℕ → Space (n + k)) (hx : ∀ q, x q ∈ C.realDomain)
    (hclose : Tendsto (fun q => x q - A.point q) atTop (𝓝 0)) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ q in atTop, ∀ i, |packetAdjustedBackground A x q i| ≤ M := by
  obtain ⟨K, hK, hb⟩ := packet_realBackground_bound C
  have h := packetAdjustedBackground_error_tends_zero A x hx hclose
  refine ⟨K + 1, by linarith, ?_⟩
  filter_upwards [h.eventually (ball_mem_nhds (0 : Space m) zero_lt_one)] with q hq i
  have herr : ‖packetAdjustedBackground A x q - C.realBackgroundFunction (x q)‖ < 1 := by
    simpa only [mem_ball, dist_zero_right] using hq
  have hnorm : ‖packetAdjustedBackground A x q‖ ≤
      ‖packetAdjustedBackground A x q - C.realBackgroundFunction (x q)‖ +
        ‖C.realBackgroundFunction (x q)‖ := by
    calc
      _ = ‖(packetAdjustedBackground A x q - C.realBackgroundFunction (x q)) +
          C.realBackgroundFunction (x q)‖ := by rw [sub_add_cancel]
      _ ≤ _ := norm_add_le _ _
  exact (norm_le_pi_norm _ i).trans (by simpa only [Real.norm_eq_abs] using
    (show ‖packetAdjustedBackground A x q‖ ≤ K + 1 by linarith [hb (x q) (hx q)]))

/-- Canonical triangular reevaluation with the original free scales. -/
def flagBackgroundVariation (A : FlagSequence F) : RealBackgroundVariation A where
  scale := reevaluatedScale A
  positive := reevaluatedScale_positive A
  free_fixed := fun q background j => reevaluatedScale_free A q background _ ⟨j, rfl⟩
  dependent := reevaluatedScale_dependent A

/-- The auxiliary scales are the actual triangular reevaluation at their
adjusted backgrounds, by uniqueness of the finite triangular equations.
Source: `02-flags.tex:197–217`. -/
theorem packetHybridScale_eq_reevaluation (A : PacketRegimeWitness C)
    (x : ℕ → Space (n + k)) (hx : ∀ q, x q ∈ C.realDomain) (q : ℕ) :
    packetHybridScale A x q =
      (flagBackgroundVariation A.flag).scale q (packetAdjustedBackground A x q) := by
  apply triangular_scale_unique (F := F) _ _ (packetAdjustedBackground A x q)
    (packetHybridScale_positive A x hx q)
    ((flagBackgroundVariation A.flag).positive q _)
  · intro i hi
    rw [packetHybridScale, ite_eq_left hi]
    exact (reevaluatedScale_free A.flag q _ i hi).symm
  · exact packetHybridScale_dependency A x hx q
  · exact (flagBackgroundVariation A.flag).dependent q _

end Hilbert16.EliminationCharts

#print axioms Hilbert16.EliminationCharts.packet_real_scale_dependency
#print axioms Hilbert16.EliminationCharts.packetHybridScale_dependency
#print axioms Hilbert16.EliminationCharts.packetHybridScale_error_tends_zero
#print axioms Hilbert16.EliminationCharts.packetAdjustedBackground_error_tends_zero
#print axioms Hilbert16.EliminationCharts.packetAdjustedBackground_eventually_bounded
#print axioms Hilbert16.EliminationCharts.packetHybridScale_eq_reevaluation
