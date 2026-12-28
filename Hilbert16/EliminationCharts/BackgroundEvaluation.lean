import Hilbert16.Blueprint.Elimination.CommonDomains.SourceBlock
import Hilbert16.Blueprint.Elimination.DeferredFloor.OrdinaryVariation
import Hilbert16.Blueprint.Elimination.Monomials.AnchorBackgroundJets
import Hilbert16.Blueprint.Elimination.Monomials.CurrentScaleChart
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
import Hilbert16.EliminationCharts.ThresholdTransport
import Hilbert16.EliminationNumerics.MonomialTools
/-!
# Actual triangular reevaluation under ordinary variation

The free scales stay fixed, and the dependent scales are uniquely determined
by their triangular equations. This identifies actual chart values with the
background reevaluation used in uniform flag comparisons.
-/

noncomputable section

namespace Hilbert16.EliminationCharts

open Set Filter Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {m k n : ℕ} {F : FlagSignature m k}

/-- Solve the triangular equations from the last node upwards, retaining
the original free scales. Source: `02-flags.tex:192–217`. -/
def reevaluatedScale (A : FlagSequence F) (q : ℕ) (b : Space m) (i : Fin m) : ℝ :=
  if i ∈ Set.range F.freeNode then A.scale q i else
    Real.exp ((∑ j, if h : i < j then
      F.coefficient i j * reevaluatedScale A q b j else 0) + b i)
termination_by m - i.val
decreasing_by omega

theorem reevaluatedScale_positive (A : FlagSequence F) (q : ℕ) (b : Space m) (i : Fin m) :
    0 < reevaluatedScale A q b i := by
  rw [reevaluatedScale]
  split_ifs
  · exact A.positive q i
  · exact Real.exp_pos _

theorem reevaluatedScale_free (A : FlagSequence F) (q : ℕ) (b : Space m)
    (i : Fin m) (hi : i ∈ Set.range F.freeNode) :
    reevaluatedScale A q b i = A.scale q i := by
  rw [reevaluatedScale, if_pos hi]

theorem reevaluatedScale_dependent (A : FlagSequence F) (q : ℕ) (b : Space m)
    (i : Fin m) (hi : i ∉ Set.range F.freeNode) :
    Real.log (reevaluatedScale A q b i) =
      ∑ j, F.coefficient i j * reevaluatedScale A q b j + b i := by
  rw [reevaluatedScale, if_neg hi, Real.log_exp]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  by_cases hij : i < j
  · simp only [dif_pos hij]
  · simp only [dif_neg hij, F.triangular i j (not_lt.mp hij), zero_mul]

/-- The actual background-variation carrier has no unspecified scale choices. -/
def chartBackgroundVariation (C : CurrentScaleChart F n) : RealBackgroundVariation C.flag where
  scale := reevaluatedScale C.flag
  positive := reevaluatedScale_positive C.flag
  free_fixed := fun q b l => reevaluatedScale_free C.flag q b _ ⟨l, rfl⟩
  dependent := reevaluatedScale_dependent C.flag

/-- Positive solutions with the same free values and backgrounds agree.
Source: `02-flags.tex:33–49,192–217`. -/
theorem triangular_scale_unique (z z' b : Space m)
    (hz : ∀ i, 0 < z i) (hz' : ∀ i, 0 < z' i)
    (hfree : ∀ i, i ∈ Set.range F.freeNode → z i = z' i)
    (hdep : ∀ i, i ∉ Set.range F.freeNode →
      Real.log (z i) = ∑ j, F.coefficient i j * z j + b i)
    (hdep' : ∀ i, i ∉ Set.range F.freeNode →
      Real.log (z' i) = ∑ j, F.coefficient i j * z' j + b i) : z = z' := by
  funext first
  apply EliminationNumerics.downward_induction first (fun i => z i = z' i) _ first le_rfl
  intro i _ hih
  by_cases hi : i ∈ Set.range F.freeNode
  · exact hfree i hi
  · have hlog : Real.log (z i) = Real.log (z' i) := by
      rw [hdep i hi, hdep' i hi]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      by_cases hij : i < j
      · rw [hih j hij]
      · simp only [F.triangular i j (not_lt.mp hij), zero_mul]
    have h := congrArg Real.exp hlog
    simpa only [Real.exp_log (hz i), Real.exp_log (hz' i)] using h

/-- Current chart scales are exactly the reevaluation at their current
backgrounds, with all old free inputs retained. -/
theorem ordinary_scales_eq (C : CurrentScaleChart F n) (q : ℕ) {t : Space n}
    (ht : t ∈ ball (sourceBlock (C.point q)) C.room) :
    C.scale q (ordinaryVariation C q t) =
      (chartBackgroundVariation C).scale q (C.background q (ordinaryVariation C q t)) := by
  have hx := ordinaryVariation_mem C q ht
  apply triangular_scale_unique (F := F) _ _ (C.background q (ordinaryVariation C q t))
    (C.positive q _ hx) ((chartBackgroundVariation C).positive q _)
  · rintro i ⟨l, rfl⟩
    rw [(chartBackgroundVariation C).free_fixed]
    have h0 := C.room_inside q _ (mem_ball_self C.room_positive) fun i _ => by
      rw [dist_self]; exact C.freeRoom_positive q
    have h := congrFun (C.anchor_scale q) (F.freeNode l)
    rw [C.free_scale q _ h0] at h
    rw [C.free_scale q _ hx]
    simpa only [ordinaryVariation, Fin.append_right] using h
  · exact C.dependent_scale q _ hx
  · exact (chartBackgroundVariation C).dependent q _

/-- One actual background box works on every original physical domain. -/
theorem chart_background_bound (C : CurrentScaleChart F n) :
    ∃ M : ℝ, 0 < M ∧ ∀ q x, x ∈ C.domain q → ∀ i, |C.background q x i| ≤ M := by
  obtain ⟨M, hM, hb⟩ := C.background_jets.bounded
  refine ⟨M, hM, fun q x hx i => ?_⟩
  have h := hb q x hx
  rw [norm_iteratedFDeriv_zero] at h
  exact (norm_le_pi_norm _ i).trans h

/-- Uniform background comparisons transfer to the whole ordinary room,
whose center may depend on the numerical index. -/
theorem ordinary_background_eventually (C : CurrentScaleChart F n) {M : ℝ}
    (hM : ∀ q x, x ∈ C.domain q → ∀ i, |C.background q x i| ≤ M)
    {P : ℕ × Space m → Prop}
    (hP : ∀ᶠ p in backgroundVariationFilter m M, P p) :
    ∀ᶠ q in atTop, ∀ t ∈ ball (sourceBlock (C.point q)) C.room,
      P (q, C.background q (ordinaryVariation C q t)) := by
  have h := Filter.eventually_prod_principal_iff.mp hP
  filter_upwards [h] with q hq t ht
  exact hq _ (hM q _ (ordinaryVariation_mem C q ht))

#print axioms reevaluatedScale_positive
#print axioms reevaluatedScale_free
#print axioms reevaluatedScale_dependent
#print axioms chartBackgroundVariation
#print axioms triangular_scale_unique
#print axioms ordinary_scales_eq
#print axioms chart_background_bound
#print axioms ordinary_background_eventually

end Hilbert16.EliminationCharts
