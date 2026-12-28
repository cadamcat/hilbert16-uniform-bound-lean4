import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
import Hilbert16.FlagSequences.FlagOperations
import Hilbert16.FlagSequences.LinearReduction
import Hilbert16.FlagSequences.LogRelations
import Hilbert16.FlagSequences.PromotionLog
import Hilbert16.Separation.Flags
/-! # Ordinary linear arguments in a joint affine reduction -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.RawPackets

open Set Filter Hilbert16.Blueprint Hilbert16.FlagSequences
open scoped Topology

/-- A convergent affine expression has no nonzero divergent scale coefficient.
Source: 02-flags.tex:109–118. -/
theorem ordered_affine_coefficients_eq_zero {s : ℕ}
    (Z : Hilbert16.Separation.OrderedScaleFamily (atTop : Filter ℕ) s)
    (c : Space s) (b : ℕ → ℝ) (B L : ℝ) (hb : Tendsto b atTop (𝓝 B))
    (hlimit : Tendsto (fun q => (∑ i, c i * Z.value i q) + b q) atTop (𝓝 L)) :
    ∀ i, c i = 0 := by
  classical
  by_contra h
  have hnonempty : (Finset.univ.filter (fun i => c i ≠ 0)).Nonempty := by
    obtain ⟨i, hi⟩ := not_forall.mp h
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  let support := Finset.univ.filter (fun i => c i ≠ 0)
  let first := support.min' hnonempty
  have hfirst : c first ≠ 0 := (Finset.mem_filter.mp (support.min'_mem hnonempty)).2
  have hbefore : ∀ i, i < first → c i = 0 := by
    intro i hi
    by_contra hci
    exact (not_le_of_gt hi)
      (support.min'_le i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hci⟩))
  have hone := Z.tendsto_affine_div_leading hfirst hbefore (eventually_abs_bound hb)
  have hzero : Tendsto
      (fun q => ((∑ i, c i * Z.value i q) + b q) / (c first * Z.value first q))
      atTop (𝓝 0) := by
    simpa only [div_div, mul_comm, zero_div] using
      (hlimit.div_atTop (Z.divergent first)).div_const (c first)
  have : (1 : ℝ) = 0 := tendsto_nhds_unique hone hzero
  norm_num at this

/-- Split a linear form into its scale coefficients and its ordinary part.
Source: 02-flags.tex:109–118. -/
theorem linear_form_split {s r : ℕ} (L : Space (s + r) →L[ℝ] ℝ) :
    ∃ (c : Space s) (ordinary : Space r →L[ℝ] ℝ),
      ∀ z t, L (Fin.append z t) = (∑ i, c i * z i) + ordinary t := by
  classical
  let embed : Space r →L[ℝ] Space (s + r) :=
    ContinuousLinearMap.pi (Fin.addCases (fun _ => 0) (fun j => ContinuousLinearMap.proj j))
  let c : Space s := fun i => L (Fin.append (Pi.single i 1) 0)
  refine ⟨c, L.comp embed, ?_⟩
  intro z t
  have hsum : Fin.append z (0 : Space r) =
      ∑ i, z i • Fin.append (Pi.single i (1 : ℝ)) (0 : Space r) := by
    ext j
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply]
    · simp [Finset.sum_apply, Pi.smul_apply]
  have hadd : Fin.append z t = Fin.append z (0 : Space r) + embed t := by
    ext j
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;> simp [embed]
  rw [hadd, map_add, hsum, map_sum]
  simp [c, mul_comm]

/-- A convergent original linear argument factors through the ordinary
coordinates of the actual joint reduction, on the entire independent space.
Source: 02-flags.tex:109–118; 11-counting.tex:838–854. -/
theorem linearFlagReduction_ordinary_linear_form {d : ℕ}
    {input : ℕ → Space d} (D : LinearFlagReduction input)
    (L : Space d →L[ℝ] ℝ) (v : ℝ)
    (hlimit : Tendsto (fun q => L (input q)) atTop (𝓝 v)) :
    ∃ ordinary : Space D.ordinaryCount →L[ℝ] ℝ,
      ∀ z t, L (D.coordinateChange.symm (Fin.append z t)) = ordinary t := by
  let transformed := L.comp D.coordinateChange.symm.toContinuousLinearMap
  obtain ⟨c, ordinary, hsplit⟩ := linear_form_split
    (s := D.scaleCount) (r := D.ordinaryCount) transformed
  have hsequence : ∀ q, L (input (D.subsequence q)) =
      (∑ i, c i * D.flag.sequence.scale q i) + ordinary (D.flag.ordinary q) := by
    intro q
    rw [← hsplit, ← D.exact_coordinates]
    simp [transformed]
  have hc : ∀ i, c i = 0 := ordered_affine_coefficients_eq_zero
    (orderedOfFlag D.flag.sequence) c (fun q => ordinary (D.flag.ordinary q))
    (ordinary D.flag.ordinaryLimit) v
    ((ordinary.continuous.tendsto _).comp D.flag.ordinary_converges)
    (by simpa only [Function.comp_def, hsequence, orderedOfFlag] using
      hlimit.comp D.strictMono.tendsto_atTop)
  refine ⟨ordinary, fun z t => ?_⟩
  change transformed (Fin.append z t) = ordinary t
  rw [hsplit]
  simp only [hc, zero_mul, Finset.sum_const_zero, zero_add]

/-- The entire convergent tuple of linear arguments is ordinary, with the
same exact factorization on independent coordinate values.
Source: 02-flags.tex:109–118; 11-counting.tex:838–854. -/
theorem linearFlagReduction_ordinary_linear_map {d u : ℕ}
    {input : ℕ → Space d} (D : LinearFlagReduction input)
    (L : Space d →L[ℝ] Space u) (v : Space u)
    (hlimit : Tendsto (fun q => L (input q)) atTop (𝓝 v)) :
    ∃ ordinary : Space D.ordinaryCount →L[ℝ] Space u,
      ∀ z t, L (D.coordinateChange.symm (Fin.append z t)) = ordinary t := by
  have hi : ∀ i : Fin u, ∃ ordinary : Space D.ordinaryCount →L[ℝ] ℝ,
      ∀ z t, L (D.coordinateChange.symm (Fin.append z t)) i = ordinary t := by
    intro i
    exact linearFlagReduction_ordinary_linear_form D
      ((ContinuousLinearMap.proj i).comp L) (v i)
      ((continuous_apply i).tendsto v |>.comp hlimit)
  choose ordinary hordinary using hi
  refine ⟨ContinuousLinearMap.pi ordinary, ?_⟩
  intro z t
  ext i
  exact hordinary i z t

end Hilbert16.RawPackets
