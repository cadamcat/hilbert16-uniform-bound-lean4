import Mathlib.Topology.Order.Compact
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.FlagSequences.LogRelations
import Hilbert16.FlagSequences.SuffixAffine
import Hilbert16.RawPackets.FrameChartDefs
import Hilbert16.RawPackets.Pending.NormalizedAtomicGraphFrameChart.ChartUniformScales
import Hilbert16.RawPackets.Pending.NormalizedAtomicGraphFrameChart.ProductRoom
import Hilbert16.Separation.Flags
/-! # Fixed ordinary rooms for affine clock margins -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.RawPackets

open Set Filter Hilbert16.Blueprint Hilbert16.FlagSequences
open scoped Topology

/-- An open neighborhood in a finite coordinate space contains a positive
closed ball about each of its points. -/
theorem exists_closedBall_in_open {n : ℕ} {b : Space n} {O : Set (Space n)}
    (hO : IsOpen O) (hb : b ∈ O) :
    ∃ radius : ℝ, 0 < radius ∧ Metric.closedBall b radius ⊆ O := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hO.mem_nhds hb)
  refine ⟨ε / 2, by positivity, ?_⟩
  intro t ht
  apply hball
  exact Metric.mem_ball.mpr ((Metric.mem_closedBall.mp ht).trans_lt (by linarith))

/-- An affine function with a strict margin along the selected anchors has
a fixed ordinary ball on whose whole closure the same inequality holds at
a tail of the selected free inputs. Nonzero scale parts have positive
leading coefficient; zero scale parts keep their strict limiting margin.
Source: 02-flags.tex:197–259; 11-counting.tex:838–871. -/
theorem flagAffine_uniform_margin {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    (C : RealFlagCoordinates F n b) (f : Space (n + k) → ℝ) (lower : ℝ)
    (haffine : FlagAffine C f)
    (hmargin : ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ q in atTop, lower + ε ≤ f (C.reference q)) :
    ∃ radius : ℝ, 0 < radius ∧ Metric.closedBall b radius ⊆ C.ordinaryDomain ∧
      ∀ᶠ q in atTop, ∀ t ∈ Metric.closedBall b radius,
        lower < f (realFlagFixedFreePoint C q t) := by
  classical
  obtain ⟨c, r, _, hr, hidentity⟩ := haffine
  obtain ⟨ε, hε, hmargin⟩ := hmargin
  have hrconverges : Tendsto
      (fun q => r (fun j => C.reference q (Fin.castAdd k j))) atTop (𝓝 (r b)) :=
    ((hr b C.ordinary_contains).continuousAt.tendsto).comp C.ordinary_limit
  have href : ∀ q, f (C.reference q) =
      (∑ j, c j * C.flag.scale q j) + r (fun j => C.reference q (Fin.castAdd k j)) := by
    intro q
    simpa only [C.reference_scale q] using
      hidentity (C.reference q) ⟨C.reference_ordinary q, C.reference_free q⟩
  by_cases hzero : ∀ j, c j = 0
  · have hlimit : Tendsto (fun q => f (C.reference q)) atTop (𝓝 (r b)) := by
      simpa only [href, hzero, zero_mul, Finset.sum_const_zero, zero_add] using hrconverges
    have hlimitMargin : lower + ε ≤ r b := ge_of_tendsto hlimit hmargin
    have hb : b ∈ C.ordinaryDomain ∩ r ⁻¹' Ioi lower :=
      ⟨C.ordinary_contains, by change lower < r b; linarith⟩
    have hopen : IsOpen (C.ordinaryDomain ∩ r ⁻¹' Ioi lower) :=
      hr.continuousOn.isOpen_inter_preimage C.ordinary_open isOpen_Ioi
    obtain ⟨radius, hpositive, hball⟩ := exists_closedBall_in_open hopen hb
    refine ⟨radius, hpositive, fun t ht => (hball ht).1, Eventually.of_forall ?_⟩
    intro q t ht
    rw [hidentity _ (realFlagFixedFreePoint_mem C q t (hball ht).1)]
    simpa only [hzero, zero_mul, Finset.sum_const_zero, zero_add,
      realFlagFixedFreePoint, Fin.append_left, mem_preimage, mem_Ioi] using (hball ht).2
  · let support := Finset.univ.filter (fun j => c j ≠ 0)
    have hnonempty : support.Nonempty := by
      obtain ⟨j, hj⟩ := not_forall.mp hzero
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
    let first := support.min' hnonempty
    have hfirst : c first ≠ 0 := (Finset.mem_filter.mp (support.min'_mem hnonempty)).2
    have hbefore : ∀ j, j < first → c j = 0 := by
      intro j hj
      by_contra hc
      exact (not_le_of_gt hj) (support.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hc⟩))
    have hlim := suffix_affine_limit (fun j q => C.flag.scale q j) first
      (fun q => C.flag.positive q first) (C.flag.diverges first)
      (fun j hj => C.flag.hierarchy first j hj) c hbefore
      (fun q => r (fun j => C.reference q (Fin.castAdd k j))) (eventually_abs_bound hrconverges)
    have hlow : Tendsto (fun q => (lower + ε) / C.flag.scale q first) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (C.flag.diverges first)
    have hnonneg : 0 ≤ c first := le_of_tendsto_of_tendsto hlow hlim (by
      filter_upwards [hmargin] with q hq
      rw [href q] at hq
      exact (div_le_div_iff_of_pos_right (C.flag.positive q first)).mpr hq)
    have hpositive : 0 < c first := lt_of_le_of_ne hnonneg hfirst.symm
    obtain ⟨radius, hrad, hinside⟩ := exists_closedBall_in_open C.ordinary_open C.ordinary_contains
    let O := Metric.closedBall b radius
    let Z := realFlagUniformFamily C O hinside
    have hcompact : IsCompact O := isCompact_closedBall b radius
    obtain ⟨M, hM⟩ := (hcompact.image_of_continuousOn ((hr.continuousOn.mono hinside).abs)).bddAbove
    have hbound : ∃ M : ℝ, ∀ᶠ qt : ℕ × Space n in (atTop : Filter ℕ) ×ˢ principal O,
        |r qt.2| ≤ M := by
      refine ⟨M, eventually_prod_principal_iff.mpr (Eventually.of_forall ?_)⟩
      intro q t ht
      exact hM (mem_image_of_mem _ ht)
    have huniform := suffix_affine_limit Z.value first (Z.positive first) (Z.divergent first)
      (fun j hj => Z.separated first j hj) c hbefore (fun qt => r qt.2) hbound
    have hdiv := divergent_of_positive_ratio (Z.divergent first) hpositive huniform
    have hstrict := eventually_prod_principal_iff.mp (hdiv.eventually (eventually_gt_atTop lower))
    refine ⟨radius, hrad, hinside, hstrict.mono ?_⟩
    intro q hq t ht
    have heq : f (realFlagFixedFreePoint C q t) =
        (∑ j, c j * Z.value j (q, t)) + r t := by
      rw [hidentity _ (realFlagFixedFreePoint_mem C q t (hinside ht))]
      simp only [realFlagFixedFreePoint, Fin.append_left]
      apply congrArg (fun a => a + r t)
      apply Finset.sum_congr rfl
      intro j _
      exact congrArg (fun a => c j * a) (realFlagUniformFamily_agrees C O hinside q t ht j).symm
    rw [heq]
    exact hq t ht

end Hilbert16.RawPackets
