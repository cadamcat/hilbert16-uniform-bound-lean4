import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.CollarGeometry
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.CollarLower
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.JoinDecay
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.LaterGap
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.LaterGrowth
import Hilbert16.PackageProofs.WeightedMaximum.WeightedGrowth
import Hilbert16.Retest.PrefixSupport
/-!
# Later children decay uniformly on the actual selected collars

The finite positive exponent gap pays the child's next-scale growth and
its entering loss. The current-background contour hierarchy and the
common geometry-error modulus pay the next scale; the join-cost lower
envelope pays the reference-logarithm loss.
Source: 03-separation.tex:1089–1102,1335–1355.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}

/-- One positive precision and one threshold suppress all requested later
children, on both lateral collars and on every member of the family. -/
theorem leaf_later_child_collar_decay (B : UniformPacketBounds A E)
    (ν : Hilbert16.Retest.FlagExponent m) (p : Fin m) (hp : p.val + 1 < m)
    (a : ℝ) (hzero : [] ∈ R.derivatives) (εlow : ℝ) (hεlow : 0 < εlow)
    (hlow : ∀ i, εlow ≤ (A.test i).geometry.epsilon p) :
    ∃ (c : ℝ), 0 < c ∧ ∃ H : RateThreshold m,
      (∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
      ∀ i sign t, a < t →
        (sign, PacketLabel.child p (prefixCoefficients (exponentCoordinates m ν) p) t) ∈
          R.labels → ∀ z, z ∈ ((A.test i).geometry.room sign p).collar →
        (A.test i).workingAnchor ≤ z.re → H.Ready (A.test i).path z.re →
        ‖Complex.exp (((a - t : ℝ) : ℂ) *
            ((A.test i).geometry.determination sign p).scale p z) *
          ((E i).raw sign (PacketLabel.child p
            (prefixCoefficients (exponentCoordinates m ν) p) t)).jet [] z‖ ≤
          Real.exp (-c * (A.test i).path.joinCost p z.re) := by
  obtain ⟨δ, hδ, hgap⟩ := leaf_requested_later_gap ν R p a
  let c := εlow * δ / 16
  have hc : 0 < c := div_pos (mul_pos hεlow hδ) (by norm_num)
  let L := B.constant * (A.commonBound ^ 2 + A.commonBound + (A.polylogBound : ℝ) + 2)
  have hA := A.commonBound_positive
  have hC := B.constant_positive
  have hL : 0 ≤ L := by dsimp [L]; positivity
  obtain ⟨HL, hHL, hlower⟩ := leaf_collar_scale_lower A
  obtain ⟨HG, hHG, hgrowth⟩ := leaf_child_current_background_growth B ν hzero
  obtain ⟨U, hU⟩ := eventually_atTop.mp
    ((tendsto_order.mp A.geometry_error.tends_zero).2 (c / B.constant)
      (div_pos hc B.constant_positive))
  obtain ⟨HT, hHT, htime⟩ := leaf_absolute_time_threshold A U
  obtain ⟨HD, hHD, habsorb⟩ := leaf_join_weighted_exponential_decay A c hc L hL
    (Real.exp B.constant) (Real.exp_pos _).le 1 zero_lt_one
  let H : RateThreshold m := ⟨HL.comparisons ++ (HG.comparisons ++
    (HT.comparisons ++ HD.comparisons))⟩
  refine ⟨c, hc, H, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with he | he
    · exact hHL e he
    · rcases List.mem_append.mp he with he | he
      · exact hHG e he
      · rcases List.mem_append.mp he with he | he
        · exact hHT e he
        · exact hHD e he
  · intro i sign t hat hlabel z hz hanchor hready
    let T := A.test i
    let G := T.geometry
    let J := T.path.joinCost p z.re
    let x := ((G.determination sign p).scale p z).re
    have hfr := leaf_collar_subset_fringe G sign p hz
    have hJ : 0 < J := div_pos (Real.exp_pos _) (G.rates_positive sign p z.re hz.1.1)
    have hlowG := hlower i sign p z hz
      (fun e he => hready e (List.mem_append_left _ he))
    have hlowx : εlow * J / 4 ≤ x := by
      have hmul := mul_le_mul_of_nonneg_right (hlow i) hJ.le
      dsimp [J, x, G, T] at *
      linarith
    have hx : 0 ≤ x := (by positivity : 0 ≤ εlow * J / 4).trans hlowx
    have hdiff := hgap sign t hat hlabel
    have hnegative : (a - t) * x ≤ -(4 * c) * J := by
      have h1 := mul_le_mul_of_nonneg_right (show a - t ≤ -δ by linarith) hx
      have h2 := mul_le_mul_of_nonneg_left hlowx hδ.le
      dsimp [c] at *
      nlinarith
    have hraw := hgrowth i sign p hp t hlabel z hfr hanchor
      (fun e he => hready e (List.mem_append_right _ (List.mem_append_left _ he)))
    have herr : G.error.value z.re ≤ c / B.constant :=
      (A.geometry_error_bound i z.re ((A.test i).cut_le_re_of_mem_room hz.1)).trans
        (hU z.re (htime i sign p z hz.1 (fun e he => hready e
          (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ he)))))).le
    have hnext := G.later_join_cost sign p (⟨p.val + 1, hp⟩ : Fin m) z
      (by change p.val < p.val + 1; omega) hz
    have hnextre : ((G.determination sign p).scale ⟨p.val + 1, hp⟩ z).re ≤
        c / B.constant * J :=
      (le_abs_self _).trans (hnext.trans (mul_le_mul_of_nonneg_right herr hJ.le))
    have hnextcost : B.constant * ((G.determination sign p).scale
        ⟨p.val + 1, hp⟩ z).re ≤ c * J := by
      have hmul := mul_le_mul_of_nonneg_left hnextre B.constant_positive.le
      have heq : B.constant * (c / B.constant * J) = c * J := by
        field_simp [B.constant_positive.ne']
      exact hmul.trans_eq heq
    have hsmall := habsorb i sign p z hz.1 (fun e he => hready e
      (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ he))))
    have hloss : L * T.path.referenceLog p z.re + B.constant ≤ c * J := by
      rw [← Real.exp_add, ← Real.exp_zero] at hsmall
      have h := Real.exp_le_exp.mp hsmall
      dsimp [J] at *
      linarith
    have hlograw : logPlusNorm (((E i).raw sign (PacketLabel.child p
        (prefixCoefficients (exponentCoordinates m ν) p) t)).jet [] z) ≤ 2 * c * J := by
      change logPlusNorm _ ≤ _ at hraw
      change logPlusNorm _ ≤ B.constant * ((G.determination sign p).scale
        ⟨p.val + 1, hp⟩ z).re + L * T.path.referenceLog p z.re + B.constant at hraw
      linarith
    have hnorm := Hilbert16.PackageProofs.WeightedMaximum.norm_le_exp_of_logPlusNorm_le hlograw
    rw [norm_mul, Complex.norm_exp, Complex.re_ofReal_mul]
    calc
      _ ≤ Real.exp ((a - t) * x) * Real.exp (2 * c * J) :=
        mul_le_mul_of_nonneg_left hnorm (Real.exp_pos _).le
      _ = Real.exp ((a - t) * x + 2 * c * J) := by rw [← Real.exp_add]
      _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith [hc, hJ])

end Hilbert16.PackageProofs.FirstLeafTargetFamilies
