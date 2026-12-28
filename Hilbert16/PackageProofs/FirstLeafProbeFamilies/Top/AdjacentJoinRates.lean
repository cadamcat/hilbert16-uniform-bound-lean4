import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.AdjacentRates
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.CollarGeometry
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.FiniteSensitivity
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.JoinDecay
/-!
# Exponential comparison of adjacent later rates on old collars

The original background-join precision passes through the finite
triangular logarithms. The actual join cost absorbs the fixed logarithmic
sensitivity loss with one common finite threshold.
Source: 03-separation.tex:270–294,1106–1114,1335–1407.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafProbeFamilies
open Set Hilbert16.Blueprint
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}

/-- All later logarithms and scales have the original adjacent-background
join precision, up to one common logarithmic exponential factor. -/
theorem probe_adjacent_join_rate_estimate (B : UniformPacketBounds A E) :
    ∃ D : ℝ, 0 < D ∧ ∃ H : RateThreshold m,
      (∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
      ∀ i sign p (hp : p.val + 1 < m) l z,
        p < l → z ∈ ((A.test i).geometry.room sign p).collar →
        H.Ready (A.test i).path z.re →
        ‖((A.test i).geometry.determination sign p).logarithm l z -
          ((A.test i).geometry.determination sign ⟨p.val + 1, hp⟩).logarithm l z‖ ≤
          B.constant * Real.exp (D * (A.test i).path.referenceLog p z.re -
            B.joinPrecision * (A.test i).path.joinCost p z.re) ∧
        ‖((A.test i).geometry.determination sign p).scale l z -
          ((A.test i).geometry.determination sign ⟨p.val + 1, hp⟩).scale l z‖ ≤
          B.constant * Real.exp (D * (A.test i).path.referenceLog p z.re -
            B.joinPrecision * (A.test i).path.joinCost p z.re) := by
  obtain ⟨D, hD, hsensitivity⟩ := probe_band_difference_multiplier F
  obtain ⟨H₀, hH₀, hgeometry⟩ := probe_geometry_threshold A
  let H : RateThreshold m := ⟨H₀.comparisons ++ B.threshold.comparisons⟩
  refine ⟨D, hD, H, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with he | he
    · exact hH₀ e he
    · exact B.threshold_expressions e he
  · intro i sign p hp l z hpl hz hready
    let next : Fin m := ⟨p.val + 1, hp⟩
    have hpn : p ≤ next := by change p.val ≤ p.val + 1; omega
    have hnl : next ≤ l := by change p.val + 1 ≤ l.val; exact hpl
    have hz' := (A.test i).geometry.fringe_overlap sign p hp
      (probe_collar_subset_fringe (A.test i).geometry sign p hz)
    obtain ⟨horder, herr⟩ := hgeometry i sign p z hz.1
      (fun e he => hready e (List.mem_append_left _ he))
    have hbready : B.threshold.Ready (A.test i).path z.re :=
      fun e he => hready e (List.mem_append_right _ he)
    let K := B.constant * Real.exp (-B.joinPrecision * (A.test i).path.joinCost p z.re)
    have hbackground : ∀ r : Fin m, l ≤ r →
        ‖((A.test i).geometry.determination sign p).background z r -
          ((A.test i).geometry.determination sign next).background z r‖ ≤ K := by
      intro r _
      have h := B.background_join i sign p hp r z hz hbready
      rwa [(E i).background_identity sign p r z hz.1,
        (E i).background_identity sign next r z hz'] at h
    obtain ⟨hlog, hscale⟩ := hsensitivity (A.test i).path (A.test i).geometry
      sign sign p next next l l z K hz.1 hz' hpn le_rfl
      (by change p.val + 1 ≤ l.val + 1; omega) le_rfl horder herr
      (mul_nonneg B.constant_positive.le (Real.exp_pos _).le) hbackground
    have hmult : Real.exp (D * (A.test i).path.referenceLog next z.re) * K ≤
        B.constant * Real.exp (D * (A.test i).path.referenceLog p z.re -
          B.joinPrecision * (A.test i).path.joinCost p z.re) := by
      calc
        _ ≤ Real.exp (D * (A.test i).path.referenceLog p z.re) * K :=
          mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_left (horder hpn) hD.le))
              (mul_nonneg B.constant_positive.le (Real.exp_pos _).le)
        _ = _ := by dsimp only [K]; rw [sub_eq_add_neg, Real.exp_add, neg_mul]; ring
    exact ⟨hlog.trans hmult, (hscale hnl).trans hmult⟩

/-- Half of the original positive join precision controls every later
adjacent logarithm and scale on the entire ready old collar. -/
theorem probe_adjacent_join_rates_exponential (B : UniformPacketBounds A E) :
    ∃ H : RateThreshold m,
      (∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
      ∀ i sign j (hj : j.val + 1 < m) l z,
        j < l → z ∈ ((A.test i).geometry.room sign j).collar →
        H.Ready (A.test i).path z.re →
        ‖((A.test i).geometry.determination sign j).logarithm l z -
          ((A.test i).geometry.determination sign ⟨j.val + 1, hj⟩).logarithm l z‖ ≤
          B.constant * Real.exp (-(B.joinPrecision / 2) * (A.test i).path.joinCost j z.re) ∧
        ‖((A.test i).geometry.determination sign j).scale l z -
          ((A.test i).geometry.determination sign ⟨j.val + 1, hj⟩).scale l z‖ ≤
          B.constant * Real.exp (-(B.joinPrecision / 2) * (A.test i).path.joinCost j z.re) := by
  obtain ⟨D, hD, H₀, hH₀, hestimate⟩ := probe_adjacent_join_rate_estimate B
  obtain ⟨H₁, hH₁, hsmall⟩ := probe_join_weighted_exponential_decay A
    (B.joinPrecision / 2) (half_pos B.joinPrecision_positive) D hD.le 1 zero_le_one 1 zero_lt_one
  let H : RateThreshold m := ⟨H₀.comparisons ++ H₁.comparisons⟩
  refine ⟨H, ?_, ?_⟩
  · intro e he
    exact (List.mem_append.mp he).elim (hH₀ e) (hH₁ e)
  · intro i sign j hj l z hjl hz hr
    obtain ⟨hlog, hscale⟩ := hestimate i sign j hj l z hjl hz
      (fun e he => hr e (List.mem_append_left _ he))
    have h := hsmall i sign j z hz.1 (fun e he => hr e (List.mem_append_right _ he))
    rw [one_mul] at h
    have hlinear := Real.exp_le_one_iff.mp h
    have hexp : B.constant * Real.exp (D * (A.test i).path.referenceLog j z.re -
        B.joinPrecision * (A.test i).path.joinCost j z.re) ≤
        B.constant * Real.exp (-(B.joinPrecision / 2) * (A.test i).path.joinCost j z.re) := by
      apply mul_le_mul_of_nonneg_left _ B.constant_positive.le
      apply Real.exp_le_exp.mpr
      linarith
    exact ⟨hlog.trans hexp, hscale.trans hexp⟩

end Hilbert16.PackageProofs.FirstLeafProbeFamilies
