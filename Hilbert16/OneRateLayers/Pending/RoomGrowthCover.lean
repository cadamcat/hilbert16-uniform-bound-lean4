import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.ChartResponse
/-!
# Raw growth on whole bands from growth on a cover of the labels
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}

/-- The real part of an angular scale is nonnegative on the band below its side: the inward
buffer bounds it below by a nonnegative sum of the later scales plus a positive term. -/
private theorem scale_re_nonneg_of_belowSide {P : FreePath F} (G : AngularGeometry P)
    {sign : Bool} {j : Fin m} {z : ℂ} (hz : z ∈ (G.room sign j).belowSide) :
    0 ≤ ((G.determination sign j).scale j z).re := by
  have hdom : z ∈ (G.room sign j).domain := hz.1
  have hbuf := G.inward_buffer sign j z hdom hz.2
  have hsum : 0 ≤ ∑ i ∈ Finset.univ.filter (j < ·), ((G.determination sign j).scale i z).re :=
    Finset.sum_nonneg fun i hi => by
      have hji : j < i := (Finset.mem_filter.mp hi).2
      have href : 1 < P.referenceLog i z.re := G.reference_positive sign j i z.re hdom.1
      have hpos : 0 < P.scale i z.re / (1 + P.referenceLog i z.re) ^ G.bufferPower :=
        div_pos (Real.exp_pos _) (pow_pos (by linarith) _)
      exact (hpos.trans_le (G.retained_buffer sign j i z hji.le hdom)).le
  have hlog : 1 < P.referenceLog j z.re := G.reference_positive sign j j z.re hdom.1
  have hlast : 0 < P.scale j z.re /
      (G.constant * Real.rpow (P.referenceLog j z.re) (G.sidePower + 1)) :=
    div_pos (Real.exp_pos _) (mul_pos G.constant_positive (Real.rpow_pos_of_pos (by linarith) _))
  have hW : 0 ≤ G.sideWeight * ∑ i ∈ Finset.univ.filter (j < ·),
      ((G.determination sign j).scale i z).re :=
    mul_nonneg G.sideWeight_positive.le hsum
  linarith

/-- A threshold whose comparisons all lie in a larger threshold is ready wherever the larger one is. -/
private theorem ready_of_sub {H H' : RateThreshold m} (P : FreePath F) (u : ℝ)
    (hsub : ∀ e ∈ H.comparisons, e ∈ H'.comparisons) (h : H'.Ready P u) : H.Ready P u :=
  fun e he => h e (hsub e he)

/- Proof sketch. Take `K₀ := max K₁ (max K₂ K₃)` and `H₀ := ⟨H₁.comparisons ++ H₂.comparisons ++ H₃.comparisons⟩` (expressions: `List.mem_append`; readiness of the union gives readiness of each part). For a label, `hcover` picks the part. Monotonicity in the constant needs `0 ≤ Re Z_j` on `belowSide`: `T.geometry.inward_buffer sign j z hz.1 hz.2` bounds `Re Z_j` below by `sideWeight * ∑_{l>j} Re Z_l + exp L_j / (constant * rpow …)`; each `Re Z_l` with `l > j` is positive by `retained_buffer sign j l z (le_of_lt _) hz.1` (left side `exp(..)/(1+L)^p > 0` with `reference_positive`), `sideWeight_positive`, and the last term is positive (`constant_positive`, `Real.rpow_pos_of_pos`, `reference_positive`). Then `K_p * Re Z_j ≤ K₀ * Re Z_j` (`mul_le_mul_of_nonneg_right`). -/
/-- Growth on each of three label classes covering all labels gives raw growth on whole bands. -/
theorem rawRoomGrowth_of_cover (T : ControlledPacketTests F b R ι) (E : ∀ i, PacketEvaluation C (T.test i))
    {P Q U : Bool → (j : Fin m) → Space j.val → Prop} (hP : RawRoomGrowthOn T E P)
    (hQ : RawRoomGrowthOn T E Q) (hU : RawRoomGrowthOn T E U)
    (hcover : ∀ sign j α, P sign j α ∨ Q sign j α ∨ U sign j α) : RawRoomGrowth T E := by
  obtain ⟨K₁, H₁, hK₁, hH₁, hb₁⟩ := hP
  obtain ⟨K₂, H₂, hK₂, hH₂, hb₂⟩ := hQ
  obtain ⟨K₃, H₃, hK₃, hH₃, hb₃⟩ := hU
  have sub₁ : ∀ e ∈ H₁.comparisons, e ∈ H₁.comparisons ++ H₂.comparisons ++ H₃.comparisons :=
    fun e he => List.mem_append_left _ (List.mem_append_left _ he)
  have sub₂ : ∀ e ∈ H₂.comparisons, e ∈ H₁.comparisons ++ H₂.comparisons ++ H₃.comparisons :=
    fun e he => List.mem_append_left _ (List.mem_append_right _ he)
  have sub₃ : ∀ e ∈ H₃.comparisons, e ∈ H₁.comparisons ++ H₂.comparisons ++ H₃.comparisons :=
    fun e he => List.mem_append_right _ he
  refine ⟨max K₁ (max K₂ K₃), ⟨H₁.comparisons ++ H₂.comparisons ++ H₃.comparisons⟩,
    le_max_of_le_left hK₁, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with he | he
    · rcases List.mem_append.mp he with he | he
      · exact hH₁ e he
      · exact hH₂ e he
    · exact hH₃ e he
  · intro i sign j α hlab word hw z hz admitted hready
    have hre := scale_re_nonneg_of_belowSide (T.test i).geometry hz
    rcases hcover sign j α with hPa | hQa | hUa
    · exact (hb₁ i sign j α hlab hPa word hw z hz admitted
        (ready_of_sub _ _ sub₁ hready)).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hre)
    · exact (hb₂ i sign j α hlab hQa word hw z hz admitted
        (ready_of_sub _ _ sub₂ hready)).trans
        (mul_le_mul_of_nonneg_right (le_max_of_le_right (le_max_left _ _)) hre)
    · exact (hb₃ i sign j α hlab hUa word hw z hz admitted
        (ready_of_sub _ _ sub₃ hready)).trans
        (mul_le_mul_of_nonneg_right (le_max_of_le_right (le_max_right _ _)) hre)

end Hilbert16.OneRateLayers
