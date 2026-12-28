import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.HolomorphicProxies.Top.LaterScaleSpeeds
import Hilbert16.Separation.CutoffGtCosines
import Hilbert16.Separation.GoodPhase
/-! # A common logarithmic gap floor from the original good collars -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Filter Hilbert16.Blueprint Hilbert16.Separation
open scoped Topology

/-- At the center of a good collar, each later cosine is at least the owning
good cosine. The common later-join cost then forces the real log gaps to
diverge uniformly over the original forward ranges.
Source `02-flags.tex:581–597,636–657` and `04-calculus.tex:46–57`. -/
theorem initialFamily_original_gap_floor {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b R ι) {θ : ℝ}
    (θPositive : 0 < θ) (angles : ∀ i j, θ ≤ (A.test i).geometry.epsilon j) (floor : ℝ) :
    ∃ U : ℝ, ∀ i u, U ≤ u → (A.test i).workingAnchor - R.backstep < u →
      ∀ j l : Fin m, j < l → floor ≤ (A.test i).path.referenceLog j u - (A.test i).path.referenceLog l u := by
  let δ := min 1 (θ * Real.exp (-(floor + 1)))
  have δPositive : 0 < δ := lt_min zero_lt_one (mul_pos θPositive (Real.exp_pos _))
  obtain ⟨U, small⟩ := eventually_atTop.mp
    (A.geometry_error.tends_zero.eventually (gt_mem_nhds δPositive))
  refine ⟨U, ?_⟩
  intro i u late cut j l order
  let T := A.test i
  let G := T.geometry
  let v := (G.room true j).good u
  let z := atHeight true u v
  let e := G.error.value u
  let Λ := T.path.rate j u
  have zRe : z.re = u := atHeight_re _ _ _
  have roomLate : (G.room true j).start < u := by
    change (T.geometry.room true j).start < u
    rwa [T.geometry.common_start true j, T.geometry_backstep]
  have inside : z ∈ (G.room true j).domain := good_height_mem_band _ roomLate
  have collar : z ∈ (G.room true j).collar := by
    refine ⟨inside, ?_⟩
    change |signedHeight true z - (G.room true j).good z.re| < (G.room true j).collarWidth z.re
    rw [zRe, show signedHeight true z = v from signedHeight_atHeight _ _ _, sub_self, abs_zero]
    exact (G.room true j).collar_positive u roomLate
  have height : 0 ≤ signedHeight true z := by
    change 0 ≤ signedHeight true (atHeight true u v)
    rw [signedHeight_atHeight]
    exact ((G.room true j).collar_small u roomLate).1.le
  have eSmall : e < δ := (A.geometry_error_bound i u cut.le).trans_lt (small u late)
  have error : G.error.value z.re < 1 := by
    rw [zRe]
    exact eSmall.trans_le (min_le_left _ _)
  have rate : 0 < Λ := G.rates_positive true j u roomLate
  have cosine := cos_later_ge_cos_earlier G inside le_rfl order.le height error
  change Real.cos (((G.determination true j).logarithm j (atHeight true u v)).im) ≤ _ at cosine
  rw [G.good_equation true j u roomLate] at cosine
  have boundCos := (div_le_div_of_nonneg_right (angles i j) rate.le).trans cosine
  have realPart := (abs_le.mp (G.angular_real true j l z order.le inside)).1
  rw [zRe] at realPart
  have expo : Real.exp (T.path.referenceLog l u - e) ≤
      Real.exp ((G.determination true j).logarithm l z).re := by
    apply Real.exp_le_exp.mpr
    linarith only [realPart]
  have lower : Real.exp (T.path.referenceLog l u - e) * (θ / Λ) ≤
      ((G.determination true j).scale l z).re := by
    rw [BandDetermination.scale, Complex.exp_re]
    exact mul_le_mul expo boundCos (div_nonneg θPositive.le rate.le) (Real.exp_pos _).le
  have upper := G.later_join_cost true j l z order collar
  rw [zRe] at upper
  have weighted := (lower.trans (le_abs_self _)).trans upper
  change Real.exp (T.path.referenceLog l u - e) * (θ / Λ) ≤
    e * (Real.exp (T.path.referenceLog j u) / Λ) at weighted
  rw [← mul_div_assoc, ← mul_div_assoc] at weighted
  have canceled := (div_le_div_iff_of_pos_right rate).mp weighted
  by_contra! less
  have expComparison : Real.exp (-(floor + 1)) * Real.exp (T.path.referenceLog j u) ≤
      Real.exp (T.path.referenceLog l u - e) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith only [less, eSmall.trans_le (min_le_left _ _)])
  have h₁ := mul_le_mul_of_nonneg_right expComparison θPositive.le
  have h₂ := mul_lt_mul_of_pos_right (eSmall.trans_le (min_le_right _ _))
    (Real.exp_pos (T.path.referenceLog j u))
  nlinarith only [canceled, h₁, h₂]

#print axioms initialFamily_original_gap_floor

end Hilbert16.FramePolynomial.ChartRoomAssembly
