import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Topology.Order.IntermediateValue
import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.PackageProofs.CoupledGrowth.Top
import Hilbert16.PackageProofs.HolomorphicProxies.Top
import Hilbert16.PackageProofs.SourceEnvelope.Top
import Hilbert16.PackageProofs.SourceRatios.BoundedMechanisms
import Hilbert16.PackageProofs.SourceRatios.CutoffGtEscape
import Hilbert16.PackageProofs.SourceRatios.EscapeExponential
import Hilbert16.PackageProofs.SourceRatios.LargeMechanisms
import Hilbert16.PackageProofs.SourceRatios.TargetComparisons
/-!
# The original band logarithms have the principal angular branch

The good contour fixes the branch. Ordered phase gaps control retained
later phases there, and the original positive scale buffers prevent
crossing either edge on the entire vertical room.
Source: 03-separation.tex:379–433,855–883.
-/

noncomputable section

open Set Hilbert16.Blueprint
open scoped Topology

namespace Hilbert16.PackageProofs.WeightedMaximum

theorem atHeight_re (sign : Bool) (u v : ℝ) : (atHeight sign u v).re = u := by
  simp [atHeight]

theorem atHeight_im (sign : Bool) (u v : ℝ) :
    (atHeight sign u v).im = lateralSign sign * v := by
  simp [atHeight]

theorem signedHeight_atHeight (sign : Bool) (u v : ℝ) :
    signedHeight sign (atHeight sign u v) = v := by
  cases sign <;> simp [signedHeight, atHeight, lateralSign]

theorem atHeight_signedHeight (sign : Bool) (z : ℂ) :
    atHeight sign z.re (signedHeight sign z) = z := by
  cases sign <;> apply Complex.ext <;> simp [signedHeight, atHeight, lateralSign]

/-- A band slice consists of its full named open vertical interval. -/
theorem atHeight_mem_band_iff {sign : Bool} (room : BandRoom sign) (u v : ℝ) :
    atHeight sign u v ∈ room.domain ↔
      room.start < u ∧ room.lower u < v ∧ v < room.upper u := by
  simp only [BandRoom.domain, mem_ofPred_eq, atHeight_re, signedHeight_atHeight]

/-- The selected good contour lies strictly inside the original room. -/
theorem good_height_mem_band {sign : Bool} (room : BandRoom sign) {u : ℝ}
    (hu : room.start < u) : atHeight sign u (room.good u) ∈ room.domain := by
  apply (atHeight_mem_band_iff room _ _).mpr
  have horder := room.ordered u hu
  have hc := room.collar_positive u hu
  have hs := room.side_positive u hu
  exact ⟨hu, by linarith, by linarith⟩

private theorem abs_lt_pi_div_two_of_cos_pos_on_interval
    {f : ℝ → ℝ} {lo hi a b : ℝ} (hf : ContinuousOn f (Ioo lo hi))
    (ha : a ∈ Ioo lo hi) (hb : b ∈ Ioo lo hi)
    (hcos : ∀ t ∈ Ioo lo hi, 0 < Real.cos (f t))
    (hanchor : |f a| < Real.pi / 2) : |f b| < Real.pi / 2 := by
  have hsub : uIcc a b ⊆ Ioo lo hi := ordConnected_Ioo.uIcc_subset ha hb
  have hcont := hf.mono hsub
  obtain ⟨hlo, hhi⟩ := abs_lt.mp hanchor
  apply abs_lt.mpr
  constructor
  · by_contra h
    have hbound : f b ≤ -(Real.pi / 2) := le_of_not_gt h
    obtain ⟨t, ht, heq⟩ := intermediate_value_uIcc hcont
      (show -(Real.pi / 2) ∈ uIcc (f a) (f b) from
        mem_uIcc.mpr (Or.inr ⟨hbound, hlo.le⟩))
    have hpositive := hcos t (hsub ht)
    simpa only [heq, Real.cos_neg, Real.cos_pi_div_two, lt_self_iff_false] using hpositive
  · by_contra h
    have hbound : Real.pi / 2 ≤ f b := le_of_not_gt h
    obtain ⟨t, ht, heq⟩ := intermediate_value_uIcc hcont
      (show Real.pi / 2 ∈ uIcc (f a) (f b) from
        mem_uIcc.mpr (Or.inl ⟨hhi.le, hbound⟩))
    have hpositive := hcos t (hsub ht)
    simpa only [heq, Real.cos_pi_div_two, lt_self_iff_false] using hpositive

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

/-- The phase uses the same signed height coordinate for both determinations. -/
def signedPhase (geometry : AngularGeometry P) (sign : Bool) (j l : Fin m)
    (u v : ℝ) : ℝ :=
  lateralSign sign * ((geometry.determination sign j).logarithm l (atHeight sign u v)).im

/-- Differentiating the actual vertical phase cancels the two lateral signs. -/
theorem hasDerivAt_signedPhase (geometry : AngularGeometry P) {sign : Bool}
    {j l : Fin m} {u v : ℝ} (hv : atHeight sign u v ∈ (geometry.room sign j).domain) :
    HasDerivAt (signedPhase geometry sign j l u)
      (fderiv ℝ (fun w => ((geometry.determination sign j).logarithm l w).im)
        (atHeight sign u v) Complex.I) v := by
  let g : ℂ → ℝ := fun w => ((geometry.determination sign j).logarithm l w).im
  have hlog := ((geometry.determination sign j).logarithm_smooth l).contDiffAt
    ((geometry.determination sign j).domain_open.mem_nhds (geometry.domain_inside sign j hv))
  have hg : DifferentiableAt ℝ g (atHeight sign u v) :=
    Complex.imCLM.differentiableAt.comp _ (hlog.differentiableAt (by simp))
  have hof : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 v := by
    simpa using! (Complex.ofRealCLM.hasDerivAt (x := v))
  have hatt : HasDerivAt (fun t => atHeight sign u t)
      ((lateralSign sign : ℂ) * Complex.I) v := by
    simpa [atHeight, mul_comm, mul_left_comm, mul_assoc] using
      (hof.mul_const ((lateralSign sign : ℂ) * Complex.I)).const_add (u : ℂ)
  have hphase := (hg.hasFDerivAt.comp_hasDerivAt v hatt).const_mul (lateralSign sign)
  change HasDerivAt
    (fun t => lateralSign sign * ((geometry.determination sign j).logarithm l (atHeight sign u t)).im)
    _ v
  cases sign <;> simpa [lateralSign, g, map_neg] using hphase

/-- Positive signed height gives a nonnegative signed phase whenever the
relative imaginary-part error is at most one. -/
theorem signedPhase_nonnegative (geometry : AngularGeometry P) {sign : Bool}
    {j l : Fin m} {u v : ℝ} (hv : atHeight sign u v ∈ (geometry.room sign j).domain)
    (hjl : j ≤ l) (hvpos : 0 ≤ v) (herror : geometry.error.value u ≤ 1) :
    0 ≤ signedPhase geometry sign j l u v := by
  have him := geometry.angular_imaginary sign j l (atHeight sign u v) hjl hv
  have hstart : (geometry.room sign l).start < u := by
    have hu : (geometry.room sign j).start < u := by simpa only [atHeight_re] using hv.1
    rwa [geometry.common_start] at hu ⊢
  have hrate := geometry.rates_positive sign l u hstart
  have hpay := mul_le_mul_of_nonneg_right herror (mul_nonneg hvpos hrate.le)
  rw [atHeight_re, atHeight_im] at him
  cases sign <;>
    simp only [lateralSign, Bool.false_eq_true, ↓reduceIte, one_mul, neg_one_mul,
      abs_neg, abs_of_nonneg hvpos] at him <;>
    simp only [signedPhase, lateralSign, Bool.false_eq_true, ↓reduceIte, one_mul, neg_one_mul] <;>
    have hle := (abs_le.mp him).1 <;> have hge := (abs_le.mp him).2 <;> nlinarith

/-- Every retained later phase is below the owning phase at positive
height, by the actual angular gap and ordered real rates. -/
theorem signedPhase_le_owning (geometry : AngularGeometry P) {sign : Bool}
    {j l : Fin m} {u v : ℝ} (hv : atHeight sign u v ∈ (geometry.room sign j).domain)
    (hjl : j ≤ l) (hvpos : 0 ≤ v) (herror : geometry.error.value u ≤ 1) :
    signedPhase geometry sign j l u v ≤ signedPhase geometry sign j j u v := by
  rcases lt_or_eq_of_le hjl with hjl | rfl
  · have hgap := geometry.angular_gap sign j j l (atHeight sign u v) le_rfl hjl hv
    have hstart : (geometry.room sign j).start < u := by simpa only [atHeight_re] using hv.1
    have hrate := geometry.real_rate_order sign j j l u hstart hjl
    have hpay := mul_le_mul_of_nonneg_right herror
      (mul_nonneg hvpos (sub_nonneg.mpr hrate.le))
    rw [atHeight_re, atHeight_im] at hgap
    cases sign <;>
      simp only [lateralSign, Bool.false_eq_true, ↓reduceIte, Complex.sub_im,
        one_mul, neg_one_mul, abs_neg, abs_of_nonneg hvpos] at hgap <;>
      simp only [signedPhase, lateralSign, Bool.false_eq_true, ↓reduceIte, one_mul, neg_one_mul] <;>
      have hle := (abs_le.mp hgap).1 <;> have hge := (abs_le.mp hgap).2 <;> nlinarith
  · exact le_rfl

/-- Every retained scale has strictly positive real part throughout its
original angular room, by its prescribed positive buffer. -/
theorem scale_re_pos_on_band (geometry : AngularGeometry P) {sign : Bool}
    {j r : Fin m} {z : ℂ} (hjr : j ≤ r) (hz : z ∈ (geometry.room sign j).domain) :
    0 < ((geometry.determination sign j).scale r z).re := by
  have href := geometry.reference_positive sign j r z.re hz.1
  have hpos : 0 < P.scale r z.re / (1 + P.referenceLog r z.re) ^ geometry.bufferPower :=
    div_pos (Real.exp_pos _) (pow_pos (by linarith) _)
  exact hpos.trans_le (geometry.retained_buffer sign j r z hjr hz)

/-- Every retained lifted logarithm stays in the principal angular
strip throughout its entire original band. Positive real buffers
prevent crossing either edge of that strip. -/
theorem abs_logarithm_im_lt_pi_div_two_on_band (geometry : AngularGeometry P)
    {sign : Bool} {j r : Fin m} {z : ℂ} (hjr : j ≤ r)
    (hz : z ∈ (geometry.room sign j).domain) (herror : geometry.error.value z.re ≤ 1) :
    |((geometry.determination sign j).logarithm r z).im| < Real.pi / 2 := by
  let u := z.re
  let room := geometry.room sign j
  let phase := signedPhase geometry sign j r u
  have hgood := good_height_mem_band room hz.1
  have hgoodmem := (atHeight_mem_band_iff room _ _).mp hgood
  have hv : signedHeight sign z ∈ Ioo (room.lower u) (room.upper u) := hz.2
  have hband (t : ℝ) (ht : t ∈ Ioo (room.lower u) (room.upper u)) :
      atHeight sign u t ∈ room.domain := (atHeight_mem_band_iff room _ _).mpr ⟨hz.1, ht⟩
  have hcont : ContinuousOn phase (Ioo (room.lower u) (room.upper u)) :=
    fun t ht => (hasDerivAt_signedPhase geometry (hband t ht)).continuousAt.continuousWithinAt
  have hcos (t : ℝ) (ht : t ∈ Ioo (room.lower u) (room.upper u)) :
      0 < Real.cos (phase t) := by
    have hscale := scale_re_pos_on_band geometry hjr (hband t ht)
    have hraw : 0 < Real.cos
        (((geometry.determination sign j).logarithm r (atHeight sign u t)).im) := by
      simp only [BandDetermination.scale, Complex.exp_re] at hscale
      nlinarith [Real.exp_pos
        (((geometry.determination sign j).logarithm r (atHeight sign u t)).re)]
    cases sign <;> simpa [phase, signedPhase, lateralSign] using hraw
  have hgoodpos := (room.collar_small u hz.1).1
  have hnonnegative := signedPhase_nonnegative geometry hgood hjr hgoodpos.le herror
  have hcompare := signedPhase_le_owning geometry hgood hjr hgoodpos.le herror
  have hown := (geometry.good_phase sign j u hz.1).2
  have hanchor : |phase (room.good u)| < Real.pi / 2 := by
    rw [abs_of_nonneg hnonnegative]
    exact hcompare.trans_lt hown
  have hphase := abs_lt_pi_div_two_of_cos_pos_on_interval hcont hgoodmem.2 hv hcos hanchor
  cases sign <;>
    simpa [phase, signedPhase, lateralSign, u, atHeight_signedHeight] using hphase

end Hilbert16.PackageProofs.WeightedMaximum
