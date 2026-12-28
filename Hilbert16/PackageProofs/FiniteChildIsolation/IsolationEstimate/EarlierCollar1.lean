import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.PackageProofs.FiniteChildIsolation.IsolationEstimate.VerticalPhase
import Hilbert16.PackageProofs.HolomorphicProxies.Top.LaterScaleSpeeds
import Hilbert16.PackageProofs.RetainedContours.Construction.Slice
/-!
# EarlierCollar

Source: 03-separation.tex:1065–1102; 02-flags.tex:581–597,672–690,735–760.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FiniteChildIsolation.IsolationEstimate
open Classical Set Filter Asymptotics Hilbert16.Blueprint
open scoped Topology BigOperators
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}
  {P : FreePath F}

theorem ec_atHeight_re (sign : Bool) (u v : ℝ) : (atHeight sign u v).re = u := by
  simp [atHeight]

theorem ec_atHeight_im (sign : Bool) (u v : ℝ) :
    (atHeight sign u v).im = lateralSign sign * v := by
  simp [atHeight]

theorem ec_signedHeight_atHeight (sign : Bool) (u v : ℝ) :
    signedHeight sign (atHeight sign u v) = v := by
  cases sign <;> simp [signedHeight, atHeight, lateralSign]

theorem ec_atHeight_mem_band_iff {sign : Bool} (room : BandRoom sign) (u v : ℝ) :
    atHeight sign u v ∈ room.domain ↔
      room.start < u ∧ room.lower u < v ∧ v < room.upper u := by
  simp only [BandRoom.domain, mem_ofPred_eq, ec_atHeight_re, ec_signedHeight_atHeight]

theorem ec_good_height_mem_band {sign : Bool} (room : BandRoom sign) {u : ℝ}
    (hu : room.start < u) : atHeight sign u (room.good u) ∈ room.domain := by
  apply (ec_atHeight_mem_band_iff room _ _).mpr
  have horder := room.ordered u hu
  have hc := room.collar_positive u hu
  have hs := room.side_positive u hu
  exact ⟨hu, by linarith, by linarith⟩

theorem ec_side_height_mem_band {sign : Bool} (room : BandRoom sign) {u : ℝ}
    (hu : room.start < u) : atHeight sign u (room.side u) ∈ room.domain := by
  apply (ec_atHeight_mem_band_iff room _ _).mpr
  have horder := room.ordered u hu
  have hc := room.collar_positive u hu
  have hs := room.side_positive u hu
  exact ⟨hu, by linarith, by linarith⟩

def ecPhase (geometry : AngularGeometry P) (sign : Bool) (j l : Fin m)
    (u v : ℝ) : ℝ :=
  lateralSign sign * ((geometry.determination sign j).logarithm l (atHeight sign u v)).im

theorem ec_hasDerivAt_phase (geometry : AngularGeometry P) {sign : Bool}
    {j l : Fin m} {u v : ℝ} (hv : atHeight sign u v ∈ (geometry.room sign j).domain) :
    HasDerivAt (ecPhase geometry sign j l u)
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
    (fun t => lateralSign sign *
      ((geometry.determination sign j).logarithm l (atHeight sign u t)).im) _ v
  cases sign <;> simpa [lateralSign, g, map_neg] using hphase

theorem ec_phase_strictMonoOn (geometry : AngularGeometry P) {sign : Bool}
    {j l : Fin m} {u : ℝ} (hu : (geometry.room sign j).start < u)
    (hjl : j ≤ l) (herror : geometry.error.value u < 1) :
    StrictMonoOn (ecPhase geometry sign j l u)
      (Ioo ((geometry.room sign j).lower u) ((geometry.room sign j).upper u)) := by
  have hderiv (v : ℝ) (hv : v ∈ Ioo ((geometry.room sign j).lower u)
      ((geometry.room sign j).upper u)) :=
    ec_hasDerivAt_phase geometry (l := l) ((ec_atHeight_mem_band_iff _ _ _).mpr ⟨hu, hv⟩)
  apply strictMonoOn_of_deriv_pos (convex_Ioo _ _)
  · intro v hv
    exact (hderiv v hv).continuousAt.continuousWithinAt
  · intro v hv
    have hv' := interior_subset hv
    rw [(hderiv v hv').deriv]
    have hspeed := geometry.angular_speed sign j l (atHeight sign u v) hjl
      ((ec_atHeight_mem_band_iff _ _ _).mpr ⟨hu, hv'⟩)
    rw [ec_atHeight_re] at hspeed
    have hpos := geometry.rates_positive sign l u (by rwa [geometry.common_start] at hu ⊢)
    have hpay := mul_lt_mul_of_pos_right herror hpos
    have hle := (abs_le.mp hspeed).1
    nlinarith

theorem ec_phase_nonneg (geometry : AngularGeometry P) {sign : Bool}
    {j l : Fin m} {u v : ℝ} (hv : atHeight sign u v ∈ (geometry.room sign j).domain)
    (hjl : j ≤ l) (hvpos : 0 ≤ v) (herror : geometry.error.value u ≤ 1) :
    0 ≤ ecPhase geometry sign j l u v := by
  have him := geometry.angular_imaginary sign j l (atHeight sign u v) hjl hv
  have hstart : (geometry.room sign l).start < u := by
    have hu : (geometry.room sign j).start < u := by simpa only [ec_atHeight_re] using hv.1
    rwa [geometry.common_start] at hu ⊢
  have hrate := geometry.rates_positive sign l u hstart
  have hpay := mul_le_mul_of_nonneg_right herror (mul_nonneg hvpos hrate.le)
  rw [ec_atHeight_re, ec_atHeight_im] at him
  cases sign <;>
    simp only [lateralSign, Bool.false_eq_true, ↓reduceIte, one_mul, neg_one_mul,
      abs_neg, abs_of_nonneg hvpos] at him <;>
    simp only [ecPhase, lateralSign, Bool.false_eq_true, ↓reduceIte, one_mul, neg_one_mul] <;>
    have hle := (abs_le.mp him).1 <;> have hge := (abs_le.mp him).2 <;> nlinarith

theorem ec_phase_le_owning (geometry : AngularGeometry P) {sign : Bool}
    {j l : Fin m} {u v : ℝ} (hv : atHeight sign u v ∈ (geometry.room sign j).domain)
    (hjl : j ≤ l) (hvpos : 0 ≤ v) (herror : geometry.error.value u ≤ 1) :
    ecPhase geometry sign j l u v ≤ ecPhase geometry sign j j u v := by
  rcases lt_or_eq_of_le hjl with hjl | rfl
  · have hgap := geometry.angular_gap sign j j l (atHeight sign u v) le_rfl hjl hv
    have hstart : (geometry.room sign j).start < u := by simpa only [ec_atHeight_re] using hv.1
    have hrate := geometry.real_rate_order sign j j l u hstart hjl
    have hpay := mul_le_mul_of_nonneg_right herror
      (mul_nonneg hvpos (sub_nonneg.mpr hrate.le))
    rw [ec_atHeight_re, ec_atHeight_im] at hgap
    cases sign <;>
      simp only [lateralSign, Bool.false_eq_true, ↓reduceIte, Complex.sub_im,
        one_mul, neg_one_mul, abs_neg, abs_of_nonneg hvpos] at hgap <;>
      simp only [ecPhase, lateralSign, Bool.false_eq_true, ↓reduceIte, one_mul, neg_one_mul] <;>
      have hle := (abs_le.mp hgap).1 <;> have hge := (abs_le.mp hgap).2 <;> nlinarith
  · exact le_rfl

theorem ec_cos_phase (geometry : AngularGeometry P) (sign : Bool)
    (j l : Fin m) (u v : ℝ) :
    Real.cos (ecPhase geometry sign j l u v) =
      Real.cos (((geometry.determination sign j).logarithm l (atHeight sign u v)).im) := by
  cases sign <;> simp [ecPhase, lateralSign]

theorem ec_cos_phase_pos (geometry : AngularGeometry P) {sign : Bool}
    {j l : Fin m} {u v : ℝ} (hv : atHeight sign u v ∈ (geometry.room sign j).domain)
    (hjl : j ≤ l) : 0 < Real.cos (ecPhase geometry sign j l u v) := by
  have hbuf := geometry.retained_buffer sign j l (atHeight sign u v) hjl hv
  have hu : (geometry.room sign j).start < u := by simpa [ec_atHeight_re] using hv.1
  have hposlog := geometry.reference_positive sign j l u hu
  have hdiv : 0 < P.scale l u / (1 + P.referenceLog l u) ^ geometry.bufferPower := by
    refine div_pos ?_ (pow_pos (by linarith [hposlog]) _)
    simp only [FreePath.scale]
    exact Real.exp_pos _
  have hre : 0 < ((geometry.determination sign j).scale l (atHeight sign u v)).re := by
    have hbuf' : P.scale l u / (1 + P.referenceLog l u) ^ geometry.bufferPower ≤
        ((geometry.determination sign j).scale l (atHeight sign u v)).re := by
      simpa [ec_atHeight_re] using hbuf
    exact hdiv.trans_le hbuf'
  rw [BandDetermination.scale, Complex.exp_re] at hre
  have hcos : 0 < Real.cos (((geometry.determination sign j).logarithm l
      (atHeight sign u v)).im) :=
    pos_of_mul_pos_right hre (Real.exp_pos _).le
  simpa [ec_cos_phase] using hcos

theorem ec_phase_lt_pi_div_two (geometry : AngularGeometry P) {sign : Bool}
    {j l : Fin m} {u v : ℝ} (hv : atHeight sign u v ∈ (geometry.room sign j).domain)
    (hjl : j ≤ l) (herror : geometry.error.value u < 1) :
    ecPhase geometry sign j l u v < Real.pi / 2 := by
  have hu : (geometry.room sign j).start < u := by simpa only [ec_atHeight_re] using hv.1
  let a := (geometry.room sign j).good u
  let f := ecPhase geometry sign j l u
  have ha : atHeight sign u a ∈ (geometry.room sign j).domain := ec_good_height_mem_band _ hu
  have hapos := ((geometry.room sign j).collar_small u hu).1
  have hfGood : f a < Real.pi / 2 :=
    (ec_phase_le_owning geometry ha hjl hapos.le herror.le).trans_lt
      (geometry.good_phase sign j u hu).2
  by_cases hva : v ≤ a
  · have hmono := (ec_phase_strictMonoOn geometry hu hjl herror).monotoneOn
    exact (hmono ((ec_atHeight_mem_band_iff _ _ _).mp hv).2
      ((ec_atHeight_mem_band_iff _ _ _).mp ha).2 hva).trans_lt hfGood
  · have hav := (lt_of_not_ge hva).le
    by_contra hbad
    have hfV : Real.pi / 2 ≤ f v := le_of_not_gt hbad
    have hmem (t : ℝ) (ht : t ∈ Icc a v) :
        atHeight sign u t ∈ (geometry.room sign j).domain := by
      apply (ec_atHeight_mem_band_iff _ _ _).mpr
      have h₁ := ((ec_atHeight_mem_band_iff _ _ _).mp ha).2.1
      have h₂ := ((ec_atHeight_mem_band_iff _ _ _).mp hv).2.2
      exact ⟨hu, h₁.trans_le ht.1, ht.2.trans_lt h₂⟩
    have hcont : ContinuousOn f (Icc a v) := fun t ht =>
      (ec_hasDerivAt_phase geometry (l := l) (hmem t ht)).continuousAt.continuousWithinAt
    obtain ⟨t, ht, heq⟩ := (intermediate_value_Icc hav hcont) ⟨hfGood.le, hfV⟩
    have hpositive := ec_cos_phase_pos geometry (hmem t ht) hjl
    change 0 < Real.cos (f t) at hpositive
    rw [heq, Real.cos_pi_div_two] at hpositive
    exact lt_irrefl (0 : ℝ) hpositive

theorem ec_good_phase_eq_arccos (geometry : AngularGeometry P) {sign : Bool}
    {j : Fin m} {u : ℝ} (hu : (geometry.room sign j).start < u) :
    ecPhase geometry sign j j u ((geometry.room sign j).good u) =
      Real.arccos (geometry.epsilon j / P.rate j u) := by
  have hphase := geometry.good_phase sign j u hu
  have heq := geometry.good_equation sign j u hu
  have hcos : Real.cos (ecPhase geometry sign j j u ((geometry.room sign j).good u)) =
      geometry.epsilon j / P.rate j u := by
    simpa [ec_cos_phase] using heq
  have h0 : 0 ≤ ecPhase geometry sign j j u ((geometry.room sign j).good u) := by
    simpa [ecPhase] using hphase.1.le
  have hpi : ecPhase geometry sign j j u ((geometry.room sign j).good u) ≤ Real.pi := by
    simpa [ecPhase] using hphase.2.le.trans (by linarith [Real.pi_pos])
  rw [← Real.arccos_cos h0 hpi, hcos]

theorem ec_arccos_sub_ge {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    y - x ≤ Real.arccos x - Real.arccos y := by
  have hy0 : 0 ≤ y := hx.trans hxy
  have hx1 : x ≤ 1 := hxy.trans hy
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · simp
  have hax : Real.arccos y < Real.arccos x := by
    by_contra hle
    have hangle : Real.arccos x ≤ Real.arccos y := le_of_not_gt hle
    have hcosle : Real.cos (Real.arccos y) ≤ Real.cos (Real.arccos x) :=
      Real.cos_le_cos_of_nonneg_of_le_pi (x := Real.arccos x) (y := Real.arccos y)
        (Real.arccos_nonneg x) (Real.arccos_le_pi y) hangle
    rw [Real.cos_arccos (by linarith) hy, Real.cos_arccos (by linarith) hx1] at hcosle
    exact hlt.not_ge hcosle
  have hcont : ContinuousOn Real.cos (Icc (Real.arccos y) (Real.arccos x)) :=
    Real.continuous_cos.continuousOn
  have hdiff : DifferentiableOn ℝ Real.cos (Ioo (Real.arccos y) (Real.arccos x)) :=
    fun t _ => (Real.hasDerivAt_cos t).differentiableAt.differentiableWithinAt
  obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope Real.cos hax hcont hdiff
  have hcosx : Real.cos (Real.arccos x) = x := Real.cos_arccos (by linarith) hx1
  have hcosy : Real.cos (Real.arccos y) = y := Real.cos_arccos (by linarith) hy
  have hderiv : deriv Real.cos c = -Real.sin c := (Real.hasDerivAt_cos c).deriv
  have hdiv : (x - y) / (Real.arccos x - Real.arccos y) = -Real.sin c := by
    calc (x - y) / (Real.arccos x - Real.arccos y)
        = (Real.cos (Real.arccos x) - Real.cos (Real.arccos y)) /
            (Real.arccos x - Real.arccos y) := by rw [hcosx, hcosy]
      _ = deriv Real.cos c := hslope.symm
      _ = -Real.sin c := hderiv
  have hc0 : 0 < c := by
    have := hc.1
    have := Real.arccos_nonneg y
    linarith
  have hcpi : c < Real.pi := by
    have := hc.2
    have := Real.arccos_le_pi x
    linarith
  have hsinpos : 0 < Real.sin c := Real.sin_pos_of_pos_of_lt_pi hc0 hcpi
  have hspan : 0 < Real.arccos x - Real.arccos y := sub_pos.mpr hax
  have hmul : x - y = -Real.sin c * (Real.arccos x - Real.arccos y) := by
    rw [← hdiv, div_mul_cancel₀ _ hspan.ne']
  have hsinle : Real.sin c ≤ 1 := Real.sin_le_one c
  nlinarith

end Hilbert16.PackageProofs.FiniteChildIsolation.IsolationEstimate
