import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveBelowVertical
import Hilbert16.PackageProofs.RetainedContours.Construction.Slice
import Hilbert16.Separation.FamilyCoupling
import Hilbert16.Separation.Pending.UniformSideRateCos
import Hilbert16.Separation.UniformFamilies
/-!
# A more vertical collar clears the old collar, uniformly

If the members' band-`p` parameter is at most half of a second family's on the same paths, the
band logarithms differ by `O(Λ |v|³)` with one constant and each good contour lies below the other's
side, then the members' new collar lies above the old collar and below the old side, at every point
ready for one gated threshold.
Source: 03-separation.tex:1080–1092; 02-flags.tex:581–597.
-/

noncomputable section

namespace Hilbert16.Separation

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

private theorem ec_atHeight_re (sign : Bool) (u v : ℝ) : (atHeight sign u v).re = u := by
  simp [atHeight]

private theorem ec_atHeight_im (sign : Bool) (u v : ℝ) :
    (atHeight sign u v).im = lateralSign sign * v := by
  simp [atHeight]

private theorem ec_signedHeight_atHeight (sign : Bool) (u v : ℝ) :
    signedHeight sign (atHeight sign u v) = v := by
  cases sign <;> simp [signedHeight, atHeight, lateralSign]

private theorem ec_atHeight_signedHeight (sign : Bool) (z : ℂ) :
    atHeight sign z.re (signedHeight sign z) = z := by
  cases sign <;> apply Complex.ext <;> simp [signedHeight, atHeight, lateralSign]

private theorem ec_atHeight_mem_band_iff {sign : Bool} (room : BandRoom sign) (u v : ℝ) :
    atHeight sign u v ∈ room.domain ↔
      room.start < u ∧ room.lower u < v ∧ v < room.upper u := by
  simp only [BandRoom.domain, mem_ofPred_eq, ec_atHeight_re, ec_signedHeight_atHeight]

private theorem ec_good_height_mem_band {sign : Bool} (room : BandRoom sign) {u : ℝ}
    (hu : room.start < u) : atHeight sign u (room.good u) ∈ room.domain := by
  apply (ec_atHeight_mem_band_iff room _ _).mpr
  have horder := room.ordered u hu
  have hc := room.collar_positive u hu
  have hs := room.side_positive u hu
  exact ⟨hu, by linarith, by linarith⟩

private theorem ec_side_height_mem_band {sign : Bool} (room : BandRoom sign) {u : ℝ}
    (hu : room.start < u) : atHeight sign u (room.side u) ∈ room.domain := by
  apply (ec_atHeight_mem_band_iff room _ _).mpr
  have horder := room.ordered u hu
  have hc := room.collar_positive u hu
  have hs := room.side_positive u hu
  exact ⟨hu, by linarith, by linarith⟩

variable {P : FreePath F}

/-- Signed imaginary part of one logarithm along a vertical slice. -/
private def ecPhase (geometry : AngularGeometry P) (sign : Bool) (j l : Fin m)
    (u v : ℝ) : ℝ :=
  lateralSign sign * ((geometry.determination sign j).logarithm l (atHeight sign u v)).im

private theorem ec_hasDerivAt_phase (geometry : AngularGeometry P) {sign : Bool}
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

private theorem ec_phase_strictMonoOn (geometry : AngularGeometry P) {sign : Bool}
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

private theorem ec_phase_nonneg (geometry : AngularGeometry P) {sign : Bool}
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

private theorem ec_phase_le_owning (geometry : AngularGeometry P) {sign : Bool}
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

private theorem ec_cos_phase (geometry : AngularGeometry P) (sign : Bool)
    (j l : Fin m) (u v : ℝ) :
    Real.cos (ecPhase geometry sign j l u v) =
      Real.cos (((geometry.determination sign j).logarithm l (atHeight sign u v)).im) := by
  cases sign <;> simp [ecPhase, lateralSign]

private theorem ec_cos_phase_pos (geometry : AngularGeometry P) {sign : Bool}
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

private theorem ec_phase_lt_pi_div_two (geometry : AngularGeometry P) {sign : Bool}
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

private theorem ec_good_phase_eq_arccos (geometry : AngularGeometry P) {sign : Bool}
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

private theorem ec_arccos_sub_ge {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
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

private theorem ec_phase_dist {P1 : FreePath F} (G0 : AngularGeometry P) (G1 : AngularGeometry P1)
    {sign : Bool} {j l : Fin m} {u v : ℝ} :
    |ecPhase G0 sign j l u v - ecPhase G1 sign j l u v| ≤
      ‖(G0.determination sign j).logarithm l (atHeight sign u v) -
        (G1.determination sign j).logarithm l (atHeight sign u v)‖ := by
  set z0 := (G0.determination sign j).logarithm l (atHeight sign u v)
  set z1 := (G1.determination sign j).logarithm l (atHeight sign u v)
  have him := Complex.abs_im_le_norm (z0 - z1)
  rw [Complex.sub_im] at him
  have hs : |lateralSign sign| = 1 := by cases sign <;> simp [lateralSign]
  calc |ecPhase G0 sign j l u v - ecPhase G1 sign j l u v|
      = |lateralSign sign * z0.im - lateralSign sign * z1.im| := by
        simp [ecPhase, z0, z1]
    _ = |lateralSign sign * (z0.im - z1.im)| := by ring_nf
    _ = |lateralSign sign| * |z0.im - z1.im| := by
        rw [abs_mul]
    _ = |z0.im - z1.im| := by rw [hs, one_mul]
    _ ≤ ‖z0 - z1‖ := him

private theorem ec_phase_deriv_le (geometry : AngularGeometry P) {sign : Bool}
    {j l : Fin m} {u v : ℝ} (hv : atHeight sign u v ∈ (geometry.room sign j).domain)
    (hjl : j ≤ l) :
    deriv (ecPhase geometry sign j l u) v ≤
      (1 + geometry.error.value u) * P.rate l u := by
  rw [(ec_hasDerivAt_phase geometry (l := l) hv).deriv]
  have hspeed := geometry.angular_speed sign j l (atHeight sign u v) hjl hv
  rw [ec_atHeight_re] at hspeed
  have hstart : (geometry.room sign l).start < u := by
    have hu : (geometry.room sign j).start < u := by simpa [ec_atHeight_re] using hv.1
    rwa [geometry.common_start] at hu ⊢
  have hpos := (geometry.rates_positive sign l u hstart).le
  have herr := geometry.error.nonnegative u
  have := (abs_le.mp hspeed).2
  nlinarith

private theorem ec_height_of_phase (geometry : AngularGeometry P) {sign : Bool}
    {j : Fin m} {u a b : ℝ} (hu : (geometry.room sign j).start < u)
    (ha : (geometry.room sign j).lower u < a) (hb : b < (geometry.room sign j).upper u)
    (hab : a ≤ b) :
    ecPhase geometry sign j j u b - ecPhase geometry sign j j u a ≤
      (1 + geometry.error.value u) * P.rate j u * (b - a) := by
  set f := ecPhase geometry sign j j u
  have hroom : ∀ t ∈ Icc a b, atHeight sign u t ∈ (geometry.room sign j).domain := by
    intro t ht
    exact (ec_atHeight_mem_band_iff _ _ _).mpr ⟨hu, ha.trans_le ht.1, ht.2.trans_lt hb⟩
  have hcont : ContinuousOn f (Icc a b) := fun t ht =>
    (ec_hasDerivAt_phase geometry (l := j) (hroom t ht)).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ f (interior (Icc a b)) := fun t ht =>
    (ec_hasDerivAt_phase geometry (l := j)
      (hroom t (interior_subset ht))).differentiableAt.differentiableWithinAt
  have hderiv : ∀ t ∈ interior (Icc a b), deriv f t ≤
      (1 + geometry.error.value u) * P.rate j u := fun t ht =>
    ec_phase_deriv_le geometry (hroom t (interior_subset ht)) le_rfl
  simpa [f, mul_assoc] using
    (convex_Icc a b).image_sub_le_mul_sub_of_deriv_le hcont hdiff hderiv a
      (left_mem_Icc.mpr hab) b (right_mem_Icc.mpr hab) hab

private theorem ucc_readyFilter_of_atTop {R : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b R ι) {Q : ℝ → Prop} (hQ : ∀ᶠ u in atTop, Q u) :
    ∀ᶠ x in readyFilter A, (A.test x.1).path.start < x.2 → Q x.2 := by
  by_cases hι : Nonempty ι
  · obtain ⟨i₀⟩ := hι
    have hm : 0 < m := by
      have h := (A.test i₀).path.smallest_last
      omega
    let last : Fin m := ⟨m - 1, by omega⟩
    have hlast : ∀ QP : FreePath F, QP.smallestNode = last := by
      intro QP
      apply Fin.ext
      show QP.smallestNode.val = m - 1
      have h := QP.smallest_last
      omega
    obtain ⟨e, he_mem, he_eq⟩ := A.logarithm_comparisons last
    obtain ⟨T, hT⟩ := eventually_atTop.1 hQ
    have hgate : familyGate A (⟨[(.logarithm last, Real.exp T)]⟩ : RateThreshold m) := by
      intro e' he'
      rw [List.mem_singleton] at he'
      exact ⟨e, he_mem, by rw [he', he_eq]⟩
    refine readyFilter_mem_of _ (⟨[(.logarithm last, Real.exp T)]⟩ : RateThreshold m) hgate (clockFree_singleton trivial) ?_
    intro i u _ _ hx
    simp only [Set.mem_setOf_eq]
    intro hstart
    simp only [RateThreshold.Ready, List.mem_singleton, forall_eq] at hx
    have hc : Real.exp T ≤ (A.test i).path.referenceLog last u := hx
    have hlog : (A.test i).path.referenceLog last u = Real.exp u := by
      rw [← hlast (A.test i).path]
      exact (A.test i).path.smallest_log u hstart
    rw [hlog] at hc
    exact hT u (Real.exp_le_exp.mp hc)
  · refine Eventually.of_forall (fun x => ?_)
    exact absurd ⟨x.1⟩ hι

private theorem ucc_readyFilter_speed_ge {R : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b R ι) (i : Fin m) (t : ℝ) :
    ∀ᶠ x in readyFilter A, t ≤ (A.test x.1).path.rate i x.2 := by
  obtain ⟨expr, hexpr, hexpr_eq⟩ := A.speed_comparisons i
  have hgate : familyGate A (⟨[(expr.1, t)]⟩ : RateThreshold m) := by
    intro e' he'
    rw [List.mem_singleton] at he'
    subst he'
    exact ⟨expr, hexpr, rfl⟩
  refine readyFilter_mem_of _ (⟨[(expr.1, t)]⟩ : RateThreshold m) hgate (clockFree_singleton (by rw [hexpr_eq]; trivial)) ?_
  intro q u _ _ hx
  simp only [RateThreshold.Ready, List.mem_singleton, forall_eq] at hx
  simpa [hexpr_eq, RateExpression.eval] using hx

private theorem ec_rate_eq_of_log {P1 : FreePath F} (h : P.referenceLog = P1.referenceLog)
    (i : Fin m) (u : ℝ) : P.rate i u = P1.rate i u := by
  simp [FreePath.rate, h]

set_option maxHeartbeats 1000000 in
/-- The interval around the new good contour with the quarter-width
bound clears the old collar and stays below the old side along `readyFilter`.
Source: 03-separation.tex:1080–1092; 02-flags.tex:581–597. -/
theorem uniform_quarter_collar_clears {R : PacketRequest m n k b} (A : ControlledPacketTests F b R ℕ)
    {lf : Filter (ℕ × ℝ)} (hl : lf ≤ readyFilter A)
    {P1 : ℕ → FreePath F} (G1 : ∀ q, AngularGeometry (P1 q))
    (hlog : ∀ q, (P1 q).referenceLog = (A.test q).path.referenceLog) (p : Fin m)
    {K W εlow : ℝ} {N : ℕ} (e : VanishingModulus) (hK : ∀ q, (G1 q).constant ≤ K)
    (hW : ∀ q, (G1 q).sideWeight ≤ W) (hWA : ∀ q, (A.test q).geometry.sideWeight ≤ W)
    (hN : ∀ q, (G1 q).polylogPower ≤ N) (he : ∀ q u, (G1 q).commonStart < u → (G1 q).error.value u ≤ e.value u)
    (hεlow : 0 < εlow) (hεG : ∀ q, εlow ≤ (G1 q).epsilon p)
    (heps : ∀ q, 2 * (A.test q).geometry.epsilon p ≤ (G1 q).epsilon p)
    (hstart : ∀ᶠ x in lf, ∀ sign,
      ((A.test x.1).geometry.room sign p).start < x.2 ∧ ((G1 x.1).room sign p).start < x.2)
    {Csens : ℝ} (hC : 0 ≤ Csens)
    (hsens : ∀ᶠ x in lf, ∀ sign (j' l : Fin m) z, j' ≤ l →
      z ∈ ((A.test x.1).geometry.room sign j').domain → z ∈ ((G1 x.1).room sign j').domain →
      |z.im| ≤ 1 → z.re = x.2 →
      ‖((G1 x.1).determination sign j').logarithm l z -
          ((A.test x.1).geometry.determination sign j').logarithm l z‖ ≤
        Csens * (A.test x.1).path.rate l x.2 * |z.im| ^ 3)
    (hunder : ∀ᶠ x in lf, ∀ sign (i : Fin m), i ≤ p →
      ((A.test x.1).geometry.room sign i).good x.2 < ((G1 x.1).room sign i).side x.2 ∧
        ((G1 x.1).room sign i).good x.2 < ((A.test x.1).geometry.room sign i).side x.2)
    (hεA : ∀ q, εlow ≤ (A.test q).geometry.epsilon p) :
    ∀ᶠ x in lf, ∀ sign,
      ((G1 x.1).room sign p).good x.2 + ((G1 x.1).room sign p).collarWidth x.2 ≤
          ((A.test x.1).geometry.room sign p).good x.2 -
            ((A.test x.1).geometry.epsilon p / (4 * (A.test x.1).path.rate p x.2 ^ 2)) ∧
        ((A.test x.1).geometry.room sign p).good x.2 +
            ((A.test x.1).geometry.epsilon p / (4 * (A.test x.1).path.rate p x.2 ^ 2)) <
          ((G1 x.1).room sign p).side x.2 := by
  classical
  let K0 := max A.commonBound K
  have hK0pos : 0 < K0 := lt_of_lt_of_le A.commonBound_positive (le_max_left _ _)
  let E := Csens * K0 ^ 3
  have hEnonneg : 0 ≤ E := mul_nonneg hC (pow_nonneg hK0pos.le 3)
  let T := max (max K0 (1 : ℝ))
    (max (4 * E / εlow) (104 * E / (11 * εlow)))
  have hrateLarge : ∀ᶠ x in lf, T ≤ (A.test x.1).path.rate p x.2 :=
    (ucc_readyFilter_speed_ge A p T).filter_mono hl
  have herr : ∀ᶠ x in lf,
      (A.test x.1).geometry.error.value x.2 < 1 / 25 ∧
        (G1 x.1).error.value x.2 < 1 / 25 := by
    have hA := ucc_readyFilter_of_atTop A
      (A.geometry_error.tends_zero.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 25)))
    have hG := ucc_readyFilter_of_atTop A
      (e.tends_zero.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 25)))
    filter_upwards [hA.filter_mono hl, hG.filter_mono hl, hstart] with x hA hG hst
    have hpath : (A.test x.1).path.start < x.2 := by
      refine lt_of_le_of_lt (A.test x.1).geometry.path_start ?_
      rw [← (A.test x.1).geometry.common_start true p]
      exact (hst true).1
    exact ⟨lt_of_le_of_lt (A.geometry_error_bound x.1 x.2 ((A.test x.1).cut_lt_of_commonStart_lt
      (by rw [← (A.test x.1).geometry.common_start true p]; exact (hst true).1)).le) (hA hpath),
      lt_of_le_of_lt (he x.1 x.2
        (by rw [← (G1 x.1).common_start true p]; exact (hst true).2)) (hG hpath)⟩
  have hη := uniform_side_rate_cos A G1 hlog e hK hW hN he
    (δ := εlow / 4) (by positivity)
  have hηevent : ∀ᶠ x in lf, ∀ sign (j : Fin m),
      ((G1 x.1).room sign j).start < x.2 →
        (P1 x.1).rate j x.2 * Real.cos (ecPhase (G1 x.1) sign j j x.2
          (((G1 x.1).room sign j).side x.2)) ≤ εlow / 4 := by
    filter_upwards [hη.filter_mono hl] with x hηx sign j hj
    simpa [ecPhase] using hηx sign j hj
  filter_upwards [hunder, herr, hrateLarge, hηevent, hstart, hsens]
    with x hcross herru hΛp hηu hst hsensx
  rcases x with ⟨q, u⟩
  let P : FreePath F := (A.test q).path
  let Gnew : AngularGeometry P := (A.test q).geometry
  let Gold : AngularGeometry (P1 q) := G1 q
  have hrate : ∀ i v, P.rate i v = (P1 q).rate i v := by
    intro i v
    exact ec_rate_eq_of_log (P := P) (P1 := P1 q) (h := (hlog q).symm) i v
  have hKnew : Gnew.constant ≤ K0 := (A.geometry_bound q).trans (le_max_left _ _)
  have hKold : Gold.constant ≤ K0 := (hK q).trans (le_max_right _ _)
  have hεNlow : εlow ≤ Gnew.epsilon p := hεA q
  have hεOlow : εlow ≤ Gold.epsilon p := hεG q
  have hepsq : 2 * Gnew.epsilon p ≤ Gold.epsilon p := heps q
  have hclose : ∀ (sign : Bool) (j : Fin m) (v : ℝ),
      atHeight sign u v ∈ (Gnew.room sign j).domain →
      atHeight sign u v ∈ (Gold.room sign j).domain → |v| ≤ 1 →
      |ecPhase Gnew sign j j u v - ecPhase Gold sign j j u v| ≤
        Csens * P.rate j u * |v| ^ 3 := by
    intro sign j v hmN hmO hvabs
    let z := atHeight sign u v
    have hzabs : |z.im| = |v| := by
      rw [show z.im = lateralSign sign * v by simp [z, ec_atHeight_im], abs_mul]
      have hs : |lateralSign sign| = 1 := by cases sign <;> simp [lateralSign]
      rw [hs, one_mul]
    have hzre : z.re = u := by simp [z, ec_atHeight_re]
    have hlogs := hsensx sign j j z le_rfl hmN hmO (by rw [hzabs]; exact hvabs) hzre
    rw [norm_sub_rev] at hlogs
    rw [hzabs] at hlogs
    calc |ecPhase Gnew sign j j u v - ecPhase Gold sign j j u v|
        ≤ ‖(Gnew.determination sign j).logarithm j z -
            (Gold.determination sign j).logarithm j z‖ := ec_phase_dist Gnew Gold
      _ ≤ Csens * P.rate j u * |v| ^ 3 := by
        simpa [P, z] using hlogs
  intro sign
  have hstartN : (Gnew.room sign p).start < u := (hst sign).1
  have hstartO : (Gold.room sign p).start < u := (hst sign).2
  have herrN : Gnew.error.value u < 1 := lt_trans herru.1 (by norm_num)
  have herrO : Gold.error.value u < 1 := lt_trans herru.2 (by norm_num)
  have herrOle : Gold.error.value u ≤ 1 / 25 := herru.2.le
  have hcommonN : Gnew.commonStart < u := by
    rw [← Gnew.common_start sign p]
    exact hstartN
  have hcommonO : Gold.commonStart < u := by
    rw [← Gold.common_start sign p]
    exact hstartO
  set Λ := P.rate p u
  set εN := Gnew.epsilon p
  set εO := Gold.epsilon p
  set gN := (Gnew.room sign p).good u
  set gO := (Gold.room sign p).good u
  set sideO := (Gold.room sign p).side u
  have hΛ : 0 < Λ := Gnew.rates_positive sign p u hstartN
  have hεN : 0 < εN := Gnew.epsilon_positive p
  have hεO : 0 < εO := Gold.epsilon_positive p
  have hεle : εN ≤ εO / 2 := by linarith [hepsq]
  have hKΛ : K0 ≤ Λ := le_trans (le_max_left K0 (1 : ℝ))
    (le_trans (le_max_left _ _) hΛp)
  have h4low : 4 * E / εlow ≤ Λ :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hΛp)
  have h104low : 104 * E / (11 * εlow) ≤ Λ :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hΛp)
  have h4 : 4 * E / εN ≤ Λ := by
    have hden : 0 < εlow := hεlow
    have hnum : 0 ≤ 4 * E := by positivity
    exact (div_le_div_of_nonneg_left hnum hden hεNlow).trans h4low
  have h104 : 104 * E / (11 * εO) ≤ Λ := by
    have hnum : 0 ≤ 104 * E := by positivity
    have hden : 0 < 11 * εlow := by positivity
    have hden_le : 11 * εlow ≤ 11 * εO :=
      mul_le_mul_of_nonneg_left hεOlow (by norm_num)
    exact (div_le_div_of_nonneg_left hnum hden hden_le).trans h104low
  have hEΛ : E / Λ ≤ (11 / 104) * εO := by
    have hmul : 104 * E ≤ Λ * (11 * εO) :=
      (div_le_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 11) hεO)).mp h104
    rw [div_le_iff₀ hΛ]
    linarith
  have hcrossN : gN < sideO := (hcross sign p le_rfl).1
  have hlower : (Gold.room sign p).lower u < gN := by
    by_cases hp0 : p.val = 0
    · have hray := Gold.root_ray p hp0 sign u hstartO
      have hmem0 : atHeight sign u 0 ∈ (Gold.room sign p).domain := by simpa [atHeight] using hray
      have hlow : (Gold.room sign p).lower u < 0 :=
        ((ec_atHeight_mem_band_iff _ u 0).1 hmem0).2.1
      linarith [((Gnew.room sign p).collar_small u hstartN).1]
    · have hppos : 0 < p.val := by omega
      let i : Fin m := ⟨p.val - 1, by omega⟩
      have hloweq := Gold.entering_boundary sign p hppos u hcommonO
      have hi_eq : (⟨p.val - 1, by omega⟩ : Fin m) = i := Fin.ext (by simp [i])
      simp only [hi_eq] at hloweq
      have hip : i ≤ p := by
        rw [Fin.le_iff_val_le_val]
        dsimp [i]
        omega
      have hgood : (Gold.room sign i).good u < (Gnew.room sign i).side u :=
        (hcross sign i hip).2
      have hlt : i.val + 1 < m := by
        have : i.val + 1 = p.val := by simp [i]; omega
        omega
      have hcon := Gnew.contours_nested sign i hlt u hcommonN
      have hidx : (⟨i.val + 1, hlt⟩ : Fin m) = p := Fin.ext (by simp [i]; omega)
      simp only [hidx] at hcon
      have hstarti := by
        have : (Gnew.room sign i).start < u := by rw [Gnew.common_start]; exact hcommonN
        exact this
      have hsw := (Gnew.room sign i).side_positive u hstarti
      have hcon' : (Gnew.room sign i).side u + (Gnew.room sign i).sideWidth u <
          (Gnew.room sign p).good u - (Gnew.room sign p).collarWidth u := by
        simpa [hidx] using hcon
      have hside_lt : (Gnew.room sign i).side u < (Gnew.room sign p).good u := by
        have hcwpos : 0 ≤ (Gnew.room sign p).collarWidth u :=
          ((Gnew.room sign p).collar_positive u hstartN).le
        have hlt1 : (Gnew.room sign i).side u <
            (Gnew.room sign i).side u + (Gnew.room sign i).sideWidth u := by
          linarith [hsw]
        have hlt2 : (Gnew.room sign i).side u + (Gnew.room sign i).sideWidth u <
            (Gnew.room sign p).good u := by
          linarith [hcon', hcwpos]
        exact hlt1.trans hlt2
      have hcw : 0 ≤ (Gold.room sign i).collarWidth u :=
        ((Gold.room sign i).collar_positive u (by rw [Gold.common_start]; exact hcommonO)).le
      rw [hloweq]
      exact (sub_le_self _ hcw).trans_lt (hgood.trans hside_lt)
  have hmemN : atHeight sign u gN ∈ (Gnew.room sign p).domain :=
    ec_good_height_mem_band _ hstartN
  have hmemO : atHeight sign u gN ∈ (Gold.room sign p).domain := by
    refine (ec_atHeight_mem_band_iff _ _ _).2 ⟨hstartO, hlower, ?_⟩
    rcases (Gold.room sign p).ordered u hstartO with ⟨_, _, hup⟩
    linarith [hup, (Gold.room sign p).side_positive u hstartO, hcrossN]
  have hgpos : 0 < gN := ((Gnew.room sign p).collar_small u hstartN).1
  have hgK : gN ≤ K0 / Λ := by
    have him : |(atHeight sign u gN).im| = gN := by
      rw [ec_atHeight_im, abs_mul]
      have hs : |lateralSign sign| = 1 := by cases sign <;> simp [lateralSign]
      rw [hs, one_mul, abs_of_pos hgpos]
    have hw := Gnew.angular_width sign p _ hmemN
    have h1 : gN ≤ Gnew.constant / Λ := by simpa only [him, ec_atHeight_re, Λ] using hw
    exact h1.trans (div_le_div_of_nonneg_right hKnew hΛ.le)
  have hg1 : |gN| ≤ 1 := by rw [abs_of_pos hgpos]; exact hgK.trans ((div_le_one hΛ).mpr hKΛ)
  have hΔ : |ecPhase Gnew sign p p u gN - ecPhase Gold sign p p u gN| ≤ E / Λ ^ 2 := by
    have hraw := hclose sign p gN hmemN hmemO hg1
    rw [abs_of_pos hgpos] at hraw
    have hv3 : gN ^ 3 ≤ (K0 / Λ) ^ 3 := pow_le_pow_left₀ hgpos.le hgK 3
    have hmul : Csens * Λ * gN ^ 3 ≤ Csens * Λ * (K0 / Λ) ^ 3 :=
      mul_le_mul_of_nonneg_left hv3 (mul_nonneg hC hΛ.le)
    have hpow : Csens * Λ * (K0 / Λ) ^ 3 = Csens * K0 ^ 3 / Λ ^ 2 := by field_simp [hΛ.ne']
    have hraw' : |ecPhase Gnew sign p p u gN - ecPhase Gold sign p p u gN| ≤ Csens * Λ * gN ^ 3 := by
      simpa [Λ] using hraw
    simpa [E] using hraw'.trans (hmul.trans_eq hpow)
  have hφN : ecPhase Gnew sign p p u gN = Real.arccos (εN / Λ) :=
    ec_good_phase_eq_arccos Gnew hstartN
  have hφO : ecPhase Gold sign p p u gO = Real.arccos (εO / Λ) := by
    simpa [Λ, hrate p u] using ec_good_phase_eq_arccos Gold hstartO
  have hεNΛ : εN / Λ ≤ 1 := by
    rw [← Gnew.good_equation sign p u hstartN]
    exact Real.cos_le_one _
  have hεOΛ : εO / Λ ≤ 1 := by
    have hcos := Gold.good_equation sign p u hstartO
    rw [← hrate p u] at hcos
    dsimp only [εO, Λ]
    rw [← hcos]
    exact Real.cos_le_one _
  have hxy : εN / Λ ≤ εO / Λ := div_le_div_of_nonneg_right (by linarith [hepsq] : εN ≤ εO) hΛ.le
  have harc : εO / Λ - εN / Λ ≤ Real.arccos (εN / Λ) - Real.arccos (εO / Λ) :=
    ec_arccos_sub_ge (div_nonneg hεN.le hΛ.le) hxy hεOΛ
  have hhalf : εO / (2 * Λ) ≤ εO / Λ - εN / Λ := by
    have hN : εN / Λ ≤ εO / (2 * Λ) := by
      have hnum : εN * (2 * Λ) ≤ (εO / 2) * (2 * Λ) := by nlinarith [hεle, hΛ.le]
      have hden : 0 < Λ * (2 * Λ) := by positivity
      -- εN / Λ ≤ (εO / 2) / Λ = εO / (2 * Λ)
      have : εN / Λ ≤ (εO / 2) / Λ :=
        div_le_div_of_nonneg_right hεle hΛ.le
      have hsplit : (εO / 2) / Λ = εO / (2 * Λ) := by ring
      linarith
    have hdiff : εO / Λ - εO / (2 * Λ) = εO / (2 * Λ) := by ring
    linarith [hN, hdiff]
  have hφlow : εO / (2 * Λ) - E / Λ ^ 2 ≤
      ecPhase Gold sign p p u gN - ecPhase Gold sign p p u gO := by
    have hge : ecPhase Gnew sign p p u gN - E / Λ ^ 2 ≤ ecPhase Gold sign p p u gN := by
      linarith [(abs_le.mp hΔ).2]
    rw [hφN] at hge
    rw [hφO]
    linarith [hge, harc, hhalf]
  have hgOmem := ec_good_height_mem_band (Gold.room sign p) hstartO
  have horder : gO < gN := by
    have hpos : 0 < ecPhase Gold sign p p u gN - ecPhase Gold sign p p u gO := by
      have hfloor : (41 / 104) * (εO / Λ) ≤ εO / (2 * Λ) - E / Λ ^ 2 := by
        have hcoeff : (41 / 104 : ℝ) ≤ 1 / 2 - 11 / 104 := by norm_num
        have hsub : E / Λ ^ 2 ≤ (11 / 104) * (εO / Λ) := by
          have := hEΛ
          calc E / Λ ^ 2 = (E / Λ) / Λ := by field_simp [hΛ.ne']
            _ ≤ ((11 / 104) * εO) / Λ := div_le_div_of_nonneg_right hEΛ hΛ.le
            _ = (11 / 104) * (εO / Λ) := by ring
        have h2 : εO / (2 * Λ) = (1 / 2) * (εO / Λ) := by ring
        linarith [hcoeff, hsub, h2]
      have hposfloor : 0 < (41 / 104) * (εO / Λ) := by positivity
      linarith [hφlow, hfloor, hposfloor]
    by_contra hle
    have hle' : gN ≤ gO := not_lt.mp hle
    have hgI : gO ∈ Ioo ((Gold.room sign p).lower u) ((Gold.room sign p).upper u) :=
      ((ec_atHeight_mem_band_iff _ _ _).1 hgOmem).2
    have hnI : gN ∈ Ioo ((Gold.room sign p).lower u) ((Gold.room sign p).upper u) :=
      ((ec_atHeight_mem_band_iff _ _ _).1 hmemO).2
    rcases eq_or_lt_of_le hle' with heq | hlt
    · simp [heq] at hpos
    · have hmono := (ec_phase_strictMonoOn Gold hstartO le_rfl herrO) hnI hgI hlt
      exact not_lt_of_gt hpos (sub_lt_zero.mpr hmono)
  have hheight : ecPhase Gold sign p p u gN - ecPhase Gold sign p p u gO ≤
      (1 + Gold.error.value u) * Λ * (gN - gO) := by
    have hlowO : (Gold.room sign p).lower u < gO :=
      ((ec_atHeight_mem_band_iff _ _ _).1 hgOmem).2.1
    have hupN : gN < (Gold.room sign p).upper u :=
      ((ec_atHeight_mem_band_iff _ _ _).1 hmemO).2.2
    simpa [Λ, hrate p u] using
      ec_height_of_phase Gold hstartO hlowO hupN horder.le
  have hgap : (3 / 8) * εO / Λ ^ 2 ≤ gN - gO := by
    have herr25 : 1 + Gold.error.value u ≤ (26 : ℝ) / 25 := by linarith [herrOle]
    have hkey : (3 / 8) * εO * (1 + Gold.error.value u) ≤ εO / 2 - E / Λ := by
      have hle : 1 + Gold.error.value u ≤ (26 : ℝ) / 25 := by linarith [herrOle]
      have hleft := mul_le_mul_of_nonneg_left hle
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 8) hεO.le)
      have hrational : (3 / 8 : ℝ) * (26 / 25) ≤ 1 / 2 - 11 / 104 := by norm_num
      have hmid := mul_le_mul_of_nonneg_right hrational hεO.le
      have hsub : E / Λ ≤ (11 / 104) * εO := hEΛ
      have hhalf : εO / 2 - (11 / 104) * εO = (1 / 2 - 11 / 104) * εO := by ring
      linarith [hleft, hmid, hsub, hhalf]
    have hquot : (εO / (2 * Λ) - E / Λ ^ 2) / ((1 + Gold.error.value u) * Λ) ≤ gN - gO := by
      have herrnn := Gold.error.nonnegative u
      have hden : 0 < (1 + Gold.error.value u) * Λ := mul_pos (by linarith [herrnn]) hΛ
      rw [div_le_iff₀ hden]
      linarith [hheight, hφlow]
    have heq : (εO / 2 - E / Λ) / ((1 + Gold.error.value u) * Λ ^ 2) =
        (εO / (2 * Λ) - E / Λ ^ 2) / ((1 + Gold.error.value u) * Λ) := by
      have herrnn := Gold.error.nonnegative u
      have ha : 0 < 1 + Gold.error.value u := by linarith
      have hdenL : (1 + Gold.error.value u) * Λ ^ 2 ≠ 0 :=
        (mul_pos ha (pow_pos hΛ 2)).ne'
      have hdenR : (1 + Gold.error.value u) * Λ ≠ 0 := (mul_pos ha hΛ).ne'
      rw [div_eq_div_iff hdenL hdenR]
      have hL : (εO / 2 - E / Λ) * Λ = εO / 2 * Λ - E := by
        rw [sub_mul, div_mul_cancel₀ _ hΛ.ne']
      have hR : (εO / (2 * Λ) - E / Λ ^ 2) * Λ ^ 2 = εO / 2 * Λ - E := by
        rw [sub_mul, pow_two]
        have hA : (εO / (2 * Λ)) * (Λ * Λ) = εO / 2 * Λ := by field_simp [hΛ.ne']
        have hB : E / (Λ * Λ) * (Λ * Λ) = E :=
          div_mul_cancel₀ _ (mul_ne_zero hΛ.ne' hΛ.ne')
        rw [hA, hB]
      calc (εO / 2 - E / Λ) * ((1 + Gold.error.value u) * Λ)
          = (1 + Gold.error.value u) * ((εO / 2 - E / Λ) * Λ) := by rw [mul_left_comm]
        _ = (1 + Gold.error.value u) * (εO / 2 * Λ - E) := by rw [hL]
        _ = (1 + Gold.error.value u) *
            ((εO / (2 * Λ) - E / Λ ^ 2) * Λ ^ 2) := by rw [← hR]
        _ = (εO / (2 * Λ) - E / Λ ^ 2) *
            ((1 + Gold.error.value u) * Λ ^ 2) := by rw [mul_left_comm]
    have hden2 : 0 < (1 + Gold.error.value u) * Λ ^ 2 := by
      have herrnn := Gold.error.nonnegative u
      exact mul_pos (by linarith [herrnn]) (pow_pos hΛ 2)
    have hstep : (3 / 8) * εO / Λ ^ 2 ≤
        (εO / 2 - E / Λ) / ((1 + Gold.error.value u) * Λ ^ 2) := by
      rw [div_le_div_iff₀ (pow_pos hΛ 2) hden2]
      have hmul := mul_le_mul_of_nonneg_right hkey (sq_nonneg Λ)
      convert hmul using 1 <;> ring
    calc (3 / 8) * εO / Λ ^ 2
        ≤ (εO / 2 - E / Λ) / ((1 + Gold.error.value u) * Λ ^ 2) := hstep
      _ = (εO / (2 * Λ) - E / Λ ^ 2) / ((1 + Gold.error.value u) * Λ) := heq
      _ ≤ gN - gO := hquot
  have hcwO : (Gold.room sign p).collarWidth u ≤ εO / (4 * Λ ^ 2) := by
    simpa [Λ, hrate p u] using Gold.collar_width_quarter sign p u hstartO
  have hsumcw : (Gold.room sign p).collarWidth u + (εN / (4 * Λ ^ 2)) ≤
      (3 / 8) * εO / Λ ^ 2 := by
    have hN : (εN / (4 * Λ ^ 2)) ≤ (εO / 2) / (4 * Λ ^ 2) :=
      div_le_div_of_nonneg_right hεle (by positivity)
    have hnum : (εO / 2) / (4 * Λ ^ 2) + εO / (4 * Λ ^ 2) = (3 / 8) * εO / Λ ^ 2 := by ring
    linarith [hcwO]
  have hsep : gO + (Gold.room sign p).collarWidth u ≤
      gN - (εN / (4 * Λ ^ 2)) := by linarith [hgap, hsumcw]
  have hηle : Real.cos (ecPhase Gold sign p p u sideO) ≤ εN / (4 * Λ) := by
    have hprod : Λ * Real.cos (ecPhase Gold sign p p u sideO) ≤ εN / 4 := by
      calc Λ * Real.cos (ecPhase Gold sign p p u sideO)
          = (P1 q).rate p u * Real.cos (ecPhase Gold sign p p u sideO) := by
              change P.rate p u * _ = _
              rw [hrate p u]
        _ ≤ εlow / 4 := hηu sign p (hst sign).2
        _ ≤ εN / 4 := div_le_div_of_nonneg_right hεNlow (by norm_num)
    have : Real.cos (ecPhase Gold sign p p u sideO) ≤ (εN / 4) / Λ :=
      (le_div_iff₀ hΛ).mpr (by simpa [mul_comm] using hprod)
    simpa [div_div] using this
  have hsidePhase : ecPhase Gold sign p p u sideO =
      Real.arccos (Real.cos (ecPhase Gold sign p p u sideO)) := by
    have hmem := ec_side_height_mem_band (Gold.room sign p) hstartO
    have hsidepos : 0 < sideO := by
      have hord := (Gold.room sign p).ordered u hstartO
      linarith [((Gold.room sign p).collar_small u hstartO).1]
    have h0 := ec_phase_nonneg Gold hmem le_rfl hsidepos.le herrO.le
    have hhalf := ec_phase_lt_pi_div_two Gold hmem le_rfl herrO
    exact (Real.arccos_cos h0 (by linarith [hhalf, Real.pi_pos])).symm
  have hΔN : E / Λ ^ 2 ≤ εN / (4 * Λ) := by
    have hmul : 4 * E ≤ Λ * εN := (div_le_iff₀ hεN).mp (by simpa [εN] using h4)
    have hquarter : E / Λ ≤ εN / 4 := by rw [div_le_iff₀ hΛ]; linarith
    calc E / Λ ^ 2
        = (E / Λ) / Λ := by field_simp [hΛ.ne']
      _ ≤ (εN / 4) / Λ := div_le_div_of_nonneg_right hquarter hΛ.le
      _ = εN / (4 * Λ) := by ring
  -- The old phase at the new good is at most the new phase plus the cubic gap,
  -- so the side, whose cosine is at most `εN / (4 Λ)`, sits at least `εN / (2 Λ)`
  -- in phase above that good.
  have hupφ : ecPhase Gold sign p p u gN ≤ Real.arccos (εN / Λ) + E / Λ ^ 2 := by
    have hleft : -(E / Λ ^ 2) ≤
        ecPhase Gnew sign p p u gN - ecPhase Gold sign p p u gN := (abs_le.mp hΔ).1
    rw [hφN] at hleft
    linarith
  have hηpos : 0 ≤ Real.cos (ecPhase Gold sign p p u sideO) := by
    have hmem := ec_side_height_mem_band (Gold.room sign p) hstartO
    exact (ec_cos_phase_pos Gold hmem le_rfl).le
  have hηΛ : Real.cos (ecPhase Gold sign p p u sideO) ≤ εN / Λ := by
    have hcoe : (1 / 4 : ℝ) ≤ 1 := by norm_num
    have hsplit : εN / (4 * Λ) = (1 / 4) * (εN / Λ) := by ring
    have h4le : εN / (4 * Λ) ≤ εN / Λ := by
      rw [hsplit]
      exact (mul_le_mul_of_nonneg_right hcoe (div_nonneg hεN.le hΛ.le)).trans_eq
        (one_mul _)
    exact hηle.trans h4le
  have hcos : εN / Λ - Real.cos (ecPhase Gold sign p p u sideO) ≤
      Real.arccos (Real.cos (ecPhase Gold sign p p u sideO)) - Real.arccos (εN / Λ) :=
    ec_arccos_sub_ge hηpos hηΛ hεNΛ
  have hphaseGap : εN / (2 * Λ) ≤
      ecPhase Gold sign p p u sideO - ecPhase Gold sign p p u gN := by
    have hnum : εN / Λ - εN / (4 * Λ) - εN / (4 * Λ) = εN / (2 * Λ) := by ring
    have hdrop : εN / (2 * Λ) ≤
        εN / Λ - Real.cos (ecPhase Gold sign p p u sideO) - E / Λ ^ 2 := by
      rw [← hnum]
      linarith [hηle, hΔN]
    have harc : εN / Λ - Real.cos (ecPhase Gold sign p p u sideO) - E / Λ ^ 2 ≤
        Real.arccos (Real.cos (ecPhase Gold sign p p u sideO)) -
          Real.arccos (εN / Λ) - E / Λ ^ 2 := by
      exact sub_le_sub_right hcos _
    have hlast : Real.arccos (Real.cos (ecPhase Gold sign p p u sideO)) -
        Real.arccos (εN / Λ) - E / Λ ^ 2 ≤
        ecPhase Gold sign p p u sideO - ecPhase Gold sign p p u gN := by
      conv_rhs => rw [hsidePhase]
      rw [sub_sub]
      exact sub_le_sub_left hupφ _
    exact hdrop.trans (harc.trans hlast)
  have hcwBound : Λ * (εN / (4 * Λ ^ 2)) = εN / (4 * Λ) := by
    calc Λ * (εN / (4 * Λ ^ 2))
        = (Λ * εN) / (4 * Λ ^ 2) := by ring
      _ = εN / (4 * Λ) := by rw [pow_two]; field_simp [hΛ.ne']
  have herr26 : 1 + Gold.error.value u ≤ (26 : ℝ) / 25 := by linarith [herrOle]
  have herrnn : 0 ≤ 1 + Gold.error.value u := by linarith [Gold.error.nonnegative u]
  have hphaseSide : (1 + Gold.error.value u) * Λ * (εN / (4 * Λ ^ 2)) <
      ecPhase Gold sign p p u sideO - ecPhase Gold sign p p u gN := by
    have hle : (1 + Gold.error.value u) * Λ * (εN / (4 * Λ ^ 2)) ≤
        (1 + Gold.error.value u) * (εN / (4 * Λ)) := by
      rw [mul_assoc, hcwBound]
    have h26 : (1 + Gold.error.value u) * (εN / (4 * Λ)) ≤
        ((26 : ℝ) / 25) * (εN / (4 * Λ)) :=
      mul_le_mul_of_nonneg_right herr26
        (div_nonneg hεN.le (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hΛ.le))
    have heq26 : ((26 : ℝ) / 25) * (εN / (4 * Λ)) = (26 / 100) * (εN / Λ) := by ring
    have hlt : (26 / 100) * (εN / Λ) < (1 / 2) * (εN / Λ) :=
      mul_lt_mul_of_pos_right (by norm_num : (26 / 100 : ℝ) < 1 / 2) (div_pos hεN hΛ)
    have heqhalf : (1 / 2) * (εN / Λ) = εN / (2 * Λ) := by ring
    exact ((((hle.trans h26).trans_eq heq26).trans_lt hlt).trans_eq heqhalf).trans_le
      hphaseGap
  have hsideGap : gN + (εN / (4 * Λ ^ 2)) < sideO := by
    by_contra hle
    have hle' : sideO - gN ≤ (εN / (4 * Λ ^ 2)) := by linarith
    have hupS : sideO < (Gold.room sign p).upper u := by
      rcases (Gold.room sign p).ordered u hstartO with ⟨_, _, hup⟩
      linarith [hup, (Gold.room sign p).side_positive u hstartO]
    have hbound := ec_height_of_phase Gold hstartO hlower hupS hcrossN.le
    have hbound' : ecPhase Gold sign p p u sideO - ecPhase Gold sign p p u gN ≤
        (1 + Gold.error.value u) * Λ * (sideO - gN) := by
      simpa [Λ, sideO, hrate p u] using hbound
    have hpos : 0 ≤ (1 + Gold.error.value u) * Λ := mul_nonneg herrnn hΛ.le
    have hmul : (1 + Gold.error.value u) * Λ * (sideO - gN) ≤
        (1 + Gold.error.value u) * Λ * (εN / (4 * Λ ^ 2)) :=
      mul_le_mul_of_nonneg_left hle' hpos
    exact lt_irrefl _ (hphaseSide.trans_le (hbound'.trans hmul))
  exact ⟨by simpa [gO, gN] using hsep, by simpa [gN, sideO] using hsideGap⟩


/-- The actual new collar clears the old collar and stays below the old side.
Source: 03-separation.tex:1080–1092; 02-flags.tex:581–597. -/
theorem uniform_collar_clears {R : PacketRequest m n k b} (A : ControlledPacketTests F b R ℕ)
    {lf : Filter (ℕ × ℝ)} (hl : lf ≤ readyFilter A)
    {P1 : ℕ → FreePath F} (G1 : ∀ q, AngularGeometry (P1 q))
    (hlog : ∀ q, (P1 q).referenceLog = (A.test q).path.referenceLog) (p : Fin m)
    {K W εlow : ℝ} {N : ℕ} (e : VanishingModulus) (hK : ∀ q, (G1 q).constant ≤ K)
    (hW : ∀ q, (G1 q).sideWeight ≤ W) (hWA : ∀ q, (A.test q).geometry.sideWeight ≤ W)
    (hN : ∀ q, (G1 q).polylogPower ≤ N) (he : ∀ q u, (G1 q).commonStart < u → (G1 q).error.value u ≤ e.value u)
    (hεlow : 0 < εlow) (hεG : ∀ q, εlow ≤ (G1 q).epsilon p)
    (heps : ∀ q, 2 * (A.test q).geometry.epsilon p ≤ (G1 q).epsilon p)
    (hstart : ∀ᶠ x in lf, ∀ sign,
      ((A.test x.1).geometry.room sign p).start < x.2 ∧ ((G1 x.1).room sign p).start < x.2)
    {Csens : ℝ} (hC : 0 ≤ Csens)
    (hsens : ∀ᶠ x in lf, ∀ sign (j' l : Fin m) z, j' ≤ l →
      z ∈ ((A.test x.1).geometry.room sign j').domain → z ∈ ((G1 x.1).room sign j').domain →
      |z.im| ≤ 1 → z.re = x.2 →
      ‖((G1 x.1).determination sign j').logarithm l z -
          ((A.test x.1).geometry.determination sign j').logarithm l z‖ ≤
        Csens * (A.test x.1).path.rate l x.2 * |z.im| ^ 3)
    (hunder : ∀ᶠ x in lf, ∀ sign (i : Fin m), i ≤ p →
      ((A.test x.1).geometry.room sign i).good x.2 < ((G1 x.1).room sign i).side x.2 ∧
        ((G1 x.1).room sign i).good x.2 < ((A.test x.1).geometry.room sign i).side x.2)
    (hεA : ∀ q, εlow ≤ (A.test q).geometry.epsilon p) :
    ∀ᶠ x in lf, ∀ sign,
      ((G1 x.1).room sign p).good x.2 + ((G1 x.1).room sign p).collarWidth x.2 ≤
          ((A.test x.1).geometry.room sign p).good x.2 -
            ((A.test x.1).geometry.room sign p).collarWidth x.2 ∧
        ((A.test x.1).geometry.room sign p).good x.2 +
            ((A.test x.1).geometry.room sign p).collarWidth x.2 <
          ((G1 x.1).room sign p).side x.2 := by
  have clears := uniform_quarter_collar_clears A hl G1 hlog p e hK hW hWA hN he hεlow hεG heps
    hstart hC hsens hunder hεA
  filter_upwards [clears, hstart] with x hc hs sign
  have width := (A.test x.1).geometry.collar_width_quarter sign p x.2 (hs sign).1
  obtain ⟨lo, hi⟩ := hc sign
  exact ⟨by linarith only [lo, width], by linarith only [hi, width]⟩

end Hilbert16.Separation
