import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.HolomorphicProxies.Top.LaterScaleSpeeds
import Hilbert16.PackageProofs.RetainedContours.Construction.Slice
import Hilbert16.Separation.ChildCollarChoice
/-!
# A new collar beyond an earlier child's selected collar

The level-`p` collar of a later state on the same path, with Taylor order two
and at most half of the earlier child's collar parameter, lies eventually in
the earlier child's owning fringe, beyond the top of its selected collar.
Source: 03-separation.tex:1088–1090; 02-flags.tex:581–597,672–690,735–760.
-/

noncomputable section

namespace Hilbert16.Separation

open Set Filter Hilbert16.Blueprint
open scoped Topology BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}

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

/-- The exponential is Lipschitz on a real segment whose real parts stay at most `R`. -/
private theorem ec_norm_exp_sub_exp_le {x y : ℂ} {R : ℝ} (hx : x.re ≤ R) (hy : y.re ≤ R) :
    ‖Complex.exp x - Complex.exp y‖ ≤ Real.exp R * ‖x - y‖ := by
  have hbound : ∀ z ∈ segment ℝ x y, ‖Complex.exp z‖ ≤ Real.exp R := by
    intro z hz
    rw [Complex.norm_exp]
    refine Real.exp_le_exp.mpr ?_
    rcases hz with ⟨a, b, ha, hb, hab, rfl⟩
    have hre : (a • x + b • y).re = a * x.re + b * y.re := by simp
    rw [hre]
    calc a * x.re + b * y.re
        ≤ a * R + b * R := by
          exact add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
      _ = (a + b) * R := by ring
      _ = R := by rw [hab, one_mul]
  exact Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z _ => (Complex.hasDerivAt_exp z).hasDerivWithinAt) hbound (convex_segment x y)
    (right_mem_segment ℝ x y) (left_mem_segment ℝ x y)

private theorem ec_norm_realJet_reference
    {R : PacketRequest m n k b} (A : ControlledPacketTests F b R Unit)
    (hm : 0 < m) (i : Fin m) (a : ℕ) (ha : a ≤ R.taylorOrder + 1) {u : ℝ}
    (hu : (A.test ()).geometry.commonStart < u) :
    ‖realJet a (fun v => ((A.test ()).path.referenceBackground v i : ℂ)) u‖ ≤
      A.commonBound := by
  let j0 : Fin m := ⟨0, hm⟩
  have hstart : ((A.test ()).geometry.room true j0).start < u := by
    rw [(A.test ()).geometry.common_start]; exact hu
  have hray := (A.test ()).geometry.root_ray j0 rfl true u hstart
  have hdom := A.background_domain () true j0 i ⟨hray, (A.test ()).cut_le_re_of_mem_room hray⟩
  have hjet := (A.backgroundControl () true j0 i).real_jet_bound a ha u ⟨0, by simpa using hdom⟩
  have href : (A.backgroundControl () true j0 i).reference =
      fun v => ((A.test ()).path.referenceBackground v i : ℂ) := by
    funext v; exact A.background_reference () true j0 i v
  rw [href] at hjet
  exact hjet.trans (A.background_bound () true j0 i)

private theorem ec_abs_deriv_background
    {R : PacketRequest m n k b} (A : ControlledPacketTests F b R Unit)
    (hm : 0 < m) (i : Fin m) {u : ℝ}
    (hu : (A.test ()).geometry.commonStart < u) :
    |deriv (fun v => (A.test ()).path.referenceBackground v i) u| ≤ A.commonBound := by
  have hjet := ec_norm_realJet_reference A hm i 1 (by omega) hu
  simp only [realJet, Function.iterate_one] at hjet
  set g := fun v => (A.test ()).path.referenceBackground v i
  have hdiff : Differentiable ℝ g :=
    ((contDiff_pi.mp (A.test ()).path.referenceBackground_smooth) i).differentiable (by simp)
  have hd := (hdiff u).hasDerivAt.ofReal_comp
  rw [hd.deriv] at hjet
  simpa [Complex.norm_real] using hjet

private theorem ec_realTaylor_tail {N : ℕ} (hN : 2 ≤ N) (ref : ℝ → ℂ) (u v : ℝ) {B : ℝ}
    (hjet : ∀ h, 3 ≤ h → h ≤ N → ‖realJet h ref u‖ ≤ B) (hv : |v| ≤ 1) (hB : 0 ≤ B) :
    ‖realTaylor N ref u v - realTaylor 2 ref u v‖ ≤ (N : ℝ) * B * |v| ^ 3 := by
  let term : ℕ → ℂ := fun h =>
    (Complex.I * (v : ℂ)) ^ h / (h.factorial : ℂ) * realJet h ref u
  have hsplit : Finset.range (N + 1) = Finset.range 3 ∪ Finset.Ico 3 (N + 1) := by
    ext t
    simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
    omega
  have hdisj : Disjoint (Finset.range 3) (Finset.Ico 3 (N + 1)) := by
    rw [Finset.disjoint_left]
    intro t ht hs
    simp only [Finset.mem_range, Finset.mem_Ico] at ht hs
    omega
  have hEq : realTaylor N ref u v - realTaylor 2 ref u v =
      ∑ h ∈ Finset.Ico 3 (N + 1), term h := by
    unfold realTaylor term
    have hthree : Finset.range (2 + 1) = Finset.range 3 := by decide
    rw [hthree, hsplit, Finset.sum_union hdisj, add_sub_cancel_left]
  rw [hEq]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ h ∈ Finset.Ico 3 (N + 1), ‖term h‖ ≤ B * |v| ^ 3 := by
    intro h hh
    have hh3 : 3 ≤ h := (Finset.mem_Ico.mp hh).1
    have hhN : h ≤ N := by
      have := (Finset.mem_Ico.mp hh).2
      omega
    have hpow : ‖(Complex.I * (v : ℂ)) ^ h‖ = |v| ^ h := by
      rw [norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    have hfac : (0 : ℝ) < (h.factorial : ℝ) := by positivity
    have hone : (1 : ℝ) ≤ h.factorial := by
      exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos h)
    have hvh : |v| ^ h ≤ |v| ^ 3 :=
      pow_le_pow_of_le_one (abs_nonneg _) hv hh3
    calc ‖term h‖
        = ‖(Complex.I * (v : ℂ)) ^ h‖ / (h.factorial : ℝ) * ‖realJet h ref u‖ := by
          rw [norm_mul, norm_div, Complex.norm_natCast]
      _ ≤ |v| ^ h * B := by
          rw [hpow]
          have hdiv : |v| ^ h / (h.factorial : ℝ) ≤ |v| ^ h := by
            rw [div_le_iff₀ hfac]
            exact le_mul_of_one_le_right (pow_nonneg (abs_nonneg v) _) hone
          have hjb := hjet h hh3 hhN
          exact mul_le_mul hdiv hjb (norm_nonneg _) (pow_nonneg (abs_nonneg _) _)
      _ ≤ B * |v| ^ 3 := by
          calc |v| ^ h * B
              = B * |v| ^ h := by ring
            _ ≤ B * |v| ^ 3 := mul_le_mul_of_nonneg_left hvh hB
  calc ∑ h ∈ Finset.Ico 3 (N + 1), ‖term h‖
      ≤ ∑ h ∈ Finset.Ico 3 (N + 1), B * |v| ^ 3 := Finset.sum_le_sum hterm
    _ = ((Finset.Ico 3 (N + 1)).card : ℝ) * (B * |v| ^ 3) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (N : ℝ) * B * |v| ^ 3 := by
        have hcard : (Finset.Ico 3 (N + 1)).card ≤ N := by
          have hIco : (Finset.Ico 3 (N + 1)).card = (N + 1) - 3 := by
            simpa using Nat.card_Ico (a := 3) (b := N + 1)
          omega
        have hcard' : ((Finset.Ico 3 (N + 1)).card : ℝ) ≤ N := by exact_mod_cast hcard
        calc ((Finset.Ico 3 (N + 1)).card : ℝ) * (B * |v| ^ 3)
            ≤ (N : ℝ) * (B * |v| ^ 3) :=
              mul_le_mul_of_nonneg_right hcard' (by positivity)
          _ = (N : ℝ) * B * |v| ^ 3 := by ring

private theorem ec_background_near_quadratic
    {R : PacketRequest m n k b} (A : ControlledPacketTests F b R Unit)
    (hm : 0 < m) (hN : 2 ≤ R.taylorOrder) {sign : Bool} {j l : Fin m} {z : ℂ}
    (hz : z ∈ ((A.test ()).geometry.room sign j).domain) (hv : |z.im| ≤ 1) :
    ‖((A.test ()).geometry.determination sign j).background z l -
        realTaylor 2 (fun v => ((A.test ()).path.referenceBackground v l : ℂ)) z.re z.im‖ ≤
      ((R.taylorOrder + 1 : ℕ) : ℝ) * A.commonBound * |z.im| ^ 3 := by
  let ctrl := A.backgroundControl () sign j l
  let ref := fun v => ((A.test ()).path.referenceBackground v l : ℂ)
  have href : ctrl.reference = ref := by
    funext v; exact A.background_reference () sign j l v
  have hval : ctrl.value z = ((A.test ()).geometry.determination sign j).background z l :=
    A.background_value () sign j l hz
  have hdom : z ∈ ctrl.domain := A.background_domain () sign j l ⟨hz, (A.test ()).cut_le_re_of_mem_room hz⟩
  have hzpt : (z.re : ℂ) + Complex.I * (z.im : ℂ) = z := by
    rw [mul_comm]
    exact Complex.re_add_im z
  have hmem : (z.re : ℂ) + Complex.I * z.im ∈ ctrl.domain := by
    simpa [hzpt] using hdom
  have hcmp := ctrl.comparison 0 (by omega) z.re z.im hmem
  have hnear : ‖ctrl.value z - realTaylor R.taylorOrder ctrl.reference z.re z.im‖ ≤
      ctrl.constant * |z.im| ^ (R.taylorOrder + 1) := by
    simpa [realJet, hzpt] using hcmp
  have hpow : |z.im| ^ (R.taylorOrder + 1) ≤ |z.im| ^ 3 :=
    pow_le_pow_of_le_one (abs_nonneg _) hv (by omega)
  have hconst : ctrl.constant ≤ A.commonBound := A.background_bound () sign j l
  have hB : 0 ≤ A.commonBound := A.commonBound_positive.le
  have htail := ec_realTaylor_tail hN ref z.re z.im
    (fun h hh hle => by
      have hju := ec_norm_realJet_reference A hm l h (by omega) (by
        have hstart := hz.1
        rwa [(A.test ()).geometry.common_start] at hstart)
      exact hju)
    hv hB
  rw [href] at hnear
  have h1 : ‖((A.test ()).geometry.determination sign j).background z l -
      realTaylor R.taylorOrder ref z.re z.im‖ ≤ A.commonBound * |z.im| ^ 3 := by
    rw [← hval]
    have hconst_mul : ctrl.constant * |z.im| ^ (R.taylorOrder + 1) ≤
        A.commonBound * |z.im| ^ 3 := by
      have hstep : ctrl.constant * |z.im| ^ (R.taylorOrder + 1) ≤
          A.commonBound * |z.im| ^ (R.taylorOrder + 1) :=
        mul_le_mul_of_nonneg_right hconst (by positivity)
      have hstep2 : A.commonBound * |z.im| ^ (R.taylorOrder + 1) ≤
          A.commonBound * |z.im| ^ 3 :=
        mul_le_mul_of_nonneg_left hpow hB
      exact hstep.trans hstep2
    exact hnear.trans hconst_mul
  have hsplit : ((A.test ()).geometry.determination sign j).background z l -
      realTaylor 2 ref z.re z.im =
      (((A.test ()).geometry.determination sign j).background z l -
        realTaylor R.taylorOrder ref z.re z.im) +
      (realTaylor R.taylorOrder ref z.re z.im - realTaylor 2 ref z.re z.im) := by
    ring
  calc ‖((A.test ()).geometry.determination sign j).background z l -
        realTaylor 2 ref z.re z.im‖
      = ‖((A.test ()).geometry.determination sign j).background z l -
          realTaylor R.taylorOrder ref z.re z.im +
          (realTaylor R.taylorOrder ref z.re z.im - realTaylor 2 ref z.re z.im)‖ := by
        rw [hsplit]
    _ ≤ ‖((A.test ()).geometry.determination sign j).background z l -
          realTaylor R.taylorOrder ref z.re z.im‖ +
        ‖realTaylor R.taylorOrder ref z.re z.im - realTaylor 2 ref z.re z.im‖ :=
        norm_add_le _ _
    _ ≤ A.commonBound * |z.im| ^ 3 + (R.taylorOrder : ℝ) * A.commonBound * |z.im| ^ 3 :=
          add_le_add h1 htail
    _ = ((R.taylorOrder + 1 : ℕ) : ℝ) * A.commonBound * |z.im| ^ 3 := by
          simp [Nat.cast_add, Nat.cast_one]
          ring

private theorem ec_background_cubic
    {R R' : PacketRequest m n k b}
    (A : ControlledPacketTests F b R Unit) (A' : ControlledPacketTests F b R' Unit)
    (hm : 0 < m) (hN : 2 ≤ R.taylorOrder) (hN' : 2 ≤ R'.taylorOrder)
    (hsame : (A.test ()).path.referenceBackground = (A'.test ()).path.referenceBackground)
    {sign : Bool} {j l : Fin m} {z : ℂ}
    (hz : z ∈ ((A.test ()).geometry.room sign j).domain)
    (hz' : z ∈ ((A'.test ()).geometry.room sign j).domain) (hv : |z.im| ≤ 1) :
    ‖((A.test ()).geometry.determination sign j).background z l -
        ((A'.test ()).geometry.determination sign j).background z l‖ ≤
      (((R.taylorOrder + 1 : ℕ) : ℝ) * A.commonBound +
        ((R'.taylorOrder + 1 : ℕ) : ℝ) * A'.commonBound) * |z.im| ^ 3 := by
  let ref := fun v => ((A.test ()).path.referenceBackground v l : ℂ)
  have href' : (fun v => ((A'.test ()).path.referenceBackground v l : ℂ)) = ref := by
    funext v; rw [← hsame]
  have h1 := ec_background_near_quadratic (l := l) A hm hN hz hv
  have h2 := ec_background_near_quadratic (l := l) A' hm hN' hz' hv
  rw [href'] at h2
  have hsplit : ((A.test ()).geometry.determination sign j).background z l -
      ((A'.test ()).geometry.determination sign j).background z l =
      (((A.test ()).geometry.determination sign j).background z l - realTaylor 2 ref z.re z.im) +
      (realTaylor 2 ref z.re z.im -
        ((A'.test ()).geometry.determination sign j).background z l) := by
    ring
  rw [norm_sub_rev] at h2
  calc ‖((A.test ()).geometry.determination sign j).background z l -
        ((A'.test ()).geometry.determination sign j).background z l‖
      = ‖((A.test ()).geometry.determination sign j).background z l - realTaylor 2 ref z.re z.im +
          (realTaylor 2 ref z.re z.im -
            ((A'.test ()).geometry.determination sign j).background z l)‖ := by
        rw [hsplit]
    _ ≤ ‖((A.test ()).geometry.determination sign j).background z l - realTaylor 2 ref z.re z.im‖ +
        ‖realTaylor 2 ref z.re z.im -
          ((A'.test ()).geometry.determination sign j).background z l‖ :=
        norm_add_le _ _
    _ ≤ (((R.taylorOrder + 1 : ℕ) : ℝ) * A.commonBound +
          ((R'.taylorOrder + 1 : ℕ) : ℝ) * A'.commonBound) * |z.im| ^ 3 := by
        nlinarith

private theorem ec_rate_eq_of_dependent {i : Fin m} (hi : i ∉ Set.range F.freeNode)
    {u : ℝ} (hu : P.start < u) :
    P.rate i u = ∑ l, F.coefficient i l * (Real.exp (P.referenceLog l u) * P.rate l u) +
      deriv (fun v => P.referenceBackground v i) u := by
  have hdl : ∀ l, Differentiable ℝ (P.referenceLog l) := fun l =>
    (P.referenceLog_smooth l).differentiable (by simp)
  have hb : Differentiable ℝ (fun v => P.referenceBackground v i) :=
    ((contDiff_pi.mp P.referenceBackground_smooth) i).differentiable (by simp)
  have heq : P.referenceLog i =ᶠ[𝓝 u]
      (fun v => ∑ l, F.coefficient i l * Real.exp (P.referenceLog l v) +
        P.referenceBackground v i) := by
    filter_upwards [Ioi_mem_nhds hu] with v hv
    exact P.dependent_agreement i v hv hi
  have hder : HasDerivAt
      (fun v => ∑ l, F.coefficient i l * Real.exp (P.referenceLog l v) +
        P.referenceBackground v i)
      (∑ l, F.coefficient i l * (Real.exp (P.referenceLog l u) * P.rate l u) +
        deriv (fun v => P.referenceBackground v i) u) u := by
    refine (HasDerivAt.fun_sum fun l _ => ?_).add (hb u).hasDerivAt
    exact ((hdl l u).hasDerivAt.exp).const_mul _
  unfold FreePath.rate
  rw [heq.deriv_eq, hder.deriv]
  rfl

private theorem ec_leading_derivative (G : AngularGeometry P) {M : ℝ}
    (hM : ∀ i u, G.commonStart < u → |deriv (fun v => P.referenceBackground v i) u| ≤ M)
    {i : Fin m} (hi : i ∉ Set.range F.freeNode) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ u in atTop,
      ∑ l, |F.coefficient i l| * (Real.exp (P.referenceLog l u) * P.rate l u) ≤
        K * P.rate i u := by
  have hm : 0 < m := by have hlt := i.isLt; omega
  let j0 : Fin m := ⟨0, hm⟩
  obtain ⟨j₀, -, hc, hzero⟩ := F.leading i hi
  set c := F.coefficient i j₀
  set S := ∑ l, |F.coefficient i l|
  have hS0 : 0 ≤ S := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hcS : c ≤ S := by
    have := Finset.single_le_sum (f := fun l => |F.coefficient i l|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ j₀)
    exact ((abs_of_pos hc).symm).le.trans this
  set ε := c / (2 * (S + 1))
  have hε : 0 < ε := by positivity
  have hεS : S * ε ≤ c / 2 := by
    have hfrac : S / (S + 1) ≤ 1 := by
      rw [div_le_one (by linarith : (0 : ℝ) < S + 1)]
      linarith
    calc S * ε
        = S * (c / (2 * (S + 1))) := by rfl
      _ = c / 2 * (S / (S + 1)) := by field_simp
      _ ≤ c / 2 * 1 := mul_le_mul_of_nonneg_left hfrac (by positivity)
      _ = c / 2 := by ring
  have hε1 : ε ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  refine ⟨4 * S / c, by positivity, ?_⟩
  have hgap : ∀ᶠ u in atTop, ∀ l, j₀ < l →
      Real.exp (P.referenceLog l u) ≤ ε * Real.exp (P.referenceLog j₀ u) := by
    rw [eventually_all]
    intro l
    by_cases hl : j₀ < l
    · filter_upwards [(G.gap_diverges j₀ l hl).eventually_ge_atTop (Real.log (1 / ε))] with u hu _
      have h1 : Real.exp (P.referenceLog l u - P.referenceLog j₀ u) ≤ ε := by
        calc Real.exp (P.referenceLog l u - P.referenceLog j₀ u)
            ≤ Real.exp (-Real.log (1 / ε)) := Real.exp_le_exp.mpr (by linarith)
          _ = ε := by rw [Real.exp_neg, Real.exp_log (by positivity)]; field_simp
      calc Real.exp (P.referenceLog l u)
          = Real.exp (P.referenceLog l u - P.referenceLog j₀ u) *
              Real.exp (P.referenceLog j₀ u) := by rw [← Real.exp_add]; ring_nf
        _ ≤ ε * Real.exp (P.referenceLog j₀ u) := by gcongr
    · exact Filter.Eventually.of_forall (fun _ h => absurd h hl)
  filter_upwards [hgap, (G.rate_diverges j₀).eventually_ge_atTop (4 * M / c),
    eventually_gt_atTop G.commonStart, eventually_gt_atTop P.start] with u hgu hAu hus hPs
  have hpos : ∀ l, 1 < P.referenceLog l u ∧ 0 < P.rate l u := fun l =>
    ⟨G.reference_positive true j0 l u (by rwa [G.common_start]),
      G.rates_positive true l u (by rwa [G.common_start])⟩
  set A := Real.exp (P.referenceLog j₀ u) * P.rate j₀ u
  have hA0 : 0 < A := mul_pos (Real.exp_pos _) (hpos j₀).2
  have hAge : 4 * M / c ≤ A := by
    have : P.rate j₀ u ≤ A :=
      le_mul_of_one_le_left (hpos j₀).2.le (Real.one_le_exp (by linarith [(hpos j₀).1]))
    linarith
  have hterm : ∀ l, l ≠ j₀ → F.coefficient i l ≠ 0 →
      Real.exp (P.referenceLog l u) * P.rate l u ≤ ε * A := by
    intro l hl hcl
    have hjl : j₀ < l := by
      rcases lt_or_gt_of_ne hl with h | h
      · exact absurd (hzero l h) hcl
      · exact h
    have hr := G.real_rate_order true j0 j₀ l u (by rwa [G.common_start]) hjl
    calc Real.exp (P.referenceLog l u) * P.rate l u
        ≤ (ε * Real.exp (P.referenceLog j₀ u)) * P.rate j₀ u :=
          mul_le_mul (hgu l hjl) hr.le (hpos l).2.le (by positivity)
      _ = ε * A := by ring
  have hupper : ∑ l, |F.coefficient i l| * (Real.exp (P.referenceLog l u) * P.rate l u) ≤
      S * A := by
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro l _
    by_cases hcl : F.coefficient i l = 0
    · simp [hcl]
    · apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      by_cases hl : l = j₀
      · rw [hl]
      · exact (hterm l hl hcl).trans (by nlinarith)
  have hlower : c * A / 4 ≤ P.rate i u := by
    rw [ec_rate_eq_of_dependent hi hPs]
    have hsplit := Finset.add_sum_erase Finset.univ
      (fun l => F.coefficient i l * (Real.exp (P.referenceLog l u) * P.rate l u))
      (Finset.mem_univ j₀)
    have hrest : -(S * (ε * A)) ≤ ∑ l ∈ Finset.univ.erase j₀,
        F.coefficient i l * (Real.exp (P.referenceLog l u) * P.rate l u) := by
      have h1 : -(S * (ε * A)) ≤
          ∑ l ∈ Finset.univ.erase j₀, -(|F.coefficient i l| * (ε * A)) := by
        rw [Finset.sum_neg_distrib, ← Finset.sum_mul]
        apply neg_le_neg
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
          (fun _ _ _ => abs_nonneg _)
      refine h1.trans (Finset.sum_le_sum fun l hl => ?_)
      have hl' := Finset.ne_of_mem_erase hl
      by_cases hcl : F.coefficient i l = 0
      · simp [hcl]
      · have h2 := hterm l hl' hcl
        have h4 := neg_abs_le (F.coefficient i l)
        have hprod : |F.coefficient i l| *
            (Real.exp (P.referenceLog l u) * P.rate l u) ≤
            |F.coefficient i l| * (ε * A) :=
          mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
        calc -(|F.coefficient i l| * (ε * A))
            ≤ -(|F.coefficient i l| *
                (Real.exp (P.referenceLog l u) * P.rate l u)) := neg_le_neg hprod
          _ = -|F.coefficient i l| *
              (Real.exp (P.referenceLog l u) * P.rate l u) := by ring
          _ ≤ F.coefficient i l *
              (Real.exp (P.referenceLog l u) * P.rate l u) :=
            mul_le_mul_of_nonneg_right h4
              (mul_nonneg (Real.exp_pos _).le (hpos l).2.le)
    have hb := (abs_le.mp (hM i u hus)).1
    have f1 : S * (ε * A) ≤ c * A / 2 := by
      have := mul_le_mul_of_nonneg_right hεS hA0.le
      nlinarith
    have f2 : M ≤ c * A / 4 := by
      rw [div_le_iff₀ hc] at hAge; linarith
    have hsum_eq : ∑ l, F.coefficient i l * (Real.exp (P.referenceLog l u) * P.rate l u) =
        c * A + ∑ l ∈ Finset.univ.erase j₀,
          F.coefficient i l * (Real.exp (P.referenceLog l u) * P.rate l u) := by
      rw [← hsplit]
    rw [hsum_eq]
    linarith
  calc ∑ l, |F.coefficient i l| * (Real.exp (P.referenceLog l u) * P.rate l u)
      ≤ S * A := hupper
    _ ≤ 4 * S / c * P.rate i u := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hc]
      nlinarith

private theorem ec_narrow_start_le {G : AngularGeometry P} {level : Fin m}
    (N : AngularNarrowing G level) (sign : Bool) (j : Fin m) :
    (G.room sign j).start ≤ (N.geometry.room sign j).start := by
  by_contra hlt
  have hlt : (N.geometry.room sign j).start < (G.room sign j).start := lt_of_not_ge hlt
  set u : ℝ := ((N.geometry.room sign j).start + (G.room sign j).start) / 2 with hu
  have huN : (N.geometry.room sign j).start < u := by rw [hu]; linarith
  have huG : u < (G.room sign j).start := by rw [hu]; linarith
  have hmem := ec_side_height_mem_band (N.geometry.room sign j) huN
  have hstart : (G.room sign j).start < u := by
    simpa [ec_atHeight_re] using (N.domains sign j hmem).1
  exact lt_irrefl u (huG.trans hstart)

private theorem ec_rate_eq_of_log {P1 : FreePath F} (h : P.referenceLog = P1.referenceLog)
    (i : Fin m) (u : ℝ) : P.rate i u = P1.rate i u := by
  simp [FreePath.rate, h]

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

/-- Cubic background gaps propagate to logarithms as `O(Λ |im|^3)`. -/
private theorem ec_log_sensitivity {P1 : FreePath F}
    (G0 : AngularGeometry P) (G1 : AngularGeometry P1)
    (hfreeLog : P.freeLog = P1.freeLog) (hlog : P.referenceLog = P1.referenceLog)
    {L : ℝ} (hL : 0 ≤ L)
    (hdifference : ∀ sign j l z, z ∈ (G0.room sign j).domain → z ∈ (G1.room sign j).domain →
      |z.im| ≤ 1 → ‖(G1.determination sign j).background z l -
        (G0.determination sign j).background z l‖ ≤ L * |z.im| ^ 3)
    {M : ℝ} (hM : ∀ i u, G0.commonStart < u →
      |deriv (fun v => P.referenceBackground v i) u| ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∃ U : ℝ, ∀ sign j l z, j ≤ l →
      z ∈ (G0.room sign j).domain → z ∈ (G1.room sign j).domain → |z.im| ≤ 1 → U ≤ z.re →
      ‖(G1.determination sign j).logarithm l z -
        (G0.determination sign j).logarithm l z‖ ≤
        C * P.rate l z.re * |z.im| ^ 3 := by
  have herr_ev : ∀ᶠ u in atTop, G0.error.value u ≤ 1 ∧ G1.error.value u ≤ 1 := by
    filter_upwards [G0.error.tends_zero.eventually (Iio_mem_nhds one_pos),
      G1.error.tends_zero.eventually (Iio_mem_nhds one_pos)] with u h0 h1
    exact ⟨h0.le, h1.le⟩
  obtain ⟨Ue, hUe⟩ := eventually_atTop.mp herr_ev
  have hrate_ev : ∀ᶠ u in atTop, ∀ i, 1 ≤ P.rate i u := by
    rw [eventually_all]
    intro i
    exact (G0.rate_diverges i).eventually_ge_atTop 1
  obtain ⟨Ur, hUr⟩ := eventually_atTop.mp hrate_ev
  have key : ∀ n : ℕ, ∃ K : ℝ, 0 ≤ K ∧ ∃ U : ℝ, ∀ i : Fin m, m ≤ i.val + n →
      ∀ sign j z, j ≤ i → z ∈ (G0.room sign j).domain → z ∈ (G1.room sign j).domain →
        |z.im| ≤ 1 → U ≤ z.re →
        ‖(G1.determination sign j).logarithm i z - (G0.determination sign j).logarithm i z‖ ≤
          K * P.rate i z.re * (L * |z.im| ^ 3) := by
    intro n
    induction n with
    | zero =>
      exact ⟨0, le_rfl, 0, fun i hi _ _ _ _ _ _ _ _ => by
        have := i.isLt
        omega⟩
    | succ n ih =>
      obtain ⟨K, hK, U, hU⟩ := ih
      by_cases hn : n + 1 ≤ m
      · set i₀ : Fin m := ⟨m - (n + 1), by omega⟩
        have hnode : ∀ i : Fin m, m ≤ i.val + (n + 1) → ¬ m ≤ i.val + n → i = i₀ :=
          fun i h1 h2 => Fin.ext (by simp only [i₀]; omega)
        by_cases hfree : i₀ ∈ Set.range F.freeNode
        · refine ⟨K, hK, max U (max Ue Ur), fun i hi sign j z hji hz0 hz1 hv hUz => ?_⟩
          have hUzU : U ≤ z.re := le_trans (le_max_left _ _) hUz
          by_cases hin : m ≤ i.val + n
          · exact hU i hin sign j z hji hz0 hz1 hv hUzU
          · obtain rfl := hnode i hi hin
            obtain ⟨l, hl⟩ := hfree
            have hzD0 := G0.domain_inside sign j hz0
            have hzD1 := G1.domain_inside sign j hz1
            rw [← hl, (G1.determination sign j).free_identity z hzD1 l,
              (G0.determination sign j).free_identity z hzD0 l]
            simp only [hfreeLog, sub_self, norm_zero]
            have hstart : (G0.room sign i₀).start < z.re := by
              have h0 : (G0.room sign j).start < z.re := hz0.1
              rwa [G0.common_start] at h0 ⊢
            have hrate := (G0.rates_positive sign i₀ z.re hstart).le
            rw [← hl] at hrate
            have hW : 0 ≤ L * |z.im| ^ 3 := by positivity
            exact mul_nonneg (mul_nonneg hK hrate) hW
        · obtain ⟨Kd, hKd, hev⟩ := ec_leading_derivative G0 hM hfree
          obtain ⟨Ud, hUd⟩ := eventually_atTop.mp hev
          refine ⟨K + 1 + Real.exp 1 * K * Kd, by positivity, max (max (max U Ud) Ue) Ur,
            fun i hi sign j z hji hz0 hz1 hv hUz => ?_⟩
          have hUzU : U ≤ z.re :=
            le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hUz))
          have hUzD : Ud ≤ z.re :=
            le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hUz))
          have hUzE : Ue ≤ z.re :=
            le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hUz)
          have hUzR : Ur ≤ z.re := le_trans (le_max_right _ _) hUz
          by_cases hin : m ≤ i.val + n
          · have hprev := hU i hin sign j z hji hz0 hz1 hv hUzU
            have hstart : (G0.room sign i).start < z.re := by
              have h0 : (G0.room sign j).start < z.re := hz0.1
              rwa [G0.common_start] at h0 ⊢
            have hrate := (G0.rates_positive sign i z.re hstart).le
            have hW : 0 ≤ L * |z.im| ^ 3 := by positivity
            calc ‖(G1.determination sign j).logarithm i z -
                  (G0.determination sign j).logarithm i z‖
                ≤ K * P.rate i z.re * (L * |z.im| ^ 3) := hprev
              _ ≤ (K + 1 + Real.exp 1 * K * Kd) * P.rate i z.re * (L * |z.im| ^ 3) := by
                have hgrow : K ≤ K + 1 + Real.exp 1 * K * Kd := by
                  have : (0 : ℝ) ≤ 1 + Real.exp 1 * K * Kd := by positivity
                  linarith
                exact mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right hgrow hrate) hW
          · obtain rfl := hnode i hi hin
            set D1 := G1.determination sign j
            set D0 := G0.determination sign j
            have hzD0 := G0.domain_inside sign j hz0
            have hzD1 := G1.domain_inside sign j hz1
            set W := L * |z.im| ^ 3
            have hW : 0 ≤ W := by positivity
            have hterm : ∀ l, ‖(F.coefficient i₀ l : ℂ) *
                (Complex.exp (D1.logarithm l z) - Complex.exp (D0.logarithm l z))‖ ≤
                  |F.coefficient i₀ l| * (Real.exp 1 * Real.exp (P.referenceLog l z.re)) *
                    (K * P.rate l z.re * W) := by
              intro l
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
              by_cases hcl : F.coefficient i₀ l = 0
              · simp [hcl]
              · rw [mul_assoc]
                apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
                have hil : i₀ < l := by
                  by_contra hle
                  exact hcl (F.triangular i₀ l (not_lt.mp hle))
                have hjl : j ≤ l := hji.trans hil.le
                have hl : m ≤ l.val + n := by
                  have : i₀.val < l.val := hil
                  simp only [i₀] at this
                  omega
                have hih := hU l hl sign j z hjl hz0 hz1 hv hUzU
                have hR1 : (D1.logarithm l z).re ≤ P.referenceLog l z.re + 1 := by
                  have hreal := G1.angular_real sign j l z hjl hz1
                  rw [← hlog] at hreal
                  have herr := (hUe z.re hUzE).2
                  have := (abs_le.mp hreal).2
                  linarith
                have hR0 : (D0.logarithm l z).re ≤ P.referenceLog l z.re + 1 := by
                  have hreal := G0.angular_real sign j l z hjl hz0
                  have herr := (hUe z.re hUzE).1
                  have := (abs_le.mp hreal).2
                  linarith
                calc ‖Complex.exp (D1.logarithm l z) - Complex.exp (D0.logarithm l z)‖
                    ≤ Real.exp (P.referenceLog l z.re + 1) *
                        ‖D1.logarithm l z - D0.logarithm l z‖ :=
                      ec_norm_exp_sub_exp_le hR1 hR0
                  _ ≤ Real.exp (P.referenceLog l z.re + 1) * (K * P.rate l z.re * W) := by
                      gcongr
                  _ = Real.exp 1 * Real.exp (P.referenceLog l z.re) *
                        (K * P.rate l z.re * W) := by
                      rw [Real.exp_add]
                      ring
            have hsum : ‖∑ l, (F.coefficient i₀ l : ℂ) *
                (Complex.exp (D1.logarithm l z) - Complex.exp (D0.logarithm l z))‖ ≤
                ∑ l, |F.coefficient i₀ l| * (Real.exp 1 * Real.exp (P.referenceLog l z.re)) *
                  (K * P.rate l z.re * W) :=
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => hterm l)
            have hsum_eq : ∑ l, |F.coefficient i₀ l| *
                (Real.exp 1 * Real.exp (P.referenceLog l z.re)) * (K * P.rate l z.re * W) =
                  Real.exp 1 * K * W * ∑ l, |F.coefficient i₀ l| *
                    (Real.exp (P.referenceLog l z.re) * P.rate l z.re) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun l _ => ?_
              ring
            have hlead := hUd z.re hUzD
            have hdiff : D1.logarithm i₀ z - D0.logarithm i₀ z =
                (∑ l, (F.coefficient i₀ l : ℂ) *
                  (Complex.exp (D1.logarithm l z) - Complex.exp (D0.logarithm l z))) +
                (D1.background z i₀ - D0.background z i₀) := by
              rw [D1.dependency_identity z hzD1 i₀ hfree, D0.dependency_identity z hzD0 i₀ hfree]
              simp only [mul_sub, Finset.sum_sub_distrib]
              ring
            have hbg := hdifference sign j i₀ z hz0 hz1 hv
            have hrate1 : 1 ≤ P.rate i₀ z.re := hUr z.re hUzR i₀
            rw [hdiff]
            calc ‖(∑ l, (F.coefficient i₀ l : ℂ) *
                  (Complex.exp (D1.logarithm l z) - Complex.exp (D0.logarithm l z))) +
                  (D1.background z i₀ - D0.background z i₀)‖
                ≤ ‖∑ l, (F.coefficient i₀ l : ℂ) *
                    (Complex.exp (D1.logarithm l z) - Complex.exp (D0.logarithm l z))‖ +
                  ‖D1.background z i₀ - D0.background z i₀‖ := norm_add_le _ _
              _ ≤ Real.exp 1 * K * W * (Kd * P.rate i₀ z.re) + W := by
                  refine add_le_add (hsum.trans ?_) hbg
                  rw [hsum_eq]
                  have : 0 ≤ Real.exp 1 * K * W := by positivity
                  exact mul_le_mul_of_nonneg_left hlead this
              _ ≤ (K + 1 + Real.exp 1 * K * Kd) * P.rate i₀ z.re * W := by
                  have h1 : Real.exp 1 * K * W * (Kd * P.rate i₀ z.re) =
                      (Real.exp 1 * K * Kd) * (P.rate i₀ z.re * W) := by ring
                  have h2 : W ≤ P.rate i₀ z.re * W := by
                    simpa using mul_le_mul_of_nonneg_right hrate1 hW
                  have h3 : Real.exp 1 * K * W * (Kd * P.rate i₀ z.re) + W ≤
                      (Real.exp 1 * K * Kd + 1) * (P.rate i₀ z.re * W) := by
                    rw [h1]
                    calc (Real.exp 1 * K * Kd) * (P.rate i₀ z.re * W) + W
                        ≤ (Real.exp 1 * K * Kd) * (P.rate i₀ z.re * W) +
                            P.rate i₀ z.re * W := by linarith
                      _ = (Real.exp 1 * K * Kd + 1) * (P.rate i₀ z.re * W) := by ring
                  have h4 : (Real.exp 1 * K * Kd + 1) * (P.rate i₀ z.re * W) ≤
                      (K + 1 + Real.exp 1 * K * Kd) * P.rate i₀ z.re * W := by
                    have hcoeff : Real.exp 1 * K * Kd + 1 ≤
                        K + 1 + Real.exp 1 * K * Kd := by linarith
                    calc (Real.exp 1 * K * Kd + 1) * (P.rate i₀ z.re * W)
                        ≤ (K + 1 + Real.exp 1 * K * Kd) * (P.rate i₀ z.re * W) :=
                          mul_le_mul_of_nonneg_right hcoeff
                            (mul_nonneg (zero_le_one.trans hrate1) hW)
                      _ = (K + 1 + Real.exp 1 * K * Kd) * P.rate i₀ z.re * W := by ring
                  exact h3.trans h4
      · refine ⟨K, hK, U, fun i hi => hU i (by omega)⟩
  obtain ⟨K, hK, U, hU⟩ := key m
  refine ⟨K * L + 1, by linarith [mul_nonneg hK hL], U,
    fun sign j l z hjl hz0 hz1 hv hUz => ?_⟩
  have h := hU l (by have := l.isLt; omega) sign j z hjl hz0 hz1 hv hUz
  have hstart : (G0.room sign l).start < z.re := by
    have h0 : (G0.room sign j).start < z.re := hz0.1
    rwa [G0.common_start] at h0 ⊢
  have hrate := (G0.rates_positive sign l z.re hstart).le
  calc ‖(G1.determination sign j).logarithm l z - (G0.determination sign j).logarithm l z‖
      ≤ K * P.rate l z.re * (L * |z.im| ^ 3) := h
    _ = K * L * P.rate l z.re * |z.im| ^ 3 := by ring
    _ ≤ (K * L + 1) * P.rate l z.re * |z.im| ^ 3 := by
        have hnn : 0 ≤ P.rate l z.re * |z.im| ^ 3 := mul_nonneg hrate (by positivity)
        have hcoeff : K * L ≤ K * L + 1 := by linarith
        calc K * L * P.rate l z.re * |z.im| ^ 3
            = (K * L) * (P.rate l z.re * |z.im| ^ 3) := by ring
          _ ≤ (K * L + 1) * (P.rate l z.re * |z.im| ^ 3) :=
              mul_le_mul_of_nonneg_right hcoeff hnn
          _ = (K * L + 1) * P.rate l z.re * |z.im| ^ 3 := by ring

private theorem ec_poly_exp_neg_tendsto (N : ℕ) :
    Tendsto (fun t : ℝ => t * (1 + Real.log t) ^ N * Real.exp (-t)) atTop (𝓝 0) := by
  refine squeeze_zero' ?_ ?_ (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (N + 1))
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    have : 0 ≤ Real.log t := Real.log_nonneg ht
    positivity
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    have hlog : Real.log t ≤ t - 1 := Real.log_le_sub_one_of_pos (by linarith)
    have hpos : (0 : ℝ) ≤ 1 + Real.log t := by
      have : 0 ≤ Real.log t := Real.log_nonneg ht
      linarith
    have hle : 1 + Real.log t ≤ t := by linarith
    have hpow : (1 + Real.log t) ^ N ≤ t ^ N := pow_le_pow_left₀ hpos hle N
    have hexp : 0 ≤ Real.exp (-t) := (Real.exp_pos _).le
    calc t * (1 + Real.log t) ^ N * Real.exp (-t)
        = t * ((1 + Real.log t) ^ N * Real.exp (-t)) := by ring
      _ ≤ t * (t ^ N * Real.exp (-t)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow hexp) (by linarith)
      _ = t ^ (N + 1) * Real.exp (-t) := by rw [← mul_assoc, pow_succ']

private theorem ec_log_poly_over_tendsto (N : ℕ) :
    Tendsto (fun t : ℝ => (1 + Real.log t) ^ N / t) atTop (𝓝 0) := by
  have haux : Tendsto (fun s : ℝ => (1 + s) ^ N * Real.exp (-s)) atTop (𝓝 0) := by
    have hg : Tendsto (fun s : ℝ => (2 : ℝ) ^ N * (s ^ N * Real.exp (-s))) atTop (𝓝 0) := by
      simpa [mul_zero] using
        (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero N).const_mul ((2 : ℝ) ^ N)
    refine squeeze_zero' ?_ ?_ hg
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs
      positivity
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs
      have h1 : 1 + s ≤ 2 * s := by linarith
      have hpow : (1 + s) ^ N ≤ (2 * s) ^ N := pow_le_pow_left₀ (by linarith) h1 N
      calc (1 + s) ^ N * Real.exp (-s)
          ≤ (2 * s) ^ N * Real.exp (-s) :=
            mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
        _ = (2 : ℝ) ^ N * (s ^ N * Real.exp (-s)) := by rw [mul_pow]; ring
  have hcomp := haux.comp Real.tendsto_log_atTop
  refine hcomp.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  simp [Function.comp_apply, Real.exp_neg, Real.exp_log ht, div_eq_mul_inv]

private theorem ec_rate_exp_neg_tendsto (geometry : AngularGeometry P) (sign : Bool) (j : Fin m) :
    Tendsto (fun u => P.rate j u * Real.exp (-P.referenceLog j u)) atTop (𝓝 0) := by
  have hcomp := (ec_poly_exp_neg_tendsto geometry.polylogPower).comp (geometry.reference_diverges j)
  refine squeeze_zero' ?_ ?_ (by simpa [mul_zero] using hcomp.const_mul geometry.constant)
  · filter_upwards [eventually_gt_atTop geometry.commonStart] with u hu
    have hstart : (geometry.room sign j).start < u := by
      rwa [geometry.common_start sign j]
    have hrate := (geometry.rates_positive sign j u hstart).le
    exact mul_nonneg hrate (Real.exp_pos _).le
  · filter_upwards [eventually_gt_atTop geometry.commonStart,
        (geometry.reference_diverges j).eventually_gt_atTop 1] with u hu hf
    have hstart : (geometry.room sign j).start < u := by
      rwa [geometry.common_start sign j]
    have hr := (geometry.real_rate_bounds sign j j u hstart).2
    have hexp : 0 ≤ Real.exp (-P.referenceLog j u) := (Real.exp_pos _).le
    calc P.rate j u * Real.exp (-P.referenceLog j u)
        ≤ (geometry.constant * P.referenceLog j u *
            (1 + Real.log (P.referenceLog j u)) ^ geometry.polylogPower) *
            Real.exp (-P.referenceLog j u) :=
          mul_le_mul_of_nonneg_right hr hexp
      _ = geometry.constant * (P.referenceLog j u *
            (1 + Real.log (P.referenceLog j u)) ^ geometry.polylogPower *
            Real.exp (-P.referenceLog j u)) := by ring

private theorem ec_gap_rate_exp_neg_tendsto (geometry : AngularGeometry P) (sign : Bool)
    {j i : Fin m} (hij : j < i) :
    Tendsto (fun u => Real.exp (-(P.referenceLog j u - P.referenceLog i u)) *
        (P.rate j u - P.rate i u)) atTop (𝓝 0) := by
  have hgap := geometry.gap_diverges j i hij
  have hcomp := (ec_poly_exp_neg_tendsto geometry.polylogPower).comp hgap
  refine squeeze_zero' ?_ ?_ (by simpa [mul_zero] using hcomp.const_mul geometry.constant)
  · filter_upwards [eventually_gt_atTop geometry.commonStart] with u hu
    have hstart : (geometry.room sign j).start < u := by
      rwa [geometry.common_start sign j]
    have horder := geometry.real_rate_order sign j j i u hstart hij
    exact mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr horder.le)
  · filter_upwards [eventually_gt_atTop geometry.commonStart, hgap.eventually_gt_atTop 1] with u hu hg
    have hstart : (geometry.room sign j).start < u := by
      rwa [geometry.common_start sign j]
    have hr := (geometry.real_gap_bounds sign j j i u hstart hij).2
    have hexp : 0 ≤ Real.exp (-(P.referenceLog j u - P.referenceLog i u)) := (Real.exp_pos _).le
    calc Real.exp (-(P.referenceLog j u - P.referenceLog i u)) * (P.rate j u - P.rate i u)
        ≤ Real.exp (-(P.referenceLog j u - P.referenceLog i u)) *
            (geometry.constant * (P.referenceLog j u - P.referenceLog i u) *
              (1 + Real.log (P.referenceLog j u - P.referenceLog i u)) ^ geometry.polylogPower) :=
          mul_le_mul_of_nonneg_left hr hexp
      _ = geometry.constant * ((P.referenceLog j u - P.referenceLog i u) *
            (1 + Real.log (P.referenceLog j u - P.referenceLog i u)) ^ geometry.polylogPower *
            Real.exp (P.referenceLog i u - P.referenceLog j u)) := by
          rw [← neg_sub (P.referenceLog j u) (P.referenceLog i u)]
          ring

private theorem ec_rate_over_log_sq_tendsto (geometry : AngularGeometry P) (sign : Bool)
    (j : Fin m) :
    Tendsto (fun u => P.rate j u / (P.referenceLog j u - 1) ^ 2) atTop (𝓝 0) := by
  have hcomp := (ec_log_poly_over_tendsto geometry.polylogPower).comp (geometry.reference_diverges j)
  have haux : Tendsto (fun u => geometry.constant * 4 *
      ((1 + Real.log (P.referenceLog j u)) ^ geometry.polylogPower / P.referenceLog j u))
      atTop (𝓝 0) := by
    have h := hcomp.const_mul (geometry.constant * 4)
    simpa [mul_zero] using h
  refine squeeze_zero' ?_ ?_ haux
  · filter_upwards [(geometry.reference_diverges j).eventually_gt_atTop 2,
        eventually_gt_atTop geometry.commonStart] with u hf hu
    have hstart : (geometry.room sign j).start < u := by
      rwa [geometry.common_start sign j]
    have hrate := (geometry.rates_positive sign j u hstart).le
    have hden : 0 < (P.referenceLog j u - 1) ^ 2 := pow_pos (by linarith) 2
    exact div_nonneg hrate hden.le
  · filter_upwards [(geometry.reference_diverges j).eventually_gt_atTop 2,
        eventually_gt_atTop geometry.commonStart] with u hf hu
    have hstart : (geometry.room sign j).start < u := by
      rwa [geometry.common_start sign j]
    have hr := (geometry.real_rate_bounds sign j j u hstart).2
    have hhalf : P.referenceLog j u / 2 ≤ P.referenceLog j u - 1 := by linarith
    have hden : (P.referenceLog j u / 2) ^ 2 ≤ (P.referenceLog j u - 1) ^ 2 :=
      pow_le_pow_left₀ (by linarith) hhalf 2
    have hposf : 0 < P.referenceLog j u := by linarith
    have hrate0 := (geometry.rates_positive sign j u hstart).le
    have hdiv : P.rate j u / (P.referenceLog j u - 1) ^ 2 ≤
        P.rate j u / (P.referenceLog j u / 2) ^ 2 := by
      exact div_le_div_of_nonneg_left hrate0 (by positivity) hden
    have hsq : (P.referenceLog j u / 2) ^ 2 = (P.referenceLog j u) ^ 2 / 4 := by ring
    calc P.rate j u / (P.referenceLog j u - 1) ^ 2
        ≤ P.rate j u / (P.referenceLog j u / 2) ^ 2 := hdiv
      _ = P.rate j u * 4 / (P.referenceLog j u) ^ 2 := by rw [hsq]; field_simp
      _ ≤ (geometry.constant * P.referenceLog j u *
            (1 + Real.log (P.referenceLog j u)) ^ geometry.polylogPower) * 4 /
            (P.referenceLog j u) ^ 2 := by
          gcongr
      _ = geometry.constant * 4 *
            ((1 + Real.log (P.referenceLog j u)) ^ geometry.polylogPower /
              P.referenceLog j u) := by field_simp

private theorem ec_side_barrier_re_le (geometry : AngularGeometry P) (sign : Bool) (j : Fin m)
    {u : ℝ} (hu : (geometry.room sign j).start < u) :
    |((geometry.determination sign j).barrier j geometry.sideWeight geometry.sidePower
        (atHeight sign u ((geometry.room sign j).side u))).re| ≤ geometry.error.value u := by
  have hgeometry := (Complex.abs_re_le_norm _).trans
    (geometry.side_approximation sign j (atHeight sign u ((geometry.room sign j).side u))
      (ec_side_height_mem_band _ hu))
  have hzero := geometry.side_equation sign j u hu
  simp only [Complex.sub_re, hzero, zero_sub, abs_neg] at hgeometry
  simpa [ec_atHeight_re] using hgeometry

private theorem ec_later_gap_sum_tendsto (geometry : AngularGeometry P) (sign : Bool) (j : Fin m) :
    Tendsto (fun u => ∑ i ∈ Finset.univ.filter (fun i : Fin m => j < i),
      Real.exp (-(P.referenceLog j u - P.referenceLog i u)) *
        (P.rate j u - P.rate i u)) atTop (𝓝 0) := by
  simpa [Finset.sum_const_zero] using
    tendsto_finsetSum (Finset.univ.filter (fun i : Fin m => j < i))
      (fun i hi => ec_gap_rate_exp_neg_tendsto geometry sign
        (by simpa [Finset.mem_filter] using hi))

private theorem ec_own_scale_re_ge (geometry : AngularGeometry P) (sign : Bool) (j : Fin m)
    {u : ℝ} (hu : (geometry.room sign j).start < u) (herr : geometry.error.value u ≤ 1) :
    Real.exp (P.referenceLog j u - 1) *
        Real.cos (ecPhase geometry sign j j u ((geometry.room sign j).side u)) ≤
      ((geometry.determination sign j).scale j
        (atHeight sign u ((geometry.room sign j).side u))).re := by
  set z := atHeight sign u ((geometry.room sign j).side u)
  have hz : z ∈ (geometry.room sign j).domain := ec_side_height_mem_band _ hu
  set logj := (geometry.determination sign j).logarithm j z
  have hreal := geometry.angular_real sign j j z le_rfl hz
  rw [ec_atHeight_re] at hreal
  have hre : P.referenceLog j u - 1 ≤ logj.re := by
    linarith [(abs_le.mp hreal).1, herr]
  have hη : 0 ≤ Real.cos (ecPhase geometry sign j j u ((geometry.room sign j).side u)) :=
    (ec_cos_phase_pos geometry hz le_rfl).le
  have hscale : ((geometry.determination sign j).scale j z).re =
      Real.exp logj.re * Real.cos logj.im := by
    simp [BandDetermination.scale, Complex.exp_re, logj]
  have hcos : Real.cos logj.im =
      Real.cos (ecPhase geometry sign j j u ((geometry.room sign j).side u)) := by
    simpa [ecPhase, logj, z] using
      (ec_cos_phase geometry sign j j u ((geometry.room sign j).side u)).symm
  rw [hscale, hcos]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hre) hη

private theorem ec_side_div_le (geometry : AngularGeometry P) (sign : Bool) (j : Fin m)
    {u : ℝ} (hu : (geometry.room sign j).start < u)
    (herr : geometry.error.value u ≤ 1) (hf : 2 < P.referenceLog j u) :
    ‖(geometry.determination sign j).scale j (atHeight sign u ((geometry.room sign j).side u)) /
        Complex.exp ((geometry.sidePower : ℂ) * Complex.log
          ((geometry.determination sign j).logarithm j
            (atHeight sign u ((geometry.room sign j).side u))))‖ ≤
      Real.exp (P.referenceLog j u + 1) / (P.referenceLog j u - 1) ^ 2 := by
  set z := atHeight sign u ((geometry.room sign j).side u)
  have hz : z ∈ (geometry.room sign j).domain := ec_side_height_mem_band _ hu
  set logj := (geometry.determination sign j).logarithm j z
  have hreal := geometry.angular_real sign j j z le_rfl hz
  rw [ec_atHeight_re] at hreal
  have hre_low : P.referenceLog j u - 1 ≤ logj.re := by
    linarith [(abs_le.mp hreal).1, herr]
  have hre_high : logj.re ≤ P.referenceLog j u + 1 := by
    linarith [(abs_le.mp hreal).2, herr]
  have hnorm_ge : P.referenceLog j u - 1 ≤ ‖logj‖ := by
    have habs : |logj.re| ≤ ‖logj‖ := Complex.abs_re_le_norm logj
    have hre0 : 0 ≤ logj.re := by linarith
    rw [abs_of_nonneg hre0] at habs
    exact habs.trans' hre_low
  have hbase : (1 : ℝ) ≤ P.referenceLog j u - 1 := by linarith
  have hpos : 0 < ‖logj‖ := by linarith
  have hw : ((geometry.sidePower : ℂ) * Complex.log logj).re =
      geometry.sidePower * Real.log ‖logj‖ := by
    rw [Complex.mul_re, Complex.log_re]
    simp [Complex.ofReal_re, Complex.ofReal_im]
  have hden : ‖Complex.exp ((geometry.sidePower : ℂ) * Complex.log logj)‖ =
      ‖logj‖ ^ geometry.sidePower := by
    rw [Complex.norm_exp, hw, mul_comm, ← Real.rpow_def_of_pos hpos]
  have hnum : ‖(geometry.determination sign j).scale j z‖ = Real.exp logj.re := by
    simp [BandDetermination.scale, Complex.norm_exp, logj]
  rw [norm_div, hnum, hden]
  have hexp : Real.exp logj.re ≤ Real.exp (P.referenceLog j u + 1) :=
    Real.exp_le_exp.mpr hre_high
  have hpow : (P.referenceLog j u - 1) ^ geometry.sidePower ≤ ‖logj‖ ^ geometry.sidePower :=
    Real.rpow_le_rpow (by linarith) hnorm_ge (by linarith [geometry.sidePower_lower])
  have hsq : (P.referenceLog j u - 1) ^ 2 ≤
      (P.referenceLog j u - 1) ^ geometry.sidePower := by
    rw [← Real.rpow_natCast (P.referenceLog j u - 1) 2]
    exact Real.rpow_le_rpow_of_exponent_le hbase geometry.sidePower_lower
  have hchain : (P.referenceLog j u - 1) ^ 2 ≤ ‖logj‖ ^ geometry.sidePower := hsq.trans hpow
  have hden_pos : 0 < (P.referenceLog j u - 1) ^ 2 := pow_pos (by linarith) 2
  have h1 : Real.exp logj.re / ‖logj‖ ^ geometry.sidePower ≤
      Real.exp (P.referenceLog j u + 1) / ‖logj‖ ^ geometry.sidePower :=
    div_le_div_of_nonneg_right hexp (by positivity)
  have h2 : Real.exp (P.referenceLog j u + 1) / ‖logj‖ ^ geometry.sidePower ≤
      Real.exp (P.referenceLog j u + 1) / (P.referenceLog j u - 1) ^ 2 :=
    div_le_div_of_nonneg_left (Real.exp_pos _).le hden_pos hchain
  exact h1.trans h2

private theorem ec_later_scale_re_le (geometry : AngularGeometry P) (sign : Bool)
    {j i : Fin m} (hi : j < i) {u : ℝ}
    (hu : (geometry.room sign j).start < u) (herr : geometry.error.value u ≤ 1) :
    |((geometry.determination sign j).scale i
        (atHeight sign u ((geometry.room sign j).side u))).re| ≤
      Real.exp (P.referenceLog j u + 1) *
        (Real.cos (ecPhase geometry sign j j u ((geometry.room sign j).side u)) *
            Real.exp (-(P.referenceLog j u - P.referenceLog i u)) +
          (2 * geometry.constant / P.rate j u) *
            (Real.exp (-(P.referenceLog j u - P.referenceLog i u)) *
              (P.rate j u - P.rate i u))) := by
  set z := atHeight sign u ((geometry.room sign j).side u)
  have hz : z ∈ (geometry.room sign j).domain := ec_side_height_mem_band _ hu
  set η := Real.cos (ecPhase geometry sign j j u ((geometry.room sign j).side u))
  have hη : 0 < η := by simpa [η] using ec_cos_phase_pos geometry hz le_rfl
  set logj := (geometry.determination sign j).logarithm j z
  set logi := (geometry.determination sign j).logarithm i z
  set gap := P.referenceLog j u - P.referenceLog i u
  set Δ := P.rate j u - P.rate i u
  have hreal := geometry.angular_real sign j i z (le_of_lt hi) hz
  rw [ec_atHeight_re] at hreal
  have hre : logi.re ≤ P.referenceLog i u + 1 := by
    linarith [(abs_le.mp hreal).2, herr]
  have hΔ : 0 < Δ := by
    have horder := geometry.real_rate_order sign j j i u hu hi
    simpa [Δ] using horder
  have hΛ : 0 < P.rate j u := geometry.rates_positive sign j u hu
  have hgap := geometry.angular_gap sign j j i z le_rfl hi hz
  rw [ec_atHeight_re] at hgap
  have hwidth := geometry.angular_width sign j z hz
  rw [ec_atHeight_re] at hwidth
  have him : |logj.im - logi.im| ≤ (1 + geometry.error.value u) * |z.im| * Δ := by
    have hsub : |(logj - logi).im - z.im * Δ| ≤ geometry.error.value u * |z.im| * Δ := by
      simpa [logj, logi, Δ, Complex.sub_im] using hgap
    have htri : |(logj - logi).im| ≤ |(logj - logi).im - z.im * Δ| + |z.im * Δ| := by
      have h := abs_add_le ((logj - logi).im - z.im * Δ) (z.im * Δ)
      simpa [sub_add_cancel] using h
    have habs : |z.im * Δ| = |z.im| * Δ := by rw [abs_mul, abs_of_pos hΔ]
    calc |logj.im - logi.im|
        = |(logj - logi).im| := by rw [Complex.sub_im]
      _ ≤ |(logj - logi).im - z.im * Δ| + |z.im * Δ| := htri
      _ ≤ geometry.error.value u * |z.im| * Δ + |z.im| * Δ := by
          rw [habs]; exact add_le_add hsub le_rfl
      _ = (1 + geometry.error.value u) * |z.im| * Δ := by ring
  have him2 : |logj.im - logi.im| ≤ 2 * geometry.constant * Δ / P.rate j u := by
    have hcoeff : 1 + geometry.error.value u ≤ 2 := by linarith
    have hleft : (1 + geometry.error.value u) * |z.im| ≤ 2 * |z.im| :=
      mul_le_mul_of_nonneg_right hcoeff (abs_nonneg _)
    have h1 : |logj.im - logi.im| ≤ 2 * |z.im| * Δ := by
      calc |logj.im - logi.im|
          ≤ (1 + geometry.error.value u) * |z.im| * Δ := him
        _ ≤ 2 * |z.im| * Δ := mul_le_mul_of_nonneg_right hleft hΔ.le
    have h2 : 2 * |z.im| * Δ ≤ 2 * (geometry.constant / P.rate j u) * Δ := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hwidth (by norm_num)) hΔ.le
    have h3 : 2 * (geometry.constant / P.rate j u) * Δ =
        2 * geometry.constant * Δ / P.rate j u := by field_simp [hΛ.ne']
    exact h1.trans (h2.trans_eq h3)
  have hcosj : Real.cos logj.im = η := by
    simpa [η, ecPhase, logj, z] using
      (ec_cos_phase geometry sign j j u ((geometry.room sign j).side u)).symm
  have hcos : |Real.cos logi.im| ≤ η + |logj.im - logi.im| := by
    calc |Real.cos logi.im|
        = |Real.cos logi.im - Real.cos logj.im + Real.cos logj.im| := by rw [sub_add_cancel]
      _ ≤ |Real.cos logi.im - Real.cos logj.im| + |Real.cos logj.im| := abs_add_le _ _
      _ ≤ |logi.im - logj.im| + |Real.cos logj.im| :=
          add_le_add (Real.abs_cos_sub_cos_le _ _) le_rfl
      _ = η + |logj.im - logi.im| := by rw [abs_sub_comm, hcosj, abs_of_pos hη, add_comm]
  have hscale : ((geometry.determination sign j).scale i z).re =
      Real.exp logi.re * Real.cos logi.im := by
    simp [BandDetermination.scale, Complex.exp_re, logi]
  have habs_scale : |((geometry.determination sign j).scale i z).re| =
      Real.exp logi.re * |Real.cos logi.im| := by
    rw [hscale, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hcos2 : |Real.cos logi.im| ≤ η + 2 * geometry.constant * Δ / P.rate j u := by
    linarith [hcos, him2]
  have hmul' : |((geometry.determination sign j).scale i z).re| ≤
      Real.exp (P.referenceLog i u + 1) * (η + 2 * geometry.constant * Δ / P.rate j u) := by
    rw [habs_scale]
    exact mul_le_mul (Real.exp_le_exp.mpr hre) hcos2 (abs_nonneg _) (Real.exp_pos _).le
  have hsplit : Real.exp (P.referenceLog i u + 1) =
      Real.exp (P.referenceLog j u + 1) *
        Real.exp (-(P.referenceLog j u - P.referenceLog i u)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hdist : Real.exp (P.referenceLog i u + 1) *
      (η + 2 * geometry.constant * Δ / P.rate j u) =
      Real.exp (P.referenceLog j u + 1) *
        (η * Real.exp (-(P.referenceLog j u - P.referenceLog i u)) +
          (2 * geometry.constant / P.rate j u) *
            (Real.exp (-(P.referenceLog j u - P.referenceLog i u)) * Δ)) := by
    rw [hsplit]
    field_simp [hΛ.ne']
  have hgoal : |((geometry.determination sign j).scale i z).re| ≤
      Real.exp (P.referenceLog j u + 1) *
        (η * Real.exp (-gap) + (2 * geometry.constant / P.rate j u) * (Real.exp (-gap) * Δ)) :=
    hmul'.trans_eq hdist
  simpa [η, gap, Δ, z] using hgoal

private theorem ec_later_exp_neg_sum_tendsto (geometry : AngularGeometry P) (j : Fin m) :
    Tendsto (fun u => ∑ i ∈ Finset.univ.filter (fun i : Fin m => j < i),
      Real.exp (-(P.referenceLog j u - P.referenceLog i u))) atTop (𝓝 0) := by
  have hsum := tendsto_finsetSum (Finset.univ.filter (fun i : Fin m => j < i))
    (fun i hi => by
      have hij : j < i := by
        rw [Finset.mem_filter] at hi
        exact hi.2
      simpa [Function.comp_apply] using
        (Real.tendsto_exp_neg_atTop_nhds_zero.comp (geometry.gap_diverges j i hij)))
  simpa [Finset.sum_const_zero] using hsum

private theorem ec_later_abs_scale_sum_le (geometry : AngularGeometry P) (sign : Bool)
    (j : Fin m) {u : ℝ} (hu : (geometry.room sign j).start < u)
    (herr : geometry.error.value u ≤ 1) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin m => j < i),
        |((geometry.determination sign j).scale i
            (atHeight sign u ((geometry.room sign j).side u))).re| ≤
      Real.exp (P.referenceLog j u + 1) *
        (Real.cos (ecPhase geometry sign j j u ((geometry.room sign j).side u)) *
            ∑ i ∈ Finset.univ.filter (fun i : Fin m => j < i),
              Real.exp (-(P.referenceLog j u - P.referenceLog i u)) +
          (2 * geometry.constant / P.rate j u) *
            ∑ i ∈ Finset.univ.filter (fun i : Fin m => j < i),
              Real.exp (-(P.referenceLog j u - P.referenceLog i u)) *
                (P.rate j u - P.rate i u)) := by
  set s := Finset.univ.filter (fun i : Fin m => j < i)
  set η := Real.cos (ecPhase geometry sign j j u ((geometry.room sign j).side u))
  set z := atHeight sign u ((geometry.room sign j).side u)
  have hterm : ∀ i ∈ s, |((geometry.determination sign j).scale i z).re| ≤
      Real.exp (P.referenceLog j u + 1) *
        (η * Real.exp (-(P.referenceLog j u - P.referenceLog i u)) +
          (2 * geometry.constant / P.rate j u) *
            (Real.exp (-(P.referenceLog j u - P.referenceLog i u)) *
              (P.rate j u - P.rate i u))) := by
    intro i hi
    have hi' : j < i := by simpa [s, Finset.mem_filter] using hi
    simpa [η, z] using ec_later_scale_re_le geometry sign hi' hu herr
  have hsum := Finset.sum_le_sum hterm
  rw [show ∑ i ∈ s, Real.exp (P.referenceLog j u + 1) *
        (η * Real.exp (-(P.referenceLog j u - P.referenceLog i u)) +
          (2 * geometry.constant / P.rate j u) *
            (Real.exp (-(P.referenceLog j u - P.referenceLog i u)) *
              (P.rate j u - P.rate i u))) =
      Real.exp (P.referenceLog j u + 1) *
        ∑ i ∈ s, (η * Real.exp (-(P.referenceLog j u - P.referenceLog i u)) +
          (2 * geometry.constant / P.rate j u) *
            (Real.exp (-(P.referenceLog j u - P.referenceLog i u)) *
              (P.rate j u - P.rate i u))) from (Finset.mul_sum _ _ _).symm] at hsum
  rw [show ∑ i ∈ s, (η * Real.exp (-(P.referenceLog j u - P.referenceLog i u)) +
        (2 * geometry.constant / P.rate j u) *
          (Real.exp (-(P.referenceLog j u - P.referenceLog i u)) *
            (P.rate j u - P.rate i u))) =
      η * ∑ i ∈ s, Real.exp (-(P.referenceLog j u - P.referenceLog i u)) +
        (2 * geometry.constant / P.rate j u) *
          ∑ i ∈ s, Real.exp (-(P.referenceLog j u - P.referenceLog i u)) *
            (P.rate j u - P.rate i u) from ?eq] at hsum
  · simpa [s, η, z] using hsum
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

/-- At the outer side, `Λ cos(phase)` is controlled by the vanishing barrier error. -/
private theorem ec_side_rate_cos_le (geometry : AngularGeometry P) (sign : Bool) (j : Fin m)
    {u : ℝ} (hu : (geometry.room sign j).start < u)
    (herr : geometry.error.value u ≤ 1) (hf : 2 < P.referenceLog j u)
    (hσle : (∑ i ∈ Finset.univ.filter (fun i : Fin m => j < i),
        Real.exp (-(P.referenceLog j u - P.referenceLog i u))) ≤
      Real.exp (-2) / (2 * geometry.sideWeight)) :
    P.rate j u *
        Real.cos (ecPhase geometry sign j j u ((geometry.room sign j).side u)) ≤
      2 * Real.exp 1 * (
        P.rate j u * geometry.error.value u * Real.exp (-P.referenceLog j u) +
        2 * geometry.sideWeight * geometry.constant * Real.exp 1 *
          (∑ i ∈ Finset.univ.filter (fun i : Fin m => j < i),
            Real.exp (-(P.referenceLog j u - P.referenceLog i u)) *
              (P.rate j u - P.rate i u)) +
        P.rate j u * Real.exp 1 / (P.referenceLog j u - 1) ^ 2) := by
  set Λ := P.rate j u
  set L := P.referenceLog j u
  set η := Real.cos (ecPhase geometry sign j j u ((geometry.room sign j).side u))
  set E := geometry.error.value u
  set A := geometry.sideWeight
  set Cg := geometry.constant
  set s := Finset.univ.filter (fun i : Fin m => j < i)
  set σ := ∑ i ∈ s, Real.exp (-(L - P.referenceLog i u))
  set τ := ∑ i ∈ s, Real.exp (-(L - P.referenceLog i u)) * (Λ - P.rate i u)
  set z := atHeight sign u ((geometry.room sign j).side u)
  have hΛ : 0 < Λ := geometry.rates_positive sign j u hu
  have hA : 0 < A := geometry.sideWeight_positive
  have hown := ec_own_scale_re_ge geometry sign j hu herr
  have hdiv := ec_side_div_le geometry sign j hu herr hf
  have hbarr := ec_side_barrier_re_le geometry sign j hu
  have hsum := ec_later_abs_scale_sum_le geometry sign j hu herr
  have hscale_id : ((geometry.determination sign j).barrier j A geometry.sidePower z).re =
      ((geometry.determination sign j).scale j z).re -
        A * ∑ i ∈ s, ((geometry.determination sign j).scale i z).re -
        ((geometry.determination sign j).scale j z /
          Complex.exp ((geometry.sidePower : ℂ) *
            Complex.log ((geometry.determination sign j).logarithm j z))).re := by
    simp [s, BandDetermination.barrier, Complex.sub_re, Complex.re_ofReal_mul, Complex.re_sum]
  have hre_le : ((geometry.determination sign j).scale j z).re ≤
      E + A * ∑ i ∈ s, |((geometry.determination sign j).scale i z).re| +
        ‖(geometry.determination sign j).scale j z /
          Complex.exp ((geometry.sidePower : ℂ) *
            Complex.log ((geometry.determination sign j).logarithm j z))‖ := by
    have hsum_re : ∑ i ∈ s, ((geometry.determination sign j).scale i z).re ≤
        ∑ i ∈ s, |((geometry.determination sign j).scale i z).re| :=
      Finset.sum_le_sum fun _ _ => le_abs_self _
    have hmul := mul_le_mul_of_nonneg_left hsum_re hA.le
    have hdiv_re : ((geometry.determination sign j).scale j z /
          Complex.exp ((geometry.sidePower : ℂ) *
            Complex.log ((geometry.determination sign j).logarithm j z))).re ≤
        ‖(geometry.determination sign j).scale j z /
          Complex.exp ((geometry.sidePower : ℂ) *
            Complex.log ((geometry.determination sign j).logarithm j z))‖ :=
      le_trans (le_abs_self _) (Complex.abs_re_le_norm _)
    have hbar_le : ((geometry.determination sign j).barrier j A geometry.sidePower z).re ≤ E :=
      le_trans (le_abs_self _) (by simpa [z, E] using hbarr)
    linarith [hscale_id]
  have hsum' : ∑ i ∈ s, |((geometry.determination sign j).scale i z).re| ≤
      Real.exp (L + 1) * (η * σ + (2 * Cg / Λ) * τ) := by
    simpa [s, η, z, L, Λ, σ, τ, Cg] using hsum
  have hdiv' : ‖(geometry.determination sign j).scale j z /
      Complex.exp ((geometry.sidePower : ℂ) *
        Complex.log ((geometry.determination sign j).logarithm j z))‖ ≤
      Real.exp (L + 1) / (L - 1) ^ 2 := by
    simpa [z, L] using hdiv
  have hown' : Real.exp (L - 1) * η ≤ ((geometry.determination sign j).scale j z).re := by
    simpa [z, L, η] using hown
  have hupper : Real.exp (L - 1) * η ≤
      E + A * Real.exp (L + 1) * (η * σ + (2 * Cg / Λ) * τ) +
        Real.exp (L + 1) / (L - 1) ^ 2 := by
    have hcomb : E + A * ∑ i ∈ s, |((geometry.determination sign j).scale i z).re| +
        ‖(geometry.determination sign j).scale j z /
          Complex.exp ((geometry.sidePower : ℂ) *
            Complex.log ((geometry.determination sign j).logarithm j z))‖ ≤
        E + A * (Real.exp (L + 1) * (η * σ + (2 * Cg / Λ) * τ)) +
          Real.exp (L + 1) / (L - 1) ^ 2 := by
      exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hsum' hA.le)) hdiv'
    have hassoc : A * (Real.exp (L + 1) * (η * σ + (2 * Cg / Λ) * τ)) =
        A * Real.exp (L + 1) * (η * σ + (2 * Cg / Λ) * τ) := by ring
    linarith [hown', hre_le]
  set D := Real.exp (-1) - A * Real.exp 1 * σ
  have hDlow : Real.exp (-1) / 2 ≤ D := by
    have hσ : σ ≤ Real.exp (-2) / (2 * A) := by simpa [σ, s, L] using hσle
    have hprod : A * Real.exp 1 * σ ≤ Real.exp (-1) / 2 := by
      calc A * Real.exp 1 * σ
          ≤ A * Real.exp 1 * (Real.exp (-2) / (2 * A)) :=
            mul_le_mul_of_nonneg_left hσ (mul_nonneg hA.le (Real.exp_pos _).le)
        _ = Real.exp 1 * Real.exp (-2) / 2 := by field_simp [hA.ne']
        _ = Real.exp (-1) / 2 := by rw [← Real.exp_add]; ring_nf
    dsimp [D]
    linarith
  have hDpos : 0 < D := by
    exact (by positivity : (0 : ℝ) < Real.exp (-1) / 2).trans_le hDlow
  have hfactor : Real.exp (L - 1) - A * Real.exp (L + 1) * σ = Real.exp L * D := by
    have hsub : Real.exp (L - 1) = Real.exp L * Real.exp (-1) := by
      rw [sub_eq_add_neg, Real.exp_add]
    have hadd : Real.exp (L + 1) = Real.exp L * Real.exp 1 := by
      rw [← Real.exp_add]
    rw [hsub, hadd]; ring
  have hmove : η * Real.exp L * D ≤
      E + A * Real.exp (L + 1) * ((2 * Cg / Λ) * τ) + Real.exp (L + 1) / (L - 1) ^ 2 := by
    have hsplit : A * Real.exp (L + 1) * (η * σ + (2 * Cg / Λ) * τ) =
        A * Real.exp (L + 1) * η * σ + A * Real.exp (L + 1) * ((2 * Cg / Λ) * τ) := by ring
    have hsub : Real.exp (L - 1) * η - A * Real.exp (L + 1) * η * σ ≤
        E + A * Real.exp (L + 1) * ((2 * Cg / Λ) * τ) +
          Real.exp (L + 1) / (L - 1) ^ 2 := by
      rw [hsplit] at hupper
      linarith
    have hleft : Real.exp (L - 1) * η - A * Real.exp (L + 1) * η * σ =
        η * Real.exp L * D := by
      calc Real.exp (L - 1) * η - A * Real.exp (L + 1) * η * σ
          = η * (Real.exp (L - 1) - A * Real.exp (L + 1) * σ) := by ring
        _ = η * (Real.exp L * D) := by rw [hfactor]
        _ = η * Real.exp L * D := by ring
    linarith
  have hexp : Real.exp (L + 1) * Real.exp (-L) = Real.exp 1 := by
    rw [← Real.exp_add]; ring_nf
  have ht : Λ * η * D ≤
      Λ * E * Real.exp (-L) + 2 * A * Cg * Real.exp 1 * τ +
        Λ * Real.exp 1 / (L - 1) ^ 2 := by
    have hpos : 0 ≤ Λ * Real.exp (-L) := mul_nonneg hΛ.le (Real.exp_pos _).le
    have hmul := mul_le_mul_of_nonneg_left hmove hpos
    have hleft : Λ * Real.exp (-L) * (η * Real.exp L * D) = Λ * η * D := by
      calc Λ * Real.exp (-L) * (η * Real.exp L * D)
          = Λ * η * D * (Real.exp (-L) * Real.exp L) := by ring
        _ = Λ * η * D := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    have hsecond : Λ * Real.exp (-L) * (A * Real.exp (L + 1) * ((2 * Cg / Λ) * τ)) =
        2 * A * Cg * Real.exp 1 * τ := by
      have hstep : Λ * Real.exp (-L) * (A * Real.exp (L + 1) * ((2 * Cg / Λ) * τ)) =
          Real.exp (-L) * A * Real.exp (L + 1) * (2 * Cg * τ) := by
        field_simp [hΛ.ne']
      calc Λ * Real.exp (-L) * (A * Real.exp (L + 1) * ((2 * Cg / Λ) * τ))
          = Real.exp (-L) * A * Real.exp (L + 1) * (2 * Cg * τ) := hstep
        _ = 2 * A * Cg * τ * (Real.exp (-L) * Real.exp (L + 1)) := by ring
        _ = 2 * A * Cg * τ * Real.exp 1 := by
            rw [mul_comm (Real.exp (-L)) (Real.exp (L + 1)), hexp]
        _ = 2 * A * Cg * Real.exp 1 * τ := by ring
    have hthird : Λ * Real.exp (-L) * (Real.exp (L + 1) / (L - 1) ^ 2) =
        Λ * Real.exp 1 / (L - 1) ^ 2 := by
      calc Λ * Real.exp (-L) * (Real.exp (L + 1) / (L - 1) ^ 2)
          = Λ * (Real.exp (-L) * Real.exp (L + 1)) / (L - 1) ^ 2 := by ring
        _ = Λ * Real.exp 1 / (L - 1) ^ 2 := by
            rw [mul_comm (Real.exp (-L)) (Real.exp (L + 1)), hexp]
    have hboundeq : Λ * Real.exp (-L) *
          (E + A * Real.exp (L + 1) * ((2 * Cg / Λ) * τ) +
            Real.exp (L + 1) / (L - 1) ^ 2) =
        Λ * E * Real.exp (-L) + 2 * A * Cg * Real.exp 1 * τ +
          Λ * Real.exp 1 / (L - 1) ^ 2 := by
      have hE : Λ * Real.exp (-L) * E = Λ * E * Real.exp (-L) := by ring
      calc Λ * Real.exp (-L) *
            (E + A * Real.exp (L + 1) * ((2 * Cg / Λ) * τ) +
              Real.exp (L + 1) / (L - 1) ^ 2)
          = Λ * Real.exp (-L) * E +
              Λ * Real.exp (-L) * (A * Real.exp (L + 1) * ((2 * Cg / Λ) * τ)) +
              Λ * Real.exp (-L) * (Real.exp (L + 1) / (L - 1) ^ 2) := by ring
        _ = Λ * E * Real.exp (-L) + 2 * A * Cg * Real.exp 1 * τ +
              Λ * Real.exp 1 / (L - 1) ^ 2 := by rw [hE, hsecond, hthird]
    exact hleft.symm.trans_le (hmul.trans_eq hboundeq)
  have hinv : (1 : ℝ) / D ≤ 2 * Real.exp 1 := by
    rw [div_le_iff₀ hDpos]
    have hbase : (1 : ℝ) = 2 * Real.exp 1 * (Real.exp (-1) / 2) := by
      rw [Real.exp_neg]; field_simp
    have hmul := mul_le_mul_of_nonneg_left hDlow
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (Real.exp_pos (1 : ℝ)).le)
    rw [← hbase] at hmul
    exact hmul
  have hτ : 0 ≤ τ := by
    refine Finset.sum_nonneg fun i hi => ?_
    have hi' : j < i := by simpa [s, Finset.mem_filter] using hi
    have hΔ : 0 ≤ Λ - P.rate i u := by
      have horder := geometry.real_rate_order sign j j i u hu hi'
      simpa [Λ, sub_nonneg] using horder.le
    exact mul_nonneg (Real.exp_pos (-(L - P.referenceLog i u))).le hΔ
  have hnn : 0 ≤ Λ * E * Real.exp (-L) + 2 * A * Cg * Real.exp 1 * τ +
      Λ * Real.exp 1 / (L - 1) ^ 2 := by
    have hden : 0 < (L - 1) ^ 2 := by
      have : 0 < L - 1 := by linarith [hf]
      positivity
    have ht1 : 0 ≤ Λ * E * Real.exp (-L) := by
      exact mul_nonneg (mul_nonneg hΛ.le (geometry.error.nonnegative u)) (Real.exp_pos _).le
    have ht2 : 0 ≤ 2 * A * Cg * Real.exp 1 * τ :=
      mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (geometry.constant_positive.le))
        (Real.exp_pos _).le) hτ
    have ht3 : 0 ≤ Λ * Real.exp 1 / (L - 1) ^ 2 :=
      div_nonneg (mul_nonneg hΛ.le (Real.exp_pos _).le) hden.le
    linarith
  have hdivle : (Λ * η * D) / D ≤
      (Λ * E * Real.exp (-L) + 2 * A * Cg * Real.exp 1 * τ +
        Λ * Real.exp 1 / (L - 1) ^ 2) / D :=
    div_le_div_of_nonneg_right ht hDpos.le
  calc Λ * η
      = (Λ * η * D) / D := by field_simp [hDpos.ne']
    _ ≤ (Λ * E * Real.exp (-L) + 2 * A * Cg * Real.exp 1 * τ +
          Λ * Real.exp 1 / (L - 1) ^ 2) / D := hdivle
    _ = (Λ * E * Real.exp (-L) + 2 * A * Cg * Real.exp 1 * τ +
          Λ * Real.exp 1 / (L - 1) ^ 2) * (1 / D) := by ring
    _ ≤ (Λ * E * Real.exp (-L) + 2 * A * Cg * Real.exp 1 * τ +
          Λ * Real.exp 1 / (L - 1) ^ 2) * (2 * Real.exp 1) :=
        mul_le_mul_of_nonneg_left hinv hnn
    _ = 2 * Real.exp 1 * (Λ * E * Real.exp (-L) +
          2 * A * Cg * Real.exp 1 * τ + Λ * Real.exp 1 / (L - 1) ^ 2) := by ring

private theorem ec_side_rate_cos_tendsto (geometry : AngularGeometry P) (sign : Bool) (j : Fin m) :
    Tendsto (fun u => P.rate j u *
      Real.cos (ecPhase geometry sign j j u ((geometry.room sign j).side u))) atTop (𝓝 0) := by
  set bound : ℝ → ℝ := fun u =>
    2 * Real.exp 1 * (
      P.rate j u * geometry.error.value u * Real.exp (-P.referenceLog j u) +
      2 * geometry.sideWeight * geometry.constant * Real.exp 1 *
        (∑ i ∈ Finset.univ.filter (fun i : Fin m => j < i),
          Real.exp (-(P.referenceLog j u - P.referenceLog i u)) *
            (P.rate j u - P.rate i u)) +
      P.rate j u * Real.exp 1 / (P.referenceLog j u - 1) ^ 2)
  have h1 : Tendsto (fun u => P.rate j u * Real.exp (-P.referenceLog j u) *
      geometry.error.value u) atTop (𝓝 0) := by
    simpa [mul_zero] using
      ((ec_rate_exp_neg_tendsto geometry sign j).mul geometry.error.tends_zero)
  have h2 : Tendsto (fun u => 2 * geometry.sideWeight * geometry.constant * Real.exp 1 *
      (∑ i ∈ Finset.univ.filter (fun i : Fin m => j < i),
        Real.exp (-(P.referenceLog j u - P.referenceLog i u)) *
          (P.rate j u - P.rate i u))) atTop (𝓝 0) := by
    simpa [mul_zero] using
      (ec_later_gap_sum_tendsto geometry sign j).const_mul
        (2 * geometry.sideWeight * geometry.constant * Real.exp 1)
  have h3 : Tendsto (fun u => Real.exp 1 * (P.rate j u / (P.referenceLog j u - 1) ^ 2))
      atTop (𝓝 0) := by
    simpa [mul_zero] using
      ((ec_rate_over_log_sq_tendsto geometry sign j).const_mul (Real.exp 1))
  have hbound : Tendsto bound atTop (𝓝 0) := by
    have hraw := ((h1.add h2).add h3).const_mul (2 * Real.exp 1)
    have hzero : Tendsto (fun u => 2 * Real.exp 1 *
        (P.rate j u * Real.exp (-P.referenceLog j u) * geometry.error.value u +
          2 * geometry.sideWeight * geometry.constant * Real.exp 1 *
            (∑ i ∈ Finset.univ.filter (fun i : Fin m => j < i),
              Real.exp (-(P.referenceLog j u - P.referenceLog i u)) *
                (P.rate j u - P.rate i u)) +
          Real.exp 1 * (P.rate j u / (P.referenceLog j u - 1) ^ 2))) atTop (𝓝 0) := by
      simpa [mul_zero] using hraw
    refine hzero.congr fun u => ?_
    simp only [bound]
    ring
  refine squeeze_zero' ?_ ?_ hbound
  · filter_upwards [eventually_gt_atTop geometry.commonStart] with u hu
    have hstart : (geometry.room sign j).start < u := by rwa [geometry.common_start]
    exact mul_nonneg (geometry.rates_positive sign j u hstart).le
      (ec_cos_phase_pos geometry (ec_side_height_mem_band _ hstart) le_rfl).le
  · filter_upwards [eventually_gt_atTop geometry.commonStart,
        geometry.error.tends_zero.eventually (Iio_mem_nhds one_pos),
        (geometry.reference_diverges j).eventually_gt_atTop 2,
        (ec_later_exp_neg_sum_tendsto geometry j).eventually
          (Iio_mem_nhds (div_pos (Real.exp_pos (-2))
            (mul_pos two_pos geometry.sideWeight_positive)))] with u hu herr hf hσ
    have hstart : (geometry.room sign j).start < u := by rwa [geometry.common_start]
    simpa [bound] using ec_side_rate_cos_le geometry sign j hstart herr.le hf hσ.le

/-- A side with `Λ cos(phase) ≤ ε/4` lies strictly above the other geometry's good contour. -/
private theorem ec_good_lt_foreign_side
    {P1 : FreePath F} (Ha : AngularGeometry P) (Hb : AngularGeometry P1)
    (hrate : ∀ i u, P.rate i u = P1.rate i u)
    {C K : ℝ} (hC : 0 ≤ C) (hKb : Hb.constant ≤ K) {U : ℝ}
    (hclose : ∀ (sign : Bool) (j : Fin m) (v u : ℝ),
      atHeight sign u v ∈ (Ha.room sign j).domain →
      atHeight sign u v ∈ (Hb.room sign j).domain → |v| ≤ 1 → U ≤ u →
      |ecPhase Ha sign j j u v - ecPhase Hb sign j j u v| ≤ C * P.rate j u * |v| ^ 3)
    {sign : Bool} {j : Fin m} {u v : ℝ}
    (hstarta : (Ha.room sign j).start < u) (hstartb : (Hb.room sign j).start < u)
    (herra : Ha.error.value u < 1) (herrb : Hb.error.value u < 1)
    (hvmema : atHeight sign u v ∈ (Ha.room sign j).domain)
    (hvside : v = (Hb.room sign j).side u) (hvpos : 0 < v)
    (hη : P1.rate j u * Real.cos (ecPhase Hb sign j j u ((Hb.room sign j).side u)) ≤
      Ha.epsilon j / 4)
    (hΛ4 : 4 * C * K ^ 3 / Ha.epsilon j ≤ P.rate j u) (hKΛ : K ≤ P.rate j u) (hU : U ≤ u) :
    (Ha.room sign j).good u < v := by
  set Λ := P.rate j u
  set ε := Ha.epsilon j
  set g := (Ha.room sign j).good u
  have hΛ : 0 < Λ := Ha.rates_positive sign j u hstarta
  have hε : 0 < ε := Ha.epsilon_positive j
  have hvb : atHeight sign u v ∈ (Hb.room sign j).domain := by
    simpa [hvside] using ec_side_height_mem_band (Hb.room sign j) hstartb
  have him : |(atHeight sign u v).im| = v := by
    rw [ec_atHeight_im, abs_mul]
    have hs : |lateralSign sign| = 1 := by cases sign <;> simp [lateralSign]
    rw [hs, one_mul, abs_of_pos hvpos]
  have hvK : v ≤ K / Λ := by
    have hw := Hb.angular_width sign j (atHeight sign u v) hvb
    have hvb' : v ≤ Hb.constant / Λ := by simpa only [him, ec_atHeight_re, Λ, hrate j u] using hw
    exact hvb'.trans (div_le_div_of_nonneg_right hKb hΛ.le)
  have hv1 : |v| ≤ 1 := by
    rw [abs_of_pos hvpos]
    exact hvK.trans ((div_le_one hΛ).mpr hKΛ)
  have hΔ : |ecPhase Ha sign j j u v - ecPhase Hb sign j j u v| ≤ C * K ^ 3 / Λ ^ 2 := by
    have hraw := hclose sign j v u hvmema hvb hv1 hU
    rw [abs_of_pos hvpos] at hraw
    have hv3 : v ^ 3 ≤ (K / Λ) ^ 3 := pow_le_pow_left₀ hvpos.le hvK 3
    have hmul : C * Λ * v ^ 3 ≤ C * Λ * (K / Λ) ^ 3 :=
      mul_le_mul_of_nonneg_left hv3 (mul_nonneg hC hΛ.le)
    have hpow : C * Λ * (K / Λ) ^ 3 = C * K ^ 3 / Λ ^ 2 := by field_simp [hΛ.ne']
    have hraw' : |ecPhase Ha sign j j u v - ecPhase Hb sign j j u v| ≤ C * Λ * v ^ 3 := by
      simpa [Λ] using hraw
    exact hraw'.trans (hmul.trans_eq hpow)
  have hΔε : C * K ^ 3 / Λ ^ 2 ≤ ε / (4 * Λ) := by
    have hmul : 4 * C * K ^ 3 ≤ Λ * ε := (div_le_iff₀ hε).mp hΛ4
    have hquarter : C * K ^ 3 / Λ ≤ ε / 4 := by rw [div_le_iff₀ hΛ]; linarith
    calc C * K ^ 3 / Λ ^ 2
        = (C * K ^ 3 / Λ) / Λ := by field_simp [hΛ.ne']
      _ ≤ (ε / 4) / Λ := div_le_div_of_nonneg_right hquarter hΛ.le
      _ = ε / (4 * Λ) := by ring
  set η := Real.cos (ecPhase Hb sign j j u v)
  have hηle : η ≤ ε / (4 * Λ) := by
    have hprod : Λ * η ≤ ε / 4 := by simpa [η, hvside, Λ, hrate j u] using hη
    have : η ≤ (ε / 4) / Λ := (le_div_iff₀ hΛ).mpr (by simpa [mul_comm] using hprod)
    simpa [div_div] using this
  have hεΛ : ε / Λ ≤ 1 := by
    rw [← Ha.good_equation sign j u hstarta]
    exact Real.cos_le_one _
  have hη0 : 0 ≤ η := by
    simpa [η] using (ec_cos_phase_pos Hb hvb le_rfl).le
  have hηε : η ≤ ε / Λ := hηle.trans <| by
    refine div_le_div_of_nonneg_left hε.le hΛ ?_
    linarith
  have hthree : (3 / 4) * (ε / Λ) ≤ Real.arccos η - Real.arccos (ε / Λ) := by
    have hgap := ec_arccos_sub_ge hη0 hηε hεΛ
    have hrest : (3 / 4) * (ε / Λ) ≤ ε / Λ - η := by
      have hq : ε / (4 * Λ) = (1 / 4) * (ε / Λ) := by ring
      linarith [hηle, hq]
    exact hrest.trans hgap
  have hsidePhase : ecPhase Hb sign j j u v = Real.arccos η := by
    have h0 := ec_phase_nonneg Hb hvb le_rfl hvpos.le herrb.le
    have hhalf := ec_phase_lt_pi_div_two Hb hvb le_rfl herrb
    exact (Real.arccos_cos h0 (by linarith [hhalf, Real.pi_pos])).symm
  have hgoodPhase : ecPhase Ha sign j j u g = Real.arccos (ε / Λ) :=
    ec_good_phase_eq_arccos Ha hstarta
  have hlow : Real.arccos (ε / Λ) + (1 / 2) * (ε / Λ) ≤ ecPhase Ha sign j j u v := by
    have habs := hΔ
    have hge : ecPhase Hb sign j j u v - C * K ^ 3 / Λ ^ 2 ≤ ecPhase Ha sign j j u v := by
      have := (abs_le.mp habs).1
      linarith
    rw [hsidePhase] at hge
    have hq : ε / (4 * Λ) = (1 / 4) * (ε / Λ) := by ring
    have hh : (1 / 2) * (ε / Λ) = (3 / 4) * (ε / Λ) - (1 / 4) * (ε / Λ) := by ring
    linarith [hthree, hΔε, hq, hh, hge]
  have hgt : ecPhase Ha sign j j u g < ecPhase Ha sign j j u v := by
    rw [hgoodPhase]
    have : 0 < (1 / 2) * (ε / Λ) := by positivity
    linarith
  by_contra hle
  have hle' : v ≤ g := not_lt.mp hle
  have hgoodMem := ec_good_height_mem_band (Ha.room sign j) hstarta
  have hgI : g ∈ Ioo ((Ha.room sign j).lower u) ((Ha.room sign j).upper u) :=
    ((ec_atHeight_mem_band_iff _ _ _).1 hgoodMem).2
  have hvI : v ∈ Ioo ((Ha.room sign j).lower u) ((Ha.room sign j).upper u) :=
    ((ec_atHeight_mem_band_iff _ _ _).1 hvmema).2
  rcases eq_or_lt_of_le hle' with heq | hlt
  · rw [heq] at hgt
    exact lt_irrefl _ hgt
  · exact not_lt_of_gt hgt ((ec_phase_strictMonoOn Ha hstarta le_rfl herra) hvI hgI hlt)

private theorem ec_all_goods_under_sides
    {P1 : FreePath F} (G0 : AngularGeometry P) (G1 : AngularGeometry P1)
    (hrate : ∀ i u, P.rate i u = P1.rate i u)
    {C : ℝ} (hC : 0 ≤ C) {U : ℝ}
    (hclose : ∀ (sign : Bool) (j : Fin m) (v u : ℝ),
      atHeight sign u v ∈ (G0.room sign j).domain →
      atHeight sign u v ∈ (G1.room sign j).domain → |v| ≤ 1 → U ≤ u →
      |ecPhase G0 sign j j u v - ecPhase G1 sign j j u v| ≤ C * P.rate j u * |v| ^ 3) :
    ∀ᶠ u in atTop, ∀ (j : Fin m) (sign : Bool),
      (G0.room sign j).good u < (G1.room sign j).side u ∧
      (G1.room sign j).good u < (G0.room sign j).side u := by
  set K := max G0.constant G1.constant
  have hK0 : G0.constant ≤ K := le_max_left _ _
  have hK1 : G1.constant ≤ K := le_max_right _ _
  set E := C * K ^ 3
  have herr : ∀ᶠ u in atTop, G0.error.value u < 1 / 25 ∧ G1.error.value u < 1 / 25 := by
    filter_upwards [
      G0.error.tends_zero.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 25)),
      G1.error.tends_zero.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 25))]
      with u h0 h1
    exact ⟨h0, h1⟩
  have hstarts : ∀ᶠ u in atTop, G0.commonStart < u ∧ G1.commonStart < u ∧ U ≤ u := by
    filter_upwards [eventually_gt_atTop G0.commonStart, eventually_gt_atTop G1.commonStart,
      eventually_ge_atTop U] with u a b c
    exact ⟨a, b, c⟩
  have hrate_large : ∀ᶠ u in atTop, ∀ j : Fin m,
      max (max K (1 : ℝ)) (max (4 * E / G0.epsilon j) (4 * E / G1.epsilon j)) ≤
        P.rate j u := by
    rw [eventually_all]
    intro j
    exact (G0.rate_diverges j).eventually_ge_atTop _
  have hη : ∀ᶠ u in atTop, ∀ (j : Fin m) (sign : Bool),
      P.rate j u * Real.cos (ecPhase G0 sign j j u ((G0.room sign j).side u)) ≤
        G1.epsilon j / 4 ∧
      P1.rate j u * Real.cos (ecPhase G1 sign j j u ((G1.room sign j).side u)) ≤
        G0.epsilon j / 4 := by
    rw [eventually_all]
    intro j
    rw [eventually_all]
    intro sign
    filter_upwards [
      (ec_side_rate_cos_tendsto G0 sign j).eventually
        (Iio_mem_nhds (div_pos (G1.epsilon_positive j) (by norm_num : (0 : ℝ) < 4))),
      (ec_side_rate_cos_tendsto G1 sign j).eventually
        (Iio_mem_nhds (div_pos (G0.epsilon_positive j) (by norm_num : (0 : ℝ) < 4)))]
      with u h0 h1
    exact ⟨h0.le, h1.le⟩
  have hcross : ∀ N, N ≤ m → ∀ᶠ u in atTop, ∀ (j : Fin m) (sign : Bool), j.val < N →
      (G0.room sign j).good u < (G1.room sign j).side u ∧
      (G1.room sign j).good u < (G0.room sign j).side u := by
    intro N
    induction N with
    | zero =>
      intro _
      exact Filter.Eventually.of_forall fun _ j _ hj => absurd hj (Nat.not_lt_zero _)
    | succ N ih =>
      intro hNm
      have hNle : N ≤ m := by omega
      filter_upwards [ih hNle, herr, hstarts, hrate_large, hη] with u hprev herru hst hΛu hηu
      intro j sign hj
      by_cases hlt : j.val < N
      · exact hprev j sign hlt
      · have hjv : j.val = N := by omega
        have hstart0 : (G0.room sign j).start < u := by rw [G0.common_start]; exact hst.1
        have hstart1 : (G1.room sign j).start < u := by rw [G1.common_start]; exact hst.2.1
        have herr0 : G0.error.value u < 1 := lt_trans herru.1 (by norm_num)
        have herr1 : G1.error.value u < 1 := lt_trans herru.2 (by norm_num)
        have hΛj := hΛu j
        have hKΛ : K ≤ P.rate j u :=
          le_trans (le_max_left K (1 : ℝ)) (le_trans (le_max_left _ _) hΛj)
        have h40 : 4 * C * K ^ 3 / G0.epsilon j ≤ P.rate j u := by
          have hE : 4 * E / G0.epsilon j ≤ P.rate j u :=
            le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hΛj)
          simpa [E, mul_assoc] using hE
        have h41 : 4 * C * K ^ 3 / G1.epsilon j ≤ P.rate j u := by
          have hE : 4 * E / G1.epsilon j ≤ P.rate j u :=
            le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hΛj)
          simpa [E, mul_assoc] using hE
        have hside0 : 0 < (G0.room sign j).side u := by
          rcases (G0.room sign j).ordered u hstart0 with ⟨_, hmid, _⟩
          linarith [hmid, ((G0.room sign j).collar_small u hstart0).1,
            (G0.room sign j).collar_positive u hstart0, (G0.room sign j).side_positive u hstart0]
        have hside1 : 0 < (G1.room sign j).side u := by
          rcases (G1.room sign j).ordered u hstart1 with ⟨_, hmid, _⟩
          linarith [hmid, ((G1.room sign j).collar_small u hstart1).1,
            (G1.room sign j).collar_positive u hstart1, (G1.room sign j).side_positive u hstart1]
        have hupper0 : (G0.room sign j).side u < (G0.room sign j).upper u := by
          rcases (G0.room sign j).ordered u hstart0 with ⟨_, _, hup⟩
          linarith [hup, (G0.room sign j).side_positive u hstart0]
        have hupper1 : (G1.room sign j).side u < (G1.room sign j).upper u := by
          rcases (G1.room sign j).ordered u hstart1 with ⟨_, _, hup⟩
          linarith [hup, (G1.room sign j).side_positive u hstart1]
        rcases le_total ((G1.room sign j).side u) ((G0.room sign j).side u) with hle | hge
        · have hvmem : atHeight sign u ((G1.room sign j).side u) ∈ (G0.room sign j).domain := by
            refine (ec_atHeight_mem_band_iff _ _ _).2 ⟨hstart0, ?_, hle.trans_lt hupper0⟩
            by_cases hj0 : j.val = 0
            · have hray := G0.root_ray j hj0 sign u hstart0
              have hmem0 : atHeight sign u 0 ∈ (G0.room sign j).domain := by
                simpa [atHeight] using hray
              have hlow : (G0.room sign j).lower u < 0 :=
                ((ec_atHeight_mem_band_iff _ u 0).1 hmem0).2.1
              linarith
            · have hjpos : 0 < j.val := by omega
              let i : Fin m := ⟨j.val - 1, by omega⟩
              have hi : i.val < N := by
                have : i.val = j.val - 1 := by simp [i]
                omega
              have hloweq := G0.entering_boundary sign j hjpos u hst.1
              have hi_eq : (⟨j.val - 1, by omega⟩ : Fin m) = i := Fin.ext (by simp [i])
              simp only [hi_eq] at hloweq
              have hstarti0 : (G0.room sign i).start < u := by rw [G0.common_start]; exact hst.1
              have hstarti1 : (G1.room sign i).start < u := by rw [G1.common_start]; exact hst.2.1
              have hgood : (G0.room sign i).good u < (G1.room sign i).side u :=
                (hprev i sign hi).1
              have hlt : i.val + 1 < m := by
                have : i.val + 1 = j.val := by simp [i]; omega
                omega
              have hcon := G1.contours_nested sign i hlt u hst.2.1
              have hidx : (⟨i.val + 1, hlt⟩ : Fin m) = j := Fin.ext (by simp [i]; omega)
              simp only [hidx] at hcon
              have hswi := (G1.room sign i).side_positive u hstarti1
              have hcon' : (G1.room sign i).side u + (G1.room sign i).sideWidth u <
                  (G1.room sign j).good u - (G1.room sign j).collarWidth u := by
                simpa [hidx] using hcon
              have hbelow : (G1.room sign i).side u <
                  (G1.room sign j).good u - (G1.room sign j).collarWidth u := by
                linarith [hcon', hswi]
              have hmid : (G1.room sign j).good u - (G1.room sign j).collarWidth u <
                  (G1.room sign j).side u := by
                rcases (G1.room sign j).ordered u hstart1 with ⟨_, hmidord, _⟩
                linarith [hmidord, (G1.room sign j).collar_positive u hstart1,
                  (G1.room sign j).side_positive u hstart1]
              have hcw : 0 ≤ (G0.room sign i).collarWidth u :=
                ((G0.room sign i).collar_positive u hstarti0).le
              rw [hloweq]
              linarith
          have hbeat := ec_good_lt_foreign_side G0 G1 hrate hC hK1 hclose hstart0 hstart1
            herr0 herr1 hvmem rfl hside1 (hηu j sign).2 h40 hKΛ hst.2.2
          have hgood1 : (G1.room sign j).good u < (G1.room sign j).side u := by
            have hord := (G1.room sign j).ordered u hstart1
            linarith [(G1.room sign j).collar_positive u hstart1,
              (G1.room sign j).side_positive u hstart1]
          exact ⟨hbeat, hgood1.trans_le hle⟩
        · have hvmem : atHeight sign u ((G0.room sign j).side u) ∈ (G1.room sign j).domain := by
            refine (ec_atHeight_mem_band_iff _ _ _).2 ⟨hstart1, ?_, hge.trans_lt hupper1⟩
            by_cases hj0 : j.val = 0
            · have hray := G1.root_ray j hj0 sign u hstart1
              have hmem0 : atHeight sign u 0 ∈ (G1.room sign j).domain := by
                simpa [atHeight] using hray
              have hlow : (G1.room sign j).lower u < 0 :=
                ((ec_atHeight_mem_band_iff _ u 0).1 hmem0).2.1
              linarith
            · have hjpos : 0 < j.val := by omega
              let i : Fin m := ⟨j.val - 1, by omega⟩
              have hi : i.val < N := by
                have : i.val = j.val - 1 := by simp [i]
                omega
              have hloweq := G1.entering_boundary sign j hjpos u hst.2.1
              have hi_eq : (⟨j.val - 1, by omega⟩ : Fin m) = i := Fin.ext (by simp [i])
              simp only [hi_eq] at hloweq
              have hstarti0 : (G0.room sign i).start < u := by rw [G0.common_start]; exact hst.1
              have hstarti1 : (G1.room sign i).start < u := by rw [G1.common_start]; exact hst.2.1
              have hgood : (G1.room sign i).good u < (G0.room sign i).side u :=
                (hprev i sign hi).2
              have hlt : i.val + 1 < m := by
                have : i.val + 1 = j.val := by simp [i]; omega
                omega
              have hcon := G0.contours_nested sign i hlt u hst.1
              have hidx : (⟨i.val + 1, hlt⟩ : Fin m) = j := Fin.ext (by simp [i]; omega)
              simp only [hidx] at hcon
              have hswi := (G0.room sign i).side_positive u hstarti0
              have hcon' : (G0.room sign i).side u + (G0.room sign i).sideWidth u <
                  (G0.room sign j).good u - (G0.room sign j).collarWidth u := by
                simpa [hidx] using hcon
              have hbelow : (G0.room sign i).side u <
                  (G0.room sign j).good u - (G0.room sign j).collarWidth u := by
                linarith [hcon', hswi]
              have hmid : (G0.room sign j).good u - (G0.room sign j).collarWidth u <
                  (G0.room sign j).side u := by
                rcases (G0.room sign j).ordered u hstart0 with ⟨_, hmidord, _⟩
                linarith [hmidord, (G0.room sign j).collar_positive u hstart0,
                  (G0.room sign j).side_positive u hstart0]
              have hcw : 0 ≤ (G1.room sign i).collarWidth u :=
                ((G1.room sign i).collar_positive u hstarti1).le
              rw [hloweq]
              linarith
          have hclose' : ∀ (sign : Bool) (j : Fin m) (v u : ℝ),
              atHeight sign u v ∈ (G1.room sign j).domain →
              atHeight sign u v ∈ (G0.room sign j).domain → |v| ≤ 1 → U ≤ u →
              |ecPhase G1 sign j j u v - ecPhase G0 sign j j u v| ≤
                C * P1.rate j u * |v| ^ 3 := by
            intro sign j v u hm1 hm0 hvabs hU
            rw [abs_sub_comm]
            simpa [hrate j u] using hclose sign j v u hm0 hm1 hvabs hU
          have h41' : 4 * C * K ^ 3 / G1.epsilon j ≤ P1.rate j u := by
            simpa [hrate j u] using h41
          have hKΛ' : K ≤ P1.rate j u := by simpa [hrate j u] using hKΛ
          have hbeat := ec_good_lt_foreign_side G1 G0 (fun i u => (hrate i u).symm) hC hK0
            hclose' hstart1 hstart0 herr1 herr0 hvmem rfl hside0 (hηu j sign).1 h41' hKΛ' hst.2.2
          have hgood0 : (G0.room sign j).good u < (G0.room sign j).side u := by
            have hord := (G0.room sign j).ordered u hstart0
            linarith [(G0.room sign j).collar_positive u hstart0,
              (G0.room sign j).side_positive u hstart0]
          exact ⟨hgood0.trans_le hge, hbeat⟩
  filter_upwards [hcross m le_rfl] with u hu
  intro j sign
  exact hu j sign j.isLt

private theorem ec_collar_clears
    {P1 : FreePath F} (Gnew : AngularGeometry P) (Gold : AngularGeometry P1)
    (hrate : ∀ i u, P.rate i u = P1.rate i u)
    {C : ℝ} (hC : 0 ≤ C) {U : ℝ}
    (hclose : ∀ (sign : Bool) (j : Fin m) (v u : ℝ),
      atHeight sign u v ∈ (Gnew.room sign j).domain →
      atHeight sign u v ∈ (Gold.room sign j).domain → |v| ≤ 1 → U ≤ u →
      |ecPhase Gnew sign j j u v - ecPhase Gold sign j j u v| ≤ C * P.rate j u * |v| ^ 3)
    {p : Fin m} (heps : 2 * Gnew.epsilon p ≤ Gold.epsilon p)
    (hunder : ∀ᶠ u in atTop, ∀ (j : Fin m) (sign : Bool),
      (Gnew.room sign j).good u < (Gold.room sign j).side u ∧
      (Gold.room sign j).good u < (Gnew.room sign j).side u) :
    ∀ᶠ u in atTop, ∀ sign : Bool,
      (Gold.room sign p).good u + (Gold.room sign p).collarWidth u ≤
        (Gnew.room sign p).good u - (Gnew.room sign p).collarWidth u ∧
      (Gnew.room sign p).good u + (Gnew.room sign p).collarWidth u <
        (Gold.room sign p).side u := by
  set K := max Gnew.constant Gold.constant
  have hKnew : Gnew.constant ≤ K := le_max_left _ _
  set E := C * K ^ 3
  have herr : ∀ᶠ u in atTop, Gnew.error.value u < 1 / 25 ∧ Gold.error.value u < 1 / 25 := by
    filter_upwards [
      Gnew.error.tends_zero.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 25)),
      Gold.error.tends_zero.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 25))]
      with u a b
    exact ⟨a, b⟩
  have hstarts : ∀ᶠ u in atTop, Gnew.commonStart < u ∧ Gold.commonStart < u ∧ U ≤ u := by
    filter_upwards [eventually_gt_atTop Gnew.commonStart, eventually_gt_atTop Gold.commonStart,
      eventually_ge_atTop U] with u a b c
    exact ⟨a, b, c⟩
  have hrate_large : ∀ᶠ u in atTop,
      max (max K (1 : ℝ))
        (max (4 * E / Gnew.epsilon p) (104 * E / (11 * Gold.epsilon p))) ≤ P.rate p u :=
    (Gnew.rate_diverges p).eventually_ge_atTop _
  have hη : ∀ᶠ u in atTop, ∀ sign : Bool,
      P1.rate p u * Real.cos (ecPhase Gold sign p p u ((Gold.room sign p).side u)) ≤
        Gnew.epsilon p / 4 := by
    rw [eventually_all]
    intro sign
    filter_upwards [(ec_side_rate_cos_tendsto Gold sign p).eventually
      (Iio_mem_nhds (div_pos (Gnew.epsilon_positive p) (by norm_num : (0 : ℝ) < 4)))] with u hu
    exact hu.le
  filter_upwards [hunder, herr, hstarts, hrate_large, hη] with u hcross herru hst hΛp hηu
  intro sign
  have hstartN : (Gnew.room sign p).start < u := by rw [Gnew.common_start]; exact hst.1
  have hstartO : (Gold.room sign p).start < u := by rw [Gold.common_start]; exact hst.2.1
  have herrN : Gnew.error.value u < 1 := lt_trans herru.1 (by norm_num)
  have herrO : Gold.error.value u < 1 := lt_trans herru.2 (by norm_num)
  have herrOle : Gold.error.value u ≤ 1 / 25 := herru.2.le
  set Λ := P.rate p u
  set εN := Gnew.epsilon p
  set εO := Gold.epsilon p
  set gN := (Gnew.room sign p).good u
  set gO := (Gold.room sign p).good u
  set sideO := (Gold.room sign p).side u
  have hΛ : 0 < Λ := Gnew.rates_positive sign p u hstartN
  have hεN : 0 < εN := Gnew.epsilon_positive p
  have hεO : 0 < εO := Gold.epsilon_positive p
  have hεle : εN ≤ εO / 2 := by linarith [heps]
  have hKΛ : K ≤ Λ := le_trans (le_max_left K (1 : ℝ)) (le_trans (le_max_left _ _) hΛp)
  have h4 : 4 * E / εN ≤ Λ := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hΛp)
  have h104 : 104 * E / (11 * εO) ≤ Λ :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hΛp)
  have hEΛ : E / Λ ≤ (11 / 104) * εO := by
    have hmul : 104 * E ≤ Λ * (11 * εO) :=
      (div_le_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 11) hεO)).mp h104
    rw [div_le_iff₀ hΛ]
    linarith
  have hcrossN : gN < sideO := hcross p sign |>.1
  have hlower : (Gold.room sign p).lower u < gN := by
    by_cases hp0 : p.val = 0
    · have hray := Gold.root_ray p hp0 sign u hstartO
      have hmem0 : atHeight sign u 0 ∈ (Gold.room sign p).domain := by simpa [atHeight] using hray
      have hlow : (Gold.room sign p).lower u < 0 :=
        ((ec_atHeight_mem_band_iff _ u 0).1 hmem0).2.1
      linarith [((Gnew.room sign p).collar_small u hstartN).1]
    · have hppos : 0 < p.val := by omega
      let i : Fin m := ⟨p.val - 1, by omega⟩
      have hloweq := Gold.entering_boundary sign p hppos u hst.2.1
      have hi_eq : (⟨p.val - 1, by omega⟩ : Fin m) = i := Fin.ext (by simp [i])
      simp only [hi_eq] at hloweq
      have hgood : (Gold.room sign i).good u < (Gnew.room sign i).side u := (hcross i sign).2
      have hlt : i.val + 1 < m := by
        have : i.val + 1 = p.val := by simp [i]; omega
        omega
      have hcon := Gnew.contours_nested sign i hlt u hst.1
      have hidx : (⟨i.val + 1, hlt⟩ : Fin m) = p := Fin.ext (by simp [i]; omega)
      simp only [hidx] at hcon
      have hstarti := by
        have : (Gnew.room sign i).start < u := by rw [Gnew.common_start]; exact hst.1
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
        ((Gold.room sign i).collar_positive u (by rw [Gold.common_start]; exact hst.2.1)).le
      rw [hloweq]
      exact (sub_le_self _ hcw).trans_lt (hgood.trans hside_lt)
  have hmemN : atHeight sign u gN ∈ (Gnew.room sign p).domain :=
    ec_good_height_mem_band _ hstartN
  have hmemO : atHeight sign u gN ∈ (Gold.room sign p).domain := by
    refine (ec_atHeight_mem_band_iff _ _ _).2 ⟨hstartO, hlower, ?_⟩
    rcases (Gold.room sign p).ordered u hstartO with ⟨_, _, hup⟩
    linarith [hup, (Gold.room sign p).side_positive u hstartO, hcrossN]
  have hgpos : 0 < gN := ((Gnew.room sign p).collar_small u hstartN).1
  have hgK : gN ≤ K / Λ := by
    have him : |(atHeight sign u gN).im| = gN := by
      rw [ec_atHeight_im, abs_mul]
      have hs : |lateralSign sign| = 1 := by cases sign <;> simp [lateralSign]
      rw [hs, one_mul, abs_of_pos hgpos]
    have hw := Gnew.angular_width sign p _ hmemN
    have h1 : gN ≤ Gnew.constant / Λ := by simpa only [him, ec_atHeight_re, Λ] using hw
    exact h1.trans (div_le_div_of_nonneg_right hKnew hΛ.le)
  have hg1 : |gN| ≤ 1 := by rw [abs_of_pos hgpos]; exact hgK.trans ((div_le_one hΛ).mpr hKΛ)
  have hΔ : |ecPhase Gnew sign p p u gN - ecPhase Gold sign p p u gN| ≤ E / Λ ^ 2 := by
    have hraw := hclose sign p gN u hmemN hmemO hg1 hst.2.2
    rw [abs_of_pos hgpos] at hraw
    have hv3 : gN ^ 3 ≤ (K / Λ) ^ 3 := pow_le_pow_left₀ hgpos.le hgK 3
    have hmul : C * Λ * gN ^ 3 ≤ C * Λ * (K / Λ) ^ 3 :=
      mul_le_mul_of_nonneg_left hv3 (mul_nonneg hC hΛ.le)
    have hpow : C * Λ * (K / Λ) ^ 3 = C * K ^ 3 / Λ ^ 2 := by field_simp [hΛ.ne']
    have hraw' : |ecPhase Gnew sign p p u gN - ecPhase Gold sign p p u gN| ≤ C * Λ * gN ^ 3 := by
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
  have hxy : εN / Λ ≤ εO / Λ := div_le_div_of_nonneg_right (by linarith [heps] : εN ≤ εO) hΛ.le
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
  have hcwN : (Gnew.room sign p).collarWidth u ≤ εN / (4 * Λ ^ 2) := by
    simpa [Λ] using Gnew.collar_width_quarter sign p u hstartN
  have hcwO : (Gold.room sign p).collarWidth u ≤ εO / (4 * Λ ^ 2) := by
    simpa [Λ, hrate p u] using Gold.collar_width_quarter sign p u hstartO
  have hsumcw : (Gold.room sign p).collarWidth u + (Gnew.room sign p).collarWidth u ≤
      (3 / 8) * εO / Λ ^ 2 := by
    have hN : (Gnew.room sign p).collarWidth u ≤ (εO / 2) / (4 * Λ ^ 2) :=
      hcwN.trans (div_le_div_of_nonneg_right hεle (by positivity))
    have hnum : (εO / 2) / (4 * Λ ^ 2) + εO / (4 * Λ ^ 2) = (3 / 8) * εO / Λ ^ 2 := by ring
    linarith [hcwO]
  have hsep : gO + (Gold.room sign p).collarWidth u ≤
      gN - (Gnew.room sign p).collarWidth u := by linarith [hgap, hsumcw]
  have hηle : Real.cos (ecPhase Gold sign p p u sideO) ≤ εN / (4 * Λ) := by
    have hprod : Λ * Real.cos (ecPhase Gold sign p p u sideO) ≤ εN / 4 := by
      simpa [Λ, sideO, hrate p u] using hηu sign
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
      linarith [hcos]
    have hlast : Real.arccos (Real.cos (ecPhase Gold sign p p u sideO)) -
        Real.arccos (εN / Λ) - E / Λ ^ 2 ≤
        ecPhase Gold sign p p u sideO - ecPhase Gold sign p p u gN := by
      conv_rhs => rw [hsidePhase]
      rw [sub_sub]
      exact sub_le_sub_left hupφ _
    exact hdrop.trans (harc.trans hlast)
  have hcwBound : Λ * (Gnew.room sign p).collarWidth u ≤ εN / (4 * Λ) := by
    have hmul := mul_le_mul_of_nonneg_left hcwN hΛ.le
    have hcancel : Λ * (εN / (4 * Λ ^ 2)) = εN / (4 * Λ) := by
      calc Λ * (εN / (4 * Λ ^ 2))
          = (Λ * εN) / (4 * Λ ^ 2) := by ring
        _ = εN / (4 * Λ) := by rw [pow_two]; field_simp [hΛ.ne']
    exact hmul.trans_eq hcancel
  have herr26 : 1 + Gold.error.value u ≤ (26 : ℝ) / 25 := by linarith [herrOle]
  have herrnn : 0 ≤ 1 + Gold.error.value u := by linarith [Gold.error.nonnegative u]
  have hphaseSide : (1 + Gold.error.value u) * Λ * (Gnew.room sign p).collarWidth u <
      ecPhase Gold sign p p u sideO - ecPhase Gold sign p p u gN := by
    have hle : (1 + Gold.error.value u) * Λ * (Gnew.room sign p).collarWidth u ≤
        (1 + Gold.error.value u) * (εN / (4 * Λ)) := by
      simpa [mul_assoc] using mul_le_mul_of_nonneg_left hcwBound herrnn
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
  have hsideGap : gN + (Gnew.room sign p).collarWidth u < sideO := by
    by_contra hle
    have hle' : sideO - gN ≤ (Gnew.room sign p).collarWidth u := by linarith
    have hupS : sideO < (Gold.room sign p).upper u := by
      rcases (Gold.room sign p).ordered u hstartO with ⟨_, _, hup⟩
      linarith [hup, (Gold.room sign p).side_positive u hstartO]
    have hbound := ec_height_of_phase Gold hstartO hlower hupS hcrossN.le
    have hbound' : ecPhase Gold sign p p u sideO - ecPhase Gold sign p p u gN ≤
        (1 + Gold.error.value u) * Λ * (sideO - gN) := by
      simpa [Λ, sideO, hrate p u] using hbound
    have hpos : 0 ≤ (1 + Gold.error.value u) * Λ := mul_nonneg herrnn hΛ.le
    have hmul : (1 + Gold.error.value u) * Λ * (sideO - gN) ≤
        (1 + Gold.error.value u) * Λ * (Gnew.room sign p).collarWidth u :=
      mul_le_mul_of_nonneg_left hle' hpos
    exact lt_irrefl _ (hphaseSide.trans_le (hbound'.trans hmul))
  exact ⟨by simpa [gO, gN] using hsep, by simpa [gN, sideO] using hsideGap⟩

/- Proof sketch. Write `T := (V.state h).family.test ()`, `S := U.selected.geometry`
(a narrowing of the geometry of the state `U.contourHistory`, with that state's
logarithms and backgrounds, `AngularNarrowing.logarithms/backgrounds`).
(1) Background comparison: both states lie on `G`'s path (`hpath`, `U.contour_path`),
so their reference backgrounds agree, and both have Taylor order at least two
(`horder`, `U.contour_order`); their band-`p` backgrounds agree with the real
reference through order two (`ControlledPacketTests.background_*`), so the band-`p`
logarithms differ by `O(Λ_p |v|^3)` on heights `|v| ≤ 2/Λ_p`, which is `o(ε/Λ_p)` in
phase (Lemma flags-background, 02-flags.tex:735–760; `flag_background_sensitivity_proof`).
(2) Heights: both good contours solve `cos (phase) = ε/Λ_p` (`good_equation`,
`good_phase`) with vertical phase speed `(1 + o(1)) Λ_p` (`angular_speed`); with
`2 ε_T ≤ ε_S` the new good contour lies above the old one by at least
`(1 - o(1)) ε_S / (2 Λ_p^2)`, while the two collars have half-widths at most
`ε_T / (4 Λ_p^2)` and `ε_S / (4 Λ_p^2)` (`collar_width_quarter`), together at most
`(3/8) ε_S / Λ_p^2`. Hence eventually the new collar lies above `good_S + collarWidth_S`.
(3) Fringe: the side of `S` lies beyond every fixed good contour (barrier sign,
`side_equation` and the positivity below the side, 02-flags.tex:672–690), so the new
collar is eventually below `side_S`, inside the room of `S` (`ordered`, starts). -/
theorem earlier_collar_eventually {p : Fin m} {ell : Space m}
    (G : SelectedCoupledPrefix V p ell) {c : ℝ} (U : EarlierChildUpgrade G c) (h : V.History)
    (hpath : SamePacketPath G.test ((V.state h).family.test ()))
    (horder : 2 ≤ (V.state h).request.taylorOrder)
    (heps : 2 * ((V.state h).family.test ()).geometry.epsilon p ≤ U.selected.geometry.epsilon p) :
    ∀ᶠ u in atTop, ∀ sign (z : ℂ), z.re = u →
      z ∈ (((V.state h).family.test ()).geometry.room sign p).collar →
      z ∈ (U.selected.geometry.room sign p).fringe ∧
        (U.selected.geometry.room sign p).good z.re +
          (U.selected.geometry.room sign p).collarWidth z.re < signedHeight sign z := by
  let Ttest := (V.state h).family.test ()
  let Htest := (V.state U.contourHistory).family.test ()
  let T := Ttest.geometry
  let H := Htest.geometry
  let S := U.selected.geometry
  have hfree : Ttest.path.freeLog = Htest.path.freeLog :=
    hpath.1.symm.trans U.contour_path.1
  have hlogs : Ttest.path.referenceLog = Htest.path.referenceLog :=
    hpath.2.1.symm.trans U.contour_path.2.1
  have hbg : Ttest.path.referenceBackground = Htest.path.referenceBackground :=
    hpath.2.2.1.symm.trans U.contour_path.2.2.1
  have hrate : ∀ i u, Ttest.path.rate i u = Htest.path.rate i u :=
    fun i u => ec_rate_eq_of_log hlogs i u
  let Afam := (V.state h).family
  let Bfam := (V.state U.contourHistory).family
  have hm : 0 < m := p.pos
  let Lconst : ℝ :=
    (((V.state h).request.taylorOrder + 1 : ℕ) : ℝ) * Afam.commonBound +
    (((V.state U.contourHistory).request.taylorOrder + 1 : ℕ) : ℝ) * Bfam.commonBound
  have hL0 : 0 ≤ Lconst := by
    have hA : 0 ≤ Afam.commonBound := Afam.commonBound_positive.le
    have hB : 0 ≤ Bfam.commonBound := Bfam.commonBound_positive.le
    positivity
  have hdiff : ∀ sign j l z, z ∈ (T.room sign j).domain → z ∈ (S.room sign j).domain →
      |z.im| ≤ 1 →
      ‖(S.determination sign j).background z l - (T.determination sign j).background z l‖ ≤
        Lconst * |z.im| ^ 3 := by
    intro sign j l z hzT hzS hv
    have hzH : z ∈ (H.room sign j).domain := U.selected.domains sign j hzS
    have hcubic :=
      ec_background_cubic (l := l) Afam Bfam hm horder U.contour_order hbg hzT hzH hv
    rw [U.selected.backgrounds sign j, norm_sub_rev]
    exact hcubic
  have hM : ∀ i u, T.commonStart < u →
      |deriv (fun v => Ttest.path.referenceBackground v i) u| ≤ Afam.commonBound :=
    fun i u hu => ec_abs_deriv_background Afam hm i hu
  obtain ⟨Csens, hCpos, U0, hsens⟩ :=
    ec_log_sensitivity T S hfree hlogs hL0 hdiff hM
  have hclose : ∀ (sign : Bool) (j : Fin m) (v u : ℝ),
      atHeight sign u v ∈ (T.room sign j).domain →
      atHeight sign u v ∈ (S.room sign j).domain → |v| ≤ 1 → U0 ≤ u →
      |ecPhase T sign j j u v - ecPhase S sign j j u v| ≤
        Csens * Ttest.path.rate j u * |v| ^ 3 := by
    intro sign j v u hTm hSm hv hU
    have him : |(atHeight sign u v).im| = |v| := by
      rw [ec_atHeight_im, abs_mul]
      have hs : |lateralSign sign| = 1 := by cases sign <;> simp [lateralSign]
      rw [hs, one_mul]
    have hre : (atHeight sign u v).re = u := ec_atHeight_re sign u v
    have hlogn := hsens sign j j (atHeight sign u v) le_rfl hTm hSm
      (by simpa only [him] using hv) (by simpa only [hre] using hU)
    rw [him, hre, norm_sub_rev] at hlogn
    exact (ec_phase_dist T S (sign := sign) (j := j) (l := j) (u := u) (v := v)).trans hlogn
  have hunder := ec_all_goods_under_sides T S hrate hCpos.le hclose
  have hclear := ec_collar_clears T S hrate hCpos.le hclose heps hunder
  filter_upwards [hclear, eventually_gt_atTop S.commonStart] with u hu hSu
  intro sign z hre hz
  set v := signedHeight sign z
  have habs : |v - (T.room sign p).good u| < (T.room sign p).collarWidth u := by
    simpa [v, hre] using hz.2
  rcases abs_lt.mp habs with ⟨hlowv, hupv⟩
  have hstartS : (S.room sign p).start < u := by rw [S.common_start]; exact hSu
  rcases (S.room sign p).ordered u hstartS with ⟨hloword, _, hupord⟩
  have hcw := (S.room sign p).collar_positive u hstartS
  have hsw := (S.room sign p).side_positive u hstartS
  have habove : (S.room sign p).good u + (S.room sign p).collarWidth u < v := by
    linarith [hlowv, (hu sign).1]
  have hbelow : v < (S.room sign p).side u := by linarith [hupv, (hu sign).2]
  have hdomL : (S.room sign p).lower u < v := by linarith [hloword, habove, hcw]
  have hdomU : v < (S.room sign p).upper u := by linarith [hbelow, hupord, hsw]
  have hfrL : (S.room sign p).good u - (S.room sign p).collarWidth u < v := by linarith [habove, hcw]
  refine ⟨?_, ?_⟩
  · change z ∈ (S.room sign p).fringe
    simp only [BandRoom.fringe, BandRoom.domain, Set.mem_ofPred_eq]
    rw [hre]
    refine ⟨⟨hstartS, ?_, ?_⟩, ?_, ?_⟩
    · simpa [v] using hdomL
    · simpa [v] using hdomU
    · simpa [v] using hfrL
    · simpa [v] using hbelow.le
  · rw [hre]
    simpa [v] using habove

end Hilbert16.Separation
