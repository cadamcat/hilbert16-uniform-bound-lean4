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
# The good contour of each of two families lies below the other's side

For the members of a family and a second family of geometries on the same paths, whose band
logarithms differ by `O(Λ |v|³)` with one constant, each good contour of a band lies strictly below
the side of the other geometry, at every point ready for one gated threshold.
Source: 02-flags.tex:581–597,672–690; 03-separation.tex:1080–1092.
-/

noncomputable section

namespace Hilbert16.Separation

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-! ## Heights in one band room -/

private theorem ec_atHeight_re (sign : Bool) (u v : ℝ) : (atHeight sign u v).re = u := by
  simp [atHeight]

private theorem ec_atHeight_im (sign : Bool) (u v : ℝ) :
    (atHeight sign u v).im = lateralSign sign * v := by
  simp [atHeight]

private theorem ec_signedHeight_atHeight (sign : Bool) (u v : ℝ) :
    signedHeight sign (atHeight sign u v) = v := by
  cases sign <;> simp [signedHeight, atHeight, lateralSign]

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

/-- The good contour lies below the side. -/
private theorem ec_good_lt_side {sign : Bool} (room : BandRoom sign) {u : ℝ}
    (hu : room.start < u) : room.good u < room.side u := by
  have horder := room.ordered u hu
  have hc := room.collar_positive u hu
  have hs := room.side_positive u hu
  linarith [horder.2.1]

/-- The side lies strictly above the height zero. -/
private theorem ec_side_pos {sign : Bool} (room : BandRoom sign) {u : ℝ}
    (hu : room.start < u) : 0 < room.side u := by
  have horder := room.ordered u hu
  have hg := room.collar_small u hu
  have hc := room.collar_positive u hu
  have hs := room.side_positive u hu
  linarith [horder.2.1]

/-- The side lies below the top of the room. -/
private theorem ec_side_lt_upper {sign : Bool} (room : BandRoom sign) {u : ℝ}
    (hu : room.start < u) : room.side u < room.upper u := by
  have horder := room.ordered u hu
  have hs := room.side_positive u hu
  linarith [horder.2.2]

/-- The bottom of the good collar lies below the side. -/
private theorem ec_good_sub_collar_lt_side {sign : Bool} (room : BandRoom sign) {u : ℝ}
    (hu : room.start < u) : room.good u - room.collarWidth u < room.side u := by
  have h := ec_good_lt_side room hu
  have hc := room.collar_positive u hu
  linarith

/-! ## Phases along one vertical slice -/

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

/-! ## The ready filter and its rate comparisons -/

private theorem readyFilter_of_atTop {R : PacketRequest m n k b} {ι : Type}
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

/-- At a ready point, the rate of one band is at least any prescribed constant. -/
private theorem readyFilter_speed_ge {R : PacketRequest m n k b} {ι : Type}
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

/-- The common rate lower bound holds at every band of a finite set. -/
private theorem readyFilter_speed_ge_finset {R : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b R ι) (s : Finset (Fin m)) (t : ℝ) :
    ∀ᶠ x in readyFilter A, ∀ i ∈ s, t ≤ (A.test x.1).path.rate i x.2 := by
  classical
  refine Finset.induction_on s ?_ ?_
  · exact Eventually.of_forall (fun x i hi => by simp at hi)
  · intro a s ha ih
    filter_upwards [readyFilter_speed_ge A a t, ih] with x hx hxs i hi
    rw [Finset.mem_insert] at hi
    rcases hi with rfl | hi
    · exact hx
    · exact hxs i hi

/-! ## The comparison at one point -/

/-- A side with `Λ cos(phase) ≤ ε/4` lies strictly above the other geometry's good contour. -/
private theorem ec_good_lt_foreign_side
    {P1 : FreePath F} (Ha : AngularGeometry P) (Hb : AngularGeometry P1)
    (hrate : ∀ i u, P.rate i u = P1.rate i u)
    {C K : ℝ} (hC : 0 ≤ C) (hKb : Hb.constant ≤ K) {u : ℝ}
    (hclose : ∀ (sign : Bool) (j : Fin m) (v : ℝ),
      atHeight sign u v ∈ (Ha.room sign j).domain →
      atHeight sign u v ∈ (Hb.room sign j).domain → |v| ≤ 1 →
      |ecPhase Ha sign j j u v - ecPhase Hb sign j j u v| ≤ C * P.rate j u * |v| ^ 3)
    {sign : Bool} {j : Fin m} {v : ℝ}
    (hstarta : (Ha.room sign j).start < u) (hstartb : (Hb.room sign j).start < u)
    (herra : Ha.error.value u < 1) (herrb : Hb.error.value u < 1)
    (hvmema : atHeight sign u v ∈ (Ha.room sign j).domain)
    (hvside : v = (Hb.room sign j).side u) (hvpos : 0 < v)
    (hη : P1.rate j u * Real.cos (ecPhase Hb sign j j u ((Hb.room sign j).side u)) ≤
      Ha.epsilon j / 4)
    (hΛ4 : 4 * C * K ^ 3 / Ha.epsilon j ≤ P.rate j u) (hKΛ : K ≤ P.rate j u) :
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
    have hraw := hclose sign j v hvmema hvb hv1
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
    have hquarter : C * K ^ 3 / Λ ≤ ε / 4 := by rw [div_le_iff₀ hΛ]; nlinarith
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

/-! ## The comparison at one band -/

/-- At one band, each good contour lies below the other geometry's side, along `readyFilter`.
Source: 02-flags.tex:581–597,672–690; 03-separation.tex:1080–1092. -/
theorem uniform_goods_under_sides {R : PacketRequest m n k b} (A : ControlledPacketTests F b R ℕ)
    {lf : Filter (ℕ × ℝ)} (hl : lf ≤ readyFilter A)
    {P1 : ℕ → FreePath F} (G1 : ∀ q, AngularGeometry (P1 q))
    (hlog : ∀ q, (P1 q).referenceLog = (A.test q).path.referenceLog) (j : Fin m)
    {K W εlow : ℝ} {N : ℕ} (e : VanishingModulus) (hK : ∀ q, (G1 q).constant ≤ K)
    (hW : ∀ q, (G1 q).sideWeight ≤ W) (hWA : ∀ q, (A.test q).geometry.sideWeight ≤ W)
    (hN : ∀ q, (G1 q).polylogPower ≤ N) (he : ∀ q u, (G1 q).commonStart < u → (G1 q).error.value u ≤ e.value u)
    (hεlow : 0 < εlow) (hεA : ∀ q (i : Fin m), i ≤ j → εlow ≤ (A.test q).geometry.epsilon i)
    (hεG : ∀ q (i : Fin m), i ≤ j → εlow ≤ (G1 q).epsilon i)
    (hstart : ∀ᶠ x in lf, ∀ sign (i : Fin m), i ≤ j →
      ((A.test x.1).geometry.room sign i).start < x.2 ∧ ((G1 x.1).room sign i).start < x.2)
    {Csens : ℝ} (hC : 0 ≤ Csens)
    (hsens : ∀ᶠ x in lf, ∀ sign (j' l : Fin m) z, j' ≤ l →
      z ∈ ((A.test x.1).geometry.room sign j').domain → z ∈ ((G1 x.1).room sign j').domain →
      |z.im| ≤ 1 → z.re = x.2 →
      ‖((G1 x.1).determination sign j').logarithm l z -
          ((A.test x.1).geometry.determination sign j').logarithm l z‖ ≤
        Csens * (A.test x.1).path.rate l x.2 * |z.im| ^ 3) :
    ∀ᶠ x in lf, ∀ sign,
      ((A.test x.1).geometry.room sign j).good x.2 < ((G1 x.1).room sign j).side x.2 ∧
        ((G1 x.1).room sign j).good x.2 < ((A.test x.1).geometry.room sign j).side x.2 := by
  classical
  have hKG : 0 < K := (G1 0).constant_positive.trans_le (hK 0)
  set Tspeed : ℝ := max (max K (max A.commonBound 1))
      (max (4 * Csens * K ^ 3 / εlow) (4 * Csens * A.commonBound ^ 3 / εlow)) with hTspeed
  have hK_le : K ≤ Tspeed := by
    rw [hTspeed]
    exact (le_max_left K _).trans (le_max_left _ _)
  have hKA_le : A.commonBound ≤ Tspeed := by
    rw [hTspeed]
    exact ((le_max_left A.commonBound 1).trans (le_max_right K _)).trans (le_max_left _ _)
  have hone_le : (1 : ℝ) ≤ Tspeed := by
    rw [hTspeed]
    exact ((le_max_right A.commonBound 1).trans (le_max_right K _)).trans (le_max_left _ _)
  have hΛ4K_le : 4 * Csens * K ^ 3 / εlow ≤ Tspeed := by
    rw [hTspeed]
    exact (le_max_left _ _).trans (le_max_right _ _)
  have hΛ4A_le : 4 * Csens * A.commonBound ^ 3 / εlow ≤ Tspeed := by
    rw [hTspeed]
    exact (le_max_right _ _).trans (le_max_right _ _)
  have hnumK : 0 ≤ 4 * Csens * K ^ 3 :=
    mul_nonneg (by positivity) (pow_nonneg hKG.le 3)
  have hnumA : 0 ≤ 4 * Csens * A.commonBound ^ 3 :=
    mul_nonneg (by positivity) (pow_nonneg A.commonBound_positive.le 3)
  -- rate comparisons at all bands up to `j`
  have hrate : ∀ᶠ x in lf, ∀ (i : Fin m), i ≤ j →
      Tspeed ≤ (A.test x.1).path.rate i x.2 := by
    have h := readyFilter_speed_ge_finset A
      (Finset.univ.filter (fun i : Fin m => i ≤ j)) Tspeed
    filter_upwards [h.filter_mono hl] with x hx i hi
    exact hx i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
  -- the side cosines of both families are small
  have hηG := uniform_side_rate_cos A G1 hlog e hK hW hN he (δ := εlow / 4) (by positivity)
  have hηG' : ∀ᶠ x in lf, ∀ sign (i : Fin m), i ≤ j →
      (P1 x.1).rate i x.2 * Real.cos (ecPhase (G1 x.1) sign i i x.2
        (((G1 x.1).room sign i).side x.2)) ≤ εlow / 4 := by
    filter_upwards [hηG.filter_mono hl, hstart] with x hx hst sign i hi
    simpa [ecPhase] using hx sign i (hst sign i hi).2
  have hηA := uniform_side_rate_cos A (fun q => (A.test q).geometry) (fun q => rfl)
    A.geometry_error A.geometry_bound hWA A.polylog_bound
    (fun q u hu => A.geometry_error_bound q u ((A.test q).cut_lt_of_commonStart_lt hu).le)
    (δ := εlow / 4) (by positivity)
  have hηA' : ∀ᶠ x in lf, ∀ sign (i : Fin m), i ≤ j →
      (A.test x.1).path.rate i x.2 * Real.cos (ecPhase (A.test x.1).geometry sign i i x.2
        (((A.test x.1).geometry.room sign i).side x.2)) ≤ εlow / 4 := by
    filter_upwards [hηA.filter_mono hl, hstart] with x hx hst sign i hi
    simpa [ecPhase] using hx sign i (hst sign i hi).1
  -- both vanishing errors are below one
  have herrA : ∀ᶠ x in lf, (A.test x.1).geometry.error.value x.2 < 1 := by
    filter_upwards [(readyFilter_of_atTop A
      (A.geometry_error.tends_zero.eventually (Iio_mem_nhds one_pos))).filter_mono hl, hstart]
      with x hx hst
    refine lt_of_le_of_lt (A.geometry_error_bound x.1 x.2 ((A.test x.1).cut_lt_of_commonStart_lt
      (by rw [← (A.test x.1).geometry.common_start true j]; exact (hst true j le_rfl).1)).le) (hx ?_)
    refine lt_of_le_of_lt (A.test x.1).geometry.path_start ?_
    rw [← (A.test x.1).geometry.common_start true j]
    exact (hst true j le_rfl).1
  have herrG : ∀ᶠ x in lf, (G1 x.1).error.value x.2 < 1 := by
    filter_upwards [(readyFilter_of_atTop A
      (e.tends_zero.eventually (Iio_mem_nhds one_pos))).filter_mono hl, hstart] with x hx hst
    refine lt_of_le_of_lt (he x.1 x.2
      (by rw [← (G1 x.1).common_start true j]; exact (hst true j le_rfl).2)) (hx ?_)
    refine lt_of_le_of_lt (A.test x.1).geometry.path_start ?_
    rw [← (A.test x.1).geometry.common_start true j]
    exact (hst true j le_rfl).1
  -- induction over the bands below `j`
  have hmain : ∀ N : ℕ, N ≤ j.val + 1 → ∀ᶠ x in lf,
      ∀ (i : Fin m), i.val < N → ∀ sign,
      ((A.test x.1).geometry.room sign i).good x.2 < ((G1 x.1).room sign i).side x.2 ∧
        ((G1 x.1).room sign i).good x.2 < ((A.test x.1).geometry.room sign i).side x.2 := by
    intro N
    induction N with
    | zero =>
      intro _
      exact Eventually.of_forall (fun x i hi => absurd hi (Nat.not_lt_zero i.val))
    | succ N ih =>
      intro hN
      have hprev := ih (by omega)
      have hNm : N < m := by omega
      have hiNj : (⟨N, hNm⟩ : Fin m) ≤ j := by
        rw [Fin.le_def]
        exact Nat.le_of_lt_succ hN
      filter_upwards [hprev, hstart, herrA, herrG, hηA', hηG', hrate, hsens]
        with x hprevx hstx herrAx herrGx hηAx hηGx hratex hsensx
      intro i hi sign
      by_cases hlt : i.val < N
      · exact hprevx i hlt sign
      · have hiv : i.val = N := by omega
        obtain rfl : i = ⟨N, hNm⟩ := Fin.ext hiv
        have hstartA : ((A.test x.1).geometry.room sign ⟨N, hNm⟩).start < x.2 :=
          (hstx sign ⟨N, hNm⟩ hiNj).1
        have hstartG : ((G1 x.1).room sign ⟨N, hNm⟩).start < x.2 :=
          (hstx sign ⟨N, hNm⟩ hiNj).2
        have hcommonA : (A.test x.1).geometry.commonStart < x.2 := by
          rw [← (A.test x.1).geometry.common_start sign ⟨N, hNm⟩]
          exact hstartA
        have hcommonG : (G1 x.1).commonStart < x.2 := by
          rw [← (G1 x.1).common_start sign ⟨N, hNm⟩]
          exact hstartG
        have hrateEqA : ∀ (i : Fin m) (u : ℝ),
            (A.test x.1).path.rate i u = (P1 x.1).rate i u := by
          intro i u
          simp only [FreePath.rate]
          rw [hlog x.1]
        have hrateEqG : ∀ (i : Fin m) (u : ℝ),
            (P1 x.1).rate i u = (A.test x.1).path.rate i u := by
          intro i u
          exact (hrateEqA i u).symm
        by_cases hle : ((G1 x.1).room sign ⟨N, hNm⟩).side x.2 ≤
            ((A.test x.1).geometry.room sign ⟨N, hNm⟩).side x.2
        · -- the foreign side is `G`'s side
          have hsideGpos : 0 < ((G1 x.1).room sign ⟨N, hNm⟩).side x.2 :=
            ec_side_pos _ hstartG
          have hupperA : ((A.test x.1).geometry.room sign ⟨N, hNm⟩).side x.2 <
              ((A.test x.1).geometry.room sign ⟨N, hNm⟩).upper x.2 :=
            ec_side_lt_upper _ hstartA
          have hmema : atHeight sign x.2 (((G1 x.1).room sign ⟨N, hNm⟩).side x.2) ∈
              ((A.test x.1).geometry.room sign ⟨N, hNm⟩).domain := by
            refine (ec_atHeight_mem_band_iff _ _ _).mpr ⟨hstartA, ?_, hle.trans_lt hupperA⟩
            by_cases hN0 : N = 0
            · have hray := (A.test x.1).geometry.root_ray ⟨N, hNm⟩ (by simp [hN0])
                sign x.2 hstartA
              have hmem0 : atHeight sign x.2 0 ∈
                  ((A.test x.1).geometry.room sign ⟨N, hNm⟩).domain := by
                simpa [atHeight] using hray
              have hlow := ((ec_atHeight_mem_band_iff _ _ _).1 hmem0).2.1
              linarith
            · have hNpos : 0 < N := Nat.pos_of_ne_zero hN0
              obtain ⟨p, hpval⟩ : ∃ p : Fin m, p.val = N - 1 :=
                ⟨⟨N - 1, by omega⟩, rfl⟩
              have hpm : p.val + 1 < m := by rw [hpval]; omega
              have hplt : p.val < N := by rw [hpval]; omega
              have hpiN : p ≤ (⟨N, hNm⟩ : Fin m) := by
                rw [Fin.le_def, hpval]
                omega
              have hpj : p ≤ j := hpiN.trans hiNj
              have hstartiA : ((A.test x.1).geometry.room sign p).start < x.2 :=
                (hstx sign p hpj).1
              have hipos : 0 < (⟨N, hNm⟩ : Fin m).val := hNpos
              have hloweq := (A.test x.1).geometry.entering_boundary sign ⟨N, hNm⟩ hipos x.2
                hcommonA
              have hpidx : (⟨(⟨N, hNm⟩ : Fin m).val - 1, by omega⟩ : Fin m) = p :=
                Fin.ext (by simp [hpval])
              simp only [hpidx] at hloweq
              have hprevGood : ((A.test x.1).geometry.room sign p).good x.2 <
                  ((G1 x.1).room sign p).side x.2 := (hprevx p hplt sign).1
              have hcon := (G1 x.1).contours_nested sign p hpm x.2 hcommonG
              have hidx : (⟨p.val + 1, hpm⟩ : Fin m) = ⟨N, hNm⟩ :=
                Fin.ext (by rw [Fin.val_mk]; rw [hpval]; omega)
              simp only [hidx] at hcon
              have hswi := ((G1 x.1).room sign p).side_positive x.2 (hstx sign p hpj).2
              have hbelow : ((G1 x.1).room sign p).side x.2 <
                  ((G1 x.1).room sign ⟨N, hNm⟩).good x.2 -
                    ((G1 x.1).room sign ⟨N, hNm⟩).collarWidth x.2 := by
                linarith [hcon, hswi]
              have hmid : ((G1 x.1).room sign ⟨N, hNm⟩).good x.2 -
                  ((G1 x.1).room sign ⟨N, hNm⟩).collarWidth x.2 <
                  ((G1 x.1).room sign ⟨N, hNm⟩).side x.2 :=
                ec_good_sub_collar_lt_side _ hstartG
              have hcw : 0 ≤ ((A.test x.1).geometry.room sign p).collarWidth x.2 :=
                (((A.test x.1).geometry.room sign p).collar_positive x.2 hstartiA).le
              rw [hloweq]
              linarith [hprevGood, hbelow, hmid, hcw]
          have hclose : ∀ (sign' : Bool) (j' : Fin m) (v' : ℝ),
              atHeight sign' x.2 v' ∈ ((A.test x.1).geometry.room sign' j').domain →
              atHeight sign' x.2 v' ∈ ((G1 x.1).room sign' j').domain → |v'| ≤ 1 →
              |ecPhase (A.test x.1).geometry sign' j' j' x.2 v' -
                ecPhase (G1 x.1) sign' j' j' x.2 v'| ≤
                Csens * (A.test x.1).path.rate j' x.2 * |v'| ^ 3 := by
            intro sign' j' v' hmA hmG hv1
            have him : |(atHeight sign' x.2 v').im| = |v'| := by
              rw [ec_atHeight_im, abs_mul]
              have hs : |lateralSign sign'| = 1 := by cases sign' <;> simp [lateralSign]
              rw [hs, one_mul]
            have hnorm := hsensx sign' j' j' (atHeight sign' x.2 v') le_rfl hmA hmG
              (by rw [him]; exact hv1) (ec_atHeight_re sign' x.2 v')
            rw [him] at hnorm
            refine le_trans ?_ hnorm
            have heq : ecPhase (A.test x.1).geometry sign' j' j' x.2 v' -
                ecPhase (G1 x.1) sign' j' j' x.2 v' =
                lateralSign sign' *
                  ((((A.test x.1).geometry.determination sign' j').logarithm j'
                      (atHeight sign' x.2 v')).im -
                   (((G1 x.1).determination sign' j').logarithm j'
                      (atHeight sign' x.2 v')).im) := by
              simp only [ecPhase]
              ring
            rw [heq, abs_mul]
            have hs : |lateralSign sign'| = 1 := by cases sign' <;> simp [lateralSign]
            rw [hs, one_mul]
            have hneg : (((A.test x.1).geometry.determination sign' j').logarithm j'
                  (atHeight sign' x.2 v')).im -
                (((G1 x.1).determination sign' j').logarithm j'
                  (atHeight sign' x.2 v')).im =
                -((((G1 x.1).determination sign' j').logarithm j' (atHeight sign' x.2 v') -
                  ((A.test x.1).geometry.determination sign' j').logarithm j'
                    (atHeight sign' x.2 v'))).im := by
              rw [Complex.sub_im]
              ring
            rw [hneg, abs_neg]
            exact Complex.abs_im_le_norm _
          have hΛ4 : 4 * Csens * K ^ 3 / (A.test x.1).geometry.epsilon ⟨N, hNm⟩ ≤
              (A.test x.1).path.rate ⟨N, hNm⟩ x.2 := by
            refine (div_le_div_of_nonneg_left hnumK hεlow
              (hεA x.1 ⟨N, hNm⟩ hiNj)).trans ?_
            exact hΛ4K_le.trans (hratex ⟨N, hNm⟩ hiNj)
          have hKΛ : K ≤ (A.test x.1).path.rate ⟨N, hNm⟩ x.2 :=
            hK_le.trans (hratex ⟨N, hNm⟩ hiNj)
          have hηc : (P1 x.1).rate ⟨N, hNm⟩ x.2 *
              Real.cos (ecPhase (G1 x.1) sign ⟨N, hNm⟩ ⟨N, hNm⟩ x.2
                (((G1 x.1).room sign ⟨N, hNm⟩).side x.2)) ≤
              (A.test x.1).geometry.epsilon ⟨N, hNm⟩ / 4 := by
            refine (hηGx sign ⟨N, hNm⟩ hiNj).trans ?_
            have hε := hεA x.1 ⟨N, hNm⟩ hiNj
            linarith
          have hbeat : ((A.test x.1).geometry.room sign ⟨N, hNm⟩).good x.2 <
              ((G1 x.1).room sign ⟨N, hNm⟩).side x.2 :=
            ec_good_lt_foreign_side (A.test x.1).geometry (G1 x.1) hrateEqA hC (hK x.1)
              hclose hstartA hstartG herrAx herrGx hmema rfl hsideGpos hηc hΛ4 hKΛ
          have hother : ((G1 x.1).room sign ⟨N, hNm⟩).good x.2 <
              ((A.test x.1).geometry.room sign ⟨N, hNm⟩).side x.2 :=
            (ec_good_lt_side _ hstartG).trans_le hle
          exact ⟨hbeat, hother⟩
        · -- the foreign side is the own geometry's side
          have hge : ((A.test x.1).geometry.room sign ⟨N, hNm⟩).side x.2 ≤
              ((G1 x.1).room sign ⟨N, hNm⟩).side x.2 := le_of_not_ge hle
          have hsideApos : 0 < ((A.test x.1).geometry.room sign ⟨N, hNm⟩).side x.2 :=
            ec_side_pos _ hstartA
          have hupperG : ((G1 x.1).room sign ⟨N, hNm⟩).side x.2 <
              ((G1 x.1).room sign ⟨N, hNm⟩).upper x.2 :=
            ec_side_lt_upper _ hstartG
          have hmema : atHeight sign x.2 (((A.test x.1).geometry.room sign ⟨N, hNm⟩).side x.2) ∈
              ((G1 x.1).room sign ⟨N, hNm⟩).domain := by
            refine (ec_atHeight_mem_band_iff _ _ _).mpr ⟨hstartG, ?_, hge.trans_lt hupperG⟩
            by_cases hN0 : N = 0
            · have hray := (G1 x.1).root_ray ⟨N, hNm⟩ (by simp [hN0]) sign x.2 hstartG
              have hmem0 : atHeight sign x.2 0 ∈
                  ((G1 x.1).room sign ⟨N, hNm⟩).domain := by
                simpa [atHeight] using hray
              have hlow := ((ec_atHeight_mem_band_iff _ _ _).1 hmem0).2.1
              linarith
            · have hNpos : 0 < N := Nat.pos_of_ne_zero hN0
              obtain ⟨p, hpval⟩ : ∃ p : Fin m, p.val = N - 1 :=
                ⟨⟨N - 1, by omega⟩, rfl⟩
              have hpm : p.val + 1 < m := by rw [hpval]; omega
              have hplt : p.val < N := by rw [hpval]; omega
              have hpiN : p ≤ (⟨N, hNm⟩ : Fin m) := by
                rw [Fin.le_def, hpval]
                omega
              have hpj : p ≤ j := hpiN.trans hiNj
              have hstartiG : ((G1 x.1).room sign p).start < x.2 :=
                (hstx sign p hpj).2
              have hipos : 0 < (⟨N, hNm⟩ : Fin m).val := hNpos
              have hloweq := (G1 x.1).entering_boundary sign ⟨N, hNm⟩ hipos x.2 hcommonG
              have hpidx : (⟨(⟨N, hNm⟩ : Fin m).val - 1, by omega⟩ : Fin m) = p :=
                Fin.ext (by simp [hpval])
              simp only [hpidx] at hloweq
              have hprevGood : ((G1 x.1).room sign p).good x.2 <
                  ((A.test x.1).geometry.room sign p).side x.2 := (hprevx p hplt sign).2
              have hcon := (A.test x.1).geometry.contours_nested sign p hpm x.2 hcommonA
              have hidx : (⟨p.val + 1, hpm⟩ : Fin m) = ⟨N, hNm⟩ :=
                Fin.ext (by rw [Fin.val_mk]; rw [hpval]; omega)
              simp only [hidx] at hcon
              have hswi := ((A.test x.1).geometry.room sign p).side_positive x.2
                (hstx sign p hpj).1
              have hbelow : ((A.test x.1).geometry.room sign p).side x.2 <
                  ((A.test x.1).geometry.room sign ⟨N, hNm⟩).good x.2 -
                    ((A.test x.1).geometry.room sign ⟨N, hNm⟩).collarWidth x.2 := by
                linarith [hcon, hswi]
              have hmid : ((A.test x.1).geometry.room sign ⟨N, hNm⟩).good x.2 -
                  ((A.test x.1).geometry.room sign ⟨N, hNm⟩).collarWidth x.2 <
                  ((A.test x.1).geometry.room sign ⟨N, hNm⟩).side x.2 :=
                ec_good_sub_collar_lt_side _ hstartA
              have hcw : 0 ≤ ((G1 x.1).room sign p).collarWidth x.2 :=
                (((G1 x.1).room sign p).collar_positive x.2 hstartiG).le
              rw [hloweq]
              linarith [hprevGood, hbelow, hmid, hcw]
          have hclose : ∀ (sign' : Bool) (j' : Fin m) (v' : ℝ),
              atHeight sign' x.2 v' ∈ ((G1 x.1).room sign' j').domain →
              atHeight sign' x.2 v' ∈ ((A.test x.1).geometry.room sign' j').domain →
              |v'| ≤ 1 →
              |ecPhase (G1 x.1) sign' j' j' x.2 v' -
                ecPhase (A.test x.1).geometry sign' j' j' x.2 v'| ≤
                Csens * (P1 x.1).rate j' x.2 * |v'| ^ 3 := by
            intro sign' j' v' hmG hmA hv1
            have him : |(atHeight sign' x.2 v').im| = |v'| := by
              rw [ec_atHeight_im, abs_mul]
              have hs : |lateralSign sign'| = 1 := by cases sign' <;> simp [lateralSign]
              rw [hs, one_mul]
            have hnorm := hsensx sign' j' j' (atHeight sign' x.2 v') le_rfl hmA hmG
              (by rw [him]; exact hv1) (ec_atHeight_re sign' x.2 v')
            rw [him, ← hrateEqG j' x.2] at hnorm
            refine le_trans ?_ hnorm
            have heq : ecPhase (G1 x.1) sign' j' j' x.2 v' -
                ecPhase (A.test x.1).geometry sign' j' j' x.2 v' =
                lateralSign sign' *
                  ((((G1 x.1).determination sign' j').logarithm j'
                      (atHeight sign' x.2 v')).im -
                   (((A.test x.1).geometry.determination sign' j').logarithm j'
                      (atHeight sign' x.2 v')).im) := by
              simp only [ecPhase]
              ring
            rw [heq, abs_mul]
            have hs : |lateralSign sign'| = 1 := by cases sign' <;> simp [lateralSign]
            rw [hs, one_mul, abs_sub_comm]
            have hneg : (((A.test x.1).geometry.determination sign' j').logarithm j'
                  (atHeight sign' x.2 v')).im -
                (((G1 x.1).determination sign' j').logarithm j'
                  (atHeight sign' x.2 v')).im =
                -((((G1 x.1).determination sign' j').logarithm j' (atHeight sign' x.2 v') -
                  ((A.test x.1).geometry.determination sign' j').logarithm j'
                    (atHeight sign' x.2 v'))).im := by
              rw [Complex.sub_im]
              ring
            rw [hneg, abs_neg]
            exact Complex.abs_im_le_norm _
          have hΛ4 : 4 * Csens * A.commonBound ^ 3 / (G1 x.1).epsilon ⟨N, hNm⟩ ≤
              (P1 x.1).rate ⟨N, hNm⟩ x.2 := by
            refine (div_le_div_of_nonneg_left hnumA hεlow
              (hεG x.1 ⟨N, hNm⟩ hiNj)).trans ?_
            exact hΛ4A_le.trans (by rw [← hrateEqA]; exact hratex ⟨N, hNm⟩ hiNj)
          have hKΛ : A.commonBound ≤ (P1 x.1).rate ⟨N, hNm⟩ x.2 :=
            hKA_le.trans (by rw [← hrateEqA]; exact hratex ⟨N, hNm⟩ hiNj)
          have hηc : (A.test x.1).path.rate ⟨N, hNm⟩ x.2 *
              Real.cos (ecPhase (A.test x.1).geometry sign ⟨N, hNm⟩ ⟨N, hNm⟩ x.2
                (((A.test x.1).geometry.room sign ⟨N, hNm⟩).side x.2)) ≤
              (G1 x.1).epsilon ⟨N, hNm⟩ / 4 := by
            refine (hηAx sign ⟨N, hNm⟩ hiNj).trans ?_
            have hε := hεG x.1 ⟨N, hNm⟩ hiNj
            linarith
          have hbeat : ((G1 x.1).room sign ⟨N, hNm⟩).good x.2 <
              ((A.test x.1).geometry.room sign ⟨N, hNm⟩).side x.2 :=
            ec_good_lt_foreign_side (G1 x.1) (A.test x.1).geometry hrateEqG hC
              (A.geometry_bound x.1) hclose hstartG hstartA herrGx herrAx hmema rfl
              hsideApos hηc hΛ4 hKΛ
          have hother : ((A.test x.1).geometry.room sign ⟨N, hNm⟩).good x.2 <
              ((G1 x.1).room sign ⟨N, hNm⟩).side x.2 :=
            (ec_good_lt_side _ hstartA).trans_le hge
          exact ⟨hother, hbeat⟩
  have hfin := hmain (j.val + 1) (by omega)
  filter_upwards [hfin] with x hx sign
  exact hx j (by omega) sign

end Hilbert16.Separation
