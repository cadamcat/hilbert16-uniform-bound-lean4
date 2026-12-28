import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.ComparisonGoodsPhases
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.ComparisonGoodsRooms
/-! # Points kept in the rooms of a later geometry, read through the phase of a wider one

A point `z` of band `j` of a given geometry `O` lies in the room of band `j` of a second geometry `S`. A third geometry
`X`, later than `S`, has its rooms inside those of `S` and the band logarithms of `S` at its good points; its angle at
band `j` is below that of `O` (over the rates) and its angle at band `j - 1` is at least `51 / 20` times that of `O`.
Then `z` lies in the room of band `j` of `X`, strictly above its collar of band `j - 1`. The comparison runs along the
vertical line through `z` in the rooms of `S`, where the band phase of `S` is strictly increasing: the good contours of
`X` are level sets of that phase (cosine `ε / Λ`), and the phase at `z` is that of `O`. Below its good contour of band
`j` the point has cosine at least that of `O`'s good contour; on the fringe of band `j - 1` of `O` its cosine is at most
`51 / 40` times `O`'s angle over the rate, and above the side of `O` the side point of `O` carries the comparison.
Nothing is asked of `X` beyond its contours at the line: the positions of `z` against `X` follow from `S`.
Source: `03-separation.tex:106–112,244–251,1065–1102,1128–1147`; `02-flags.tex:581–634`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.KeptRoomPoints

open Set Hilbert16.Blueprint Hilbert16.PackageProofs.FirstLeafProbeFamilies.CollarComparison.Goods

variable {m k : ℕ} {F : FlagSignature m k}

/-! ### Phases along one vertical line -/

/-- A phase moving at speed `Λ (1 ± e)` which has cosine `ε / Λ` at a height `g` has cosine at most
`ε / Λ + (1 + e) ε / (4 Λ)` at every height above `g - w`, for `w ≤ ε / (4 Λ ^ 2)`, as long as it stays in `[0, π]`. -/
theorem cos_le_of_near_good {φ f' : ℝ → ℝ} {a b g h w Λ e ε : ℝ}
    (hder : ∀ v ∈ Ioo a b, HasDerivAt φ (f' v) v)
    (hspeed : ∀ v ∈ Ioo a b, |f' v - Λ| ≤ e * Λ)
    (hΛ : 0 < Λ) (he0 : 0 ≤ e) (he : e ≤ 1) (hε : 0 ≤ ε)
    (hg : g ∈ Ioo a b) (hh : h ∈ Ioo a b) (hcollar : g - w < h) (hw : w ≤ ε / (4 * Λ ^ 2))
    (hcos : Real.cos (φ g) = ε / Λ) (hpos : 0 ≤ φ g) (hlt : φ h ≤ Real.pi) :
    Real.cos (φ h) ≤ ε / Λ + (1 + e) * (ε / (4 * Λ)) := by
  have mono : MonotoneOn φ (Ioo a b) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioo a b) (f' := f')
      (fun v hv => (hder v hv).continuousAt.continuousWithinAt) (fun v hv => ?_) (fun v hv => ?_)
    · rw [interior_Ioo] at hv ⊢
      exact (hder v hv).hasDerivWithinAt
    · rw [interior_Ioo] at hv
      have h1 := (abs_le.1 (hspeed v hv)).1
      have h2 : e * Λ ≤ Λ := by nlinarith
      linarith
  have hd : ∀ v ∈ Ioo a b, HasDerivAt (fun v => (1 + e) * Λ * v - φ v) ((1 + e) * Λ * 1 - f' v) v :=
    fun v hv => ((hasDerivAt_id' v).const_mul ((1 + e) * Λ)).sub (hder v hv)
  have lip : MonotoneOn (fun v => (1 + e) * Λ * v - φ v) (Ioo a b) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioo a b)
      (f' := fun v => (1 + e) * Λ * 1 - f' v)
      (fun v hv => (hd v hv).continuousAt.continuousWithinAt) (fun v hv => ?_) (fun v hv => ?_)
    · rw [interior_Ioo] at hv ⊢
      exact (hd v hv).hasDerivWithinAt
    · rw [interior_Ioo] at hv
      have h1 := (abs_le.1 (hspeed v hv)).2
      show 0 ≤ (1 + e) * Λ * 1 - f' v
      linarith
  have hq : 0 ≤ (1 + e) * (ε / (4 * Λ)) := by positivity
  rcases le_total g h with hgh | hhg
  · have h1 : φ g ≤ φ h := mono hg hh hgh
    have := Real.cos_le_cos_of_nonneg_of_le_pi hpos hlt h1
    linarith
  · have h1 : φ h ≤ φ g := mono hh hg hhg
    have h2 : (1 + e) * Λ * h - φ h ≤ (1 + e) * Λ * g - φ g := lip hh hg hhg
    have h3 : Λ * w ≤ ε / (4 * Λ) := by
      rw [le_div_iff₀ (by linarith)]
      have h4 := (le_div_iff₀ (by positivity)).1 hw
      calc Λ * w * (4 * Λ) = w * (4 * Λ ^ 2) := by ring
        _ ≤ ε := h4
    have h5 : (1 + e) * Λ * (g - h) ≤ (1 + e) * (ε / (4 * Λ)) := by
      have h6 : Λ * (g - h) ≤ Λ * w := mul_le_mul_of_nonneg_left (by linarith) hΛ.le
      calc (1 + e) * Λ * (g - h) = (1 + e) * (Λ * (g - h)) := by ring
        _ ≤ (1 + e) * (ε / (4 * Λ)) := mul_le_mul_of_nonneg_left (h6.trans h3) (by linarith)
    have h7 : φ g - φ h ≤ (1 + e) * (ε / (4 * Λ)) := by
      have : (1 + e) * Λ * (g - h) = (1 + e) * Λ * g - (1 + e) * Λ * h := by ring
      linarith
    have h8 := (abs_le.1 (Real.abs_cos_sub_cos_le (φ h) (φ g))).2
    rw [abs_sub_comm, abs_of_nonneg (by linarith : 0 ≤ φ g - φ h), hcos] at h8
    linarith

/-- A phase moving at speed `Λ (1 ± e)`, with cosine `ε / Λ` at a height `g` where it lies in `(0, π / 2)` and with
cosine at most `ε / (2 Λ)` at a height `h` where it lies in `[0, π]`, puts `h` above `g` by more than `ε / (4 Λ ^ 2)`. -/
theorem add_lt_of_cos_le_half {φ f' : ℝ → ℝ} {a b g h w Λ e ε : ℝ}
    (hder : ∀ v ∈ Ioo a b, HasDerivAt φ (f' v) v)
    (hspeed : ∀ v ∈ Ioo a b, |f' v - Λ| ≤ e * Λ)
    (hΛ : 0 < Λ) (he0 : 0 ≤ e) (he : e ≤ 1 / 10) (hε : 0 < ε)
    (hg : g ∈ Ioo a b) (hh : h ∈ Ioo a b)
    (hcg : Real.cos (φ g) = ε / Λ) (hpg : 0 < φ g ∧ φ g < Real.pi / 2)
    (hph : 0 ≤ φ h ∧ φ h ≤ Real.pi) (hch : Real.cos (φ h) ≤ ε / Λ / 2)
    (hw : w ≤ ε / (4 * Λ ^ 2)) :
    g + w < h := by
  have mono : MonotoneOn φ (Ioo a b) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioo a b) (f' := f')
      (fun v hv => (hder v hv).continuousAt.continuousWithinAt) (fun v hv => ?_) (fun v hv => ?_)
    · rw [interior_Ioo] at hv ⊢
      exact (hder v hv).hasDerivWithinAt
    · rw [interior_Ioo] at hv
      have h1 := (abs_le.1 (hspeed v hv)).1
      have h2 : e * Λ ≤ Λ := by nlinarith
      linarith
  have hd : ∀ v ∈ Ioo a b, HasDerivAt (fun v => (1 + e) * Λ * v - φ v) ((1 + e) * Λ * 1 - f' v) v :=
    fun v hv => ((hasDerivAt_id' v).const_mul ((1 + e) * Λ)).sub (hder v hv)
  have lip : MonotoneOn (fun v => (1 + e) * Λ * v - φ v) (Ioo a b) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioo a b)
      (f' := fun v => (1 + e) * Λ * 1 - f' v)
      (fun v hv => (hd v hv).continuousAt.continuousWithinAt) (fun v hv => ?_) (fun v hv => ?_)
    · rw [interior_Ioo] at hv ⊢
      exact (hd v hv).hasDerivWithinAt
    · rw [interior_Ioo] at hv
      have h1 := (abs_le.1 (hspeed v hv)).2
      show 0 ≤ (1 + e) * Λ * 1 - f' v
      linarith
  have htpos : 0 < ε / Λ := div_pos hε hΛ
  have hphase : φ g < φ h := by
    by_contra hle
    push_neg at hle
    have := Real.cos_le_cos_of_nonneg_of_le_pi hph.1 (by linarith [Real.pi_pos, hpg.2]) hle
    linarith
  have hlt : g < h := by
    by_contra hle
    push_neg at hle
    have := mono hh hg hle
    linarith
  have hheight : φ h - φ g ≤ (1 + e) * Λ * (h - g) := by
    have h3 : (1 + e) * Λ * g - φ g ≤ (1 + e) * Λ * h - φ h := lip hg hh hlt.le
    have : (1 + e) * Λ * (h - g) = (1 + e) * Λ * h - (1 + e) * Λ * g := by ring
    linarith
  have hdiff : ε / Λ / 2 ≤ φ h - φ g := by
    have h' := (abs_le.1 (Real.abs_cos_sub_cos_le (φ g) (φ h))).2
    rw [hcg, abs_sub_comm, abs_of_pos (by linarith : 0 < φ h - φ g)] at h'
    linarith
  have a1 : Λ * w ≤ ε / Λ / 4 := by
    have h1 : w * (4 * Λ ^ 2) ≤ ε := (le_div_iff₀ (by positivity)).1 hw
    have h2 : Λ * w * (4 * Λ) ≤ ε := by nlinarith
    have h3 : Λ * w ≤ ε / (4 * Λ) := (le_div_iff₀ (by positivity)).2 h2
    have h4 : ε / (4 * Λ) = ε / Λ / 4 := by ring
    linarith
  have hsum : (1 + e) * Λ * w < ε / Λ / 2 := by
    nlinarith [mul_nonneg he0 (sub_nonneg.2 a1), mul_nonneg (sub_nonneg.2 he) htpos.le]
  have hX : (1 + e) * Λ * w < (1 + e) * Λ * (h - g) := by linarith
  have hpos : 0 < (1 + e) * Λ := mul_pos (by linarith) hΛ
  have := lt_of_mul_lt_mul_left hX hpos.le
  linarith

/-! ### The slices of the rooms -/

theorem slice_of_mem {sign : Bool} {B : BandRoom sign} {u v : ℝ} (h : atHeight sign u v ∈ B.domain) :
    B.start < u ∧ v ∈ Ioo (B.lower u) (B.upper u) := by
  obtain ⟨h1, h2, h3⟩ := (ec_atHeight_mem_band_iff B u v).mp h
  exact ⟨h1, h2, h3⟩

theorem mem_of_slice {sign : Bool} {B : BandRoom sign} {u v : ℝ} (hu : B.start < u)
    (hv : v ∈ Ioo (B.lower u) (B.upper u)) : atHeight sign u v ∈ B.domain :=
  (ec_atHeight_mem_band_iff B u v).mpr ⟨hu, hv.1, hv.2⟩

theorem phase_eq_of_logarithm {P P' : FreePath F} {G : AngularGeometry P} {G' : AngularGeometry P'} {sign : Bool}
    {j : Fin m} {u v : ℝ}
    (same : (G.determination sign j).logarithm j (atHeight sign u v) =
      (G'.determination sign j).logarithm j (atHeight sign u v)) :
    ecPhase G sign j j u v = ecPhase G' sign j j u v := by
  unfold ecPhase
  rw [same]

/-- The good phase of a geometry lies in `(0, π / 2)` and has cosine its angle over the rate. -/
theorem good_phase_facts {P : FreePath F} (G : AngularGeometry P) (sign : Bool) (j : Fin m) {u : ℝ}
    (hu : (G.room sign j).start < u) :
    0 < ecPhase G sign j j u ((G.room sign j).good u) ∧
      ecPhase G sign j j u ((G.room sign j).good u) < Real.pi / 2 ∧
      Real.cos (ecPhase G sign j j u ((G.room sign j).good u)) = G.epsilon j / P.rate j u := by
  have hphase := G.good_phase sign j u hu
  refine ⟨hphase.1, hphase.2, ?_⟩
  rw [ec_cos_phase]
  exact G.good_equation sign j u hu

/-! ### Below the good contour of the later geometry at the band of the point -/

/-- A point of the room of band `j` of `O` at or below its good contour, at a nonnegative height, which lies in the
room of band `j` of `S` with the band logarithm of `O`, lies strictly below the good contour of band `j` of `X` when the
good point of `X` lies in the room of `S` with the band logarithm of `S` and the angle of `X` over its rate is below
that of `O`. -/
theorem lt_good_of_wider {P P' P'' : FreePath F} (O : AngularGeometry P) (S : AngularGeometry P')
    (X : AngularGeometry P'') (sign : Bool) (j : Fin m) {u h : ℝ}
    (hzO : atHeight sign u h ∈ (O.room sign j).domain) (belowO : h ≤ (O.room sign j).good u) (h0 : 0 ≤ h)
    (hzS : atHeight sign u h ∈ (S.room sign j).domain)
    (sameZ : (O.determination sign j).logarithm j (atHeight sign u h) =
      (S.determination sign j).logarithm j (atHeight sign u h))
    (hstX : (X.room sign j).start < u)
    (goodS : atHeight sign u ((X.room sign j).good u) ∈ (S.room sign j).domain)
    (sameG : (X.determination sign j).logarithm j (atHeight sign u ((X.room sign j).good u)) =
      (S.determination sign j).logarithm j (atHeight sign u ((X.room sign j).good u)))
    (angle : X.epsilon j / P''.rate j u < O.epsilon j / P.rate j u)
    (errO : O.error.value u < 1) (errS : S.error.value u < 1) :
    h < (X.room sign j).good u := by
  obtain ⟨hstO, hhO⟩ := slice_of_mem hzO
  obtain ⟨hstS, hhS⟩ := slice_of_mem hzS
  obtain ⟨-, hgS⟩ := slice_of_mem goodS
  obtain ⟨-, hgO⟩ := slice_of_mem (ec_good_height_mem_band (O.room sign j) hstO)
  obtain ⟨posO, ltO, cosO⟩ := good_phase_facts O sign j hstO
  obtain ⟨posX, -, cosX⟩ := good_phase_facts X sign j hstX
  have monoO := (ec_phase_strictMonoOn O hstO (le_refl j) errO).monotoneOn
  have monoS := ec_phase_strictMonoOn S hstS (le_refl j) errS
  have φ0 : 0 ≤ ecPhase O sign j j u h := ec_phase_nonneg O hzO (le_refl j) h0 errO.le
  have φle : ecPhase O sign j j u h ≤ ecPhase O sign j j u ((O.room sign j).good u) := monoO hhO hgO belowO
  have cosZ : O.epsilon j / P.rate j u ≤ Real.cos (ecPhase O sign j j u h) :=
    cosO ▸ Real.cos_le_cos_of_nonneg_of_le_pi φ0 (by linarith [Real.pi_pos]) φle
  have hSZ : ecPhase S sign j j u h = ecPhase O sign j j u h := (phase_eq_of_logarithm sameZ).symm
  have hSG : ecPhase S sign j j u ((X.room sign j).good u) = ecPhase X sign j j u ((X.room sign j).good u) :=
    (phase_eq_of_logarithm sameG).symm
  by_contra hle
  push_neg at hle
  have φSle : ecPhase S sign j j u ((X.room sign j).good u) ≤ ecPhase S sign j j u h :=
    monoS.monotoneOn hgS hhS hle
  have := Real.cos_le_cos_of_nonneg_of_le_pi (by rw [hSG]; exact posX.le)
    (by rw [hSZ]; linarith [Real.pi_pos]) φSle
  rw [hSZ, hSG, cosX] at this
  linarith

/-! ### Above the collar of the later geometry at the previous band -/

/-- A point of the room of band `i` of `S`, at a nonnegative height, where the band phase of `S` has cosine at most half
the angle of `X` over the rate, lies strictly above the collar of band `i` of `X` when the good point of `X` lies in the
room of `S` with the band logarithm of `S` and the rates of `X` and `S` agree. -/
theorem good_add_collar_lt_of_wider {P' P'' : FreePath F} (S : AngularGeometry P') (X : AngularGeometry P'')
    (sign : Bool) (i : Fin m) {u h : ℝ}
    (hzS : atHeight sign u h ∈ (S.room sign i).domain) (h0 : 0 ≤ h)
    (hstX : (X.room sign i).start < u)
    (goodS : atHeight sign u ((X.room sign i).good u) ∈ (S.room sign i).domain)
    (sameG : (X.determination sign i).logarithm i (atHeight sign u ((X.room sign i).good u)) =
      (S.determination sign i).logarithm i (atHeight sign u ((X.room sign i).good u)))
    (rate : P''.rate i u = P'.rate i u)
    (cosZ : P'.rate i u * Real.cos (ecPhase S sign i i u h) ≤ X.epsilon i / 2)
    (errS : S.error.value u ≤ 1 / 10) :
    (X.room sign i).good u + (X.room sign i).collarWidth u < h := by
  obtain ⟨hstS, hhS⟩ := slice_of_mem hzS
  obtain ⟨-, hgS⟩ := slice_of_mem goodS
  obtain ⟨posX, ltX, cosX⟩ := good_phase_facts X sign i hstX
  have hSG : ecPhase S sign i i u ((X.room sign i).good u) = ecPhase X sign i i u ((X.room sign i).good u) :=
    (phase_eq_of_logarithm sameG).symm
  have hΛ : 0 < P'.rate i u := S.rates_positive sign i u hstS
  have hεX := X.epsilon_positive i
  have errS' : S.error.value u < 1 := by linarith
  have hmem : ∀ v ∈ Ioo ((S.room sign i).lower u) ((S.room sign i).upper u),
      atHeight sign u v ∈ (S.room sign i).domain := fun v hv => mem_of_slice hstS hv
  refine add_lt_of_cos_le_half (φ := ecPhase S sign i i u)
    (f' := fun v => fderiv ℝ (fun w => ((S.determination sign i).logarithm i w).im) (atHeight sign u v) Complex.I)
    (fun v hv => ec_hasDerivAt_phase S (hmem v hv))
    (fun v hv => by
      have := S.angular_speed sign i i (atHeight sign u v) le_rfl (hmem v hv)
      rw [ec_atHeight_re] at this
      exact this)
    hΛ (S.error.nonnegative u) errS hεX hgS hhS (by rw [hSG, cosX, rate]) (by rw [hSG]; exact ⟨posX, ltX⟩)
    ⟨ec_phase_nonneg S hzS (le_refl i) h0 errS'.le,
      (ec_phase_lt_pi_div_two S hzS (le_refl i) errS').le.trans (by linarith [Real.pi_pos])⟩ ?_ ?_
  · rw [le_div_iff₀ two_pos, le_div_iff₀ hΛ]
    nlinarith [cosZ]
  · rw [← rate]
    exact X.collar_width_quarter sign i u hstX

/-- The fringe bound: on the fringe of band `i` of a geometry its band phase has cosine at most `51 / 40` times its
angle over the rate. -/
theorem cos_le_of_fringe {P : FreePath F} (O : AngularGeometry P) (sign : Bool) (i : Fin m) {u h : ℝ}
    (hz : atHeight sign u h ∈ (O.room sign i).domain)
    (above : (O.room sign i).good u - (O.room sign i).collarWidth u < h) (errO : O.error.value u ≤ 1 / 10) :
    Real.cos (ecPhase O sign i i u h) ≤ 51 / 40 * (O.epsilon i / P.rate i u) := by
  obtain ⟨hstO, hhO⟩ := slice_of_mem hz
  obtain ⟨-, hgO⟩ := slice_of_mem (ec_good_height_mem_band (O.room sign i) hstO)
  obtain ⟨posO, -, cosO⟩ := good_phase_facts O sign i hstO
  have hΛ : 0 < P.rate i u := O.rates_positive sign i u hstO
  have hεO := O.epsilon_positive i
  have he0 := O.error.nonnegative u
  have hmem : ∀ v ∈ Ioo ((O.room sign i).lower u) ((O.room sign i).upper u),
      atHeight sign u v ∈ (O.room sign i).domain := fun v hv => mem_of_slice hstO hv
  have bound := cos_le_of_near_good (φ := ecPhase O sign i i u)
    (f' := fun v => fderiv ℝ (fun w => ((O.determination sign i).logarithm i w).im) (atHeight sign u v) Complex.I)
    (fun v hv => ec_hasDerivAt_phase O (hmem v hv))
    (fun v hv => by
      have := O.angular_speed sign i i (atHeight sign u v) le_rfl (hmem v hv)
      rw [ec_atHeight_re] at this
      exact this)
    hΛ he0 (by linarith) hεO.le hgO hhO above (O.collar_width_quarter sign i u hstO) cosO posO.le
    ((ec_phase_lt_pi_div_two O hz (le_refl i) (by linarith)).le.trans (by linarith [Real.pi_pos]))
  have hq : 0 < O.epsilon i / P.rate i u := div_pos hεO hΛ
  have h1 : O.epsilon i / (4 * P.rate i u) = O.epsilon i / P.rate i u / 4 := by ring
  rw [h1] at bound
  nlinarith

/-- A point above `O`'s collar of band `j - 1` from below, at a nonnegative height in the room of band `j` of `S`, lies
strictly above the collar of band `j - 1` of `X`, when `X`'s room of band `j - 1` lies in `S`'s with the band logarithm
of `S` at its good point, the rates agree, the angle of `X` at band `j - 1` over the rate is at least `51 / 20` times
that of `O`, and the cosine of `O`'s phase at its side point is at most half the angle of `X` over the rate. `O` and `S`
have the same band logarithm at the point when it lies in both rooms of band `j - 1`; only when the point lies above
`O`'s room of band `j - 1` is the side point of `O` read: above the lower edge of `S`'s room, with the band logarithm
of `S`. -/
theorem good_add_collar_lt_of_source {P P' P'' : FreePath F} (O : AngularGeometry P) (S : AngularGeometry P')
    (X : AngularGeometry P'') (sign : Bool) (j : Fin m) (hj : 0 < j.val) {u h : ℝ}
    (lowO : (O.room sign ⟨j.val - 1, by omega⟩).good u - (O.room sign ⟨j.val - 1, by omega⟩).collarWidth u < h)
    (hstO : O.commonStart < u) (h0 : 0 ≤ h)
    (hzS : atHeight sign u h ∈ (S.room sign j).domain)
    (sameZ : atHeight sign u h ∈ (O.room sign ⟨j.val - 1, by omega⟩).domain →
      atHeight sign u h ∈ (S.room sign ⟨j.val - 1, by omega⟩).domain →
      (O.determination sign ⟨j.val - 1, by omega⟩).logarithm ⟨j.val - 1, by omega⟩ (atHeight sign u h) =
        (S.determination sign ⟨j.val - 1, by omega⟩).logarithm ⟨j.val - 1, by omega⟩ (atHeight sign u h))
    (sideS : (O.room sign ⟨j.val - 1, by omega⟩).upper u ≤ h →
      (S.room sign ⟨j.val - 1, by omega⟩).lower u < (O.room sign ⟨j.val - 1, by omega⟩).side u)
    (sameW : (O.room sign ⟨j.val - 1, by omega⟩).upper u ≤ h →
      atHeight sign u ((O.room sign ⟨j.val - 1, by omega⟩).side u) ∈ (S.room sign ⟨j.val - 1, by omega⟩).domain →
      (O.determination sign ⟨j.val - 1, by omega⟩).logarithm ⟨j.val - 1, by omega⟩
          (atHeight sign u ((O.room sign ⟨j.val - 1, by omega⟩).side u)) =
        (S.determination sign ⟨j.val - 1, by omega⟩).logarithm ⟨j.val - 1, by omega⟩
          (atHeight sign u ((O.room sign ⟨j.val - 1, by omega⟩).side u)))
    (hstX : (X.room sign ⟨j.val - 1, by omega⟩).start < u)
    (roomsXS : (X.room sign ⟨j.val - 1, by omega⟩).domain ⊆ (S.room sign ⟨j.val - 1, by omega⟩).domain)
    (sameG : (X.determination sign ⟨j.val - 1, by omega⟩).logarithm ⟨j.val - 1, by omega⟩
        (atHeight sign u ((X.room sign ⟨j.val - 1, by omega⟩).good u)) =
      (S.determination sign ⟨j.val - 1, by omega⟩).logarithm ⟨j.val - 1, by omega⟩
        (atHeight sign u ((X.room sign ⟨j.val - 1, by omega⟩).good u)))
    (rateOS : P'.rate ⟨j.val - 1, by omega⟩ u = P.rate ⟨j.val - 1, by omega⟩ u)
    (rateXS : P''.rate ⟨j.val - 1, by omega⟩ u = P'.rate ⟨j.val - 1, by omega⟩ u)
    (ratio : 51 / 20 * (O.epsilon ⟨j.val - 1, by omega⟩ / P.rate ⟨j.val - 1, by omega⟩ u) ≤
      X.epsilon ⟨j.val - 1, by omega⟩ / P.rate ⟨j.val - 1, by omega⟩ u)
    (sideCos : P.rate ⟨j.val - 1, by omega⟩ u *
      Real.cos (ecPhase O sign ⟨j.val - 1, by omega⟩ ⟨j.val - 1, by omega⟩ u
        ((O.room sign ⟨j.val - 1, by omega⟩).side u)) ≤ X.epsilon ⟨j.val - 1, by omega⟩ / 2)
    (errO : O.error.value u ≤ 1 / 10) (errS : S.error.value u ≤ 1 / 10) :
    (X.room sign ⟨j.val - 1, by omega⟩).good u + (X.room sign ⟨j.val - 1, by omega⟩).collarWidth u < h := by
  set i : Fin m := ⟨j.val - 1, by omega⟩ with hi
  obtain ⟨hstSj, hhSj⟩ := slice_of_mem hzS
  have hstS : S.commonStart < u := by rw [← S.common_start sign j]; exact hstSj
  have hstSi : (S.room sign i).start < u := by rw [S.common_start sign i]; exact hstS
  have hstOi : (O.room sign i).start < u := by rw [O.common_start sign i]; exact hstO
  have hgX : atHeight sign u ((X.room sign i).good u) ∈ (S.room sign i).domain :=
    roomsXS (ec_good_height_mem_band (X.room sign i) hstX)
  have hΛ : 0 < P.rate i u := O.rates_positive sign i u hstOi
  have ordO := (O.room sign i).ordered u hstOi
  have cwO := (O.room sign i).collar_positive u hstOi
  have swO := (O.room sign i).side_positive u hstOi
  have goodO := (O.room sign i).collar_small u hstOi
  have side0 : 0 ≤ (O.room sign i).side u := by linarith [goodO.1, ordO.2.1]
  -- the lower edge of `S`'s room of band `j` lies above that of band `i`
  have lowerS : (S.room sign i).lower u < h := by
    have entering := S.entering_boundary sign j hj u hstS
    have ord := (S.room sign i).ordered u hstSi
    have : (S.room sign j).lower u < h := hhSj.1
    rw [entering] at this
    linarith [ord.1]
  -- the top of `X`'s collar of band `i` lies in `S`'s room of band `i`
  have topS : atHeight sign u ((X.room sign i).good u + (X.room sign i).collarWidth u) ∈ (S.room sign i).domain := by
    apply roomsXS
    apply mem_of_slice hstX
    have ord := (X.room sign i).ordered u hstX
    have cw := (X.room sign i).collar_positive u hstX
    have sw := (X.room sign i).side_positive u hstX
    exact ⟨by linarith [ord.1], by linarith [ord.2.1, ord.2.2]⟩
  rcases le_or_gt ((S.room sign i).upper u) h with highS | lowS
  · -- above `S`'s room of band `i`
    exact (slice_of_mem topS).2.2.trans_le highS
  have hzSi : atHeight sign u h ∈ (S.room sign i).domain := mem_of_slice hstSi ⟨lowerS, lowS⟩
  rcases lt_or_ge h ((O.room sign i).upper u) with inO | aboveO
  · -- in `O`'s room of band `i`: the point itself carries the comparison
    have hzOi : atHeight sign u h ∈ (O.room sign i).domain :=
      mem_of_slice hstOi ⟨by linarith [ordO.1], inO⟩
    have hSZ : ecPhase S sign i i u h = ecPhase O sign i i u h :=
      (phase_eq_of_logarithm (sameZ hzOi hzSi)).symm
    refine good_add_collar_lt_of_wider S X sign i hzSi h0 hstX hgX sameG rateXS ?_ errS
    rw [hSZ, rateOS]
    rcases le_or_gt h ((O.room sign i).side u) with fringe | aboveSide
    · -- on `O`'s fringe of band `i`
      have bound := cos_le_of_fringe O sign i hzOi lowO errO
      have hcosRate : P.rate i u * Real.cos (ecPhase O sign i i u h) ≤
          P.rate i u * (51 / 40 * (O.epsilon i / P.rate i u)) := mul_le_mul_of_nonneg_left bound hΛ.le
      have hratio := mul_le_mul_of_nonneg_left ratio hΛ.le
      have hX : P.rate i u * (X.epsilon i / P.rate i u) = X.epsilon i := mul_div_cancel₀ _ hΛ.ne'
      have hO : P.rate i u * (O.epsilon i / P.rate i u) = O.epsilon i := mul_div_cancel₀ _ hΛ.ne'
      nlinarith
    · -- above `O`'s side, inside its room: the phase is past the side phase
      have hwO : atHeight sign u ((O.room sign i).side u) ∈ (O.room sign i).domain :=
        ec_side_height_mem_band (O.room sign i) hstOi
      have errO' : O.error.value u < 1 := by linarith
      have mono := ec_phase_strictMonoOn O hstOi (le_refl i) errO'
      have φlt : ecPhase O sign i i u ((O.room sign i).side u) < ecPhase O sign i i u h :=
        mono (slice_of_mem hwO).2 (slice_of_mem hzOi).2 aboveSide
      have φ0 : 0 ≤ ecPhase O sign i i u ((O.room sign i).side u) :=
        ec_phase_nonneg O hwO (le_refl i) side0 errO'.le
      have φπ : ecPhase O sign i i u h ≤ Real.pi :=
        (ec_phase_lt_pi_div_two O hzOi (le_refl i) errO').le.trans (by linarith [Real.pi_pos])
      have hcos := Real.cos_le_cos_of_nonneg_of_le_pi φ0 φπ φlt.le
      have := mul_le_mul_of_nonneg_left hcos hΛ.le
      linarith
  · -- above `O`'s room of band `i`: the side point carries the comparison
    set w := (O.room sign i).side u with hw
    have hwO : atHeight sign u w ∈ (O.room sign i).domain := ec_side_height_mem_band (O.room sign i) hstOi
    have hwS : atHeight sign u w ∈ (S.room sign i).domain :=
      mem_of_slice hstSi ⟨sideS aboveO, by linarith [ordO.2.2]⟩
    have hSW : ecPhase S sign i i u w = ecPhase O sign i i u w :=
      (phase_eq_of_logarithm (sameW aboveO hwS)).symm
    have := good_add_collar_lt_of_wider S X sign i hwS side0 hstX hgX sameG rateXS
      (by rw [hSW, rateOS]; exact sideCos) errS
    linarith [ordO.2.2]

/-! ### In the room of the later geometry -/

/-- A point at a height strictly above the collar of band `j - 1` of a geometry and strictly below its good contour of
band `j`, beyond its start, lies in its room of band `j`. -/
theorem mem_room_of_between {P'' : FreePath F} (X : AngularGeometry P'') (sign : Bool) (j : Fin m) (hj : 0 < j.val)
    {u h : ℝ} (hst : X.commonStart < u)
    (low : (X.room sign ⟨j.val - 1, by omega⟩).good u + (X.room sign ⟨j.val - 1, by omega⟩).collarWidth u < h)
    (up : h < (X.room sign j).good u) :
    atHeight sign u h ∈ (X.room sign j).domain := by
  have hstj : (X.room sign j).start < u := by rw [X.common_start sign j]; exact hst
  apply mem_of_slice hstj
  have entering := X.entering_boundary sign j hj u hst
  have cw := (X.room sign ⟨j.val - 1, by omega⟩).collar_positive u (by rw [X.common_start]; exact hst)
  have ord := (X.room sign j).ordered u hstj
  have cwj := (X.room sign j).collar_positive u hstj
  have swj := (X.room sign j).side_positive u hstj
  refine ⟨?_, by linarith [ord.2.1, ord.2.2]⟩
  rw [entering]
  linarith

/-- The room of band `0` of a later geometry keeps a point below its good contour and above its lower edge. -/
theorem mem_room_zero {P'' : FreePath F} (X : AngularGeometry P'') (sign : Bool) (j : Fin m) {u h : ℝ}
    (hst : (X.room sign j).start < u) (low : (X.room sign j).lower u < h) (up : h < (X.room sign j).good u) :
    atHeight sign u h ∈ (X.room sign j).domain := by
  apply mem_of_slice hst
  have ord := (X.room sign j).ordered u hst
  have cwj := (X.room sign j).collar_positive u hst
  have swj := (X.room sign j).side_positive u hst
  exact ⟨low, by linarith [ord.2.1, ord.2.2]⟩

/-- The kept point, `j > 0`: a point of the room of band `j` of `O` at or below its good contour, at a nonnegative height,
in the room of band `j` of `S`, lies in the room of band `j` of a later geometry `X`, strictly above its collar of band
`j - 1` and strictly below its good contour of band `j`. Read of `X`: its rooms of bands `j - 1` and `j` inside those
of `S` with the band logarithms of `S` at its good points, its rates those of `S`, its angle at band `j` over the rate
below that of `O` and at band `j - 1` at least `51 / 20` times that of `O`, with the cosine of `O`'s side phase at most
half its angle over the rate. -/
theorem mem_room_of_source {P P' P'' : FreePath F} (O : AngularGeometry P) (S : AngularGeometry P')
    (X : AngularGeometry P'') (sign : Bool) (j : Fin m) (hj : 0 < j.val) {u h : ℝ}
    (hzO : atHeight sign u h ∈ (O.room sign j).domain) (belowO : h ≤ (O.room sign j).good u) (h0 : 0 ≤ h)
    (hzS : atHeight sign u h ∈ (S.room sign j).domain)
    (sameZ : (O.determination sign j).logarithm j (atHeight sign u h) =
      (S.determination sign j).logarithm j (atHeight sign u h))
    (sameZ' : atHeight sign u h ∈ (O.room sign ⟨j.val - 1, by omega⟩).domain →
      atHeight sign u h ∈ (S.room sign ⟨j.val - 1, by omega⟩).domain →
      (O.determination sign ⟨j.val - 1, by omega⟩).logarithm ⟨j.val - 1, by omega⟩ (atHeight sign u h) =
        (S.determination sign ⟨j.val - 1, by omega⟩).logarithm ⟨j.val - 1, by omega⟩ (atHeight sign u h))
    (sideS : (O.room sign ⟨j.val - 1, by omega⟩).upper u ≤ h →
      (S.room sign ⟨j.val - 1, by omega⟩).lower u < (O.room sign ⟨j.val - 1, by omega⟩).side u)
    (sameW : (O.room sign ⟨j.val - 1, by omega⟩).upper u ≤ h →
      atHeight sign u ((O.room sign ⟨j.val - 1, by omega⟩).side u) ∈ (S.room sign ⟨j.val - 1, by omega⟩).domain →
      (O.determination sign ⟨j.val - 1, by omega⟩).logarithm ⟨j.val - 1, by omega⟩
          (atHeight sign u ((O.room sign ⟨j.val - 1, by omega⟩).side u)) =
        (S.determination sign ⟨j.val - 1, by omega⟩).logarithm ⟨j.val - 1, by omega⟩
          (atHeight sign u ((O.room sign ⟨j.val - 1, by omega⟩).side u)))
    (hstX : X.commonStart < u)
    (roomsXS : ∀ l : Fin m, l = j ∨ l.val + 1 = j.val → (X.room sign l).domain ⊆ (S.room sign l).domain)
    (sameG : ∀ l : Fin m, l = j ∨ l.val + 1 = j.val →
      (X.determination sign l).logarithm l (atHeight sign u ((X.room sign l).good u)) =
        (S.determination sign l).logarithm l (atHeight sign u ((X.room sign l).good u)))
    (rateOS : ∀ l : Fin m, P'.rate l u = P.rate l u) (rateXS : ∀ l : Fin m, P''.rate l u = P'.rate l u)
    (angle : X.epsilon j / P.rate j u < O.epsilon j / P.rate j u)
    (ratio : 51 / 20 * (O.epsilon ⟨j.val - 1, by omega⟩ / P.rate ⟨j.val - 1, by omega⟩ u) ≤
      X.epsilon ⟨j.val - 1, by omega⟩ / P.rate ⟨j.val - 1, by omega⟩ u)
    (sideCos : P.rate ⟨j.val - 1, by omega⟩ u *
      Real.cos (ecPhase O sign ⟨j.val - 1, by omega⟩ ⟨j.val - 1, by omega⟩ u
        ((O.room sign ⟨j.val - 1, by omega⟩).side u)) ≤ X.epsilon ⟨j.val - 1, by omega⟩ / 2)
    (errO : O.error.value u ≤ 1 / 10) (errS : S.error.value u ≤ 1 / 10) :
    atHeight sign u h ∈ (X.room sign j).domain ∧
      (X.room sign ⟨j.val - 1, by omega⟩).good u + (X.room sign ⟨j.val - 1, by omega⟩).collarWidth u < h ∧
      h < (X.room sign j).good u := by
  have hi : (⟨j.val - 1, by omega⟩ : Fin m).val + 1 = j.val := by simp only; omega
  obtain ⟨hstOj, hhO⟩ := slice_of_mem hzO
  have hstO : O.commonStart < u := by rw [← O.common_start sign j]; exact hstOj
  have lowO : (O.room sign ⟨j.val - 1, by omega⟩).good u - (O.room sign ⟨j.val - 1, by omega⟩).collarWidth u < h := by
    have entering := O.entering_boundary sign j hj u hstO
    rw [← entering]
    exact hhO.1
  have hstXj : (X.room sign j).start < u := by rw [X.common_start sign j]; exact hstX
  have hstXi : (X.room sign ⟨j.val - 1, by omega⟩).start < u := by rw [X.common_start]; exact hstX
  have low := good_add_collar_lt_of_source O S X sign j hj lowO hstO h0 hzS sameZ' sideS sameW hstXi
    (roomsXS _ (Or.inr hi)) (sameG _ (Or.inr hi)) (rateOS _) (rateXS _) ratio sideCos errO errS
  have up := lt_good_of_wider O S X sign j hzO belowO h0 hzS sameZ hstXj
    (roomsXS j (Or.inl rfl) (ec_good_height_mem_band (X.room sign j) hstXj)) (sameG j (Or.inl rfl))
    (by rw [rateXS j, rateOS j]; exact angle) (by linarith) (by linarith)
  exact ⟨mem_room_of_between X sign j hj hstX low up, low, up⟩

/-- The lower edge of the room of the first band lies below the real ray. -/
theorem lower_zero_neg {P'' : FreePath F} (X : AngularGeometry P'') (sign : Bool) (j : Fin m) (hj : j.val = 0)
    {u : ℝ} (hst : (X.room sign j).start < u) : (X.room sign j).lower u < 0 := by
  have h := (X.root_ray j hj sign u hst).2.1
  simpa [signedHeight] using h

/-- The kept point, `j = 0`: a point of the room of the first band of `O` at or below its good contour, at a nonnegative
height, in the room of `S`, lies in the room of the first band of a later geometry `X`, strictly below its good contour,
when `X`'s room lies in `S`'s with the band logarithm of `S` at its good point and its angle over the rate is below
`O`'s. -/
theorem mem_room_zero_of_source {P P' P'' : FreePath F} (O : AngularGeometry P) (S : AngularGeometry P')
    (X : AngularGeometry P'') (sign : Bool) (j : Fin m) (hj : j.val = 0) {u h : ℝ}
    (hzO : atHeight sign u h ∈ (O.room sign j).domain) (belowO : h ≤ (O.room sign j).good u) (h0 : 0 ≤ h)
    (hzS : atHeight sign u h ∈ (S.room sign j).domain)
    (sameZ : (O.determination sign j).logarithm j (atHeight sign u h) =
      (S.determination sign j).logarithm j (atHeight sign u h))
    (hstX : (X.room sign j).start < u) (roomsXS : (X.room sign j).domain ⊆ (S.room sign j).domain)
    (sameG : (X.determination sign j).logarithm j (atHeight sign u ((X.room sign j).good u)) =
      (S.determination sign j).logarithm j (atHeight sign u ((X.room sign j).good u)))
    (angle : X.epsilon j / P''.rate j u < O.epsilon j / P.rate j u)
    (errO : O.error.value u < 1) (errS : S.error.value u < 1) :
    atHeight sign u h ∈ (X.room sign j).domain ∧ h < (X.room sign j).good u := by
  have up := lt_good_of_wider O S X sign j hzO belowO h0 hzS sameZ hstX
    (roomsXS (ec_good_height_mem_band (X.room sign j) hstX)) sameG angle errO errS
  exact ⟨mem_room_zero X sign j hstX ((lower_zero_neg X sign j hj hstX).trans_le h0) up, up⟩

#print axioms cos_le_of_near_good
#print axioms add_lt_of_cos_le_half
#print axioms lt_good_of_wider
#print axioms good_add_collar_lt_of_wider
#print axioms cos_le_of_fringe
#print axioms good_add_collar_lt_of_source
#print axioms mem_room_of_between
#print axioms mem_room_zero
#print axioms mem_room_of_source
#print axioms lower_zero_neg
#print axioms mem_room_zero_of_source

end Hilbert16.CleanRoom.KeptRoomPoints
