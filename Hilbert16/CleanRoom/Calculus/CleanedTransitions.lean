import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.ExponentialMonomial.MonomialEstimates
import Hilbert16.FlagContours.Slice
import Hilbert16.PacketCalculus.OutputEstimates
import Hilbert16.PacketCalculus.Pending.PolySourceAlgebra
/-! # The cleaned zero-prefix transitions of a packet on a controlled family

The differentiated cleanup (`04-calculus.tex:494–499`): at a zero-prefix transition of a packet on a controlled family,
the transition with its negative local exponents deleted holds with the error of its budget and all requested
derivatives, with one constant and one threshold for the family. The input is the zero-subtree decay of the deleted
children on the owning fringe, `exp (-c₀ V_j)` along every requested word at one rate `c₀` and one constant for the
family (`ZeroSubtreeChildDecay`, a named leaf: `04-calculus.tex:505–526`, the zero-subtree conclusion of separation and
its derivative induction, with the constants of `04-calculus.tex:541–557`). The rate comes with the request; the
vertical choice comes after it: once the angles of the family are below `c₀ / (2 κ)`, `κ` above `budget + 1 - a` for the
finitely many deleted exponents `a`, the band scale is at most twice the angle times the join cost on the fringe, so
the deleted children times their weights `W_j ^ a` are below the budget (`04-calculus.tex:526–532`). The deleted
terms are then added to the transition of the family (`transitionRemainderJet_enlarge`).

The band scale on the fringe against the join cost (`fringe_scale_re_le`) is the argument of
`CleanRoom/Calculus/PositiveFringeCost.lean`, repeated here so that this file reads only the flag contours.
Source: `02-flags.tex:581–634`; `03-separation.tex:132–147,1335–1354`; `04-calculus.tex:291–309,494–558`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Cleanup

open Set Filter Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.ExponentialMonomial


variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {P : FreePath F}

/-- A phase which has cosine `ε / Λ` at `g`, lies in `(0, π / 2)` there, moves at speed `Λ (1 ± e)` and has nonzero
cosine between `g` and `h` has cosine at most `ε / Λ + (1 + e) ε / (4 Λ)` at a height `h` above `g - w`, when
`w ≤ ε / (4 Λ ^ 2)`. -/
theorem phase_cos_le {φ f' : ℝ → ℝ} {a b g h w Λ e ε : ℝ}
    (hder : ∀ v ∈ Ioo a b, HasDerivAt φ (f' v) v)
    (hspeed : ∀ v ∈ Ioo a b, |f' v - Λ| ≤ e * Λ)
    (hΛ : 0 < Λ) (he0 : 0 ≤ e) (he : e ≤ 1) (hε : 0 < ε)
    (hg : g ∈ Ioo a b) (hh : h ∈ Ioo a b) (hcollar : g - w < h) (hquarter : w ≤ ε / (4 * Λ ^ 2))
    (hcos : Real.cos (φ g) = ε / Λ) (hpos : 0 < φ g) (hlt : φ g < Real.pi / 2)
    (nonzero : ∀ v ∈ Icc g h, Real.cos (φ v) ≠ 0) :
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
  have hq : 0 < ε / (4 * Λ) := div_pos hε (by linarith)
  rcases le_total h g with hhg | hgh
  · have h1 : φ h ≤ φ g := mono hh hg hhg
    have h2 : (1 + e) * Λ * h - φ h ≤ (1 + e) * Λ * g - φ g := lip hh hg hhg
    have h3 : Λ * w ≤ ε / (4 * Λ) := by
      rw [le_div_iff₀ (by linarith)]
      have h4 := (le_div_iff₀ (by positivity)).1 hquarter
      calc Λ * w * (4 * Λ) = w * (4 * Λ ^ 2) := by ring
        _ ≤ ε := h4
    have h5 : (1 + e) * Λ * (g - h) ≤ (1 + e) * (ε / (4 * Λ)) := by
      have h6 : Λ * (g - h) ≤ Λ * w := mul_le_mul_of_nonneg_left (by linarith) hΛ.le
      calc (1 + e) * Λ * (g - h) = (1 + e) * (Λ * (g - h)) := by ring
        _ ≤ (1 + e) * (ε / (4 * Λ)) := mul_le_mul_of_nonneg_left (h6.trans h3) (by linarith)
    have h7 : φ g - φ h ≤ (1 + e) * Λ * (g - h) := by
      have : (1 + e) * Λ * (g - h) = (1 + e) * Λ * g - (1 + e) * Λ * h := by ring
      linarith
    have h8 := Real.abs_cos_sub_cos_le (φ h) (φ g)
    rw [abs_of_nonpos (by linarith : φ h - φ g ≤ 0)] at h8
    have h9 := (abs_le.1 h8).2
    rw [hcos] at h9
    linarith
  · have h1 : φ g ≤ φ h := mono hg hh hgh
    have hlt' : φ h < Real.pi / 2 := by
      by_contra hge
      push Not at hge
      have hcont : ContinuousOn φ (Icc g h) := fun v hv =>
        (hder v ⟨hg.1.trans_le hv.1, hv.2.trans_lt hh.2⟩).continuousAt.continuousWithinAt
      obtain ⟨v, hv, hφv⟩ := intermediate_value_Icc hgh hcont ⟨hlt.le, hge⟩
      exact nonzero v hv (by rw [hφv, Real.cos_pi_div_two])
    have h2 := Real.cos_le_cos_of_nonneg_of_le_pi hpos.le (by linarith [Real.pi_pos]) h1
    rw [hcos] at h2
    have h3 : 0 ≤ (1 + e) * (ε / (4 * Λ)) := mul_nonneg (by linarith) hq.le
    linarith

/-- The band scale has positive real part at or below the side. Source: `02-flags.tex:602–634`. -/
theorem scale_re_pos_belowSide (G : AngularGeometry P) {sign : Bool} {j : Fin m} {z : ℂ}
    (hz : z ∈ (G.room sign j).domain) (below : signedHeight sign z ≤ (G.room sign j).side z.re) :
    0 < ((G.determination sign j).scale j z).re := by
  have hst : (G.room sign j).start < z.re := hz.1
  have buffer := G.inward_buffer sign j z hz below
  have later : 0 ≤ ∑ i ∈ Finset.univ.filter (j < ·), ((G.determination sign j).scale i z).re := by
    refine Finset.sum_nonneg fun i hi => ?_
    have hji : j ≤ i := (Finset.mem_filter.mp hi).2.le
    have hb := G.retained_buffer sign j i z hji hz
    have href := G.reference_positive sign j i z.re hst
    have hpos : 0 < P.scale i z.re / (1 + P.referenceLog i z.re) ^ G.bufferPower :=
      div_pos (Real.exp_pos _) (pow_pos (by linarith) _)
    linarith
  have own : 0 < P.scale j z.re / (G.constant * Real.rpow (P.referenceLog j z.re) (G.sidePower + 1)) := by
    have href := G.reference_positive sign j j z.re hst
    exact div_pos (Real.exp_pos _)
      (mul_pos G.constant_positive (Real.rpow_pos_of_pos (by linarith) _))
  have := mul_nonneg G.sideWeight_positive.le later
  linarith

private theorem cos_th_eq (L : BandDetermination P) (sign : Bool) (j : Fin m) (u v : ℝ) :
    Real.cos (FlagContours.th L sign j u v) = Real.cos ((L.logarithm j (atHeight sign u v)).im) := by
  unfold FlagContours.th FlagContours.lg
  cases sign <;> simp [lateralSign, Real.cos_neg]

private theorem scale_re_atHeight (L : BandDetermination P) (sign : Bool) (j : Fin m) (u v : ℝ) :
    (L.scale j (atHeight sign u v)).re =
      Real.exp (L.logarithm j (atHeight sign u v)).re * Real.cos (FlagContours.th L sign j u v) :=
  FlagContours.exp_lg_re L sign j u v

/-- On the fringe of a band, at a point of signed height `h` where the flag error is at most one tenth, the real part
of the band scale is at most twice the angle times the join cost. Source: `02-flags.tex:581–634`;
`04-calculus.tex:528–533`. -/
theorem fringe_scale_re_le_atHeight (G : AngularGeometry P) (sign : Bool) (j : Fin m) {u h : ℝ}
    (hz : atHeight sign u h ∈ (G.room sign j).fringe) (he : G.error.value u ≤ 1 / 10) :
    ((G.determination sign j).scale j (atHeight sign u h)).re ≤ 2 * G.epsilon j * P.joinCost j u := by
  have hst : (G.room sign j).start < u := by simpa only [FlagContours.atHeight_re] using hz.1.1
  have hlow : (G.room sign j).lower u < h := by
    simpa only [FlagContours.atHeight_re, FlagContours.signedHeight_atHeight] using hz.1.2.1
  have hup : h < (G.room sign j).upper u := by
    simpa only [FlagContours.atHeight_re, FlagContours.signedHeight_atHeight] using hz.1.2.2
  have hcollar : (G.room sign j).good u - (G.room sign j).collarWidth u < h := by
    simpa only [FlagContours.atHeight_re, FlagContours.signedHeight_atHeight] using hz.2.1
  have hside : h ≤ (G.room sign j).side u := by
    simpa only [FlagContours.atHeight_re, FlagContours.signedHeight_atHeight] using hz.2.2
  have hord := (G.room sign j).ordered u hst
  have hcw := (G.room sign j).collar_positive u hst
  have hsw := (G.room sign j).side_positive u hst
  have hΛ : 0 < P.rate j u := G.rates_positive sign j u hst
  have hε : 0 < G.epsilon j := G.epsilon_positive j
  have he0 : 0 ≤ G.error.value u := G.error.nonnegative u
  have hmem : ∀ v ∈ Ioo ((G.room sign j).lower u) ((G.room sign j).upper u),
      atHeight sign u v ∈ (G.room sign j).domain := fun v hv =>
    ⟨by rw [FlagContours.atHeight_re]; exact hst,
      by rw [FlagContours.atHeight_re, FlagContours.signedHeight_atHeight]; exact hv.1,
      by rw [FlagContours.atHeight_re, FlagContours.signedHeight_atHeight]; exact hv.2⟩
  have hg : (G.room sign j).good u ∈ Ioo ((G.room sign j).lower u) ((G.room sign j).upper u) :=
    ⟨by linarith [hord.1], by linarith [hord.2.1, hord.2.2]⟩
  have hphase := G.good_phase sign j u hst
  have hcos : Real.cos (FlagContours.th (G.determination sign j) sign j u ((G.room sign j).good u)) =
      G.epsilon j / P.rate j u := by
    rw [cos_th_eq]
    exact G.good_equation sign j u hst
  have bound := phase_cos_le (φ := FlagContours.th (G.determination sign j) sign j u)
    (f' := fun v => fderiv ℝ (fun w => ((G.determination sign j).logarithm j w).im) (atHeight sign u v)
      Complex.I)
    (a := (G.room sign j).lower u) (b := (G.room sign j).upper u)
    (fun v hv => FlagContours.th_hasDerivAt _ sign j (G.domain_inside sign j (hmem v hv)))
    (fun v hv => by
      have := G.angular_speed sign j j (atHeight sign u v) le_rfl (hmem v hv)
      rw [FlagContours.atHeight_re] at this
      exact this)
    hΛ he0 (by linarith) hε hg ⟨hlow, hup⟩ hcollar (G.collar_width_quarter sign j u hst) hcos
    hphase.1 hphase.2 (fun v hv hzero => by
      have hvI : v ∈ Ioo ((G.room sign j).lower u) ((G.room sign j).upper u) :=
        ⟨hg.1.trans_le hv.1, hv.2.trans_lt hup⟩
      have hpos := scale_re_pos_belowSide G (hmem v hvI)
        (by rw [FlagContours.atHeight_re, FlagContours.signedHeight_atHeight]; exact hv.2.trans hside)
      rw [scale_re_atHeight, hzero, mul_zero] at hpos
      exact lt_irrefl 0 hpos)
  have hreal := G.angular_real sign j j (atHeight sign u h) le_rfl hz.1
  rw [FlagContours.atHeight_re] at hreal
  have hre : ((G.determination sign j).logarithm j (atHeight sign u h)).re ≤
      P.referenceLog j u + G.error.value u := by
    linarith [(abs_le.1 hreal).2]
  have hS : 0 < P.scale j u := Real.exp_pos _
  have hexp : Real.exp ((G.determination sign j).logarithm j (atHeight sign u h)).re ≤
      P.scale j u * (6 / 5) := by
    have h1 : Real.exp (G.error.value u) ≤ 6 / 5 := by
      have := Real.abs_exp_sub_one_le (x := G.error.value u) (by rw [abs_of_nonneg he0]; linarith)
      rw [abs_of_nonneg he0] at this
      linarith [(abs_le.1 this).2]
    calc Real.exp ((G.determination sign j).logarithm j (atHeight sign u h)).re
        ≤ Real.exp (P.referenceLog j u + G.error.value u) := Real.exp_le_exp.mpr hre
      _ = P.scale j u * Real.exp (G.error.value u) := by rw [Real.exp_add, FreePath.scale]
      _ ≤ P.scale j u * (6 / 5) := mul_le_mul_of_nonneg_left h1 hS.le
  have hq : 0 < G.epsilon j / P.rate j u := div_pos hε hΛ
  have hcosh : Real.cos (FlagContours.th (G.determination sign j) sign j u h) ≤
      G.epsilon j / P.rate j u * (51 / 40) := by
    have h1 : G.epsilon j / (4 * P.rate j u) = G.epsilon j / P.rate j u / 4 := by
      field_simp
    rw [h1] at bound
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 / 10 - G.error.value u) hq.le]
  rw [scale_re_atHeight]
  have hjoin : 2 * G.epsilon j * P.joinCost j u = 2 * P.scale j u * (G.epsilon j / P.rate j u) := by
    unfold FreePath.joinCost
    ring
  rw [hjoin]
  rcases le_or_gt (Real.cos (FlagContours.th (G.determination sign j) sign j u h)) 0 with hc | hc
  · nlinarith [mul_nonneg (Real.exp_pos ((G.determination sign j).logarithm j (atHeight sign u h)).re).le
      (neg_nonneg.mpr hc), mul_pos hS hq]
  · refine (mul_le_mul hexp hcosh hc.le (mul_pos hS (by norm_num)).le).trans ?_
    nlinarith [mul_pos hS hq]

/-- On the fringe of a band, where the flag error is at most one tenth, the real part of the band scale is at most
twice the angle times the join cost. Source: `02-flags.tex:581–634`; `04-calculus.tex:528–533`. -/
theorem fringe_scale_re_le (G : AngularGeometry P) (sign : Bool) (j : Fin m) {z : ℂ}
    (hz : z ∈ (G.room sign j).fringe) (he : G.error.value z.re ≤ 1 / 10) :
    ((G.determination sign j).scale j z).re ≤ 2 * G.epsilon j * P.joinCost j z.re := by
  have key := fringe_scale_re_le_atHeight G sign j (u := z.re) (h := signedHeight sign z)
    (by rwa [FlagContours.atHeight_signedHeight]) he
  rwa [FlagContours.atHeight_signedHeight] at key

/-- In a controlled family one logarithm threshold puts the fringe points of the forward range where the real part of
the band scale is at most twice the angle times the join cost: the smallest reference logarithm is `exp u`, and the
common flag error is at most one tenth far out. Source: `02-flags.tex:288–336,581–634`; `04-calculus.tex:50–54,528–533`.
-/
theorem exists_far_fringe_scale_re_le {R : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b R ι) :
    ∃ H : RateThreshold m, (∀ e ∈ H.comparisons, ∃ s ∈ A.threshold.comparisons, e.1 = s.1) ∧
      ∀ i sign j z, z ∈ ((A.test i).geometry.room sign j).fringe →
      (A.test i).workingAnchor - R.backstep ≤ z.re → H.Ready (A.test i).path z.re →
      (((A.test i).geometry.determination sign j).scale j z).re ≤
        2 * (A.test i).geometry.epsilon j * (A.test i).path.joinCost j z.re := by
  obtain ⟨U, hU⟩ := Filter.eventually_atTop.mp
    (A.geometry_error.tends_zero.eventually (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 10)))
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    exact ⟨⟨[]⟩, fun e he => by simp at he, fun i sign j => j.elim0⟩
  let s : Fin m := ⟨m - 1, by omega⟩
  refine ⟨⟨[(RateExpression.logarithm s, Real.exp U)]⟩, fun e he => ?_, fun i sign j z hz hback ready => ?_⟩
  · rw [List.mem_singleton] at he
    subst he
    obtain ⟨d, hd, same⟩ := A.logarithm_comparisons s
    exact ⟨d, hd, same.symm⟩
  have h1 := ready _ (List.mem_singleton_self _)
  change Real.exp U ≤ (A.test i).path.referenceLog s z.re at h1
  have hsmall : (A.test i).path.smallestNode = s := by
    have := (A.test i).path.smallest_last
    exact Fin.ext (by simp only [s]; omega)
  have hstart : (A.test i).path.start < z.re := by
    have := hz.1.1
    rw [(A.test i).geometry.common_start sign j] at this
    exact lt_of_le_of_lt (A.test i).geometry.path_start this
  rw [← hsmall, (A.test i).path.smallest_log z.re hstart] at h1
  have hU' : U ≤ z.re := Real.exp_le_exp.mp h1
  exact fringe_scale_re_le (A.test i).geometry sign j hz
    ((A.geometry_error_bound i z.re hback).trans (hU z.re hU').le)


section Cleanup

variable {Tag : Type} {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}

/-- The zero-subtree decay of the deleted children of a zero-prefix transition (named leaf): on the owning fringe of a
family, past one threshold in the expressions of the family, every negative child among the terms has jets along every
requested word at most `K₀ exp (-c₀ V_j)`, `V_j` the join cost of the band. Source: `04-calculus.tex:505–526` (the
zero-subtree conclusion of separation, `03-separation.tex:1335–1354`, and the induction on the derivative order), with
the constants common to the family (`04-calculus.tex:541–557`). -/
def ZeroSubtreeChildDecay (A : ControlledPacketTests F b R ι) (E : ∀ i, PacketEvaluation C (A.test i))
    (t : TransitionRequest m) (terms : Finset ℝ) (c₀ K₀ : ℝ) (H₀ : RateThreshold m) : Prop :=
  ∀ i, ∀ z ∈ (A.test i).admittedRegion H₀ t.sign t.band .fringe, ∀ a ∈ terms, a < 0 →
    ∀ u ∈ R.derivatives,
      ‖((E i).raw t.sign (PacketLabel.child t.band t.prefixValues a)).jet u z‖ ≤
        K₀ * Real.exp (-c₀ * (A.test i).path.joinCost t.band z.re)

/-- The cleaned transition of a family (`04-calculus.tex:494–499`): on the owning fringe, past the threshold `H`, the
transition with the negative local exponents of `terms` deleted has, along every requested word, a remainder at most
`K exp (-budget Re Z_j)`. -/
def CleanedTransition (A : ControlledPacketTests F b R ι) (E : ∀ i, PacketEvaluation C (A.test i))
    (t : TransitionRequest m) (terms : Finset ℝ) (K : ℝ) (H : RateThreshold m) : Prop :=
  ∀ i, ∀ z ∈ (A.test i).admittedRegion H t.sign t.band .fringe, ∀ word ∈ R.derivatives,
    ‖transitionRemainderJet (E i) t (terms.filter (0 ≤ ·)) word z‖ ≤
      K * Real.exp (-t.budget * (((A.test i).geometry.determination t.sign t.band).scale t.band z).re)

private theorem norm_list_sum_le {α : Type} (l : List α) (f : α → ℂ) :
    ‖(l.map f).sum‖ ≤ (l.map fun x => ‖f x‖).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (norm_add_le _ _).trans (add_le_add le_rfl ih)

private theorem list_sum_le {α : Type} (l : List α) (f g : α → ℝ) (h : ∀ x ∈ l, f x ≤ g x) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h x (List.mem_cons_self ..)) (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

private theorem list_sum_mul {α : Type} (l : List α) (f : α → ℝ) (c : ℝ) :
    (l.map fun x => f x * c).sum = (l.map f).sum * c := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring

/-- The polynomial factor of a weighted deleted child along a word: the weight factors over the splits of the word. -/
def deletedWeightFactor (F : FlagSignature m k) (j : Fin m) (word : List (ComplexDerivativeSlot (n + k)))
    (a B : ℝ) : ℝ :=
  ((wordSplits word).map fun qp =>
    SourceAlgebra.transitionWeightJetFactor F j qp.1 a B (((m : ℝ) + 1) * Real.exp 1)).sum

theorem deletedWeightFactor_nonneg (F : FlagSignature m k) (j : Fin m) (word : List (ComplexDerivativeSlot (n + k)))
    (a B : ℝ) : 0 ≤ deletedWeightFactor F j word a B := by
  unfold deletedWeightFactor
  apply List.sum_nonneg
  intro x hx
  obtain ⟨qp, _, rfl⟩ := List.mem_map.mp hx
  exact SourceAlgebra.transitionWeightJetFactor_nonneg _ _ _ _ _ _

/-- Deleting the negative terms of a truncation adds back exactly the weighted negative children. -/
theorem transitionRemainderJet_filter_nonneg {T : PacketTest F n b R} (E : PacketEvaluation C T)
    (t : TransitionRequest m) (terms : Finset ℝ) (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) :
    transitionRemainderJet E t (terms.filter (0 ≤ ·)) word z =
      transitionRemainderJet E t terms word z +
        ∑ a ∈ terms.filter (· < 0),
          ((wordSplits word).map fun qp =>
            transitionWeightJet E t.sign t.band a qp.1 z *
              (E.raw t.sign (PacketLabel.child t.band t.prefixValues a)).jet qp.2 z).sum := by
  classical
  have h := SourceAlgebra.transitionRemainderJet_enlarge E t (Finset.filter_subset (0 ≤ ·) terms) word z
  have hdiff : terms \ terms.filter (0 ≤ ·) = terms.filter (· < 0) := by
    ext a
    simp only [Finset.mem_sdiff, Finset.mem_filter, not_and, not_le]
    constructor
    · rintro ⟨ha, hn⟩
      exact ⟨ha, hn ha⟩
    · rintro ⟨ha, hn⟩
      exact ⟨ha, fun _ => hn⟩
  rw [hdiff] at h
  rw [h]
  ring

/-- With the zero child among the terms, deleting the negative terms is keeping the zero child and the positive terms
(the form `insert 0 (terms.filter (0 < ·))`). -/
theorem insert_zero_filter_pos {terms : Finset ℝ} (zero : (0 : ℝ) ∈ terms) :
    insert 0 (terms.filter (0 < ·)) = terms.filter (0 ≤ ·) := by
  ext a
  simp only [Finset.mem_insert, Finset.mem_filter]
  constructor
  · rintro (rfl | ⟨ha, hpos⟩)
    · exact ⟨zero, le_rfl⟩
    · exact ⟨ha, hpos.le⟩
  · rintro ⟨ha, hnn⟩
    rcases hnn.lt_or_eq with hpos | rfl
    · exact Or.inr ⟨ha, hpos⟩
    · exact Or.inl rfl

/-- **The cleaned zero-prefix transitions of a packet on a controlled family** (`04-calculus.tex:494–537`). At a
requested transition of a family with differentiated bounds, the zero-subtree decay of its deleted children at the rate
`c₀`, and angles of the band at most `θ` with `2 θ κ ≤ c₀`, `κ` above `budget + 1 - a` for its negative terms `a`, give
the transition with the negative terms deleted, with the error of the budget along every requested word, at one constant
and one threshold in the expressions of the family. -/
theorem cleanedTransition_of_childDecay {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    (B : DifferentiatedPacketBounds A E) {t : TransitionRequest m} (ht : t ∈ R.transitions)
    {c₀ K₀ θ κ : ℝ} {H₀ : RateThreshold m} (hc₀ : 0 ≤ c₀) (hK₀ : 0 ≤ K₀)
    (H₀_expressions : ∀ e ∈ H₀.comparisons, ∃ s ∈ A.threshold.comparisons, e.1 = s.1)
    (decay : ZeroSubtreeChildDecay A E t (B.transition t ht).truncation.terms c₀ K₀ H₀)
    (hκ : ∀ a ∈ (B.transition t ht).truncation.terms, a < 0 → t.budget + 1 - a ≤ κ)
    (angles : ∀ i, (A.test i).geometry.epsilon t.band ≤ θ) (hθ : 2 * θ * κ ≤ c₀) :
    ∃ (K : ℝ) (H : RateThreshold m), 0 ≤ K ∧
      (∀ e ∈ H.comparisons, ∃ s ∈ A.threshold.comparisons, e.1 = s.1) ∧
      CleanedTransition A E t (B.transition t ht).truncation.terms K H := by
  classical
  set U := B.transition t ht with hU
  set T := U.truncation.terms with hT
  obtain ⟨Bw, _, weight⟩ := SourceAlgebra.transitionWeightJet_family_small_loss B 1 one_pos
  obtain ⟨Hs, Hs_expr, scale⟩ := exists_far_fringe_scale_re_le A
  let Hw := SourceAlgebra.transitionWeightLossThreshold A 1
  let K : ℝ := B.constant + K₀ * ∑ word ∈ R.derivatives, ∑ a ∈ T.filter (· < 0), deletedWeightFactor F t.band word a Bw
  let H : RateThreshold m := ⟨B.threshold.comparisons ++ (Hw.comparisons ++ (Hs.comparisons ++ H₀.comparisons))⟩
  have hsum0 : 0 ≤ ∑ word ∈ R.derivatives, ∑ a ∈ T.filter (· < 0), deletedWeightFactor F t.band word a Bw :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => deletedWeightFactor_nonneg _ _ _ _ _
  refine ⟨K, H, add_nonneg B.constant_positive.le (mul_nonneg hK₀ hsum0), ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with h1 | h2
    · exact B.threshold_expressions e h1
    rcases List.mem_append.mp h2 with h2 | h3
    · exact SourceAlgebra.transitionWeightLossThreshold_expressions A 1 e h2
    rcases List.mem_append.mp h3 with h3 | h4
    · exact Hs_expr e h3
    · exact H₀_expressions e h4
  intro i z hz word hword
  obtain ⟨fringe, back, ready⟩ := hz
  have rB : B.threshold.Ready (A.test i).path z.re := fun e he => ready e (List.mem_append_left _ he)
  have rW : Hw.Ready (A.test i).path z.re := fun e he =>
    ready e (List.mem_append_right _ (List.mem_append_left _ he))
  have rS : Hs.Ready (A.test i).path z.re := fun e he =>
    ready e (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ he)))
  have r0 : H₀.Ready (A.test i).path z.re := fun e he =>
    ready e (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ he)))
  have fringe' : z ∈ ((A.test i).geometry.room t.sign t.band).fringe := fringe
  have below : z ∈ ((A.test i).geometry.room t.sign t.band).belowSide :=
    ((A.test i).geometry.room t.sign t.band).fringe_subset_belowSide fringe'
  set S := (((A.test i).geometry.determination t.sign t.band).scale t.band z).re with hS
  set V := (A.test i).path.joinCost t.band z.re with hV
  have hS0 : 0 ≤ S := (scale_re_pos_belowSide (A.test i).geometry below.1 below.2).le
  have hV0 : 0 ≤ V := by
    have hst : ((A.test i).geometry.room t.sign t.band).start < z.re := fringe'.1.1
    have hrate := (A.test i).geometry.rates_positive t.sign t.band z.re hst
    simp only [hV, FreePath.joinCost, FreePath.scale]
    exact (div_pos (Real.exp_pos _) hrate).le
  have hSV : S ≤ 2 * θ * V := by
    have h := scale i t.sign t.band z fringe' back rS
    have he := angles i
    nlinarith
  have raw := SourceAlgebra.uniformTransition_remainder_estimate U i word hword fringe' ⟨back, rB⟩
  have each : ∀ a ∈ T.filter (· < 0),
      ‖((wordSplits word).map fun qp =>
          transitionWeightJet (E i) t.sign t.band a qp.1 z *
            ((E i).raw t.sign (PacketLabel.child t.band t.prefixValues a)).jet qp.2 z).sum‖ ≤
        deletedWeightFactor F t.band word a Bw * K₀ * Real.exp (-t.budget * S) := by
    intro a ha
    obtain ⟨haT, hneg⟩ := Finset.mem_filter.mp ha
    have hexp : Real.exp (-(a - 1) * S) * Real.exp (-c₀ * V) ≤ Real.exp (-t.budget * S) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hk := hκ a haT hneg
      rcases le_or_gt (t.budget + 1 - a) 0 with hle | hgt
      · nlinarith [mul_nonneg hc₀ hV0]
      · have hκ0 : 0 ≤ κ := hgt.le.trans hk
        have h1 : (t.budget + 1 - a) * S ≤ κ * S := mul_le_mul_of_nonneg_right hk hS0
        have h2 : κ * S ≤ κ * (2 * θ * V) := mul_le_mul_of_nonneg_left hSV hκ0
        have h3 : κ * (2 * θ * V) ≤ c₀ * V := by nlinarith
        nlinarith
    have term : ∀ qp ∈ wordSplits word,
        ‖transitionWeightJet (E i) t.sign t.band a qp.1 z *
          ((E i).raw t.sign (PacketLabel.child t.band t.prefixValues a)).jet qp.2 z‖ ≤
        SourceAlgebra.transitionWeightJetFactor F t.band qp.1 a Bw (((m : ℝ) + 1) * Real.exp 1) *
          (K₀ * Real.exp (-t.budget * S)) := by
      intro qp hqp
      have hsub := wordSplits_sublist word qp hqp
      have w₁ : qp.1 ∈ R.derivatives := R.derivatives_sublist word hword qp.1 hsub.1
      have w₂ : qp.2 ∈ R.derivatives := R.derivatives_sublist word hword qp.2 hsub.2
      have hw := weight i t.sign t.band a qp.1 w₁ z below rB rW
      have hc := decay i z ⟨fringe, back, r0⟩ a haT hneg qp.2 w₂
      have hf := SourceAlgebra.transitionWeightJetFactor_nonneg F t.band qp.1 a Bw (((m : ℝ) + 1) * Real.exp 1)
      rw [norm_mul]
      calc _ ≤ (SourceAlgebra.transitionWeightJetFactor F t.band qp.1 a Bw (((m : ℝ) + 1) * Real.exp 1) *
              Real.exp (-(a - 1) * S)) * (K₀ * Real.exp (-c₀ * V)) :=
            mul_le_mul hw hc (norm_nonneg _) (mul_nonneg hf (Real.exp_nonneg _))
        _ = SourceAlgebra.transitionWeightJetFactor F t.band qp.1 a Bw (((m : ℝ) + 1) * Real.exp 1) * K₀ *
              (Real.exp (-(a - 1) * S) * Real.exp (-c₀ * V)) := by ring
        _ ≤ SourceAlgebra.transitionWeightJetFactor F t.band qp.1 a Bw (((m : ℝ) + 1) * Real.exp 1) * K₀ *
              Real.exp (-t.budget * S) :=
            mul_le_mul_of_nonneg_left hexp (mul_nonneg hf hK₀)
        _ = _ := by ring
    calc _ ≤ ((wordSplits word).map fun qp =>
            ‖transitionWeightJet (E i) t.sign t.band a qp.1 z *
              ((E i).raw t.sign (PacketLabel.child t.band t.prefixValues a)).jet qp.2 z‖).sum :=
          norm_list_sum_le _ _
      _ ≤ ((wordSplits word).map fun qp =>
            SourceAlgebra.transitionWeightJetFactor F t.band qp.1 a Bw (((m : ℝ) + 1) * Real.exp 1) *
              (K₀ * Real.exp (-t.budget * S))).sum :=
          list_sum_le _ _ _ term
      _ = deletedWeightFactor F t.band word a Bw * K₀ * Real.exp (-t.budget * S) := by
          rw [list_sum_mul, mul_assoc]
          rfl
  have hwordSum : ∑ a ∈ T.filter (· < 0), deletedWeightFactor F t.band word a Bw ≤
      ∑ word ∈ R.derivatives, ∑ a ∈ T.filter (· < 0), deletedWeightFactor F t.band word a Bw :=
    Finset.single_le_sum (f := fun word => ∑ a ∈ T.filter (· < 0), deletedWeightFactor F t.band word a Bw)
      (fun _ _ => Finset.sum_nonneg fun _ _ => deletedWeightFactor_nonneg _ _ _ _ _) hword
  rw [transitionRemainderJet_filter_nonneg]
  calc _ ≤ ‖transitionRemainderJet (E i) t T word z‖ +
          ‖∑ a ∈ T.filter (· < 0),
            ((wordSplits word).map fun qp =>
              transitionWeightJet (E i) t.sign t.band a qp.1 z *
                ((E i).raw t.sign (PacketLabel.child t.band t.prefixValues a)).jet qp.2 z).sum‖ :=
        norm_add_le _ _
    _ ≤ B.constant * Real.exp (-t.budget * S) +
          ∑ a ∈ T.filter (· < 0), deletedWeightFactor F t.band word a Bw * K₀ * Real.exp (-t.budget * S) :=
        add_le_add raw ((norm_sum_le _ _).trans (Finset.sum_le_sum each))
    _ = (B.constant + K₀ * ∑ a ∈ T.filter (· < 0), deletedWeightFactor F t.band word a Bw) *
          Real.exp (-t.budget * S) := by
        rw [add_mul, Finset.mul_sum, Finset.sum_mul]
        congr 1
        exact Finset.sum_congr rfl fun a _ => by ring
    _ ≤ K * Real.exp (-t.budget * S) := by
        apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hwordSum hK₀)

end Cleanup

#print axioms phase_cos_le
#print axioms scale_re_pos_belowSide
#print axioms fringe_scale_re_le
#print axioms exists_far_fringe_scale_re_le
#print axioms transitionRemainderJet_filter_nonneg
#print axioms insert_zero_filter_pos
#print axioms cleanedTransition_of_childDecay

end Hilbert16.CleanRoom.Cleanup
