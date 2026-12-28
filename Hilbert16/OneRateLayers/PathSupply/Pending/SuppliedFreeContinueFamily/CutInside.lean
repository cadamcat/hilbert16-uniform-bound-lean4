import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.OneRateLayers.PathSupply.Pending.GeometryWithRooms
/-! # An angular geometry cut inside an earlier geometry on the same path -/

noncomputable section

namespace Hilbert16.OneRateLayers.PathSupply

open Set Filter Hilbert16.Blueprint

private theorem cutEnteringExceptional_nonneg {m k : ℕ} {F : FlagSignature m k}
    (P : FreePath F) (j : Fin m) : 0 ≤ P.enteringExceptional j := by
  unfold FreePath.enteringExceptional
  split_ifs with h
  · unfold FreePath.exceptional
    split
    · norm_num
    · rename_i x hx
      exact Real.log_nonneg (by have hp := P.uncapped_positive _ x hx; linarith)
  · exact le_rfl

/-- The same angular geometry with the constant replaced by a larger one. -/
private def cutEnlargeConstant {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    (G : AngularGeometry P) (M : ℝ) (hM : G.constant ≤ M) : AngularGeometry P := by
  have hMpos : 0 < M := lt_of_lt_of_le G.constant_positive hM
  have hgapFactor : ∀ sign j i l u, i < l → (G.room sign j).start < u →
      0 < (P.referenceLog i u - P.referenceLog l u) *
        (1 + Real.log (P.referenceLog i u - P.referenceLog l u)) ^ G.polylogPower := by
    intro sign j i l u hil hu
    have hd := G.real_rate_order sign j i l u hu hil
    have hg := G.real_gap_bounds sign j i l u hu hil
    have hprod : 0 < G.constant *
        ((P.referenceLog i u - P.referenceLog l u) *
          (1 + Real.log (P.referenceLog i u - P.referenceLog l u)) ^ G.polylogPower) := by
      have hleft : 0 < P.rate i u - P.rate l u := sub_pos.mpr hd
      nlinarith [hg.2]
    exact (mul_pos_iff_of_pos_left G.constant_positive).mp hprod
  refine {
    G with
    constant := M
    constant_positive := hMpos
    real_rate_bounds := ?_
    real_gap_bounds := ?_
    relative_gap_speed := ?_
    reference_jet_bounds := ?_
    gap_jet_bounds := ?_
    angular_width := ?_
    free_path_jets := ?_
    collar_width_lower := ?_
    collar_width_upper := ?_
    side_width_lower := ?_
    good_cost := ?_
    side_buffer := ?_
    exceptional_speed_bound := ?_
    exceptional_large_speed := ?_
    inward_buffer := ?_
  }
  · intro sign j i u hu
    obtain ⟨hlo, hhi⟩ := G.real_rate_bounds sign j i u hu
    have href := G.reference_positive sign j i u hu
    have hlog : 0 ≤ Real.log (P.referenceLog i u) := Real.log_nonneg (by linarith [href])
    have hfactor : 0 ≤ P.referenceLog i u *
        (1 + Real.log (P.referenceLog i u)) ^ G.polylogPower := by
      have hbase : 0 ≤ 1 + Real.log (P.referenceLog i u) := by linarith
      exact mul_nonneg (by linarith [href]) (pow_nonneg hbase _)
    refine ⟨?_, ?_⟩
    · exact (div_le_div_of_nonneg_left (by linarith [href]) G.constant_positive hM).trans hlo
    · calc
        P.rate i u ≤ G.constant * (P.referenceLog i u *
            (1 + Real.log (P.referenceLog i u)) ^ G.polylogPower) := by nlinarith [hhi]
        _ ≤ M * (P.referenceLog i u *
            (1 + Real.log (P.referenceLog i u)) ^ G.polylogPower) :=
          mul_le_mul_of_nonneg_right hM hfactor
        _ = M * P.referenceLog i u *
            (1 + Real.log (P.referenceLog i u)) ^ G.polylogPower := by ring
  · intro sign j i l u hu hil
    obtain ⟨hlo, hhi⟩ := G.real_gap_bounds sign j i l u hu hil
    have hdiff := sub_pos.mpr (G.real_rate_order sign j i l u hu hil)
    let gap := P.referenceLog i u - P.referenceLog l u
    by_cases hgap_nonneg : 0 ≤ gap
    · refine ⟨(div_le_div_of_nonneg_left hgap_nonneg G.constant_positive hM).trans hlo, ?_⟩
      have hhi' : P.rate i u - P.rate l u ≤
          G.constant * (gap * (1 + Real.log gap) ^ G.polylogPower) := by
        simpa [gap, mul_assoc] using hhi
      calc
        P.rate i u - P.rate l u ≤ G.constant *
            (gap * (1 + Real.log gap) ^ G.polylogPower) := hhi'
        _ ≤ M * (gap * (1 + Real.log gap) ^ G.polylogPower) :=
          mul_le_mul_of_nonneg_right hM (hgapFactor sign j i l u hil hu).le
        _ = M * gap * (1 + Real.log gap) ^ G.polylogPower := by ring
    · have hdiv : gap / M ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (le_of_not_ge hgap_nonneg) hMpos.le
      have hdiv' : (P.referenceLog i u - P.referenceLog l u) / M ≤ 0 := by
        simpa [gap] using hdiv
      refine ⟨hdiv'.trans hdiff.le, ?_⟩
      have hhi' : P.rate i u - P.rate l u ≤
          G.constant * (gap * (1 + Real.log gap) ^ G.polylogPower) := by
        simpa [gap, mul_assoc] using hhi
      calc
        P.rate i u - P.rate l u ≤ G.constant *
            (gap * (1 + Real.log gap) ^ G.polylogPower) := hhi'
        _ ≤ M * (gap * (1 + Real.log gap) ^ G.polylogPower) :=
          mul_le_mul_of_nonneg_right hM (hgapFactor sign j i l u hil hu).le
        _ = M * gap * (1 + Real.log gap) ^ G.polylogPower := by ring
  · intro sign j i h u hu
    have hspeed := G.relative_gap_speed sign j i h u hu
    have href := G.reference_positive sign j ⟨i.val + 1, h⟩ u hu
    have hrate := G.real_rate_bounds sign j ⟨i.val + 1, h⟩ u hu
    have hratepos : 0 < P.rate ⟨i.val + 1, h⟩ u :=
      lt_of_lt_of_le (div_pos (by linarith [href]) G.constant_positive) hrate.1
    exact hspeed.trans (mul_le_mul_of_nonneg_right hM hratepos.le)
  · intro sign j i r u hr hrle hu
    have h := G.reference_jet_bounds sign j i r u hr hrle hu
    have href := G.reference_positive sign j i u hu
    have hlog : 0 ≤ Real.log (P.referenceLog i u) := Real.log_nonneg (by linarith [href])
    have hfactor : 0 ≤ P.referenceLog i u *
        (1 + Real.log (P.referenceLog i u)) ^ G.polylogPower := by
      have hbase : 0 ≤ 1 + Real.log (P.referenceLog i u) := by linarith
      exact mul_nonneg (by linarith [href]) (pow_nonneg hbase _)
    calc
      ‖realJet r (fun v => (P.referenceLog i v : ℂ)) u‖ ≤ G.constant *
          (P.referenceLog i u * (1 + Real.log (P.referenceLog i u)) ^ G.polylogPower) := by
        nlinarith [h]
      _ ≤ M * (P.referenceLog i u *
          (1 + Real.log (P.referenceLog i u)) ^ G.polylogPower) :=
        mul_le_mul_of_nonneg_right hM hfactor
      _ = M * P.referenceLog i u *
          (1 + Real.log (P.referenceLog i u)) ^ G.polylogPower := by ring
  · intro sign j i l r u hil hr hrle hu
    have h := G.gap_jet_bounds sign j i l r u hil hr hrle hu
    have hfactor := (hgapFactor sign j i l u hil hu).le
    calc
      ‖realJet r (fun v => ((P.referenceLog i v - P.referenceLog l v : ℝ) : ℂ)) u‖ ≤
          G.constant * ((P.referenceLog i u - P.referenceLog l u) *
            (1 + Real.log (P.referenceLog i u - P.referenceLog l u)) ^ G.polylogPower) := by
        nlinarith [h]
      _ ≤ M * ((P.referenceLog i u - P.referenceLog l u) *
          (1 + Real.log (P.referenceLog i u - P.referenceLog l u)) ^ G.polylogPower) :=
        mul_le_mul_of_nonneg_right hM hfactor
      _ = M * (P.referenceLog i u - P.referenceLog l u) *
          (1 + Real.log (P.referenceLog i u - P.referenceLog l u)) ^ G.polylogPower := by ring
  · intro sign j z hz
    have h := G.angular_width sign j z hz
    have hr := G.rates_positive sign j z.re hz.1
    exact h.trans (div_le_div_of_nonneg_right hM hr.le)
  · intro sign j l r z hjl hr hz
    have h := G.free_path_jets sign j l r z hjl hr hz
    have href := G.reference_positive sign j (F.freeNode l) z.re hz.1
    exact h.trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right hM (by linarith [href])))
  · intro sign j u hu
    have h := G.collar_width_lower sign j u hu
    have hr := G.rates_positive sign j u hu
    have hden := mul_pos G.constant_positive (pow_pos hr 2)
    have hdenle : G.constant * (P.rate j u) ^ 2 ≤ M * (P.rate j u) ^ 2 :=
      mul_le_mul_of_nonneg_right hM (sq_nonneg _)
    exact (div_le_div_of_nonneg_left (G.epsilon_positive j).le hden hdenle).trans h
  · intro sign j u hu
    have h := G.collar_width_upper sign j u hu
    have hnum := mul_le_mul_of_nonneg_right hM (G.epsilon_positive j).le
    have hquot : (G.constant * G.epsilon j) / (P.rate j u) ^ 2 ≤
        (M * G.epsilon j) / (P.rate j u) ^ 2 :=
      div_le_div_of_nonneg_right hnum (sq_nonneg _)
    exact h.trans hquot
  · intro sign j u hu
    have h := G.side_width_lower sign j u hu
    have href := G.reference_positive sign j j u hu
    have hr := G.rates_positive sign j u hu
    have hbase : 0 < 1 + P.referenceLog j u := by linarith
    have hpow : 0 < (1 + P.referenceLog j u) ^ G.bufferPower := pow_pos hbase _
    have hden : 0 < G.constant * P.rate j u *
        (1 + P.referenceLog j u) ^ G.bufferPower :=
      mul_pos (mul_pos G.constant_positive hr) hpow
    have hdenle : G.constant * P.rate j u *
        (1 + P.referenceLog j u) ^ G.bufferPower ≤ M * P.rate j u *
          (1 + P.referenceLog j u) ^ G.bufferPower := by
      have hp : 0 ≤ P.rate j u * (1 + P.referenceLog j u) ^ G.bufferPower :=
        mul_nonneg hr.le (pow_nonneg (by linarith) _)
      nlinarith
    exact (one_div_le_one_div_of_le hden hdenle).trans h
  · intro sign j z hz
    have h := G.good_cost sign j z hz
    have hr := G.rates_positive sign j z.re hz.1.1
    have hjoin : 0 ≤ G.epsilon j * P.joinCost j z.re := by
      have hpositive : 0 < P.joinCost j z.re := by
        unfold FreePath.joinCost FreePath.scale
        exact div_pos (Real.exp_pos _) hr
      exact mul_nonneg (G.epsilon_positive j).le hpositive.le
    calc
      ((G.determination sign j).scale j z).re ≤ G.constant *
          (G.epsilon j * P.joinCost j z.re) := by simpa [mul_assoc] using h
      _ ≤ M * (G.epsilon j * P.joinCost j z.re) :=
        mul_le_mul_of_nonneg_right hM hjoin
      _ = M * G.epsilon j * P.joinCost j z.re := by ring
  · intro sign j z hz
    have h := G.side_buffer sign j z hz
    have href := G.reference_positive sign j j z.re hz.1.1
    have hpow : 0 < Real.rpow (P.referenceLog j z.re) (G.sidePower + 1) :=
      Real.rpow_pos_of_pos (by linarith [href]) _
    have hden : 0 < G.constant * Real.rpow (P.referenceLog j z.re) (G.sidePower + 1) :=
      mul_pos G.constant_positive hpow
    have hdenle : G.constant * Real.rpow (P.referenceLog j z.re) (G.sidePower + 1) ≤
        M * Real.rpow (P.referenceLog j z.re) (G.sidePower + 1) :=
      mul_le_mul_of_nonneg_right hM hpow.le
    have hscale : 0 ≤ P.scale j z.re := by
      unfold FreePath.scale
      exact (Real.exp_pos _).le
    have hdiv := div_le_div_of_nonneg_left hscale hden hdenle
    calc
      G.sideWeight * (∑ i ∈ Finset.univ.filter (j < ·),
          ((G.determination sign j).scale i z).re) +
          P.scale j z.re / (M * Real.rpow (P.referenceLog j z.re) (G.sidePower + 1))
        ≤ G.sideWeight * (∑ i ∈ Finset.univ.filter (j < ·),
          ((G.determination sign j).scale i z).re) +
          P.scale j z.re / (G.constant * Real.rpow (P.referenceLog j z.re) (G.sidePower + 1)) :=
            add_le_add le_rfl hdiv
      _ ≤ ((G.determination sign j).scale j z).re := h
  · intro sign j hj z hz
    have h := G.exceptional_speed_bound sign j hj z hz
    have he := cutEnteringExceptional_nonneg P j
    exact h.trans (add_le_add (mul_le_mul_of_nonneg_right hM he) le_rfl)
  · intro sign j hj u hu hlarge
    have hOld : G.constant < P.enteringExceptional j := lt_of_le_of_lt hM hlarge
    have h := G.exceptional_large_speed sign j hj u hu hOld
    exact (div_le_div_of_nonneg_left (by positivity) G.constant_positive hM).trans h
  · intro sign j z hz hbelow
    have h := G.inward_buffer sign j z hz hbelow
    have href := G.reference_positive sign j j z.re hz.1
    have hpow : 0 < Real.rpow (P.referenceLog j z.re) (G.sidePower + 1) :=
      Real.rpow_pos_of_pos (by linarith [href]) _
    have hden : 0 < G.constant * Real.rpow (P.referenceLog j z.re) (G.sidePower + 1) :=
      mul_pos G.constant_positive hpow
    have hdenle : G.constant * Real.rpow (P.referenceLog j z.re) (G.sidePower + 1) ≤
        M * Real.rpow (P.referenceLog j z.re) (G.sidePower + 1) :=
      mul_le_mul_of_nonneg_right hM hpow.le
    have hscale : 0 ≤ P.scale j z.re := by
      unfold FreePath.scale
      exact (Real.exp_pos _).le
    have hdiv := div_le_div_of_nonneg_left hscale hden hdenle
    calc
      G.sideWeight * (∑ i ∈ Finset.univ.filter (j < ·),
          ((G.determination sign j).scale i z).re) +
          P.scale j z.re / (M * Real.rpow (P.referenceLog j z.re) (G.sidePower + 1))
        ≤ G.sideWeight * (∑ i ∈ Finset.univ.filter (j < ·),
          ((G.determination sign j).scale i z).re) +
          P.scale j z.re / (G.constant * Real.rpow (P.referenceLog j z.re) (G.sidePower + 1)) :=
            add_le_add le_rfl hdiv
      _ ≤ ((G.determination sign j).scale j z).re := h

/-- Replacing the rooms of an angular geometry by rooms with the same good contours and sides,
with collar widths no larger than before, and with the entering, fringe and root relations of
the source. The collar bounds are supplied directly, since the collar widths change. -/
private theorem cutReplaceRooms {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    (G : AngularGeometry P) (R : (sign : Bool) → Fin m → BandRoom sign) (bp : ℕ)
    (hbp : G.bufferPower ≤ bp)
    (hstart : ∀ sign j, (R sign j).start = G.commonStart)
    (hgood : ∀ sign j, (R sign j).good = (G.room sign j).good)
    (hside : ∀ sign j, (R sign j).side = (G.room sign j).side)
    (hcollar : ∀ sign j u, G.commonStart < u →
      (R sign j).collarWidth u ≤ (G.room sign j).collarWidth u)
    (hcollarLower : ∀ sign j u, G.commonStart < u →
      G.epsilon j / (G.constant * (P.rate j u) ^ 2) ≤ (R sign j).collarWidth u)
    (hcollarUpper : ∀ sign j u, G.commonStart < u →
      (R sign j).collarWidth u ≤ G.constant * G.epsilon j / (P.rate j u) ^ 2)
    (hcollarQuarter : ∀ sign j u, G.commonStart < u →
      (R sign j).collarWidth u ≤ G.epsilon j / (4 * (P.rate j u) ^ 2))
    (hdom : ∀ sign j, (R sign j).domain ⊆ (G.room sign j).domain)
    (hsw : ∀ sign j u, G.commonStart < u →
      (R sign j).sideWidth u ≤ (G.room sign j).sideWidth u)
    (hswl : ∀ sign j u, G.commonStart < u →
      1 / (G.constant * P.rate j u * (1 + P.referenceLog j u) ^ bp) ≤ (R sign j).sideWidth u)
    (hentering : ∀ sign (j : Fin m) (h : 0 < j.val) u, G.commonStart < u →
      (R sign j).lower u =
        (R sign ⟨j.val - 1, by omega⟩).good u - (R sign ⟨j.val - 1, by omega⟩).collarWidth u)
    (hentering_overlap : ∀ (sign : Bool) (j : Fin m) (h : 0 < j.val),
      (R sign ⟨j.val - 1, by omega⟩).collar ⊆ (R sign j).domain)
    (hfringe_overlap : ∀ (sign : Bool) (j : Fin m) (h : j.val + 1 < m),
      (R sign j).fringe ⊆ (R sign ⟨j.val + 1, h⟩).domain)
    (hroot : ∀ j : Fin m, j.val = 0 → ∀ (sign : Bool) (u : ℝ),
      G.commonStart < u → (u : ℂ) ∈ (R sign j).domain)
    (hfirst : ∀ j : Fin m, j.val = 0 → ∀ (sign : Bool) (u : ℝ),
      G.commonStart < u → -(R sign j).lower u ≤ (R (!sign) j).good u) :
    ∃ G' : AngularGeometry P, G'.room = R ∧
      G'.commonStart = G.commonStart ∧ G'.determination = G.determination ∧
      G'.sideWeight = G.sideWeight ∧ G'.sidePower = G.sidePower ∧ G'.epsilon = G.epsilon ∧
      G'.constant = G.constant ∧ G'.error = G.error ∧ G'.jetOrder = G.jetOrder ∧
      G'.polylogPower = G.polylogPower ∧ G'.bufferPower = bp := by
  have hstartG : ∀ sign j u, (R sign j).start < u → (G.room sign j).start < u := by
    intro sign j u hu
    rw [G.common_start sign j, ← hstart sign j]
    exact hu
  have hcollarSub : ∀ sign j, (R sign j).collar ⊆ (G.room sign j).collar := by
    intro sign j z hz
    rcases hz with ⟨hzDom, hzCollar⟩
    refine ⟨(hdom sign j) hzDom, ?_⟩
    have hu : G.commonStart < z.re := by
      have h1 : (R sign j).start < z.re := hzDom.1
      rw [hstart sign j] at h1
      exact h1
    have hc := hcollar sign j z.re hu
    have hzCollar' : |signedHeight sign z - (G.room sign j).good z.re| <
        (R sign j).collarWidth z.re := by
      rw [← hgood sign j]
      exact hzCollar
    exact lt_of_lt_of_le hzCollar' hc
  have hfringeSub : ∀ sign j, (R sign j).fringe ⊆ (G.room sign j).fringe := by
    intro sign j z hz
    change z ∈ (R sign j).domain ∧
      (R sign j).good z.re - (R sign j).collarWidth z.re < signedHeight sign z ∧
      signedHeight sign z ≤ (R sign j).side z.re at hz
    have hu : G.commonStart < z.re := by
      have h1 : (R sign j).start < z.re := hz.1.1
      rw [hstart sign j] at h1
      exact h1
    have hc := hcollar sign j z.re hu
    have hg : (R sign j).good z.re = (G.room sign j).good z.re := by rw [hgood sign j]
    have hs : (R sign j).side z.re = (G.room sign j).side z.re := by rw [hside sign j]
    refine ⟨(hdom sign j) hz.1, ?_, ?_⟩
    · linarith [hz.2.1]
    · linarith [hz.2.2]
  let G' : AngularGeometry P := {
    G with
    room := R
    common_start := hstart
    domain_inside := fun sign j z hz => G.domain_inside sign j ((hdom sign j) hz)
    path_domain := fun sign j z hz => G.path_domain sign j ((hdom sign j) hz)
    reference_positive := fun sign j i u hu => by
      exact G.reference_positive sign j i u (hstartG sign j u hu)
    real_rate_bounds := fun sign j i u hu => by
      exact G.real_rate_bounds sign j i u (hstartG sign j u hu)
    real_rate_order := fun sign j i l u hu hil => by
      exact G.real_rate_order sign j i l u (hstartG sign j u hu) hil
    real_gap_bounds := fun sign j i l u hu hil => by
      exact G.real_gap_bounds sign j i l u (hstartG sign j u hu) hil
    relative_gap_speed := fun sign j i h u hu => by
      exact G.relative_gap_speed sign j i h u (hstartG sign j u hu)
    reference_jet_bounds := fun sign j i r u hr horder hu => by
      exact G.reference_jet_bounds sign j i r u hr horder (hstartG sign j u hu)
    gap_jet_bounds := fun sign j i l r u hil hr horder hu => by
      exact G.gap_jet_bounds sign j i l r u hil hr horder (hstartG sign j u hu)
    second_rate_small := fun sign j i u hu => by
      exact G.second_rate_small sign j i u (hstartG sign j u hu)
    angular_width := fun sign j z hz => by
      exact G.angular_width sign j z ((hdom sign j) hz)
    angular_real := fun sign j i z hji hz => by
      exact G.angular_real sign j i z hji ((hdom sign j) hz)
    angular_imaginary := fun sign j i z hji hz => by
      exact G.angular_imaginary sign j i z hji ((hdom sign j) hz)
    angular_gap := fun sign j i l z hji hil hz => by
      exact G.angular_gap sign j i l z hji hil ((hdom sign j) hz)
    angular_speed := fun sign j i z hji hz => by
      exact G.angular_speed sign j i z hji ((hdom sign j) hz)
    vertical_real_speed := fun sign j i z hji hz => by
      exact G.vertical_real_speed sign j i z hji ((hdom sign j) hz)
    horizontal_phase := fun sign j => (G.horizontal_phase sign j).imp fun _ =>
      Exists.imp fun _ h z hz hU => h z ((hdom sign j) hz) hU
    free_path_jets := fun sign j l r z hnode horder hz => by
      exact G.free_path_jets sign j l r z hnode horder ((hdom sign j) hz)
    collar_width_lower := fun sign j u hu => by
      exact hcollarLower sign j u (by rw [hstart sign j] at hu; exact hu)
    collar_width_upper := fun sign j u hu => by
      exact hcollarUpper sign j u (by rw [hstart sign j] at hu; exact hu)
    collar_width_quarter := fun sign j u hu => by
      exact hcollarQuarter sign j u (by rw [hstart sign j] at hu; exact hu)
    side_width_lower := fun sign j u hu => hswl sign j u (by
      have hc : G.commonStart < u := by simpa only [hstart sign j] using hu
      exact hc)
    rates_positive := fun sign j u hu =>
      G.rates_positive sign j u (hstartG sign j u hu)
    good_equation := fun sign j u hu => by
      simpa only [hgood sign j] using G.good_equation sign j u (hstartG sign j u hu)
    good_phase := fun sign j u hu => by
      simpa only [hgood sign j] using G.good_phase sign j u (hstartG sign j u hu)
    side_equation := fun sign j u hu => by
      simpa only [hside sign j] using G.side_equation sign j u (hstartG sign j u hu)
    side_approximation := fun sign j z hz => by
      exact G.side_approximation sign j z ((hdom sign j) hz)
    good_cost := fun sign j z hz => by
      exact G.good_cost sign j z (hcollarSub sign j hz)
    bufferPower := bp
    retained_buffer := fun sign j i z hji hz => by
      have hzG : z ∈ (G.room sign j).domain := (hdom sign j) hz
      have hL : 1 < P.referenceLog i z.re :=
        G.reference_positive sign j i z.re hzG.1
      have hbase : 1 ≤ 1 + P.referenceLog i z.re := by linarith
      have hpow : (1 + P.referenceLog i z.re) ^ G.bufferPower ≤
          (1 + P.referenceLog i z.re) ^ bp := pow_le_pow_right₀ hbase hbp
      calc
        P.scale i z.re / (1 + P.referenceLog i z.re) ^ bp ≤
            P.scale i z.re / (1 + P.referenceLog i z.re) ^ G.bufferPower := by
          apply div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity)
          exact hpow
        _ ≤ ((G.determination sign j).scale i z).re :=
          G.retained_buffer sign j i z hji hzG
    side_buffer := fun sign j z hz => by
      exact G.side_buffer sign j z (hfringeSub sign j hz)
    later_ratio := fun sign j i l z hji hil hz => by
      exact G.later_ratio sign j i l z hji hil (hfringeSub sign j hz)
    later_join_cost := fun sign j i z hji hz => by
      exact G.later_join_cost sign j i z hji (hcollarSub sign j hz)
    exceptional_speed_bound := fun sign j h z hz => by
      exact G.exceptional_speed_bound sign j h z ((hdom sign j) hz)
    exceptional_large_speed := fun sign j h u hu hlarge => by
      exact G.exceptional_large_speed sign j h u (hstartG sign j u hu) hlarge
    entering_boundary := fun sign j h u hu => by
      exact hentering sign j h u hu
    contours_nested := fun sign j h u hu => by
      have huC : G.commonStart < u := by simpa only [hstart sign j] using hu
      have hwidth := hsw sign j u huC
      have hc := hcollar sign ⟨j.val + 1, h⟩ u huC
      have hgu : (R sign ⟨j.val + 1, h⟩).good u = (G.room sign ⟨j.val + 1, h⟩).good u := by
        rw [hgood sign ⟨j.val + 1, h⟩]
      have hs : (R sign j).side u = (G.room sign j).side u := by rw [hside sign j]
      have hmain := G.contours_nested sign j h u huC
      linarith [hwidth, hc, hgu, hs, hmain]
    inward_positive := fun sign j z hz hbelow => by
      have hzG : z ∈ (G.room sign j).domain := (hdom sign j) hz
      have hbelowG : signedHeight sign z < (G.room sign j).side z.re := by
        simpa only [hside sign j] using hbelow
      exact G.inward_positive sign j z hzG hbelowG
    inward_buffer := fun sign j z hz hbelow => by
      have hzG : z ∈ (G.room sign j).domain := (hdom sign j) hz
      have hbelowG : signedHeight sign z ≤ (G.room sign j).side z.re := by
        simpa only [hside sign j] using hbelow
      exact G.inward_buffer sign j z hzG hbelowG
    entering_overlap := hentering_overlap
    fringe_overlap := hfringe_overlap
    first_lower := fun j hj sign u hu => hfirst j hj sign u hu
    root_ray := fun j hj sign u hu => by
      exact hroot j hj sign u (by simpa only [hstart sign j] using hu)
  }
  refine ⟨G', ?_⟩
  simp [G']

/-- Order relations of one cut room, in real numbers. The new lower boundary is the larger of the
two old ones, the new collar is no wider than the old collar of the later geometry or the old
collar shifted by the difference of the good contours, the new upper boundary is cut by both old
upper boundaries and by the side plus a cap, and the side width is half the room above the side. -/
private theorem cut_arith (a b gp g0 cp c0 sp s0 wp w0 Up U0 cap : ℝ)
    (h1 : a < gp - cp) (h2 : gp + cp < sp - wp) (h3 : sp + wp < Up)
    (h4 : b < g0 - c0) (h6 : s0 + w0 < U0)
    (hs : sp < s0 + w0 / 2) (hw0 : 0 < w0) (hcap : 0 < cap)
    (hcw : cap / 2 ≤ wp) :
    max a b < gp - min cp (c0 + (gp - g0)) ∧
    gp + min cp (c0 + (gp - g0)) < sp - (min (min Up U0) (sp + cap) - sp) / 2 ∧
    sp + (min (min Up U0) (sp + cap) - sp) / 2 < min (min Up U0) (sp + cap) ∧
    sp < min (min Up U0) (sp + cap) ∧
    (min (min Up U0) (sp + cap) - sp) / 2 ≤ cap / 2 := by
  have hCw1 : min cp (c0 + (gp - g0)) ≤ cp := min_le_left _ _
  have hCw2 : min cp (c0 + (gp - g0)) ≤ c0 + (gp - g0) := min_le_right _ _
  have hU1 : min (min Up U0) (sp + cap) ≤ sp + cap := min_le_right _ _
  have hUpos : sp < min (min Up U0) (sp + cap) :=
    lt_min (lt_min (by linarith) (by linarith)) (by linarith)
  refine ⟨max_lt (by linarith) (by linarith), by linarith, by linarith, hUpos, by linarith⟩

/-- Side width bound of the cut room: a width of the later geometry at least `2 / (C' Λ p^b')`
fits below the old side width `w0` after the enlargement. -/
private theorem cut_side_bound (Λ p C₀ C' w0 : ℝ) (b₀ b' : ℕ)
    (hΛ : 0 < Λ) (hp : 1 ≤ p) (hC₀ : 0 < C₀) (hCC : 4 * C₀ ≤ C') (hb : b₀ ≤ b')
    (hw : 1 / (C₀ * Λ * p ^ b₀) ≤ w0) :
    2 / (C' * Λ * p ^ b') ≤ w0 / 2 := by
  have hpb0 : 0 < p ^ b₀ := pow_pos (by linarith) _
  have hpb : p ^ b₀ ≤ p ^ b' := pow_le_pow_right₀ hp hb
  have hC'pos : 0 < C' := by linarith
  have hX : 0 < C' * Λ * p ^ b' := mul_pos (mul_pos hC'pos hΛ) (pow_pos (by linarith) _)
  have hY : 0 < 2 * (C₀ * Λ * p ^ b₀) :=
    mul_pos (by norm_num) (mul_pos (mul_pos hC₀ hΛ) hpb0)
  have h3 : 4 * C₀ * p ^ b₀ ≤ C' * p ^ b' :=
    le_trans (mul_le_mul_of_nonneg_right hCC hpb0.le) (mul_le_mul_of_nonneg_left hpb hC'pos.le)
  have h4 : 2 / (C' * Λ * p ^ b') ≤ 1 / (2 * (C₀ * Λ * p ^ b₀)) := by
    rw [div_le_div_iff₀ hX hY]
    nlinarith [mul_le_mul_of_nonneg_left h3 hΛ.le]
  have h5 : 1 / (2 * (C₀ * Λ * p ^ b₀)) = (1 / (C₀ * Λ * p ^ b₀)) / 2 := by ring
  linarith [h4, h5, hw]

/-- The index one below a positive index, read back to the original index. -/
private theorem fin_pred_succ {m : ℕ} (j : Fin m) (h : 0 < j.val) (h' : j.val - 1 + 1 < m) :
    (⟨j.val - 1 + 1, h'⟩ : Fin m) = j :=
  Fin.ext (by show j.val - 1 + 1 = j.val; omega)

/-- The cap on the side width, four over the product of the constant, the rate and the power of
the base. The maxima keep it continuous on the whole line. -/
private def cutCap {m k : ℕ} {F : FlagSignature m k} (P : FreePath F) (C' : ℝ) (b' : ℕ)
    (j : Fin m) (u : ℝ) : ℝ :=
  4 / (C' * max (P.rate j u) (1 / C') * (max (1 + P.referenceLog j u) 1) ^ b')

private def cutLower {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    (G G₀ : AngularGeometry P) (sign : Bool) (j : Fin m) (u : ℝ) : ℝ :=
  max ((G.room sign j).lower u) ((G₀.room sign j).lower u)

private def cutUpper {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    (G G₀ : AngularGeometry P) (C' : ℝ) (b' : ℕ) (sign : Bool) (j : Fin m) (u : ℝ) : ℝ :=
  min (min ((G.room sign j).upper u) ((G₀.room sign j).upper u))
    ((G.room sign j).side u + cutCap P C' b' j u)

private def cutCollar {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    (G G₀ : AngularGeometry P) (sign : Bool) (j : Fin m) (u : ℝ) : ℝ :=
  min ((G.room sign j).collarWidth u)
    ((G₀.room sign j).collarWidth u + ((G.room sign j).good u - (G₀.room sign j).good u))

private def cutSideWidth {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    (G G₀ : AngularGeometry P) (C' : ℝ) (b' : ℕ) (sign : Bool) (j : Fin m) (u : ℝ) : ℝ :=
  (cutUpper G G₀ C' b' sign j u - (G.room sign j).side u) / 2

private theorem cutCap_pos {m k : ℕ} {F : FlagSignature m k} (P : FreePath F) (C' : ℝ)
    (hC' : 0 < C') (b' : ℕ) (j : Fin m) (u : ℝ) : 0 < cutCap P C' b' j u := by
  unfold cutCap
  apply div_pos (by norm_num)
  exact mul_pos (mul_pos hC' (lt_of_lt_of_le (one_div_pos.mpr hC') (le_max_right _ _)))
    (pow_pos (lt_of_lt_of_le one_pos (le_max_right _ _)) _)

private theorem cutCap_continuous {m k : ℕ} {F : FlagSignature m k} (P : FreePath F)
    (C' : ℝ) (hC' : 0 < C') (b' : ℕ) (j : Fin m) : Continuous (cutCap P C' b' j) := by
  have hrate : Continuous (P.rate j) := by
    have h1 : Continuous fun u => fderiv ℝ (P.referenceLog j) u 1 :=
      ((P.referenceLog_smooth j).continuous_fderiv (by simp)).clm_apply continuous_const
    have h2 : P.rate j = fun u => fderiv ℝ (P.referenceLog j) u 1 := by
      funext u
      rw [fderiv_apply_one_eq_deriv]
      rfl
    rw [h2]
    exact h1
  have hf : Continuous (P.referenceLog j) := ContDiff.continuous (P.referenceLog_smooth j)
  unfold cutCap
  refine Continuous.div continuous_const ?_ ?_
  · exact (continuous_const.mul (hrate.max continuous_const)).mul
      (((continuous_const.add hf).max continuous_const).pow b')
  · intro u
    exact (mul_pos (mul_pos hC' (lt_of_lt_of_le (one_div_pos.mpr hC') (le_max_right _ _)))
      (pow_pos (lt_of_lt_of_le one_pos (le_max_right _ _)) _)).ne'

private theorem rate_gt_inv {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    (G : AngularGeometry P) (C' : ℝ) (hC : G.constant ≤ C') (hC' : 0 < C') (sign : Bool)
    (j : Fin m) {u : ℝ} (hu : G.commonStart < u) : 1 / C' < P.rate j u := by
  have hs : (G.room sign j).start < u := by rw [G.common_start sign j]; exact hu
  have hlo := (G.real_rate_bounds sign j j u hs).1
  have hf : 1 < P.referenceLog j u := G.reference_positive sign j j u hs
  have h1 : P.referenceLog j u / C' ≤ P.referenceLog j u / G.constant :=
    div_le_div_of_nonneg_left (by linarith) G.constant_positive hC
  have h2 : 1 / C' < P.referenceLog j u / C' := div_lt_div_of_pos_right hf hC'
  linarith

private theorem cutCap_eq {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    (G : AngularGeometry P) (C' : ℝ) (hC : G.constant ≤ C') (hC' : 0 < C') (b' : ℕ)
    (sign : Bool) (j : Fin m) {u : ℝ} (hu : G.commonStart < u) :
    cutCap P C' b' j u = 4 / (C' * P.rate j u * (1 + P.referenceLog j u) ^ b') := by
  have hs : (G.room sign j).start < u := by rw [G.common_start sign j]; exact hu
  have hf : 1 < P.referenceLog j u := G.reference_positive sign j j u hs
  have hr := rate_gt_inv G C' hC hC' sign j hu
  unfold cutCap
  rw [max_eq_left (le_of_lt hr), max_eq_left (by linarith : (1:ℝ) ≤ 1 + P.referenceLog j u)]

private theorem cutCollar_pos {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    (G G₀ : AngularGeometry P) (hstart : G₀.commonStart ≤ G.commonStart)
    (hgood : ∀ sign j u, G.commonStart < u → (G₀.room sign j).good u ≤ (G.room sign j).good u)
    (sign : Bool) (j : Fin m) {u : ℝ} (hu : G.commonStart < u) :
    0 < cutCollar G G₀ sign j u := by
  have hs : (G.room sign j).start < u := by rw [G.common_start sign j]; exact hu
  have hs₀ : (G₀.room sign j).start < u := by
    rw [G₀.common_start sign j]; exact lt_of_le_of_lt hstart hu
  unfold cutCollar
  exact lt_min ((G.room sign j).collar_positive u hs)
    (add_pos_of_pos_of_nonneg ((G₀.room sign j).collar_positive u hs₀)
      (sub_nonneg.mpr (hgood sign j u hu)))

private theorem cutCollar_small {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    (G G₀ : AngularGeometry P) (sign : Bool) (j : Fin m) {u : ℝ} (hu : G.commonStart < u) :
    0 < (G.room sign j).good u ∧ cutCollar G G₀ sign j u < (G.room sign j).good u / 4 := by
  have hs : (G.room sign j).start < u := by rw [G.common_start sign j]; exact hu
  have h := (G.room sign j).collar_small u hs
  exact ⟨h.1, lt_of_le_of_lt (min_le_left _ _) h.2⟩

/-- Order relations and side width facts of the cut room at one point above the start. -/
private theorem cut_ordered {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    (G G₀ : AngularGeometry P) (C' : ℝ) (b' : ℕ) (hC : G.constant ≤ C') (hC' : 0 < C')
    (hstart : G₀.commonStart ≤ G.commonStart)
    (hside : ∀ sign j u, G.commonStart < u →
      (G.room sign j).side u < (G₀.room sign j).side u + (G₀.room sign j).sideWidth u / 2)
    (hsw : ∀ sign j u, G.commonStart < u →
      2 / (C' * P.rate j u * (1 + P.referenceLog j u) ^ b') ≤ (G.room sign j).sideWidth u)
    (sign : Bool) (j : Fin m) {u : ℝ} (hu : G.commonStart < u) :
    (cutLower G G₀ sign j u < (G.room sign j).good u - cutCollar G G₀ sign j u ∧
      (G.room sign j).good u + cutCollar G G₀ sign j u <
        (G.room sign j).side u - cutSideWidth G G₀ C' b' sign j u ∧
      (G.room sign j).side u + cutSideWidth G G₀ C' b' sign j u <
        cutUpper G G₀ C' b' sign j u) ∧
    0 < cutSideWidth G G₀ C' b' sign j u ∧
    cutSideWidth G G₀ C' b' sign j u ≤ cutCap P C' b' j u / 2 := by
  have hs : (G.room sign j).start < u := by rw [G.common_start sign j]; exact hu
  have hs₀ : (G₀.room sign j).start < u := by
    rw [G₀.common_start sign j]; exact lt_of_le_of_lt hstart hu
  obtain ⟨h1, h2, h3⟩ := (G.room sign j).ordered u hs
  obtain ⟨h4, h5, h6⟩ := (G₀.room sign j).ordered u hs₀
  have hcap : cutCap P C' b' j u / 2 ≤ (G.room sign j).sideWidth u := by
    rw [cutCap_eq G C' hC hC' b' sign j hu]
    have e : 4 / (C' * P.rate j u * (1 + P.referenceLog j u) ^ b') / 2 =
        2 / (C' * P.rate j u * (1 + P.referenceLog j u) ^ b') := by ring
    rw [e]
    exact hsw sign j u hu
  have key := cut_arith ((G.room sign j).lower u) ((G₀.room sign j).lower u)
    ((G.room sign j).good u) ((G₀.room sign j).good u)
    ((G.room sign j).collarWidth u) ((G₀.room sign j).collarWidth u)
    ((G.room sign j).side u) ((G₀.room sign j).side u)
    ((G.room sign j).sideWidth u) ((G₀.room sign j).sideWidth u)
    ((G.room sign j).upper u) ((G₀.room sign j).upper u) (cutCap P C' b' j u)
    h1 h2 h3 h4 h6 (hside sign j u hu)
    ((G₀.room sign j).side_positive u hs₀) (cutCap_pos P C' hC' b' j u) hcap
  unfold cutLower cutCollar cutSideWidth cutUpper
  exact ⟨⟨key.1, key.2.1, key.2.2.1⟩, by linarith [key.2.2.2.1], key.2.2.2.2⟩

/-- The cut room of a later geometry against an earlier one, with the constant of the later
geometry replaced by `C'` in the cap. -/
private def cutRoom {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    (G G₀ : AngularGeometry P) (C' : ℝ) (b' : ℕ) (hC : G.constant ≤ C') (hC' : 0 < C')
    (hstart : G₀.commonStart ≤ G.commonStart)
    (hgood : ∀ sign j u, G.commonStart < u → (G₀.room sign j).good u ≤ (G.room sign j).good u)
    (hside : ∀ sign j u, G.commonStart < u →
      (G.room sign j).side u < (G₀.room sign j).side u + (G₀.room sign j).sideWidth u / 2)
    (hsw : ∀ sign j u, G.commonStart < u →
      2 / (C' * P.rate j u * (1 + P.referenceLog j u) ^ b') ≤ (G.room sign j).sideWidth u)
    (sign : Bool) (j : Fin m) : BandRoom sign where
  start := G.commonStart
  lower := cutLower G G₀ sign j
  good := (G.room sign j).good
  side := (G.room sign j).side
  upper := cutUpper G G₀ C' b' sign j
  collarWidth := cutCollar G G₀ sign j
  sideWidth := cutSideWidth G G₀ C' b' sign j
  continuous_lower := (G.room sign j).continuous_lower.max (G₀.room sign j).continuous_lower
  continuous_good := (G.room sign j).continuous_good
  continuous_side := (G.room sign j).continuous_side
  continuous_upper := ((G.room sign j).continuous_upper.min (G₀.room sign j).continuous_upper).min
    ((G.room sign j).continuous_side.add (cutCap_continuous P C' hC' b' j))
  smooth_good := by
    have h := (G.room sign j).smooth_good
    rw [G.common_start sign j] at h
    exact h
  collar_positive := fun u hu => cutCollar_pos G G₀ hstart hgood sign j hu
  side_positive := fun u hu => (cut_ordered G G₀ C' b' hC hC' hstart hside hsw sign j hu).2.1
  collar_small := fun u hu => cutCollar_small G G₀ sign j hu
  ordered := fun u hu => (cut_ordered G G₀ C' b' hC hC' hstart hside hsw sign j hu).1

/-- Real arithmetic of the entering boundary: the larger of the two old lower boundaries is the good
contour of the predecessor minus the narrower collar. -/
private theorem cut_entering_arith (a b c d : ℝ) :
    max (a - b) (c - d) = a - min b (d + (a - c)) := by
  rcases le_total b (d + (a - c)) with h | h
  · rw [min_eq_left h, max_eq_left] <;> linarith
  · rw [min_eq_right h, max_eq_right] <;> linarith

/-- The entering boundary of a cut room is the good contour of the predecessor minus its collar. -/
private theorem cut_entering {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    (G G₀ : AngularGeometry P) (hstart : G₀.commonStart ≤ G.commonStart)
    (sign : Bool) (j : Fin m) (h : 0 < j.val) {u : ℝ} (hu : G.commonStart < u) :
    cutLower G G₀ sign j u =
      (G.room sign ⟨j.val - 1, by omega⟩).good u -
        cutCollar G G₀ sign ⟨j.val - 1, by omega⟩ u := by
  have hu₀ : G₀.commonStart < u := lt_of_le_of_lt hstart hu
  have e1 := G.entering_boundary sign j h u hu
  have e2 := G₀.entering_boundary sign j h u hu₀
  unfold cutLower cutCollar
  rw [e1, e2]
  exact cut_entering_arith _ _ _ _

/-- A cut room lies in the domain of the later geometry. -/
private theorem cut_domain_le_G {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    (G G₀ : AngularGeometry P) (C' : ℝ) (b' : ℕ) (hC : G.constant ≤ C') (hC' : 0 < C')
    (hstart : G₀.commonStart ≤ G.commonStart)
    (hgood : ∀ sign j u, G.commonStart < u → (G₀.room sign j).good u ≤ (G.room sign j).good u)
    (hside : ∀ sign j u, G.commonStart < u →
      (G.room sign j).side u < (G₀.room sign j).side u + (G₀.room sign j).sideWidth u / 2)
    (hsw : ∀ sign j u, G.commonStart < u →
      2 / (C' * P.rate j u * (1 + P.referenceLog j u) ^ b') ≤ (G.room sign j).sideWidth u)
    (sign : Bool) (j : Fin m) :
    (cutRoom G G₀ C' b' hC hC' hstart hgood hside hsw sign j).domain ⊆
      (G.room sign j).domain := by
  intro z hz
  obtain ⟨h1, h2, h3⟩ := hz
  refine ⟨?_, lt_of_le_of_lt (le_max_left _ _) h2, ?_⟩
  · rw [G.common_start sign j]
    exact h1
  · exact lt_of_lt_of_le h3 ((min_le_left _ _).trans (min_le_left _ _))

/-- A cut room lies in the domain of the earlier geometry. -/
private theorem cut_domain_le_G₀ {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    (G G₀ : AngularGeometry P) (C' : ℝ) (b' : ℕ) (hC : G.constant ≤ C') (hC' : 0 < C')
    (hstart : G₀.commonStart ≤ G.commonStart)
    (hgood : ∀ sign j u, G.commonStart < u → (G₀.room sign j).good u ≤ (G.room sign j).good u)
    (hside : ∀ sign j u, G.commonStart < u →
      (G.room sign j).side u < (G₀.room sign j).side u + (G₀.room sign j).sideWidth u / 2)
    (hsw : ∀ sign j u, G.commonStart < u →
      2 / (C' * P.rate j u * (1 + P.referenceLog j u) ^ b') ≤ (G.room sign j).sideWidth u)
    (sign : Bool) (j : Fin m) :
    (cutRoom G G₀ C' b' hC hC' hstart hgood hside hsw sign j).domain ⊆
      (G₀.room sign j).domain := by
  intro z hz
  obtain ⟨h1, h2, h3⟩ := hz
  refine ⟨?_, lt_of_le_of_lt (le_max_right _ _) h2, ?_⟩
  · rw [G₀.common_start sign j]
    exact lt_of_le_of_lt hstart h1
  · exact lt_of_lt_of_le h3 ((min_le_left _ _).trans (min_le_right _ _))

/-- The side of a room is positive above the start: it lies above the good contour plus collar. -/
private theorem room_side_pos {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    (G : AngularGeometry P) (sign : Bool) (j : Fin m) {u : ℝ} (hu : G.commonStart < u) :
    0 < (G.room sign j).side u := by
  have hs : (G.room sign j).start < u := by rw [G.common_start sign j]; exact hu
  have h1 := (G.room sign j).ordered u hs
  have hg := (G.room sign j).collar_small u hs
  have hw := (G.room sign j).side_positive u hs
  linarith [h1.2.1, hg.1, hw, (G.room sign j).collar_positive u hs]

/-- The side of the predecessor room lies below the next good contour, with its side width. -/
private theorem contours_pred {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    (G : AngularGeometry P) (sign : Bool) (j : Fin m) (h : 0 < j.val) {u : ℝ}
    (hu : G.commonStart < u) :
    (G.room sign ⟨j.val - 1, by omega⟩).side u +
        (G.room sign ⟨j.val - 1, by omega⟩).sideWidth u <
      (G.room sign j).good u - (G.room sign j).collarWidth u := by
  have h' : j.val - 1 + 1 < m := by have := j.isLt; omega
  have hc := G.contours_nested sign ⟨j.val - 1, by omega⟩ h' u hu
  rw [fin_pred_succ j h h'] at hc
  exact hc

/-- Above the start, the real ray lies in the room, since the boundaries of the first band
are negative below and positive above. -/
private theorem cut_root {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    (G G₀ : AngularGeometry P) (C' : ℝ) (b' : ℕ) (hC : G.constant ≤ C') (hC' : 0 < C')
    (hstart : G₀.commonStart ≤ G.commonStart)
    (hgood : ∀ sign j u, G.commonStart < u → (G₀.room sign j).good u ≤ (G.room sign j).good u)
    (hside : ∀ sign j u, G.commonStart < u →
      (G.room sign j).side u < (G₀.room sign j).side u + (G₀.room sign j).sideWidth u / 2)
    (hsw : ∀ sign j u, G.commonStart < u →
      2 / (C' * P.rate j u * (1 + P.referenceLog j u) ^ b') ≤ (G.room sign j).sideWidth u)
    (j : Fin m) (hj : j.val = 0) (sign : Bool) {u : ℝ} (hu : G.commonStart < u) :
    (u : ℂ) ∈ (cutRoom G G₀ C' b' hC hC' hstart hgood hside hsw sign j).domain := by
  have hs : (G.room sign j).start < u := by rw [G.common_start sign j]; exact hu
  have hs₀ : (G₀.room sign j).start < u := by
    rw [G₀.common_start sign j]; exact lt_of_le_of_lt hstart hu
  obtain ⟨_, hl, hr⟩ := G.root_ray j hj sign u hs
  obtain ⟨_, hl₀, hr₀⟩ := G₀.root_ray j hj sign u hs₀
  have him : signedHeight sign (u : ℂ) = 0 := by simp [signedHeight]
  have hre : (u : ℂ).re = u := by simp
  rw [him, hre] at hl hr hl₀ hr₀
  refine ⟨?_, ?_, ?_⟩
  · show G.commonStart < (u : ℂ).re
    rw [hre]
    exact hu
  · show cutLower G G₀ sign j (u : ℂ).re < signedHeight sign (u : ℂ)
    rw [him, hre]
    unfold cutLower
    exact max_lt hl hl₀
  · show signedHeight sign (u : ℂ) < cutUpper G G₀ C' b' sign j (u : ℂ).re
    rw [him, hre]
    unfold cutUpper
    have hpos := room_side_pos G sign j hu
    exact lt_min (lt_min hr hr₀) (by linarith [cutCap_pos P C' hC' b' j u])

/-- The first-band condition of the cut room, from the first-band condition of the later
geometry, since the cut lower boundary is at least the later one. -/
private theorem cut_first {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    (G G₀ : AngularGeometry P)
    (j : Fin m) (hj : j.val = 0) (sign : Bool) {u : ℝ} (hu : G.commonStart < u) :
    -(cutLower G G₀ sign j u) ≤ (G.room (!sign) j).good u := by
  unfold cutLower
  exact (neg_le_neg (le_max_left _ _)).trans (G.first_lower j hj sign u hu)

/-- The start of a room, read from the common start of the geometry. -/
private theorem room_start {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    (G : AngularGeometry P) (sign : Bool) (j : Fin m) {u : ℝ} (hu : G.commonStart < u) :
    (G.room sign j).start < u := by
  rw [G.common_start sign j]
  exact hu

/-- The collar of the predecessor cut room lies in the domain of the cut room. -/
private theorem cut_entering_overlap {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    (G G₀ : AngularGeometry P) (C' : ℝ) (b' : ℕ) (hC : G.constant ≤ C') (hC' : 0 < C')
    (hstart : G₀.commonStart ≤ G.commonStart)
    (hgood : ∀ sign j u, G.commonStart < u → (G₀.room sign j).good u ≤ (G.room sign j).good u)
    (hside : ∀ sign j u, G.commonStart < u →
      (G.room sign j).side u < (G₀.room sign j).side u + (G₀.room sign j).sideWidth u / 2)
    (hsw : ∀ sign j u, G.commonStart < u →
      2 / (C' * P.rate j u * (1 + P.referenceLog j u) ^ b') ≤ (G.room sign j).sideWidth u)
    (sign : Bool) (j : Fin m) (h : 0 < j.val) :
    (cutRoom G G₀ C' b' hC hC' hstart hgood hside hsw sign ⟨j.val - 1, by omega⟩).collar ⊆
      (cutRoom G G₀ C' b' hC hC' hstart hgood hside hsw sign j).domain := by
  intro z hz
  obtain ⟨hzD, hzC⟩ := hz
  have hu : G.commonStart < z.re := hzD.1
  have hc : |signedHeight sign z - (G.room sign ⟨j.val - 1, by omega⟩).good z.re| <
      cutCollar G G₀ sign ⟨j.val - 1, by omega⟩ z.re := hzC
  obtain ⟨hc1, hc2⟩ := abs_lt.mp hc
  have hcw : cutCollar G G₀ sign ⟨j.val - 1, by omega⟩ z.re ≤
      (G.room sign ⟨j.val - 1, by omega⟩).collarWidth z.re := min_le_left _ _
  have hdG := cut_domain_le_G G G₀ C' b' hC hC' hstart hgood hside hsw sign
    ⟨j.val - 1, by omega⟩ hzD
  have hcolG : z ∈ (G.room sign ⟨j.val - 1, by omega⟩).collar :=
    ⟨hdG, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  have hdomG := G.entering_overlap sign j h hcolG
  have hL : cutLower G G₀ sign j z.re = (G.room sign ⟨j.val - 1, by omega⟩).good z.re -
      cutCollar G G₀ sign ⟨j.val - 1, by omega⟩ z.re :=
    cut_entering G G₀ hstart sign j h hu
  have hsP := room_start G sign ⟨j.val - 1, by omega⟩ hu
  have hsJ := room_start G sign j hu
  have hsJ₀ := room_start G₀ sign j (lt_of_le_of_lt hstart hu)
  have hordp := (G.room sign ⟨j.val - 1, by omega⟩).ordered z.re hsP
  have hordj := (G.room sign j).ordered z.re hsJ
  have hswp := (G.room sign ⟨j.val - 1, by omega⟩).side_positive z.re hsP
  have hswj := (G.room sign j).side_positive z.re hsJ
  have hcwj := (G.room sign j).collar_positive z.re hsJ
  have hcp := contours_pred G sign j h hu
  have hH1 : signedHeight sign z < (G.room sign j).side z.re := by
    linarith [hordp.2.1, hordj.2.1]
  have hH2 : signedHeight sign z < (G₀.room sign j).side z.re +
      (G₀.room sign j).sideWidth z.re := by
    linarith [hside sign j z.re hu, (G₀.room sign j).side_positive z.re hsJ₀]
  have hU0 := (G₀.room sign j).ordered z.re hsJ₀
  refine ⟨hu, ?_, ?_⟩
  · show cutLower G G₀ sign j z.re < signedHeight sign z
    rw [hL]
    linarith [hc1]
  · show signedHeight sign z < cutUpper G G₀ C' b' sign j z.re
    unfold cutUpper
    exact lt_min (lt_min hdomG.2.2 (by linarith [hU0.2.2])) (by
      linarith [cutCap_pos P C' hC' b' j z.re])

/-- The fringe of a cut room lies in the domain of the next cut room. -/
private theorem cut_fringe_overlap {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    (G G₀ : AngularGeometry P) (C' : ℝ) (b' : ℕ) (hC : G.constant ≤ C') (hC' : 0 < C')
    (hstart : G₀.commonStart ≤ G.commonStart)
    (hgood : ∀ sign j u, G.commonStart < u → (G₀.room sign j).good u ≤ (G.room sign j).good u)
    (hside : ∀ sign j u, G.commonStart < u →
      (G.room sign j).side u < (G₀.room sign j).side u + (G₀.room sign j).sideWidth u / 2)
    (hsw : ∀ sign j u, G.commonStart < u →
      2 / (C' * P.rate j u * (1 + P.referenceLog j u) ^ b') ≤ (G.room sign j).sideWidth u)
    (sign : Bool) (j : Fin m) (h : j.val + 1 < m) :
    (cutRoom G G₀ C' b' hC hC' hstart hgood hside hsw sign j).fringe ⊆
      (cutRoom G G₀ C' b' hC hC' hstart hgood hside hsw sign ⟨j.val + 1, h⟩).domain := by
  intro z hz
  obtain ⟨hzD, hlo, hhi⟩ := hz
  have hu : G.commonStart < z.re := hzD.1
  have hu₀ : G₀.commonStart < z.re := lt_of_le_of_lt hstart hu
  have hlo' : (G.room sign j).good z.re - cutCollar G G₀ sign j z.re < signedHeight sign z := hlo
  have hhi' : signedHeight sign z ≤ (G.room sign j).side z.re := hhi
  have hdomG := cut_domain_le_G G G₀ C' b' hC hC' hstart hgood hside hsw sign j hzD
  have hcwj : cutCollar G G₀ sign j z.re ≤ (G.room sign j).collarWidth z.re := min_le_left _ _
  have hfG : z ∈ (G.room sign j).fringe :=
    ⟨hdomG, by linarith [hcwj], hhi'⟩
  have hnext := G.fringe_overlap sign j h hfG
  have hL : cutLower G G₀ sign ⟨j.val + 1, h⟩ z.re =
      (G.room sign j).good z.re - cutCollar G G₀ sign j z.re :=
    cut_entering G G₀ hstart sign ⟨j.val + 1, h⟩ (Nat.succ_pos _) hu
  have hsJ := room_start G sign j hu
  have hsQ := room_start G sign ⟨j.val + 1, h⟩ hu
  have hsJ₀ := room_start G₀ sign j hu₀
  have hsQ₀ := room_start G₀ sign ⟨j.val + 1, h⟩ hu₀
  have hcont := G.contours_nested sign j h z.re hu
  have hordq := (G.room sign ⟨j.val + 1, h⟩).ordered z.re hsQ
  have hswj := (G.room sign j).side_positive z.re hsJ
  have hcont₀ := G₀.contours_nested sign j h z.re hu₀
  have hordq₀ := (G₀.room sign ⟨j.val + 1, h⟩).ordered z.re hsQ₀
  have hswj₀ := (G₀.room sign j).side_positive z.re hsJ₀
  have hswq₀ := (G₀.room sign ⟨j.val + 1, h⟩).side_positive z.re hsQ₀
  have hcq₀ := (G₀.room sign ⟨j.val + 1, h⟩).collar_positive z.re hsQ₀
  have hsd := hside sign j z.re hu
  have hH_next : signedHeight sign z < (G.room sign ⟨j.val + 1, h⟩).side z.re +
      cutCap P C' b' ⟨j.val + 1, h⟩ z.re := by
    have hcwq := (G.room sign ⟨j.val + 1, h⟩).collar_positive z.re hsQ
    have hswq := (G.room sign ⟨j.val + 1, h⟩).side_positive z.re hsQ
    linarith [cutCap_pos P C' hC' b' ⟨j.val + 1, h⟩ z.re, hordq.2.1, hcont, hswj, hhi', hcwq,
      hswq]
  have hH_U0 : signedHeight sign z < (G₀.room sign ⟨j.val + 1, h⟩).upper z.re := by
    linarith [hordq₀.2.1, hordq₀.2.2, hcont₀, hsd, hhi', hswj₀, hswq₀, hcq₀]
  refine ⟨hu, ?_, ?_⟩
  · show cutLower G G₀ sign ⟨j.val + 1, h⟩ z.re < signedHeight sign z
    rw [hL]
    exact hlo'
  · show signedHeight sign z < cutUpper G G₀ C' b' sign ⟨j.val + 1, h⟩ z.re
    unfold cutUpper
    exact lt_min (lt_min hnext.2.2 hH_U0) hH_next

/-- The side width of a cut room is at most the side width of the later geometry. -/
private theorem cut_sw_le {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    (G G₀ : AngularGeometry P) (C' : ℝ) (b' : ℕ) (hC : G.constant ≤ C') (hC' : 0 < C')
    (hstart : G₀.commonStart ≤ G.commonStart)
    (hgood : ∀ sign j u, G.commonStart < u → (G₀.room sign j).good u ≤ (G.room sign j).good u)
    (hside : ∀ sign j u, G.commonStart < u →
      (G.room sign j).side u < (G₀.room sign j).side u + (G₀.room sign j).sideWidth u / 2)
    (hsw : ∀ sign j u, G.commonStart < u →
      2 / (C' * P.rate j u * (1 + P.referenceLog j u) ^ b') ≤ (G.room sign j).sideWidth u)
    (sign : Bool) (j : Fin m) {u : ℝ} (hu : G.commonStart < u) :
    cutSideWidth G G₀ C' b' sign j u ≤ (G.room sign j).sideWidth u := by
  have h := (cut_ordered G G₀ C' b' hC hC' hstart hside hsw sign j hu).2.2
  have hcap : cutCap P C' b' j u / 2 ≤ (G.room sign j).sideWidth u := by
    rw [cutCap_eq G C' hC hC' b' sign j hu]
    have e : 4 / (C' * P.rate j u * (1 + P.referenceLog j u) ^ b') / 2 =
        2 / (C' * P.rate j u * (1 + P.referenceLog j u) ^ b') := by ring
    rw [e]
    exact hsw sign j u hu
  exact h.trans hcap

/-- The side width of a cut room is at least `1 / (C' Λ (1 + f)^b')`, from the side width of
the earlier geometry, which is at least `1 / (C₀ Λ (1 + f)^b₀)`. -/
private theorem cut_sw_ge {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    (G G₀ : AngularGeometry P) (C' : ℝ) (b' : ℕ) (hC : G.constant ≤ C') (hC' : 0 < C')
    (hC₀ : 4 * G₀.constant ≤ C') (hb₀ : G₀.bufferPower ≤ b')
    (hstart : G₀.commonStart ≤ G.commonStart)
    (hgood : ∀ sign j u, G.commonStart < u → (G₀.room sign j).good u ≤ (G.room sign j).good u)
    (hside : ∀ sign j u, G.commonStart < u →
      (G.room sign j).side u < (G₀.room sign j).side u + (G₀.room sign j).sideWidth u / 2)
    (hsw : ∀ sign j u, G.commonStart < u →
      2 / (C' * P.rate j u * (1 + P.referenceLog j u) ^ b') ≤ (G.room sign j).sideWidth u)
    (sign : Bool) (j : Fin m) {u : ℝ} (hu : G.commonStart < u) :
    1 / (C' * P.rate j u * (1 + P.referenceLog j u) ^ b') ≤
      cutSideWidth G G₀ C' b' sign j u := by
  have hs := room_start G sign j hu
  have hs₀ := room_start G₀ sign j (lt_of_le_of_lt hstart hu)
  have hΛ : 0 < P.rate j u := G.rates_positive sign j u hs
  have hf : 1 < P.referenceLog j u := G.reference_positive sign j j u hs
  have hX : 0 < C' * P.rate j u * (1 + P.referenceLog j u) ^ b' :=
    mul_pos (mul_pos hC' hΛ) (pow_pos (by linarith) _)
  have hordG₀ := (G₀.room sign j).ordered u hs₀
  have hb := cut_side_bound (P.rate j u) (1 + P.referenceLog j u) G₀.constant C'
    ((G₀.room sign j).sideWidth u) G₀.bufferPower b' hΛ (by linarith)
    (G₀.constant_positive) hC₀ hb₀ (G₀.side_width_lower sign j u hs₀)
  have hswG := hsw sign j u hu
  have hordG := (G.room sign j).ordered u hs
  have h4 : 2 / (C' * P.rate j u * (1 + P.referenceLog j u) ^ b') ≤
      4 / (C' * P.rate j u * (1 + P.referenceLog j u) ^ b') :=
    div_le_div_of_nonneg_right (by norm_num) hX.le
  have hcap := cutCap_eq G C' hC hC' b' sign j hu
  have hU : 2 / (C' * P.rate j u * (1 + P.referenceLog j u) ^ b') +
      (G.room sign j).side u ≤
      min (min ((G.room sign j).upper u) ((G₀.room sign j).upper u))
        ((G.room sign j).side u + cutCap P C' b' j u) := by
    rw [hcap]
    refine le_min (le_min ?_ ?_) (by linarith)
    · linarith [hordG.2.2, hswG]
    · linarith [hside sign j u hu, hordG₀.2.2, hb]
  have e : 1 / (C' * P.rate j u * (1 + P.referenceLog j u) ^ b') =
      2 / (C' * P.rate j u * (1 + P.referenceLog j u) ^ b') / 2 := by ring
  unfold cutSideWidth cutUpper
  linarith [hU, e]

/-- The collar lower bound of a cut room, from the collar lower bounds of both geometries. -/
private theorem cut_cw_lower {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    (G G₀ : AngularGeometry P) (C' : ℝ) (hC : G.constant ≤ C') (hC' : 0 < C')
    (hC₀ : 4 * G₀.constant ≤ C') (hε : ∀ j, G.epsilon j ≤ G₀.epsilon j)
    (hstart : G₀.commonStart ≤ G.commonStart)
    (hgood : ∀ sign j u, G.commonStart < u → (G₀.room sign j).good u ≤ (G.room sign j).good u)
    (sign : Bool) (j : Fin m) {u : ℝ} (hu : G.commonStart < u) :
    G.epsilon j / (C' * (P.rate j u) ^ 2) ≤ cutCollar G G₀ sign j u := by
  have hs := room_start G sign j hu
  have hs₀ := room_start G₀ sign j (lt_of_le_of_lt hstart hu)
  have hΛ : 0 < P.rate j u := G.rates_positive sign j u hs
  have hΛ2 : 0 < (P.rate j u) ^ 2 := pow_pos hΛ 2
  have hεpos := G.epsilon_positive j
  have hε₀ := G₀.epsilon_positive j
  have hC₀pos := G₀.constant_positive
  have hGpos := G.constant_positive
  have hCΛ : G.constant * (P.rate j u) ^ 2 ≤ C' * (P.rate j u) ^ 2 :=
    mul_le_mul_of_nonneg_right hC hΛ2.le
  have hC₀Λ : G₀.constant * (P.rate j u) ^ 2 ≤ C' * (P.rate j u) ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) hΛ2.le
  have ha : G.epsilon j / (C' * (P.rate j u) ^ 2) ≤ (G.room sign j).collarWidth u :=
    (div_le_div_of_nonneg_left hεpos.le (mul_pos hGpos hΛ2) hCΛ).trans
      (G.collar_width_lower sign j u hs)
  have hb : G.epsilon j / (C' * (P.rate j u) ^ 2) ≤
      (G₀.room sign j).collarWidth u + ((G.room sign j).good u - (G₀.room sign j).good u) := by
    have h3 : G.epsilon j / (C' * (P.rate j u) ^ 2) ≤
        G₀.epsilon j / (C' * (P.rate j u) ^ 2) :=
      div_le_div_of_nonneg_right (hε j) (mul_nonneg (by linarith) hΛ2.le)
    have h4 : G₀.epsilon j / (C' * (P.rate j u) ^ 2) ≤
        G₀.epsilon j / (G₀.constant * (P.rate j u) ^ 2) :=
      div_le_div_of_nonneg_left hε₀.le (mul_pos hC₀pos hΛ2) hC₀Λ
    have h5 := G₀.collar_width_lower sign j u hs₀
    have h6 := hgood sign j u hu
    linarith
  unfold cutCollar
  exact le_min ha hb

/-- The collar upper bound of a cut room, from the collar upper bound of the later geometry. -/
private theorem cut_cw_upper {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    (G G₀ : AngularGeometry P) (C' : ℝ) (hC : G.constant ≤ C') (hC' : 0 < C')
    (hC₀ : 4 * G₀.constant ≤ C') (hε : ∀ j, G.epsilon j ≤ G₀.epsilon j)
    (hstart : G₀.commonStart ≤ G.commonStart)
    (hgood : ∀ sign j u, G.commonStart < u → (G₀.room sign j).good u ≤ (G.room sign j).good u)
    (sign : Bool) (j : Fin m) {u : ℝ} (hu : G.commonStart < u) :
    cutCollar G G₀ sign j u ≤ C' * G.epsilon j / (P.rate j u) ^ 2 := by
  have hs := room_start G sign j hu
  have hle : G.constant * G.epsilon j ≤ C' * G.epsilon j :=
    mul_le_mul_of_nonneg_right hC (G.epsilon_positive j).le
  exact (min_le_left _ _).trans ((G.collar_width_upper sign j u hs).trans
    (div_le_div_of_nonneg_right hle (sq_nonneg _)))

/-- The collar quarter bound of a cut room, from the quarter bound of the later geometry. -/
private theorem cut_cw_quarter {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    (G G₀ : AngularGeometry P) (C' : ℝ) (hC' : 0 < C') (hstart : G₀.commonStart ≤ G.commonStart)
    (hgood : ∀ sign j u, G.commonStart < u → (G₀.room sign j).good u ≤ (G.room sign j).good u)
    (sign : Bool) (j : Fin m) {u : ℝ} (hu : G.commonStart < u) :
    cutCollar G G₀ sign j u ≤ G.epsilon j / (4 * (P.rate j u) ^ 2) := by
  have hs := room_start G sign j hu
  exact (min_le_left _ _).trans (G.collar_width_quarter sign j u hs)

/-- A later angular geometry `G` on a path, whose good contours lie above those of an earlier
geometry `G₀` and whose sides lie less than half an old side width above the old sides, is cut
inside `G₀`: lower boundaries are the maxima of the two, collar widths shrink so that the entering
boundaries stay `good − collar`, upper boundaries are cut by the old ones and by twice the minimal
side width, and side widths are half the remaining room above the side. The constant becomes `C'`
and the buffer power `b'`. Every room of the cut lies in the rooms of both geometries.

Proof sketch. Write `Λ = P.rate j`, `f = P.referenceLog j`, `lam j u := max (Λ u) (1 / C')`,
`base j u := max (1 + f u) 1`, `cap j u := 4 / (C' * lam j u * base j u ^ b')` (continuous; equal to
`4 / (C' Λ (1 + f)^b')` for `u > G.commonStart`, since there `Λ > 1/C'` by `real_rate_bounds` and
`reference_positive`, and `1 + f > 1`). New rooms (start `G.commonStart`, same `good`, `side`):
`lower := max (G.room).lower (G₀.room).lower`,
`collarWidth := min (G.room).collarWidth ((G₀.room).collarWidth + ((G.room).good − (G₀.room).good))`,
`upper := min (min (G.room).upper (G₀.room).upper) ((G.room).side + cap)`,
`sideWidth := (upper − side) / 2`. First enlarge the constant of `G` to `C'` (as in `AngularGeometry.enlargeConstant`, PathSupply/Pending/SuppliedStateContinueRetained.lean:169–394,
which needs only `G.constant ≤ C'`), then replace the rooms as in `AngularGeometry.exists_withRooms`
(GeometryWithRooms.lean:24), adapted to the smaller collar widths (collar and fringe of the new
rooms lie in those of `G`, since the collar width is smaller and the good contour is the same).
Facts for `u > G.commonStart` (then also `u > G₀.commonStart` by `hstart`):
`entering_boundary`: `max (good' − cw') (good₀ − cw₀) = good' − min cw' (cw₀ + good' − good₀)`,
using `G.entering_boundary` and `G₀.entering_boundary`.
`ordered`: `lower < good − cw_new` from `G.ordered` (`cw_new ≤ cw'`) and `G₀.ordered`
(`good − cw_new ≥ good₀ − cw₀`); `good + cw_new < side − sw_new` from `G.ordered` and
`sw_new ≤ cap / 2 ≤ 2/(C' Λ (1+f)^b') ≤ sw'` (`hsw`); `side + sw_new < upper` since `upper > side`:
`G.ordered`, `hside` with `G₀.ordered` (`side₀ + sw₀ < upper₀`), `cap > 0`.
`side_width_lower` (constant `C'`, power `b'`): each of `upper' − side > sw' ≥ 2/(C'Λ(1+f)^b')`,
`upper₀ − side > sw₀/2 ≥ 1/(2 G₀.constant Λ (1+f)^G₀.bufferPower) ≥ 2/(C'Λ(1+f)^b')` (`hC₀`, `hb₀`,
`G₀.side_width_lower`) and `cap` is at least `2/(C'Λ(1+f)^b')`.
`collar_width_lower`: `ε/(C'Λ²) ≤ cw'` (`hC`) and `ε/(C'Λ²) ≤ ε₀/(G₀.constant Λ²) ≤ cw₀` (`hε`, `hC₀`),
plus `good' − good₀ ≥ 0` (`hgood`). `collar_width_upper/quarter`, `collar_small`: `cw_new ≤ cw'`.
`contours_nested`: `sw_new ≤ sw'`, `cw_new ≤ cw'`. `entering_overlap`: a point of the new collar of
band `j−1` has height `> good − cw_new = lower_j`, `< upper'_j` (`G.entering_overlap`), `< side'_j`
(`G.ordered`, `G.contours_nested`) `< upper₀_j` (`hside`, `G₀.ordered`). `fringe_overlap`: height
`≤ side'_j < upper'_{j+1}` (`G.fringe_overlap` at the point at height `side'_j`, or directly), `< side'_{j+1}`,
and `< upper₀_{j+1}` (if `≤ side₀_j` by `G₀.fringe_overlap`; else by `hside` and
`G₀.contours_nested`, `G₀.ordered`). `root_ray`: `G.root_ray`, `G₀.root_ray`, `side'_0 > 0`.
`first_lower`: `−max a b ≤ −a ≤ good'(!sign)` (`G.first_lower`). The last conclusion block is
immediate from the definitions. -/
theorem AngularGeometry.exists_cutInside {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    (G G₀ : AngularGeometry P) (C' : ℝ) (b' : ℕ)
    (hstart : G₀.commonStart ≤ G.commonStart)
    (hε : ∀ j, G.epsilon j ≤ G₀.epsilon j)
    (hC : G.constant ≤ C') (hC₀ : 4 * G₀.constant ≤ C')
    (hb : G.bufferPower ≤ b') (hb₀ : G₀.bufferPower ≤ b')
    (hgood : ∀ sign j u, G.commonStart < u →
      (G₀.room sign j).good u ≤ (G.room sign j).good u)
    (hside : ∀ sign j u, G.commonStart < u →
      (G.room sign j).side u < (G₀.room sign j).side u + (G₀.room sign j).sideWidth u / 2)
    (hsw : ∀ sign j u, G.commonStart < u →
      2 / (C' * P.rate j u * (1 + P.referenceLog j u) ^ b') ≤ (G.room sign j).sideWidth u) :
    ∃ G' : AngularGeometry P,
      G'.commonStart = G.commonStart ∧ G'.determination = G.determination ∧
      G'.sideWeight = G.sideWeight ∧ G'.sidePower = G.sidePower ∧ G'.epsilon = G.epsilon ∧
      G'.constant = C' ∧ G'.error = G.error ∧ G'.jetOrder = G.jetOrder ∧
      G'.polylogPower = G.polylogPower ∧ G'.bufferPower = b' ∧
      (∀ sign j, (G'.room sign j).good = (G.room sign j).good ∧
        (G'.room sign j).domain ⊆ (G.room sign j).domain ∧
        (G'.room sign j).domain ⊆ (G₀.room sign j).domain) ∧
      ∀ sign j u, G'.commonStart < u →
        (G'.room sign j).collarWidth u ≤
          (G₀.room sign j).collarWidth u + ((G.room sign j).good u - (G₀.room sign j).good u) ∧
        (G₀.room sign j).lower u ≤ (G'.room sign j).lower u ∧
        (G'.room sign j).upper u ≤ (G'.room sign j).side u + 2 * (G'.room sign j).sideWidth u ∧
        (G'.room sign j).sideWidth u ≤ 2 / (C' * P.rate j u * (1 + P.referenceLog j u) ^ b') := by
  have hCpos : 0 < C' := lt_of_lt_of_le G.constant_positive hC
  set G1 := cutEnlargeConstant G C' hC with hG1
  set R : (sign : Bool) → Fin m → BandRoom sign :=
    fun sign j => cutRoom G G₀ C' b' hC hCpos hstart hgood hside hsw sign j with hR
  have hstart' : ∀ sign j, (R sign j).start = G1.commonStart := fun _ _ => rfl
  have hgood' : ∀ sign j, (R sign j).good = (G1.room sign j).good := fun _ _ => rfl
  have hside' : ∀ sign j, (R sign j).side = (G1.room sign j).side := fun _ _ => rfl
  have hcollar' : ∀ sign j u, G1.commonStart < u →
      (R sign j).collarWidth u ≤ (G1.room sign j).collarWidth u :=
    fun sign j u _ => min_le_left _ _
  have hcollarLower' : ∀ sign j u, G1.commonStart < u →
      G1.epsilon j / (G1.constant * (P.rate j u) ^ 2) ≤ (R sign j).collarWidth u :=
    fun sign j u hu => cut_cw_lower G G₀ C' hC hCpos hC₀ hε hstart hgood sign j hu
  have hcollarUpper' : ∀ sign j u, G1.commonStart < u →
      (R sign j).collarWidth u ≤ G1.constant * G1.epsilon j / (P.rate j u) ^ 2 :=
    fun sign j u hu => cut_cw_upper G G₀ C' hC hCpos hC₀ hε hstart hgood sign j hu
  have hcollarQuarter' : ∀ sign j u, G1.commonStart < u →
      (R sign j).collarWidth u ≤ G1.epsilon j / (4 * (P.rate j u) ^ 2) :=
    fun sign j u hu => cut_cw_quarter G G₀ C' hCpos hstart hgood sign j hu
  have hdom' : ∀ sign j, (R sign j).domain ⊆ (G1.room sign j).domain :=
    fun sign j => cut_domain_le_G G G₀ C' b' hC hCpos hstart hgood hside hsw sign j
  have hsw' : ∀ sign j u, G1.commonStart < u →
      (R sign j).sideWidth u ≤ (G1.room sign j).sideWidth u :=
    fun sign j u hu => cut_sw_le G G₀ C' b' hC hCpos hstart hgood hside hsw sign j hu
  have hswl' : ∀ sign j u, G1.commonStart < u →
      1 / (G1.constant * P.rate j u * (1 + P.referenceLog j u) ^ b') ≤
        (R sign j).sideWidth u :=
    fun sign j u hu => cut_sw_ge G G₀ C' b' hC hCpos hC₀ hb₀ hstart hgood hside hsw sign j hu
  have hentering' : ∀ sign (j : Fin m) (h : 0 < j.val) u, G1.commonStart < u →
      (R sign j).lower u =
        (R sign ⟨j.val - 1, by omega⟩).good u - (R sign ⟨j.val - 1, by omega⟩).collarWidth u :=
    fun sign j h u hu => cut_entering G G₀ hstart sign j h hu
  have hentering_overlap' : ∀ (sign : Bool) (j : Fin m) (h : 0 < j.val),
      (R sign ⟨j.val - 1, by omega⟩).collar ⊆ (R sign j).domain :=
    fun sign j h => cut_entering_overlap G G₀ C' b' hC hCpos hstart hgood hside hsw sign j h
  have hfringe_overlap' : ∀ (sign : Bool) (j : Fin m) (h : j.val + 1 < m),
      (R sign j).fringe ⊆ (R sign ⟨j.val + 1, h⟩).domain :=
    fun sign j h => cut_fringe_overlap G G₀ C' b' hC hCpos hstart hgood hside hsw sign j h
  have hroot' : ∀ j : Fin m, j.val = 0 → ∀ (sign : Bool) (u : ℝ), G1.commonStart < u →
      (u : ℂ) ∈ (R sign j).domain :=
    fun j hj sign u hu => cut_root G G₀ C' b' hC hCpos hstart hgood hside hsw j hj sign hu
  have hfirst' : ∀ j : Fin m, j.val = 0 → ∀ (sign : Bool) (u : ℝ), G1.commonStart < u →
      -(R sign j).lower u ≤ (R (!sign) j).good u :=
    fun j hj sign u hu => cut_first G G₀ j hj sign hu
  obtain ⟨G', hG'room, hG'cs, hG'det, hG'sw, hG'sp, hG'eps, hG'const, hG'err, hG'jet,
      hG'poly, hG'bp⟩ :=
    cutReplaceRooms G1 R b' hb hstart' hgood' hside' hcollar' hcollarLower' hcollarUpper'
      hcollarQuarter' hdom' hsw' hswl' hentering' hentering_overlap' hfringe_overlap' hroot'
      hfirst'
  have hG'cs' : G'.commonStart = G.commonStart := hG'cs
  have hG'const' : G'.constant = C' := hG'const
  refine ⟨G', hG'cs', hG'det, hG'sw, hG'sp, hG'eps, hG'const', hG'err, hG'jet, hG'poly, hG'bp,
    ?_, ?_⟩
  · intro sign j
    rw [hG'room]
    exact ⟨rfl, cut_domain_le_G G G₀ C' b' hC hCpos hstart hgood hside hsw sign j,
      cut_domain_le_G₀ G G₀ C' b' hC hCpos hstart hgood hside hsw sign j⟩
  · intro sign j u hu0
    have hu : G.commonStart < u := by
      rw [hG'cs'] at hu0
      exact hu0
    rw [hG'room]
    have hcut := cut_ordered G G₀ C' b' hC hCpos hstart hside hsw sign j hu
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact min_le_right _ _
    · exact le_max_right _ _
    · show cutUpper G G₀ C' b' sign j u ≤
        (G.room sign j).side u + 2 * cutSideWidth G G₀ C' b' sign j u
      unfold cutSideWidth
      apply le_of_eq
      ring
    · show cutSideWidth G G₀ C' b' sign j u ≤
        2 / (C' * P.rate j u * (1 + P.referenceLog j u) ^ b')
      have h := hcut.2.2
      rw [cutCap_eq G C' hC hCpos b' sign j hu] at h
      have e : 4 / (C' * P.rate j u * (1 + P.referenceLog j u) ^ b') / 2 =
          2 / (C' * P.rate j u * (1 + P.referenceLog j u) ^ b') := by ring
      linarith [h, e]

end Hilbert16.OneRateLayers.PathSupply
