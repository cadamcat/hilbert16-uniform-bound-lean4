import Hilbert16.Blueprint.FlagGeometry
noncomputable section

namespace Hilbert16.OneRateLayers.PathSupply

open Set Filter Hilbert16.Blueprint

/- Proof sketch. `G' := { G with room := R, bufferPower := bp, … }`. `common_start := hstart`.
Every field quantified over points of a room follows from `hdom` (domain), or from `hdom` together with
`hgood`/`hcollar` (collar: same good and collar width, `R.collar ⊆ G.collar`) and `hside` (fringe,
`signedHeight ≤ side`): `domain_inside`, `path_domain`, `angular_*`, `vertical_real_speed`,
`free_path_jets`, `side_approximation`, `good_cost`, `side_buffer`, `later_ratio`, `later_join_cost`,
`exceptional_speed_bound`, `inward_positive`, `inward_buffer`. Fields quantified over `u > start`
transfer by `hstart` and `G.common_start` (`reference_positive`, `real_rate_*`, `relative_gap_speed`, jets,
`second_rate_small`, collar widths by `hcollar`, `good_equation`/`good_phase` by `hgood`,
`exceptional_large_speed`, `side_equation` by `hside`). `side_width_lower := hswl`; `retained_buffer`
with power `bp`: `1 < L` (`reference_positive`, `z.re > start` from the domain) so
`(1+L)^bufferPower ≤ (1+L)^bp` (`pow_le_pow_right₀`) and `div_le_div_of_nonneg_left` then the old bound.
`entering_boundary := hentering`; `contours_nested`: `side + R.sideWidth ≤ side + G.sideWidth <` old
good − collar (`hsw`, `hside`, `hgood`, `hcollar`); overlaps and `root_ray` are hypotheses. -/
/-- An angular geometry with its rooms replaced by smaller rooms with the same
good contours, sides and collars, and a larger buffer power. -/
theorem AngularGeometry.exists_withRooms_retainingSide {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    (G : AngularGeometry P) (R : (sign : Bool) → Fin m → BandRoom sign) (bp : ℕ)
    (hbp : G.bufferPower ≤ bp)
    (hstart : ∀ sign j, (R sign j).start = G.commonStart)
    (hgood : ∀ sign j, (R sign j).good = (G.room sign j).good)
    (hside : ∀ sign j, (R sign j).side = (G.room sign j).side)
    (hcollar : ∀ sign j, (R sign j).collarWidth = (G.room sign j).collarWidth)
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
    ∃ G' : AngularGeometry P, G'.sideDefining = G.sideDefining ∧ G'.room = R ∧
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
    simpa only [hgood sign j, hcollar sign j] using hzCollar
  have hfringeSub : ∀ sign j, (R sign j).fringe ⊆ (G.room sign j).fringe := by
    intro sign j z hz
    change z ∈ (R sign j).domain ∧
      (R sign j).good z.re - (R sign j).collarWidth z.re < signedHeight sign z ∧
      signedHeight sign z ≤ (R sign j).side z.re at hz
    refine ⟨(hdom sign j) hz.1, ?_, ?_⟩
    · simpa only [hgood sign j, hcollar sign j] using hz.2.1
    · simpa only [hside sign j] using hz.2.2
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
      simpa only [hcollar sign j] using G.collar_width_lower sign j u (hstartG sign j u hu)
    collar_width_upper := fun sign j u hu => by
      simpa only [hcollar sign j] using G.collar_width_upper sign j u (hstartG sign j u hu)
    collar_width_quarter := fun sign j u hu => by
      simpa only [hcollar sign j] using G.collar_width_quarter sign j u (hstartG sign j u hu)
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
      calc
        (R sign j).side u + (R sign j).sideWidth u ≤
            (G.room sign j).side u + (G.room sign j).sideWidth u := by
          rw [hside sign j]
          exact add_le_add_right hwidth _
        _ < (G.room sign ⟨j.val + 1, h⟩).good u -
            (G.room sign ⟨j.val + 1, h⟩).collarWidth u :=
          G.contours_nested sign j h u huC
        _ = (R sign ⟨j.val + 1, h⟩).good u -
            (R sign ⟨j.val + 1, h⟩).collarWidth u := by
          rw [← hgood sign ⟨j.val + 1, h⟩, ← hcollar sign ⟨j.val + 1, h⟩]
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

/-- Restrict the angular rooms while keeping their good contours, sides and collars. -/
theorem AngularGeometry.exists_withRooms {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    (G : AngularGeometry P) (R : (sign : Bool) → Fin m → BandRoom sign) (bp : ℕ)
    (hbp : G.bufferPower ≤ bp)
    (hstart : ∀ sign j, (R sign j).start = G.commonStart)
    (hgood : ∀ sign j, (R sign j).good = (G.room sign j).good)
    (hside : ∀ sign j, (R sign j).side = (G.room sign j).side)
    (hcollar : ∀ sign j, (R sign j).collarWidth = (G.room sign j).collarWidth)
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
  obtain ⟨G', _, kept⟩ := AngularGeometry.exists_withRooms_retainingSide G R bp hbp hstart hgood hside hcollar
    hdom hsw hswl hentering hentering_overlap hfringe_overlap hroot hfirst
  exact ⟨G', kept⟩

end Hilbert16.OneRateLayers.PathSupply
