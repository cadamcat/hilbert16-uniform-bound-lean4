import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.Systems
import Hilbert16.PowerAnnuli.PowerLayout
/-!
# The admitted-box domain for additive certificates

An `AdditiveBCertificate` demands `admitted`: the kernel domain is exactly
the box bounds in layout components (threshold, `4q < Q`, amplitude,
input-radius and parameter-slack bounds). A cube domain cannot match the
relational bound `4q < Q`, so the certificate kernel takes this exact box
set as its domain, with analytic slack margins to follow. Openness is a
finite intersection of strict inequalities of continuous projections.
-/

noncomputable section

namespace Hilbert16.PowerAnnuli

open Hilbert16.Blueprint
open Set
open Filter
open scoped Topology

variable (s e h p : ℕ)

/-- The admitted box set in layout components. -/
def admitBox (threshold amplitude inputRadius parameterSlack : ℝ)
    (stateCenter : ℝ) (parameterCenter : Space p) :
    Set (Space (1 + (1 + (1 + (s + (e + (h + (1 + p)))))))) :=
  {x | threshold < layClock s e h p x} ∩
  ({x | 4 * layClock s e h p x < layOuter s e h p x} ∩
  ({x | |layAction s e h p x| < amplitude} ∩
  ({x | ‖laySlow s e h p x‖ < amplitude} ∩
  ({x | ‖layLeft s e h p x‖ < amplitude} ∩
  ({x | ‖layRight s e h p x‖ < amplitude} ∩
  ({x | |layState s e h p x - stateCenter| < inputRadius} ∩
  {x | ‖layParam s e h p x - parameterCenter‖ < parameterSlack}))))))

/-- The admitted box set is open. -/
theorem isOpen_admitBox (threshold amplitude inputRadius parameterSlack : ℝ)
    (stateCenter : ℝ) (parameterCenter : Space p) :
    IsOpen (admitBox s e h p threshold amplitude inputRadius parameterSlack
      stateCenter parameterCenter) := by
  unfold admitBox
  refine IsOpen.inter ?_ ?_
  · exact isOpen_lt continuous_const (layClock_cont s e h p)
  refine IsOpen.inter ?_ ?_
  · exact isOpen_lt (continuous_const.mul (layClock_cont s e h p))
      (layOuter_cont s e h p)
  refine IsOpen.inter ?_ ?_
  · exact isOpen_lt (layAction_cont s e h p).abs continuous_const
  refine IsOpen.inter ?_ ?_
  · exact isOpen_lt (laySlow_cont s e h p).norm continuous_const
  refine IsOpen.inter ?_ ?_
  · exact isOpen_lt (layLeft_cont s e h p).norm continuous_const
  refine IsOpen.inter ?_ ?_
  · exact isOpen_lt (layRight_cont s e h p).norm continuous_const
  refine IsOpen.inter ?_ ?_
  · exact isOpen_lt
        (((layState_cont s e h p).sub continuous_const).abs) continuous_const
  · exact isOpen_lt
        ((((layParam_cont s e h p).sub continuous_const).norm)) continuous_const

/-- Slack margins over the box, one per layout coordinate: linear slacks
for the clock bounds, quadratic slacks for amplitude bounds. -/
def admitMargin (threshold amplitude inputRadius parameterSlack : ℝ)
    (stateCenter : ℝ) (parameterCenter : Space p) :
    Fin (1 + (1 + (1 + (s + (e + (h + (1 + p))))))) →
      Space (1 + (1 + (1 + (s + (e + (h + (1 + p))))))) → ℝ :=
  Fin.append (fun _ : Fin 1 => fun x => layClock s e h p x - threshold)
  (Fin.append (fun _ : Fin 1 => fun x => layOuter s e h p x - 4 * layClock s e h p x)
  (Fin.append (fun _ : Fin 1 => fun x => amplitude ^ 2 - (layAction s e h p x) ^ 2)
  (Fin.append (fun i : Fin s => fun x => amplitude ^ 2 - (laySlow s e h p x i) ^ 2)
  (Fin.append (fun i : Fin e => fun x => amplitude ^ 2 - (layLeft s e h p x i) ^ 2)
  (Fin.append (fun i : Fin h => fun x => amplitude ^ 2 - (layRight s e h p x i) ^ 2)
  (Fin.append (fun _ : Fin 1 => fun x => inputRadius ^ 2 - (layState s e h p x - stateCenter) ^ 2)
    (fun i : Fin p => fun x => parameterSlack ^ 2 - ((layParam s e h p x i) - parameterCenter i) ^ 2)))))))

private theorem analyticAt_coord_slow (x : Space (1 + (1 + (1 + (s + (e + (h + (1 + p))))))))
    (t : Set _) (hx : x ∈ t) (i : Fin s) :
    AnalyticAt ℝ (fun x => laySlow s e h p x i) x :=
  analyticAt_pi_iff.mp (laySlow_analytic s e h p t x hx) i

private theorem analyticAt_coord_left (x : Space (1 + (1 + (1 + (s + (e + (h + (1 + p))))))))
    (t : Set _) (hx : x ∈ t) (i : Fin e) :
    AnalyticAt ℝ (fun x => layLeft s e h p x i) x :=
  analyticAt_pi_iff.mp (layLeft_analytic s e h p t x hx) i

private theorem analyticAt_coord_right (x : Space (1 + (1 + (1 + (s + (e + (h + (1 + p))))))))
    (t : Set _) (hx : x ∈ t) (i : Fin h) :
    AnalyticAt ℝ (fun x => layRight s e h p x i) x :=
  analyticAt_pi_iff.mp (layRight_analytic s e h p t x hx) i

private theorem analyticAt_coord_param (x : Space (1 + (1 + (1 + (s + (e + (h + (1 + p))))))))
    (t : Set _) (hx : x ∈ t) (i : Fin p) :
    AnalyticAt ℝ (fun x => layParam s e h p x i) x :=
  analyticAt_pi_iff.mp (layParam_analytic s e h p t x hx) i

/-- Every slack margin is analytic on the box: clock pieces. -/
theorem analyticOnNhd_admitMarginQ (threshold amplitude inputRadius parameterSlack : ℝ)
    (stateCenter : ℝ) (parameterCenter : Space p) :
    AnalyticOnNhd ℝ (fun x : Space (1 + (1 + (1 + (s + (e + (h + (1 + p))))))) =>
      layClock s e h p x - threshold)
      (admitBox s e h p threshold amplitude inputRadius parameterSlack
        stateCenter parameterCenter) := by
  intro x hx
  exact ((layClock_analytic s e h p _ x hx).sub analyticAt_const)

theorem analyticOnNhd_admitMarginQQ (threshold amplitude inputRadius parameterSlack : ℝ)
    (stateCenter : ℝ) (parameterCenter : Space p) :
    AnalyticOnNhd ℝ (fun x : Space (1 + (1 + (1 + (s + (e + (h + (1 + p))))))) =>
      layOuter s e h p x - 4 * layClock s e h p x)
      (admitBox s e h p threshold amplitude inputRadius parameterSlack
        stateCenter parameterCenter) := by
  intro x hx
  exact ((layOuter_analytic s e h p _ x hx).sub
    (analyticAt_const.mul (layClock_analytic s e h p _ x hx)))

theorem analyticOnNhd_admitMarginD (threshold amplitude inputRadius parameterSlack : ℝ)
    (stateCenter : ℝ) (parameterCenter : Space p) :
    AnalyticOnNhd ℝ (fun x : Space (1 + (1 + (1 + (s + (e + (h + (1 + p))))))) =>
      amplitude ^ 2 - (layAction s e h p x) ^ 2)
      (admitBox s e h p threshold amplitude inputRadius parameterSlack
        stateCenter parameterCenter) := by
  intro x hx
  exact (analyticAt_const.sub ((layAction_analytic s e h p _ x hx).pow 2))

/-- Every slack margin is analytic on the box: profile pieces. -/
theorem analyticOnNhd_admitMarginChi (threshold amplitude inputRadius parameterSlack : ℝ)
    (stateCenter : ℝ) (parameterCenter : Space p) (i : Fin s) :
    AnalyticOnNhd ℝ (fun x : Space (1 + (1 + (1 + (s + (e + (h + (1 + p))))))) =>
      amplitude ^ 2 - (laySlow s e h p x i) ^ 2)
      (admitBox s e h p threshold amplitude inputRadius parameterSlack
        stateCenter parameterCenter) := by
  intro x hx
  exact (analyticAt_const.sub ((analyticAt_coord_slow s e h p x _ hx i).pow 2))

theorem analyticOnNhd_admitMarginE (threshold amplitude inputRadius parameterSlack : ℝ)
    (stateCenter : ℝ) (parameterCenter : Space p) (i : Fin e) :
    AnalyticOnNhd ℝ (fun x : Space (1 + (1 + (1 + (s + (e + (h + (1 + p))))))) =>
      amplitude ^ 2 - (layLeft s e h p x i) ^ 2)
      (admitBox s e h p threshold amplitude inputRadius parameterSlack
        stateCenter parameterCenter) := by
  intro x hx
  exact (analyticAt_const.sub ((analyticAt_coord_left s e h p x _ hx i).pow 2))

theorem analyticOnNhd_admitMarginH (threshold amplitude inputRadius parameterSlack : ℝ)
    (stateCenter : ℝ) (parameterCenter : Space p) (i : Fin h) :
    AnalyticOnNhd ℝ (fun x : Space (1 + (1 + (1 + (s + (e + (h + (1 + p))))))) =>
      amplitude ^ 2 - (layRight s e h p x i) ^ 2)
      (admitBox s e h p threshold amplitude inputRadius parameterSlack
        stateCenter parameterCenter) := by
  intro x hx
  exact (analyticAt_const.sub ((analyticAt_coord_right s e h p x _ hx i).pow 2))

/-- Every slack margin is analytic on the box: state and parameter pieces. -/
theorem analyticOnNhd_admitMarginZ (threshold amplitude inputRadius parameterSlack : ℝ)
    (stateCenter : ℝ) (parameterCenter : Space p) :
    AnalyticOnNhd ℝ (fun x : Space (1 + (1 + (1 + (s + (e + (h + (1 + p))))))) =>
      inputRadius ^ 2 - (layState s e h p x - stateCenter) ^ 2)
      (admitBox s e h p threshold amplitude inputRadius parameterSlack
        stateCenter parameterCenter) := by
  intro x hx
  exact (analyticAt_const.sub
    (((layState_analytic s e h p _ x hx).sub analyticAt_const).pow 2))

theorem analyticOnNhd_admitMarginEta (threshold amplitude inputRadius parameterSlack : ℝ)
    (stateCenter : ℝ) (parameterCenter : Space p) (i : Fin p) :
    AnalyticOnNhd ℝ (fun x : Space (1 + (1 + (1 + (s + (e + (h + (1 + p))))))) =>
      parameterSlack ^ 2 - ((layParam s e h p x i) - parameterCenter i) ^ 2)
      (admitBox s e h p threshold amplitude inputRadius parameterSlack
        stateCenter parameterCenter) := by
  intro x hx
  exact (analyticAt_const.sub
    (((analyticAt_coord_param s e h p x _ hx i).sub analyticAt_const).pow 2))

/-- Every slack margin is analytic on the box. -/
theorem analyticOnNhd_admitMargin (threshold amplitude inputRadius parameterSlack : ℝ)
    (stateCenter : ℝ) (parameterCenter : Space p)
    (j : Fin (1 + (1 + (1 + (s + (e + (h + (1 + p)))))))) :
    AnalyticOnNhd ℝ (admitMargin s e h p threshold amplitude inputRadius parameterSlack
      stateCenter parameterCenter j)
      (admitBox s e h p threshold amplitude inputRadius parameterSlack
        stateCenter parameterCenter) := by
  refine Fin.addCases (fun i => ?_) (fun j => ?_) j
  · simp only [admitMargin, Fin.append_left]
    exact analyticOnNhd_admitMarginQ s e h p _ _ _ _ _ _
  · refine Fin.addCases (fun i => ?_) (fun j => ?_) j
    · simp only [admitMargin, Fin.append_left, Fin.append_right]
      exact analyticOnNhd_admitMarginQQ s e h p _ _ _ _ _ _
    · refine Fin.addCases (fun i => ?_) (fun j => ?_) j
      · simp only [admitMargin, Fin.append_left, Fin.append_right]
        exact analyticOnNhd_admitMarginD s e h p _ _ _ _ _ _
      · refine Fin.addCases (fun i => ?_) (fun j => ?_) j
        · simp only [admitMargin, Fin.append_left, Fin.append_right]
          exact analyticOnNhd_admitMarginChi s e h p _ _ _ _ _ _ i
        · refine Fin.addCases (fun i => ?_) (fun j => ?_) j
          · simp only [admitMargin, Fin.append_left, Fin.append_right]
            exact analyticOnNhd_admitMarginE s e h p _ _ _ _ _ _ i
          · refine Fin.addCases (fun i => ?_) (fun j => ?_) j
            · simp only [admitMargin, Fin.append_left, Fin.append_right]
              exact analyticOnNhd_admitMarginH s e h p _ _ _ _ _ _ i
            · refine Fin.addCases (fun i => ?_) (fun j => ?_) j
              · simp only [admitMargin, Fin.append_left, Fin.append_right]
                exact analyticOnNhd_admitMarginZ s e h p _ _ _ _ _ _
              · simp only [admitMargin, Fin.append_left, Fin.append_right]
                exact analyticOnNhd_admitMarginEta s e h p _ _ _ _ _ _ j

/-- Every slack margin is positive on the box. -/
theorem admitMargin_pos (threshold amplitude inputRadius parameterSlack : ℝ)
    (stateCenter : ℝ) (parameterCenter : Space p)
    (hamp : 0 < amplitude) (hin : 0 < inputRadius) (hpar : 0 < parameterSlack)
    (x : Space (1 + (1 + (1 + (s + (e + (h + (1 + p))))))))
    (hx : x ∈ admitBox s e h p threshold amplitude inputRadius parameterSlack
      stateCenter parameterCenter)
    (j : Fin (1 + (1 + (1 + (s + (e + (h + (1 + p)))))))) :
    0 < admitMargin s e h p threshold amplitude inputRadius parameterSlack
      stateCenter parameterCenter j x := by
  obtain ⟨hq, hQ, hd, hchi, hE, hH, hz, heta⟩ := hx
  have hq' : threshold < layClock s e h p x := hq
  have hQ' : 4 * layClock s e h p x < layOuter s e h p x := hQ
  have hd' : |layAction s e h p x| < amplitude := hd
  have hchi' : ‖laySlow s e h p x‖ < amplitude := hchi
  have hE' : ‖layLeft s e h p x‖ < amplitude := hE
  have hH' : ‖layRight s e h p x‖ < amplitude := hH
  have hz' : |layState s e h p x - stateCenter| < inputRadius := hz
  have heta' : ‖layParam s e h p x - parameterCenter‖ < parameterSlack := heta
  refine Fin.addCases (fun i => ?_) (fun j => ?_) j
  · simp only [admitMargin, Fin.append_left]
    linarith
  · refine Fin.addCases (fun i => ?_) (fun j => ?_) j
    · simp only [admitMargin, Fin.append_left, Fin.append_right]
      linarith
    · refine Fin.addCases (fun i => ?_) (fun j => ?_) j
      · simp only [admitMargin, Fin.append_left, Fin.append_right]
        have h1 : |layAction s e h p x| < |amplitude| := by
          rwa [abs_of_pos hamp]
        have h2 : (layAction s e h p x) ^ 2 < amplitude ^ 2 :=
          sq_lt_sq.mpr h1
        linarith
      · refine Fin.addCases (fun i => ?_) (fun j => ?_) j
        · simp only [admitMargin, Fin.append_left, Fin.append_right]
          have hci : ‖laySlow s e h p x i‖ ≤ ‖laySlow s e h p x‖ :=
            norm_le_pi_norm (laySlow s e h p x) i
          rw [Real.norm_eq_abs] at hci
          have hlt : |laySlow s e h p x i| < amplitude :=
            lt_of_le_of_lt hci hchi'
          have h1 : |laySlow s e h p x i| < |amplitude| := by
            rwa [abs_of_pos hamp]
          have h2 : (laySlow s e h p x i) ^ 2 < amplitude ^ 2 :=
            sq_lt_sq.mpr h1
          linarith
        · refine Fin.addCases (fun i => ?_) (fun j => ?_) j
          · simp only [admitMargin, Fin.append_left, Fin.append_right]
            have hci : ‖layLeft s e h p x i‖ ≤ ‖layLeft s e h p x‖ :=
              norm_le_pi_norm (layLeft s e h p x) i
            rw [Real.norm_eq_abs] at hci
            have hlt : |layLeft s e h p x i| < amplitude :=
              lt_of_le_of_lt hci hE'
            have h1 : |layLeft s e h p x i| < |amplitude| := by
              rwa [abs_of_pos hamp]
            have h2 : (layLeft s e h p x i) ^ 2 < amplitude ^ 2 :=
              sq_lt_sq.mpr h1
            linarith
          · refine Fin.addCases (fun i => ?_) (fun j => ?_) j
            · simp only [admitMargin, Fin.append_left, Fin.append_right]
              have hci : ‖layRight s e h p x i‖ ≤ ‖layRight s e h p x‖ :=
                norm_le_pi_norm (layRight s e h p x) i
              rw [Real.norm_eq_abs] at hci
              have hlt : |layRight s e h p x i| < amplitude :=
                lt_of_le_of_lt hci hH'
              have h1 : |layRight s e h p x i| < |amplitude| := by
                rwa [abs_of_pos hamp]
              have h2 : (layRight s e h p x i) ^ 2 < amplitude ^ 2 :=
                sq_lt_sq.mpr h1
              linarith
            · refine Fin.addCases (fun i => ?_) (fun j => ?_) j
              · simp only [admitMargin, Fin.append_left, Fin.append_right]
                have h1 : |layState s e h p x - stateCenter| < |inputRadius| := by
                  rwa [abs_of_pos hin]
                have h2 : (layState s e h p x - stateCenter) ^ 2 < inputRadius ^ 2 :=
                  sq_lt_sq.mpr h1
                linarith
              · simp only [admitMargin, Fin.append_left, Fin.append_right]
                have hci : ‖(layParam s e h p x - parameterCenter) j‖ ≤
                    ‖layParam s e h p x - parameterCenter‖ :=
                  norm_le_pi_norm (layParam s e h p x - parameterCenter) j
                simp only [Pi.sub_apply] at hci
                rw [Real.norm_eq_abs] at hci
                have hlt : |layParam s e h p x j - parameterCenter j| < parameterSlack :=
                  lt_of_le_of_lt hci heta'
                have h1 : |layParam s e h p x j - parameterCenter j| < |parameterSlack| := by
                  rwa [abs_of_pos hpar]
                have h2 : (layParam s e h p x j - parameterCenter j) ^ 2 <
                    parameterSlack ^ 2 :=
                  sq_lt_sq.mpr h1
                linarith

/-- Every slack margin is globally continuous. -/
theorem continuous_admitMarginQ (threshold : ℝ) :
    Continuous (fun x : Space (1 + (1 + (1 + (s + (e + (h + (1 + p))))))) =>
      layClock s e h p x - threshold) :=
  (layClock_cont s e h p).sub continuous_const

theorem continuous_admitMarginQQ :
    Continuous (fun x : Space (1 + (1 + (1 + (s + (e + (h + (1 + p))))))) =>
      layOuter s e h p x - 4 * layClock s e h p x) :=
  (layOuter_cont s e h p).sub (continuous_const.mul (layClock_cont s e h p))

theorem continuous_admitMarginD (amplitude : ℝ) :
    Continuous (fun x : Space (1 + (1 + (1 + (s + (e + (h + (1 + p))))))) =>
      amplitude ^ 2 - (layAction s e h p x) ^ 2) :=
  continuous_const.sub ((layAction_cont s e h p).pow 2)

theorem continuous_admitMarginChi (amplitude : ℝ) (i : Fin s) :
    Continuous (fun x : Space (1 + (1 + (1 + (s + (e + (h + (1 + p))))))) =>
      amplitude ^ 2 - (laySlow s e h p x i) ^ 2) :=
  continuous_const.sub ((((continuous_apply i).comp (laySlow_cont s e h p)).pow 2))

theorem continuous_admitMarginE (amplitude : ℝ) (i : Fin e) :
    Continuous (fun x : Space (1 + (1 + (1 + (s + (e + (h + (1 + p))))))) =>
      amplitude ^ 2 - (layLeft s e h p x i) ^ 2) :=
  continuous_const.sub ((((continuous_apply i).comp (layLeft_cont s e h p)).pow 2))

theorem continuous_admitMarginH (amplitude : ℝ) (i : Fin h) :
    Continuous (fun x : Space (1 + (1 + (1 + (s + (e + (h + (1 + p))))))) =>
      amplitude ^ 2 - (layRight s e h p x i) ^ 2) :=
  continuous_const.sub ((((continuous_apply i).comp (layRight_cont s e h p)).pow 2))

theorem continuous_admitMarginZ (inputRadius stateCenter : ℝ) :
    Continuous (fun x : Space (1 + (1 + (1 + (s + (e + (h + (1 + p))))))) =>
      inputRadius ^ 2 - (layState s e h p x - stateCenter) ^ 2) :=
  continuous_const.sub ((((layState_cont s e h p).sub continuous_const).pow 2))

theorem continuous_admitMarginEta (parameterSlack : ℝ) (parameterCenter : Space p)
    (i : Fin p) :
    Continuous (fun x : Space (1 + (1 + (1 + (s + (e + (h + (1 + p))))))) =>
      parameterSlack ^ 2 - ((layParam s e h p x i) - parameterCenter i) ^ 2) :=
  continuous_const.sub (((((continuous_apply i).comp (layParam_cont s e h p)).sub
    continuous_const).pow 2))

/-- Limit bounds for the slack margins: clock pieces. -/
theorem admitBox_completeQ (threshold : ℝ)
    (q : ℕ → Space (1 + (1 + (1 + (s + (e + (h + (1 + p))))))))
    (b : Space (1 + (1 + (1 + (s + (e + (h + (1 + p))))))))
    (hlim : Tendsto q atTop (𝓝 b))
    (c : ℝ) (hcpos : 0 < c)
    (hle : ∀ k, c ≤ layClock s e h p (q k) - threshold) :
    threshold < layClock s e h p b := by
  have htend : Tendsto (fun k => layClock s e h p (q k) - threshold) atTop
      (𝓝 (layClock s e h p b - threshold)) :=
    ((continuous_admitMarginQ s e h p threshold).tendsto b).comp hlim
  have hge := ge_of_tendsto htend (Filter.Eventually.of_forall hle)
  linarith

theorem admitBox_completeQQ
    (q : ℕ → Space (1 + (1 + (1 + (s + (e + (h + (1 + p))))))))
    (b : Space (1 + (1 + (1 + (s + (e + (h + (1 + p))))))))
    (hlim : Tendsto q atTop (𝓝 b))
    (c : ℝ) (hcpos : 0 < c)
    (hle : ∀ k, c ≤ layOuter s e h p (q k) - 4 * layClock s e h p (q k)) :
    4 * layClock s e h p b < layOuter s e h p b := by
  have htend : Tendsto (fun k => layOuter s e h p (q k) - 4 * layClock s e h p (q k))
      atTop (𝓝 (layOuter s e h p b - 4 * layClock s e h p b)) :=
    ((continuous_admitMarginQQ s e h p).tendsto b).comp hlim
  have hge := ge_of_tendsto htend (Filter.Eventually.of_forall hle)
  linarith

theorem admitBox_completeD (amplitude : ℝ) (hamp : 0 < amplitude)
    (q : ℕ → Space (1 + (1 + (1 + (s + (e + (h + (1 + p))))))))
    (b : Space (1 + (1 + (1 + (s + (e + (h + (1 + p))))))))
    (hlim : Tendsto q atTop (𝓝 b))
    (c : ℝ) (hcpos : 0 < c)
    (hle : ∀ k, c ≤ amplitude ^ 2 - (layAction s e h p (q k)) ^ 2) :
    |layAction s e h p b| < amplitude := by
  have htend : Tendsto (fun k => amplitude ^ 2 - (layAction s e h p (q k)) ^ 2) atTop
      (𝓝 (amplitude ^ 2 - (layAction s e h p b) ^ 2)) :=
    ((continuous_admitMarginD s e h p amplitude).tendsto b).comp hlim
  have hge := ge_of_tendsto htend (Filter.Eventually.of_forall hle)
  have hsq : (layAction s e h p b) ^ 2 < amplitude ^ 2 := by linarith
  exact abs_lt_of_sq_lt_sq hsq hamp.le

/-- Limit bounds for the slack margins: profile coordinates. -/
theorem admitBox_completeChi (amplitude : ℝ) (hamp : 0 < amplitude) (i : Fin s)
    (q : ℕ → Space (1 + (1 + (1 + (s + (e + (h + (1 + p))))))))
    (b : Space (1 + (1 + (1 + (s + (e + (h + (1 + p))))))))
    (hlim : Tendsto q atTop (𝓝 b))
    (c : ℝ) (hcpos : 0 < c)
    (hle : ∀ k, c ≤ amplitude ^ 2 - (laySlow s e h p (q k) i) ^ 2) :
    |laySlow s e h p b i| < amplitude := by
  have htend : Tendsto (fun k => amplitude ^ 2 - (laySlow s e h p (q k) i) ^ 2) atTop
      (𝓝 (amplitude ^ 2 - (laySlow s e h p b i) ^ 2)) :=
    ((continuous_admitMarginChi s e h p amplitude i).tendsto b).comp hlim
  have hge := ge_of_tendsto htend (Filter.Eventually.of_forall hle)
  have hsq : (laySlow s e h p b i) ^ 2 < amplitude ^ 2 := by linarith
  exact abs_lt_of_sq_lt_sq hsq hamp.le

theorem admitBox_completeE (amplitude : ℝ) (hamp : 0 < amplitude) (i : Fin e)
    (q : ℕ → Space (1 + (1 + (1 + (s + (e + (h + (1 + p))))))))
    (b : Space (1 + (1 + (1 + (s + (e + (h + (1 + p))))))))
    (hlim : Tendsto q atTop (𝓝 b))
    (c : ℝ) (hcpos : 0 < c)
    (hle : ∀ k, c ≤ amplitude ^ 2 - (layLeft s e h p (q k) i) ^ 2) :
    |layLeft s e h p b i| < amplitude := by
  have htend : Tendsto (fun k => amplitude ^ 2 - (layLeft s e h p (q k) i) ^ 2) atTop
      (𝓝 (amplitude ^ 2 - (layLeft s e h p b i) ^ 2)) :=
    ((continuous_admitMarginE s e h p amplitude i).tendsto b).comp hlim
  have hge := ge_of_tendsto htend (Filter.Eventually.of_forall hle)
  have hsq : (layLeft s e h p b i) ^ 2 < amplitude ^ 2 := by linarith
  exact abs_lt_of_sq_lt_sq hsq hamp.le

theorem admitBox_completeH (amplitude : ℝ) (hamp : 0 < amplitude) (i : Fin h)
    (q : ℕ → Space (1 + (1 + (1 + (s + (e + (h + (1 + p))))))))
    (b : Space (1 + (1 + (1 + (s + (e + (h + (1 + p))))))))
    (hlim : Tendsto q atTop (𝓝 b))
    (c : ℝ) (hcpos : 0 < c)
    (hle : ∀ k, c ≤ amplitude ^ 2 - (layRight s e h p (q k) i) ^ 2) :
    |layRight s e h p b i| < amplitude := by
  have htend : Tendsto (fun k => amplitude ^ 2 - (layRight s e h p (q k) i) ^ 2) atTop
      (𝓝 (amplitude ^ 2 - (layRight s e h p b i) ^ 2)) :=
    ((continuous_admitMarginH s e h p amplitude i).tendsto b).comp hlim
  have hge := ge_of_tendsto htend (Filter.Eventually.of_forall hle)
  have hsq : (layRight s e h p b i) ^ 2 < amplitude ^ 2 := by linarith
  exact abs_lt_of_sq_lt_sq hsq hamp.le

/-- Limit bounds for the slack margins: state and parameter coordinates. -/
theorem admitBox_completeZ (inputRadius stateCenter : ℝ) (hin : 0 < inputRadius)
    (q : ℕ → Space (1 + (1 + (1 + (s + (e + (h + (1 + p))))))))
    (b : Space (1 + (1 + (1 + (s + (e + (h + (1 + p))))))))
    (hlim : Tendsto q atTop (𝓝 b))
    (c : ℝ) (hcpos : 0 < c)
    (hle : ∀ k, c ≤ inputRadius ^ 2 - (layState s e h p (q k) - stateCenter) ^ 2) :
    |layState s e h p b - stateCenter| < inputRadius := by
  have htend : Tendsto (fun k => inputRadius ^ 2 - (layState s e h p (q k) - stateCenter) ^ 2)
      atTop (𝓝 (inputRadius ^ 2 - (layState s e h p b - stateCenter) ^ 2)) :=
    ((continuous_admitMarginZ s e h p inputRadius stateCenter).tendsto b).comp
      hlim
  have hge := ge_of_tendsto htend (Filter.Eventually.of_forall hle)
  have hsq : (layState s e h p b - stateCenter) ^ 2 < inputRadius ^ 2 := by linarith
  exact abs_lt_of_sq_lt_sq hsq hin.le

theorem admitBox_completeEta (parameterSlack : ℝ) (hpar : 0 < parameterSlack)
    (parameterCenter : Space p) (i : Fin p)
    (q : ℕ → Space (1 + (1 + (1 + (s + (e + (h + (1 + p))))))))
    (b : Space (1 + (1 + (1 + (s + (e + (h + (1 + p))))))))
    (hlim : Tendsto q atTop (𝓝 b))
    (c : ℝ) (hcpos : 0 < c)
    (hle : ∀ k, c ≤ parameterSlack ^ 2 - ((layParam s e h p (q k) i) - parameterCenter i) ^ 2) :
    |(layParam s e h p b i) - parameterCenter i| < parameterSlack := by
  have htend : Tendsto
      (fun k => parameterSlack ^ 2 - ((layParam s e h p (q k) i) - parameterCenter i) ^ 2)
      atTop (𝓝 (parameterSlack ^ 2 - ((layParam s e h p b i) - parameterCenter i) ^ 2)) :=
    ((continuous_admitMarginEta s e h p parameterSlack parameterCenter i).tendsto
      b).comp hlim
  have hge := ge_of_tendsto htend (Filter.Eventually.of_forall hle)
  have hsq : ((layParam s e h p b i) - parameterCenter i) ^ 2 < parameterSlack ^ 2 := by
    linarith
  exact abs_lt_of_sq_lt_sq hsq hpar.le

/-- Margin index of the clock bound. -/
def admIdxQ : Fin (1 + (1 + (1 + (s + (e + (h + (1 + p))))))) :=
  Fin.castAdd _ (0 : Fin 1)

/-- Margin index of the outer-clock bound. -/
def admIdxQQ : Fin (1 + (1 + (1 + (s + (e + (h + (1 + p))))))) :=
  Fin.natAdd 1 (Fin.castAdd _ (0 : Fin 1))

/-- Margin index of the action bound. -/
def admIdxD : Fin (1 + (1 + (1 + (s + (e + (h + (1 + p))))))) :=
  Fin.natAdd 1 (Fin.natAdd 1 (Fin.castAdd _ (0 : Fin 1)))

/-- Margin index of a slow-profile coordinate. -/
def admIdxChi (i : Fin s) : Fin (1 + (1 + (1 + (s + (e + (h + (1 + p))))))) :=
  Fin.natAdd 1 (Fin.natAdd 1 (Fin.natAdd 1 (Fin.castAdd _ i)))

/-- Margin index of a left-charge coordinate. -/
def admIdxE (i : Fin e) : Fin (1 + (1 + (1 + (s + (e + (h + (1 + p))))))) :=
  Fin.natAdd 1 (Fin.natAdd 1 (Fin.natAdd 1 (Fin.natAdd s (Fin.castAdd _ i))))

/-- Margin index of a right-charge coordinate. -/
def admIdxH (i : Fin h) : Fin (1 + (1 + (1 + (s + (e + (h + (1 + p))))))) :=
  Fin.natAdd 1 (Fin.natAdd 1 (Fin.natAdd 1
    (Fin.natAdd s (Fin.natAdd e (Fin.castAdd _ i)))))

/-- Margin index of the state bound. -/
def admIdxZ : Fin (1 + (1 + (1 + (s + (e + (h + (1 + p))))))) :=
  Fin.natAdd 1 (Fin.natAdd 1 (Fin.natAdd 1
    (Fin.natAdd s (Fin.natAdd e (Fin.natAdd h (Fin.castAdd _ (0 : Fin 1)))))))

/-- Margin index of an ordinary-parameter coordinate. -/
def admIdxEta (i : Fin p) : Fin (1 + (1 + (1 + (s + (e + (h + (1 + p))))))) :=
  Fin.natAdd 1 (Fin.natAdd 1 (Fin.natAdd 1
    (Fin.natAdd s (Fin.natAdd e (Fin.natAdd h (Fin.natAdd 1 i))))))

/-- Limit completeness for the admitted box: margin lower bounds along a
convergent sequence force every box bound at the limit. -/
theorem admitMargin_complete (threshold amplitude inputRadius parameterSlack : ℝ)
    (stateCenter : ℝ) (parameterCenter : Space p)
    (hamp : 0 < amplitude) (hin : 0 < inputRadius) (hpar : 0 < parameterSlack)
    (q : ℕ → Space (1 + (1 + (1 + (s + (e + (h + (1 + p))))))))
    (b : Space (1 + (1 + (1 + (s + (e + (h + (1 + p))))))))
    (hmem : ∀ k, q k ∈ admitBox s e h p threshold amplitude inputRadius parameterSlack
      stateCenter parameterCenter)
    (hlim : Tendsto q atTop (𝓝 b))
    (hbounds : ∀ j, ∃ c : ℝ, 0 < c ∧ ∀ k, c ≤ admitMargin s e h p threshold amplitude
      inputRadius parameterSlack stateCenter parameterCenter j (q k)) :
    b ∈ admitBox s e h p threshold amplitude inputRadius parameterSlack
      stateCenter parameterCenter := by
  obtain ⟨cq, hcqpos, hcqle⟩ := hbounds (admIdxQ s e h p)
  obtain ⟨cQ, hcQpos, hcQle⟩ := hbounds (admIdxQQ s e h p)
  obtain ⟨cd, hcdpos, hcdle⟩ := hbounds (admIdxD s e h p)
  obtain ⟨cz, hczpos, hczle⟩ := hbounds (admIdxZ s e h p)
  have hqle : ∀ k, cq ≤ layClock s e h p (q k) - threshold := fun k => by
    have h := hcqle k
    simpa only [admitMargin, admIdxQ, Fin.append_left] using h
  have hQle : ∀ k, cQ ≤ layOuter s e h p (q k) - 4 * layClock s e h p (q k) := fun k => by
    have h := hcQle k
    simpa only [admitMargin, admIdxQQ, Fin.append_left, Fin.append_right] using h
  have hDle : ∀ k, cd ≤ amplitude ^ 2 - (layAction s e h p (q k)) ^ 2 := fun k => by
    have h := hcdle k
    simpa only [admitMargin, admIdxD, Fin.append_left, Fin.append_right] using h
  have hZle : ∀ k, cz ≤ inputRadius ^ 2 - (layState s e h p (q k) - stateCenter) ^ 2 :=
    fun k => by
      have h := hczle k
      simpa only [admitMargin, admIdxZ, Fin.append_left, Fin.append_right] using h
  have hqb : threshold < layClock s e h p b :=
    admitBox_completeQ s e h p threshold q b hlim cq hcqpos hqle
  have hQb : 4 * layClock s e h p b < layOuter s e h p b :=
    admitBox_completeQQ s e h p q b hlim cQ hcQpos hQle
  have hDb : |layAction s e h p b| < amplitude :=
    admitBox_completeD s e h p amplitude hamp q b hlim cd hcdpos hDle
  have hZb : |layState s e h p b - stateCenter| < inputRadius :=
    admitBox_completeZ s e h p inputRadius stateCenter hin q b hlim cz hczpos hZle
  have hchib : ∀ i, |laySlow s e h p b i| < amplitude := fun i => by
    obtain ⟨c, hcpos, hcle⟩ := hbounds (admIdxChi s e h p i)
    have hcle' : ∀ k, c ≤ amplitude ^ 2 - (laySlow s e h p (q k) i) ^ 2 := fun k => by
      have h := hcle k
      simpa only [admitMargin, admIdxChi, Fin.append_left, Fin.append_right] using h
    exact admitBox_completeChi s e h p amplitude hamp i q b hlim c hcpos hcle'
  have hEb : ∀ i, |layLeft s e h p b i| < amplitude := fun i => by
    obtain ⟨c, hcpos, hcle⟩ := hbounds (admIdxE s e h p i)
    have hcle' : ∀ k, c ≤ amplitude ^ 2 - (layLeft s e h p (q k) i) ^ 2 := fun k => by
      have h := hcle k
      simpa only [admitMargin, admIdxE, Fin.append_left, Fin.append_right] using h
    exact admitBox_completeE s e h p amplitude hamp i q b hlim c hcpos hcle'
  have hHb : ∀ i, |layRight s e h p b i| < amplitude := fun i => by
    obtain ⟨c, hcpos, hcle⟩ := hbounds (admIdxH s e h p i)
    have hcle' : ∀ k, c ≤ amplitude ^ 2 - (layRight s e h p (q k) i) ^ 2 := fun k => by
      have h := hcle k
      simpa only [admitMargin, admIdxH, Fin.append_left, Fin.append_right] using h
    exact admitBox_completeH s e h p amplitude hamp i q b hlim c hcpos hcle'
  have hEtab : ∀ i, |(layParam s e h p b i) - parameterCenter i| < parameterSlack :=
    fun i => by
      obtain ⟨c, hcpos, hcle⟩ := hbounds (admIdxEta s e h p i)
      have hcle' : ∀ k, c ≤ parameterSlack ^ 2 -
          ((layParam s e h p (q k) i) - parameterCenter i) ^ 2 := fun k => by
        have h := hcle k
        simpa only [admitMargin, admIdxEta, Fin.append_left, Fin.append_right] using h
      exact admitBox_completeEta s e h p parameterSlack hpar parameterCenter i q b
        hlim c hcpos hcle'
  have hChib : ‖laySlow s e h p b‖ < amplitude := by
    have hsup : ‖laySlow s e h p b‖
        = ↑(Finset.univ.sup fun i => ‖laySlow s e h p b i‖₊) := rfl
    rw [hsup]
    have hbot : (⊥ : NNReal) < ⟨amplitude, hamp.le⟩ := hamp
    have hNN : Finset.univ.sup (fun i => ‖laySlow s e h p b i‖₊) <
        ⟨amplitude, hamp.le⟩ := by
      rw [Finset.sup_lt_iff hbot]
      intro i _
      exact hchib i
    exact NNReal.coe_lt_coe.mpr hNN
  have hEb2 : ‖layLeft s e h p b‖ < amplitude := by
    have hsup : ‖layLeft s e h p b‖
        = ↑(Finset.univ.sup fun i => ‖layLeft s e h p b i‖₊) := rfl
    rw [hsup]
    have hbot : (⊥ : NNReal) < ⟨amplitude, hamp.le⟩ := hamp
    have hNN : Finset.univ.sup (fun i => ‖layLeft s e h p b i‖₊) <
        ⟨amplitude, hamp.le⟩ := by
      rw [Finset.sup_lt_iff hbot]
      intro i _
      exact hEb i
    exact NNReal.coe_lt_coe.mpr hNN
  have hHb2 : ‖layRight s e h p b‖ < amplitude := by
    have hsup : ‖layRight s e h p b‖
        = ↑(Finset.univ.sup fun i => ‖layRight s e h p b i‖₊) := rfl
    rw [hsup]
    have hbot : (⊥ : NNReal) < ⟨amplitude, hamp.le⟩ := hamp
    have hNN : Finset.univ.sup (fun i => ‖layRight s e h p b i‖₊) <
        ⟨amplitude, hamp.le⟩ := by
      rw [Finset.sup_lt_iff hbot]
      intro i _
      exact hHb i
    exact NNReal.coe_lt_coe.mpr hNN
  have hEtab2 : ‖layParam s e h p b - parameterCenter‖ < parameterSlack := by
    have hsup : ‖layParam s e h p b - parameterCenter‖
        = ↑(Finset.univ.sup fun i => ‖(layParam s e h p b - parameterCenter) i‖₊) :=
      rfl
    rw [hsup]
    have hbot : (⊥ : NNReal) < ⟨parameterSlack, hpar.le⟩ := hpar
    have hNN : Finset.univ.sup (fun i => ‖(layParam s e h p b - parameterCenter) i‖₊) <
        ⟨parameterSlack, hpar.le⟩ := by
      rw [Finset.sup_lt_iff hbot]
      intro i _
      have h := hEtab i
      simp only [Pi.sub_apply]
      exact hEtab i
    exact NNReal.coe_lt_coe.mpr hNN
  exact ⟨hqb, hQb, hDb, hChib, hEb2, hHb2, hZb, hEtab2⟩

/-- Admitted-box additive kernel: the exact box domain with slack margins,
zero field, layState input with constant solution and transfer. -/
def admitBoxKernel (threshold amplitude inputRadius parameterSlack : ℝ)
    (stateCenter : ℝ) (parameterCenter : Space p)
    (hamp : 0 < amplitude) (hin : 0 < inputRadius) (hpar : 0 < parameterSlack) :
    ScalarKernel (1 + (1 + (1 + (s + (e + (h + (1 + p))))))) where
  kind := .additive
  role := fun _ => .inputState
  domain := admitBox s e h p threshold amplitude inputRadius parameterSlack
    stateCenter parameterCenter
  domain_open := isOpen_admitBox s e h p threshold amplitude inputRadius parameterSlack
    stateCenter parameterCenter
  marginCount := 1 + (1 + (1 + (s + (e + (h + (1 + p))))))
  margin := admitMargin s e h p threshold amplitude inputRadius parameterSlack
    stateCenter parameterCenter
  margin_analytic := fun j => analyticOnNhd_admitMargin s e h p threshold amplitude
    inputRadius parameterSlack stateCenter parameterCenter j
  margin_positive := by
    intro y hy j
    exact admitMargin_pos s e h p threshold amplitude inputRadius parameterSlack
      stateCenter parameterCenter hamp hin hpar y hy j
  positive_margin_complete := by
    intro f b hmem hlim hbounds
    exact admitMargin_complete s e h p threshold amplitude inputRadius parameterSlack
      stateCenter parameterCenter hamp hin hpar f b hmem hlim hbounds
  stateDomain := Set.univ
  stateDomain_open := isOpen_univ
  field := fun _ => 0
  field_analytic := fun _ _ => analyticAt_const
  input := layState s e h p
  input_analytic := layState_analytic s e h p _
  solution := fun y _ => layState s e h p y
  solution_initial := fun _ _ => rfl
  solution_room := fun _ _ _ _ => Set.mem_univ _
  solution_derivative := fun _ _ _ _ => hasDerivAt_const _ _
  transfer := layState s e h p
  transfer_identity := fun _ _ => rfl
  transfer_analytic := layState_analytic s e h p _

end Hilbert16.PowerAnnuli

#print axioms Hilbert16.PowerAnnuli.isOpen_admitBox
#print axioms Hilbert16.PowerAnnuli.analyticOnNhd_admitMargin
#print axioms Hilbert16.PowerAnnuli.admitMargin_pos
#print axioms Hilbert16.PowerAnnuli.continuous_admitMarginQ
#print axioms Hilbert16.PowerAnnuli.continuous_admitMarginQQ
#print axioms Hilbert16.PowerAnnuli.continuous_admitMarginD
#print axioms Hilbert16.PowerAnnuli.continuous_admitMarginChi
#print axioms Hilbert16.PowerAnnuli.continuous_admitMarginE
#print axioms Hilbert16.PowerAnnuli.continuous_admitMarginH
#print axioms Hilbert16.PowerAnnuli.continuous_admitMarginZ
#print axioms Hilbert16.PowerAnnuli.continuous_admitMarginEta
#print axioms Hilbert16.PowerAnnuli.admitBox_completeQ
#print axioms Hilbert16.PowerAnnuli.admitBox_completeQQ
#print axioms Hilbert16.PowerAnnuli.admitBox_completeD
#print axioms Hilbert16.PowerAnnuli.admitBox_completeChi
#print axioms Hilbert16.PowerAnnuli.admitBox_completeE
#print axioms Hilbert16.PowerAnnuli.admitBox_completeH
#print axioms Hilbert16.PowerAnnuli.admitBox_completeZ
#print axioms Hilbert16.PowerAnnuli.admitBox_completeEta
#print axioms Hilbert16.PowerAnnuli.admitMargin_complete
#print axioms Hilbert16.PowerAnnuli.admitBoxKernel
