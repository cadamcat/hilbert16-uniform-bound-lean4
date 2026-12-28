import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourceRatios.Part1
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.BackwardWindows
import Hilbert16.Separation.BoundedWindowFacts
import Hilbert16.Separation.CollarDefects
import Hilbert16.Separation.CutoffEnvelope
import Hilbert16.Separation.CutoffSlopeRatios
import Hilbert16.Separation.ForwardDomains
import Hilbert16.Separation.GapPersistence
import Hilbert16.Separation.JoinEnvelope
import Hilbert16.Separation.OuterLeadingCutoffs
import Hilbert16.Separation.PointCutoffLog
import Hilbert16.Separation.SecondaryCosine
import Hilbert16.Separation.SourceGeometry
import Hilbert16.Separation.SourceWindows
import Hilbert16.Separation.TargetComparisons
/-!
Source ratios for cutoff sources whose leading child is the outer index.
At bounded target slopes the polynomial side buffer of the leading child
absorbs the target gap, which is polynomial in the outer logarithm. At large
slopes and central targets the side weight leaves a fixed multiple of the
barrier in the log-cost, and the barrier at the target dominates the gap.
Source: §3, lines 632–712 (the case `σ = n`).
-/

open Set Filter Hilbert16.Blueprint
open scoped BigOperators

namespace Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- An active cutoff source costs at least the exponential of any lower bound
for its dependent logarithm, after the secondary cosine loss of its leading
child and the common precision. -/
theorem cutoff_cost_ge_of_log_lower (Q : CoupledQuantitativeControl G) {K : ℝ}
    (hK : 1 < K)
    (hsec : ∀ (i : ι) (r child l : Fin m) (u : ℝ),
      (A.test i).geometry.commonStart < u → r ∉ Set.range F.freeNode → r ≤ l →
      (∀ t, t < child → F.coefficient r t = 0) →
      Antitone (fun t => (A.test i).path.referenceLog t u) →
      Real.log (1 + (A.test i).path.referenceLog l u) ≤
        (A.test i).path.referenceLog child u + Real.log K)
    {i : ι} {sign : Bool} {q : Fin (G.packet i sign).sourceCount} {rule : C.Cutoff} {r : Fin m}
    {hrj : r < (G.packet i sign).sourceBand q} {hr : r ∉ Set.range F.freeNode}
    {hbefore : ∀ l, l < (G.packet i sign).sourceBand q → F.coefficient r l = 0}
    {cosineNode : Option (Fin m)}
    {hlater : ∀ l, cosineNode = some l → (G.packet i sign).sourceBand q ≤ l}
    (hmech : ((G.packet i sign).source q).mechanism = .cutoff rule r hrj hr hbefore cosineNode hlater)
    {child : Fin m} (hchildbefore : ∀ l, l < child → F.coefficient r l = 0) {z : ℂ}
    (hready : G.bounds.threshold.Ready (A.test i).path z.re)
    (hnz : ((G.packet i sign).source q).value z ≠ 0)
    (herror : (A.test i).geometry.error.value z.re ≤ 1)
    (horder : Antitone (fun t => (A.test i).path.referenceLog t z.re)) {L : ℝ}
    (hL : L ≤ (((A.test i).geometry.determination sign
      ((G.packet i sign).sourceBand q)).logarithm r z).re) :
    Real.exp (Real.log G.sourcePrecision + L - 1 -
      (Q.bufferPower : ℝ) * ((A.test i).path.referenceLog child z.re + Real.log K)) ≤
      ((G.packet i sign).source q).cost z := by
  have hband := (G.packet i sign).source_in_band q hnz
  set f := (A.test i).path.referenceLog child z.re with hfdef
  set g := (((A.test i).geometry.determination sign ((G.packet i sign).sourceBand q)).logarithm r z).re
    with hgdef
  set Hloss := -1 - (Q.bufferPower : ℝ) * (f + Real.log K) with hHloss
  have hcost := ((G.packet i sign).source q).cost_comparison z hband hready hnz
  rw [hmech] at hcost
  have hσ := G.sourcePrecision_positive
  have hbaseline : Real.exp (g + Hloss) ≤
      (SourceMechanism.cutoff rule r hrj hr hbefore cosineNode hlater).baseline sign (A.test i) z := by
    cases cosineNode with
    | none =>
      change Real.exp (g + Hloss) ≤ Real.exp g
      have hlogK : 0 < Real.log K := Real.log_pos hK
      have hf := (A.test i).geometry.reference_positive sign ((G.packet i sign).sourceBand q) child
        z.re hband.1
      have : 0 ≤ (Q.bufferPower : ℝ) * (f + Real.log K) :=
        mul_nonneg (Nat.cast_nonneg _) (by linarith)
      exact Real.exp_le_exp.mpr (by linarith)
    | some l =>
      have hjl := hlater l rfl
      have hzc : (A.test i).geometry.commonStart < z.re := by
        simpa only [(A.test i).geometry.common_start] using hband.1
      have hcos := retained_cosine_ge_exp_leading Q hband hjl herror
        (hsec i r child l z.re hzc hr (hrj.le.trans hjl) hchildbefore horder)
      change Real.exp Hloss ≤ Real.cos _ at hcos
      change Real.exp (g + Hloss) ≤ Real.exp g * Real.cos _
      rw [Real.exp_add]
      exact mul_le_mul_of_nonneg_left hcos (Real.exp_pos _).le
  have hbasenonneg : 0 ≤
      (SourceMechanism.cutoff rule r hrj hr hbefore cosineNode hlater).baseline sign (A.test i) z :=
    (Real.exp_pos _).le.trans hbaseline
  calc Real.exp (Real.log G.sourcePrecision + L - 1 - (Q.bufferPower : ℝ) * (f + Real.log K)) ≤
      Real.exp (Real.log G.sourcePrecision + (g + Hloss)) := by
        apply Real.exp_le_exp.mpr
        rw [hHloss]
        linarith
    _ = G.sourcePrecision * Real.exp (g + Hloss) := by rw [Real.exp_add, Real.exp_log hσ]
    _ ≤ G.sourcePrecision *
        (SourceMechanism.cutoff rule r hrj hr hbefore cosineNode hlater).baseline sign (A.test i) z :=
        mul_le_mul_of_nonneg_left hbaseline hσ.le
    _ ≤ ((G.packet i sign).source q).costLower *
        (SourceMechanism.cutoff rule r hrj hr hbefore cosineNode hlater).baseline sign (A.test i) z :=
        mul_le_mul_of_nonneg_right (G.source_cost i sign q) hbasenonneg
    _ ≤ _ := hcost

/-- The exponential divided by a polynomial eventually dominates a polynomial
plus an affine function. -/
theorem exists_exp_div_pow_ge_poly_affine (a d K L B : ℝ) (N M : ℕ)
    (ha : 0 < a) (hd : 0 < d) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ f : ℝ, T ≤ f →
      K * (1 + f) ^ M + L * f + B ≤ a * Real.exp f / (d * (1 + f) ^ N) := by
  obtain ⟨T1, hT1, h1⟩ := exists_exp_div_pow_ge_affine (a / 2) d L B N (by linarith) hd
  set K' := |K| + 1 with hK'
  have hK'pos : 0 < K' := by positivity
  obtain ⟨T2, hT2, h2⟩ := exists_exp_div_pow_ge_affine (a / 2) (d * K') 0 1 (N + M)
    (by linarith) (mul_pos hd hK'pos)
  refine ⟨max T1 T2, hT1.trans (le_max_left _ _), ?_⟩
  intro f hf
  have hf1 := h1 f ((le_max_left _ _).trans hf)
  have hf2 := h2 f ((le_max_right _ _).trans hf)
  have hfpos : 0 < 1 + f := by linarith [hT1.trans ((le_max_left _ _).trans hf)]
  have hpowN : 0 < (1 + f) ^ N := pow_pos hfpos _
  have hpowM : 0 < (1 + f) ^ M := pow_pos hfpos _
  have hpoly : K * (1 + f) ^ M ≤ a / 2 * Real.exp f / (d * (1 + f) ^ N) := by
    have h2' : d * K' * (1 + f) ^ (N + M) ≤ a / 2 * Real.exp f := by
      rw [zero_mul, zero_add, le_div_iff₀ (by positivity), one_mul] at hf2
      exact hf2
    rw [le_div_iff₀ (by positivity)]
    have hKK : K ≤ K' := by rw [hK']; linarith [le_abs_self K]
    calc K * (1 + f) ^ M * (d * (1 + f) ^ N) ≤ K' * (1 + f) ^ M * (d * (1 + f) ^ N) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKK hpowM.le) (by positivity)
      _ = d * K' * (1 + f) ^ (N + M) := by rw [pow_add]; ring
      _ ≤ _ := h2'
  have hsplit : a / 2 * Real.exp f / (d * (1 + f) ^ N) + a / 2 * Real.exp f / (d * (1 + f) ^ N) =
      a * Real.exp f / (d * (1 + f) ^ N) := by ring
  linarith

/-- A quantity bounded by another plus a logarithmic term in itself is at most
twice the other plus a constant. -/
theorem le_two_mul_add_of_le_add_log {x y E : ℝ} (N : ℕ) (hx : 0 ≤ x)
    (h : x ≤ y + E + (N + 1 : ℝ) * Real.log (1 + x)) :
    x ≤ 2 * y + 2 * E + 1 + 2 * (N + 1 : ℝ) * Real.log (2 * (N + 1 : ℝ)) := by
  have hN : (0 : ℝ) < 2 * (N + 1 : ℝ) := by positivity
  have hlog : Real.log (1 + x) ≤ (1 + x) / (2 * (N + 1 : ℝ)) + Real.log (2 * (N + 1 : ℝ)) := by
    have h1 : Real.log ((1 + x) / (2 * (N + 1 : ℝ))) ≤ (1 + x) / (2 * (N + 1 : ℝ)) - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    rw [Real.log_div (by linarith) hN.ne'] at h1
    linarith
  have hmul := mul_le_mul_of_nonneg_left hlog (show (0 : ℝ) ≤ (N + 1 : ℝ) by positivity)
  have heq : (N + 1 : ℝ) * ((1 + x) / (2 * (N + 1 : ℝ))) = (1 + x) / 2 := by
    field_simp
  rw [mul_add, heq] at hmul
  linarith

/-- At a bounded preceding slope the preceding gap is polynomial in the outer
logarithm at any point whose outer logarithm drops by at most
`D + log((1 + r₀)/r₀)`. -/
theorem precedingGap_le_poly_of_drop {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    (geometry : AngularGeometry P) {p : Fin m} (hp : 0 < p.val) {C0 high D : ℝ} {Pp : ℕ}
    (hC : geometry.constant ≤ C0) (hpoly : geometry.polylogPower ≤ Pp) (hhigh : 0 < high)
    (hD : 0 ≤ D) {ua fz : ℝ} (hua : geometry.commonStart < ua) (hfz : 0 ≤ fz)
    (hg1 : 1 ≤ precedingGapSpeed P p hp ua)
    (hslope : precedingSlope P p hp ua ≤ high)
    (hdrop : P.referenceLog p ua - fz ≤
      D + Real.log ((1 + precedingSlope P p hp ua) / precedingSlope P p hp ua)) :
    precedingGap P p hp ua ≤
      C0 ^ 2 * high * (2 + 2 * D + 2 * Real.log (1 + C0) + 1 +
        2 * (Pp + 1 : ℝ) * Real.log (2 * (Pp + 1 : ℝ))) ^ (Pp + 1) * (1 + fz) ^ (Pp + 1) := by
  set qq := previousLevel p hp with hqq
  have hqqp : qq < p := by change p.val - 1 < p.val; omega
  have hstart : (geometry.room true p).start < ua := by rw [geometry.common_start]; exact hua
  have hgC := geometry.constant_positive
  have hC0 : 0 < C0 := hgC.trans_le hC
  set fa := P.referenceLog p ua with hfa
  have hfa1 : 1 < fa := geometry.reference_positive true p p ua hstart
  set Λ := P.rate p ua with hΛ
  have hΛpos : 0 < Λ := geometry.rates_positive true p ua hstart
  set g := precedingGap P p hp ua with hg
  set g' := precedingGapSpeed P p hp ua with hg'
  have hg'pos : 0 < g' := by linarith
  -- the gap is at most a multiple of its speed, which is at most `high Λ`
  have hgg' : g ≤ C0 * g' := by
    have hlow := (geometry.real_gap_bounds true p qq p ua hstart hqqp).1
    change g / geometry.constant ≤ g' at hlow
    rw [div_le_iff₀ hgC] at hlow
    nlinarith
  have hg'Λ : g' ≤ high * Λ := by
    have : g' / Λ ≤ high := hslope
    rwa [div_le_iff₀ hΛpos] at this
  -- the rate is polynomial in the outer logarithm
  have hlogfa : Real.log fa ≤ fa := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hΛpoly : Λ ≤ C0 * (1 + fa) ^ (Pp + 1) := by
    have hrate := (geometry.real_rate_bounds true p p ua hstart).2
    have hlog0 := Real.log_nonneg hfa1.le
    calc Λ ≤ geometry.constant * fa * (1 + Real.log fa) ^ geometry.polylogPower := hrate
      _ ≤ C0 * (1 + fa) * (1 + fa) ^ Pp := by
          apply mul_le_mul (mul_le_mul hC (by linarith) (by linarith) hC0.le)
          · calc (1 + Real.log fa) ^ geometry.polylogPower ≤ (1 + fa) ^ geometry.polylogPower :=
                  pow_le_pow_left₀ (by linarith) (by linarith) _
              _ ≤ (1 + fa) ^ Pp := pow_le_pow_right₀ (by linarith) hpoly
          · positivity
          · positivity
      _ = C0 * (1 + fa) ^ (Pp + 1) := by rw [pow_succ]; ring
  -- the drop bounds the outer logarithm at the target
  have hslopepos : 0 < precedingSlope P p hp ua := div_pos hg'pos hΛpos
  have hinv : (1 + precedingSlope P p hp ua) / precedingSlope P p hp ua ≤ 1 + Λ := by
    rw [div_le_iff₀ hslopepos]
    have : precedingSlope P p hp ua = g' / Λ := rfl
    rw [this]
    have heq : (1 + Λ) * (g' / Λ) = g' / Λ + g' := by field_simp
    rw [heq]
    have h1 : 1 ≤ g' / Λ * Λ := by rw [div_mul_cancel₀ _ hΛpos.ne']; exact hg1
    have h2 : Λ ≤ g' * Λ := by nlinarith
    have h3 : g' / Λ * Λ = g' := div_mul_cancel₀ _ hΛpos.ne'
    nlinarith
  have hlogdrop : Real.log ((1 + precedingSlope P p hp ua) / precedingSlope P p hp ua) ≤
      Real.log (1 + C0) + (Pp + 1 : ℝ) * Real.log (1 + fa) := by
    have h1 : 1 + Λ ≤ (1 + C0) * (1 + fa) ^ (Pp + 1) := by
      have : 1 ≤ (1 + fa) ^ (Pp + 1) := one_le_pow₀ (by linarith)
      nlinarith
    calc _ ≤ Real.log (1 + Λ) := Real.log_le_log (by positivity) hinv
      _ ≤ Real.log ((1 + C0) * (1 + fa) ^ (Pp + 1)) := Real.log_le_log (by positivity) h1
      _ = _ := by rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]; push_cast; ring
  have hfa_le := le_two_mul_add_of_le_add_log (x := fa) (y := fz) (E := D + Real.log (1 + C0)) Pp
    (by linarith) (by linarith)
  set E' := 2 + 2 * D + 2 * Real.log (1 + C0) + 1 +
    2 * (Pp + 1 : ℝ) * Real.log (2 * (Pp + 1 : ℝ)) with hE'
  have hlogC : 0 ≤ Real.log (1 + C0) := Real.log_nonneg (by linarith)
  have hlogN : 0 ≤ Real.log (2 * (Pp + 1 : ℝ)) := Real.log_nonneg (by
    have : (1 : ℝ) ≤ (Pp : ℝ) + 1 := by linarith [(Nat.cast_nonneg Pp : (0 : ℝ) ≤ Pp)]
    linarith)
  have hE'1 : 1 ≤ E' := by
    have : 0 ≤ 2 * (Pp + 1 : ℝ) * Real.log (2 * (Pp + 1 : ℝ)) := by positivity
    rw [hE']; linarith
  have h1fa : 1 + fa ≤ E' * (1 + fz) := by
    have : 0 ≤ (E' - 2) * fz := mul_nonneg (by
      have : 0 ≤ 2 * (Pp + 1 : ℝ) * Real.log (2 * (Pp + 1 : ℝ)) := by positivity
      rw [hE']; linarith) hfz
    rw [hE'] at this ⊢
    nlinarith
  have hpowfa : (1 + fa) ^ (Pp + 1) ≤ E' ^ (Pp + 1) * (1 + fz) ^ (Pp + 1) := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith) h1fa _
  calc g ≤ C0 * g' := hgg'
    _ ≤ C0 * (high * Λ) := mul_le_mul_of_nonneg_left hg'Λ hC0.le
    _ ≤ C0 * (high * (C0 * (1 + fa) ^ (Pp + 1))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hΛpoly hhigh.le) hC0.le
    _ = C0 ^ 2 * high * (1 + fa) ^ (Pp + 1) := by ring
    _ ≤ C0 ^ 2 * high * (E' ^ (Pp + 1) * (1 + fz) ^ (Pp + 1)) :=
        mul_le_mul_of_nonneg_left hpowfa (by positivity)
    _ = _ := by ring

/-- The rate of a reference logarithm is polynomial in it. -/
theorem rate_le_poly {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    (geometry : AngularGeometry P) {C0 : ℝ} {Pp : ℕ}
    (hC : geometry.constant ≤ C0) (hpoly : geometry.polylogPower ≤ Pp)
    (t : Fin m) {u : ℝ} (hu : geometry.commonStart < u) :
    P.rate t u ≤ C0 * (1 + P.referenceLog t u) ^ (Pp + 1) := by
  have hstart : (geometry.room true t).start < u := by rw [geometry.common_start]; exact hu
  have hgC := geometry.constant_positive
  have hC0 : 0 < C0 := hgC.trans_le hC
  set f := P.referenceLog t u with hf
  have hf1 : 1 < f := geometry.reference_positive true t t u hstart
  have hlogf : Real.log f ≤ f := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hrate := (geometry.real_rate_bounds true t t u hstart).2
  have hlog0 := Real.log_nonneg hf1.le
  calc P.rate t u ≤ geometry.constant * f * (1 + Real.log f) ^ geometry.polylogPower := hrate
    _ ≤ C0 * (1 + f) * (1 + f) ^ Pp := by
        apply mul_le_mul (mul_le_mul hC (by linarith) (by linarith) hC0.le)
        · calc (1 + Real.log f) ^ geometry.polylogPower ≤ (1 + f) ^ geometry.polylogPower :=
                pow_le_pow_left₀ (by linarith) (by linarith) _
            _ ≤ (1 + f) ^ Pp := pow_le_pow_right₀ (by linarith) hpoly
        · positivity
        · positivity
    _ = C0 * (1 + f) ^ (Pp + 1) := by rw [pow_succ]; ring

/-- A large reference logarithm makes its join cost dominate any affine
function of it. -/
theorem exists_joinCost_ge_affine {m k : ℕ} {F : FlagSignature m k} (C0 : ℝ) (Pp : ℕ)
    (hC0 : 0 < C0) {jp : ℝ} (hjp : 0 < jp) (Dl L : ℝ) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ {P : FreePath F} (geometry : AngularGeometry P),
      geometry.constant ≤ C0 → geometry.polylogPower ≤ Pp → ∀ (t : Fin m) (u : ℝ),
      geometry.commonStart < u → T ≤ P.referenceLog t u →
      Dl * P.referenceLog t u + L ≤ jp * P.joinCost t u := by
  obtain ⟨T, hT1, hT⟩ := exists_exp_div_pow_ge_affine jp C0 Dl L (Pp + 1) hjp hC0
  refine ⟨T, hT1, ?_⟩
  intro P geometry hC hpoly t u hu hfT
  have hstart : (geometry.room true t).start < u := by rw [geometry.common_start]; exact hu
  have hΛ := geometry.rates_positive true t u hstart
  have hrate := rate_le_poly geometry hC hpoly t hu
  have hf := hT _ hfT
  have hpos : 0 < 1 + P.referenceLog t u := by linarith
  calc Dl * P.referenceLog t u + L ≤
      jp * Real.exp (P.referenceLog t u) / (C0 * (1 + P.referenceLog t u) ^ (Pp + 1)) := hf
    _ ≤ jp * Real.exp (P.referenceLog t u) / P.rate t u :=
        div_le_div_of_nonneg_left (by positivity) hΛ hrate
    _ = jp * P.joinCost t u := by
        simp only [FreePath.joinCost, FreePath.scale]; ring

/-- A dependent reference logarithm whose leading child is the outer index is
at most a fixed multiple of the outer scale plus the background bound. -/
theorem referenceLog_dependent_le_outer_scale (i : ι) {r : Fin m} {u : ℝ}
    (hu : (A.test i).geometry.commonStart < u) (hr : r ∉ Set.range F.freeNode)
    (hbefore : ∀ l, l < p → F.coefficient r l = 0)
    (horder : ∀ l, p ≤ l → (A.test i).path.referenceLog l u ≤ (A.test i).path.referenceLog p u) :
    (A.test i).path.referenceLog r u ≤
      (∑ l, |F.coefficient r l|) * (A.test i).path.scale p u + A.commonBound := by
  have hpath : (A.test i).path.start < u := (A.test i).geometry.path_start.trans_lt hu
  rw [(A.test i).path.dependent_agreement r u hpath hr]
  have hbg := controlled_referenceBackground_abs_le A i true p r hu
  have hterm : ∀ l, F.coefficient r l * Real.exp ((A.test i).path.referenceLog l u) ≤
      |F.coefficient r l| * (A.test i).path.scale p u := by
    intro l
    rcases lt_or_ge l p with hlp | hpl
    · rw [hbefore l hlp, zero_mul]; exact mul_nonneg (abs_nonneg _) (Real.exp_pos _).le
    · calc F.coefficient r l * Real.exp ((A.test i).path.referenceLog l u) ≤
          |F.coefficient r l| * Real.exp ((A.test i).path.referenceLog l u) :=
            mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le
        _ ≤ |F.coefficient r l| * (A.test i).path.scale p u :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (horder l hpl)) (abs_nonneg _)
  have hsum := Finset.sum_le_sum fun l (_ : l ∈ Finset.univ) => hterm l
  rw [← Finset.sum_mul] at hsum
  linarith [le_abs_self ((A.test i).path.referenceBackground u r)]

set_option maxHeartbeats 4000000 in
/-- Bounded-slope ratio for cutoff sources whose leading child is the outer
index, at any target whose barrier is at least the fringe expression
`e^{f_p} r₀/(1+r₀)` up to a fixed factor. The side buffer of the leading child
absorbs the target gap, which is polynomial in the outer logarithm.
Source: 03-separation.tex:574–616, 690–700. -/
theorem exists_bounded_cutoff_eq_ratio_core (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (B : CoupledProxyFamily G)
    (far : CoupledFarThreshold G) :
    ∀ ρ high compc : ℝ, 0 < ρ → 0 < high → 0 < compc →
      ∃ H : CoupledFarThreshold G,
        (∀ i u, H.threshold.Ready (A.test i).path u → far.threshold.Ready (A.test i).path u) ∧
        ∀ i (hp : 0 < p.val) a, (∃ sign, a ∈ coupledDomain (B.narrowing i).geometry sign p) →
          H.threshold.Ready (A.test i).path a.re →
          precedingSlope (A.test i).path p hp a.re ≤ high →
          (A.test i).path.scale p a.re * precedingSlope (A.test i).path p hp a.re /
              (1 + precedingSlope (A.test i).path p hp a.re) / compc ≤ B.x i a →
          ∀ sourceSign q z, z ∈ coupledDomain (B.narrowing i).geometry sourceSign p →
            ((G.packet i sourceSign).source q).value z ≠ 0 → ρ * B.x i a ≤ B.x i z →
            ∀ (rule : C.Cutoff) (r : Fin m) (hrj : r < (G.packet i sourceSign).sourceBand q)
            (hr : r ∉ Set.range F.freeNode)
            (hbefore : ∀ l, l < (G.packet i sourceSign).sourceBand q → F.coefficient r l = 0)
            (cosineNode : Option (Fin m))
            (hlater : ∀ l, cosineNode = some l → (G.packet i sourceSign).sourceBand q ≤ l),
            ((G.packet i sourceSign).source q).mechanism =
              .cutoff rule r hrj hr hbefore cosineNode hlater →
            0 < F.coefficient r p → (∀ l, l < p → F.coefficient r l = 0) →
            1 * Real.exp (precedingGap (A.test i).path p hp a.re) /
              precedingGapSpeed (A.test i).path p hp a.re * B.x i z ≤
                ((G.packet i sourceSign).source q).cost z := by
  intro ρ high compc hρ hhigh hcompc
  have hσ := G.sourcePrecision_positive
  have hC0 := A.commonBound_positive
  set C0 := A.commonBound with hC0def
  set D : ℝ := max 0 (Real.log (compc * B.comparison / ρ)) with hD
  have hD0 : 0 ≤ D := le_max_left _ _
  obtain ⟨δ, T, hδ, hT1, hcoeff, htail⟩ := exists_point_cutoff_log_constants Q
  obtain ⟨acoef, hacoefpos, hacoeff⟩ := exists_positive_coefficient_lower F.coefficient
  obtain ⟨K, hK, hsec⟩ := exists_secondary_reference_log_bound A
  set Cp := (R.taylorOrder + 2 : ℝ) * C0 with hCp
  set Pp := Q.polylogPower with hPp
  set Kp : ℝ := C0 ^ 2 * high * (2 + 2 * D + 2 * Real.log (1 + C0) + 1 +
    2 * (Pp + 1 : ℝ) * Real.log (2 * (Pp + 1 : ℝ))) ^ (Pp + 1) with hKp
  set Bc : ℝ := Cp + 1 + (Q.bufferPower : ℝ) * Real.log K - Real.log G.sourcePrecision +
    |Real.log B.comparison| + 1 with hBc
  obtain ⟨Tf, hTf1, hTf⟩ := exists_exp_div_pow_ge_poly_affine acoef (2 * (C0 + 1)) Kp
    (2 + (Q.bufferPower : ℝ)) Bc (Q.bufferPower + 5) (Pp + 1) hacoefpos (by positivity)
  obtain ⟨Lw, hLw0, hwindow⟩ := exists_bounded_window_level Q (D := D) (high := high)
    (T0 := T) (F0 := Tf) hD0 hhigh hT1
  obtain ⟨Ue, hUe⟩ := eventually_atTop.mp
    (A.geometry_error.tends_zero.eventually (gt_mem_nhds (show (0:ℝ) < min δ (1 / 2) by positivity)))
  obtain ⟨floor, hfloorBase, hfloor⟩ := exists_coupled_threshold_real_floor far
    (max Ue (Real.log C0) + 1)
  set level : ℝ := Lw + C0 + 1 with hlevel
  let H := enlargeCoupledFarThreshold floor level
  refine ⟨H, fun i u h => hfloorBase i u (raiseComparisonThreshold_ready_base h), ?_⟩
  intro i hp a ha hready hslope hxa sourceSign q z hz hnz hx rule r hrj hr hbefore cosineNode hlater
    hmech hpositive hchildbefore
  have hrFloor := raiseComparisonThreshold_ready_base hready
  have hgconst := A.geometry_bound i
  have hgC := (A.test i).geometry.constant_positive
  -- the target
  obtain ⟨asign, hasign⟩ := ha
  have hacommon := commonStart_lt_of_coupledDomain_mem (A.test i).geometry
    ((B.narrowing i).coupled_subset asign hasign)
  have hastart : (A.test i).path.start < a.re := (A.test i).geometry.path_start.trans_lt hacommon
  have hau : max Ue (Real.log C0) + 1 < a.re := hfloor i a.re hastart.le hrFloor
  have hfpa : level ≤ (A.test i).path.referenceLog p a.re := by
    obtain ⟨e, he, hexpr⟩ := A.logarithm_comparisons p
    have h := raiseComparisonThreshold_level hready he
    rw [hexpr] at h
    exact h
  have hgapa : ∀ (j l : Fin m), j < l →
      level ≤ (A.test i).path.referenceLog j a.re - (A.test i).path.referenceLog l a.re := by
    intro j l hjl
    obtain ⟨e, he, hexpr⟩ := A.gap_comparisons j l hjl
    have h := raiseComparisonThreshold_level hready he
    rw [hexpr] at h
    dsimp only [RateExpression.eval] at h
    linarith
  set qq := previousLevel p hp with hqq
  have hqqp : qq < p := by change p.val - 1 < p.val; omega
  set g0 := precedingGap (A.test i).path p hp a.re with hg0
  set g0' := precedingGapSpeed (A.test i).path p hp a.re with hg0'
  have hg0level : level ≤ g0 := hgapa qq p hqqp
  have hstarta : ((A.test i).geometry.room true qq).start < a.re := by
    rw [(A.test i).geometry.common_start]; exact hacommon
  have hg0'pos : 0 < g0' := by
    have := (A.test i).geometry.real_rate_order true qq qq p a.re hstarta hqqp
    change 0 < (A.test i).path.rate qq a.re - (A.test i).path.rate p a.re
    linarith
  have hg0'1 : 1 ≤ g0' := by
    have hlow := ((A.test i).geometry.real_gap_bounds true qq qq p a.re hstarta hqqp).1
    have : g0 / (A.test i).geometry.constant ≤ g0' := hlow
    have h2 : 1 ≤ g0 / (A.test i).geometry.constant := by
      rw [le_div_iff₀ hgC]; linarith
    linarith
  have hΛpa : 0 < (A.test i).path.rate p a.re := rate_pos_of_commonStart_lt _ p hacommon
  set r0 := precedingSlope (A.test i).path p hp a.re with hr0
  have hr0eq : r0 = g0' / (A.test i).path.rate p a.re := rfl
  have hr0pos : 0 < r0 := by rw [hr0eq]; exact div_pos hg0'pos hΛpa
  -- the source and the drop
  have hzfull : z ∈ B.domain i := ⟨sourceSign, hz⟩
  have hzo := (B.narrowing i).coupled_subset sourceSign hz
  have hzcommon := commonStart_lt_of_coupledDomain_mem (A.test i).geometry hzo
  have hxz : B.x i z ≤ B.comparison * (A.test i).path.scale p z.re :=
    B.barrier_bound i z (subset_closure hzfull)
  have hcompB := B.comparison_positive
  have hdrop : (A.test i).path.referenceLog p a.re - (A.test i).path.referenceLog p z.re ≤
      D + Real.log ((1 + r0) / r0) := by
    have h0 : ρ * ((A.test i).path.scale p a.re * r0 / (1 + r0) / compc) ≤
        B.comparison * (A.test i).path.scale p z.re := by
      have := mul_le_mul_of_nonneg_left hxa hρ.le
      linarith
    simp only [FreePath.scale] at h0
    have h1 : Real.exp ((A.test i).path.referenceLog p a.re) * (ρ * r0) ≤
        compc * B.comparison * (1 + r0) * Real.exp ((A.test i).path.referenceLog p z.re) := by
      have := mul_le_mul_of_nonneg_left h0 (by positivity : (0:ℝ) ≤ compc * (1 + r0))
      have heq : compc * (1 + r0) * (ρ * (Real.exp ((A.test i).path.referenceLog p a.re) * r0 /
          (1 + r0) / compc)) = Real.exp ((A.test i).path.referenceLog p a.re) * (ρ * r0) := by
        field_simp
      linarith
    have h2 : Real.exp ((A.test i).path.referenceLog p a.re - (A.test i).path.referenceLog p z.re) ≤
        compc * B.comparison * (1 + r0) / (ρ * r0) := by
      rw [Real.exp_sub, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
      linarith
    have h3 := (Real.le_log_iff_exp_le (by positivity)).mpr h2
    have heq : compc * B.comparison * (1 + r0) / (ρ * r0) =
        (compc * B.comparison / ρ) * ((1 + r0) / r0) := by field_simp
    rw [heq, Real.log_mul (by positivity) (by positivity)] at h3
    have := le_max_right 0 (Real.log (compc * B.comparison / ρ))
    linarith
  obtain ⟨_, hgapz, hfpz, _⟩ := hwindow i hp a.re z.re hacommon hzcommon (by linarith)
    (fun j l hjl => by linarith [hgapa j l hjl]) hslope hdrop
  -- point controls at the source
  have hzu : max Ue (Real.log C0) ≤ z.re := by linarith
  have herrz : (A.test i).geometry.error.value z.re ≤ min δ (1 / 2) :=
    ((A.geometry_error_bound i z.re ((A.test i).cut_lt_of_commonStart_lt hzcommon).le).trans (hUe z.re ((le_max_left _ _).trans hzu)).le)
  have hband := (G.packet i sourceSign).source_in_band q hnz
  have him : |z.im| ≤ 1 := abs_im_le_one_of_band hband ((le_max_right _ _).trans hzu)
  have horderz := antitone_referenceLog_of_adjacent (A.test i).path z.re
    (fun j hj => by
      have := hgapz j ⟨j.val + 1, hj⟩ (by change j.val < j.val + 1; omega)
      linarith)
  have hready_z := (B.far).packet_ready i z.re (B.ready i z hzfull)
  have hcost := point_cutoff_cost_ge Q hδ hcoeff htail hacoefpos hacoeff hK hsec hmech hpositive
    hchildbefore hzo hready_z hnz him herrz (fun l hcl => hgapz p l hcl) horderz
  -- the target gap is polynomial in the outer logarithm at the source
  set fp := (A.test i).path.referenceLog p z.re with hfpdef
  have hfp0 : 0 ≤ fp := by
    have := (A.test i).geometry.reference_positive true p p z.re
      (by rw [(A.test i).geometry.common_start]; exact hzcommon)
    linarith
  have hg0poly : g0 ≤ Kp * (1 + fp) ^ (Pp + 1) :=
    precedingGap_le_poly_of_drop (A.test i).geometry hp hgconst (Q.polylog_bound i) hhigh hD0
      hacommon hfp0 hg0'1 hslope hdrop
  have hscalar := hTf fp hfpz
  have hexpo : g0 + fp + Real.log B.comparison ≤ Real.log G.sourcePrecision +
      (acoef * (A.test i).path.scale p z.re /
          (2 * (A.commonBound + 1) * (1 + fp) ^ (Q.bufferPower + 5)) - Cp) - 1 -
      (Q.bufferPower : ℝ) * (fp + Real.log K) := by
    have hsc : (A.test i).path.scale p z.re = Real.exp fp := rfl
    rw [hsc]
    have habs := le_abs_self (Real.log B.comparison)
    have heq : acoef * Real.exp fp / (2 * (A.commonBound + 1) * (1 + fp) ^ (Q.bufferPower + 5)) =
        acoef * Real.exp fp / (2 * (C0 + 1) * (1 + fp) ^ (Q.bufferPower + 5)) := rfl
    rw [heq]
    linarith
  have hg0'inv : 1 * Real.exp g0 / g0' ≤ Real.exp g0 := by
    rw [one_mul, div_le_iff₀ hg0'pos]
    exact le_mul_of_one_le_right (Real.exp_pos _).le hg0'1
  calc 1 * Real.exp g0 / g0' * B.x i z ≤ Real.exp g0 * (B.comparison * Real.exp fp) :=
        mul_le_mul hg0'inv hxz (le_trans (mul_pos hρ (B.positive i a ⟨_, hasign⟩)).le hx)
          (Real.exp_pos _).le
    _ = Real.exp (g0 + fp + Real.log B.comparison) := by
        rw [Real.exp_add, Real.exp_add, Real.exp_log hcompB]; ring
    _ ≤ _ := (Real.exp_le_exp.mpr hexpo).trans hcost

set_option maxHeartbeats 8000000 in
/-- Large-slope ratio at central targets for cutoff sources whose leading
child is the outer index. The side weight leaves a fixed multiple of the
barrier in the log-cost; the barrier at the target is comparable with the
outer scale, which dominates the target gap through the leading dependency.
Source: 03-separation.tex:700–712. -/
theorem exists_large_slope_ratio_cutoff_eq_of_window (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (B : CoupledProxyFamily G)
    (far : CoupledFarThreshold G) :
    ∀ ρ : ℝ, 0 < ρ → ∃ M c : ℝ, 0 < M ∧ 0 < c ∧
      ∃ H : CoupledFarThreshold G,
        (∀ i u, H.threshold.Ready (A.test i).path u → far.threshold.Ready (A.test i).path u) ∧
        ∀ i (hp : 0 < p.val) a, a ∈ centralCoupledTargets B i →
          H.threshold.Ready (A.test i).path a.re →
          M ≤ precedingSlope (A.test i).path p hp a.re →
          ∀ sourceSign q z, z ∈ coupledDomain (B.narrowing i).geometry sourceSign p →
            ((G.packet i sourceSign).source q).value z ≠ 0 → ρ * B.x i a ≤ B.x i z →
            ∀ (rule : C.Cutoff) (r : Fin m) (hrj : r < (G.packet i sourceSign).sourceBand q)
            (hr : r ∉ Set.range F.freeNode)
            (hbefore : ∀ l, l < (G.packet i sourceSign).sourceBand q → F.coefficient r l = 0)
            (cosineNode : Option (Fin m))
            (hlater : ∀ l, cosineNode = some l → (G.packet i sourceSign).sourceBand q ≤ l),
            ((G.packet i sourceSign).source q).mechanism =
              .cutoff rule r hrj hr hbefore cosineNode hlater →
            ∀ child : Fin m, 0 < F.coefficient r child →
              (∀ l, l < child → F.coefficient r l = 0) → child = p →
            Real.exp (c * precedingGap (A.test i).path p hp a.re) * B.x i z ≤
              ((G.packet i sourceSign).source q).cost z := by
  intro ρ hρ
  have hσ := G.sourcePrecision_positive
  have hC0 := A.commonBound_positive
  set C0 := A.commonBound with hC0def
  set Pp := Q.polylogPower with hPpdef
  obtain ⟨farc, _, compc, hcompc, hcentral⟩ := exists_proxy_central_comparisons B
  set D : ℝ := max 0 (Real.log (compc * B.comparison / ρ)) with hD
  have hD0 : 0 ≤ D := le_max_left _ _
  have hC0D : 0 ≤ C0 * D := mul_nonneg hC0.le hD0
  set W' : ℝ := |B.sideWeight| with hW'
  have hW'0 : 0 ≤ W' := abs_nonneg _
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  set δt : ℝ := 1 / (2 * (|Q.sideWeight| * (m : ℝ) + 1)) with hδt
  have hδtpos : 0 < δt := by positivity
  have hδsmall : |Q.sideWeight| * (m : ℝ) * δt ≤ 1 / 2 := by
    rw [hδt, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    have : 0 ≤ |Q.sideWeight| * (m : ℝ) := by positivity
    nlinarith
  obtain ⟨T, hT1, htail⟩ := exists_point_tail_level Q hδtpos
  obtain ⟨acoef, hacoefpos, hacoeff⟩ := exists_positive_coefficient_lower F.coefficient
  obtain ⟨K, hK, hsec⟩ := exists_secondary_reference_log_bound A
  obtain ⟨Dadj, hDadj, hadj⟩ := exists_adjacent_later_scale_unit G
  obtain ⟨Tj, hTj1, hjoin⟩ := exists_joinCost_ge_affine (F := F) C0 Pp hC0
    G.bounds.joinPrecision_positive Dadj |Real.log G.bounds.constant|
  set N : ℕ := Pp + 2 with hN
  set Cp := (R.taylorOrder + 2 : ℝ) * C0 with hCp
  have hCp0 : 0 ≤ Cp := by positivity
  set E0 : ℝ := (1 + W' * (m : ℝ)) * 2 with hE0
  have hE00 : 0 ≤ E0 := by positivity
  set Sall : ℝ := ∑ r, ∑ l, |F.coefficient r l| with hSall
  have hSall0 : 0 ≤ Sall := Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun l _ => abs_nonneg _
  set c : ℝ := acoef * ρ / (4 * compc * (Sall + 1)) with hc
  have hcpos : 0 < c := by positivity
  set Bc : ℝ := Cp + 1 + (Q.bufferPower : ℝ) * Real.log K - Real.log G.sourcePrecision +
    |Real.log B.comparison| + 1 with hBc
  obtain ⟨Tf, hTf1, hTf⟩ := exists_exp_div_pow_ge_affine acoef (4 * (C0 + 1))
    (1 + (Q.bufferPower : ℝ)) Bc (Q.bufferPower + 5) hacoefpos (by positivity)
  set LT : ℝ := 1 + Real.log T with hLT
  have hLT1 : 1 ≤ LT := by have := Real.log_nonneg hT1; linarith
  obtain ⟨Ue, hUe⟩ := eventually_atTop.mp
    (A.geometry_error.tends_zero.eventually (gt_mem_nhds (show (0:ℝ) < min δt (1 / 2) by positivity)))
  obtain ⟨Ub, hUb⟩ := eventually_atTop.mp (B.error.tends_zero.eventually (gt_mem_nhds one_pos))
  obtain ⟨floor, hfloorBase, hfloor⟩ := exists_coupled_threshold_real_floor
    (combineCoupledFarThreshold far farc) (max (max Ue Ub) (Real.log C0) + 1)
  set fLevel : ℝ := D + C0 * D + 1 + 2 * ((N : ℝ) - 1) * C0 ^ 2 * D * LT ^ (N - 1) +
    Tf + Tj + 6 with hfLevel
  set gLevel : ℝ := Real.exp (2 * LT) + T + 1 with hgLevel
  set Xc : ℝ := (4 * c * C0 / acoef + 2 * E0) * compc / ρ + 1 with hXc
  have hXcpos : 0 < Xc := by positivity
  set level : ℝ := fLevel + gLevel + |Real.log Xc| with hlevel
  have hN1 : 1 ≤ N := by omega
  have hNreal : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hfLevel0 : D + C0 * D + 1 + Tf + Tj + 6 ≤ fLevel := by
    have : 0 ≤ 2 * ((N : ℝ) - 1) * C0 ^ 2 * D * LT ^ (N - 1) := by
      have : 0 ≤ (N : ℝ) - 1 := by linarith
      positivity
    linarith
  have hexpLT : 0 ≤ Real.exp (2 * LT) := (Real.exp_pos _).le
  have hgLevel0 : 0 ≤ gLevel := by positivity
  have habsX := abs_nonneg (Real.log Xc)
  let H := enlargeCoupledFarThreshold floor level
  refine ⟨1, c, one_pos, hcpos, H, fun i u h => (combineCoupledFarThreshold_ready
    (hfloorBase i u (raiseComparisonThreshold_ready_base h))).1, ?_⟩
  intro i hp a hacentral hready _ sourceSign q z hz hnz hx rule r hrj hr hbefore cosineNode hlater
    hmech child hpositive hchildbefore hchildp
  rw [hchildp] at hpositive hchildbefore
  have hrFloor := raiseComparisonThreshold_ready_base hready
  have hrBase := combineCoupledFarThreshold_ready (hfloorBase i _ hrFloor)
  have hgconst := A.geometry_bound i
  have hgC := (A.test i).geometry.constant_positive
  -- the target
  obtain ⟨asign, hasign⟩ := hacentral.1
  have hacommon := commonStart_lt_of_coupledDomain_mem (A.test i).geometry
    ((B.narrowing i).coupled_subset asign hasign)
  have hastart : (A.test i).path.start < a.re := (A.test i).geometry.path_start.trans_lt hacommon
  have hau : max (max Ue Ub) (Real.log C0) + 1 < a.re := hfloor i a.re hastart.le hrFloor
  have hxa := (hcentral i a hacentral hrBase.2).1
  have hfpa : level ≤ (A.test i).path.referenceLog p a.re := by
    obtain ⟨e, he, hexpr⟩ := A.logarithm_comparisons p
    have h := raiseComparisonThreshold_level hready he
    rw [hexpr] at h
    exact h
  have hgapa : ∀ (j l : Fin m), j < l →
      level ≤ (A.test i).path.referenceLog j a.re - (A.test i).path.referenceLog l a.re := by
    intro j l hjl
    obtain ⟨e, he, hexpr⟩ := A.gap_comparisons j l hjl
    have h := raiseComparisonThreshold_level hready he
    rw [hexpr] at h
    dsimp only [RateExpression.eval] at h
    linarith
  have hlevel_pos : 0 < level := by linarith
  have hposa : ∀ (j : Fin m) (hj : j.val + 1 < m),
      0 < (A.test i).path.referenceLog j a.re - (A.test i).path.referenceLog ⟨j.val + 1, hj⟩ a.re :=
    fun j hj => hlevel_pos.trans_le (hgapa j ⟨j.val + 1, hj⟩ (by change j.val < j.val + 1; omega))
  have hordera := antitone_referenceLog_of_adjacent (A.test i).path a.re
    (fun j hj => by linarith [hposa j hj])
  -- the source and the drop of the outer logarithm
  have hzfull : z ∈ B.domain i := ⟨sourceSign, hz⟩
  have hzo := (B.narrowing i).coupled_subset sourceSign hz
  have hzcommon := commonStart_lt_of_coupledDomain_mem (A.test i).geometry hzo
  have hxz : B.x i z ≤ B.comparison * (A.test i).path.scale p z.re :=
    B.barrier_bound i z (subset_closure hzfull)
  have hcompB := B.comparison_positive
  have hdrop : (A.test i).path.referenceLog p a.re - (A.test i).path.referenceLog p z.re ≤ D := by
    have h0 : ρ * ((A.test i).path.scale p a.re / compc) ≤
        B.comparison * (A.test i).path.scale p z.re := by
      have := mul_le_mul_of_nonneg_left hxa hρ.le
      linarith
    have h1 : ρ * (A.test i).path.scale p a.re ≤
        compc * (B.comparison * (A.test i).path.scale p z.re) := by
      have := mul_le_mul_of_nonneg_left h0 hcompc.le
      calc ρ * (A.test i).path.scale p a.re =
          compc * (ρ * ((A.test i).path.scale p a.re / compc)) := by field_simp
        _ ≤ _ := this
    have h2 : Real.exp ((A.test i).path.referenceLog p a.re - (A.test i).path.referenceLog p z.re) ≤
        compc * B.comparison / ρ := by
      rw [Real.exp_sub, div_le_div_iff₀ (Real.exp_pos _) hρ]
      simp only [FreePath.scale] at h1
      linarith
    exact ((Real.le_log_iff_exp_le (by positivity)).mpr h2).trans (le_max_right _ _)
  set fpa := (A.test i).path.referenceLog p a.re with hfpadef
  set fp := (A.test i).path.referenceLog p z.re with hfpdef
  have hfpz : fLevel - D ≤ fp := by linarith
  have hwindowfp : (A.test i).geometry.constant * D + 1 ≤ fp := by
    have h3 : (A.test i).geometry.constant * D ≤ C0 * D := mul_le_mul_of_nonneg_right hgconst hD0
    linarith
  obtain ⟨hzwin, hposz, hgz⟩ := source_window (A.test i).geometry hp hD0 hacommon hzcommon
    hposa hdrop hwindowfp
  -- point controls at the source
  have hzu : max (max Ue Ub) (Real.log C0) ≤ z.re := by linarith
  have herrz : (A.test i).geometry.error.value z.re ≤ min δt (1 / 2) :=
    ((A.geometry_error_bound i z.re ((A.test i).cut_lt_of_commonStart_lt hzcommon).le).trans
      (hUe z.re ((le_max_left _ _).trans ((le_max_left _ _).trans hzu))).le)
  have herrz1 : (A.test i).geometry.error.value z.re ≤ 1 :=
    herrz.trans ((min_le_right _ _).trans (by norm_num))
  have herrBz : B.error.value z.re ≤ 1 :=
    (hUb z.re ((le_max_right _ _).trans ((le_max_left _ _).trans hzu))).le
  have hband := (G.packet i sourceSign).source_in_band q hnz
  have him : |z.im| ≤ 1 := abs_im_le_one_of_band hband ((le_max_right _ _).trans hzu)
  have horderz := antitone_referenceLog_of_adjacent (A.test i).path z.re
    (fun j hj => by linarith [hposz j hj])
  have hready_z := (B.far).packet_ready i z.re (B.ready i z hzfull)
  -- the later gaps of the outer index stay large
  have hgaps : ∀ l, p < l →
      T ≤ (A.test i).path.referenceLog p z.re - (A.test i).path.referenceLog l z.re := by
    intro l hcl
    have hga := hgapa p l hcl
    have hTle : T ≤ level := by linarith
    rcases le_or_gt a.re z.re with hfwd | hbwd
    · rcases eq_or_lt_of_le hfwd with h | h
      · rw [← h]; linarith
      · have := (gap_strictMonoOn (A.test i).geometry hcl) hacommon (hacommon.trans h) h
        simp only at this
        linarith
    · apply gap_ge_of_window (A.test i).geometry hcl N
        ((Q.polylog_bound i).trans (by omega)) hN1 hzcommon hbwd.le hT1 _ (by linarith)
      have hfz : 0 < fp := by linarith
      have hwin : a.re - z.re ≤ (A.test i).geometry.constant * D / fp := by
        have h := referenceLog_sub_ge (A.test i).geometry p hzcommon hbwd.le
        rw [le_div_iff₀ hfz]
        have h2 : fp / (A.test i).geometry.constant * (a.re - z.re) ≤ D := by linarith
        rw [div_mul_eq_mul_div, div_le_iff₀ hgC] at h2
        linarith
      have hgaplog : 2 * LT ≤ 1 + Real.log ((A.test i).path.referenceLog p a.re -
          (A.test i).path.referenceLog l a.re) := by
        have hge : Real.exp (2 * LT) ≤ (A.test i).path.referenceLog p a.re -
            (A.test i).path.referenceLog l a.re := by linarith
        have := Real.log_le_log (Real.exp_pos _) hge
        rw [Real.log_exp] at this
        linarith
      set Lg := 1 + Real.log ((A.test i).path.referenceLog p a.re -
          (A.test i).path.referenceLog l a.re) with hLg
      have hLgpos : 0 < Lg := by linarith
      have hpowLg : 2 * LT ^ (N - 1) ≤ Lg ^ (N - 1) := by
        have h1 : (2 * LT) ^ (N - 1) ≤ Lg ^ (N - 1) := pow_le_pow_left₀ (by linarith) hgaplog _
        have h2 : 2 * LT ^ (N - 1) ≤ (2 * LT) ^ (N - 1) := by
          rw [mul_pow]
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have : 1 ≤ N - 1 := by omega
          calc (2:ℝ) = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ (N - 1) := pow_le_pow_right₀ (by norm_num) this
        linarith
      have hLTpow : 0 < LT ^ (N - 1) := by positivity
      have hterm1 : 1 / Lg ^ (N - 1) ≤ 1 / (2 * LT ^ (N - 1)) :=
        one_div_le_one_div_of_le (by positivity) hpowLg
      have hterm2 : ((N : ℝ) - 1) * (A.test i).geometry.constant * (a.re - z.re) <
          1 / (2 * LT ^ (N - 1)) := by
        have hN0 : 0 ≤ (N : ℝ) - 1 := by linarith
        have h1 : ((N : ℝ) - 1) * (A.test i).geometry.constant * (a.re - z.re) ≤
            ((N : ℝ) - 1) * C0 * (C0 * D / fp) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hgconst hN0) _ (by linarith)
            (mul_nonneg hN0 hC0.le)
          exact hwin.trans (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right hgconst hD0) hfz.le)
        have h2 : ((N : ℝ) - 1) * C0 * (C0 * D / fp) < 1 / (2 * LT ^ (N - 1)) := by
          rw [lt_div_iff₀ (by positivity)]
          have heq : ((N : ℝ) - 1) * C0 * (C0 * D / fp) * (2 * LT ^ (N - 1)) =
              (2 * ((N : ℝ) - 1) * C0 ^ 2 * D * LT ^ (N - 1)) / fp := by field_simp
          rw [heq, div_lt_one hfz]
          linarith
        linarith
      have hsplit : 1 / LT ^ (N - 1) = 1 / (2 * LT ^ (N - 1)) + 1 / (2 * LT ^ (N - 1)) := by
        field_simp; ring
      change 1 / Lg ^ (N - 1) + ((N : ℝ) - 1) * (A.test i).geometry.constant * (a.re - z.re) <
        1 / (1 + Real.log T) ^ (N - 1)
      rw [← hLT, hsplit]
      linarith
  -- the source band, its side expression and the three comparisons
  set j := (G.packet i sourceSign).sourceBand q with hjdef
  have hjp : j ≤ p := (G.packet i sourceSign).sourceBand_le q
  have hj0 : 0 < j.val := by have : r.val < j.val := hrj; omega
  have hrp : r < p := lt_of_lt_of_le hrj hjp
  have hstop : j < p → signedHeight sourceSign z <
      ((A.test i).geometry.room sourceSign j).good z.re +
        ((A.test i).geometry.room sourceSign j).collarWidth z.re :=
    fun hj => Q.source_owned i sourceSign q z hj hzo hnz
  have hside := (activeSource_below_own_side Q hzo hnz).le
  set S := (((A.test i).geometry.determination sourceSign j).scale p z).re -
    (A.test i).geometry.sideWeight * ∑ l ∈ Finset.univ.filter (p < ·),
      (((A.test i).geometry.determination sourceSign j).scale l z).re with hSdef
  have hdep := dependent_log_ge_outer_side_expression Q hband hjp him hr hrp hpositive hchildbefore
  have hΔ : ∀ (l : Fin m), p ≤ l → ∀ (t : Fin m) (ht : t < p),
      z ∈ ((A.test i).geometry.room sourceSign t).collar →
      ‖((A.test i).geometry.determination sourceSign
          ⟨t.val + 1, Nat.lt_of_le_of_lt (Nat.succ_le_of_lt ht) p.isLt⟩).scale l z -
        ((A.test i).geometry.determination sourceSign t).scale l z‖ ≤ 1 := by
    intro l hpl t ht hcol
    have hft : fp ≤ (A.test i).path.referenceLog t z.re := horderz ht.le
    have hjc := hjoin (A.test i).geometry hgconst (Q.polylog_bound i) t z.re hzcommon (by linarith)
    exact hadj i sourceSign t ht l hpl z hcol hready_z horderz herrz1
      (by nlinarith [mul_le_mul_of_nonneg_left hft hDadj.le])
  have hbar := proxy_barrier_le_own_side_expression B hjp hz hband hstop herrz1 herrBz
    (by linarith) zero_le_one hΔ
  have hbuf := outer_side_expression_ge_buffer Q htail hδtpos.le hδsmall hjp hj0 hband hside hstop
    herrz hgaps
  have hcost := cutoff_cost_ge_of_log_lower Q hK hsec hmech hchildbefore hready_z hnz herrz1
    horderz hdep
  -- arithmetic
  set ap := F.coefficient r p with hapdef
  have hap : acoef ≤ ap := hacoeff r p hpositive
  set buf := (A.test i).path.scale p z.re /
    (2 * (A.commonBound + 1) * (1 + fp) ^ (Q.bufferPower + 5)) with hbufdef
  have hbufpos : 0 < buf := by
    have : 0 < 1 + fp := by linarith
    exact div_pos (Real.exp_pos _) (by positivity)
  have hS : buf ≤ S := hbuf
  have hxS : B.x i z ≤ S + E0 := by
    have hB := hbar
    have h1 : (1 + |B.sideWeight| * (m : ℝ)) * (B.error.value z.re + 1) ≤ E0 := by
      rw [hE0]
      apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have hxa0 : 0 < B.x i a := B.positive i a hacentral.1
  have hxzpos : 0 < B.x i z := lt_of_lt_of_le (mul_pos hρ hxa0) hx
  -- the outer scale at the target dominates the gap
  have hexpfpa : Xc ≤ Real.exp fpa := by
    have h1 : Real.log Xc ≤ fpa := by linarith [le_abs_self (Real.log Xc)]
    calc Xc = Real.exp (Real.log Xc) := (Real.exp_log hXcpos).symm
      _ ≤ Real.exp fpa := Real.exp_le_exp.mpr h1
  set qq := previousLevel p hp with hqq
  have hrqq : r ≤ qq := by change r.val ≤ p.val - 1; have : r.val < p.val := hrp; omega
  set g0 := precedingGap (A.test i).path p hp a.re with hg0
  have hfpa0 : 0 ≤ fpa := by linarith
  have hg0le : g0 ≤ Sall * Real.exp fpa + C0 := by
    have h1 : g0 ≤ (A.test i).path.referenceLog qq a.re := by
      change (A.test i).path.referenceLog qq a.re - fpa ≤ _; linarith
    have h2 : (A.test i).path.referenceLog qq a.re ≤ (A.test i).path.referenceLog r a.re :=
      hordera hrqq
    have h3 := referenceLog_dependent_le_outer_scale i hacommon hr hchildbefore
      (fun l hpl => hordera hpl)
    have h4 : ∑ l, |F.coefficient r l| ≤ Sall :=
      Finset.single_le_sum (f := fun r => ∑ l, |F.coefficient r l|)
        (fun r _ => Finset.sum_nonneg fun l _ => abs_nonneg _) (Finset.mem_univ r)
    have h5 : (∑ l, |F.coefficient r l|) * (A.test i).path.scale p a.re ≤
        Sall * Real.exp fpa := mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le
    linarith
  have hxzlower : ρ * (Real.exp fpa / compc) ≤ B.x i z :=
    (mul_le_mul_of_nonneg_left hxa hρ.le).trans hx
  have hcg0 : c * g0 ≤ acoef / 4 * B.x i z + c * C0 := by
    have h1 : c * g0 ≤ c * (Sall + 1) * Real.exp fpa + c * C0 := by
      have := mul_le_mul_of_nonneg_left hg0le hcpos.le
      nlinarith [Real.exp_pos fpa]
    have h2 : c * (Sall + 1) * Real.exp fpa = acoef / 4 * (ρ * (Real.exp fpa / compc)) := by
      rw [hc]; field_simp; try ring
    have h3 := mul_le_mul_of_nonneg_left hxzlower (show 0 ≤ acoef / 4 by positivity)
    linarith
  have hxlarge : 4 * c * C0 / acoef + 2 * E0 ≤ B.x i z := by
    have h1 : (4 * c * C0 / acoef + 2 * E0) * compc / ρ ≤ Real.exp fpa := by linarith
    have h2 : 4 * c * C0 / acoef + 2 * E0 ≤ ρ * (Real.exp fpa / compc) := by
      have h1' := (div_le_iff₀ hρ).mp h1
      have heq : ρ * (Real.exp fpa / compc) = Real.exp fpa * ρ / compc := by ring
      rw [heq, le_div_iff₀ hcompc]
      linarith
    linarith
  have hcC : c * C0 + acoef / 2 * E0 ≤ acoef / 4 * B.x i z := by
    have := mul_le_mul_of_nonneg_left hxlarge (show 0 ≤ acoef / 4 by positivity)
    have heq : acoef / 4 * (4 * c * C0 / acoef + 2 * E0) = c * C0 + acoef / 2 * E0 := by
      field_simp; ring
    linarith
  have hapS : acoef / 2 * (B.x i z - E0) + acoef / 2 * buf ≤ ap * S := by
    have h1 : acoef * S ≤ ap * S := mul_le_mul_of_nonneg_right hap (hbufpos.le.trans hS)
    nlinarith
  have hbufbig : (1 + (Q.bufferPower : ℝ)) * fp + Bc ≤ acoef / 2 * buf := by
    have := hTf fp (by linarith)
    have heq1 : acoef / 2 * buf =
        acoef / 2 * (Real.exp fp / (2 * (C0 + 1) * (1 + fp) ^ (Q.bufferPower + 5))) := rfl
    have heq2 : acoef / 2 * (Real.exp fp / (2 * (C0 + 1) * (1 + fp) ^ (Q.bufferPower + 5))) =
        acoef * Real.exp fp / (4 * (C0 + 1) * (1 + fp) ^ (Q.bufferPower + 5)) := by
      rw [show (4 : ℝ) * (C0 + 1) * (1 + fp) ^ (Q.bufferPower + 5) =
        2 * (2 * (C0 + 1) * (1 + fp) ^ (Q.bufferPower + 5)) by ring]
      generalize 2 * (C0 + 1) * (1 + fp) ^ (Q.bufferPower + 5) = X
      ring
    linarith
  have hlogx : Real.log (B.x i z) ≤ fp + Real.log B.comparison := by
    have h1 := Real.log_le_log hxzpos hxz
    simp only [FreePath.scale] at h1
    rw [Real.log_mul hcompB.ne' (Real.exp_pos _).ne'] at h1
    simp only [FreePath.scale, Real.log_exp] at h1
    linarith
  have hexpo : c * g0 + Real.log (B.x i z) ≤ Real.log G.sourcePrecision + (ap * S - Cp) - 1 -
      (Q.bufferPower : ℝ) * (fp + Real.log K) := by
    have habs := le_abs_self (Real.log B.comparison)
    rw [hBc] at hbufbig
    nlinarith
  calc Real.exp (c * g0) * B.x i z = Real.exp (c * g0 + Real.log (B.x i z)) := by
        rw [Real.exp_add, Real.exp_log hxzpos]
    _ ≤ _ := (Real.exp_le_exp.mpr hexpo).trans hcost

end Hilbert16.Separation

#print axioms Hilbert16.Separation.cutoff_cost_ge_of_log_lower
#print axioms Hilbert16.Separation.exists_exp_div_pow_ge_poly_affine
#print axioms Hilbert16.Separation.precedingGap_le_poly_of_drop
#print axioms Hilbert16.Separation.exists_bounded_cutoff_eq_ratio_core
#print axioms Hilbert16.Separation.referenceLog_dependent_le_outer_scale
#print axioms Hilbert16.Separation.exists_joinCost_ge_affine
#print axioms Hilbert16.Separation.exists_large_slope_ratio_cutoff_eq_of_window
