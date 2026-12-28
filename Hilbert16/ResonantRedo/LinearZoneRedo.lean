import Hilbert16.Blueprint.Subdivision.Covers.Regular
import Hilbert16.Blueprint.Subdivision.Covers.Regular2
import Hilbert16.Blueprint.Subdivision.Covers.RootStateRoom
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.DefinableArithmetic
import Hilbert16.Preparation.Statements
import Hilbert16.ResonantRedo.AnnulusTolerance
import Hilbert16.ResonantRedo.ExponentMargins
import Hilbert16.ResonantRedo.LinearAnnulusChoice
import Hilbert16.ResonantRedo.RateMargins
import Hilbert16.ResonantRedo.RegularLaterFrame
import Hilbert16.ResonantRedo.RegularRedo
import Hilbert16.ResonantRedo.SwapAnnulus
import Hilbert16.ScalarSubdivision.BoxRecursion
import Hilbert16.ScalarSubdivision.CoverAssembly
import Hilbert16.ScalarSubdivision.DefinablePowers
import Hilbert16.ScalarSubdivision.DefinableTuples
import Hilbert16.ScalarSubdivision.ResonanceMargins
/-! # The one redo on the linear zones of a prepared pole-band piece

A linear zero-time annulus in the chart of a prepared pole-band piece `W`
has amplitude `A₀` depending only on the parameters. Where `|A₀|` is large,
clock and state are exchanged: the new amplitude is `1 / A₀` and every new
generator with nonzero time exponent keeps half its state exponent as rate
margin. Where `|A₀|` is bounded, the annulus is kept far from the nonzero
generator resonances, and near a resonance it is weighted once and
subdivided by the weighted subdivisions of `W`, fixed before the tolerance.
Source: 09-subdivision.tex:597–650.
-/

noncomputable section

namespace Hilbert16.ResonantRedo

open Set
open Hilbert16.Blueprint
open Hilbert16.ScalarSubdivision

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- A linear zero-time annulus with region-definable data on a subpiece of `W`
in the chart of `W`, with profile exponents in `L`; its factor also has a small
logarithmic clock derivative. Source: 09-subdivision.tex:233–269,556–558. -/
def LinearZone (W : ScalarIdentityPiece A) (L : Set (ℚ × ℚ)) (Q : ScalarIdentityPiece A)
    (η : ℝ) : Prop :=
  ∃ N : AnnulusForm Q η, N.statePower = 1 ∧ N.clockPower = 0 ∧
    (∀ k, Preparation.GloballySubanalyticOn Q.region
      (fun x => N.factor.ordinary (fun i => x (Fin.castAdd 2 i)) k)) ∧
    (∀ j, Preparation.GloballySubanalyticOn Q.region
      (fun x => N.profiles.coefficient j (fun i => x (Fin.castAdd 2 i)))) ∧
    (∀ j, (N.profiles.clockPower j, N.profiles.statePower j) ∈ L) ∧
    (∀ x ∈ Q.region,
      let p := fun i : Fin a => x (Fin.castAdd 2 i)
      let X := N.profiles.value p (Q.coordinate x).1 (Q.coordinate x).2
      |∑ j, (N.profiles.clockPower j : ℝ) * X j *
        fderiv ℝ (fun Y => N.factor.value p Y 0) X (Pi.single j 1)| < η) ∧
    Q.region ⊆ W.region ∧ Q.coordinate = W.coordinate ∧ Q.scalar = W.scalar

/-- A regular terminal box at a tolerance is one at every larger tolerance.
Source: 09-subdivision.tex:384–401. -/
theorem regularBox_weaken {Q : ScalarIdentityPiece A} {η η' : ℝ}
    (h : ∃ B : TerminalBoxForm Q η, B.Regular) (hη : η ≤ η') :
    ∃ B : TerminalBoxForm Q η', B.Regular := by
  obtain ⟨B, hord, hcoef, halt⟩ := h
  let B' : TerminalBoxForm Q η' :=
    { profiles := B.profiles
      pure_time := B.pure_time
      factor := B.factor
      amplitude := B.amplitude
      amplitude_positive := B.amplitude_positive
      clockPower := B.clockPower
      profile_small := fun x hx j => lt_of_lt_of_le (B.profile_small x hx j) hη
      room := B.room
      identity := B.identity
      alternative := by
        rcases B.alternative with hnozero | ⟨root, c, hc, hroot, hroom⟩
        · exact Or.inl hnozero
        · refine Or.inr ⟨root, c, hc, fun x hx => ?_, hroom⟩
          obtain ⟨h1, h2, h3, h4, h5⟩ := hroot x hx
          exact ⟨h1, h2, lt_of_lt_of_le h3 hη, h4, h5⟩ }
  refine ⟨B', hord, hcoef, ?_⟩
  rcases halt with hnozero | ⟨root, c, hc, hroot, hprof, hroom, hsub⟩
  · exact Or.inl hnozero
  · refine Or.inr ⟨root, c, hc, fun x hx => ?_, hprof, hroom, hsub⟩
    obtain ⟨h1, h2, h3, h4, h5⟩ := hroot x hx
    exact ⟨h1, h2, lt_of_lt_of_le h3 hη, h4, h5⟩

/-- A regular alternative at a tolerance is one at every larger tolerance.
Source: 09-subdivision.tex:384–401. -/
theorem RegularPieceForm.weaken {Q : ScalarIdentityPiece A} {η η' δ B : ℝ}
    (h : RegularPieceForm Q η δ B) (hη : η ≤ η') : RegularPieceForm Q η' δ B := by
  rcases h with hz | ⟨N, hN, hat⟩ | ⟨N, hN, hat, hlin⟩
  · exact Or.inl hz
  · obtain ⟨B', hB'⟩ := regularBox_weaken ⟨N, hN⟩ hη
    exact Or.inr (Or.inl ⟨B', hB', hat⟩)
  · exact Or.inr (Or.inr ⟨AnnulusForm.weaken N hη, hN, hat, hlin⟩)

/-- A finite sum of nonnegative terms bounds each term. -/
private theorem le_sum_abs_of_mem {ι : Type*} (s : Finset ι) (f : ι → ℝ) {i : ι} (hi : i ∈ s) :
    |f i| ≤ ∑ j ∈ s, |f j| :=
  Finset.single_le_sum (f := fun j => |f j|) (fun _ _ => abs_nonneg _) hi

/-- The one redo on the linear zones of a prepared pole-band piece `W` whose
weighted pieces subdivide regularly before the tolerance. The rate margin, the
amplitude bound and the tolerance ceiling are fixed first; every linear zone at
a quarter of a smaller tolerance then subdivides into regular alternatives with
that margin and bound: large amplitudes exchange clock and state; bounded ones
are kept far from the nonzero generator resonances and weighted once near them.
Source: 09-subdivision.tex:597–650. -/
theorem linearZone_subdivision (W : ScalarIdentityPiece A) {L : Set (ℚ × ℚ)} (hL : L.Finite)
    (hW : ParentWeightedSubdivisions W) (hWat : W.HasLiteralChartAtlas) :
    ∃ δ K η₁ : ℝ, 0 < δ ∧ 0 ≤ K ∧ 0 < η₁ ∧ ∀ η : ℝ, 0 < η → η ≤ η₁ →
      ∀ Q : ScalarIdentityPiece A, LinearZone W L Q (η / 4) →
        ∃ D : ScalarPieceSubdivision Q, ∀ l, RegularPieceForm (D.piece l) η δ K := by
  classical
  set Lf : Finset (ℚ × ℚ) := hL.toFinset with hLf
  have hmemL : ∀ q, q ∈ L ↔ q ∈ Lf := fun q => (Set.Finite.mem_toFinset hL).symm
  have hW' : ∀ α : ℚ, ∃ (L : Finset (ℚ × ℚ)) (η₀ : ℝ), 0 < η₀ ∧ η₀ ≤ 1 / 2 ∧ (α ≠ 0 →
      ∀ (W' : ScalarIdentityPiece A), W'.region ⊆ W.region →
        (∀ x ∈ W'.region, W'.coordinate x =
          ((W.coordinate x).1, (W.coordinate x).2 / Real.rpow (W.coordinate x).1 (α : ℝ))) →
        (∀ p τ U, 0 < τ → W'.scalar p (τ, U) =
          W.scalar p (τ, Real.rpow τ (α : ℝ) * U) / Real.rpow τ (α : ℝ) - (α : ℝ) * U) →
        W'.HasLiteralChartAtlas →
        ∀ η : ℝ, 0 < η → η ≤ η₀ →
          ∃ D : ScalarPieceSubdivision W', ∀ k, WeightedChildForm W' (D.piece k) L η |(α : ℝ)|) := by
    intro α
    by_cases h : α = 0
    · exact ⟨∅, 1 / 2, by norm_num, le_rfl, fun hα => absurd h hα⟩
    · obtain ⟨L, η₀, h1, h2, h3⟩ := hW α h
      exact ⟨L, η₀, h1, h2, fun _ => h3⟩
  choose Lw ηw hηw hηw2 hWsub using hW'
  let αq : ℚ × ℚ → ℚ := fun q => -q.1 / q.2
  -- small-slope thresholds of the weighted exponent lists
  have hsl : ∀ q : Lf, ∃ c m : ℝ, 0 < c ∧ 0 < m ∧ ∀ t : ℝ, |t| < c →
      ∀ q' ∈ Lw (αq q), q'.1 ≠ 0 → m ≤ |(q'.1 : ℝ) + (q'.2 : ℝ) * t| :=
    fun q => exists_exponentSet_smallSlope_margin (Lw (αq q))
  choose cq mq hcq hmq hcm using hsl
  obtain ⟨c, hc, hcle⟩ := finite_positive_floor cq hcq
  obtain ⟨m, hm, hmle⟩ := finite_positive_floor mq hmq
  obtain ⟨ηwm, hηwm, hηwle⟩ := finite_positive_floor (fun q : Lf => ηw (αq q)) (fun q => hηw _)
  have hw : 0 < c / 32 := by positivity
  obtain ⟨mfar, hmfar, hfar⟩ := exists_exponentSet_far_margin Lf hw
  -- margin of exchanged generators
  obtain ⟨δs, hδs, hδsle⟩ := finite_positive_floor
    (fun q : Lf => if (q : ℚ × ℚ).2 = 0 then (1 : ℝ) else |((q : ℚ × ℚ).2 : ℝ)| / 2)
    (fun q => by
      split_ifs with h
      · exact one_pos
      · exact div_pos (abs_pos.mpr (by exact_mod_cast h)) two_pos)
  -- the amplitude split
  let K0 : ℝ := 2 + ∑ q ∈ Lf, 4 * |(q.1 : ℝ)| / |(q.2 : ℝ)|
  have hK0nn : 0 ≤ ∑ q ∈ Lf, 4 * |(q.1 : ℝ)| / |(q.2 : ℝ)| :=
    Finset.sum_nonneg fun q _ => by positivity
  have hK02 : 2 ≤ K0 := by simp only [K0]; linarith
  have hK0pos : 0 < K0 := by linarith
  have hK0q : ∀ q ∈ Lf, 4 * |(q.1 : ℝ)| / |(q.2 : ℝ)| ≤ K0 := by
    intro q hq
    have := Finset.single_le_sum (f := fun q : ℚ × ℚ => 4 * |(q.1 : ℝ)| / |(q.2 : ℝ)|)
      (fun q _ => by positivity) hq
    simp only [K0]
    linarith
  let Bs : ℝ := 1 + ∑ q ∈ Lf, |(q.1 : ℝ)|
  have hBs1 : 1 ≤ Bs := by
    have : 0 ≤ ∑ q ∈ Lf, |(q.1 : ℝ)| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    simp only [Bs]; linarith
  have hBsq : ∀ q ∈ Lf, |(q.1 : ℝ)| ≤ Bs := by
    intro q hq
    have := le_sum_abs_of_mem Lf (fun q : ℚ × ℚ => (q.1 : ℝ)) hq
    simp only [Bs]; linarith
  -- bounded amplitudes: the constants of the weighted redo
  let B : ℝ := K0
  have hB0 : 0 ≤ B := hK0pos.le
  let Kc : ℝ := 1 + ∑ q ∈ Lf, (|(q.2 : ℝ)| + ∑ q' ∈ Lw (αq q), |(q'.2 : ℝ)|)
  have hsumnn : ∀ q, 0 ≤ ∑ q' ∈ Lw (αq q), |(q'.2 : ℝ)| :=
    fun q => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hKc1 : 1 ≤ Kc := by
    have : 0 ≤ ∑ q ∈ Lf, (|(q.2 : ℝ)| + ∑ q' ∈ Lw (αq q), |(q'.2 : ℝ)|) :=
      Finset.sum_nonneg fun q _ => add_nonneg (abs_nonneg _) (hsumnn q)
    simp only [Kc]; linarith
  have hKcq : ∀ q ∈ Lf, |(q.2 : ℝ)| + ∑ q' ∈ Lw (αq q), |(q'.2 : ℝ)| ≤ Kc := by
    intro q hq
    have := Finset.single_le_sum (f := fun q : ℚ × ℚ =>
      |(q.2 : ℝ)| + ∑ q' ∈ Lw (αq q), |(q'.2 : ℝ)|)
      (fun q _ => add_nonneg (abs_nonneg _) (hsumnn q)) hq
    simp only [Kc]; linarith
  let B' : ℝ := Kc * (B + c)
  have hBc : 0 ≤ B + c := by linarith
  have hB'B : B ≤ B' := by nlinarith
  have hB'c : c ≤ B' := by nlinarith
  have hβB : ∀ q ∈ Lf, |(q.2 : ℝ)| * B ≤ B' := by
    intro q hq
    have h1 := hKcq q hq
    have h2 := hsumnn q
    have : |(q.2 : ℝ)| ≤ Kc := by linarith
    calc |(q.2 : ℝ)| * B ≤ Kc * B := mul_le_mul_of_nonneg_right this hB0
      _ ≤ B' := by nlinarith
  have hβc : ∀ q ∈ Lf, ∀ q' ∈ Lw (αq q), |(q'.2 : ℝ)| * c ≤ B' := by
    intro q hq q' hq'
    have h1 := hKcq q hq
    have h2 : |(q'.2 : ℝ)| ≤ ∑ q' ∈ Lw (αq q), |(q'.2 : ℝ)| :=
      le_sum_abs_of_mem (Lw (αq q)) (fun q' : ℚ × ℚ => (q'.2 : ℝ)) hq'
    have : |(q'.2 : ℝ)| ≤ Kc := by linarith [abs_nonneg (q.2 : ℝ)]
    calc |(q'.2 : ℝ)| * c ≤ Kc * c := mul_le_mul_of_nonneg_right this hc.le
      _ ≤ B' := by nlinarith
  let Bα : ℝ := ∑ q ∈ Lf, |(((-q.1 / q.2 : ℚ)) : ℝ)|
  have hBα0 : 0 ≤ Bα := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hαq : ∀ q ∈ Lf, |(((-q.1 / q.2 : ℚ)) : ℝ)| ≤ Bα := fun q hq =>
    Finset.single_le_sum (f := fun q : ℚ × ℚ => |(((-q.1 / q.2 : ℚ)) : ℝ)|)
      (fun _ _ => abs_nonneg _) hq
  let ηc : ℝ := c / (32 * (B + 1))
  have hηc : 0 < ηc := by positivity
  have hthr : ∀ q ∈ Lf, ∀ t : ℝ, |t| < c → ∀ q' ∈ Lw (αq q), q'.1 ≠ 0 →
      m ≤ |(q'.1 : ℝ) + (q'.2 : ℝ) * t| := by
    intro q hq t ht q' hq' h1
    exact (hmle ⟨q, hq⟩).trans (hcm ⟨q, hq⟩ t (ht.trans_le (hcle ⟨q, hq⟩)) q' hq' h1)
  refine ⟨min (min m mfar) δs, max (B' + Bα) Bs, min (min (4 * ηwm) (4 * ηc)) (1 / 4),
    lt_min (lt_min hm hmfar) hδs, hBs1.trans' zero_le_one |>.trans (le_max_right _ _),
    lt_min (lt_min (by positivity) (by positivity)) (by norm_num),
    fun η hη hηle Q hQ => ?_⟩
  set ε : ℝ := η / 4 with hεdef
  have hε : 0 < ε := by positivity
  have hεw : ∀ q ∈ Lf, ε ≤ ηw (αq q) := by
    intro q hq
    have : η ≤ 4 * ηwm := hηle.trans ((min_le_left _ _).trans (min_le_left _ _))
    exact (by linarith : ε ≤ ηwm).trans (hηwle ⟨q, hq⟩)
  have hεc : ε ≤ ηc := by
    have : η ≤ 4 * ηc := hηle.trans ((min_le_left _ _).trans (min_le_right _ _))
    linarith
  have hε16 : ε ≤ 1 / 16 := by
    have : η ≤ 1 / 4 := hηle.trans (min_le_right _ _)
    linarith
  have hsmall : 4 * (2 * (c / 32) + B * ε) < c := by
    have hBε : B * ε ≤ B * ηc := mul_le_mul_of_nonneg_left hεc hB0
    have hBηc : B * ηc ≤ c / 32 := by
      simp only [ηc]
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    linarith
  obtain ⟨N, hs, ht, ho, hco, hexp, hclock, hsubW, hcoord, hscalar⟩ := hQ
  obtain ⟨N', hN', hs', ht', hexp', hamp'⟩ :=
    exists_regular_linearAnnulus (by linarith) N ho hco
  have hL' : ∀ j, (N'.profiles.clockPower j, N'.profiles.statePower j) ∈ Lf := fun j =>
    (hmemL _).mp (hexp' L hexp j)
  let amp := N'.amplitude
  have hamp : Preparation.GloballySubanalyticOn univ amp := hN'.2.2
  let smallSet : Set (Space a) := {p | |amp p| < K0}
  have hsmallSet : Preparation.GloballySubanalytic smallSet :=
    globallySubanalytic_param_lt (globallySubanalyticOn_abs hamp)
      (Preparation.GloballySubanalyticOn.const (globallySubanalytic_univ _) K0)
  let bigSet : Set (Space a) := {p | K0 / 2 < |amp p|}
  have hbigSet : Preparation.GloballySubanalytic bigSet :=
    globallySubanalytic_param_lt
      (Preparation.GloballySubanalyticOn.const (globallySubanalytic_univ _) (K0 / 2))
      (globallySubanalyticOn_abs hamp)
  let Qs := paramCutPiece Q smallSet hsmallSet
  let Qb := paramCutPiece Q bigSet hbigSet
  let pieceOf : Bool → ScalarIdentityPiece A := fun b => if b then Qb else Qs
  have hpieceSub : ∀ b, (pieceOf b).region ⊆ Q.region := by
    intro b x hx
    cases b
    · exact hx.1
    · exact hx.1
  let e := Fintype.equivFin Bool
  have hcov : ∀ x ∈ Q.region, ∃ k, x ∈ (pieceOf (e.symm k)).region := by
    intro x hx
    by_cases hsx : |amp (fun i => x (Fin.castAdd 2 i))| < K0
    · refine ⟨e false, ?_⟩
      rw [Equiv.symm_apply_apply]
      exact ⟨hx, hsx⟩
    · refine ⟨e true, ?_⟩
      rw [Equiv.symm_apply_apply]
      exact ⟨hx, show K0 / 2 < |amp _| by linarith⟩
  let D0 : ScalarPieceSubdivision Q :=
    ScalarPieceSubdivision.ofCover Q (fun k => pieceOf (e.symm k)) (fun k => hpieceSub _) hcov
  have hstep : ∀ b, ∃ E : ScalarPieceSubdivision (pieceOf b),
      ∀ l, RegularPieceForm (E.piece l) η (min (min m mfar) δs) (max (B' + Bα) Bs) := by
    intro b
    cases b
    · -- bounded amplitude: far pieces kept, near pieces weighted once
      let Ns : AnnulusForm Qs ε := AnnulusForm.restrict N' (fun x hx => hx.1) rfl rfl
      obtain ⟨E, hE⟩ := linearChild_regularPieces (P := W) (B' := B' + Bα) hε.le Ns hN' hL' (hs'.trans hs)
        (ht'.trans ht) hcoord hscalar (fun x hx => hsubW hx.1)
        (hWat.mono (fun x hx => hsubW hx.1) (fun x _ => congrFun hcoord x)) hw
        (fun x hx => (hx.2 : |amp _| < K0).le) hfar (fun q => Lw (αq q)) hthr hsmall
        (fun q hq h1 h2 W' hW'P hW'c hW's hW'at => by
          have hαne : αq q ≠ 0 := div_ne_zero (neg_ne_zero.mpr h1) h2
          obtain ⟨E, hE⟩ := hWsub (αq q) hαne W' hW'P hW'c hW's hW'at ε hε (hεw q hq)
          exact ⟨E, hE⟩)
        (min_le_left _ _) (min_le_right _ _) (by linarith) (fun q hq => (hβB q hq).trans
          (by linarith)) (by linarith) (fun q hq q' hq' => (hβc q hq q' hq').trans (by linarith))
          (fun q hq => (hαq q hq).trans (by linarith))
      exact ⟨E, fun l => ((hE l).weaken (by linarith)).mono (min_le_left _ _) (le_max_left _ _)⟩
    · -- large amplitude: clock and state exchanged
      let Nb : AnnulusForm Qb ε := AnnulusForm.restrict N (fun x hx => hx.1) rfl rfl
      obtain ⟨E, hE⟩ := linearAnnulus_swap (K := K0 / 2) hε hε16 Nb hs ht
        (fun k => globallySubanalyticOn_mono (ho k) Qb.region_definable (fun _ hx => hx.1))
        (fun j => globallySubanalyticOn_mono (hco j) Qb.region_definable (fun _ hx => hx.1))
        (fun x hx => hclock x hx.1) (by positivity)
        (fun x hx => by
          have h : K0 / 2 < |N'.amplitude (fun i => x (Fin.castAdd 2 i))| := hx.2
          rw [hamp' x hx.1] at h
          exact h.le)
        (hWat.mono (fun x hx => hsubW hx.1) (fun x _ => congrFun hcoord x))
      refine ⟨E, fun l => ?_⟩
      obtain ⟨hMat, M, hM, hMs, hMt, hMexp, hMamp⟩ := hE l
      have hexpb : ∀ j, (Nb.profiles.clockPower j, Nb.profiles.statePower j) ∈ L := hexp
      have h4 : η = 4 * ε := by rw [hεdef]; ring
      rw [h4]
      refine Or.inr (Or.inr ⟨M, hM, hMat, fun _ _ x hx => ?_⟩)
      have h2K : 2 / K0 ≤ 1 := by rw [div_le_one hK0pos]; linarith
      have hA' : |M.amplitude (fun i => x (Fin.castAdd 2 i))| ≤ 2 / K0 := by
        have := hMamp x hx
        rwa [one_div_div] at this
      refine ⟨fun j hj => ?_, (hA'.trans h2K).trans (hBs1.trans (le_max_right _ _)), fun j _ => ?_⟩
      · obtain ⟨i, hci, hsi⟩ := hMexp j
        have hq : (Nb.profiles.clockPower i, Nb.profiles.statePower i) ∈ Lf := (hmemL _).mp (hexpb i)
        set qa : ℝ := (Nb.profiles.clockPower i : ℝ)
        set qb : ℝ := (Nb.profiles.statePower i : ℝ)
        have hqb0 : Nb.profiles.statePower i ≠ 0 := by rw [← hci]; exact hj
        have hqbpos : 0 < |qb| := abs_pos.mpr (by simp only [qb]; exact_mod_cast hqb0)
        have hK := hK0q _ hq
        simp only at hK
        have hqa : |qa| * (2 / K0) ≤ |qb| / 2 := by
          have h1 : 4 * |qa| ≤ K0 * |qb| := by
            rw [div_le_iff₀ hqbpos] at hK
            linarith
          rw [mul_div_assoc', div_le_div_iff₀ hK0pos two_pos]
          nlinarith
        have hδq := hδsle ⟨_, hq⟩
        simp only [hqb0, if_false] at hδq
        rw [hci, hsi]
        change min (min m mfar) δs ≤ |qb + qa * M.amplitude (fun i => x (Fin.castAdd 2 i))|
        have hprod : |qa * M.amplitude (fun i => x (Fin.castAdd 2 i))| ≤ |qb| / 2 := by
          rw [abs_mul]
          exact (mul_le_mul_of_nonneg_left hA' (abs_nonneg _)).trans hqa
        have htri := abs_sub_abs_le_abs_sub qb (-(qa * M.amplitude (fun i => x (Fin.castAdd 2 i))))
        rw [abs_neg, sub_neg_eq_add] at htri
        exact (min_le_right _ _).trans (hδq.trans (by linarith))
      · obtain ⟨i, _, hsi⟩ := hMexp j
        have hq : (Nb.profiles.clockPower i, Nb.profiles.statePower i) ∈ Lf := (hmemL _).mp (hexpb i)
        rw [hsi, abs_mul]
        have h1 := hBsq _ hq
        simp only at h1
        calc |(Nb.profiles.clockPower i : ℝ)| * |M.amplitude (fun i => x (Fin.castAdd 2 i))|
            ≤ |(Nb.profiles.clockPower i : ℝ)| * 1 :=
              mul_le_mul_of_nonneg_left (hA'.trans h2K) (abs_nonneg _)
          _ ≤ max (B' + Bα) Bs := by rw [mul_one]; exact h1.trans (le_max_right _ _)
  choose E hE using hstep
  obtain ⟨R, hR⟩ := D0.exists_compose (fun k => E (e.symm k))
  refine ⟨R, fun k => ?_⟩
  obtain ⟨j, l, heq⟩ := hR k
  rw [heq]
  exact hE _ l

end Hilbert16.ResonantRedo
